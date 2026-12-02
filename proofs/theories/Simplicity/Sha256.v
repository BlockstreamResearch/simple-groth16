(** * SHA-256, and the jets' hashing context [CTX8] (level 0: assumed)

    The [sha_256_ctx_8_*] jets keep a running SHA-256 computation in a value of the type

    <<
      CTX8 = (TWO^8)^<64 × (TWO^64 × TWO^256)
             buffer        count     midstate
    >>

    as Simplicity's C implementation reads and writes it ([frame.c], [jets.c], [sha256.h] of
    simplicity-sys 0.8): the bytes not yet compressed (fewer than 64, in chunks of 32, 16, 8, 4,
    2 and 1 bytes, each present or not), the number of 64-byte blocks compressed so far, and
    the midstate.  A jet fails if that count reaches 2^55, or if adding would take the total
    past 2^61 bytes.

    The functions here are the plain SHA-256 of FIPS 180-4; [Tests.v] checks them against
    Python's hashlib.  The proofs of the verifier will treat the hash as a random oracle, not
    rely on these definitions: they exist so that programs can be run inside Rocq. *)

From Stdlib Require Import ZArith List.
From Groth16 Require Import Simplicity.Value.
Import ListNotations.
Open Scope Z_scope.

(** ** The compression function *)

Definition mask32 : Z := 2 ^ 32 - 1.
Definition add32 (a b : Z) : Z := Z.land (a + b) mask32.
Definition rotr (x : Z) (n : Z) : Z := Z.lor (Z.shiftr x n) (Z.land (Z.shiftl x (32 - n)) mask32).

Definition ch (e f g : Z) : Z := Z.lxor (Z.land e f) (Z.land (Z.lxor e mask32) g).
Definition maj (a b c : Z) : Z := Z.lxor (Z.lxor (Z.land a b) (Z.land a c)) (Z.land b c).
Definition bsig0 (a : Z) : Z := Z.lxor (Z.lxor (rotr a 2) (rotr a 13)) (rotr a 22).
Definition bsig1 (e : Z) : Z := Z.lxor (Z.lxor (rotr e 6) (rotr e 11)) (rotr e 25).
Definition ssig0 (x : Z) : Z := Z.lxor (Z.lxor (rotr x 7) (rotr x 18)) (Z.shiftr x 3).
Definition ssig1 (x : Z) : Z := Z.lxor (Z.lxor (rotr x 17) (rotr x 19)) (Z.shiftr x 10).

Definition K : list Z := [
  0x428a2f98; 0x71374491; 0xb5c0fbcf; 0xe9b5dba5; 0x3956c25b; 0x59f111f1; 0x923f82a4; 0xab1c5ed5;
  0xd807aa98; 0x12835b01; 0x243185be; 0x550c7dc3; 0x72be5d74; 0x80deb1fe; 0x9bdc06a7; 0xc19bf174;
  0xe49b69c1; 0xefbe4786; 0x0fc19dc6; 0x240ca1cc; 0x2de92c6f; 0x4a7484aa; 0x5cb0a9dc; 0x76f988da;
  0x983e5152; 0xa831c66d; 0xb00327c8; 0xbf597fc7; 0xc6e00bf3; 0xd5a79147; 0x06ca6351; 0x14292967;
  0x27b70a85; 0x2e1b2138; 0x4d2c6dfc; 0x53380d13; 0x650a7354; 0x766a0abb; 0x81c2c92e; 0x92722c85;
  0xa2bfe8a1; 0xa81a664b; 0xc24b8b70; 0xc76c51a3; 0xd192e819; 0xd6990624; 0xf40e3585; 0x106aa070;
  0x19a4c116; 0x1e376c08; 0x2748774c; 0x34b0bcb5; 0x391c0cb3; 0x4ed8aa4a; 0x5b9cca4f; 0x682e6ff3;
  0x748f82ee; 0x78a5636f; 0x84c87814; 0x8cc70208; 0x90befffa; 0xa4506ceb; 0xbef9a3f7; 0xc67178f2].

(** The initial midstate, as one 256-bit word. *)
Definition IV : Z := 0x6a09e667bb67ae853c6ef372a54ff53a510e527f9b05688c1f83d9ab5be0cd19.

(** The 32-bit words of a word of n of them, most significant first, and back. *)
Definition words (n : nat) (x : Z) : list Z :=
  map (fun i => Z.land (Z.shiftr x (32 * (Z.of_nat n - 1 - Z.of_nat i))) mask32) (seq 0 n).
Definition unwords (ws : list Z) : Z := fold_left (fun acc w => Z.lor (Z.shiftl acc 32) w) ws 0.

Definition round (st : list Z) (k w : Z) : list Z :=
  match st with
  | [a; b; c; d; e; f; g; h] =>
      let t1 := add32 (add32 (add32 (add32 h (bsig1 e)) (ch e f g)) k) w in
      let t2 := add32 (bsig0 a) (maj a b c) in
      [add32 t1 t2; a; b; c; add32 d t1; e; f; g]
  | _ => st
  end.

(** The 64 rounds, with the message schedule kept as a window of its last 16 words. *)
Fixpoint rounds (ks : list Z) (st win : list Z) : list Z :=
  match ks with
  | [] => st
  | k :: ks' =>
      let w0 := nth 0 win 0 in
      let w16 := add32 (add32 (add32 (ssig1 (nth 14 win 0)) (nth 9 win 0)) (ssig0 (nth 1 win 0))) w0 in
      rounds ks' (round st k w0) (tl win ++ [w16])
  end.

(** One 512-bit block into a 256-bit midstate. *)
Definition compress (h block : Z) : Z :=
  let hs := words 8 h in
  unwords (map (fun '(x, y) => add32 x y) (combine hs (rounds K hs (words 16 block)))).

(** Compress every whole block at the front of [len] bytes of data: (midstate, rest, its length). *)
Fixpoint absorb (fuel : nat) (h data len : Z) : Z * Z * Z :=
  match fuel with
  | O => (h, data, len)
  | S f =>
      if len <? 64 then (h, data, len)
      else
        let shift := 8 * (len - 64) in
        absorb f (compress h (Z.shiftr data shift)) (Z.land data (Z.ones shift)) (len - 64)
  end.

Definition absorb_all (h data len : Z) : Z * Z * Z := absorb (Z.to_nat (len / 64)) h data len.

(** SHA-256 of [len] bytes. *)
Definition padding (len : Z) : Z := 1 + (64 + 56 - len mod 64 - 1) mod 64.

Definition finish (h buf len counter : Z) : Z :=
  let n := padding len in
  let data := Z.shiftl (Z.shiftl buf (8 * n) + Z.shiftl 0x80 (8 * (n - 1))) 64
              + (counter * 8) mod 2 ^ 64 in
  let '(h', _, _) := absorb_all h data (len + n + 8) in h'.

Definition sha256 (msg len : Z) : Z :=
  let '(h, rest, rlen) := absorb_all IV msg len in finish h rest rlen len.

(** ** CTX8 values *)

(** A chunk of 2^j bytes: [VInl VUnit] when absent, [VInr] of its bytes (a word of 2^(j+3)
    bits) when present. *)
Definition decode_chunk (j : nat) (v : value) : option (option Z) :=
  match v with
  | VInl VUnit => Some None
  | VInr x => match decode (j + 3) x with Some b => Some (Some b) | None => None end
  | _ => None
  end.

(** The chunks of 2^j, ..., 2, 1 bytes: (their bytes as one number, their length). *)
Fixpoint decode_buffer (j : nat) (v : value) : option (Z * Z) :=
  match j with
  | O =>
      match decode_chunk 0 v with
      | Some None => Some (0, 0)
      | Some (Some b) => Some (b, 1)
      | None => None
      end
  | S j' =>
      match v with
      | VPair c rest =>
          match decode_chunk j c, decode_buffer j' rest with
          | Some None, Some r => Some r
          | Some (Some b), Some (r, rl) => Some (Z.shiftl b (8 * rl) + r, 2 ^ Z.of_nat j + rl)
          | _, _ => None
          end
      | _ => None
      end
  end.

Fixpoint encode_buffer (j : nat) (buf len : Z) : value :=
  let size := 2 ^ Z.of_nat j in
  let present := Z.testbit len (Z.of_nat j) in
  let chunk := if present then VInr (encode (j + 3) (Z.shiftr buf (8 * (len - size)))) else VInl VUnit in
  match j with
  | O => chunk
  | S j' =>
      if present
      then VPair chunk (encode_buffer j' (Z.land buf (Z.ones (8 * (len - size)))) (len - size))
      else VPair chunk (encode_buffer j' buf len)
  end.

(** A context: (buffer, its length, count of compressed blocks, midstate). *)
Definition ctx_read (v : value) : option (Z * Z * Z * Z) :=
  match v with
  | VPair bv (VPair cv hv) =>
      match decode_buffer 5 bv, decode 6 cv, decode 8 hv with
      | Some (buf, len), Some count, Some h =>
          if count <? 2 ^ 55 then Some (buf, len, count, h) else None
      | _, _, _ => None
      end
  | _ => None
  end.

Definition ctx_write (buf len count h : Z) : value :=
  VPair (encode_buffer 5 buf len) (VPair (encode 6 count) (encode 8 h)).

(** ** The jets *)

Definition sha_init (v : value) : option value :=
  match v with VUnit => Some (ctx_write 0 0 0 IV) | _ => None end.

(** [sha_256_ctx_8_add_(2^n)]: CTX8 × (TWO^8)^(2^n) -> CTX8. *)
Definition sha_add (n : nat) (v : value) : option value :=
  match v with
  | VPair cv dv =>
      match ctx_read cv, decode (n + 3) dv with
      | Some (buf, len, count, h), Some d =>
          let bytes := 2 ^ Z.of_nat n in
          let counter := 64 * count + len in
          if 2 ^ 61 - counter <=? bytes then None
          else
            let '(h', rest, rlen) := absorb_all h (Z.shiftl buf (8 * bytes) + d) (len + bytes) in
            Some (ctx_write rest rlen ((counter + bytes) / 64) h')
      | _, _ => None
      end
  | _ => None
  end.

(** [sha_256_ctx_8_finalize]: CTX8 -> TWO^256. *)
Definition sha_finalize (v : value) : option value :=
  match ctx_read v with
  | Some (buf, len, count, h) => Some (encode 8 (finish h buf len (64 * count + len)))
  | None => None
  end.
