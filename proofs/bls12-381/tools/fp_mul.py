#!/usr/bin/env python3
"""The pilot of A4 (theories/Examples/FpMulCorrect.v): one BLS12-381 field product, as a program.

    fp_mul.py out.simpl

After BN254's examples/fp_mul.py: the witness w_in is two elements a, b (two words each, in Montgomery form).
The program checks that each is below 2^384 (pairing.PairingCheck.topz: the upper half of the second word is 0),
then that a b R^-1 - E is 0 mod q (fp.dot with E subtracted, reduced without a fold, then fp.zero_check), with E
the expected product of the fixed witness below in Montgomery form.  It uses fp.py's own blocks, so its text is
the generator's: the CRT lanes of one product with the first word of b cut in halves (h), a subtracted
constant, the two Montgomery steps, and the zero check.  The witness words and E are printed as a Rocq comment
at the end of the file's header line, for FpMulCorrect.v.
"""

from __future__ import annotations

import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..'))

from groth.bls12_381 import fp as F  # noqa: E402
from groth.bls12_381.pairing import TOP  # noqa: E402
from groth.core.sym import Sym  # noqa: E402

# a fixed witness: two field elements (as integers below q), in Montgomery form
A_VAL, B_VAL = 3**200 % F.P, 7**150 % F.P
A_M, B_M = F.to_mont(A_VAL), F.to_mont(B_VAL)
E_VAL = A_VAL * B_VAL % F.P  # the expected product
E_M = F.to_mont(E_VAL)


def program() -> str:
    be = Sym(1024)
    fp = F.Fp(be)
    a = F.W(be.proj('OH', 512), F.WORD_MAX, TOP)
    b = F.W(be.proj('IH', 512), F.WORD_MAX, TOP)
    zero = lambda w, path: be.jet('is_zero_64', be.sub(w, path, 64), 1)
    topz = lambda w: be.verify(be.and1(zero(w, 'IOO'), zero(w, 'IOI')))
    d = fp.dot([(a, b)], minus=[fp.konst(E_M)], fold=False)
    body = be.checks([topz(a.e), topz(b.e), fp.zero_check(d).e])
    be.em.define('w_in', 'witness', '_ -> ((2^256 * 2^256) * (2^256 * 2^256))')
    be.em.define('main', f'comp w_in ({body.t})')
    return be.em.text()


def main(out: str) -> None:
    text = program()
    if os.path.exists(out) and open(out).read() == text:
        return
    with open(out, 'w') as f:
        f.write(text)
    print(f'wrote {out}')


if __name__ == '__main__':
    if len(sys.argv) == 2 and sys.argv[1] == '--values':
        a0, a1 = F.split(A_M)
        b0, b1 = F.split(B_M)
        e0, e1 = F.split(E_M)
        print(f'a = ({a0:#x}, {a1:#x})\nb = ({b0:#x}, {b1:#x})\nE = ({e0:#x}, {e1:#x})')
    elif len(sys.argv) == 2:
        main(sys.argv[1])
    else:
        sys.exit(__doc__)
