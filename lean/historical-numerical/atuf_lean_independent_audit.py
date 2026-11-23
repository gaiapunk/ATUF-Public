"""Independent exact algebra audit of ATUF_Sevenfold_Final.lean.

Requires Python 3 and SymPy. This is an algebra audit, NOT Lean kernel checking.
Run: python atuf_lean_independent_audit.py
"""

from fractions import Fraction
from itertools import product

import sympy as s


def run():
    n = 7
    # GF(8) = GF(2)[x]/(x^3+x+1), represented by binary coefficients.
    # Addition is XOR; modulus 0b1011 is irreducible (no roots in GF(2)).
    def gf_mul(a, b):
        out = 0
        while b:
            if b & 1:
                out ^= a
            a <<= 1
            if a & 8:
                a ^= 0b1011
            b >>= 1
        return out

    orbit = [1]
    for _ in range(7):
        orbit.append(gf_mul(orbit[-1], 2))
    assert orbit == [1, 2, 4, 3, 6, 7, 5, 1]
    assert gf_mul(0, 2) == 0
    for a, b, c in product(range(8), repeat=3):
        assert gf_mul(gf_mul(a, b), c) == gf_mul(a, gf_mul(b, c))
        assert gf_mul(a, b ^ c) == gf_mul(a, b) ^ gf_mul(a, c)
    assert all(any(gf_mul(a, b) == 1 for b in range(1, 8)) for a in range(1, 8))
    print("PASS GF(8) multiplicative orbit [1,2,4,3,6,7,5,1], zero fixed, 512 triples")

    d = s.symbols("d0:7")
    U = s.zeros(n)
    for k in range(n):
        U[(k + 1) % n, k] = d[k]
    assert s.simplify(U**7 - s.prod(d) * s.eye(7)) == s.zeros(n)
    gate = s.diag(1, U.subs(dict.fromkeys(d, 1)))
    assert gate**7 == s.eye(8)
    assert all(gate**j != s.eye(8) for j in range(1, 7))
    assert len((gate - s.eye(8)).nullspace()) == 2
    print("PASS weighted shift over seven independent complex symbols")
    print("PASS gate order exactly 7; invariant subspace dimension 2")

    # Root-of-unity representation checked in the quotient by Phi_7(z),
    # avoiding floating point roots or trigonometric approximations.
    z = s.symbols("z")
    phi = s.cyclotomic_poly(7, z)
    reduce = lambda p: s.rem(s.expand(p), phi, z)
    for k, m in product(range(7), range(-3, 4)):
        # U acts through the eigenvalue z^(-m), where z has order seven.
        lhs = z ** ((-m) % 7) * z ** ((-m * k) % 7)
        rhs = z ** ((-m * ((k + 1) % 7)) % 7)
        assert reduce(lhs - rhs) == 0
    for m, mp in product(range(-3, 4), repeat=2):
        inner = sum(z ** (((m - mp) * k) % 7) for k in range(7))
        assert reduce(inner - (7 if m == mp else 0)) == 0
    print("PASS 49 Fourier transition equalities and 49 orthogonality tests in Q[z]/Phi_7")

    # A maps the ten symmetric tensor entries to the three traces.
    # C injects seven free coordinates into the ten tensor entries.
    A = s.zeros(3, 10)
    for row, indices in enumerate(((0, 3, 5), (1, 6, 8), (2, 7, 9))):
        for i in indices:
            A[row, i] = 1
    C = s.zeros(10, 7)
    free = (0, 1, 2, 3, 4, 6, 7)
    for j, i in enumerate(free):
        C[i, j] = 1
    for i, a, b in ((5, 0, 3), (8, 1, 5), (9, 2, 6)):
        C[i, a] = C[i, b] = -1
    select = s.Matrix([[int(i == k) for i in range(10)] for k in free])
    assert A * C == s.zeros(3, 7)
    assert A.rank() == 3 and C.rank() == 7
    assert select * C == s.eye(7)
    M = s.diag(1, 3, 3, 3, 6, 3, 1, 3, 3, 1)
    gram = C.T * M * C
    assert gram.is_positive_definite
    assert gram != s.eye(7)
    print("PASS STF trace/reconstruction exact ranks; coordinate metric is not identity")
    print("STF Gram matrix:", gram.tolist())

    p, q = s.symbols("p q")
    S = s.BlockMatrix([[s.zeros(7), p * s.eye(7)], [p * s.eye(7), s.zeros(7)]]).as_explicit()
    T = S.subs(p, q)
    assert T * S == p * q * s.eye(14)
    assert S.H * S == p * s.conjugate(p) * s.eye(14)
    print("PASS reciprocal transfer inverse and isometry on C^14")

    # Small angle error: transition fidelity |sum exp(i*m*eps)/7|^2.
    # It is real and even. Expand cosines instead of using singular quotient.
    e = s.symbols("epsilon", real=True)
    transition = (sum(s.cos(m * e) for m in range(-3, 4)) / 7)**2
    series = s.series(transition, e, 0, 6)
    assert s.expand(series.removeO()).coeff(e, 2) == -4
    print("PASS transition error expansion:", series)

    # Finite coherence for true positive ordinates; exact rational regression.
    cases = 0
    for delta in (Fraction(a, 3) for a in range(-15, 16)):
        for ordinates in ([], [1], [2, 3, 3], list(range(1, 8))):
            c2 = Fraction(1)
            for gamma in ordinates:
                c2 *= 1 / (1 + delta**2 / gamma**4)
            assert 0 < c2 <= 1
            assert 4 < 4 * (1 + c2) <= 8
            if delta == 0:
                assert c2 == 1
            cases += 1
    print(f"PASS {cases} exact finite-cutoff coherence and squared Bell regression cases")
    print("LIMITATION: these are independent algebra calculations, not Lean compiler results.")


if __name__ == "__main__":
    run()
