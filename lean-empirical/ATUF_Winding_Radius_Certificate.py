"""Exact rational certificate for the square-torus winding radius at beta = 3/10.

Run with Python 3. All decisions use exact fractions and outward rounding.
The two directions are tau = t+i (shear) and tau = i*exp(t) (stretch).
For lattice (m,n) != (0,0), q = m*m+n*n, w = log(gcd(m,n)).
The heat sums N, Z use w*exp(-beta Q), exp(-beta Q), respectively.

For |t| <= 1/50, both lengths Q satisfy
    Q >= (24/25)q, |Q'| <= (26/25)q, |Q''| <= 2q,
    |Q'''|, |Q''''| <= (26/25)q.
For shear these follow by expanding (m+n*t)^2+n^2 and using 2|mn| <= q.
For stretch use Q = m^2 exp(-t)+n^2 exp(t) and
1-|t| <= exp(-|t|) <= exp(|t|) <= 1/(1-|t|) <= 26/25.
Consequently exp(-beta Q) <= exp(-7q/25).

Write J = N - F(0) Z, where F = N/Z. Reflection and axis exchange
make J and Z even, with J(0)=J'(0)=J'''(0)=Z'(0)=0.
Bounds on the absolute second and fourth heat derivatives follow by
differentiation. With a=beta*(26/25)*q and b=2*beta*q the envelopes are
(a^2+b) exp(-7q/25) and (a^4+6a^2*b+3b^2+4a^2+a) exp(-7q/25).
Multiply the fourth envelope by w+F(0) to bound |J''''|.
The Gaussian envelopes justify termwise differentiation up to order four.

Outside the box, each enclosed integrand in absolute value is at most
16(q+1)^5 exp(-7q/25): use a,b <= q, w <= q, and F(0) <= 1.
Every omitted q is >= 625. Since exp(s) >= s^5/5!,
(q+1)^5 exp(-q/20) <= 2*5!*20^5. The remaining exponential is
exp(-23q/100) <= 2^(-62) exp(-13q/100). The sum of the last factor
over the full lattice is < 17^2, using k^2 >= |k| and
exp(13/100)-1 >= 13/100 in the geometric sum.

Taylor's theorem gives |J'(t)/t-J''(0)| <= M4*t^2/6 for t>0,
and |J(t)|/t^2 <= |J''(0)|/2+M4*t^2/24. Also |Z'(t)| <= M2*t.
The four unit modes give Z >= 4(1-beta*(26/25)) > 2.
Use F' = (J'Z-JZ')/Z^2. Once J'/t has the desired sign, the
error |JZ'|/t is bounded by (|J''(0)|/2+M4*r^2/24)*M2*r^2.
The final exact inequalities below certify strict monotonicity in
both magnitudes throughout the closed radius, together with continuity at zero.
"""

from fractions import Fraction as R
from functools import cache
from math import factorial, gcd

BETA = R(3, 10)
RADIUS = R(1, 50)
BOX = 24
SCALE = 10**24
TAIL = R(16 * 2 * factorial(5) * 20**5 * 17**2, 2**62)


def round_down(x):
    return R((x.numerator * SCALE) // x.denominator, SCALE)


def round_up(x):
    return -round_down(-x)


def product(a, b):
    endpoints = [x * y for x in a for y in b]
    return round_down(min(endpoints)), round_up(max(endpoints))


@cache
def exp_negative_bounds(x):
    """Bound exp(-x) by reciprocating the exp series and squaring."""
    assert x >= 0
    halvings = 0
    while x > 1:
        x /= 2
        halvings += 1
    term = total = R(1)
    for k in range(1, 21):
        term *= x / k
        total += term
    # Beginning with term 21, term ratios are at most 1/22.
    tail = (term * x / 21) * R(22, 21)
    lo, hi = round_down(1 / (total + tail)), round_up(1 / total)
    for _ in range(halvings):
        lo, hi = round_down(lo * lo), round_up(hi * hi)
    return lo, hi


@cache
def log_integer_bounds(k):
    """Bound log(k) using its odd-power series after rescaling to [1,2]."""
    assert k >= 1
    exponent = k.bit_length() - 1

    def series(x):
        t = (x - 1) / (x + 1)
        total = 2 * sum(t**(2*j+1) / (2*j+1) for j in range(24))
        tail = 2 * t**49 / (49 * (1-t*t))
        return total, total + tail

    lo, hi = series(R(k, 2**exponent))
    lo2, hi2 = series(R(2))
    return round_down(lo + exponent*lo2), round_up(hi + exponent*hi2)


def add_interval(accumulator, key, term):
    lo, hi = accumulator.get(key, (R(0), R(0)))
    accumulator[key] = lo + term[0], hi + term[1]


def certify():
    if not __debug__:
        raise RuntimeError("Run the certificate without Python optimization.")
    moments = {}
    z2_bound = R(0)
    j4_bound = R(0)
    for m in range(-BOX, BOX+1):
        for n in range(-BOX, BOX+1):
            q = m*m + n*n
            if q == 0:
                continue
            w = log_integer_bounds(gcd(m, n))
            heat = exp_negative_bounds(BETA*q)
            weighted = product(w, heat)
            add_interval(moments, "Z", heat)
            add_interval(moments, "N", weighted)
            derivatives = {"shear": (2*m*n, 2*n*n),
                           "stretch": (n*n-m*m, q)}
            for direction, (q1, q2) in derivatives.items():
                second = BETA**2*q1*q1 - BETA*q2
                add_interval(moments, direction+"Z2", product(heat, (second, second)))
                add_interval(moments, direction+"N2", product(weighted, (second, second)))

            a, b = BETA*R(26, 25)*q, 2*BETA*q
            envelope = exp_negative_bounds(R(7, 25)*q)[1]
            z2_bound += (a*a+b)*envelope
            j4_bound += (a**4+6*a*a*b+3*b*b+4*a*a+a)*envelope*(w[1]+R(1,6))

    for key, (lo, hi) in moments.items():
        moments[key] = lo-TAIL, hi+TAIL
    zl, zh = moments["Z"]
    nl, nh = moments["N"]
    assert zl > 0 and nl > 0
    f0 = nl/zh, nh/zl
    assert f0[1] < R(1,6)
    assert z2_bound + TAIL < 100
    assert j4_bound + TAIL < 1100
    m2, m4 = R(100), R(1100)
    assert 4*(1-BETA*R(26,25)) > 2

    target = {"shear": (R(-47,100), R(-46,100)),
              "stretch": (R(195,100), R(197,100))}
    for direction, (a, b) in target.items():
        l, h = moments[direction+"N2"]
        pl, ph = product(f0, moments[direction+"Z2"])
        assert a < l-ph <= h-pl < b
        center_abs_lower = min(abs(a), abs(b))
        center_abs_upper = max(abs(a), abs(b))
        margin = center_abs_lower - m4*RADIUS**2/6
        assert margin > 0
        assert 2*margin > (center_abs_upper/2 + m4*RADIUS**2/24)*m2*RADIUS**2
        print(f"{direction}: J''(0) in ({a}, {b}) and certified strict direction")

    print(f"Common radius: {RADIUS} (0.02). All rational inequalities verified.")


if __name__ == "__main__":
    certify()
