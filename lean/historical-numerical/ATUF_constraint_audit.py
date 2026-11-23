#!/usr/bin/env python3
"""Independent numerical audit of local ADM bracket nonclosure.

Requires NumPy and mpmath. No network or external files. Units A=kappa=lambda=1.
The companion analytic proof is needed for exact momentum constraint D=0.
"""
import numpy as np
import mpmath as mp

mp.mp.dps = 30
EPS, P, A, KAPPA, LAMBDA = 0.3, 2.0, 1.0, 1.0, 1.0
V_COORD = (2*np.pi)**3


def grid(n):
    y = np.arange(n)*2*np.pi/n
    k = np.fft.fftfreq(n, d=1/n)
    def d(v):
        return np.fft.ifft(1j*k*np.fft.fft(v)).real
    def dd(v):
        return np.fft.ifft(-k*k*np.fft.fft(v)).real
    R = 2*EPS*np.exp(-2*EPS*np.cos(y))*np.cos(y)
    return R, d, dd


def solve_u(F):
    return P + np.sqrt(4*P*P-2*F/A)


def residual(u, F):
    return float(np.max(np.abs(A*(u*u/2-P*u-3*P*P/2)+F)))


def scalar_audit(n):
    R, d, dd = grid(n)
    eta = 0.2
    F = -R/A + eta*R*R
    b = -1/A + 2*eta*R
    u = solve_u(F)
    M = b + 3  # positive lapse; lapse derivative is d(f'(R))
    # Product geometry q=dx^2+exp(2 EPS cos y)(dy^2+dz^2).
    # sqrt(q)*Delta_2(v)=v'' because the base is two-dimensional.
    direct = 2*A*P*V_COORD*np.mean(M*dd(b)-dd(M*b))
    reduced = -2*A*P*V_COORD*np.mean(d(b)**2)
    print(f"scalar n={n:4d} max|H/sqrt(q)|={residual(u,F):.3e} "
          f"direct={direct:.14f} reduced={reduced:.14f} "
          f"difference={abs(direct-reduced):.3e}")
    assert residual(u,F) < 1e-12
    assert abs(direct-reduced) < 1e-9
    assert abs(direct) > 1


def logxi(t):
    if t == 0 or t == 1:
        return -mp.log(2)
    return mp.log(t*(t-1)/2*mp.pi**(-t/2)*mp.gamma(t/2)*mp.zeta(t))


BASE = logxi(mp.mpf('0.5'))


def w(t):
    return logxi(mp.mpf('0.5')+2*mp.sinh(t))-BASE


def wprime(t):
    return mp.diff(w, t)


def tensor_audit(n, arithmetic=True):
    R, d, dd = grid(n)
    if arithmetic:
        # L=-(e e)/3+B/6, ||L||^2=1/6, Ric^TF=R L.
        # Signed radial Legendre coordinate t solves w'(t)=R/sqrt(6).
        F = np.zeros(n)
        s = np.zeros(n)
        for j, Rj in enumerate(R):
            r = mp.mpf(float(Rj))/mp.sqrt(6)
            t = mp.mpf(0) if abs(r)<mp.mpf('1e-15') else mp.findroot(
                lambda z: wprime(z)-r, (r, 2.5*r))
            s[j] = float(t/mp.sqrt(6))
            F[j] = float(-Rj-(t*r-w(t)))
    else:
        # Quadratic proxy W*(Y)=||Y||^2/2.
        s = R/6
        F = -R-R*R/12
    u = solve_u(F)
    Cx, Cy = (P-u)/4, (u+3*P)/4
    bx, by = -1/A+2*LAMBDA*s, -1/A-LAMBDA*s
    M = R+2
    direct = 2*A*V_COORD*np.mean(
        Cx*(M*dd(bx)-dd(M*bx))+Cy*(M*dd(by)-dd(M*by)))
    reduced = A*LAMBDA*V_COORD/2*np.mean(d(R)*((P+3*u)*d(s)-3*s*d(u)))
    label = 'xi-legendre' if arithmetic else 'quadratic-tensor'
    print(f"{label} n={n:4d} max|H/sqrt(q)|={residual(u,F):.3e} "
          f"direct={direct:.14f} reduced={reduced:.14f} "
          f"difference={abs(direct-reduced):.3e}")
    assert residual(u,F) < 1e-12
    assert abs(direct-reduced) < (1e-7 if n == 32 else 1e-9)
    assert abs(direct) > 1


if __name__ == '__main__':
    print('T^3 product metric; D=0 analytically; H/sqrt(q) residual tested.')
    for N in (1024, 2048, 4096):
        scalar_audit(N)
        tensor_audit(N, arithmetic=False)
    for N in (32, 64, 128):
        tensor_audit(N)
    print('All constraint and independent bracket comparison assertions passed.')
