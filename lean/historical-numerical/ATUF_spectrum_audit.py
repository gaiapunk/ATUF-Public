"""Numerical illustrations (not a certified proof of RH). Python 3/mpmath 1.3.

The xi derivative trace identities use RH; the finite-zero sums and finite
product checks are numerical illustrations for directly computed zeros.
"""
import mpmath as mp
import argparse

parser = argparse.ArgumentParser()
parser.add_argument('--zeros', type=int, default=100)
parser.add_argument('--samples', type=int, default=0,
                    help='optional seeded finite-spectrum Monte Carlo (requires numpy)')
args = parser.parse_args()
mp.mp.dps = 60

def xi(s):
    return s * (s - 1) * mp.pi ** (-s / 2) * mp.gamma(s / 2) * mp.zeta(s) / 2

def logxi_centered(t):
    return mp.log(xi(mp.mpf('0.5') + t) / xi(mp.mpf('0.5')))

def show(k, val):
    print(f'{k}: {mp.nstr(val, 27)}')

p = {k: (-1)**(k-1) * k * mp.diff(logxi_centered, 0, 2*k) / mp.factorial(2*k)
     for k in range(1, 5)}
print('Conditional RH all-zero trace identities from xi log derivatives:')
for k, v in p.items():
    show(f'p{k}', v)
show('p2/p1^2', p[2]/p[1]**2)

print('\nDirect zero sums (finite cutoff; not full traces):', flush=True)
gammas = [mp.im(mp.zetazero(k)) for k in range(1, args.zeros + 1)]
for k in range(1, 5):
    show(f'p{k}[{args.zeros}]', mp.fsum(g ** (-2*k) for g in gammas))

print('\nPhase-coherence and Bell checks, all-zero model conditional on RH:')
for delta in map(mp.mpf, [0, 1, 10, 100, 1000]):
    z = 1j * delta
    C = xi(mp.mpf('.5')) / xi(mp.mpf('.5') + mp.sqrt(z))
    Cfin = mp.exp(-mp.fsum(mp.log(1 + z/g**2) for g in gammas))
    bound = mp.exp(-p[2] * delta**2/2)
    bell = 2 * mp.sqrt(1+abs(C)**2)
    print('delta=', delta)
    show('abs(C)', abs(C)); show('finite abs(C)', abs(Cfin)); show('CHSH', bell)
    show('coherence lower bound', bound)
    assert abs(C) + mp.mpf('1e-55') >= bound

print('\nSharpness witnesses for synchronization bound (Delta=L=1):')
for d in range(1, 7):
    a, b = 0, d
    ja = [(k-a) % 7 for k in range(7)]
    jb = [(k-b) % 7 for k in range(7)]
    slopes = [mp.sign(ja[k]-jb[k]) for k in range(7)]
    aa = mp.fsum(slopes[k]*(ja[k]+mp.mpf('0.5')) for k in range(7))
    bb = mp.fsum(slopes[k]*(jb[k]+mp.mpf('0.5')) for k in range(7))
    assert abs(aa-bb) == 2*d*(7-d)
    print(f'offset {d}: |phase(a)-phase(b)|={abs(aa-bb)}; exact optimum {2*d*(7-d)}')
print('Best uniform coefficient is 24/49, versus valid midpoint coefficient 1/2.')

if args.samples:
    import numpy as np
    rng = np.random.default_rng(20261122)
    weights = np.asarray([float(g**(-2)) for g in gammas])
    mean = weights.sum()
    tau = np.zeros(args.samples)
    for w in weights:
        tau += rng.exponential(w, size=args.samples)
    W = tau/mean
    x, y = np.sqrt(W)[None, :] * rng.normal(size=(2, args.samples))
    q = np.sum(weights**2)/mean**2
    def estimate(label, z, expected):
        stderr = z.std(ddof=1)/np.sqrt(args.samples)
        print(label, 'estimate=', z.mean(), 's.e.=', stderr, 'expected=', expected)
    print(f'\nFinite model Monte Carlo {args.samples} samples; seed 20261122:')
    estimate('Excess variance of W', (W-1)**2, q)
    estimate('D1 second moment', x*x, 1)
    estimate('D2 second moment', y*y, 1)
    estimate('Connected D1² D2² (known E D_i²=1)', (x*x-1)*(y*y-1), q)
    c100 = mp.exp(-mp.fsum(mp.log(1 + 100j/g**2) for g in gammas))
    estimate('Re C(100)', np.cos(100*tau), float(mp.re(c100)))
    estimate('Im C(100)', -np.sin(100*tau), float(mp.im(c100)))
