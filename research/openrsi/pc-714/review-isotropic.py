"""Independently replay exact identities used in the PC-714 isotropic audit."""

import sympy as sp


def main():
    r = sp.Symbol("r", positive=True)
    mu = sp.Symbol("mu", real=True)
    angular_weight = (1 - mu**2) / 4

    sphere_average = sp.integrate(angular_weight * sp.cos(r * mu), (mu, -1, 1))
    closed_form = (sp.sin(r) - r * sp.cos(r)) / r**3
    quadrature_residual = sp.simplify(sphere_average - closed_form)
    assert quadrature_residual == 0
    assert sp.integrate(angular_weight, (mu, -1, 1)) == sp.Rational(1, 3)
    print(f"Sphere integral minus F(r) for r > 0: {quadrature_residual}")
    print("F(0) from the integral: 1/3")

    gap = closed_form - closed_form.subs(r, sp.sqrt(2) * r)
    gap_series = sp.series(gap, r, 0, 8)
    leading_coefficient = sp.limit(gap / r**2, r, 0, dir="+")
    assert leading_coefficient == sp.Rational(1, 30)
    print(f"Longitudinal derivative gap series: {gap_series}")
    print(f"Limit of gap/r**2 as r -> 0+: {leading_coefficient}")

    x, z = sp.symbols("x z", real=True)
    plus = sp.Matrix([sp.sin(z), sp.sin(x) + sp.sin(x + z), 0])
    minus = sp.Matrix([sp.sin(z), sp.sin(x) - sp.sin(x + z), 0])
    translated_plus = plus.xreplace({x: x + sp.pi, z: z + sp.pi})
    reversal_residual = (minus + translated_plus).applyfunc(sp.trigsimp)
    assert reversal_residual == sp.zeros(3, 1)
    print(f"u_minus(X) + u_plus(X + (pi, 0, pi)): {list(reversal_residual)}")

    h_x, h_z = sp.symbols("h_x h_z", real=True)
    trace_derivative_gap = sp.cos(h_x) - sp.cos(h_x + h_z)
    laplacian_at_zero = (
        sp.diff(trace_derivative_gap, h_x, 2) + sp.diff(trace_derivative_gap, h_z, 2)
    ).subs({h_x: 0, h_z: 0})
    enstrophy_derivative_gap = -laplacian_at_zero / 2
    assert enstrophy_derivative_gap == -sp.Rational(1, 2)
    assert enstrophy_derivative_gap == -15 * leading_coefficient
    print(f"Enstrophy derivative gap from the periodic trace: {enstrophy_derivative_gap}")


if __name__ == "__main__":
    main()
