#!/usr/bin/env python3
"""Verify the PC-714 periodic covariance and its time derivative exactly."""

from collections import defaultdict
from fractions import Fraction


Mode = tuple[int, int, int]
Coefficients = dict[Mode, Fraction]
Velocity = tuple[Coefficients, Coefficients, Coefficients]
Tensor = tuple[tuple[Coefficients, ...], ...]

X = (1, 0, 0)
Z = (0, 0, 1)
XZ = (1, 0, 1)
COMPONENTS = "xyz"


def opposite(mode: Mode) -> Mode:
    x, y, z = mode
    return -x, -y, -z


def sine(mode: Mode, amplitude: int = 1) -> Coefficients:
    """Store the coefficients after factoring i out of each sine mode."""
    return {mode: Fraction(-amplitude, 2), opposite(mode): Fraction(amplitude, 2)}


def cosine(mode: Mode, amplitude: Fraction) -> Coefficients:
    return {mode: amplitude / 2, opposite(mode): amplitude / 2}


def add(*series: Coefficients) -> Coefficients:
    result = defaultdict(Fraction)
    for coefficients in series:
        for mode, coefficient in coefficients.items():
            result[mode] += coefficient
    return {mode: coefficient for mode, coefficient in result.items() if coefficient}


def spatial_derivative(series: Coefficients, axis: int) -> Coefficients:
    """Differentiate i times a stored coefficient, producing a real coefficient."""
    return {
        mode: -mode[axis] * coefficient
        for mode, coefficient in series.items()
        if mode[axis]
    }


def divergence(velocity: Velocity) -> Coefficients:
    return add(*(spatial_derivative(series, axis) for axis, series in enumerate(velocity)))


def negative_advection(velocity: Velocity) -> Velocity:
    """Convolve -u_j with ∂_j u_i, retaining the common i factor."""
    result = []
    for component in velocity:
        total = defaultdict(Fraction)
        for axis, advector in enumerate(velocity):
            gradient = spatial_derivative(component, axis)
            for left_mode, left in advector.items():
                for right_mode, right in gradient.items():
                    mode = tuple(a + b for a, b in zip(left_mode, right_mode))
                    total[mode] -= left * right
        result.append({mode: coefficient for mode, coefficient in total.items() if coefficient})
    return tuple(result)


def laplacian(velocity: Velocity) -> Velocity:
    return tuple(
        {mode: -sum(n * n for n in mode) * coefficient for mode, coefficient in series.items()}
        for series in velocity
    )


def correlation(left: Coefficients, right: Coefficients) -> Coefficients:
    """Average left(X) right(X+h), leaving a Fourier series in h."""
    return {
        mode: -left[opposite(mode)] * coefficient
        for mode, coefficient in right.items()
        if opposite(mode) in left
    }


def tensor(left: Velocity, right: Velocity) -> Tensor:
    return tuple(tuple(correlation(a, b) for b in right) for a in left)


def tensor_derivative(initial: Velocity, derivative: Velocity) -> Tensor:
    return tuple(
        tuple(
            add(correlation(a_dt, b), correlation(a, b_dt))
            for b, b_dt in zip(initial, derivative)
        )
        for a, a_dt in zip(initial, derivative)
    )


def diagonal(x: Coefficients, y: Coefficients) -> Tensor:
    return ((x, {}, {}), ({}, y, {}), ({}, {}, {}))


def trace_at_pi_z(matrix: Tensor) -> Fraction:
    terms = (
        coefficient * (-1 if mode[2] % 2 else 1)
        for i, row in enumerate(matrix)
        for mode, coefficient in row[i].items()
    )
    return sum(terms, Fraction())


def print_tensor(label: str, matrix: Tensor) -> None:
    print(label)
    print("  Entries are lists of (wavevector, cosine coefficient).")
    for i, row in enumerate(matrix):
        for j, entry in enumerate(row):
            paired_modes = []
            for mode, coefficient in sorted(entry.items()):
                assert entry[opposite(mode)] == coefficient
                if mode > opposite(mode):
                    paired_modes.append((mode, str(2 * coefficient)))
            print(f"  {COMPONENTS[i]}{COMPONENTS[j]} {paired_modes}")


def main() -> None:
    half = Fraction(1, 2)
    expected_covariance = diagonal(cosine(Z, half), add(cosine(X, half), cosine(XZ, half)))
    expected_diffusion = diagonal(
        cosine(Z, Fraction(-1)), add(cosine(X, Fraction(-1)), cosine(XZ, Fraction(-2)))
    )

    covariance = {}
    for sign in (1, -1):
        initial = (sine(Z), add(sine(X), sine(XZ, sign)), {})
        advection = negative_advection(initial)
        diffusion = laplacian(initial)
        assert divergence(initial) == divergence(advection) == divergence(diffusion) == {}

        covariance[sign] = tensor(initial, initial)
        assert covariance[sign] == expected_covariance

        differentiated_advection = tensor_derivative(initial, advection)
        differentiated_diffusion = tensor_derivative(initial, diffusion)
        expected_advection = diagonal({}, add(cosine(X, sign * half), cosine(XZ, -sign * half)))
        assert differentiated_advection == expected_advection
        assert differentiated_diffusion == expected_diffusion

        slope = trace_at_pi_z(differentiated_diffusion)
        intercept = trace_at_pi_z(differentiated_advection)
        assert (slope, intercept) == (2, sign)
        print_tensor(f"Advection part of dC/dt at t=0, sign {sign:+}", differentiated_advection)
        separator = "+" if intercept > 0 else "-"
        print(f"  d(tr C)/dt at h=(0,0,pi): {slope}*nu {separator} {abs(intercept)}")

    assert covariance[1] == covariance[-1]
    print_tensor("C at t=0 for both signs and every separation", covariance[1])
    print_tensor("Coefficient of nu in dC/dt at t=0 for both signs", expected_diffusion)
    print("All exact Fourier tensor and phase assertions passed.")


if __name__ == "__main__":
    main()
