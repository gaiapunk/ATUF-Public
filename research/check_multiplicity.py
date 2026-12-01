"""Check the ATUF 1 repeated-root energy formula using rational Gram matrices."""
from fractions import Fraction
from math import comb, factorial


def minimum_energy(degree, multiplicity):
    coefficients = [(-1)**j * comb(multiplicity, j) for j in range(multiplicity + 1)]
    size = degree + 1
    width = size + multiplicity
    columns = [([0] * j + coefficients + [0] * (width-j-len(coefficients))) for j in range(size)]
    gram = [[Fraction(sum(x*y for x, y in zip(a, b, strict=True))) for b in columns] for a in columns]
    for pivot in range(1, size):
        # Eliminate the free polynomial coefficients. The constant coefficient is fixed at one.
        for row in (0, *range(pivot + 1, size)):
            multiplier = gram[row][pivot] / gram[pivot][pivot]
            for col in (0, *range(pivot + 1, size)):
                gram[row][col] -= multiplier * gram[pivot][col]
    return gram[0][0] - 1


if __name__ == '__main__':
    checked = 0
    for multiplicity in range(1, 9):
        for degree in range(9):
            expected = Fraction(factorial(degree)*factorial(degree+2*multiplicity),
                                factorial(degree+multiplicity)**2) - 1
            actual = minimum_energy(degree, multiplicity)
            if actual != expected:
                raise ArithmeticError((degree, multiplicity, actual, expected))
            checked += 1
    print(f'{checked} exact repeated-root controls passed')
