"""Check Young's upper bound sharply for specified odd n, using finite fields.

See PolygonMedianBound.md and OEIS A320422. Distinct images of intersection
parameters modulo a prime certify distinct actual intersections. All products
below use factors of absolute value at most 2*p, with p less than 600,000,000.
"""
import argparse
from collections import Counter
from fractions import Fraction

import numpy as np
from sympy import isprime, primitive_root


def prime_for(n, start):
    for multiplier in range((start - 1) // n + 1, 599_999_999 // n):
        prime = multiplier * n + 1
        if isprime(prime):
            return prime
    raise ArithmeticError('No suitable prime in the int64 range')


def inverse_array(values, prime):
    result = np.ones_like(values)
    exponent = prime - 2
    while exponent:
        if exponent % 2:
            result = (result * values) % prime
        values = (values * values) % prime
        exponent //= 2
    return result


def parameter_residues(n, prime, chord, start, edge, vertex, midpoint):
    v0 = vertex[0]
    direction = midpoint[chord] - v0
    starts = vertex[start] - v0
    directions = midpoint[edge] - vertex[start]
    numerator = (starts[:, 0] * directions[:, 1] - starts[:, 1] * directions[:, 0]) % prime
    denominator = (direction[0] * directions[:, 1] - direction[1] * directions[:, 0]) % prime
    if np.any(denominator == 0):
        raise ZeroDivisionError('prime divides a crossing denominator')
    return numerator * inverse_array(denominator, prime) % prime


def coordinates(n, p):
    root = pow(int(primitive_root(p)), (p - 1) // n, p)
    powers = np.array([pow(root, i, p) for i in range(n)], dtype=np.int64)
    assert len(set(powers)) == n
    z = np.column_stack((powers, powers[-np.arange(n)]))
    return 2 * z % p, (z + np.roll(z, -1, axis=0)) % p


def certified_lower_bound(n, primes):
    data = [(p, *coordinates(n, p)) for p in primes]
    i, e = np.indices((n, n))
    legal = (i != 0) & (i != e) & (i != (e + 1) % n)
    counts = Counter()
    for j in range(1, n - 1):
        cross = legal & (e != j) & ((i <= j) != (e < j))
        start, edge = i[cross], e[cross]
        assert len(start) == 2 * j * (n - 1 - j)
        signatures = [parameter_residues(n, p, j, start, edge, v, m) for p, v, m in data]
        if len(signatures) == 1:
            _, sizes = np.unique(signatures[0], return_counts=True)
        else:
            _, sizes = np.unique(np.column_stack(signatures), axis=0, return_counts=True)
        degree, frequency = np.unique(sizes + 1, return_counts=True)
        counts.update({int(d): int(f) for d, f in zip(degree, frequency)})
    return 1 + n * (n - 2) + sum(Fraction(n * f * (d - 1), d) for d, f in counts.items())


def certify(n):
    if n < 3 or n % 2 == 0:
        raise ValueError('The certificate requires odd n >= 3')
    k = (n - 1) // 2
    upper, remainder = divmod(k * n * (4 * k * k - 3 * k + 5), 3)
    assert remainder == 0
    primes = []
    start = 200_000_000
    for _ in range(9):
        p = prime_for(n, start)
        start = p + 20000
        try:
            lower = certified_lower_bound(n, [*primes, p])
        except ZeroDivisionError:
            continue
        primes.append(p)
        assert lower <= upper
        if lower == upper:
            return upper, primes
        if len(primes) >= 3:
            break
    raise ArithmeticError(f'n={n}: lower bound did not meet upper bound')


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('first', type=int)
    parser.add_argument('last', type=int)
    args = parser.parse_args()
    if args.first > args.last or args.last % 2 != 1:
        parser.error('use a nonempty interval with odd endpoints')
    results = []
    for sides in range(args.first, args.last + 1, 2):
        faces, primes = certify(sides)
        results.append((sides, faces, primes))
        if sides == args.first or sides % 20 == 1 or sides == args.last:
            print(f'n={sides} faces={faces} primes={primes}', flush=True)
    print(f'Certified all {len(results)} sizes from {args.first} through {args.last}.', flush=True)
