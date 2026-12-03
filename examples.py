"""Exact finite examples from the paper. Run with Python 3.11 or later."""

from fractions import Fraction
from itertools import product


def support(x):
    if not 0 <= x < 1 or x.denominator.bit_count() != 1:
        raise ValueError("Expected a dyadic rational in [0, 1).")
    result = set()
    for position in range(1, x.denominator.bit_length()):
        x *= 2
        if x >= 1:
            result.add(position)
            x -= 1
    return result


def submasks(word):
    return {m for m in range(word + 1) if (m & word) == m}


def check_digits():
    x, y = Fraction(3, 4), Fraction(7, 8)
    assert support(x) == {1, 2} and support(y) == {1, 2, 3}
    shifted = {i + 1 for i in support(x)}
    assert support(y) <= shifted | {1}
    assert len(support(y)) > len(support(x))  # Rules out every zero-filled delay.
    seed = Fraction(5, 16)
    parents = {seed}
    for depth in range(1, 9):
        children = set()
        for parent in parents:
            for first in (0, 1):
                child = (first + parent) / 2
                assert support(child) == ({1} if first else set()) | {i + 1 for i in support(parent)}
                children.add(child)
        assert children == {(k + seed) / 2**depth for k in range(2**depth)}
        parents = children
    print("The positive dyadic witness and all 256 inverse branches at depth eight agree.")


def check_carries():
    width = 7
    modulus = 2**width
    checks = wraps = 0
    for x, y in product(range(modulus), repeat=2):
        total = (x + y) % modulus
        for h in range(1, width - 1):
            for after in range(width - (h + 2) + 1):
                common = (2**(h + 2) - 1) << after
                if (x | y) & common:
                    continue
                kept = (2**h - 1) << (after + 2)
                assert (total & kept) == 0
                checks += 1
                wraps += x + y >= modulus
    assert checks > wraps > 0
    # Runs in different places can vanish in the sum at this word length.
    assert 0b000111 + 0b111000 == 0b111111
    print(f"Verified {checks} common runs in seven-bit arithmetic, including {wraps} after wraparound.")


def check_erasures():
    # Discard the integer weights before prefixing any zeros.
    # Represent all values here in sixteenths.
    for x, y in product(range(16), repeat=2):
        small_sums = {a + b for a in submasks(x) for b in submasks(y)}
        assert submasks((x + y) % 16) <= small_sums
    print("For all 256 pairs of four-bit inputs, each erased output has an exact real-sum representation.")


if __name__ == "__main__":
    check_digits()
    check_carries()
    check_erasures()
