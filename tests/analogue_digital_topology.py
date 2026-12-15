#!/usr/bin/env python3
"""Exact millivolt fixture for guarded graph digitization and chart gluing."""
from itertools import product


RING = ((0, 1), (1, 2), (2, 3), (3, 0))


def digitize(reads: dict[int, int], threshold: int) -> dict[int, bool]:
    return {site: voltage <= threshold for site, voltage in reads.items()}


def glue(charts: tuple[dict[int, bool], ...]) -> dict[int, bool]:
    labels: dict[int, bool] = {}
    for chart in charts:
        for site, state in chart.items():
            if site in labels and labels[site] != state:
                raise ValueError(f"incompatible overlap at site {site}")
            labels[site] = state
    return labels


def components(labels: dict[int, bool]) -> int:
    todo = {site for site, state in labels.items() if state}
    count = 0
    while todo:
        count += 1
        stack = [todo.pop()]
        while stack:
            x = stack.pop()
            for a, b in RING:
                candidate = b if x == a else a if x == b else None
                if candidate in todo:
                    todo.remove(candidate)
                    stack.append(candidate)
    return count


def schmitt(state: bool, reading: int, low: int, high: int) -> bool:
    if not low < high:
        raise ValueError("thresholds must form a nonempty guard band")
    return False if reading <= low else True if reading >= high else state


def self_check() -> None:
    reference = (200, 800, 300, 700)
    ideal = digitize(dict(enumerate(reference)), 500)
    assert components(ideal) == 2
    for perturbations in product((-100, 0, 100), repeat=4):
        left = {i: reference[i] + perturbations[i] for i in (0, 1, 2)}
        right = {i: reference[i] - perturbations[i] for i in (1, 2, 3)}
        observed = glue((digitize(left, 500), digitize(right, 500)))
        assert observed == ideal and components(observed) == 2
    near = {0: 200, 1: 500, 2: 300, 3: 700}
    lo = digitize(near | {1: 499}, 500)
    hi = digitize(near | {1: 501}, 500)
    assert (components(lo), components(hi)) == (1, 2)
    try:
        glue((lo, hi))
    except ValueError:
        pass
    else:
        raise AssertionError("contradictory overlap must be rejected")
    for state, read in product((False, True), range(401, 600)):
        assert schmitt(state, read, 400, 600) == state
    print("81 exact guarded chart perturbation controls: 2 components unchanged")
    print("1 mV unguarded perturbation control: component count 1 vs 2")
    print("398 Schmitt memory-state controls: guard-band readings retain state")


if __name__ == "__main__":
    self_check()
