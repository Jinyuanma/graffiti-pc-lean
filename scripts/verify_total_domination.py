#!/usr/bin/env python3
"""Reproduce the finite checks for the isolated-support bounds.

Run with Python 3.10+ and NetworkX 3.x:
    python3 scripts/verify_total_domination.py
"""

from itertools import combinations
from math import inf

import networkx as nx


def brute_force_total_domination_number(graph):
    vertices = tuple(graph)
    neighborhoods = {v: set(graph[v]) for v in vertices}
    for size in range(2, len(vertices) + 1):
        for selected in combinations(vertices, size):
            if len(set().union(*(neighborhoods[v] for v in selected))) == len(vertices):
                return size
    raise AssertionError("The graph has no total dominating set.")


def tree_total_domination_number(tree):
    """Rooted DP indexed by (selected vertex, selected parent)."""
    children = {v: [] for v in tree}
    root = next(iter(tree))
    order = [root]
    for parent, child in nx.bfs_edges(tree, root):
        order.append(child)
        children[parent].append(child)
    costs = {}
    for vertex in reversed(order):
        for selected in range(2):
            # Track whether any selected child has been seen.
            no_child, has_child = selected, inf
            for child in children[vertex]:
                omit = costs[child, 0, selected]
                take = costs[child, 1, selected]
                no_child, has_child = no_child + omit, min(
                    has_child + min(omit, take), no_child + take
                )
            costs[vertex, selected, 0] = has_child
            costs[vertex, selected, 1] = min(no_child, has_child)
    return min(costs[root, 0, 0], costs[root, 1, 0])


def check_support_bounds():
    non_stars = 0
    improved = 0
    for order in range(4, 16):
        for tree in nx.nonisomorphic_trees(order):
            degrees = dict(tree.degree())
            if max(degrees.values()) == order - 1:
                continue
            leaves = {v for v, degree in degrees.items() if degree == 1}
            supports = {next(iter(tree[leaf])) for leaf in leaves}
            isolated = {v for v in supports if supports.isdisjoint(tree[v])}
            q_star = sum(len(set(tree[v]) - leaves) == 1 for v in isolated)
            q = sum(degrees[v] == 2 for v in isolated)
            bound = order - len(leaves) + len(supports) + q_star
            gamma = tree_total_domination_number(tree)
            if order <= 8:
                assert gamma == brute_force_total_domination_number(tree)
            assert 2 * gamma <= bound <= order + q
            non_stars += 1
            improved += q_star < len(isolated)

    assert (non_stars, improved) == (13173, 3279)
    print(f"Both bounds hold on all {non_stars:,} non-star trees of orders 4–15.")
    print(f"The refined bound strictly improves the previous estimate on {improved:,} trees.")


if __name__ == "__main__":
    check_support_bounds()
