#!/usr/bin/env python3
"""Reproduce the finite enumerations in paper/wowii_total_domination.pdf.

Run with Python 3.10+ and NetworkX 3.x:
    python3 scripts/verify_total_domination.py
"""

from itertools import combinations
from math import inf

import networkx as nx


def minimal_total_dominator_sizes(graph):
    """Enumerate the inclusion-minimal total dominating sets of a small graph."""
    vertices = tuple(graph)
    neighborhoods = {v: set(graph[v]) for v in vertices}
    minimal = []
    for size in range(2, len(vertices) + 1):
        for selected in combinations(vertices, size):
            chosen = set(selected)
            if any(previous <= chosen for previous in minimal):
                continue
            if len(set().union(*(neighborhoods[v] for v in chosen))) == len(vertices):
                minimal.append(chosen)
    return {len(chosen) for chosen in minimal}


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


def graphs_through_order_seven():
    """Extend each representative by one vertex with every possible neighborhood."""
    from collections import defaultdict

    representatives = [nx.empty_graph(1)]
    expected_counts = {2: 2, 3: 4, 4: 11, 5: 34, 6: 156, 7: 1044}
    for order in range(2, 8):
        buckets = defaultdict(list)
        new_vertex = order - 1
        for graph in representatives:
            for mask in range(1 << new_vertex):
                candidate = graph.copy()
                candidate.add_node(new_vertex)
                candidate.add_edges_from(
                    (v, new_vertex) for v in range(new_vertex) if (mask >> v) & 1
                )
                degrees = tuple(sorted(dict(candidate.degree()).values()))
                bucket = buckets[degrees]
                if not any(nx.is_isomorphic(candidate, existing) for existing in bucket):
                    bucket.append(candidate)
        representatives = [graph for bucket in buckets.values() for graph in bucket]
        assert len(representatives) == expected_counts[order]
        yield from representatives


def check_well_total_domination():
    eligible = {}
    for graph in graphs_through_order_seven():
        n = len(graph)
        if n < 2 or not nx.is_connected(graph):
            continue
        distances = list(dict(nx.all_pairs_shortest_path_length(graph)).values())
        ecc_sum = sum(max(row.values()) for row in distances)
        max_transmission = max(sum(row.values()) for row in distances)
        if 3 * ecc_sum >= n * max_transmission:
            sizes = minimal_total_dominator_sizes(graph)
            assert len(sizes) == 1, (nx.to_graph6_bytes(graph), sizes)
            eligible.setdefault(n, []).append(tuple(sorted((d for _, d in graph.degree()), reverse=True)))
    assert {n: len(values) for n, values in eligible.items()} == {2: 1, 3: 2, 4: 6, 5: 5, 6: 2}
    for n, sequences in sorted(eligible.items()):
        print(f"321, order {n}: {sorted(sequences)}")


def caterpillar():
    tree = nx.path_graph(13)
    tree.add_edges_from(zip((0, 2, 5, 7, 10, 12), range(13, 19)))
    return tree


def check_trees():
    smaller = 0
    non_stars = 0
    strengthened = 0
    for n in range(3, 19):
        for tree in nx.nonisomorphic_trees(n):
            degrees = dict(tree.degree())
            leaves = {v for v, degree in degrees.items() if degree == 1}
            supports = {next(iter(tree[leaf])) for leaf in leaves}
            isolated = {v for v in supports if not supports.intersection(tree[v])}
            components = nx.number_connected_components(tree.subgraph(supports | leaves))
            diameter = nx.diameter(tree)
            center_set_eccentricity = diameter // 2
            gamma = tree_total_domination_number(tree)
            if n <= 8:
                assert gamma == min(minimal_total_dominator_sizes(tree))
            assert 2 * gamma >= center_set_eccentricity + 2 * len(isolated)
            assert 2 * gamma >= center_set_eccentricity + 2 * components
            leaf_distances = nx.multi_source_dijkstra_path_length(tree, leaves)
            assert gamma * (n - len(leaves)) >= (1 + diameter % 2) * sum(leaf_distances.values())
            smaller += 1
            if 4 <= n <= 15 and max(degrees.values()) < n - 1:
                q_star = sum(len(set(tree[v]) - leaves) == 1 for v in isolated)
                assert 2 * gamma <= n - len(leaves) + len(supports) + q_star
                non_stars += 1
                strengthened += q_star < len(isolated)
    tree = caterpillar()
    assert nx.diameter(tree) == 14 and tree_total_domination_number(tree) == 9
    leaves = {v for v, degree in tree.degree() if degree == 1}
    supports = {next(iter(tree[leaf])) for leaf in leaves}
    assert len(supports) == nx.number_connected_components(tree.subgraph(supports)) == 6
    assert nx.number_connected_components(tree.subgraph(supports | leaves)) == 6
    assert smaller == 205002, smaller
    assert (non_stars, strengthened) == (13173, 3279)
    print(f"358/359: all {smaller} trees of orders 3–18 pass, and the order-19 witness has gamma_t = 9.")
    print("356: all trees of orders 3–18 pass.")
    print(f"Support bound: strict improvement on {strengthened} of {non_stars} non-star trees.")


if __name__ == "__main__":
    check_well_total_domination()
    check_trees()
