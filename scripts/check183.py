"""Brute-force check of Graffiti.pc 183 and the DeLaVina-Waller bounds it relies on.

L_s + b >= Delta(G^2) + 2 rad(G^2)      (Conjecture 183)
L_s + b >= n + 1                          (DW, used in the proof)
L_s + b >= n + 2 if G has an induced claw (DW, used in the proof)
"""
import itertools, random, sys
import networkx as nx


def adj_masks(G, nodes):
    idx = {v: i for i, v in enumerate(nodes)}
    m = [0] * len(nodes)
    for u, v in G.edges():
        m[idx[u]] |= 1 << idx[v]
        m[idx[v]] |= 1 << idx[u]
    return m


def connected_mask(S, adj):
    if S == 0:
        return False
    start = S & -S
    seen, frontier = start, start
    while frontier:
        nxt = 0
        f = frontier
        while f:
            b = f & -f
            f ^= b
            nxt |= adj[b.bit_length() - 1]
        nxt &= S & ~seen
        seen |= nxt
        frontier = nxt
    return seen == S


def bipartite_mask(S, adj):
    color = {}
    rem = S
    while rem:
        s = (rem & -rem).bit_length() - 1
        color[s] = 0
        stack = [s]
        rem &= ~(1 << s)
        while stack:
            u = stack.pop()
            nb = adj[u] & S
            while nb:
                b = nb & -nb
                nb ^= b
                w = b.bit_length() - 1
                if w in color:
                    if color[w] == color[u]:
                        return False
                else:
                    color[w] = 1 - color[u]
                    rem &= ~(1 << w)
                    stack.append(w)
    return True


def invariants(G):
    nodes = list(G.nodes())
    n = len(nodes)
    adj = adj_masks(G, nodes)
    full = (1 << n) - 1
    closed = [adj[i] | (1 << i) for i in range(n)]
    gc = n
    b = 0
    for S in range(1, full + 1):
        k = bin(S).count("1")
        if k > b and bipartite_mask(S, adj):
            b = k
        if k < gc:
            dom = 0
            s = S
            while s:
                x = s & -s
                s ^= x
                dom |= closed[x.bit_length() - 1]
            if dom == full and connected_mask(S, adj):
                gc = k
    Ls = 2 if n == 2 else n - gc
    dist = dict(nx.all_pairs_shortest_path_length(G))
    sq_deg = max(sum(1 for w in nodes if w != v and dist[v][w] <= 2) for v in nodes)
    rad = min(max(dist[v].values()) for v in nodes)
    rad2 = (rad + 1) // 2
    claw = False
    for c in nodes:
        for a, bb, d in itertools.combinations(list(G[c]), 3):
            if not (G.has_edge(a, bb) or G.has_edge(a, d) or G.has_edge(bb, d)):
                claw = True
                break
        if claw:
            break
    return n, Ls, b, sq_deg, rad2, claw


bad = []
count = 0


def check(G, tag):
    global count
    if G.number_of_nodes() < 2 or not nx.is_connected(G):
        return
    count += 1
    n, Ls, b, d2, r2, claw = invariants(G)
    if Ls + b < d2 + 2 * r2:
        bad.append(("183", tag, nx.to_graph6_bytes(G, header=False)))
    if Ls + b < n + 1:
        bad.append(("DW n+1", tag, nx.to_graph6_bytes(G, header=False)))
    if claw and Ls + b < n + 2:
        bad.append(("DW claw n+2", tag, nx.to_graph6_bytes(G, header=False)))


# 1) every graph on <= 7 vertices
for G in nx.graph_atlas_g():
    check(G, "atlas")
print("atlas graphs checked:", count, flush=True)

# 2) random graphs, line graphs (claw-free), and blown-up odd cycles
rng = random.Random(183)
for _ in range(int(sys.argv[1]) if len(sys.argv) > 1 else 3000):
    n = rng.randint(8, 12)
    p = rng.choice([0.15, 0.2, 0.25, 0.3, 0.4, 0.5, 0.7])
    check(nx.gnp_random_graph(n, p, seed=rng.randrange(1 << 30)), "gnp")
    H = nx.gnp_random_graph(rng.randint(5, 9), rng.choice([0.25, 0.35, 0.5]), seed=rng.randrange(1 << 30))
    L = nx.convert_node_labels_to_integers(nx.line_graph(H))
    if 2 <= L.number_of_nodes() <= 13:
        check(L, "line")
for ell in (5, 7, 9, 11):
    for _ in range(40):
        sizes = [1] * ell
        for _ in range(rng.randint(0, 13 - ell)):
            sizes[rng.randrange(ell)] += 1
        G = nx.Graph()
        groups = []
        k = 0
        for s in sizes:
            groups.append(list(range(k, k + s)))
            k += s
        for i, g in enumerate(groups):
            G.add_edges_from(itertools.combinations(g, 2))
            G.add_nodes_from(g)
            G.add_edges_from((u, w) for u in g for w in groups[(i + 1) % ell])
        check(G, f"blowup C{ell}")
print("total graphs checked:", count)
print("violations:", len(bad))
for x in bad[:20]:
    print(x)
