# Graffiti.pc Conjectures 183–185 and 235 in Lean 4

[![Lean](https://github.com/Jinyuanma/graffiti-pc-lean/actions/workflows/lean.yml/badge.svg)](https://github.com/Jinyuanma/graffiti-pc-lean/actions/workflows/lean.yml)

This repository gives Lean-checked proofs of Conjectures 183 and 235 and
Lean-checked counterexamples to Conjectures 184 and 185 from
[*Written on the Wall II*](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/).
Import `GraffitiPC` to use all four results.

| Conjecture | Result | Lean entry point |
|---|---|---|
| 183 | Proof | [`graffiti_pc_183`](GraffitiPC/Main.lean) |
| 184 | Counterexample | [`graffiti_pc_184_counterexample`](GraffitiPC/Main.lean) |
| 185 | Counterexample | [`graffiti_pc_185_counterexample`](GraffitiPC/Main.lean) |
| 235 | Proof | [`graffiti_pc_235`](GraffitiPC/Proof235/Final.lean) |

The [paper PDF](paper/graffiti_pc_183_185.pdf) and
[LaTeX source](paper/graffiti_pc_183_185.tex) cover 183–185.

Conjectures 183–185 ask whether the inequality

$$L_s(G)+b(G)\ge\Delta(H)+2d$$

holds for every finite simple connected graph $G$ of order at least two,
where $H=G^2$. The graph square joins distinct vertices at $G$-distance one
or two. Here $L_s(G)$ is the maximum number of leaves in a spanning tree,
$b(G)$ is the maximum order of an induced bipartite subgraph, and
$\Delta(H)$ is the maximum degree of $H$. All three results use the same
[Lean definitions](GraffitiPC/Defs.lean) of $G^2$, $L_s(G)$, and $b(G)$.

## Conjecture 183 — proved

The distance term $d$ is the radius of $H$. Lean proves the inequality
for every graph in the stated class.

**Lean theorem** [`GraffitiPC.graffiti_pc_183`](GraffitiPC/Main.lean).

The proof starts from the DeLaViña–Waller bounds on $L_s(G)+b(G)$ and reduces
to a claw-free graph with a single vertex at distance three from a suitable
centre. It finds a dominating induced odd cycle and uses the possible
attachments to exclude the remaining case. See §1 of the paper and
the [proof modules](GraffitiPC/Proof183/).

## Conjecture 184 — refuted

The distance term $d$ is the average of $d_H(u,v)$ over all ordered pairs
with $u$ peripheral and $v\ne u$. A vertex is peripheral if its eccentricity
is the diameter of $H$.

**Lean theorem** [`GraffitiPC.graffiti_pc_184_counterexample`](GraffitiPC/Main.lean).

On the [common counterexample](#shared-counterexample-to-184-and-185),
each peripheral vertex has 32 of the other 53 vertices at distance two.
The mean is $1+32/53=85/53$, so the conjectured right-hand side is
$56+11/53$, greater than $L_s(G)+b(G)=56$.

## Conjecture 185 — refuted

The distance term $d$ is the average of $d_H(u,v)$ over all distinct vertex
pairs. Ordered and unordered pairs give the same mean.

**Lean theorem** [`GraffitiPC.graffiti_pc_185_counterexample`](GraffitiPC/Main.lean).

On the [common counterexample](#shared-counterexample-to-184-and-185),
768 of the $\binom{54}{2}$ unordered vertex pairs are at distance two.
The mean is $1+768/\binom{54}{2}=733/477$, so the conjectured right-hand
side is $56+35/477$, greater than $L_s(G)+b(G)=56$.

## If each vertex is also paired with itself

Some authors average distance over all $n^2$ ordered pairs, so each vertex
also counts once at distance zero from itself. The same graph refutes both
conjectures under this convention as well.

| Conjecture | Mean $d$ with self-pairs | Right-hand side | Lean theorem |
|---|---|---|---|
| 184 | $85/54$ | $56+4/27$ | [`graffiti_pc_184_counterexample_with_self`](GraffitiPC/Main.lean) |
| 185 | $733/486$ | $56+4/243$ | [`graffiti_pc_185_counterexample_with_self`](GraffitiPC/Main.lean) |

## Shared counterexample to 184 and 185

Partition a central clique of order six into three pairs. For each pair,
add an outer clique of order 16 and split it into two halves of size eight.
Join each half to its own vertex in the associated central pair.
There are no edges between outer cliques. The graph has 54 vertices.

Every connected dominating set must use at least two vertices from
each group consisting of a central pair and its outer clique. The central
clique is a connected dominating set, so the minimum size is six and
$L_s(G)=54-6=48$. An induced bipartite subgraph can use at most two vertices
from each of the four cliques. An induced four-cycle in one group and an
edge in each of the other two outer cliques attain the bound, so $b(G)=8$.

In $H$, each central vertex is adjacent to every other vertex, giving
$\Delta(H)=53$. A distinct pair has distance two exactly when its vertices
lie in different outer cliques. The 48 outer vertices form the periphery.

See Appendix A of the paper and the [counterexample modules](GraffitiPC/Counterexample/).
The Lean theorem
[`GraffitiPC.graffiti_pc_184_185_common_counterexample`](GraffitiPC/Main.lean)
certifies that one graph on `Fin 54` violates both inequalities under
both averaging conventions.

## Conjecture 235 — proved

For every finite simple connected graph $G$ with at least two vertices,

$$\gamma_t(G)\ge\tfrac{2}{3}\operatorname{ecc}_G(B)+\chi_{\mathrm{bipartite}}(G).$$

Here $B$ is the set of vertices of maximum eccentricity and
$\operatorname{ecc}_G(B)$ is the largest distance from a vertex to its
nearest vertex in $B$. The total domination number $\gamma_t(G)$ is the
smallest size of a set containing a neighbor of every vertex, including
each vertex in the set itself. The indicator is one when $G$ admits a
proper two-colouring and zero otherwise.

The Lean proof derives the three-vertex distance inequality of Henning and
Yeo by enlarging a total dominating set of size $k$ to a connected set of
at most $2k-2$ vertices. For $e=\operatorname{ecc}_G(B)>0$, choose a vertex
at distance $e$ from $B$ and the two endpoints of a diameter. The two
distances to those endpoints are at least $e$, and the diameter is strictly
greater than $e$ because the chosen vertex is outside $B$. This gives
$3e+1\le 4k$ for any total dominating set. The bound also holds for $e=0$,
since $k\ge 2$.

The integer bounds give the conjectured inequality except for two
bipartite cases. For $e=2$, a total dominating edge would put every vertex
within one step of the periphery. For $e=5$, each diametral endpoint
requires two members of the total dominating set within two steps.
The pairs are disjoint, and a neighbor of the vertex at distance five from
$B$ lies outside both pairs, so $k\ge 5$.

[Lean proof modules](GraffitiPC/Proof235/) ·
[Catalogue entry, p. 136](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/wowiiaii.pdf#page=136)

## Reproduce the checks

With [elan](https://github.com/leanprover/elan) installed, run the following.

```bash
git clone https://github.com/Jinyuanma/graffiti-pc-lean.git
cd graffiti-pc-lean
lake exe cache get
lake build
lake env lean scripts/Axioms.lean
```

The project pins Lean and Mathlib to `v4.19.0`. The proofs and the
counterexamples depend only on `propext`, `Classical.choice`, and `Quot.sound`.
GitHub Actions builds the project and checks those dependencies.

## References

- E. DeLaViña, *Written on the Wall II: Conjectures of Graffiti.pc*.
  [Conjectures 183–185, pp. 107–108](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/wowiiaii.pdf#page=107)
- E. DeLaViña and B. Waller, *Spanning Trees with Many Leaves and Average
  Distance*, Electronic Journal of Combinatorics 15 (2008), R33.
  [doi:10.37236/757](https://doi.org/10.37236/757)
- M. A. Henning and A. Yeo, *A new lower bound for the total domination number
  in graphs proving a Graffiti.pc Conjecture*, Discrete Applied Mathematics
  173 (2014), 45–52.
  [doi:10.1016/j.dam.2014.03.013](https://doi.org/10.1016/j.dam.2014.03.013)
- V. Bouquet and C. Picouleau, *The Minimum Dominating Set problem is
  polynomial for (claw, P₈)-free graphs*.
  [arXiv:2001.07554](https://arxiv.org/abs/2001.07554)

## Credits and license

Jinyuanma prepared the proof and Lean formalization of 183 with GPT-6.2-sol
(OpenAI) and Claude Opus 5.5 (Anthropic), and the counterexamples and Lean
formalizations of 184 and 185 and the proof and formalization of 235
with Codex (OpenAI).
[Apache License 2.0](LICENSE).

## 中文简介

第 183、235 题已证明。第 184、185 题由同一个 54 顶点图证伪，两种平均距离约定都适用。
第 235 题给出有限连通图的总支配数下界。四项结果均通过 Lean 4 检查。
[183–185 的 Lean 定理](GraffitiPC/Main.lean) · [235 的 Lean 定理](GraffitiPC/Proof235/Final.lean) ·
[183–185 的论文 PDF](paper/graffiti_pc_183_185.pdf)
