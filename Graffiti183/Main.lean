import Graffiti183.Final

/-!
# Graffiti.pc Conjecture 183

For every finite simple connected graph `G` on at least two vertices,

  `L_s(G) + b(G) ≥ Δ(G²) + 2·rad(G²)`,

where `L_s` is the maximum number of leaves of a spanning tree, `b` the
maximum order of an induced bipartite subgraph, and `Δ(G²)`, `rad(G²)` the
maximum degree and the radius of the square of `G`.  The invariants are
defined in `Graffiti183.Defs`; the radius is Mathlib's `SimpleGraph.radius`
(with values in `ℕ∞`).
-/

namespace Graffiti183

open Classical

/-- **Graffiti.pc Conjecture 183.** -/
theorem graffiti_pc_183 {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.Connected)
    (hn : 2 ≤ Fintype.card V) :
    ((square G).maxDegree : ℕ∞) + 2 * (square G).radius ≤ (maxLeaf G + bipNum G : ℕ) :=
  bound_of_not_core hG hn core_false

end Graffiti183
