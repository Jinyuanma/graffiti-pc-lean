import Graffiti183.Final
import Graffiti183.CounterexampleBipartite
import Graffiti183.CounterexampleDistances
import Graffiti183.CounterexampleLeaves

/-!
# Graffiti.pc Conjectures 183–185

For every finite simple connected graph `G` on at least two vertices,

  `L_s(G) + b(G) ≥ Δ(G²) + 2·rad(G²)`,

where `L_s` is the maximum number of leaves of a spanning tree, `b` the
maximum order of an induced bipartite subgraph, and `Δ(G²)`, `rad(G²)` the
maximum degree and the radius of the square of `G`.  The invariants are
defined in `Graffiti183.Defs`; the radius is Mathlib's `SimpleGraph.radius`
(with values in `ℕ∞`).

Conjectures 184 and 185 replace the radius by the mean distance from peripheral
vertices and the mean distance over distinct vertex pairs, respectively.
Both inequalities fail on the same connected graph on 42 vertices.
-/

namespace Graffiti183

open Classical

/-- **Graffiti.pc Conjecture 183.** -/
theorem graffiti_pc_183 {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.Connected)
    (hn : 2 ≤ Fintype.card V) :
    ((square G).maxDegree : ℕ∞) + 2 * (square G).radius ≤ (maxLeaf G + bipNum G : ℕ) :=
  bound_of_not_core hG hn core_false

/-- The same connected 42-vertex graph violates both proposed average-distance bounds. -/
theorem graffiti_pc_184_185_common_counterexample :
    ∃ G : SimpleGraph (Fin 42), G.Connected ∧
      ((maxLeaf G + bipNum G : ℕ) : ℚ) <
        ((square G).maxDegree : ℚ) + 2 * peripheryAverageDistance (square G) ∧
      ((maxLeaf G + bipNum G : ℕ) : ℚ) <
        ((square G).maxDegree : ℚ) + 2 * averageDistance (square G) := by
  refine ⟨Counterexample.graph, Counterexample.graph_connected, ?_, ?_⟩
  · rw [Counterexample.maxLeaf_graph, Counterexample.bipNum_graph,
      Counterexample.square_maxDegree, Counterexample.square_peripheryAverageDistance]
    norm_num
  · rw [Counterexample.maxLeaf_graph, Counterexample.bipNum_graph,
      Counterexample.square_maxDegree, Counterexample.square_averageDistance]
    norm_num

/-- **Graffiti.pc Conjecture 184 is false.** -/
theorem graffiti_pc_184_counterexample :
    ∃ G : SimpleGraph (Fin 42), G.Connected ∧
      ((maxLeaf G + bipNum G : ℕ) : ℚ) <
        ((square G).maxDegree : ℚ) + 2 * peripheryAverageDistance (square G) := by
  obtain ⟨G, hG, h184, _⟩ := graffiti_pc_184_185_common_counterexample
  exact ⟨G, hG, h184⟩

/-- **Graffiti.pc Conjecture 185 is false.** -/
theorem graffiti_pc_185_counterexample :
    ∃ G : SimpleGraph (Fin 42), G.Connected ∧
      ((maxLeaf G + bipNum G : ℕ) : ℚ) <
        ((square G).maxDegree : ℚ) + 2 * averageDistance (square G) := by
  obtain ⟨G, hG, _, h185⟩ := graffiti_pc_184_185_common_counterexample
  exact ⟨G, hG, h185⟩

end Graffiti183
