import GraffitiPC.Proof183.Final
import GraffitiPC.Counterexample.Bipartite
import GraffitiPC.Counterexample.Distances
import GraffitiPC.Counterexample.Leaves

/-!
# Graffiti.pc Conjectures 183–185

Each conjecture compares `L_s(G) + b(G)` with the maximum degree of the
square of `G` plus twice a distance parameter of that square. The graph
invariants and the two mean distances are defined in `GraffitiPC.Defs`.
-/

namespace GraffitiPC

open Classical

/-! ## Conjecture 183: radius -/

/-- Conjecture 183 holds for every finite simple connected graph on at least two vertices. -/
theorem graffiti_pc_183 {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.Connected)
    (hn : 2 ≤ Fintype.card V) :
    ((square G).maxDegree : ℕ∞) + 2 * (square G).radius ≤ (maxLeaf G + bipNum G : ℕ) :=
  bound_of_not_core hG hn core_false

private theorem commonCounterexample :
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

/-! ## Conjecture 184: mean distance from the periphery -/

/-- A connected graph on 42 vertices refutes Conjecture 184. -/
theorem graffiti_pc_184_counterexample :
    ∃ G : SimpleGraph (Fin 42), G.Connected ∧
      ((maxLeaf G + bipNum G : ℕ) : ℚ) <
        ((square G).maxDegree : ℚ) + 2 * peripheryAverageDistance (square G) := by
  obtain ⟨G, hG, h184, _⟩ := commonCounterexample
  exact ⟨G, hG, h184⟩

/-! ## Conjecture 185: mean distance over all distinct pairs -/

/-- A connected graph on 42 vertices refutes Conjecture 185. -/
theorem graffiti_pc_185_counterexample :
    ∃ G : SimpleGraph (Fin 42), G.Connected ∧
      ((maxLeaf G + bipNum G : ℕ) : ℚ) <
        ((square G).maxDegree : ℚ) + 2 * averageDistance (square G) := by
  obtain ⟨G, hG, _, h185⟩ := commonCounterexample
  exact ⟨G, hG, h185⟩

/-! ## Common counterexample -/

/-- One connected graph witnesses the failure of both average-distance inequalities. -/
theorem graffiti_pc_184_185_common_counterexample :
    ∃ G : SimpleGraph (Fin 42), G.Connected ∧
      ((maxLeaf G + bipNum G : ℕ) : ℚ) <
        ((square G).maxDegree : ℚ) + 2 * peripheryAverageDistance (square G) ∧
      ((maxLeaf G + bipNum G : ℕ) : ℚ) <
        ((square G).maxDegree : ℚ) + 2 * averageDistance (square G) :=
  commonCounterexample

end GraffitiPC
