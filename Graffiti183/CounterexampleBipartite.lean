import Graffiti183.CounterexampleGraph
import Graffiti183.Tree
import Mathlib.Data.Fintype.Prod

/-!
# The bipartite number of the counterexample

The graph is partitioned into four cliques, so a proper two-colouring is
injective within each clique and gives at most eight selected vertices.
An induced four-cycle and two isolated edges attain the bound.
-/

namespace Graffiti183.Counterexample

/-- Index the core by zero and the three outer cliques by one, two and three. -/
private def cliqueIndex (v : V) : Fin 4 :=
  if core v then 0 else
    ⟨group v + 1, by
      have hv := v.isLt
      unfold group
      omega⟩

private theorem adj_of_cliqueIndex_eq {u v : V} (hne : u ≠ v)
    (h : cliqueIndex u = cliqueIndex v) : graph.Adj u v := by
  have hval := congrArg Fin.val h
  by_cases hu : core u <;> by_cases hv : core v
  · exact adj_of_core hu hv hne
  · simp [cliqueIndex, hu, hv] at hval
  · simp [cliqueIndex, hu, hv] at hval
  · exact adj_of_outer_group hu hv (by simpa [cliqueIndex, hu, hv] using hval) hne

private theorem card_le_eight {S : Finset V} (hS : InducesBipartite graph S) : S.card ≤ 8 := by
  obtain ⟨colour, hcolour⟩ := hS
  let label := fun u : V => (cliqueIndex u, colour u)
  have hinj : Set.InjOn label S := by
    intro u hu v hv h
    by_contra hne
    exact hcolour u hu v hv (adj_of_cliqueIndex_eq hne (congrArg Prod.fst h))
      (congrArg Prod.snd h)
  simpa using Finset.card_le_card_of_injOn label (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _) hinj

/-- The first two core vertices and vertices (6,12) form the four-cycle. -/
private def bipartiteWitness : Finset V := {0, 1, 6, 12, 18, 19, 30, 31}

private def witnessColour (v : V) : Bool :=
  decide (v ∈ ({1, 6, 19, 31} : Finset V))

/-- The maximum induced bipartite subgraph has exactly eight vertices. -/
theorem bipNum_graph : bipNum graph = 8 := by
  apply le_antisymm
  · classical
    unfold bipNum
    exact Finset.sup_le fun _ hS => card_le_eight (Finset.mem_filter.mp hS).2
  · have hS : InducesBipartite graph bipartiteWitness := by
      refine ⟨witnessColour, ?_⟩
      decide
    have hcard : bipartiteWitness.card = 8 := by decide
    exact hcard ▸ le_bipNum hS

end Graffiti183.Counterexample
