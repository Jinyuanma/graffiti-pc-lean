import Graffiti183.Main
import Mathlib.Combinatorics.SimpleGraph.Coloring

/-!
# Sanity checks on the definitions

These lemmas are not used in the proof.  They confirm that the invariants in
the statement mean what they should:

* `InducesBipartite` agrees with Mathlib's two-colourability of the induced
  subgraph `G.induce S`;
* `maxLeaf G` and `bipNum G` are at most the number of vertices, and
  `bipNum G` is attained by some set, so the theorem is not vacuous.
-/

namespace Graffiti183

set_option linter.unusedSectionVars false

open Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

theorem inducesBipartite_iff_colorable (S : Finset V) :
    InducesBipartite G S ↔ (G.induce (S : Set V)).Colorable 2 := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨SimpleGraph.Coloring.mk (fun v => if f v.1 then (0 : Fin 2) else 1) ?_⟩
    intro u w huw
    have := hf u.1 u.2 w.1 w.2 huw
    dsimp only
    split_ifs with h1 h2 h2 <;> simp_all
  · rintro ⟨c⟩
    refine ⟨fun v => if h : v ∈ S then decide (c ⟨v, h⟩ = 0) else false, ?_⟩
    intro u hu w hw huw
    have hne : c ⟨u, hu⟩ ≠ c ⟨w, hw⟩ := c.valid (show (G.induce (S : Set V)).Adj ⟨u, hu⟩ ⟨w, hw⟩
      from huw)
    simp only [dif_pos hu, dif_pos hw]
    intro he
    apply hne
    have h1 := decide_eq_decide.1 he
    have key : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
    rcases key (c ⟨u, hu⟩) with h | h <;> rcases key (c ⟨w, hw⟩) with h' | h' <;>
      simp_all

theorem bipNum_le_card : bipNum G ≤ Fintype.card V :=
  Finset.sup_le fun S _ => Finset.card_le_univ S

theorem exists_bipNum : ∃ S, InducesBipartite G S ∧ S.card = bipNum G := by
  have hne : (Finset.univ.filter (InducesBipartite G)).Nonempty :=
    ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun _ => true, by simp⟩⟩
  obtain ⟨S, hS, hmax⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  exact ⟨S, (Finset.mem_filter.1 hS).2, hmax.symm⟩

theorem leafCount_le_card (T : SimpleGraph V) : leafCount T ≤ Fintype.card V :=
  Finset.card_le_univ _

theorem maxLeaf_le_card : maxLeaf G ≤ Fintype.card V :=
  Finset.sup_le fun T _ => leafCount_le_card T

end Graffiti183
