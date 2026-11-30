import GraffitiPC.TotalDomination.SupportBound

/-! The upper bound obtained by counting isolated degree-two support vertices. -/

namespace GraffitiPC

open SimpleGraph
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Isolated support vertices of degree two. -/
def isolatedDegreeTwoSupports (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  (isolatedSupports G) ∩ degreeTwoVertices G

namespace TotalDomination

theorem degree_two_support_bound
    (hT : G.IsTree) (hn : 3 ≤ Fintype.card V)
    (hNoStar : ¬ ∃ v, ∀ w ≠ v, G.Adj v w) :
    2 * totalDominationNumber G ≤ Fintype.card V + (isolatedDegreeTwoSupports G).card := by
  classical
  let L := leaves G
  let S := supports G
  let Q := isolatedSupportsWithOneNonLeafNeighbor G
  let q := isolatedDegreeTwoSupports G
  let E := Q \ q
  let B := fun v => G.neighborFinset v ∩ L
  have hsub : E ⊆ S := by
    intro v hv
    exact isolatedSupports_subset_supports G (Finset.filter_subset _ _ (Finset.mem_sdiff.mp hv).1)
  have hdis (x : V) (hx : x ∈ S) (y : V) (hy : y ∈ S) (hne : x ≠ y) :
      Disjoint (B x) (B y) := by
    apply Finset.disjoint_left.mpr
    intro v hvx hvy
    obtain ⟨ha, hL⟩ := Finset.mem_inter.mp hvx
    obtain ⟨hb, _⟩ := Finset.mem_inter.mp hvy
    exact hne (leaf_unique hL ((G.mem_neighborFinset _ _).mp ha).symm
      ((G.mem_neighborFinset _ _).mp hb).symm)
  have hleaf (v : V) (hv : v ∈ S) : 1 ≤ (B v).card := by
    obtain ⟨w, hw, ha⟩ := (Finset.mem_filter.mp hv).2
    exact Finset.card_pos.mpr ⟨w, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ha, hw⟩⟩
  have hdeg (v : V) (hv : v ∈ E) : 2 ≤ (B v).card := by
    obtain ⟨hvQ, hvq⟩ := Finset.mem_sdiff.mp hv
    have he : v ∈ isolatedSupports G ∧ (nonLeafNeighbors G v).card = 1 := by
      simpa only [Q, isolatedSupportsWithOneNonLeafNeighbor, Finset.mem_filter] using hvQ
    have hd : G.degree v ≠ 2 := fun h =>
      hvq (Finset.mem_inter.mpr ⟨he.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩)
    have hcov : B v ∪ nonLeafNeighbors G v = G.neighborFinset v := by
      ext w
      by_cases hw : w ∈ L <;> simp [B, nonLeafNeighbors, L, hw, G.mem_neighborFinset]
    have hdis : Disjoint (B v) (nonLeafNeighbors G v) := by
      apply Finset.disjoint_left.mpr
      intro w hw hN
      exact (Finset.mem_filter.mp hN).2.2 (Finset.mem_inter.mp hw).2
    have hc := Finset.card_union_of_disjoint hdis
    rw [hcov, G.card_neighborFinset_eq_degree, he.2] at hc
    have hl := hleaf v (hsub hv)
    omega
  have hcard : S.card + E.card ≤ L.card := by
    have hcount : (∑ v ∈ S, (B v).card) ≤ L.card := by
      rw [← Finset.card_biUnion hdis]
      apply Finset.card_le_card
      intro v hv
      obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp hv
      exact (Finset.mem_inter.mp hx).2
    have hp (v : V) (hv : v ∈ S) : 1 + (if v ∈ E then 1 else 0) ≤ (B v).card := by
      by_cases h : v ∈ E
      · simpa [h] using hdeg v h
      · simpa [h] using hleaf v hv
    have hs := Finset.sum_le_sum hp
    have hf : S.filter (· ∈ E) = E := by ext x; simp [and_iff_right_of_imp (hsub (a := x))]
    rw [Finset.sum_add_distrib, Finset.sum_boole, hf] at hs
    simp at hs
    omega
  have hQ : Q.card ≤ E.card + q.card := Finset.card_le_card_sdiff_add_card
  have hγ := totalDominationNumber_support_bound hT hn hNoStar
  change 2 * totalDominationNumber G + L.card ≤ Fintype.card V + S.card + Q.card at hγ
  change 2 * totalDominationNumber G ≤ Fintype.card V + q.card
  omega

end TotalDomination

end GraffitiPC
