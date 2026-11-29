import GraffitiPC.Proof258To260.ExternalNeighborhood

/-! Graffiti.pc Conjecture 259 on neighbors of maximum-degree vertices. -/

namespace GraffitiPC

open Classical SimpleGraph

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

namespace Proof258To260

private theorem leaf_vertices_le (hG : G.Connected) (hn : 2 ≤ Fintype.card V) :
    (Finset.univ.filter fun v => G.degree v = 1).card ≤ maxLeaf G := by
  obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
  calc
    _ ≤ (Finset.univ.filter fun v => T.degree v = 1).card := by
      apply Finset.card_le_card
      intro v hv
      simp only [Finset.mem_univ, Finset.mem_filter, true_and] at hv ⊢
      have hl := degree_pos hT.isConnected hn v
      have hu : T.degree v ≤ G.degree v := T.degree_le_of_le hTG
      omega
    _ = leafCount T := (leafCount_eq_card_degree_one T).symm
    _ ≤ maxLeaf G := leafCount_le_maxLeaf hTG hT

private theorem maximumDegreeExternal_le_two (hG : G.Connected)
    (hn : 2 ≤ Fintype.card V) (hL : maxLeaf G = 2) :
    (externalNeighbors G (maximumDegreeVertices G)).card ≤ 2 := by
  have hsub : externalNeighbors G (maximumDegreeVertices G) ⊆
      Finset.univ.filter fun v => G.degree v = 1 := by
    intro v hv
    have hnM := (mem_externalNeighbors.mp hv).1
    have hlt : G.degree v < G.maxDegree := by
      apply lt_of_le_of_ne (G.degree_le_maxDegree v)
      simpa [maximumDegreeVertices] using hnM
    have hΔ : G.maxDegree ≤ 2 := by
      exact G.maxDegree_le_of_forall_degree_le 2 fun u => (degree_le_maxLeaf hG hn u).trans_eq hL
    have hp := degree_pos hG hn v
    simp only [Finset.mem_univ, Finset.mem_filter, true_and]
    omega
  exact (Finset.card_le_card hsub).trans ((leaf_vertices_le hG hn).trans_eq hL)

end Proof258To260

/-- Graffiti.pc Conjecture 259 for finite simple connected graphs of order at least two. -/
theorem graffiti_pc_259 (G : SimpleGraph V) (hG : G.Connected) (hn : 2 ≤ Fintype.card V) :
    (2 * ((externalNeighbors G (maximumDegreeVertices G)).card : ℚ)) / (maxLeaf G : ℚ) ≤ (totalDominationNumber G : ℚ) := by
  apply Proof258To260.ratio_le_totalDomination hG hn
  have hL := Proof258To260.two_le_maxLeaf hG hn
  by_cases h : 3 ≤ maxLeaf G
  · exact externalNeighbors_bound hG hn _ h
  have h2 : maxLeaf G = 2 := by omega
  have hq := Proof258To260.maximumDegreeExternal_le_two hG hn h2
  have hk := Proof258To260.two_le_totalDomination hG hn
  rw [h2, mul_two]
  omega

end GraffitiPC
