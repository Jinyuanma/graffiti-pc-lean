import GraffitiPC.Proof258To260.ExternalNeighborhood
import GraffitiPC.Proof258To260.DegreeTwo
import GraffitiPC.Proof235.DistanceBound

/-! Graffiti.pc Conjecture 260 on neighbors of peripheral vertices. -/

namespace GraffitiPC

open Classical SimpleGraph
open scoped BigOperators

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

namespace Proof258To260

private theorem isTree_of_degree_le_two_of_leaf (hG : G.Connected)
    (hdeg : ∀ v, G.degree v ≤ 2) {x : V} (hx : G.degree x = 1) : G.IsTree := by
  classical
  have hsum : (∑ v ∈ (Finset.univ : Finset V).erase x, G.degree v) ≤
      2 * (Fintype.card V - 1) := by
    calc
      _ ≤ ∑ _ ∈ (Finset.univ : Finset V).erase x, (2 : ℕ) :=
        Finset.sum_le_sum fun v _ => hdeg v
      _ = _ := by simp [Finset.card_erase_of_mem, mul_comm]
  have herase := Finset.sum_erase_add (Finset.univ : Finset V) (fun v => G.degree v) (Finset.mem_univ x)
  simp only [hx, G.sum_degrees_eq_twice_card_edges] at herase
  have hedge : Fintype.card V ≤ G.edgeFinset.card + 1 := by
    simpa only [Nat.card_eq_fintype_card, edgeFinset_card] using
      hG.card_vert_le_card_edgeSet_add_one
  apply isTree_iff_connected_and_card.mpr
  refine ⟨hG, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card]
  omega

private theorem degree_one_of_peripheral_in_tree (hT : G.IsTree)
    (hn : 2 ≤ Fintype.card V) {x : V} (hx : x ∈ periphery G) : G.degree x = 1 := by
  classical
  have hG := hT.isConnected
  have hxE := (Proof235.mem_periphery_iff x).mp hx
  obtain ⟨y, hy⟩ := G.exists_edist_eq_eccent_of_finite x
  obtain ⟨p, hp, hpLen⟩ := hG.exists_path_of_dist x y
  by_contra hn1
  have hdg := degree_pos hG hn x
  have hs : ∃ z, G.Adj x z ∧ z ≠ p.snd := by
    by_contra! h
    have hsub : G.neighborFinset x ⊆ {p.snd} := by
      intro z hz
      exact Finset.mem_singleton.mpr (h z ((G.mem_neighborFinset x z).mp hz))
    have hcard := Finset.card_le_card hsub
    rw [card_neighborFinset_eq_degree, Finset.card_singleton] at hcard
    omega
  obtain ⟨z, hxz, hz⟩ := hs
  have hzout : z ∉ p.support := by
    intro h
    obtain ⟨i, hi, hlen⟩ := Walk.mem_support_iff_exists_getVert.mp h
    have hdist := (geodesic_vertex_dist hG p hpLen hlen).1
    rw [hi, dist_eq_one_iff_adj.mpr hxz] at hdist
    exact hz (by simpa only [← hdist] using hi.symm)
  have hext : (p.cons hxz.symm).IsPath := hp.cons hzout
  obtain ⟨q, hq, hqLen⟩ := hG.exists_path_of_dist z y
  have hwalk : p.cons hxz.symm = q :=
    congrArg Subtype.val (hT.IsAcyclic.path_unique ⟨_, hext⟩ ⟨q, hq⟩)
  have hlong : G.dist x y + 1 = G.dist z y := by
    rw [← hpLen, ← hqLen, ← hwalk, Walk.length_cons]
  have hle : G.edist z y ≤ G.edist x y := by rw [hy, hxE]; exact edist_le_ediam
  rw [Proof235.edist_eq_coe_dist hG, Proof235.edist_eq_coe_dist hG] at hle
  have hle' := ENat.coe_le_coe.mp hle
  omega

private theorem peripheryExternal_le_two (hG : G.Connected)
    (hn : 2 ≤ Fintype.card V) (hL : maxLeaf G = 2) :
    (externalNeighbors G (periphery G)).card ≤ 2 := by
  classical
  have hdeg (v : V) : G.degree v ≤ 2 := (degree_le_maxLeaf hG hn v).trans_eq hL
  by_cases hl : ∃ x, G.degree x = 1
  · obtain ⟨x, hx⟩ := hl
    have hT := isTree_of_degree_le_two_of_leaf hG hdeg hx
    have hB : ∀ v ∈ periphery G, G.degree v = 1 :=
      fun _ hv => degree_one_of_peripheral_in_tree hT hn hv
    have hsum : (∑ v ∈ periphery G, G.degree v) = (periphery G).card := by
      calc
        _ = ∑ _ ∈ periphery G, (1 : ℕ) := Finset.sum_congr rfl hB
        _ = _ := by simp
    have hcard : (periphery G).card ≤ leafCount G := by
      rw [leafCount_eq_card_degree_one]
      exact Finset.card_le_card fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB v hv⟩
    have h := external_count_le_sum_degrees (G := G) (periphery G)
    have ht := leafCount_le_maxLeaf (G := G) le_rfl hT
    omega
  · have hreg (v : V) : G.degree v = 2 := by
      have hp := degree_pos hG hn v
      have hne : G.degree v ≠ 1 := fun h => hl ⟨v, h⟩
      have hb := hdeg v
      omega
    have he (v : V) : v ∈ periphery G :=
      (Proof235.mem_periphery_iff v).mpr (eccent_eq_ediam_of_degree_two hG hreg v)
    have hempty : externalNeighbors G (periphery G) = ∅ := by
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      exact fun v hv => (mem_externalNeighbors.mp hv).1 (he v)
    simp [hempty]

end Proof258To260

/-- Graffiti.pc Conjecture 260 for finite simple connected graphs of order at least two. -/
theorem graffiti_pc_260 (G : SimpleGraph V) (hG : G.Connected) (hn : 2 ≤ Fintype.card V) :
    (2 * ((externalNeighbors G (periphery G)).card : ℚ)) / (maxLeaf G : ℚ) ≤ (totalDominationNumber G : ℚ) := by
  apply Proof258To260.ratio_le_totalDomination hG hn
  have hL := Proof258To260.two_le_maxLeaf hG hn
  by_cases h : 3 ≤ maxLeaf G
  · exact externalNeighbors_bound hG hn _ h
  have h2 : maxLeaf G = 2 := by omega
  have hq := Proof258To260.peripheryExternal_le_two hG hn h2
  have hk := Proof258To260.two_le_totalDomination hG hn
  rw [h2, mul_two]
  omega

end GraffitiPC
