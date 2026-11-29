import GraffitiPC.Proof258To260.LeafBounds

/-! Spanning-tree degree bounds for the external neighborhood of any vertex set. -/

namespace GraffitiPC

open Classical SimpleGraph
open scoped BigOperators

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- The vertices outside `S` adjacent to at least one vertex of `S`. -/
noncomputable def externalNeighbors (G : SimpleGraph V) (S : Finset V) : Finset V :=
  Finset.univ.filter fun v => v ∉ S ∧ ∃ u ∈ S, G.Adj v u

/-- All vertices attaining the maximum degree. -/
noncomputable def maximumDegreeVertices (G : SimpleGraph V) : Finset V :=
  Finset.univ.filter fun v => G.degree v = G.maxDegree

namespace Proof258To260

theorem mem_externalNeighbors {S : Finset V} {v : V} :
    v ∈ externalNeighbors G S ↔ v ∉ S ∧ ∃ u ∈ S, G.Adj v u := by
  simp [externalNeighbors]

private theorem exists_spanning_tree_containing_forest {F : SimpleGraph V}
    (hFG : F ≤ G) (hF : F.IsAcyclic) (hG : G.Connected) :
    ∃ T, F ≤ T ∧ T ≤ G ∧ T.IsTree := by
  classical
  let graphs : Set (SimpleGraph V) := {H | F ≤ H ∧ H.Connected}
  obtain ⟨T, hTG, hmin⟩ := graphs.toFinite.exists_minimal_le (a := G) ⟨hFG, hG⟩
  refine ⟨T, hmin.prop.1, hTG, hmin.prop.2, ?_⟩
  intro x p hp
  by_cases hall : ∀ e ∈ p.edges, e ∈ F.edgeSet
  · exact hF (p.transfer F hall) (hp.transfer hall)
  push_neg at hall
  obtain ⟨e, he, hnF⟩ := hall
  have heT := p.edges_subset_edgeSet he
  have hnBridge : ¬ T.IsBridge e :=
    fun h => (isBridge_iff_mem_and_forall_cycle_not_mem.mp h).2 p hp he
  induction e using Sym2.ind with
  | h u v =>
    have hFC : F ≤ T.deleteEdges {s(u, v)} := by
      intro a b hab
      apply deleteEdges_adj.mpr
      exact ⟨hmin.prop.1 hab, fun heq => hnF ((Set.mem_singleton_iff.mp heq) ▸ hab)⟩
    have hlt : T.deleteEdges {s(u, v)} < T := by
      rw [← edgeSet_ssubset_edgeSet, edgeSet_deleteEdges]
      exact ssubset_iff_subset_not_subset.mpr ⟨fun _ hx => hx.1, fun h =>
        (h heT).2 (Set.mem_singleton _)⟩
    exact hmin.not_prop_of_lt hlt
      ⟨hFC, hmin.prop.2.connected_delete_edge_of_not_isBridge hnBridge⟩

omit [Fintype V] in
private theorem isBridge_of_unique_neighbor {H : SimpleGraph V} {u v : V}
    (huv : H.Adj u v) (h : ∀ w, H.Adj u w → w = v) : H.IsBridge s(u, v) := by
  rw [isBridge_iff_adj_and_forall_walk_mem_edges]
  refine ⟨huv, ?_⟩
  intro p
  cases p with
  | nil => exact (H.loopless _ huv).elim
  | @cons _ w _ huw q =>
    rw [Walk.edges_cons]
    exact List.mem_cons.mpr (Or.inl (congrArg (fun z => s(u, z)) (h w huw)).symm)

private theorem exists_tree_with_external_neighbors (hG : G.Connected) (S : Finset V) :
    ∃ T ≤ G, T.IsTree ∧
      ∀ v ∈ externalNeighbors G S, ∃ u ∈ S, T.Adj v u := by
  classical
  let Q := externalNeighbors G S
  let parent (v : V) : V :=
    if hv : v ∈ Q then Classical.choose (mem_externalNeighbors.mp hv).2 else v
  have hp (v : V) (hv : v ∈ Q) : parent v ∈ S ∧ G.Adj v (parent v) := by
    simpa only [parent, dif_pos hv] using Classical.choose_spec (mem_externalNeighbors.mp hv).2
  let F : SimpleGraph V :=
    { Adj := fun u v => (u ∈ Q ∧ v = parent u) ∨ (v ∈ Q ∧ u = parent v)
      symm := fun _ _ h => h.symm
      loopless := fun v h => by
        obtain ⟨hv, he⟩ := h.elim id id
        exact (mem_externalNeighbors.mp hv).1 (he ▸ (hp v hv).1) }
  have hFG : F ≤ G := by
    rintro u v (⟨hu, rfl⟩ | ⟨hv, rfl⟩)
    · exact (hp u hu).2
    · exact (hp v hv).2.symm
  have huniq (u : V) (hu : u ∈ Q) (v : V) (huv : F.Adj u v) : v = parent u := by
    rcases huv with ⟨_, hv⟩ | ⟨hv, he⟩
    · exact hv
    · exact ((mem_externalNeighbors.mp hu).1 (he ▸ (hp v hv).1)).elim
  have hF : F.IsAcyclic := by
    rw [isAcyclic_iff_forall_adj_isBridge]
    intro u v huv
    rcases huv with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
    · exact isBridge_of_unique_neighbor (Or.inl ⟨hu, rfl⟩) (huniq u hu)
    · rw [Sym2.eq_swap]
      exact isBridge_of_unique_neighbor (Or.inl ⟨hv, rfl⟩) (huniq v hv)
  obtain ⟨T, hFT, hTG, hT⟩ := exists_spanning_tree_containing_forest hFG hF hG
  exact ⟨T, hTG, hT, fun v hv => ⟨parent v, (hp v hv).1, hFT (Or.inl ⟨hv, rfl⟩)⟩⟩

/-- Exterior vertices can be counted by degrees of the set in a suitable spanning tree. -/
theorem external_count_add_two_le (hG : G.Connected) (hn : 2 ≤ Fintype.card V)
    (S : Finset V) : (externalNeighbors G S).card + 2 ≤ 2 * S.card + maxLeaf G := by
  classical
  obtain ⟨T, hTG, hT, h⟩ := exists_tree_with_external_neighbors hG S
  have hcount : (externalNeighbors G S).card ≤ ∑ v ∈ S, T.degree v := by
    calc
      _ ≤ (S.biUnion (fun u => T.neighborFinset u)).card := Finset.card_le_card fun v hv => by
        obtain ⟨u, hu, hvu⟩ := h v hv
        exact Finset.mem_biUnion.mpr ⟨u, hu, T.mem_neighborFinset u v |>.mpr hvu.symm⟩
      _ ≤ _ := Finset.card_biUnion_le
  have hsum := (tree_degree_bounds hT hn S).2
  have hl := leafCount_le_maxLeaf hTG hT
  omega

theorem external_count_le_sum_degrees (S : Finset V) :
    (externalNeighbors G S).card ≤ ∑ v ∈ S, G.degree v := by
  classical
  calc
    _ ≤ (S.biUnion (fun v => G.neighborFinset v)).card :=
      Finset.card_le_card fun v hv => by
        obtain ⟨_, u, hu, hvu⟩ := mem_externalNeighbors.mp hv
        exact Finset.mem_biUnion.mpr ⟨u, hu, (G.mem_neighborFinset u v).mpr hvu.symm⟩
    _ ≤ _ := Finset.card_biUnion_le

theorem external_count_add_card_le (S : Finset V) :
    (externalNeighbors G S).card + S.card ≤ Fintype.card V := by
  classical
  have hdisj : Disjoint (externalNeighbors G S) S := Finset.disjoint_left.mpr
    fun _ h hs => (mem_externalNeighbors.mp h).1 hs
  rw [← Finset.card_union_of_disjoint hdisj]
  exact Finset.card_le_univ _

/-- An arbitrary external neighborhood obeys the conjectured bound
when some spanning tree has at least three leaves. -/
theorem _root_.GraffitiPC.externalNeighbors_bound (hG : G.Connected)
    (hn : 2 ≤ Fintype.card V) (S : Finset V) (hl : 3 ≤ maxLeaf G) :
    2 * (externalNeighbors G S).card ≤ totalDominationNumber G * maxLeaf G := by
  let q := (externalNeighbors G S).card
  let k := totalDominationNumber G
  let L := maxLeaf G
  have hk : 2 ≤ k := two_le_totalDomination hG hn
  have hs : q + 2 ≤ 2 * S.card + L := external_count_add_two_le hG hn S
  have hd : q + S.card ≤ Fintype.card V := external_count_add_card_le S
  have ho : Fintype.card V + 2 ≤ L + 2 * k :=
    order_le_leaves_add_twice_totalDomination hG hn
  change 2 * q ≤ k * L
  by_cases hsmall : S.card ≤ 1
  · exact (show 2 * q ≤ 2 * L by omega).trans (Nat.mul_le_mul_right _ hk)
  by_cases hlarge : 4 ≤ L
  · have hp : 0 ≤ ((L : ℤ) - 4) * ((k : ℤ) - 2) := mul_nonneg (by omega) (by omega)
    have hb : 2 * (q : ℤ) + 8 ≤ 2 * (L : ℤ) + 4 * (k : ℤ) := by omega
    exact_mod_cast (show 2 * (q : ℤ) ≤ (k : ℤ) * (L : ℤ) by nlinarith only [hb, hp])
  have hL : L = 3 := by omega
  rw [hL, mul_comm]
  by_cases hk3 : k ≤ 3
  · have hn' := order_le_leaves_add_small_totalDomination hG hn hk3
    omega
  omega

theorem degree_le_maxLeaf (hG : G.Connected) (hn : 2 ≤ Fintype.card V) (v : V) :
    G.degree v ≤ maxLeaf G := by
  have h := external_count_add_two_le hG hn ({v} : Finset V)
  have he : externalNeighbors G ({v} : Finset V) = G.neighborFinset v := by
    ext u
    simp only [mem_externalNeighbors, Finset.mem_singleton, exists_eq_left, mem_neighborFinset]
    exact ⟨fun hp => hp.2.symm, fun hp => ⟨hp.ne.symm, hp.symm⟩⟩
  rw [he, card_neighborFinset_eq_degree, Finset.card_singleton] at h
  omega

end Proof258To260
end GraffitiPC
