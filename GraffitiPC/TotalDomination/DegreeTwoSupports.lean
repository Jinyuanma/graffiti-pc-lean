import GraffitiPC.TotalDomination.SupportComponents

/-! The isolated degree-two support bound and WOW II 343. -/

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

theorem neighbors_of_degree_two {v a b : V} (hdeg : G.degree v = 2)
    (ha : G.Adj v a) (hb : G.Adj v b) (hne : a ≠ b) :
    ∀ w, G.Adj v w → w = a ∨ w = b := by
  have hs : ({a, b} : Finset V) ⊆ G.neighborFinset v := by
    rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨(G.mem_neighborFinset _ _).mpr ha, (G.mem_neighborFinset _ _).mpr hb⟩
  have he := Finset.eq_of_subset_of_card_le hs (by
    rw [G.card_neighborFinset_eq_degree, hdeg, Finset.card_pair hne])
  intro w hw
  have hm := (G.mem_neighborFinset _ _).mpr hw
  rw [← he, Finset.mem_insert, Finset.mem_singleton] at hm
  exact hm

private theorem at_most_two_leaves_of_connected_support_pair (hG : G.Connected)
    {u v : degreeTwoVertices G} (hu : u.val ∈ supports G) (hv : v.val ∈ supports G)
    (hne : u ≠ v)
    (hr : (G.induce (↑(degreeTwoVertices G) : Set V)).Reachable u v) :
    (leaves G).card ≤ 2 := by
  classical
  let H := G.induce (↑(degreeTwoVertices G) : Set V)
  obtain ⟨a, haL, ha⟩ := (Finset.mem_filter.mp hu).2
  obtain ⟨b, hbL, hb⟩ := (Finset.mem_filter.mp hv).2
  have hu2 : G.degree u.val = 2 := (Finset.mem_filter.mp u.property).2
  have hv2 : G.degree v.val = 2 := (Finset.mem_filter.mp v.property).2
  obtain ⟨p, hp⟩ := hr.exists_isPath
  have hp0 : 0 < p.length := by
    cases p with
    | nil => exact (hne rfl).elim
    | cons h q => simp
  let C : Set V := {x | (∃ i ≤ p.length, (p.getVert i).val = x) ∨ x = a ∨ x = b}
  have hmem (i : ℕ) (hi : i ≤ p.length) : (p.getVert i).val ∈ C :=
    Or.inl ⟨i, hi, rfl⟩
  have hleft : u.val ∈ C := by simpa using hmem 0 (Nat.zero_le _)
  have hright : v.val ∈ C := by simpa using hmem p.length le_rfl
  have hstep (i : ℕ) (hi : i < p.length) : G.Adj (p.getVert i).val (p.getVert (i + 1)).val :=
    p.adj_getVert_succ hi
  have hGdeg (i : ℕ) : G.degree (p.getVert i).val = 2 :=
    (Finset.mem_filter.mp (p.getVert i).property).2
  have hclosed : ∀ ⦃x y : V⦄, x ∈ C → G.Adj x y → y ∈ C := by
    intro x y hx hxy
    rcases hx with ⟨i, hi, rfl⟩ | rfl | rfl
    · by_cases hi0 : i = 0
      · subst i
        rw [p.getVert_zero] at hxy
        have hnext : G.Adj u.val (p.getVert 1).val := by simpa using hstep 0 hp0
        have hd : a ≠ (p.getVert 1).val := fun e => by
          have h1 := (Finset.mem_filter.mp haL).2
          rw [e, hGdeg 1] at h1
          omega
        rcases neighbors_of_degree_two hu2 ha hnext hd y hxy with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact hmem 1 (by omega)
      · by_cases hit : i = p.length
        · subst i
          rw [p.getVert_length] at hxy
          have hprev : G.Adj v.val (p.getVert (p.length - 1)).val := by
            have hs := hstep (p.length - 1) (by omega)
            rw [show p.length - 1 + 1 = p.length by omega, p.getVert_length] at hs
            exact hs.symm
          have hd : b ≠ (p.getVert (p.length - 1)).val := fun e => by
            have h1 := (Finset.mem_filter.mp hbL).2
            rw [e, hGdeg] at h1
            omega
          rcases neighbors_of_degree_two hv2 hb hprev hd y hxy with rfl | rfl
          · exact Or.inr (Or.inr rfl)
          · exact hmem _ (by omega)
        · have hprev := hstep (i - 1) (by omega)
          rw [show i - 1 + 1 = i by omega] at hprev
          have hnext := hstep i (by omega)
          have hd : (p.getVert (i - 1)).val ≠ (p.getVert (i + 1)).val := fun he => by
            have he' := hp.getVert_injOn (by simp only [Set.mem_setOf_eq]; omega)
              (by simp only [Set.mem_setOf_eq]; omega) (Subtype.ext he)
            omega
          rcases neighbors_of_degree_two (hGdeg i) hprev.symm hnext hd y hxy with rfl | rfl
          · exact hmem _ (by omega)
          · exact hmem _ (by omega)
    · rw [leaf_unique haL hxy ha.symm]
      exact hleft
    · rw [leaf_unique hbL hxy hb.symm]
      exact hright
  have hC := closed_set_eq_univ hG hleft hclosed
  have hlsub : leaves G ⊆ {a, b} := by
    intro x hx
    have hm : x ∈ C := hC ▸ Set.mem_univ x
    rcases hm with ⟨i, _, rfl⟩ | he | he
    · have h1 := (Finset.mem_filter.mp hx).2
      rw [hGdeg] at h1
      omega
    · simp [he]
    · simp [he]
  exact (Finset.card_le_card hlsub).trans Finset.card_le_two

end TotalDomination

open TotalDomination

/-- WOW II 343, the complement annihilation bound with the degree-two components. -/
theorem graffiti_pc_343 (hT : G.IsTree) (hn : 3 ≤ Fintype.card V)
    (h₂ : (degreeTwoVertices G).Nonempty) :
    totalDominationNumber G ≤ annihilationNumber Gᶜ +
      (inducedComponentCount G (degreeTwoVertices G) + 1) / 2 := by
  classical
  let D := degreeTwoVertices G
  let H := G.induce (D : Set V)
  let q := isolatedDegreeTwoSupports G
  let c := inducedComponentCount G D
  have hA : Fintype.card V / 2 ≤ annihilationNumber Gᶜ := by
    rw [annihilationNumber_compl_tree hT hn]
    exact Nat.le_add_right _ _
  change totalDominationNumber G ≤ annihilationNumber Gᶜ + (c + 1) / 2
  by_cases hstar : ∃ v, ∀ w ≠ v, G.Adj v w
  · obtain ⟨v, hv⟩ := hstar
    have hg := totalDominationNumber_le_two_of_universal
      hT.isConnected (by omega : 2 ≤ Fintype.card V) hv
    have hA' := two_le_annihilationNumber_compl_tree hT hn
    omega
  have hg := degree_two_support_bound hT hn hstar
  change 2 * totalDominationNumber G ≤ Fintype.card V + q.card at hg
  let f (x : q) : H.ConnectedComponent :=
    H.connectedComponentMk ⟨x.val, (Finset.mem_inter.mp x.property).2⟩
  by_cases hinj : Function.Injective f
  · have hc := Nat.card_le_card_of_injective f hinj
    rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hc
    change q.card ≤ c at hc
    omega
  · rw [Function.Injective] at hinj
    push_neg at hinj
    obtain ⟨u, v, he, huv⟩ := hinj
    have hu := (mem_isolatedSupports.mp (Finset.mem_inter.mp u.property).1).1
    have hv := (mem_isolatedSupports.mp (Finset.mem_inter.mp v.property).1).1
    have hne : (⟨u.val, (Finset.mem_inter.mp u.property).2⟩ : D) ≠
        ⟨v.val, (Finset.mem_inter.mp v.property).2⟩ := fun h =>
      huv (Subtype.ext (congrArg (fun x : D => x.val) h))
    have hl := at_most_two_leaves_of_connected_support_pair hT.isConnected hu hv hne
      (ConnectedComponent.exact he)
    have hsub : q ⊆ supports G := fun _ hx =>
      (mem_isolatedSupports.mp (Finset.mem_inter.mp hx).1).1
    have hq := (Finset.card_le_card hsub).trans (supports_card_le_leaves.trans hl)
    have hc : 0 < c := by
      unfold c inducedComponentCount
      obtain ⟨x, hx⟩ := h₂
      haveI : Nonempty H.ConnectedComponent := ⟨H.connectedComponentMk ⟨x, hx⟩⟩
      exact Nat.card_pos
    omega

end GraffitiPC
