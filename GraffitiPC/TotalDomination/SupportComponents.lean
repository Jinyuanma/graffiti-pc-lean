import GraffitiPC.TotalDomination.Annihilation

/-! The support-and-leaf component bound of WOW II 344. -/

namespace GraffitiPC

open SimpleGraph
open TotalDomination

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The number of connected components of the induced graph on a vertex set. -/
noncomputable def inducedComponentCount (G : SimpleGraph V) (S : Finset V) : ℕ :=
  Nat.card (G.induce (S : Set V)).ConnectedComponent

private theorem isolated_support_component {a b : V}
    (ha : a ∈ isolatedSupports G) (hb : b ∈ supports G)
    (hd : Disjoint (leaves G) (supports G))
    (p : (G.induce (↑(supports G ∪ leaves G) : Set V)).Walk
      ⟨a, Finset.mem_union_left _ (mem_isolatedSupports.mp ha).1⟩
      ⟨b, Finset.mem_union_left _ hb⟩) : a = b := by
  let S := supports G ∪ leaves G
  let H := G.induce (S : Set V)
  have ha' := (mem_isolatedSupports.mp ha).2
  let block (x : S) := x.val = a ∨ x.val ∈ leaves G ∧ G.Adj a x.val
  have hclosed {u v : S} (h : H.Adj u v) (hu : block u) : block v := by
    change G.Adj u.val v.val at h
    rcases hu with hu | ⟨hu, hau⟩
    · have hvs : v.val ∈ supports G ∨ v.val ∈ leaves G := Finset.mem_union.mp v.property
      have hav : G.Adj a v.val := hu ▸ h
      rcases hvs with hvs | hvl
      · exact (ha' _ hvs hav).elim
      · exact Or.inr ⟨hvl, hav⟩
    · exact Or.inl (leaf_unique hu h hau.symm)
  have hwalk {u v : S} (q : H.Walk u v) (hu : block u) : block v := by
    induction q with
    | nil => exact hu
    | cons h _ ih => exact ih (hclosed h hu)
  have h := hwalk p (Or.inl rfl)
  rcases h with he | ⟨hl, _⟩
  · exact he.symm
  · exact (Finset.disjoint_left.mp hd hl hb).elim

private theorem support_counts (hT : G.IsTree) (hn : 3 ≤ Fintype.card V) :
    let c := inducedComponentCount G (supports G ∪ leaves G)
    let i := (isolatedSupports G).card
    1 ≤ c ∧ i ≤ c ∧ (i = 1 → c = 1 → (supports G).card ≤ 1) := by
  classical
  intro c i
  let S := supports G ∪ leaves G
  let H := G.induce (S : Set V)
  have hd := leaf_support_disjoint hT.isConnected hn
  have hL := two_le_leaves_card hT (by omega : 2 ≤ Fintype.card V)
  have hSn : S.Nonempty := by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (leaves G).card)
    exact ⟨v, Finset.mem_union_right _ hv⟩
  have hC : Nonempty H.ConnectedComponent := by
    obtain ⟨x, hx⟩ := hSn
    exact ⟨H.connectedComponentMk ⟨x, hx⟩⟩
  let embedSupport (v : supports G) : H.ConnectedComponent :=
    H.connectedComponentMk ⟨v.val, Finset.mem_union_left _ v.property⟩
  have eq_of_isolated {u v : supports G} (hu : u.val ∈ isolatedSupports G)
      (he : embedSupport u = embedSupport v) : u = v := by
    obtain ⟨p⟩ := ConnectedComponent.exact he
    exact Subtype.ext (isolated_support_component hu v.property hd p)
  have iso_sub : isolatedSupports G ⊆ supports G := isolatedSupports_subset_supports G
  let embedIso (v : isolatedSupports G) : H.ConnectedComponent :=
    embedSupport ⟨v.val, iso_sub v.property⟩
  have hinj : Function.Injective embedIso := by
    intro u v he
    apply Subtype.ext
    have he' := eq_of_isolated u.property he
    exact congrArg (fun x : supports G => x.val) he'
  have hpos : 0 < c := by
    unfold c inducedComponentCount
    exact Nat.card_pos
  have hi : i ≤ c := by
    have h := Nat.card_le_card_of_injective embedIso hinj
    rwa [Nat.card_eq_fintype_card, Fintype.card_coe] at h
  refine ⟨hpos, hi, ?_⟩
  intro hi1 hc1
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (isolatedSupports G).card)
  apply Finset.card_le_one.mpr
  intro a ha b hb
  haveI : Subsingleton H.ConnectedComponent :=
    (Finite.card_le_one_iff_subsingleton).mp (by change c ≤ 1; omega)
  have hea : (⟨u, iso_sub hu⟩ : supports G) = ⟨a, ha⟩ :=
    eq_of_isolated hu (Subsingleton.elim _ _)
  have heb : (⟨u, iso_sub hu⟩ : supports G) = ⟨b, hb⟩ :=
    eq_of_isolated hu (Subsingleton.elim _ _)
  exact congrArg Subtype.val (hea.symm.trans heb)

/-- WOW II 344, with the component count taken on the supports and leaves. -/
theorem graffiti_pc_344 (hT : G.IsTree) (hn : 3 ≤ Fintype.card V) :
    totalDominationNumber G ≤ annihilationNumber Gᶜ - 1 +
      inducedComponentCount G (supports G ∪ leaves G) := by
  classical
  let c := inducedComponentCount G (supports G ∪ leaves G)
  let i := (isolatedSupports G).card
  obtain ⟨hc, hi, hex⟩ := support_counts hT hn
  have hA := two_le_annihilationNumber_compl_tree hT hn
  change totalDominationNumber G ≤ annihilationNumber Gᶜ - 1 + c
  by_cases h : (i + 1) / 2 ≤ c - 1
  · have h342 := graffiti_pc_342 hT hn
    change totalDominationNumber G ≤ annihilationNumber Gᶜ + (i + 1) / 2 at h342
    omega
  have hi1 : i = 1 := by omega
  have hc1 : c = 1 := by omega
  by_cases hstar : ∃ v, ∀ w ≠ v, G.Adj v w
  · obtain ⟨v, hv⟩ := hstar
    have hg := totalDominationNumber_le_two_of_universal
      hT.isConnected (by omega : 2 ≤ Fintype.card V) hv
    omega
  · have hs := hex hi1 hc1
    have hl := two_le_leaves_card hT (by omega : 2 ≤ Fintype.card V)
    have hq : (isolatedSupportsWithOneNonLeafNeighbor G).card ≤ i :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have hg := totalDominationNumber_support_bound hT hn hstar
    have hA' : Fintype.card V / 2 ≤ annihilationNumber Gᶜ := by
      rw [annihilationNumber_compl_tree hT hn]
      exact Nat.le_add_right _ _
    omega

end GraffitiPC
