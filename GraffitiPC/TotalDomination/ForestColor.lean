import GraffitiPC.TotalDomination.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! A two-color form of the mod-four level argument for forests. -/

namespace GraffitiPC.TotalDomination

open SimpleGraph
open scoped BigOperators

variable {V : Type*} {G : SimpleGraph V}

theorem acyclic_induce (hG : G.IsAcyclic) (S : Set V) : (G.induce S).IsAcyclic := by
  apply isAcyclic_of_path_unique
  intro v w p q
  let f : G.induce S →g G := ⟨Subtype.val, fun h => h⟩
  exact Path.map_injective (f := f) Subtype.val_injective _ _
    (hG.path_unique _ _)

private theorem exists_degree_le_one [Fintype V] [Nonempty V]
    (hG : G.IsAcyclic) :
    ∃ v, ∀ a b, G.Adj v a → G.Adj v b → a = b := by
  classical
  let C := G.connectedComponentMk (Classical.arbitrary V)
  let H := G.induce C.supp
  have ht : H.IsTree := ⟨C.connected_induce_supp, acyclic_induce hG C.supp⟩
  have hc := ht.card_edgeFinset
  have hsum := H.sum_degrees_eq_twice_card_edges
  have hlow : ∃ v, H.degree v ≤ 1 := by
    apply Classical.byContradiction
    intro h
    push_neg at h
    have hs : 2 * Fintype.card C.supp ≤ ∑ v : C.supp, H.degree v := by
      simpa [Nat.mul_comm] using
        (Finset.sum_le_sum fun v _ => h v : (∑ _v : C.supp, 2) ≤ ∑ v : C.supp, H.degree v)
    omega
  obtain ⟨v, hv⟩ := hlow
  refine ⟨v.val, fun a b ha hb => ?_⟩
  have haC : a ∈ C.supp := (C.mem_supp_congr_adj ha).mp v.property
  have hbC : b ∈ C.supp := (C.mem_supp_congr_adj hb).mp v.property
  have ha' : (⟨a, haC⟩ : C.supp) ∈ H.neighborFinset v := (H.mem_neighborFinset _ _).2 ha
  have hb' : (⟨b, hbC⟩ : C.supp) ∈ H.neighborFinset v := (H.mem_neighborFinset _ _).2 hb
  have hcard : (H.neighborFinset v).card ≤ 1 := by
    rwa [card_neighborFinset_eq_degree]
  exact congrArg Subtype.val (Finset.card_le_one.mp hcard _ ha' _ hb')

variable [DecidableEq V]

omit [DecidableEq V] in
private theorem exists_leaf_in_finset (hG : G.IsAcyclic) {A : Finset V} (hA : A.Nonempty) :
    ∃ r ∈ A, ∀ a ∈ A, ∀ b ∈ A, G.Adj r a → G.Adj r b → a = b := by
  classical
  letI : Nonempty (↑A : Set V) := by
    obtain ⟨v, hv⟩ := hA
    exact ⟨⟨v, hv⟩⟩
  obtain ⟨r, hr⟩ := exists_degree_le_one (acyclic_induce hG (↑A : Set V))
  exact ⟨r.val, r.property, fun a ha b hb hra hrb =>
    congrArg Subtype.val (hr ⟨a, ha⟩ ⟨b, hb⟩ hra hrb)⟩

/-- Two distinct neighbors of a vertex within a specified set. -/
def TwoNeighbors (G : SimpleGraph V) (A : Finset V) (x : V) : Prop :=
  ∃ u ∈ A, ∃ v ∈ A, G.Adj x u ∧ G.Adj x v ∧ u ≠ v

private theorem forest_two_colors (hG : G.IsAcyclic) (A : Finset V) :
    ∃ c : V → Bool, ∀ x ∈ A, TwoNeighbors G A x →
      ∀ b, ∃ y ∈ A, G.Adj x y ∧ c y = b := by
  classical
  induction hk : A.card using Nat.strong_induction_on generalizing A with
  | h k ih =>
    by_cases hA : A.Nonempty
    · obtain ⟨r, hr, hleaf⟩ := exists_leaf_in_finset hG hA
      let B := A.erase r
      have hlt : B.card < k := by
        rw [← hk]
        exact Finset.card_erase_lt_of_mem hr
      obtain ⟨c, hc⟩ := ih _ hlt B rfl
      let P := fun y => y ∈ B ∧ ∃ x ∈ B, G.Adj r x ∧ G.Adj x y
      let b₀ := if h : ∃ y, P y then !(c (Classical.choose h)) else false
      let extend := fun v => if v = r then b₀ else c v
      refine ⟨extend, ?_⟩
      intro x hx ht b
      have hxr : x ≠ r := by
        rintro rfl
        obtain ⟨u, hu, v, hv, hru, hrv, hne⟩ := ht
        exact hne (hleaf u hu v hv hru hrv)
      have hxB : x ∈ B := Finset.mem_erase.mpr ⟨hxr, hx⟩
      by_cases htwo : TwoNeighbors G B x
      · obtain ⟨y, hy, ha, hcol⟩ := hc x hxB htwo b
        have hne := (Finset.mem_erase.mp hy).1
        exact ⟨y, (Finset.mem_erase.mp hy).2, ha, by simp [extend, hne, hcol]⟩
      · obtain ⟨u, hu, v, hv, hxu, hxv, hne⟩ := ht
        wlog hur : u = r generalizing u v
        · by_cases hvr : v = r
          · exact this v hv u hu hxv hxu hne.symm hvr
          · exact (htwo ⟨u, Finset.mem_erase.mpr ⟨hur, hu⟩, v,
                Finset.mem_erase.mpr ⟨hvr, hv⟩, hxu, hxv, hne⟩).elim
        subst u
        have hvB : v ∈ B := Finset.mem_erase.mpr ⟨hne.symm, hv⟩
        have hp : ∃ y, P y := ⟨v, hvB, x, hxB, hxu.symm, hxv⟩
        obtain ⟨hyB, z, hzB, hrz, hzy⟩ := Classical.choose_spec hp
        have hxz : x = z := hleaf x hx z (Finset.mem_erase.mp hzB).2 hxu.symm hrz
        have heq : Classical.choose hp = v := by
          by_contra! h'
          exact htwo ⟨_, hyB, v, hvB, hxz ▸ hzy, hxv, h'⟩
        have hcol : b₀ = !(c v) := by simp [b₀, dif_pos hp, heq]
        by_cases hb : c v = b
        · exact ⟨v, hv, hxv, by simp [extend, hne.symm, hb]⟩
        · refine ⟨r, hr, hxu, ?_⟩
          simp only [extend, if_pos rfl, hcol]
          cases hcv : c v <;> cases b <;> simp_all
    · exact ⟨fun _ => false, fun x hx => (hA ⟨x, hx⟩).elim⟩

/-- Select neighbors of every specified vertex with at least two available
neighbors in a forest, paying for at most half of the available charged vertices. -/
theorem forest_half [Fintype V] (hG : G.IsAcyclic) (A X W : Finset V)
    (hX : X ⊆ A) (ht : ∀ x ∈ X, TwoNeighbors G A x) :
    ∃ Y ⊆ A, (∀ x ∈ X, ∃ y ∈ Y, G.Adj x y) ∧
      2 * (Y ∩ W).card ≤ (A ∩ W).card := by
  classical
  obtain ⟨c, hc⟩ := forest_two_colors hG A
  let mask := fun b => A.filter fun v => c v = b
  have hcover (b : Bool) : ∀ x ∈ X, ∃ y ∈ mask b, G.Adj x y := by
    intro x hx
    obtain ⟨y, hy, hadj, hcol⟩ := hc x (hX hx) (ht x hx) b
    exact ⟨y, Finset.mem_filter.mpr ⟨hy, hcol⟩, hadj⟩
  have hdis : Disjoint (mask true ∩ W) (mask false ∩ W) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have h1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hx).1).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hy).1).2
    simp [h1] at h2
  have hunion : (mask true ∩ W) ∪ (mask false ∩ W) = A ∩ W := by
    ext x
    cases h : c x <;> simp [mask, h]
  have hcards : (mask true ∩ W).card + (mask false ∩ W).card = (A ∩ W).card := by
    rw [← Finset.card_union_of_disjoint hdis, hunion]
  by_cases hle : (mask true ∩ W).card ≤ (mask false ∩ W).card
  · exact ⟨mask true, Finset.filter_subset _ _, hcover true, by omega⟩
  · exact ⟨mask false, Finset.filter_subset _ _, hcover false, by omega⟩

end GraffitiPC.TotalDomination
