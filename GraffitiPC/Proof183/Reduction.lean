import GraffitiPC.Proof183.Extend
import GraffitiPC.SquareMetric

/-!
# The distance reduction (Section 1 of the paper)

With `r = rad(G)`, `rad(G²) ≤ ⌈r/2⌉`, and a vertex `v` of maximum square degree
has `Δ(G²) = n - 1 - s`, where `s` counts vertices at distance at least three
from `v`.  The bounds `n + 1` and `n + 2` (with an induced claw) settle every
case except: `G` claw-free, `rad(G) = 3`, `v` has exactly one vertex at
distance at least three, and there is no gap of two.  That case is the
hypothesis `CoreCase` below, refuted in `GraffitiPC.Proof183.Final`.
-/

namespace GraffitiPC

set_option linter.unusedSectionVars false

open Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- The situation a counterexample must be in. -/
def CoreCase (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ¬ HasClaw G ∧ ¬ Gap G 2 ∧ (∀ u, ∃ w, 3 ≤ G.dist u w) ∧
    ∃ v z : V, ∀ w, 3 ≤ G.dist v w ↔ w = z

/-- Distances along a walk. -/
theorem walk_dist_le (hG : G.Connected) {u v : V} (p : G.Walk u v) :
    ∀ i j, i ≤ j → j ≤ p.length → G.dist (p.getVert i) (p.getVert j) ≤ j - i := by
  intro i j hij hj
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this; simp
  | succ j ih =>
    by_cases hi : i = j + 1
    · subst hi; simp
    · have h1 := ih (by omega) (by omega)
      have step := SimpleGraph.dist_eq_one_iff_adj.mpr
        (p.adj_getVert_succ (by omega : j < p.length))
      have tri := hG.dist_triangle (u := p.getVert i) (v := p.getVert j)
        (w := p.getVert (j + 1))
      omega

theorem bound_of_not_core (hG : G.Connected) (hn : 2 ≤ Fintype.card V)
    (hcore : ¬ CoreCase G) :
    ((square G).maxDegree : ℕ∞) + 2 * (square G).radius ≤ (maxLeaf G + bipNum G : ℕ) := by
  have hne : (Finset.univ : Finset V).Nonempty := Finset.univ_nonempty_iff.2 hG.nonempty
  let ecc : V → ℕ := fun u => Finset.univ.sup (G.dist u)
  have dist_le_ecc : ∀ u w, G.dist u w ≤ ecc u := fun u w =>
    Finset.le_sup (f := G.dist u) (Finset.mem_univ w)
  have ecc_attained : ∀ u, ∃ w, G.dist u w = ecc u := by
    intro u
    obtain ⟨w, -, hw⟩ := Finset.exists_mem_eq_sup Finset.univ hne (G.dist u)
    exact ⟨w, hw.symm⟩
  obtain ⟨c, -, hcmin⟩ := Finset.exists_min_image Finset.univ ecc hne
  set r := ecc c with hr
  have r_le : ∀ u, r ≤ ecc u := fun u => hcmin u (Finset.mem_univ u)
  -- the radius of the square
  have hrad : (square G).radius ≤ (((r + 1) / 2 : ℕ) : ℕ∞) := by
    refine (SimpleGraph.radius_le_eccent (u := c)).trans ?_
    rw [SimpleGraph.eccent_def]
    refine iSup_le fun w => ?_
    obtain ⟨p, hp⟩ := (connected_square hG).exists_walk_length_eq_dist c w
    refine (SimpleGraph.edist_le p).trans ?_
    rw [hp, square_dist hG]
    exact_mod_cast Nat.div_le_div_right (by have := dist_le_ecc c w; omega)
  -- the maximum degree of the square
  haveI : Nonempty V := hG.nonempty
  obtain ⟨v, hv⟩ := (square G).exists_maximal_degree_vertex
  let far := Finset.univ.filter fun w => 3 ≤ G.dist v w
  set s := far.card with hs
  have hdeg : (square G).degree v + s + 1 = Fintype.card V := by
    have e1 : (square G).neighborFinset v =
        (Finset.univ.filter fun w => G.dist v w ≤ 2).erase v := by
      ext w
      rw [SimpleGraph.mem_neighborFinset, square_adj_iff_dist hG, Finset.mem_erase,
        Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      exact ⟨fun h => ⟨h.1.symm, h.2⟩, fun h => ⟨h.1.symm, h.2⟩⟩
    have e2 := Finset.filter_card_add_filter_neg_card_eq_card
      (s := Finset.univ) (fun w => G.dist v w ≤ 2)
    have e3 : (Finset.univ.filter fun w => ¬ G.dist v w ≤ 2) = far := by
      ext w; simp only [far, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hvmem : v ∈ Finset.univ.filter fun w => G.dist v w ≤ 2 := by
      simp [SimpleGraph.dist_self]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, e1, Finset.card_erase_of_mem hvmem]
    rw [e3, Finset.card_univ] at e2
    have := Finset.card_pos.2 ⟨v, hvmem⟩
    omega
  -- geodesic to a farthest vertex
  obtain ⟨z, hz⟩ := ecc_attained v
  set e := ecc v with he
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist v z
  have hpe : p.length = e := hp.trans hz
  have geo : ∀ k, k ≤ e → G.dist v (p.getVert k) = k := fun k hk =>
    (geodesic_vertex_dist hG p hp (by omega)).1
  let lay := (Finset.Icc 3 e).image p.getVert
  have hlay_card : lay.card = e - 2 := by
    rw [Finset.card_image_of_injOn, Nat.card_Icc]
    · omega
    · intro i hi j hj hij
      have hi' := (Finset.mem_Icc.1 hi).2
      have hj' := (Finset.mem_Icc.1 hj).2
      have := geo i hi'
      rw [hij, geo j hj'] at this
      exact this.symm
  have hlay_far : lay ⊆ far := by
    intro w hw
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hw
    obtain ⟨hk3, hke⟩ := Finset.mem_Icc.1 hk
    simp only [far, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [geo k hke]; exact hk3
  have hs_ge : e - 2 ≤ s := hlay_card ▸ Finset.card_le_card hlay_far
  have hre : r ≤ e := r_le v
  -- reduce to a statement about natural numbers
  have key : (square G).maxDegree + 2 * ((r + 1) / 2) ≤ maxLeaf G + bipNum G := by
    rw [hv]
    by_cases hgap2 : Gap G 2
    · have := le_of_gap hn hgap2
      omega
    have hgap1 := le_of_gap hn (gap_one hG hn)
    by_cases hok : 2 * ((r + 1) / 2) ≤ s + 2
    · omega
    exfalso
    have hclaw : ¬ HasClaw G := fun h => hgap2 (gap_two_of_claw hG h)
    have hr3 : 3 ≤ r := by omega
    have hsr : s = r - 2 := by omega
    have her : e = r := by omega
    have hfar_eq : far = lay := (Finset.eq_of_subset_of_card_le hlay_far (by omega)).symm
    by_cases hr5 : 5 ≤ r
    · -- the first vertex of the geodesic would have smaller eccentricity
      set a := p.getVert 1 with ha
      have hav : G.dist a v = 1 := by
        rw [SimpleGraph.dist_comm]; exact geo 1 (by omega)
      have hecc : ecc a ≤ r - 1 := by
        apply Finset.sup_le
        intro w _
        by_cases hw : 3 ≤ G.dist v w
        · have hwf : w ∈ lay := hfar_eq ▸ (by simp [far, hw] : w ∈ far)
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hwf
          obtain ⟨hk3, hke⟩ := Finset.mem_Icc.1 hk
          have := walk_dist_le hG p 1 k (by omega) (by omega)
          rw [← ha] at this
          omega
        · have tri := hG.dist_triangle (u := a) (v := v) (w := w)
          omega
      have := r_le a
      omega
    · -- radius three: the core case
      have hr : r = 3 := by omega
      apply hcore
      refine ⟨hG, hclaw, hgap2, ?_, v, z, ?_⟩
      · intro u
        obtain ⟨w, hw⟩ := ecc_attained u
        exact ⟨w, by have := r_le u; omega⟩
      · intro w
        have hzl : z ∈ lay := by
          refine Finset.mem_image.2 ⟨e, Finset.mem_Icc.2 ⟨by omega, le_refl _⟩, ?_⟩
          rw [← hpe, SimpleGraph.Walk.getVert_length]
        have hcard1 : far.card = 1 := by omega
        obtain ⟨t, ht⟩ := Finset.card_eq_one.1 hcard1
        have hzt : z = t := by
          rw [← Finset.mem_singleton, ← ht, hfar_eq]; exact hzl
        constructor
        · intro hw
          have : w ∈ far := by simp [far, hw]
          rw [ht, Finset.mem_singleton] at this
          rw [this, hzt]
        · rintro rfl
          have : w ∈ far := by rw [hfar_eq]; exact hzl
          simpa [far] using this
  calc ((square G).maxDegree : ℕ∞) + 2 * (square G).radius
      ≤ ((square G).maxDegree : ℕ∞) + 2 * (((r + 1) / 2 : ℕ) : ℕ∞) := by
        gcongr
    _ = (((square G).maxDegree + 2 * ((r + 1) / 2) : ℕ) : ℕ∞) := by norm_cast
    _ ≤ (maxLeaf G + bipNum G : ℕ) := by exact_mod_cast key

end GraffitiPC
