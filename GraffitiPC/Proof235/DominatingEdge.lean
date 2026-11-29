import GraffitiPC.Proof235.DistanceBound
import Mathlib.Combinatorics.SimpleGraph.Coloring

/-! The case of a bipartite graph with a total dominating edge. -/

namespace GraffitiPC.Proof235

open SimpleGraph

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

private theorem peripheryEccentricity_le (hG : G.Connected) {k : ℕ}
    (h : ∀ x : V, ∃ y ∈ periphery G, G.dist x y ≤ k) :
    peripheryEccentricity G ≤ k := by
  classical
  simp only [peripheryEccentricity, dif_pos (periphery_nonempty hG)]
  apply Finset.sup_le
  intro x _
  obtain ⟨y, hy, hd⟩ := h x
  exact (Finset.inf'_le (G.dist x) hy).trans hd

private theorem mem_periphery_of_dist_ge (hG : G.Connected) {x y : V}
    (h : G.diam ≤ G.dist x y) : x ∈ periphery G := by
  letI := hG.nonempty
  have htop := (SimpleGraph.connected_iff_ediam_ne_top (G := G)).mp hG
  apply (mem_periphery_iff x).mpr
  apply le_antisymm eccent_le_ediam
  calc
    G.ediam = (G.diam : ℕ∞) := (ENat.coe_toNat htop).symm
    _ ≤ (G.dist x y : ℕ∞) := ENat.coe_le_coe.mpr h
    _ = G.edist x y := (edist_eq_coe_dist hG x y).symm
    _ ≤ G.eccent x := edist_le_eccent

omit [Fintype V] in
private theorem diam_le_of_dist_le (hG : G.Connected) {k : ℕ}
    (h : ∀ x y : V, G.dist x y ≤ k) : G.diam ≤ k := by
  letI := hG.nonempty
  obtain ⟨x, y, hxy⟩ := G.exists_dist_eq_diam
  exact hxy ▸ h x y

omit [Fintype V] in
private theorem same_color_not_adj (f : G.Coloring (Fin 2)) {x y : V}
    (h : f x = f y) : ¬ G.Adj x y := fun he => f.valid he h

omit [Fintype V] in
private theorem common_neighbor_same_color (f : G.Coloring (Fin 2)) {x y w : V}
    (hx : G.Adj x w) (hy : G.Adj y w) : f x = f y := by
  have h₁ := f.valid hx
  have h₂ := f.valid hy
  have hx' := (f x).isLt
  have hy' := (f y).isLt
  have hw' := (f w).isLt
  have h₁' : (f x).val ≠ (f w).val := fun h => h₁ (Fin.ext h)
  have h₂' : (f y).val ≠ (f w).val := fun h => h₂ (Fin.ext h)
  apply Fin.ext
  omega

omit [Fintype V] in
private theorem dist_ge_three_of_diff_color (hG : G.Connected) (f : G.Coloring (Fin 2))
    {x y : V} (hc : f x ≠ f y) (ha : ¬ G.Adj x y) : 3 ≤ G.dist x y := by
  by_contra! h
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist x y
  cases p with
  | nil => exact hc rfl
  | cons e q =>
    cases q with
    | nil => exact ha e
    | cons e' q =>
      cases q with
      | nil => exact hc (common_neighbor_same_color f e e'.symm)
      | cons e'' q => simp only [Walk.length_cons] at hp; omega

/-- For a bipartite graph with a total dominating edge, every vertex lies
in the periphery or has a peripheral neighbor. -/
theorem periphery_le_one_of_totalDominating_pair (hG : G.Connected)
    (hB : G.Colorable 2) {D : Finset V} (hD : IsTotalDominating G D)
    (hc : D.card = 2) : peripheryEccentricity G ≤ 1 := by
  classical
  letI := hG.nonempty
  obtain ⟨f⟩ := hB
  obtain ⟨u, v, huv, rfl⟩ := totalDominating_card_two_eq_pair hD hc
  have hcover (x : V) : G.Adj x u ∨ G.Adj x v := by
    obtain ⟨a, ha, hxa⟩ := hD x
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    exact ha.elim (fun h => Or.inl (h ▸ hxa)) (fun h => Or.inr (h ▸ hxa))
  have hparts (x : V) : f x = f u ∨ f x = f v :=
    (hcover x).elim
      (fun h => Or.inr (common_neighbor_same_color f h huv.symm))
      (fun h => Or.inl (common_neighbor_same_color f h huv))
  have hU {x : V} (hx : f x = f u) : G.Adj x v :=
    (hcover x).resolve_left (same_color_not_adj f hx)
  have hV {x : V} (hx : f x = f v) : G.Adj x u :=
    (hcover x).resolve_right (same_color_not_adj f hx)
  have hsame {x y : V} (h : f x = f y) : G.dist x y ≤ 2 := by
    rcases hparts x with hx | hx
    · simpa using G.dist_le (Walk.cons (hU hx) (Walk.cons (hU (h.symm.trans hx)).symm .nil))
    · simpa using G.dist_le (Walk.cons (hV hx) (Walk.cons (hV (h.symm.trans hx)).symm .nil))
  have hdiam3 : G.diam ≤ 3 := by
    apply diam_le_of_dist_le hG
    intro x y
    rcases hparts x with hx | hx <;> rcases hparts y with hy | hy
    · exact (hsame (hx.trans hy.symm)).trans (by decide)
    · simpa using G.dist_le (Walk.cons (hU hx) (Walk.cons huv.symm (Walk.cons (hV hy).symm .nil)))
    · simpa using G.dist_le (Walk.cons (hV hx) (Walk.cons huv (Walk.cons (hU hy).symm .nil)))
    · exact (hsame (hx.trans hy.symm)).trans (by decide)
  by_cases hm : ∃ a b : V, f a ≠ f b ∧ ¬ G.Adj a b
  · obtain ⟨a, b, hab, hnab⟩ := hm
    have hdab := dist_ge_three_of_diff_color hG f hab hnab
    have hdba : 3 ≤ G.dist b a := by rwa [dist_comm]
    have haB := mem_periphery_of_dist_ge hG (hdiam3.trans hdab)
    have hbB := mem_periphery_of_dist_ge hG (hdiam3.trans hdba)
    apply peripheryEccentricity_le hG (k := 1)
    intro x
    by_cases hx : x ∈ periphery G
    · exact ⟨x, hx, (dist_self (G := G) (v := x)).symm ▸ Nat.zero_le 1⟩
    have hxcross {t : V} (hc : f x ≠ f t) : G.Adj x t :=
      Classical.byContradiction fun hn =>
        hx (mem_periphery_of_dist_ge hG (hdiam3.trans
          (dist_ge_three_of_diff_color hG f hc hn)))
    by_cases hac : f x = f a
    · exact ⟨b, hbB, (dist_eq_one_iff_adj.mpr (hxcross (hac ▸ hab))).le⟩
    · exact ⟨a, haB, (dist_eq_one_iff_adj.mpr (hxcross hac)).le⟩
  · push_neg at hm
    have hd2 : G.diam ≤ 2 := diam_le_of_dist_le hG fun x y => by
      by_cases h : f x = f y
      · exact hsame h
      · rw [dist_eq_one_iff_adj.mpr (hm x y h)]
        decide
    obtain ⟨a, haB⟩ := periphery_nonempty hG
    apply peripheryEccentricity_le hG (k := 1)
    intro x
    by_cases hx : x ∈ periphery G
    · exact ⟨x, hx, (dist_self (G := G) (v := x)).symm ▸ Nat.zero_le 1⟩
    by_cases h : f x = f a
    · have hxa : x ≠ a := fun he => hx (he ▸ haB)
      have hp := hG.pos_dist_of_ne hxa
      have hn : G.dist x a ≠ 1 := fun hd => same_color_not_adj f h (dist_eq_one_iff_adj.mp hd)
      exact (hx (mem_periphery_of_dist_ge hG (by omega : G.diam ≤ G.dist x a))).elim
    · exact ⟨a, haB, (dist_eq_one_iff_adj.mpr (hm x a h)).le⟩

end GraffitiPC.Proof235
