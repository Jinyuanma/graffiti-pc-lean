import GraffitiPC.TotalDomination.WellTotal
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.IntervalCases

/-! The order bound used in the exhaustive check of WOW II 321. -/

namespace GraffitiPC

open SimpleGraph
open scoped BigOperators

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Maximum distance from a vertex, expressed in natural numbers.
On a finite connected graph this is ordinary eccentricity. -/
noncomputable def vertexEccentricity (G : SimpleGraph V) (v : V) : ℕ :=
  Finset.univ.sup fun w => G.dist v w

private theorem transmission_diameter_path (hG : G.Connected) (v w : V) :
    (G.dist v w + 1) * G.dist v w + 2 * Fintype.card V ≤
      2 * transmission G v + 2 * (G.dist v w + 1) := by
  classical
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist v w
  let n := p.length + 1
  let A := (Finset.range n).image p.getVert
  have hf (i : ℕ) (hi : i ∈ Finset.range n) : G.dist v (p.getVert i) = i :=
    (geodesic_vertex_dist hG p hp (by
      have := Finset.mem_range.mp hi
      change i < p.length + 1 at this
      omega)).1
  have hinj : Set.InjOn p.getVert ↑(Finset.range n) := by
    intro i hi j hj hij
    rw [← hf i hi, ← hf j hj, hij]
  have hAcard : A.card = n := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hsum : (∑ u ∈ A, G.dist v u) = ∑ i ∈ Finset.range n, i := by
    rw [Finset.sum_image (fun _ hi _ hj h => hinj hi hj h)]
    exact Finset.sum_congr rfl hf
  have hv : v ∈ A := by
    exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by simp [n]), p.getVert_zero⟩
  let B := Finset.univ \ A
  have hBcard : B.card + n = Fintype.card V := by
    rw [← hAcard, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ]
  have hlo : B.card ≤ ∑ u ∈ B, G.dist v u := by
    simpa using (Finset.sum_le_sum (fun u hu =>
      hG.pos_dist_of_ne (fun h => (Finset.mem_sdiff.mp hu).2 (h ▸ hv))) :
        (∑ _u ∈ B, (1 : ℕ)) ≤ ∑ u ∈ B, G.dist v u)
  have hadd : (∑ u ∈ B, G.dist v u) + (∑ u ∈ A, G.dist v u) = transmission G v :=
    Finset.sum_sdiff (Finset.subset_univ A)
  have hseries := Finset.sum_range_id_mul_two n
  have hn : n = G.dist v w + 1 := by simp [n, hp]
  have hn' : n - 1 = G.dist v w := by omega
  rw [← hsum, hn', hn] at hseries
  omega

/-- The hypothesis of WOW II 321 forces at most seven vertices.
The mean-eccentricity inequality is multiplied by the positive graph order. -/
theorem graffiti_pc_321_order_le_seven (hG : G.Connected)
    (h : Fintype.card V * (Finset.univ.sup (transmission G)) ≤
      3 * ∑ v, vertexEccentricity G v) :
    Fintype.card V ≤ 7 := by
  classical
  letI : Nonempty V := hG.nonempty
  let D := Finset.univ.sup (vertexEccentricity G)
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (vertexEccentricity G)
  obtain ⟨w, _, hw⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (G.dist v)
  have hd : G.dist v w = D := (hw.symm.trans hv.symm)
  have hs : (∑ u, vertexEccentricity G u) ≤ Fintype.card V * D := by
    simpa using (Finset.sum_le_sum (fun u hu => Finset.le_sup (f := vertexEccentricity G) hu) :
      (∑ u, vertexEccentricity G u) ≤ ∑ _u : V, D)
  have hbound : Finset.univ.sup (transmission G) ≤ 3 * D := by
    apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := V))
    exact h.trans ((Nat.mul_le_mul_left _ hs).trans_eq (by ac_rfl))
  have ht : transmission G v ≤ 3 * D :=
    (Finset.le_sup (f := transmission G) (Finset.mem_univ v)).trans hbound
  have hp := transmission_diameter_path hG v w
  rw [hd] at hp
  have hn : (D + 1) * D + 2 * Fintype.card V ≤ 6 * D + 2 * (D + 1) := by omega
  have hD : D ≤ 7 := by
    have he : ¬ D ≤ 7 → 9 * D ≤ (D + 1) * D := fun hh =>
      Nat.mul_le_mul_right D (by omega)
    omega
  interval_cases D <;> omega

end GraffitiPC
