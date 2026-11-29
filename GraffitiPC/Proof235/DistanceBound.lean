import GraffitiPC.Proof235.TotalDomination
import GraffitiPC.SquareMetric
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-! Three-vertex distance bounds for Conjecture 235.

A total dominating set lies in a connected set of size at most twice
its size minus two. Connect three prescribed vertices to this set, and
count a shortest path and the prefix of a second path up to their first
intersection.
-/

namespace GraffitiPC

open Classical SimpleGraph

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Maximum distance to the set of vertices with maximum eccentricity.
The value is zero when every vertex is peripheral. -/
noncomputable def peripheryEccentricity (G : SimpleGraph V) : ℕ :=
  Finset.univ.sup fun x =>
    if h : (periphery G).Nonempty then (periphery G).inf' h (G.dist x) else 0

namespace Proof235

theorem mem_periphery_iff (x : V) :
    x ∈ periphery G ↔ G.eccent x = G.ediam := by simp [periphery]

theorem periphery_nonempty (hG : G.Connected) : (periphery G).Nonempty := by
  letI := hG.nonempty
  obtain ⟨x, hx⟩ := G.exists_eccent_eq_ediam_of_finite
  exact ⟨x, (mem_periphery_iff x).mpr hx⟩

omit [Fintype V] in
theorem edist_eq_coe_dist (hG : G.Connected) (x y : V) :
    G.edist x y = (G.dist x y : ℕ∞) :=
  (ENat.coe_toNat ((edist_ne_top_iff_reachable).mpr (hG x y))).symm

theorem exists_diametral_peripheral_pair (hG : G.Connected) :
    ∃ u ∈ periphery G, ∃ v ∈ periphery G, G.dist u v = G.diam := by
  letI := hG.nonempty
  obtain ⟨u, v, huv⟩ := G.exists_edist_eq_ediam_of_finite
  have hu : G.eccent u = G.ediam :=
    le_antisymm eccent_le_ediam (huv ▸ edist_le_eccent)
  have hvu : G.edist v u = G.ediam := (G.edist_comm).trans huv
  have hv : G.eccent v = G.ediam :=
    le_antisymm eccent_le_ediam (hvu ▸ edist_le_eccent)
  exact ⟨u, (mem_periphery_iff u).mpr hu, v, (mem_periphery_iff v).mpr hv,
    congrArg ENat.toNat huv⟩

omit [Fintype V] in
private theorem three_distances_le_of_connected_set {C : Finset V} (hC : ConnSet G C)
    {x y z : V} (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C) :
    G.dist x y + G.dist x z + G.dist y z + 2 ≤ 2 * C.card := by
  classical
  let H := G.induce (C : Set V)
  let X : (C : Set V) := ⟨x, hx⟩
  let Y : (C : Set V) := ⟨y, hy⟩
  let Z : (C : Set V) := ⟨z, hz⟩
  have hreach (a b : (C : Set V)) : H.Reachable a b := by
    obtain ⟨p, hp⟩ := hC a a.property b b.property
    let X : Set V := {v | v ∈ p.support}
    have hX : X ⊆ (C : Set V) := fun _ hv => hp _ hv
    have hr := p.connected_induce_support.preconnected
      (⟨a, p.start_mem_support⟩ : X) ⟨b, p.end_mem_support⟩
    exact hr.map (SimpleGraph.induceHomOfLE G hX).toHom
  obtain ⟨p, hp, _⟩ := (hreach X Y).exists_path_of_dist
  obtain ⟨q, hq, _⟩ := (hreach Z X).exists_path_of_dist
  let P := p.support.toFinset
  have hmeet : {v ∈ P | v ∈ q.support}.Nonempty :=
    ⟨X, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr p.start_mem_support, q.end_mem_support⟩⟩
  obtain ⟨w, hwP, hwq, hfirst⟩ := q.exists_mem_support_forall_mem_support_imp_eq P hmeet
  have hwp : w ∈ p.support := List.mem_toFinset.mp hwP
  let r := q.takeUntil w hwq
  let R := r.support.toFinset
  have hinter : (P ∩ R).card ≤ 1 := by
    have hsub : P ∩ R ⊆ {w} := by
      intro v hv
      obtain ⟨hvP, hvR⟩ := Finset.mem_inter.mp hv
      exact Finset.mem_singleton.mpr (hfirst v hvP (List.mem_toFinset.mp hvR))
    simpa using Finset.card_le_card hsub
  have hp_card : P.card = p.length + 1 :=
    (List.toFinset_card_of_nodup hp.support_nodup).trans p.length_support
  have hr_card : R.card = r.length + 1 :=
    (List.toFinset_card_of_nodup (hq.takeUntil hwq).support_nodup).trans r.length_support
  have hunion : (P ∪ R).card ≤ C.card := by
    simpa using (Finset.card_le_univ (P ∪ R))
  have hcount := Finset.card_union_add_card_inter P R
  let f : H →g G := (SimpleGraph.Embedding.induce (C : Set V)).toHom
  have hxy : G.dist x y ≤ p.length := by simpa [f] using G.dist_le (p.map f)
  have hxz : G.dist x z ≤ (p.takeUntil w hwp).length + r.length := by
    simpa [f, Walk.length_append] using
      G.dist_le (((p.takeUntil w hwp).append r.reverse).map f)
  have hyz : G.dist y z ≤ (p.dropUntil w hwp).length + r.length := by
    simpa [f, Walk.length_append] using
      G.dist_le (((p.dropUntil w hwp).reverse.append r.reverse).map f)
  have hsplit : (p.takeUntil w hwp).length + (p.dropUntil w hwp).length = p.length := by
    rw [← Walk.length_append, Walk.take_spec]
  omega

/-- The sum of the three pairwise distances is at most four times the size
of a total dominating set (Henning–Yeo, 2014). -/
theorem three_distances_le (hG : G.Connected) {D : Finset V} (hD : IsTotalDominating G D)
    (x y z : V) : G.dist x y + G.dist x z + G.dist y z ≤ 4 * D.card := by
  classical
  obtain ⟨C, hC, hDC, hc⟩ := totalDominating_connected_superset hG hD
  obtain ⟨a, haD, hxa⟩ := hD x
  obtain ⟨b, hbD, hyb⟩ := hD y
  obtain ⟨c, hcD, hzc⟩ := hD z
  let C' := insert x (insert y (insert z C))
  have hC' : ConnSet G C' :=
    ((hC.cons (hDC hcD) (Or.inr hzc)).cons
      (Finset.mem_insert_of_mem (hDC hbD)) (Or.inr hyb)).cons
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hDC haD))) (Or.inr hxa)
  have hcard : C'.card ≤ C.card + 3 := by
    have hx := Finset.card_insert_le x (insert y (insert z C))
    have hy := Finset.card_insert_le y (insert z C)
    have hz := Finset.card_insert_le z C
    unfold C'
    omega
  have hdist := three_distances_le_of_connected_set hC'
    (x := x) (y := y) (z := z) (by simp [C']) (by simp [C']) (by simp [C'])
  omega

/-- A vertex at maximum distance to the periphery is at least that far
from every peripheral vertex. -/
theorem exists_far_from_periphery (hG : G.Connected) :
    ∃ x : V, ∀ y ∈ periphery G, peripheryEccentricity G ≤ G.dist x y := by
  classical
  letI := hG.nonempty
  have hB := periphery_nonempty hG
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun x => (periphery G).inf' hB (G.dist x))
  refine ⟨x, fun y hy => ?_⟩
  simpa only [peripheryEccentricity, dif_pos hB, hx] using
    (Finset.inf'_le (G.dist x) hy)

/-- A positive distance to the periphery is strictly less than the diameter. -/
theorem peripheryEccentricity_lt_diam (hG : G.Connected)
    (he : 0 < peripheryEccentricity G) : peripheryEccentricity G < G.diam := by
  letI := hG.nonempty
  obtain ⟨x, hx⟩ := exists_far_from_periphery hG
  obtain ⟨u, hu⟩ := periphery_nonempty hG
  have hxB : x ∉ periphery G := by
    intro h
    have hzero := hx x h
    rw [dist_self] at hzero
    omega
  have hlt : G.eccent x < G.ediam :=
    lt_of_le_of_ne eccent_le_ediam (fun h => hxB ((mem_periphery_iff x).mpr h))
  have hdtop := (connected_iff_ediam_ne_top (G := G)).mp hG
  have hdist : G.edist x u < (G.diam : ℕ∞) := by
    rw [SimpleGraph.diam, ENat.coe_toNat hdtop]
    exact edist_le_eccent.trans_lt hlt
  rw [edist_eq_coe_dist hG] at hdist
  exact (hx u hu).trans_lt (ENat.coe_lt_coe.mp hdist)

/-- A peripheral-distance bound sufficient for Conjecture 235 except for
two small cases. Its derivation uses the three-distance inequality. -/
theorem periphery_bound (hG : G.Connected)
    {D : Finset V} (hD : IsTotalDominating G D) :
    3 * peripheryEccentricity G + 1 ≤ 4 * D.card := by
  letI := hG.nonempty
  by_cases he : peripheryEccentricity G = 0
  · have hD2 := totalDominating_card_ge_two hD
    omega
  obtain ⟨x, hx⟩ := exists_far_from_periphery hG
  obtain ⟨u, hu, v, hv, huv⟩ := exists_diametral_peripheral_pair hG
  have hxu := hx u hu
  have hxv := hx v hv
  have hd := peripheryEccentricity_lt_diam hG (Nat.pos_of_ne_zero he)
  have h := three_distances_le hG hD x u v
  omega

/-- A vertex far from the periphery and two diametral endpoints force
five distinct members of any total dominating set. -/
theorem totalDominating_card_ge_five_of_peripheryEccentricity
    (hG : G.Connected) {D : Finset V} (hD : IsTotalDominating G D)
    (he : 5 ≤ peripheryEccentricity G) : 5 ≤ D.card := by
  classical
  obtain ⟨x, hx⟩ := exists_far_from_periphery hG
  obtain ⟨u, hu, v, hv, huv⟩ := exists_diametral_peripheral_pair hG
  have hxu := hx u hu
  have hxv := hx v hv
  have hd := peripheryEccentricity_lt_diam hG (by omega)
  obtain ⟨w, hwD, hxw⟩ := hD x
  obtain ⟨a, haD, hua⟩ := hD u
  obtain ⟨b, hbD, hab⟩ := hD a
  obtain ⟨c, hcD, hvc⟩ := hD v
  obtain ⟨d, hdD, hcd⟩ := hD c
  let U : Finset V := {a, b}
  let W : Finset V := {c, d}
  have hball {s t r : V} (hst : G.Adj s t) (htr : G.Adj t r) (y : V)
      (hy : y ∈ ({t, r} : Finset V)) : G.dist s y ≤ 2 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · rw [dist_eq_one_iff_adj.mpr hst]
      decide
    · exact dist_le_two_of_withinTwo (Or.inr (Or.inr ⟨t, hst, htr⟩))
  have hU : ∀ y ∈ U, G.dist u y ≤ 2 := fun y hy => hball hua hab y hy
  have hW : ∀ y ∈ W, G.dist v y ≤ 2 := fun y hy => hball hvc hcd y hy
  have hdisj : Disjoint U W := Finset.disjoint_left.mpr fun y hyU hyW => by
    have htri := hG.dist_triangle (u := u) (v := y) (w := v)
    rw [dist_comm (u := y) (v := v)] at htri
    have := hU y hyU
    have := hW y hyW
    omega
  have hw : w ∉ U ∪ W := by
    intro hm
    have hxw' := dist_eq_one_iff_adj.mpr hxw
    rcases Finset.mem_union.mp hm with hwU | hwW
    · have htri := hG.dist_triangle (u := x) (v := w) (w := u)
      rw [dist_comm (u := w) (v := u)] at htri
      have := hU w hwU
      omega
    · have htri := hG.dist_triangle (u := x) (v := w) (w := v)
      rw [dist_comm (u := w) (v := v)] at htri
      have := hW w hwW
      omega
  have hsub : insert w (U ∪ W) ⊆ D := by
    exact Finset.insert_subset_iff.mpr ⟨hwD, Finset.union_subset
      (by simp [U, Finset.insert_subset_iff, haD, hbD])
      (by simp [W, Finset.insert_subset_iff, hcD, hdD])⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_not_mem hw, Finset.card_union_of_disjoint hdisj] at hcard
  simpa [U, W, Finset.card_pair hab.ne, Finset.card_pair hcd.ne] using hcard

end Proof235
end GraffitiPC
