import GraffitiPC.Counterexample.Graph
import GraffitiPC.SquareMetric
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum

/-!
# Distance calculations for the counterexample to Graffiti.pc 184 and 185

The mean distances are computed from the square's distance matrix.
-/

open scoped BigOperators

namespace GraffitiPC

namespace Counterexample

open Classical

private def distCode (u v : V) : ℕ :=
  if u = v then 0
  else if u.val < 6 ∨ v.val < 6 ∨ group u = group v then 1
  else 2

/-- In the square every central vertex is universal. The only nonedges between
distinct vertices are pairs in different outer cliques. -/
private theorem square_adj_iff_core_or_same_group {u v : V} :
    (square graph).Adj u v ↔ u ≠ v ∧ (core u ∨ core v ∨ group u = group v) := by
  have same_group_of_same_connector {x y : V} (h : connector x = connector y) :
      group x = group y := by
    unfold group connector at *
    omega
  constructor
  · rintro ⟨hne, h | ⟨w, huw, hwv⟩⟩
    · refine ⟨hne, ?_⟩
      by_cases hu : core u
      · exact Or.inl hu
      by_cases hv : core v
      · exact Or.inr (Or.inl hv)
      exact Or.inr (Or.inr (by simpa [hu, hv] using (graph_adj_iff.mp h).2))
    · refine ⟨hne, ?_⟩
      by_cases hu : core u
      · exact Or.inl hu
      by_cases hv : core v
      · exact Or.inr (Or.inl hv)
      by_cases hw : core w
      · have h1 : w.val = connector u := by
          simpa [hu, hw] using (graph_adj_iff.mp huw).2
        have h2 : w.val = connector v := by
          simpa [hv, hw] using (graph_adj_iff.mp hwv).2
        exact Or.inr (Or.inr (same_group_of_same_connector (h1.symm.trans h2)))
      · have h1 : group u = group w := by
          simpa [hu, hw] using (graph_adj_iff.mp huw).2
        have h2 : group w = group v := by
          simpa [hv, hw] using (graph_adj_iff.mp hwv).2
        exact Or.inr (Or.inr (h1.trans h2))
  · rintro ⟨hne, hGroup⟩
    by_cases hu : core u
    · by_cases hv : core v
      · exact le_square graph (adj_of_core hu hv hne)
      · by_cases h : u = parent v
        · exact le_square graph (h.symm ▸ (adj_parent hv).symm)
        · exact ⟨hne, Or.inr ⟨parent v, adj_of_core hu (core_parent v) h,
            (adj_parent hv).symm⟩⟩
    · by_cases hv : core v
      · by_cases h : v = parent u
        · exact le_square graph (h.symm ▸ adj_parent hu)
        · exact ⟨hne, Or.inr ⟨parent u, adj_parent hu,
            adj_of_core (core_parent u) hv (fun he => h he.symm)⟩⟩
      · exact le_square graph (adj_of_outer_group hu hv
          ((hGroup.resolve_left hu).resolve_left hv) hne)

private theorem dist_eq_distCode (u v : V) : (square graph).dist u v = distCode u v := by
  by_cases he : u = v
  · subst v
    simp [distCode]
  have adjacency := square_adj_iff_core_or_same_group (u := u) (v := v)
  change (square graph).Adj u v ↔
    u ≠ v ∧ (u.val < 6 ∨ v.val < 6 ∨ group u = group v) at adjacency
  by_cases h : u.val < 6 ∨ v.val < 6 ∨ group u = group v
  · rw [distCode, if_neg he, if_pos h]
    exact SimpleGraph.dist_eq_one_iff_adj.mpr (adjacency.mpr ⟨he, h⟩)
  · rw [distCode, if_neg he, if_neg h]
    have h0u : (square graph).Adj u 0 :=
      square_adj_iff_core_or_same_group.mpr ⟨by
        rintro rfl
        exact h (Or.inl (by decide)), Or.inr (Or.inl (by decide))⟩
    have h0v : (square graph).Adj (0 : V) v :=
      square_adj_iff_core_or_same_group.mpr ⟨by
        rintro rfl
        exact h (Or.inr (Or.inl (by decide))), Or.inl (by decide)⟩
    have hu2 := SimpleGraph.dist_le
      (SimpleGraph.Walk.cons h0u (SimpleGraph.Walk.cons h0v SimpleGraph.Walk.nil))
    have hl2 := (connected_square graph_connected).one_lt_dist_of_ne_of_not_adj he
      (fun hadj => h (adjacency.mp hadj).2)
    simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hu2
    omega

private theorem edist_eq_distCode (u v : V) :
    (square graph).edist u v = (distCode u v : ℕ∞) := by
  rw [← dist_eq_distCode]
  exact (ENat.coe_toNat (SimpleGraph.edist_ne_top_iff_reachable.mpr
    (connected_square graph_connected u v))).symm

/-- The peripheral vertices of the square are exactly those in the three outer cliques. -/
private theorem periphery_square :
    periphery (square graph) = Finset.univ.filter (fun v : V => ¬ v.val < 6) := by
  classical
  have hdiam : (square graph).ediam = 2 := by
    refine le_antisymm (SimpleGraph.ediam_le_of_edist_le fun u v => ?_) ?_
    · rw [edist_eq_distCode]
      have hcode : distCode u v ≤ 2 := by
        unfold distCode
        split
        · omega
        · split <;> omega
      exact_mod_cast hcode
    · have h : (square graph).edist (6 : V) 22 = 2 := by
        rw [edist_eq_distCode]
        decide
      rw [← h]
      exact SimpleGraph.edist_le_ediam
  ext u
  simp only [periphery, Finset.mem_filter, Finset.mem_univ, true_and, hdiam]
  by_cases hu : u.val < 6
  · have h : (square graph).eccent u ≤ 1 := by
      rw [SimpleGraph.eccent, iSup_le_iff]
      intro v
      rw [edist_eq_distCode]
      exact_mod_cast (show distCode u v ≤ 1 by simp [distCode, hu]; split <;> omega)
    simp only [hu, not_true_eq_false, iff_false]
    intro he
    rw [he] at h
    exact (by decide : ¬ (2 : ℕ∞) ≤ 1) h
  · have h : ∃ v : V, distCode u v = 2 := by
      by_cases hg : group u = 0
      · refine ⟨22, ?_⟩
        have h22 : group (22 : V) = 1 := by decide
        have hne : u ≠ 22 := fun h => by rw [h, h22] at hg; omega
        have h22_outer : ¬ (22 : V).val < 6 := by decide
        rw [distCode, if_neg hne, if_neg]
        simp [hu, h22_outer, h22, hg]
      · refine ⟨6, ?_⟩
        have h6 : group (6 : V) = 0 := by decide
        have hne : u ≠ 6 := fun h => hg (h ▸ h6)
        have h6_outer : ¬ (6 : V).val < 6 := by decide
        rw [distCode, if_neg hne, if_neg]
        simp [hu, h6_outer, h6, hg]
    obtain ⟨v, hv⟩ := h
    have h2 : (2 : ℕ∞) ≤ (square graph).eccent u := by
      have he := SimpleGraph.edist_le_eccent (G := square graph) (u := u) (v := v)
      rwa [edist_eq_distCode, hv] at he
    have hle : (square graph).eccent u ≤ 2 := hdiam ▸ SimpleGraph.eccent_le_ediam
    simp [hu, le_antisymm hle h2]

/-- The square has maximum degree 53, attained at a central vertex. -/
theorem square_maxDegree : (square graph).maxDegree = 53 := by
  classical
  have h0 : (square graph).neighborFinset (0 : V) = Finset.univ.erase 0 := by
    ext v
    simp [SimpleGraph.mem_neighborFinset, square_adj_iff_core_or_same_group, core, ne_comm]
  have hdeg : (square graph).degree (0 : V) = 53 := by
    change ((square graph).neighborFinset (0 : V)).card = 53
    rw [h0, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hlo := (square graph).degree_le_maxDegree (0 : V)
  have hhi := (square graph).maxDegree_lt_card_verts
  rw [Fintype.card_fin] at hhi
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
/-- The sum of all distances in the square. -/
private theorem sum_dist : (∑ u : V, ∑ v : V, (square graph).dist u v) = 4398 := by
  simp_rw [dist_eq_distCode]
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
/-- The sum of the distances from the peripheral vertices of the square. -/
private theorem sum_dist_periphery :
    (∑ u ∈ periphery (square graph), ∑ v : V, (square graph).dist u v) = 4080 := by
  rw [periphery_square]
  simp_rw [dist_eq_distCode]
  decide

private theorem card_periphery : (periphery (square graph)).card = 48 := by
  rw [periphery_square]
  decide

/-- The mean distance over ordered pairs of distinct vertices of the square. -/
theorem square_averageDistance : averageDistance (square graph) = 733 / 477 := by
  unfold averageDistance
  rw [sum_dist, Fintype.card_fin]
  norm_num

/-- The mean distance over all ordered pairs of vertices of the square. -/
theorem square_averageDistanceWithSelf :
    averageDistanceWithSelf (square graph) = 733 / 486 := by
  unfold averageDistanceWithSelf
  rw [sum_dist, Fintype.card_fin]
  norm_num

/-- The mean distance over ordered distinct pairs starting at a peripheral vertex. -/
theorem square_peripheryAverageDistance :
    peripheryAverageDistance (square graph) = 85 / 53 := by
  unfold peripheryAverageDistance
  rw [sum_dist_periphery, card_periphery, Fintype.card_fin]
  norm_num

/-- The mean distance over ordered pairs starting at a peripheral vertex, self-pairs included. -/
theorem square_peripheryAverageDistanceWithSelf :
    peripheryAverageDistanceWithSelf (square graph) = 85 / 54 := by
  unfold peripheryAverageDistanceWithSelf
  rw [sum_dist_periphery, card_periphery, Fintype.card_fin]
  norm_num

end Counterexample
end GraffitiPC
