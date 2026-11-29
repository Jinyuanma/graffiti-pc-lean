import GraffitiPC.Tree
import GraffitiPC.Proof235.TotalDomination
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! Two bounds relating spanning-tree leaves to vertex degrees and total domination. -/

namespace GraffitiPC.Proof258To260

open Classical SimpleGraph
open scoped BigOperators

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

theorem degree_pos (hG : G.Connected) (hn : 2 ≤ Fintype.card V) (v : V) :
    0 < G.degree v :=
  (G.degree_pos_iff_exists_adj v).mpr (exists_adj_of_connected hG hn v)

theorem leafCount_eq_card_degree_one (T : SimpleGraph V) :
    leafCount T = (Finset.univ.filter fun v => T.degree v = 1).card := by
  unfold leafCount
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← card_neighborFinset_eq_degree, Finset.card_eq_one]
  exact ⟨fun ⟨w, hw, hu⟩ => ⟨w, Finset.eq_singleton_iff_unique_mem.mpr
    ⟨by simpa using hw, fun z hz => hu z (by simpa using hz)⟩⟩,
    fun ⟨w, hw⟩ => by
      obtain ⟨ha, hu⟩ := Finset.eq_singleton_iff_unique_mem.mp hw
      exact ⟨w, by simpa using ha, fun z hz => hu z (by simpa using hz)⟩⟩

/-- A nontrivial tree has at least two leaves. The sum of the degrees
over any vertex set is at most twice its size plus the leaf count minus two. -/
theorem tree_degree_bounds {T : SimpleGraph V} (hT : T.IsTree)
    (hn : 2 ≤ Fintype.card V) (S : Finset V) :
    2 ≤ leafCount T ∧ (∑ v ∈ S, T.degree v) + 2 ≤ 2 * S.card + leafCount T := by
  classical
  let extra (v : V) : ℤ := (T.degree v : ℤ) + (if T.degree v = 1 then 1 else 0) - 2
  have extra_nonneg (v : V) : 0 ≤ extra v := by
    have hv := degree_pos hT.isConnected hn v
    unfold extra
    split <;> omega
  have hsum : ∑ v ∈ S, extra v ≤ ∑ v, extra v :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun v _ _ => extra_nonneg v
  have hupper : (∑ v ∈ S, (T.degree v : ℤ)) ≤ 2 * (S.card : ℤ) + ∑ v ∈ S, extra v := by
    have h := Finset.sum_le_sum (s := S) (fun v (_ : v ∈ S) =>
      show (T.degree v : ℤ) ≤ 2 + extra v by unfold extra; split <;> omega)
    simpa [Finset.sum_add_distrib, mul_comm] using h
  have hdegrees : (∑ v, (T.degree v : ℤ)) = 2 * (T.edgeFinset.card : ℤ) := by
    exact_mod_cast T.sum_degrees_eq_twice_card_edges
  have hleaves : (∑ v, if T.degree v = 1 then (1 : ℤ) else 0) = (leafCount T : ℤ) := by
    rw [leafCount_eq_card_degree_one, ← Finset.sum_filter]
    simp
  have htotal : (∑ v, extra v) + 2 = (leafCount T : ℤ) := by
    have hedges := hT.card_edgeFinset
    simp only [extra, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, Finset.card_univ, hdegrees, hleaves]
    omega
  constructor
  · have hnonneg : 0 ≤ ∑ v, extra v := Finset.sum_nonneg fun v _ => extra_nonneg v
    exact_mod_cast (show (2 : ℤ) ≤ (leafCount T : ℤ) by omega)
  · have h : (∑ v ∈ S, (T.degree v : ℤ)) + 2 ≤ 2 * (S.card : ℤ) + (leafCount T : ℤ) := by
      omega
    exact_mod_cast h

omit [Fintype V] in
private theorem cds_of_totalDominating {D : Finset V} (hG : G.Connected)
    (hD : IsTotalDominating G D) (hconn : ConnSet G D) : IsCDS G D := by
  letI := hG.nonempty
  obtain ⟨d, hd, _⟩ := hD (Classical.arbitrary V)
  exact ⟨⟨d, hd⟩, hconn, fun v => Or.inr (hD v)⟩

theorem order_le_leaves_add_twice_totalDomination (hG : G.Connected)
    (hn : 2 ≤ Fintype.card V) :
    Fintype.card V + 2 ≤ maxLeaf G + 2 * totalDominationNumber G := by
  obtain ⟨D, hD, hcard⟩ := exists_minimum_totalDominating hG hn
  obtain ⟨C, hC, hDC, hbound⟩ := Proof235.totalDominating_connected_superset hG hD
  have hCdom : IsTotalDominating G C := fun v => by
    obtain ⟨w, hw, hvw⟩ := hD v
    exact ⟨w, hDC hw, hvw⟩
  have hle := le_maxLeaf_of_cds hn (cds_of_totalDominating hG hCdom hC)
  omega

theorem two_le_totalDomination (hG : G.Connected) (hn : 2 ≤ Fintype.card V) :
    2 ≤ totalDominationNumber G := by
  letI := hG.nonempty
  obtain ⟨D, hD, hcard⟩ := exists_minimum_totalDominating hG hn
  rw [← hcard]
  exact Proof235.totalDominating_card_ge_two hD

private theorem small_totalDominating_connected (hG : G.Connected) {D : Finset V}
    (hD : IsTotalDominating G D) (hcard : D.card ≤ 3) : ConnSet G D := by
  letI := hG.nonempty
  obtain ⟨a, ha, _⟩ := hD (Classical.arbitrary V)
  obtain ⟨b, hb, hab⟩ := hD a
  let P : Finset V := {a, b}
  have hPD : P ⊆ D := by simp [P, Finset.insert_subset_iff, ha, hb]
  have hP : ConnSet G P :=
    (connSet_singleton b).cons (Finset.mem_singleton_self b) (Or.inr hab)
  have hdif : (D \ P).card ≤ 1 := by
    rw [Finset.card_sdiff hPD, show P.card = 2 from Finset.card_pair hab.ne]
    omega
  have hroot : ∀ w ∈ D, ∃ p : G.Walk w a, WalkIn D p := by
    intro w hw
    by_cases hwP : w ∈ P
    · obtain ⟨p, hp⟩ := hP w hwP a (by simp [P])
      exact ⟨p, walkIn_mono hp hPD⟩
    · obtain ⟨z, hz, hwz⟩ := hD w
      have hzP : z ∈ P := Classical.byContradiction fun hnz =>
        hwz.ne (Finset.card_le_one.mp hdif w (Finset.mem_sdiff.mpr ⟨hw, hwP⟩)
          z (Finset.mem_sdiff.mpr ⟨hz, hnz⟩))
      obtain ⟨p, hp⟩ := hP z hzP a (by simp [P])
      exact ⟨p.cons hwz, walkIn_cons hwz hw (walkIn_mono hp hPD)⟩
  exact connSet_of_root hroot

theorem order_le_leaves_add_small_totalDomination (hG : G.Connected)
    (hn : 2 ≤ Fintype.card V) (hk : totalDominationNumber G ≤ 3) :
    Fintype.card V ≤ maxLeaf G + totalDominationNumber G := by
  obtain ⟨D, hD, hcard⟩ := exists_minimum_totalDominating hG hn
  rw [← hcard]
  exact le_maxLeaf_of_cds hn (cds_of_totalDominating hG hD
    (small_totalDominating_connected hG hD (hcard ▸ hk)))

theorem two_le_maxLeaf (hG : G.Connected) (hn : 2 ≤ Fintype.card V) :
    2 ≤ maxLeaf G := by
  obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
  exact (tree_degree_bounds hT hn Finset.univ).1.trans (leafCount_le_maxLeaf hTG hT)

/-- The catalogue's ratio form follows from the natural-number inequality
because a connected graph on at least two vertices has positive maximum leaf count. -/
theorem ratio_le_totalDomination (hG : G.Connected) (hn : 2 ≤ Fintype.card V) {q : ℕ}
    (h : 2 * q ≤ totalDominationNumber G * maxLeaf G) :
    (2 * (q : ℚ)) / (maxLeaf G : ℚ) ≤ (totalDominationNumber G : ℚ) := by
  have hpos : (0 : ℚ) < (maxLeaf G : ℚ) := by
    exact_mod_cast (show 0 < maxLeaf G from (by decide : 0 < 2).trans_le (two_le_maxLeaf hG hn))
  apply (div_le_iff₀ hpos).mpr
  exact_mod_cast h

end GraffitiPC.Proof258To260
