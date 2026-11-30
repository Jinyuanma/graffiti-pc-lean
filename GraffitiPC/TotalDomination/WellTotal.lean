import GraffitiPC.Proof258To260.EvenDistance

/-! The transmission condition for well total domination (WOW II 320). -/

namespace GraffitiPC

open SimpleGraph
open scoped BigOperators

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- A total dominating set with no proper total dominating subset. -/
def IsMinimalTotalDominating (G : SimpleGraph V) (D : Finset V) : Prop :=
  IsTotalDominating G D ∧ ∀ E ⊆ D, IsTotalDominating G E → E = D

/-- Every inclusion-minimal total dominating set has the same size. -/
def WellTotallyDominated (G : SimpleGraph V) : Prop :=
  ∀ D E, IsMinimalTotalDominating G D → IsMinimalTotalDominating G E → D.card = E.card

/-- The sum of distances from one vertex. -/
noncomputable def transmission (G : SimpleGraph V) (v : V) : ℕ :=
  ∑ w, G.dist v w

omit [Fintype V] in
/-- A universal vertex forced by a leaf makes every minimal total dominator a pair. -/
theorem wellTotallyDominated_of_universal_leaf {u w : V}
    (hu : ∀ v ≠ u, G.Adj u v) (hw : ∀ v, G.Adj w v → v = u) :
    WellTotallyDominated G := by
  classical
  have hcard (D : Finset V) (hD : IsMinimalTotalDominating G D) : D.card = 2 := by
    obtain ⟨v, hv, hwv⟩ := hD.1 w
    have huD : u ∈ D := hw v hwv ▸ hv
    obtain ⟨x, hx, hux⟩ := hD.1 u
    have hpair : IsTotalDominating G {u, x} := by
      intro z
      by_cases hz : z = u
      · exact ⟨x, by simp, hz ▸ hux⟩
      · exact ⟨u, by simp, (hu z hz).symm⟩
    have heq := hD.2 {u, x} (by simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      using (And.intro huD hx)) hpair
    rw [← heq, Finset.card_pair hux.ne]
  exact fun D E hD hE => (hcard D hD).trans (hcard E hE).symm

/-- WOW II 320. The hypothesis compares the maximum even-distance count
(including distance zero) with the minimum transmission. -/
theorem graffiti_pc_320 (hG : G.Connected) (hn : 2 ≤ Fintype.card V)
    (h : (Finset.univ.sup fun v => (evenDistanceVertices G v).card) =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr hG.nonempty) (transmission G)) :
    WellTotallyDominated G := by
  classical
  letI : Nonempty V := hG.nonempty
  let n := Fintype.card V
  have hEv (w : V) : (evenDistanceVertices G w).card ≤ n - 1 := by
    obtain ⟨v, hv⟩ := exists_adj_of_connected hG hn w
    have hv' : v ∉ evenDistanceVertices G w := by
      simp [evenDistanceVertices, dist_eq_one_iff_adj.mpr hv]
    have hs : evenDistanceVertices G w ⊆ Finset.univ.erase v :=
      fun x hx => Finset.mem_erase.mpr ⟨fun he => hv' (he ▸ hx), Finset.mem_univ _⟩
    simpa [n] using Finset.card_le_card hs
  have hT (u : V) : n - 1 ≤ transmission G u := by
    calc
      n - 1 = ∑ _v ∈ Finset.univ.erase u, (1 : ℕ) := by simp [n]
      _ ≤ ∑ v ∈ Finset.univ.erase u, G.dist u v := by
        apply Finset.sum_le_sum
        intro v hv
        exact Nat.one_le_iff_ne_zero.mpr (hG.dist_eq_zero_iff.not.mpr
          (Ne.symm (Finset.mem_erase.mp hv).1))
      _ ≤ transmission G u :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  obtain ⟨u, _, hu⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty : (Finset.univ : Finset V).Nonempty)
    (transmission G)
  obtain ⟨w, _, hw⟩ := Finset.exists_mem_eq_sup Finset.univ
    Finset.univ_nonempty (fun v : V => (evenDistanceVertices G v).card)
  have heq : (evenDistanceVertices G w).card = transmission G u := by
    rw [← hw, ← hu, h]
  have huCard : transmission G u = n - 1 := le_antisymm (heq ▸ hEv w) (hT u)
  have hwCard : (evenDistanceVertices G w).card = n - 1 := heq.trans huCard
  have huAll (v : V) (hv : v ≠ u) : G.Adj u v := by
    have hsum : (∑ x ∈ Finset.univ.erase u, G.dist u x) = transmission G u := by
      rw [transmission, ← Finset.sum_erase_add _ _ (Finset.mem_univ u), dist_self, add_zero]
    have hh : ∀ x ∈ Finset.univ.erase u, (1 : ℕ) ≤ G.dist u x := by
      intro x hx
      exact Nat.one_le_iff_ne_zero.mpr
        (hG.dist_eq_zero_iff.not.mpr (Ne.symm (Finset.mem_erase.mp hx).1))
    have hpoint := (Finset.sum_eq_sum_iff_of_le hh).mp (by simp [hsum, huCard, n])
      v (Finset.mem_erase.mpr ⟨hv, Finset.mem_univ _⟩)
    exact dist_eq_one_iff_adj.mp hpoint.symm
  obtain ⟨a, ha⟩ := exists_adj_of_connected hG hn w
  have hsub : evenDistanceVertices G w ⊆ Finset.univ.erase a := by
    intro v hv
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    rintro rfl
    simp [evenDistanceVertices, dist_eq_one_iff_adj.mpr ha] at hv
  have heven := Finset.eq_of_subset_of_card_le hsub (by simp [hwCard, n])
  have huniq (v : V) (hv : G.Adj w v) : v = a := by
    by_contra hne
    have hmem : v ∈ evenDistanceVertices G w :=
      heven ▸ Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
    simp [evenDistanceVertices, dist_eq_one_iff_adj.mpr hv] at hmem
  by_cases hwu : w = u
  · subst w
    refine wellTotallyDominated_of_universal_leaf huAll (w := a) ?_
    intro v hv
    by_contra hne
    exact hv.ne ((huniq v (huAll v hne)).symm)
  · exact wellTotallyDominated_of_universal_leaf huAll
      (fun v hv => (huniq v hv).trans ((huniq u (huAll w hwu).symm).symm))

end GraffitiPC
