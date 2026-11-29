import GraffitiPC.Sets

/-! Total domination and the connected set used in the distance bound. -/

namespace GraffitiPC

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- Every vertex has a neighbor in the set, including vertices in the set itself. -/
def IsTotalDominating (G : SimpleGraph V) (D : Finset V) : Prop :=
  ∀ x, ∃ y ∈ D, G.Adj x y

/-- The minimum size of a total dominating set. It is zero if no such set exists. -/
noncomputable def totalDominationNumber [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ D : Finset V, IsTotalDominating G D ∧ D.card = k}

theorem exists_minimum_totalDominating [Fintype V] (hG : G.Connected)
    (hn : 2 ≤ Fintype.card V) :
    ∃ D : Finset V, IsTotalDominating G D ∧ D.card = totalDominationNumber G := by
  have hD : IsTotalDominating G Finset.univ :=
    fun v => (exists_adj_of_connected hG hn v).imp fun w hw => ⟨Finset.mem_univ _, hw⟩
  have hs : {k | ∃ D : Finset V, IsTotalDominating G D ∧ D.card = k}.Nonempty :=
    ⟨_, Finset.univ, hD, rfl⟩
  exact Nat.sInf_mem hs

namespace Proof235

open Classical

private theorem exists_adj_pair [Nonempty V] {D : Finset V} (hD : IsTotalDominating G D) :
    ∃ u ∈ D, ∃ v ∈ D, G.Adj u v := by
  obtain ⟨u, hu, _⟩ := hD (Classical.arbitrary V)
  obtain ⟨v, hv, huv⟩ := hD u
  exact ⟨u, hu, v, hv, huv⟩

theorem totalDominating_card_ge_two [Nonempty V] {D : Finset V} (hD : IsTotalDominating G D) :
    2 ≤ D.card := by
  classical
  obtain ⟨u, hu, v, hv, huv⟩ := exists_adj_pair hD
  rw [← Finset.card_pair huv.ne]
  exact Finset.card_le_card (by simpa [Finset.insert_subset_iff] using And.intro hu hv)

theorem totalDominating_card_two_eq_pair [Nonempty V] {D : Finset V}
    (hD : IsTotalDominating G D) (hc : D.card = 2) :
    ∃ u v, G.Adj u v ∧ D = {u, v} := by
  classical
  obtain ⟨u, hu, v, hv, huv⟩ := exists_adj_pair hD
  refine ⟨u, v, huv, (Finset.eq_of_subset_of_card_le ?_ ?_).symm⟩
  · simpa [Finset.insert_subset_iff] using And.intro hu hv
  · rw [hc, Finset.card_pair huv.ne]

variable [Fintype V]

private theorem connPair (h : G.Adj a b) : ConnSet G ({a, b} : Finset V) := by
  classical
  exact (connSet_singleton b).cons (Finset.mem_singleton_self b) (Or.inr h)

/-- Enlarging a connected set along an edge or a short chain costs at most
as many added vertices as twice the new vertices of the total dominating set. -/
private theorem exists_small_connected_superset (hG : G.Connected) {D A : Finset V}
    (hD : IsTotalDominating G D) (hA : ConnSet G A) (hAn : A.Nonempty)
    (hcount : A.card + 2 ≤ 2 * (A ∩ D).card) :
    ∃ C : Finset V, ConnSet G C ∧ D ⊆ C ∧ C.card + 2 ≤ 2 * D.card := by
  classical
  generalize he : (D \ A).card = k
  induction k using Nat.strong_induction_on generalizing A with
  | h k ih =>
    by_cases hsub : D ⊆ A
    · exact ⟨A, hA, hsub, by rwa [Finset.inter_eq_right.mpr hsub] at hcount⟩
    obtain ⟨v, hvD, hvA⟩ := Finset.not_subset.mp hsub
    let P (x : V) := Dominated G A x
    have hP {x : V} (hx : ¬ P x) : x ∉ A := fun hxA => hx (Or.inl hxA)
    have hchain : ∃ A' : Finset V, A ⊆ A' ∧ ConnSet G A' ∧
        A'.card + 2 ≤ 2 * (A' ∩ D).card ∧ (D \ A').card < (D \ A).card := by
      suffices h : ∃ B : Finset V, ConnSet G (A ∪ B) ∧
          (B \ A).card ≤ 2 * ((B \ A) ∩ D).card ∧
          0 < ((B \ A) ∩ D).card by
        obtain ⟨B, hb, hcost, hnew⟩ := h
        refine ⟨A ∪ B, Finset.subset_union_left, hb, ?_, ?_⟩
        · have hc₁ : (A ∪ B).card = A.card + (B \ A).card := by
            rw [← Finset.union_sdiff_self_eq_union, Finset.card_union_of_disjoint]
            exact Finset.disjoint_sdiff
          have hc₂ : ((A ∪ B) ∩ D).card = (A ∩ D).card + ((B \ A) ∩ D).card := by
            rw [← Finset.union_sdiff_self_eq_union, Finset.union_inter_distrib_right,
              Finset.card_union_of_disjoint]
            exact Finset.disjoint_left.mpr fun x hx hy =>
              (Finset.mem_sdiff.mp (Finset.mem_inter.mp hy).1).2 (Finset.mem_inter.mp hx).1
          omega
        · obtain ⟨x, hx⟩ := Finset.card_pos.mp hnew
          have hs : D \ (A ∪ B) ⊆ D \ A := by
            intro y hy
            obtain ⟨hyD, hyAB⟩ := Finset.mem_sdiff.mp hy
            exact Finset.mem_sdiff.mpr ⟨hyD, fun hyA => hyAB (Finset.mem_union_left _ hyA)⟩
          apply Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs, ?_⟩)
          intro heq
          have hx₁ := Finset.mem_inter.mp hx
          have hx₂ := Finset.mem_sdiff.mp hx₁.1
          have hxsmall : x ∈ D \ (A ∪ B) := heq ▸ Finset.mem_sdiff.mpr ⟨hx₁.2, hx₂.2⟩
          exact (Finset.mem_sdiff.mp hxsmall).2 (Finset.mem_union_right _ hx₂.1)
      by_cases hvP : P v
      · obtain ⟨a, ha, hva⟩ := hvP.resolve_left hvA
        refine ⟨{v}, ?_, ?_, ?_⟩
        · rw [Finset.union_comm, ← Finset.insert_eq]
          exact hA.cons ha (Or.inr hva)
        · have hc := Finset.card_le_card (s := ({v} \ A : Finset V))
            (t := {v}) Finset.sdiff_subset
          have hp : 0 < (({v} \ A : Finset V) ∩ D).card :=
            Finset.card_pos.mpr ⟨v, by simp [hvA, hvD]⟩
          rw [Finset.card_singleton] at hc
          omega
        · exact Finset.card_pos.mpr ⟨v, by simp [hvA, hvD]⟩
      · obtain ⟨a, ha⟩ := hAn
        obtain ⟨p⟩ := hG a v
        obtain ⟨x, y, hxy, hxP, hyP⟩ := exists_boundary_edge P p (Or.inl ha) hvP
        have hyA := hP hyP
        have hxA : x ∉ A := fun hxA => hyP (Or.inr ⟨x, hxA, hxy.symm⟩)
        obtain ⟨u, huD, hyu⟩ := hD y
        have huA : u ∉ A := fun huA => hyP (Or.inr ⟨u, huA, hyu⟩)
        obtain ⟨a', ha', hxa'⟩ := hxP.resolve_left hxA
        by_cases hxD : x ∈ D
        · refine ⟨{x}, ?_, ?_, ?_⟩
          · rw [Finset.union_comm, ← Finset.insert_eq]
            exact hA.cons ha' (Or.inr hxa')
          · have hc := Finset.card_le_card (s := ({x} \ A : Finset V))
              (t := {x}) Finset.sdiff_subset
            have hp : 0 < (({x} \ A : Finset V) ∩ D).card :=
              Finset.card_pos.mpr ⟨x, by simp [hxA, hxD]⟩
            rw [Finset.card_singleton] at hc
            omega
          · exact Finset.card_pos.mpr ⟨x, by simp [hxA, hxD]⟩
        by_cases hyD : y ∈ D
        · refine ⟨{x, y}, ?_, ?_, ?_⟩
          · exact hA.union (connPair hxy) ha' (by simp) (Or.inr hxa'.symm)
          · have hsz : ({x,y} \ A : Finset V).card ≤ 2 :=
              (Finset.card_le_card Finset.sdiff_subset).trans Finset.card_le_two
            have hpos : 0 < (({x, y} \ A : Finset V) ∩ D).card :=
              Finset.card_pos.mpr ⟨y, by simp [hyA, hyD]⟩
            omega
          · exact Finset.card_pos.mpr ⟨y, by simp [hyA, hyD]⟩
        obtain ⟨w, hwD, huw⟩ := hD u
        by_cases hwA : w ∈ A
        · have hconn : ConnSet G (A ∪ {u, y}) := by
            exact hA.union (connPair hyu.symm) hwA (by simp) (Or.inr huw.symm)
          refine ⟨{u, y}, hconn, ?_, ?_⟩
          · have hsz : ({u,y} \ A : Finset V).card ≤ 2 :=
              (Finset.card_le_card Finset.sdiff_subset).trans Finset.card_le_two
            have hpos : 0 < (({u, y} \ A : Finset V) ∩ D).card :=
              Finset.card_pos.mpr ⟨u, by simp [huA, huD]⟩
            omega
          · exact Finset.card_pos.mpr ⟨u, by simp [huA, huD]⟩
        · let B : Finset V := {x, y, u, w}
          have hB : ConnSet G B :=
            (((connSet_singleton w).cons (Finset.mem_singleton_self w) (Or.inr huw)).cons
              (Finset.mem_insert_self _ _) (Or.inr hyu)).cons
              (Finset.mem_insert_self _ _) (Or.inr hxy)
          have hsz : (B \ A).card ≤ 4 :=
            (Finset.card_le_card Finset.sdiff_subset).trans Finset.card_le_four
          have htwo : 2 ≤ ((B \ A) ∩ D).card := by
            rw [← Finset.card_pair huw.ne]
            exact Finset.card_le_card (by simp [B, Finset.insert_subset_iff, huA, hwA, huD, hwD])
          exact ⟨B, hA.union hB ha' (by simp [B]) (Or.inr hxa'.symm), by omega, by omega⟩
    obtain ⟨A', hAA', hA', hcount', hlt⟩ := hchain
    exact ih _ (he ▸ hlt) hA' (hAn.mono hAA') hcount' rfl

/-- A total dominating set is contained in a connected set of order at most
twice its order minus two. -/
theorem totalDominating_connected_superset (hG : G.Connected) {D : Finset V}
    (hD : IsTotalDominating G D) :
    ∃ C : Finset V, ConnSet G C ∧ D ⊆ C ∧ C.card + 2 ≤ 2 * D.card := by
  classical
  letI := hG.nonempty
  obtain ⟨u, hu, v, hv, huv⟩ := exists_adj_pair hD
  apply exists_small_connected_superset hG hD (connPair huv)
    (Finset.insert_nonempty u {v})
  have hsub : ({u,v} : Finset V) ⊆ D := by simpa [Finset.insert_subset_iff] using And.intro hu hv
  rw [Finset.inter_eq_left.mpr hsub, Finset.card_pair huv.ne]

end Proof235
end GraffitiPC
