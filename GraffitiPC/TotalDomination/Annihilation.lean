import GraffitiPC.TotalDomination.SupportBound
import GraffitiPC.TotalDomination.WellTotal

/-! The annihilation number of the complement of a tree, and WOW II 342. -/

namespace GraffitiPC

open SimpleGraph
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The largest size of a vertex subset whose degree sum is at most the number
of edges. For each fixed cardinality the smallest degrees minimize the sum. -/
noncomputable def annihilationNumber (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ := by
  classical
  exact (Finset.univ.filter fun S : Finset V => (∑ v ∈ S, G.degree v) ≤ G.edgeFinset.card).sup Finset.card

namespace TotalDomination

omit [DecidableEq V] in
private theorem card_le_annihilationNumber {S : Finset V}
    (h : (∑ v ∈ S, G.degree v) ≤ G.edgeFinset.card) : S.card ≤ annihilationNumber G := by
  unfold annihilationNumber
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

omit [DecidableEq V] in
private theorem tree_degree_pos (hG : G.Connected) (hn : 2 ≤ Fintype.card V) (v : V) :
    0 < G.degree v :=
  (G.degree_pos_iff_exists_adj v).mpr (exists_adj_of_connected hG hn v)

/-- Every tree on at least two vertices has two leaves. -/
theorem two_le_leaves_card (hT : G.IsTree) (hn : 2 ≤ Fintype.card V) :
    2 ≤ (leaves G).card := by
  classical
  let L := leaves G
  have htree := hT.card_edgeFinset
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hlo (v : V) : (if v ∈ L then 1 else 2) ≤ G.degree v := by
    have hd := tree_degree_pos hT.isConnected hn v
    by_cases hv : v ∈ L
    · simpa [hv] using hd
    · have he : G.degree v ≠ 1 := by simpa [L, leaves] using hv
      simp only [if_neg hv]
      omega
  have ht : L.card + 2 * (Lᶜ : Finset V).card ≤ ∑ v, G.degree v := by
    have hcompl : (Finset.univ.filter fun x => x ∉ L) = Lᶜ := by ext x; simp
    simpa [Finset.sum_ite, hcompl, Nat.mul_comm] using
      (Finset.sum_le_sum (fun v _ => hlo v) :
        (∑ v, if v ∈ L then 1 else 2) ≤ ∑ v, G.degree v)
  rw [Finset.card_compl] at ht
  have hc := L.card_le_univ
  change 2 ≤ L.card
  omega

private theorem tree_small_side (hT : G.IsTree) :
    ∃ S : Finset V, S.card ≤ Fintype.card V / 2 ∧
      G.edgeFinset.card = ∑ v ∈ S, G.degree v := by
  classical
  letI := hT.isConnected.nonempty
  let x : V := Classical.arbitrary V
  obtain ⟨H, hHG, hH, hpar⟩ := Proof258To260.exists_connected_parity_subgraph hT.isConnected x
  have he : H = G := by
    have hle := hH.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card] at hle
    have hcard := hT.card_edgeFinset
    have heq := Finset.eq_of_subset_of_card_le (edgeFinset_mono hHG) (by omega)
    exact le_antisymm hHG (edgeFinset_subset_edgeFinset.mp heq.ge)
  subst H
  let S := evenDistanceVertices G x
  have hmem (v : V) : v ∈ S ↔ G.dist x v % 2 = 0 := by simp [S, evenDistanceVertices]
  have hb : G.IsBipartiteWith (S : Set V) (↑(Sᶜ : Finset V) : Set V) := by
    refine ⟨Set.disjoint_left.mpr (fun _ ha hb => Finset.mem_compl.mp hb ha), ?_⟩
    intro u v hu
    have hd := hpar hu
    by_cases hu' : u ∈ S
    · exact Or.inl ⟨hu', Finset.mem_compl.mpr (fun hv => hd ((hmem u).mp hu' |>.trans ((hmem v).mp hv).symm))⟩
    · have hv : v ∈ S := (hmem v).mpr (by
        have hn : G.dist x u % 2 ≠ 0 := fun h => hu' ((hmem u).mpr h)
        omega)
      exact Or.inr ⟨Finset.mem_compl.mpr hu', hv⟩
  by_cases hS : S.card ≤ Fintype.card V / 2
  · exact ⟨S, hS, (isBipartiteWith_sum_degrees_eq_card_edges hb).symm⟩
  · refine ⟨Sᶜ, ?_, (isBipartiteWith_sum_degrees_eq_card_edges' hb).symm⟩
    rw [Finset.card_compl]
    omega

private theorem degree_balance (S : Finset V) :
    (∑ v ∈ S, Gᶜ.degree v) + (∑ v ∈ S, G.degree v) =
      S.card * (Fintype.card V - 1) := by
  rw [← Finset.sum_add_distrib]
  calc
    (∑ v ∈ S, (Gᶜ.degree v + G.degree v)) = ∑ _v ∈ S, (Fintype.card V - 1) := by
      apply Finset.sum_congr rfl
      intro v _
      have hl := G.degree_lt_card_verts v
      rw [degree_compl]
      omega
    _ = _ := by simp

private theorem degree_test (S : Finset V) (hT : G.IsTree) :
    ((∑ v ∈ S, Gᶜ.degree v) ≤ Gᶜ.edgeFinset.card) ↔
      (2 * S.card) * (Fintype.card V - 1) + 2 * (∑ v ∈ (Sᶜ : Finset V), G.degree v) ≤
        (Fintype.card V + 2) * (Fintype.card V - 1) := by
  have he := hT.card_edgeFinset
  have hgo := G.sum_degrees_eq_twice_card_edges
  have hgc := Gᶜ.sum_degrees_eq_twice_card_edges
  have hall := degree_balance (G := G) Finset.univ
  rw [Finset.card_univ, hgo, hgc] at hall
  have hs := degree_balance (G := G) S
  have hsplit : (∑ v ∈ (Sᶜ : Finset V), G.degree v) + (∑ v ∈ S, G.degree v) =
      2 * G.edgeFinset.card := by
    rw [Finset.compl_eq_univ_sdiff, Finset.sum_sdiff (Finset.subset_univ S), hgo]
  rw [Nat.add_mul, Nat.mul_assoc]
  omega

/-- For a tree of order at least three the complement annihilation number is
the lower half of the order, with one additional vertex in the indicated odd case. -/
theorem annihilationNumber_compl_tree (hT : G.IsTree) (hn : 3 ≤ Fintype.card V) :
    annihilationNumber Gᶜ =
      Fintype.card V / 2 + if Fintype.card V % 2 = 1 ∧
        (Fintype.card V - 1) / 2 ≤ (leaves G).card then 1 else 0 := by
  classical
  let n := Fintype.card V
  let m := n - 1
  let k := n / 2
  have hn3 : 3 ≤ n := hn
  have hm : 0 < m := by omega
  have htr : G.edgeFinset.card = m := by have := hT.card_edgeFinset; omega
  have hdeg (v : V) : 0 < G.degree v :=
    tree_degree_pos hT.isConnected (by omega : 2 ≤ Fintype.card V) v
  have hsmall : k ≤ annihilationNumber Gᶜ := by
    obtain ⟨A, ha, hA⟩ := tree_small_side hT
    obtain ⟨S, hAS, _, hs⟩ := Finset.exists_subsuperset_card_eq
      (Finset.subset_univ A) ha (by simp [k, n, Nat.div_le_self])
    have horig : m ≤ ∑ v ∈ S, G.degree v := by
      rw [← htr, hA]
      exact Finset.sum_le_sum_of_subset hAS
    have hout : (∑ v ∈ (Sᶜ : Finset V), G.degree v) ≤ m := by
      have he : (∑ v ∈ (Sᶜ : Finset V), G.degree v) + (∑ v ∈ S, G.degree v) =
          2 * G.edgeFinset.card := by
        rw [Finset.compl_eq_univ_sdiff, Finset.sum_sdiff (Finset.subset_univ S), G.sum_degrees_eq_twice_card_edges]
      omega
    change S.card = k at hs
    rw [← hs]
    apply card_le_annihilationNumber
    apply (degree_test S hT).mpr
    change (2 * S.card) * m + 2 * (∑ v ∈ (Sᶜ : Finset V), G.degree v) ≤ (n + 2) * m
    rw [hs, Nat.add_mul]
    have hmul := Nat.mul_le_mul_right m (show 2 * k ≤ n by omega)
    omega
  have hqual (S : Finset V) (hS : (∑ v ∈ S, Gᶜ.degree v) ≤ Gᶜ.edgeFinset.card) :
      S.card ≤ k + 1 ∧
        (S.card = k + 1 → n % 2 = 1 ∧ (n - 1) / 2 ≤ (leaves G).card) := by
    have hB := (degree_test S hT).mp hS
    change (2 * S.card) * m + 2 * (∑ v ∈ (Sᶜ : Finset V), G.degree v) ≤ (n + 2) * m at hB
    have hKS : 2 * S.card ≤ n + 2 := by
      apply Nat.le_of_mul_le_mul_right _ hm
      omega
    refine ⟨by omega, ?_⟩
    intro hs
    have hout : (Sᶜ : Finset V).card ≤ ∑ v ∈ (Sᶜ : Finset V), G.degree v := by
      simpa using (Finset.sum_le_sum (fun v _ => hdeg v) :
        (∑ _v ∈ (Sᶜ : Finset V), (1 : ℕ)) ≤ ∑ v ∈ (Sᶜ : Finset V), G.degree v)
    have hc : (Sᶜ : Finset V).card = n - S.card := Finset.card_compl S
    have hodd : n % 2 = 1 := by
      by_cases hp : n % 2 = 0
      · have he : 2 * S.card = n + 2 := by omega
        rw [he] at hB
        omega
      · omega
    have he : 2 * S.card = n + 1 := by omega
    have hmul : (n + 2) * m = (n + 1) * m + m := by
      simpa only [one_mul] using Nat.add_mul (n + 1) 1 m
    rw [he, hmul] at hB
    have hsum : (∑ v ∈ (Sᶜ : Finset V), G.degree v) =
        ∑ _v ∈ (Sᶜ : Finset V), (1 : ℕ) := by
      simp
      omega
    have hsub : (Sᶜ : Finset V) ⊆ leaves G := by
      intro v hv
      have hE := (Finset.sum_eq_sum_iff_of_le
        (fun u _ => hdeg u : ∀ u ∈ (Sᶜ : Finset V), (1 : ℕ) ≤ G.degree u)).mp hsum.symm v hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE.symm⟩
    have hcl := Finset.card_le_card hsub
    exact ⟨hodd, by omega⟩
  change annihilationNumber Gᶜ = k +
    if n % 2 = 1 ∧ (n - 1) / 2 ≤ (leaves G).card then 1 else 0
  split_ifs with hf
  · apply le_antisymm
    · unfold annihilationNumber
      exact Finset.sup_le fun S hS => (hqual S (Finset.mem_filter.mp hS).2).1
    · obtain ⟨A, hAL, hc⟩ := Finset.exists_subset_card_eq hf.2
      let S := (Aᶜ : Finset V)
      have hS : S.card = k + 1 := by
        rw [Finset.card_compl, hc]
        omega
      have hA : (∑ v ∈ A, G.degree v) = A.card := by
        calc
          (∑ v ∈ A, G.degree v) = ∑ _v ∈ A, (1 : ℕ) :=
            Finset.sum_congr rfl fun v hv => (Finset.mem_filter.mp (hAL hv)).2
          _ = A.card := by simp
      rw [← hS]
      apply card_le_annihilationNumber
      apply (degree_test S hT).mpr
      change (2 * S.card) * m + 2 * (∑ v ∈ (Sᶜ : Finset V), G.degree v) ≤ (n + 2) * m
      rw [show 2 * S.card = n + 1 by omega, show (Sᶜ : Finset V) = A by simp [S], hA, hc]
      have hmul : (n + 2) * m = (n + 1) * m + m := by
        simpa only [one_mul] using Nat.add_mul (n + 1) 1 m
      rw [hmul]
      omega
  · rw [add_zero]
    refine le_antisymm ?_ hsmall
    unfold annihilationNumber
    apply Finset.sup_le
    intro S hS
    obtain ⟨hle, himp⟩ := hqual S (Finset.mem_filter.mp hS).2
    have hnq : S.card ≠ k + 1 := fun h => hf (himp h)
    omega

theorem supports_card_le_leaves : (supports G).card ≤ (leaves G).card := by
  classical
  have hex (v : V) : ∃ w, v ∈ supports G → w ∈ leaves G ∧ G.Adj v w := by
    by_cases hv : v ∈ supports G
    · obtain ⟨w, hL, hadj⟩ := (Finset.mem_filter.mp hv).2
      exact ⟨w, fun _ => ⟨hL, hadj⟩⟩
    · exact ⟨v, fun h => (hv h).elim⟩
  choose f hf using hex
  apply Finset.card_le_card_of_injOn f (fun v hv => (hf v hv).1)
  intro u hu v hv he
  have ha := hf u hu
  have hb := hf v hv
  exact leaf_unique hb.1 (he ▸ ha.2.symm) hb.2.symm

omit [DecidableRel G.Adj] in
theorem totalDominationNumber_le_two_of_universal (hG : G.Connected)
    (hn : 2 ≤ Fintype.card V) {u : V} (hu : ∀ v ≠ u, G.Adj u v) :
    totalDominationNumber G ≤ 2 := by
  classical
  obtain ⟨a, ha⟩ := exists_adj_of_connected hG hn u
  have hpair : IsTotalDominating G {u, a} := by
    intro v
    by_cases hv : v = u
    · exact ⟨a, by simp, hv ▸ ha⟩
    · exact ⟨u, by simp, (hu v hv).symm⟩
  exact (totalDominationNumber_le_card hpair).trans_eq (Finset.card_pair ha.ne)

theorem two_le_annihilationNumber_compl_tree (hT : G.IsTree) (hn : 3 ≤ Fintype.card V) :
    2 ≤ annihilationNumber Gᶜ := by
  rw [annihilationNumber_compl_tree hT hn]
  have hl := two_le_leaves_card hT (by omega : 2 ≤ Fintype.card V)
  by_cases h3 : Fintype.card V = 3
  · have hp : Fintype.card V % 2 = 1 ∧ (Fintype.card V - 1) / 2 ≤ (leaves G).card := by
      omega
    rw [if_pos hp]
    omega
  · split_ifs <;> omega

end TotalDomination

/-- WOW II 342, the complement annihilation bound with isolated supports. -/
theorem graffiti_pc_342 (hT : G.IsTree) (hn : 3 ≤ Fintype.card V) :
    totalDominationNumber G ≤ annihilationNumber Gᶜ + ((isolatedSupports G).card + 1) / 2 := by
  classical
  by_cases hstar : ∃ v, ∀ w ≠ v, G.Adj v w
  · obtain ⟨v, hv⟩ := hstar
    have h := TotalDomination.totalDominationNumber_le_two_of_universal
      hT.isConnected (by omega : 2 ≤ Fintype.card V) hv
    have hA := TotalDomination.two_le_annihilationNumber_compl_tree hT hn
    omega
  · have hγ := totalDominationNumber_support_bound hT hn hstar
    have hSL := TotalDomination.supports_card_le_leaves (G := G)
    have hQI : (isolatedSupportsWithOneNonLeafNeighbor G).card ≤ (isolatedSupports G).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have hA : Fintype.card V / 2 ≤ annihilationNumber Gᶜ := by
      rw [TotalDomination.annihilationNumber_compl_tree hT hn]
      exact Nat.le_add_right _ _
    omega

end GraffitiPC
