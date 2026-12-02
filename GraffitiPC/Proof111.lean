import GraffitiPC.Sets
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Graffiti.pc Conjecture 111 -/

namespace GraffitiPC

open SimpleGraph Finset
open scoped BigOperators

variable {V : Type*} [Fintype V]

/-- The independence number of the subgraph induced by the open neighborhood. -/
noncomputable def localIndependence (G : SimpleGraph V) (v : V) : ℕ :=
  (G.induce (G.neighborSet v)).indepNum

/-- The average of the local independence numbers over all vertices. -/
noncomputable def averageLocalIndependence (G : SimpleGraph V) : ℝ :=
  (∑ v, (localIndependence G v : ℝ)) / Fintype.card V

/-- The union of open neighborhoods in the complement of its maximum-degree vertices. -/
noncomputable def complementMaxDegreeNeighborhood
    (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V := by
  classical
  exact univ.filter (fun v => ∃ u, Gᶜ.degree u = Gᶜ.maxDegree ∧ Gᶜ.Adj u v)

private theorem card_le_local {G : SimpleGraph V} {v : V} {I : Finset V}
    (hI : G.IsIndepSet I) (hN : ∀ x ∈ I, G.Adj v x) : I.card ≤ localIndependence G v := by
  classical
  let J := (I.attach).map
    (⟨fun x => ⟨x.val, hN x.val x.property⟩, fun _ _ h => Subtype.ext (congrArg (fun q : G.neighborSet v => q.val) h)⟩ :
      {x // x ∈ I} ↪ G.neighborSet v)
  have hJ : (G.induce (G.neighborSet v)).IsIndepSet J := by
    intro x hx y hy hxy he
    change x ∈ J at hx
    change y ∈ J at hy
    obtain ⟨u, _, rfl⟩ := mem_map.mp hx
    obtain ⟨w, _, rfl⟩ := mem_map.mp hy
    exact hI u.property w.property (fun h => hxy (Subtype.ext h)) he
  simpa [J, localIndependence] using hJ.card_le_indepNum

private theorem local_le_indep (G : SimpleGraph V) (v : V) :
    localIndependence G v ≤ G.indepNum := by
  classical
  obtain ⟨J, hJ⟩ := (G.induce (G.neighborSet v)).exists_isNIndepSet_indepNum
  let I := J.map ⟨Subtype.val, Subtype.val_injective⟩
  have hI : G.IsIndepSet I := by
    intro x hx y hy hxy he
    change x ∈ I at hx
    change y ∈ I at hy
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
    obtain ⟨w, hw, rfl⟩ := mem_map.mp hy
    exact hJ.isIndepSet hu hw (fun h => hxy (congrArg Subtype.val h)) he
  simpa [I, localIndependence, hJ.card_eq] using hI.card_le_indepNum

private theorem one_le_local {G : SimpleGraph V} (hG : G.Connected)
    (hn : 2 ≤ Fintype.card V) (v : V) : 1 ≤ localIndependence G v := by
  classical
  obtain ⟨w, hw⟩ := exists_adj_of_connected hG hn v
  have hW : G.IsIndepSet ({w} : Finset V) := by simp [isIndepSet_iff]
  simpa using card_le_local hW (by simpa using hw)

private theorem independent_card_le_one_add_sum {G : SimpleGraph V}
    (hG : G.Connected) {I : Finset V} (hI : G.IsIndepSet I) (hIne : I.Nonempty) :
    I.card ≤ 1 + ∑ v, (localIndependence G v - 1) := by
  classical
  obtain ⟨r, hr⟩ := hIne
  let marked (D : Finset V) := I.filter (Dominated G D)
  let excess (v : V) := localIndependence G v - 1
  let feasible := (univ : Finset (Finset V)).filter
    (fun D => r ∈ D ∧ (marked D).card ≤ 1 + ∑ v ∈ D, excess v)
  have hbase : marked {r} = {r} := by
    ext z
    simp only [marked, mem_filter, Dominated, mem_singleton, exists_eq_left]
    constructor
    · rintro ⟨hz, hz' | hz'⟩
      · exact hz'
      · by_contra hne
        exact hI hz hr hne hz'
    · rintro rfl
      exact ⟨hr, Or.inl rfl⟩
  have hf : feasible.Nonempty := by
    refine ⟨{r}, mem_filter.mpr ⟨mem_univ _, mem_singleton_self _, ?_⟩⟩
    rw [hbase, card_singleton]
    omega
  obtain ⟨D, hD, hmax⟩ := exists_max_image feasible Finset.card hf
  obtain ⟨hrD, hbound⟩ := (mem_filter.mp hD).2
  by_cases hfull : D = univ
  · have hm : marked D = I := by
      ext w
      simp [marked, hfull, Dominated, mem_univ]
    rw [hm, hfull] at hbound
    exact hbound
  · obtain ⟨z, hz⟩ : ∃ z, z ∉ D := by
      contrapose! hfull
      exact eq_univ_of_forall hfull
    obtain ⟨p⟩ := hG.preconnected r z
    obtain ⟨u, v, huv, hu, hv⟩ := exists_boundary_edge (· ∈ D) p hrD hz
    let fresh := I.filter (fun w => G.Adj v w ∧ w ∉ marked D)
    have hfresh {w : V} (hw : w ∈ fresh) :
        w ∈ I ∧ G.Adj v w ∧ w ∉ marked D := (mem_filter.mp hw)
    have hun : u ∉ fresh := by
      intro hm
      exact (hfresh hm).2.2 (mem_filter.mpr ⟨(hfresh hm).1, Or.inl hu⟩)
    have hind : G.IsIndepSet (insert u fresh : Finset V) := by
      intro b hb c hc hne he
      change b ∈ insert u fresh at hb
      change c ∈ insert u fresh at hc
      rcases mem_insert.mp hb with hb | hb
      · subst b
        rcases mem_insert.mp hc with hc | hc
        · exact hne hc.symm
        · exact (hfresh hc).2.2
            (mem_filter.mpr ⟨(hfresh hc).1, Or.inr ⟨u, hu, he.symm⟩⟩)
      · rcases mem_insert.mp hc with hc | hc
        · subst c
          exact (hfresh hb).2.2
            (mem_filter.mpr ⟨(hfresh hb).1, Or.inr ⟨u, hu, he⟩⟩)
        · exact hI (hfresh hb).1 (hfresh hc).1 hne he
    have hlocal := card_le_local hind (v := v) (by
      intro w hw
      rcases mem_insert.mp hw with rfl | hw
      · exact huv.symm
      · exact (hfresh hw).2.1)
    rw [card_insert_of_not_mem hun] at hlocal
    have hsub : marked (insert v D) ⊆ marked D ∪ fresh := by
      intro w hw
      obtain ⟨hwI, hwD⟩ := mem_filter.mp hw
      by_cases hwOld : w ∈ marked D
      · exact mem_union_left _ hwOld
      · apply mem_union_right
        refine mem_filter.mpr ⟨hwI, ?_, hwOld⟩
        rcases hwD with hwD | ⟨b, hb, hwb⟩
        · rcases mem_insert.mp hwD with rfl | hwD
          · exact (hwOld (mem_filter.mpr ⟨hwI, Or.inr ⟨u, hu, huv.symm⟩⟩)).elim
          · exact (hwOld (mem_filter.mpr ⟨hwI, Or.inl hwD⟩)).elim
        · rcases mem_insert.mp hb with rfl | hb
          · exact hwb.symm
          · exact (hwOld (mem_filter.mpr ⟨hwI, Or.inr ⟨b, hb, hwb⟩⟩)).elim
    have hmark := (card_le_card hsub).trans (card_union_le (marked D) fresh)
    have hnew : insert v D ∈ feasible := by
      refine mem_filter.mpr ⟨mem_univ _, mem_insert_of_mem hrD, ?_⟩
      rw [sum_insert hv]
      dsimp [excess] at *
      omega
    have hbad := hmax _ hnew
    rw [card_insert_of_not_mem hv] at hbad
    omega

private noncomputable def closedNeighborhood (G : SimpleGraph V) (u : V) : Finset V := by
  classical
  exact univ.filter (fun v => v = u ∨ G.Adj u v)

private theorem card_closedNeighborhood (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    (closedNeighborhood G u).card = G.degree u + 1 := by
  classical
  have he : closedNeighborhood G u = insert u (G.neighborFinset u) := by
    ext v
    simp [closedNeighborhood]
  rw [he, card_insert_of_not_mem (by simp), card_neighborFinset_eq_degree]

private theorem max_compl_degree_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    [Nonempty V] (u : V) : by
      classical
      exact Gᶜ.degree u = Gᶜ.maxDegree ↔ G.degree u = G.minDegree := by
  classical
  obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
  obtain ⟨w, hw⟩ := Gᶜ.exists_maximal_degree_vertex
  have hG (x : V) : G.degree x ≤ Fintype.card V - 1 := by
    have h := G.degree_lt_card_verts x
    omega
  have h₁ := Gᶜ.degree_le_maxDegree v
  have h₂ := G.minDegree_le_degree w
  rw [hw, degree_compl, degree_compl, ← hv] at h₁
  have h₃ := hG u
  have h₄ := hG v
  have h₅ := hG w
  rw [hw, degree_compl, degree_compl]
  omega

private theorem neighborhood_count {G : SimpleGraph V} [DecidableRel G.Adj] [Nonempty V]
    {I : Finset V} (hI : G.IsIndepSet I)
    (hpos : ∀ v, 1 ≤ localIndependence G v) :
    let M := complementMaxDegreeNeighborhood G
    I.card * (Fintype.card V - M.card + 1) ≤ (∑ v, localIndependence G v) + 1 := by
  classical
  let M := complementMaxDegreeNeighborhood G
  let C := univ \ M
  let c := C.card
  have hC : ∀ u, G.degree u = G.minDegree → C ⊆ closedNeighborhood G u := by
    intro u hu v hv
    simp only [C, mem_sdiff, mem_univ, true_and] at hv
    simp only [closedNeighborhood, mem_filter, mem_univ, true_and]
    by_contra! h
    apply hv
    exact mem_filter.mpr ⟨mem_univ _, u, (max_compl_degree_iff G u).2 hu,
      (G.compl_adj u v).2 ⟨h.1.symm, h.2⟩⟩
  obtain ⟨u, hu⟩ := G.exists_minimal_degree_vertex
  have hcd : c ≤ G.minDegree + 1 := by
    simpa [c, card_closedNeighborhood, ← hu] using card_le_card (hC u hu.symm)
  have hcard (v : V) : c ≤ (closedNeighborhood G v).card := by
    rw [card_closedNeighborhood]
    have h := G.minDegree_le_degree v
    omega
  have heq {v : V} (hv : (closedNeighborhood G v).card = c) :
      closedNeighborhood G v = C := by
    have h := G.minDegree_le_degree v
    have hh := card_closedNeighborhood G v
    have hmin : G.degree v = G.minDegree := by omega
    exact (eq_of_subset_of_card_le (hC v hmin) hv.le).symm
  have hunique {v w : V} (hv : v ∈ I) (hw : w ∈ I)
      (hvc : (closedNeighborhood G v).card = c)
      (hwc : (closedNeighborhood G w).card = c) : v = w := by
    by_contra hne
    have hself : w ∈ closedNeighborhood G w := by simp [closedNeighborhood]
    rw [heq hwc, ← heq hvc] at hself
    exact hI hv hw hne (by simpa [closedNeighborhood, Ne.symm hne] using hself)
  have hlower : I.card * (c + 1) ≤ (∑ i ∈ I, (closedNeighborhood G i).card) + 1 := by
    by_cases h : ∃ v ∈ I, (closedNeighborhood G v).card = c
    · obtain ⟨v, hv, hvc⟩ := h
      have hb : ∑ _i ∈ I.erase v, (c + 1) ≤ ∑ i ∈ I.erase v, (closedNeighborhood G i).card :=
        sum_le_sum (fun w hw => by
          have hne := (mem_erase.mp hw).1
          have hh := hcard w
          by_contra hh'
          exact hne (hunique (mem_of_mem_erase hw) hv (by omega) hvc))
      rw [sum_const, Nat.nsmul_eq_mul, card_erase_of_mem hv] at hb
      have hs := sum_erase_add I (fun i => (closedNeighborhood G i).card) hv
      have hi : 1 ≤ I.card := card_pos.mpr ⟨v, hv⟩
      dsimp only at hs
      rw [hvc] at hs
      have hmul : I.card * (c + 1) = (I.card - 1) * (c + 1) + (c + 1) := by
        conv_lhs => rw [show I.card = (I.card - 1) + 1 by omega]
        rw [Nat.add_mul, Nat.one_mul]
      omega
    · have hb : ∑ _i ∈ I, (c + 1) ≤ ∑ i ∈ I, (closedNeighborhood G i).card :=
        sum_le_sum (fun w hw => by
          have hh := hcard w
          by_contra hh'
          exact h ⟨w, hw, by omega⟩)
      simpa using hb.trans (Nat.le_succ _)
  have hupper : (∑ i ∈ I, (closedNeighborhood G i).card) ≤ ∑ v, localIndependence G v := by
    have hswap : (∑ i ∈ I, (closedNeighborhood G i).card) =
        ∑ v, (I.filter (fun i => v = i ∨ G.Adj i v)).card := by
      simp only [closedNeighborhood, card_filter]
      let f (i v : V) := if v = i ∨ G.Adj i v then (1 : ℕ) else 0
      calc
        _ = ∑ i ∈ I, ∑ v, f i v := by
          apply sum_congr rfl
          intro i _
          apply sum_congr rfl
          intro v _
          by_cases h : v = i ∨ G.Adj i v <;> simp [f, h]
        _ = ∑ v, ∑ i ∈ I, f i v := Finset.sum_comm
        _ = _ := rfl
    rw [hswap]
    apply sum_le_sum
    intro v _
    by_cases hv : v ∈ I
    · have hf : I.filter (fun i => v = i ∨ G.Adj i v) = {v} := by
        ext i
        simp only [mem_filter, mem_singleton]
        constructor
        · rintro ⟨hi, he | he⟩
          · exact he.symm
          · exact (hI hi hv he.ne he).elim
        · rintro rfl
          exact ⟨hv, Or.inl rfl⟩
      simpa [hf] using hpos v
    · apply card_le_local (v := v)
      · exact hI.mono (fun _ hi => (mem_filter.mp hi).1)
      · intro i hi
        rcases (mem_filter.mp hi).2 with rfl | hi'
        · exact (hv (mem_filter.mp hi).1).elim
        · exact hi'.symm
  have hc : c = Fintype.card V - M.card := by
    simp [c, C, card_sdiff (subset_univ M)]
  change I.card * (Fintype.card V - M.card + 1) ≤ _
  rw [← hc]
  omega

/-- The lower bound before rounding in Conjecture 111 for graphs of order at least two. -/
theorem graffiti_pc_111_unrounded (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hn : 2 ≤ Fintype.card V) :
    (G.indepNum : ℝ) - 1 + 1 / (G.indepNum : ℝ) ≤
      1 + (complementMaxDegreeNeighborhood G).card * (averageLocalIndependence G - 1) := by
  classical
  obtain ⟨r⟩ := hG.nonempty
  letI : Nonempty V := ⟨r⟩
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  let a : ℝ := I.card
  let n : ℝ := Fintype.card V
  let m : ℝ := (complementMaxDegreeNeighborhood G).card
  let s : ℝ := ∑ v, ((localIndependence G v : ℝ) - 1)
  have haNat : 0 < I.card := by
    have hsingleton : G.IsIndepSet ({r} : Finset V) := by simp [isIndepSet_iff]
    have h := hsingleton.card_le_indepNum
    simp only [card_singleton] at h
    rw [hI.card_eq]
    omega
  have hapos : 0 < a := by
    dsimp [a]
    exact_mod_cast haNat
  have hnpos : 0 < n := by dsimp [n]; exact_mod_cast (by omega : 0 < Fintype.card V)
  have hsum : s = (∑ v, (localIndependence G v : ℝ)) - n := by simp [s, n, sum_sub_distrib]
  have hcast : ((∑ v, (localIndependence G v - 1) : ℕ) : ℝ) = s := by
    rw [Nat.cast_sum]
    simp [s, Nat.cast_sub, one_le_local hG hn]
  have hslow : a - 1 ≤ s := by
    have hi : I.Nonempty := card_pos.mp haNat
    have h := independent_card_le_one_add_sum hG hI.isIndepSet hi
    have h' : (I.card : ℝ) ≤ 1 + ((∑ v, (localIndependence G v - 1) : ℕ) : ℝ) := by
      exact_mod_cast h
    rw [hcast] at h'
    linarith
  have hsup : s ≤ n * (a - 1) := by
    have h : ∑ v, ((localIndependence G v : ℝ) - 1) ≤ ∑ _v : V, (a - 1) :=
      sum_le_sum (fun v _ => by
        apply sub_le_sub_right
        dsimp [a]
        rw [hI.card_eq]
        exact_mod_cast local_le_indep G v)
    simpa only [s, n, sum_const, card_univ, nsmul_eq_mul] using h
  have hmle : (complementMaxDegreeNeighborhood G).card ≤ Fintype.card V := card_le_univ _
  have hac : a * (n - m) ≤ n + (s - a + 1) := by
    have h := neighborhood_count hI.isIndepSet (one_le_local hG hn)
    dsimp only at h
    have h' : a * (n - m + 1) ≤ (∑ v, (localIndependence G v : ℝ)) + 1 := by
      dsimp [a, n, m]
      have hc : ((I.card * (Fintype.card V - (complementMaxDegreeNeighborhood G).card + 1)
          : ℕ) : ℝ) ≤ (∑ v, (localIndependence G v : ℝ)) + 1 := by exact_mod_cast h
      push_cast [Nat.cast_sub hmle] at hc
      exact hc
    linarith [mul_add a (n - m) 1]
  let x := s - a + 1
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have hs : 0 ≤ s := by rw [← hcast]; positivity
  have hb : (n - m) * s / n ≤ (s + x * (a - 1)) / a := by
    apply (div_le_div_iff₀ hnpos hapos).2
    calc
      (n - m) * s * a = (a * (n - m)) * s := by ring
      _ ≤ (n + x) * s := mul_le_mul_of_nonneg_right hac hs
      _ = n * s + x * s := by ring
      _ ≤ n * s + x * (n * (a - 1)) := by gcongr
      _ = (s + x * (a - 1)) * n := by ring
  have he : m * (s / n) = s - (n - m) * s / n := by
    field_simp [ne_of_gt hnpos]
    ring
  have hform : (s + x * (a - 1)) / a = (a - 1) / a + x := by
    dsimp [x]
    field_simp [ne_of_gt hapos]
    ring
  have havg : averageLocalIndependence G - 1 = s / n := by
    rw [hsum, averageLocalIndependence]
    change _ / n - 1 = (_ - n) / n
    field_simp [ne_of_gt hnpos]
  rw [havg, ← hI.card_eq]
  change a - 1 + 1 / a ≤ 1 + m * (s / n)
  rw [he]
  have haform : (a - 1) / a = 1 - 1 / a := by
    field_simp [ne_of_gt hapos]
  rw [hform, haform] at hb
  dsimp [x] at hb
  linarith only [hb]

/-- Graffiti.pc Conjecture 111, including the one-vertex graph. -/
theorem graffiti_pc_111 (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) :
    (G.indepNum : ℤ) ≤
      ⌈1 + (complementMaxDegreeNeighborhood G).card * (averageLocalIndependence G - 1)⌉ := by
  classical
  by_cases hn : 2 ≤ Fintype.card V
  · obtain ⟨r⟩ := hG.nonempty
    have hs : G.IsIndepSet ({r} : Finset V) := by simp [isIndepSet_iff]
    have ha : 1 ≤ G.indepNum := by simpa using hs.card_le_indepNum
    have hp : (0 : ℝ) < G.indepNum := by exact_mod_cast (by omega : 0 < G.indepNum)
    have hb := graffiti_pc_111_unrounded G hG hn
    have hstrict : ((G.indepNum : ℝ) - 1) <
        1 + (complementMaxDegreeNeighborhood G).card * (averageLocalIndependence G - 1) :=
      lt_of_lt_of_le (lt_add_of_pos_right _ (one_div_pos.mpr hp)) hb
    have hc := (Int.add_one_le_ceil_iff (z := (G.indepNum : ℤ) - 1)).2
      (by simpa using hstrict)
    simpa using hc
  · have hcard : Fintype.card V ≤ 1 := by omega
    have hsub := Fintype.card_le_one_iff.mp hcard
    have hm : complementMaxDegreeNeighborhood G = ∅ := by
      apply eq_empty_iff_forall_not_mem.mpr
      intro v hv
      obtain ⟨_, u, _, hadj⟩ := mem_filter.mp hv
      exact hadj.ne (hsub u v)
    obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
    have ha : G.indepNum ≤ 1 := by
      rw [← hI.card_eq]
      exact (card_le_univ I).trans hcard
    simp [hm]
    exact_mod_cast ha

end GraffitiPC
