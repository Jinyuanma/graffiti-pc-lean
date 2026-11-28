import GraffitiPC.Proof183.Classify
import GraffitiPC.Proof183.Propagation

/-!
# A longest odd hole and its attachments (Section 2 of the paper)

Throughout, `C` is an induced cycle of order `n ≥ 7` in a claw-free connected
graph with no gap of two and no induced path on `n` vertices.  We show that the
neighbourhood on `C` of every outside vertex is the set of cycle edges touching
a pair of positions, that `C` dominates the graph, and that no connected
dominating set has fewer than `n - 2` vertices.  Combined with the crossing
argument of `Propagation`, every outside vertex sees exactly three consecutive
cycle vertices: it has a *centre*.
-/

namespace GraffitiPC

set_option linter.unusedSectionVars false

open Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {n : ℕ}

/-- `x` is not a vertex of the cycle. -/
def Cyc.Out (C : Cyc G n) (x : V) : Prop := ∀ i < n, x ≠ C.vertex i

/-- `u` sees exactly the cycle vertices at positions within one of `m`. -/
def Cyc.Center (C : Cyc G n) (u : V) (m : ℕ) : Prop :=
  m < n ∧ ∀ i < n, (G.Adj u (C.vertex i) ↔ i = m ∨ CycleAdjacent n i m)

theorem exists_pred {n i : ℕ} (hi : i < n) : ∃ p < n, p + 1 = i ∨ (i = 0 ∧ p + 1 = n) := by
  by_cases h : i = 0
  · exact ⟨n - 1, by omega, Or.inr ⟨h, by omega⟩⟩
  · exact ⟨i - 1, by omega, Or.inl (by omega)⟩

/-- Deleting one vertex of the cycle leaves a bipartite set of order `n - 1`,
so without a gap of two every connected dominating set has order `≥ n - 2`. -/
theorem Cyc.cds_bound (hgap : ¬ Gap G 2) (C : Cyc G n) {D : Finset V} (hD : IsCDS G D) :
    n - 2 ≤ D.card := by
  have hn := C.len
  have inj : Set.InjOn C.vertex (Finset.Icc 1 (n - 1)) := fun i hi j hj h =>
    C.inj (by have := (Finset.mem_Icc.1 hi).2; omega) (by have := (Finset.mem_Icc.1 hj).2; omega) h
  have hb : InducesBipartite G ((Finset.Icc 1 (n - 1)).image C.vertex) := by
    apply bip_of_parity _ _ inj
    intro i hi j hj h
    have hi' := Finset.mem_Icc.1 hi
    have hj' := Finset.mem_Icc.1 hj
    rw [C.adj (by omega) (by omega)] at h
    unfold CycleAdjacent at h
    omega
  have := card_le_of_not_gap hgap hb hD
  rw [card_image_range inj, Nat.card_Icc] at this
  omega

/-- A vertex seeing only the first two cycle vertices extends the rest of the
cycle to an induced path on `n` vertices. -/
def Cyc.pendantPath (C : Cyc G n) {x : V} (hx : C.Out x)
    (hN : ∀ k < n, (G.Adj x (C.vertex k) ↔ k = 0 ∨ k = 1)) : IndPath G n where
  f := fun k => if k = 0 then x else C.vertex k
  inj := fun a b ha hb h => by
    by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0 <;> simp only [ha0, hb0, if_true,
      if_false] at h
    · omega
    · exact absurd h (hx b hb)
    · exact absurd h.symm (hx a ha)
    · exact C.inj ha hb h
  adj := fun a b ha hb => by
    by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0 <;> simp only [ha0, hb0, if_true, if_false]
    · simp
    · rw [hN b hb]; omega
    · rw [SimpleGraph.adj_comm, hN a ha]; omega
    · rw [C.adj ha hb]; unfold CycleAdjacent; omega

theorem Cyc.out_rotate (C : Cyc G n) {j : ℕ} (hj : j < n) {x : V} (hx : C.Out x) :
    (C.rotate j hj).Out x := fun _ hk => hx _ (rot_lt hj hk)

/-- Every position is reached by the rotation. -/
theorem rot_surj {n j i : ℕ} (hj : j < n) (hi : i < n) :
    ∃ k < n, rot n j k = i := by
  refine ⟨if j ≤ i then i - j else i + n - j, by split_ifs <;> omega, ?_⟩
  unfold rot; split_ifs <;> omega

theorem Cyc.out_of_rotate (C : Cyc G n) {j : ℕ} (hj : j < n) {x : V}
    (hx : (C.rotate j hj).Out x) : C.Out x := by
  intro i hi
  obtain ⟨k, hk, rfl⟩ := rot_surj hj hi
  exact hx k hk

/-- The neighbourhood on the cycle of an outside vertex is that of a pair. -/
theorem Cyc.attach (hcf : ClawFree G) (hpath : ¬ Nonempty (IndPath G n)) (C : Cyc G n)
    (hn : 7 ≤ n) {x : V} (hx : C.Out x) (hsome : ∃ i < n, G.Adj x (C.vertex i)) :
    ∃ a b, a < b ∧ b < n ∧ ∀ i < n, (G.Adj x (C.vertex i) ↔ Touches n a b i) := by
  apply classify hn (fun i => G.Adj x (C.vertex i))
  · -- every neighbour has a neighbouring neighbour
    intro i hi hNi
    by_contra hc
    push_neg at hc
    obtain ⟨p, hp, hprel⟩ := exists_pred hi
    obtain ⟨s, hs, hsrel⟩ := exists_succ hi
    have hcl := hcf (r := C.vertex i) (a := C.vertex p) (b := C.vertex s) (c := x)
      (fun h => by have := C.inj hp hs h; omega) (fun h => hx p hp h.symm)
      (fun h => hx s hs h.symm) ((C.adj hi hp).2 (by unfold CycleAdjacent; omega))
      ((C.adj hi hs).2 (by unfold CycleAdjacent; omega)) hNi.symm
    rcases hcl with h | h | h
    · exact absurd ((C.adj hp hs).1 h) (by unfold CycleAdjacent; omega)
    · exact hc p hp (by unfold CycleAdjacent; omega) h.symm
    · exact hc s hs (by unfold CycleAdjacent; omega) h.symm
  · -- no three independent neighbours
    intro i j k hi hj hk hNi hNj hNk hij hik hjk aij aik ajk
    have hcl := hcf (r := x) (a := C.vertex i) (b := C.vertex j) (c := C.vertex k)
      (fun h => hij (C.inj hi hj h)) (fun h => hik (C.inj hi hk h))
      (fun h => hjk (C.inj hj hk h)) hNi hNj hNk
    rcases hcl with h | h | h
    · exact aij ((C.adj hi hj).1 h)
    · exact aik ((C.adj hi hk).1 h)
    · exact ajk ((C.adj hj hk).1 h)
  · -- not exactly two consecutive neighbours
    intro j k hj hk hjk hN
    -- the earlier of the two positions
    obtain ⟨a, ha, harel⟩ : ∃ a < n, (a = j ∧ (j + 1 = k ∨ (k = 0 ∧ j + 1 = n))) ∨
        (a = k ∧ (k + 1 = j ∨ (j = 0 ∧ k + 1 = n))) := by
      unfold CycleAdjacent at hjk
      rcases hjk with h | h | h | h
      · exact ⟨j, hj, Or.inl ⟨rfl, Or.inl h⟩⟩
      · exact ⟨k, hk, Or.inr ⟨rfl, Or.inl h⟩⟩
      · exact ⟨k, hk, Or.inr ⟨rfl, Or.inr h⟩⟩
      · exact ⟨j, hj, Or.inl ⟨rfl, Or.inr h⟩⟩
    apply hpath
    refine ⟨(C.rotate a ha).pendantPath (C.out_rotate ha hx) fun m hm => ?_⟩
    change G.Adj x (C.vertex (rot n a m)) ↔ m = 0 ∨ m = 1
    rw [hN _ (rot_lt ha hm)]
    unfold rot
    split_ifs <;> constructor <;> intro h <;> omega
  · exact hsome

/-- Two non-adjacent cycle vertices among those touching a pair. -/
theorem touches_nonadjacent {n a b : ℕ} (hn : 7 ≤ n) (hab : a < b) (hb : b < n) :
    ∃ i < n, ∃ j < n, Touches n a b i ∧ Touches n a b j ∧ i ≠ j ∧ ¬ CycleAdjacent n i j := by
  obtain ⟨pa, hpa, hparel⟩ := exists_pred (show a < n by omega)
  obtain ⟨pb, hpb, hpbrel⟩ := exists_pred hb
  by_cases h : CycleAdjacent n pa b ∨ pa = b
  · unfold CycleAdjacent at h
    refine ⟨a, by omega, pb, hpb, ?_, ?_, ?_, ?_⟩
    · unfold Touches Incident; omega
    · unfold Touches Incident; omega
    · omega
    · unfold CycleAdjacent; omega
  · push_neg at h
    refine ⟨pa, hpa, b, hb, ?_, ?_, h.2, h.1⟩
    · unfold Touches Incident; omega
    · unfold Touches Incident; omega

/-- The hole dominates the graph. -/
theorem Cyc.dominates (hG : G.Connected) (hcf : ClawFree G) (hpath : ¬ Nonempty (IndPath G n))
    (C : Cyc G n) (hn : 7 ≤ n) (u : V) :
    (∃ i < n, u = C.vertex i) ∨ ∃ i < n, G.Adj u (C.vertex i) := by
  apply forall_of_closed hG (fun u => (∃ i < n, u = C.vertex i) ∨ ∃ i < n, G.Adj u (C.vertex i))
    (v := C.vertex 0) (Or.inl ⟨0, by omega, rfl⟩)
  intro a b hab ha
  by_cases hon : ∃ i < n, a = C.vertex i
  · obtain ⟨i, hi, rfl⟩ := hon
    exact Or.inr ⟨i, hi, hab.symm⟩
  · push_neg at hon
    have hsome := ha.resolve_left (by push_neg; exact hon)
    obtain ⟨p, q, hpq, hq, hT⟩ := C.attach hcf hpath hn hon hsome
    obtain ⟨i, hi, j, hj, hTi, hTj, hij, hnij⟩ := touches_nonadjacent hn hpq hq
    by_contra hb
    push_neg at hb
    have hcl := hcf (r := a) (a := C.vertex i) (b := C.vertex j) (c := b)
      (fun h => hij (C.inj hi hj h)) (fun h => hb.1 i hi h.symm) (fun h => hb.1 j hj h.symm)
      ((hT i hi).2 hTi) ((hT j hj).2 hTj) hab
    rcases hcl with h | h | h
    · exact hnij ((C.adj hi hj).1 h)
    · exact hb.2 i hi h.symm
    · exact hb.2 j hj h.symm

/-- Every outside vertex has a centre. -/
theorem Cyc.center_exists (hG : G.Connected) (hcf : ClawFree G) (hgap : ¬ Gap G 2)
    (hpath : ¬ Nonempty (IndPath G n)) (hrad : ∀ u, ∃ w, 3 ≤ G.dist u w)
    (C : Cyc G n) (hn : 7 ≤ n) {u : V} (hu : C.Out u) : ∃ m, C.Center u m := by
  let H := C.toHole hn
  have hatt : H.AllAttachments := by
    intro x hx
    have hx' : C.Out x := fun i hi h => hx hi h
    have hsome : ∃ i < n, G.Adj x (C.vertex i) := by
      rcases C.dominates hG hcf hpath hn x with ⟨i, hi, h⟩ | h
      · exact absurd h (hx' i hi)
      · exact h
    obtain ⟨a, b, hab, hb, hT⟩ := C.attach hcf hpath hn hx' hsome
    exact ⟨a, b, hab, hb, hx, fun i hi => hT i hi⟩
  have hcds : ∀ S : Finset V, S.card = n - 3 → ¬ IsConnectedDominating G S := by
    intro S hS hcd
    obtain ⟨hconn, hdom⟩ := hcd
    obtain ⟨⟨s, hs⟩⟩ := hconn.nonempty
    have := C.cds_bound hgap ⟨⟨s, hs⟩, connSet_of_induce_connected hconn, hdom⟩
    omega
  have hfar : ∃ v, 2 < G.dist (H.vertex 0) v := by
    obtain ⟨w, hw⟩ := hrad (C.vertex 0)
    exact ⟨w, by change 2 < G.dist (C.vertex 0) w; omega⟩
  have hsome : ∃ i < n, G.Adj u (C.vertex i) := by
    rcases C.dominates hG hcf hpath hn u with ⟨i, hi, h⟩ | h
    · exact absurd h (hu i hi)
    · exact h
  obtain ⟨a, b, hab, hb, hT⟩ := C.attach hcf hpath hn hu hsome
  have hr : H.Realized a b := ⟨u, fun i hi h => hu i hi h, fun i hi => hT i hi⟩
  rcases H.realized_only_consecutive hcf hatt hcds hfar hab hb hr with h | ⟨h0, h1⟩
  · refine ⟨a, by omega, fun i hi => (hT i hi).trans ?_⟩
    subst h; unfold Touches Incident CycleAdjacent
    constructor <;> intro h <;> omega
  · refine ⟨n - 1, by omega, fun i hi => (hT i hi).trans ?_⟩
    unfold Touches Incident CycleAdjacent
    constructor <;> intro h <;> omega

/-- Centres move with rotations. -/
theorem Cyc.center_rotate (C : Cyc G n) {j : ℕ} (hj : j < n) {u : V} {m : ℕ}
    (h : C.Center u m) {m' : ℕ} (hm' : m' < n) (hrot : rot n j m' = m) :
    (C.rotate j hj).Center u m' := by
  refine ⟨hm', fun k hk => ?_⟩
  change G.Adj u (C.vertex (rot n j k)) ↔ _
  rw [h.2 _ (rot_lt hj hk), ← hrot, cycleAdjacent_rot (by have := C.len; omega) hj hk hm']
  exact or_congr ⟨fun e => rot_inj hk hm' e, fun e => e ▸ rfl⟩ Iff.rfl

end GraffitiPC
