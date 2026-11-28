import GraffitiPC.Proof183.HoleFacts
import GraffitiPC.Proof183.Reduction
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# The remaining attachments and the end of the proof

Outside vertices whose centres are at cyclic distance two or more are
non-adjacent (at distance two by a small connected dominating set and an
induced path; at distance at least three by a claw).  Then every vertex has
two cycle vertices at distance at least three, contradicting the core case.
-/

namespace GraffitiPC

set_option linter.unusedSectionVars false

open Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {n : ℕ}

/-- Centres at cyclic distance at least three: a claw. -/
theorem Cyc.far_nonadj (hcf : ClawFree G) (C : Cyc G n) (hn : 7 ≤ n) {u w : V}
    (hu : C.Out u) {mu mw : ℕ} (hcu : C.Center u mu) (hcw : C.Center w mw)
    (hfar : ∀ i < n, CycleAdjacent n i mw → ¬ (i = mu ∨ CycleAdjacent n i mu)) :
    ¬ G.Adj u w := by
  intro huw
  obtain ⟨p, hp, hprel⟩ := exists_pred hcw.1
  obtain ⟨s, hs, hsrel⟩ := exists_succ hcw.1
  have cp : CycleAdjacent n p mw := by unfold CycleAdjacent; omega
  have cs : CycleAdjacent n s mw := by unfold CycleAdjacent; omega
  have hcl := hcf (r := w) (a := u) (b := C.vertex p) (c := C.vertex s)
    (hu p hp) (hu s hs) (fun h => by have := C.inj hp hs h; omega) huw.symm
    ((hcw.2 p hp).2 (Or.inr cp)) ((hcw.2 s hs).2 (Or.inr cs))
  rcases hcl with h | h | h
  · exact hfar p hp cp ((hcu.2 p hp).1 h)
  · exact hfar s hs cs ((hcu.2 s hs).1 h)
  · exact absurd ((C.adj hp hs).1 h) (by unfold CycleAdjacent; omega)

/-- Two pendant vertices at the ends of the path `vertex 0, …, vertex (n-3)`. -/
def Cyc.doublePendantPath (C : Cyc G n) {w x : V} (hw : C.Out w) (hx : C.Out x)
    (hwx : w ≠ x) (hnadj : ¬ G.Adj w x)
    (hwN : ∀ k < n - 2, (G.Adj w (C.vertex k) ↔ k = 0))
    (hxN : ∀ k < n - 2, (G.Adj x (C.vertex k) ↔ k = n - 3)) : IndPath G n where
  f := fun k => if k = 0 then w else if k < n - 1 then C.vertex (k - 1) else x
  inj := fun a b ha hb h => by
    have hn := C.len
    by_cases a0 : a = 0 <;> by_cases b0 : b = 0 <;>
      by_cases a1 : a < n - 1 <;> by_cases b1 : b < n - 1 <;>
      simp only [a0, b0, a1, b1, if_true, if_false] at h <;>
      first
      | omega
      | exact absurd h (hw _ (by omega)) | exact absurd h.symm (hw _ (by omega))
      | exact absurd h (hx _ (by omega)) | exact absurd h.symm (hx _ (by omega))
      | exact absurd h hwx | exact absurd h.symm hwx
      | (have := C.inj (by omega) (by omega) h; omega)
  adj := fun a b ha hb => by
    have hn := C.len
    by_cases a0 : a = 0 <;> by_cases b0 : b = 0 <;>
      by_cases a1 : a < n - 1 <;> by_cases b1 : b < n - 1 <;>
      simp only [a0, b0, a1, b1, if_true, if_false] <;>
      first
      | (simp <;> omega)
      | (rw [hwN _ (by omega)]; omega)
      | (rw [SimpleGraph.adj_comm, hwN _ (by omega)]; omega)
      | (rw [hxN _ (by omega)]; omega)
      | (rw [SimpleGraph.adj_comm, hxN _ (by omega)]; omega)
      | (rw [C.adj (by omega) (by omega)]; unfold CycleAdjacent; omega)
      | (simp only [hnadj, false_iff]; omega)
      | (rw [SimpleGraph.adj_comm]; simp only [hnadj, false_iff]; omega)

/-- Centres `1` and `3`: a small connected dominating set, or an induced path. -/
theorem Cyc.two_nonadj_canon (hgap : ¬ Gap G 2) (hpath : ¬ Nonempty (IndPath G n))
    (C : Cyc G n) (hn : 7 ≤ n) (hcent : ∀ u, C.Out u → ∃ m, C.Center u m) {x y : V}
    (hx : C.Out x) (hy : C.Out y) (hcx : C.Center x 1) (hcy : C.Center y 3) :
    ¬ G.Adj x y := by
  intro hxy
  have nx : ∀ i < n, (G.Adj x (C.vertex i) ↔ i = 0 ∨ i = 1 ∨ i = 2) := fun i hi =>
    (hcx.2 i hi).trans (by unfold CycleAdjacent; constructor <;> intro h <;> omega)
  have ny : ∀ i < n, (G.Adj y (C.vertex i) ↔ i = 2 ∨ i = 3 ∨ i = 4) := fun i hi =>
    (hcy.2 i hi).trans (by unfold CycleAdjacent; constructor <;> intro h <;> omega)
  have hxy' : x ≠ y := by
    intro h; subst h
    have := (nx 0 (by omega)).2 (Or.inl rfl)
    rcases (ny 0 (by omega)).1 this with h | h | h <;> omega
  let g : ℕ → V := fun k => if k = 0 then C.vertex 0 else if k = 1 then x else
    if k = 2 then y else C.vertex (k + 1)
  let D := (Finset.Icc 0 (n - 4)).image g
  have g0 : g 0 = C.vertex 0 := by simp [g]
  have g1 : g 1 = x := by simp [g]
  have g2 : g 2 = y := by simp [g]
  have g3 : ∀ k, 3 ≤ k → g k = C.vertex (k + 1) := by
    intro k hk; simp only [g]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have inD : ∀ k ≤ n - 4, g k ∈ D := fun k hk =>
    Finset.mem_image.2 ⟨k, Finset.mem_Icc.2 ⟨Nat.zero_le _, hk⟩, rfl⟩
  have hDc : ConnSet G D := by
    apply connSet_chain
    intro i _ hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i) with rfl | rfl | rfl | h3
    · rw [g0, g1]; exact ((nx 0 (by omega)).2 (Or.inl rfl)).symm
    · rw [g1, g2]; exact hxy
    · rw [g2, g3 3 le_rfl]; exact (ny 4 (by omega)).2 (Or.inr (Or.inr rfl))
    · rw [g3 i h3, g3 (i + 1) (by omega)]
      exact (C.adj (by omega) (by omega)).2 (Or.inl rfl)
  have hinj : Set.InjOn g (Finset.Icc 0 (n - 4)) := by
    intro i hi j hj h
    have hi' := (Finset.mem_Icc.1 hi).2
    have hj' := (Finset.mem_Icc.1 hj).2
    simp only [g] at h
    split_ifs at h <;>
    first
    | omega
    | exact absurd h.symm (hx _ (by omega)) | exact absurd h (hx _ (by omega))
    | exact absurd h.symm (hy _ (by omega)) | exact absurd h (hy _ (by omega))
    | exact absurd h hxy' | exact absurd h.symm hxy'
    | (have := C.inj (by omega) (by omega) h; omega)
  have hcard : D.card = n - 3 := by
    rw [card_image_range hinj, Nat.card_Icc]; omega
  -- `D` does not dominate
  obtain ⟨w, hw⟩ : ∃ w, ¬ Dominated G D w := by
    by_contra hall
    push_neg at hall
    have := C.cds_bound hgap ⟨⟨g 0, inD 0 (Nat.zero_le _)⟩, hDc, hall⟩
    omega
  have hwout : C.Out w := by
    intro i hi he
    subst he
    apply hw
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ (4 ≤ i ∧ i ≤ n - 3) ∨ i = n - 2 ∨
        i = n - 1) with rfl | rfl | rfl | rfl | ⟨h1, h2⟩ | rfl | rfl
    · exact Or.inl (g0 ▸ inD 0 (Nat.zero_le _))
    · exact Or.inr ⟨x, g1 ▸ inD 1 (by omega), ((nx 1 (by omega)).2 (by omega)).symm⟩
    · exact Or.inr ⟨x, g1 ▸ inD 1 (by omega), ((nx 2 (by omega)).2 (by omega)).symm⟩
    · exact Or.inr ⟨y, g2 ▸ inD 2 (by omega), ((ny 3 (by omega)).2 (by omega)).symm⟩
    · have := g3 (i - 1) (by omega)
      rw [show i - 1 + 1 = i by omega] at this
      exact Or.inl (this ▸ inD (i - 1) (by omega))
    · have := g3 (n - 4) (by omega)
      rw [show n - 4 + 1 = n - 3 by omega] at this
      exact Or.inr ⟨C.vertex (n - 3), this ▸ inD (n - 4) le_rfl,
        (C.adj (by omega) (by omega)).2 (by unfold CycleAdjacent; omega)⟩
    · exact Or.inr ⟨C.vertex 0, g0 ▸ inD 0 (Nat.zero_le _),
        (C.adj (by omega) (by omega)).2 (by unfold CycleAdjacent; omega)⟩
  obtain ⟨m, hm⟩ := hcent w hwout
  -- the centre of `w` is `2`
  have notD : ∀ i < n, (i = m ∨ CycleAdjacent n i m) → ¬ (i = 0 ∨ (4 ≤ i ∧ i ≤ n - 3)) := by
    intro i hi hnear hiD
    apply hw
    refine Or.inr ⟨C.vertex i, ?_, (hm.2 i hi).2 hnear⟩
    rcases hiD with rfl | ⟨h1, h2⟩
    · exact g0 ▸ inD 0 (Nat.zero_le _)
    · have := g3 (i - 1) (by omega)
      rw [show i - 1 + 1 = i by omega] at this
      exact this ▸ inD (i - 1) (by omega)
  obtain ⟨pm, hpm, hpmrel⟩ := exists_pred hm.1
  obtain ⟨sm, hsm, hsmrel⟩ := exists_succ hm.1
  have e1 := notD m hm.1 (Or.inl rfl)
  have e2 := notD pm hpm (Or.inr (by unfold CycleAdjacent; omega))
  have e3 := notD sm hsm (Or.inr (by unfold CycleAdjacent; omega))
  have hm2 : m = 2 := by omega
  subst hm2
  have hwx : ¬ G.Adj w x := fun h => hw (Or.inr ⟨x, g1 ▸ inD 1 (by omega), h⟩)
  have hwx' : w ≠ x := fun h => hw (Or.inl (h ▸ g1 ▸ inD 1 (by omega)))
  -- the induced path `w, c₃, …, c_{n-1}, c₀, x`
  apply hpath
  have nw : ∀ i < n, (G.Adj w (C.vertex i) ↔ i = 1 ∨ i = 2 ∨ i = 3) := fun i hi =>
    (hm.2 i hi).trans (by unfold CycleAdjacent; constructor <;> intro h <;> omega)
  refine ⟨(C.rotate 3 (by omega)).doublePendantPath (C.out_rotate _ hwout)
    (C.out_rotate _ hx) hwx' hwx (fun k hk => ?_) (fun k hk => ?_)⟩
  · change G.Adj w (C.vertex (rot n 3 k)) ↔ k = 0
    rw [nw _ (rot_lt (by omega) (by omega))]
    unfold rot; split_ifs <;> constructor <;> intro h <;> omega
  · change G.Adj x (C.vertex (rot n 3 k)) ↔ k = n - 3
    rw [nx _ (rot_lt (by omega) (by omega))]
    unfold rot; split_ifs <;> constructor <;> intro h <;> omega

/-- Centres at cyclic distance two: reduce to centres `1` and `3`. -/
theorem Cyc.two_nonadj (hgap : ¬ Gap G 2) (hpath : ¬ Nonempty (IndPath G n))
    (C : Cyc G n) (hn : 7 ≤ n) (hcent : ∀ u, C.Out u → ∃ m, C.Center u m) {x y : V}
    (hx : C.Out x) (hy : C.Out y) {mx my : ℕ} (hcx : C.Center x mx) (hcy : C.Center y my)
    (hrel : mx + 2 = my ∨ mx + 2 = my + n) : ¬ G.Adj x y := by
  obtain ⟨j, hj, hjrel⟩ := exists_pred hcx.1
  have hmx := hcx.1
  have hmy := hcy.1
  let C' := C.rotate j hj
  have hcent' : ∀ u, C'.Out u → ∃ m, C'.Center u m := by
    intro u hu
    obtain ⟨m, hm⟩ := hcent u (C.out_of_rotate hj hu)
    obtain ⟨m', hm', hrot⟩ := rot_surj hj hm.1
    exact ⟨m', C.center_rotate hj hm hm' hrot⟩
  exact C'.two_nonadj_canon hgap hpath hn hcent' (C.out_rotate hj hx) (C.out_rotate hj hy)
    (C.center_rotate hj hcx (by omega) (by unfold rot; split_ifs <;> omega))
    (C.center_rotate hj hcy (by omega) (by unfold rot; split_ifs <;> omega))

theorem dist_le_two_cases (hG : G.Connected) {u w : V} (h : G.dist u w ≤ 2) :
    u = w ∨ G.Adj u w ∨ ∃ q, G.Adj u q ∧ G.Adj q w := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u w
  rw [← hp] at h
  cases p with
  | nil => exact Or.inl rfl
  | cons h1 p =>
    cases p with
    | nil => exact Or.inr (Or.inl h1)
    | cons h2 p =>
      cases p with
      | nil => exact Or.inr (Or.inr ⟨_, h1, h2⟩)
      | cons _ _ => simp at h

/-- The final contradiction: two vertices of the hole are far from `v`. -/
theorem Cyc.final (hG : G.Connected) (hcf : ClawFree G) (hgap : ¬ Gap G 2)
    (hrad : ∀ u, ∃ w, 3 ≤ G.dist u w) {v z : V} (hfar : ∀ w, 3 ≤ G.dist v w ↔ w = z)
    (C : Cyc G n) (hn : 7 ≤ n) (hpath : ¬ Nonempty (IndPath G n)) : False := by
  have hcent : ∀ u, C.Out u → ∃ m, C.Center u m := fun u hu =>
    C.center_exists hG hcf hgap hpath hrad hn hu
  -- position of `v`
  obtain ⟨m, hm, hpos⟩ : ∃ m < n, v = C.vertex m ∨ (C.Out v ∧ C.Center v m) := by
    by_cases hon : ∃ m < n, v = C.vertex m
    · obtain ⟨m, hm, h⟩ := hon; exact ⟨m, hm, Or.inl h⟩
    · push_neg at hon
      obtain ⟨m, hc⟩ := hcent v hon
      exact ⟨m, hc.1, Or.inr ⟨hon, hc⟩⟩
  have far : ∀ t < n, ((m + 3 = t ∨ m + 3 = t + n) ∨ (t + 3 = m ∨ t + 3 = m + n)) →
      3 ≤ G.dist v (C.vertex t) := by
    intro t ht hd
    by_contra hlt
    rcases dist_le_two_cases (u := v) (w := C.vertex t) hG (by omega) with he | ha | ⟨q, hvq, hqt⟩
    · rcases hpos with rfl | ⟨hout, _⟩
      · have := C.inj hm ht he; omega
      · exact hout t ht he
    · rcases hpos with rfl | ⟨_, hc⟩
      · have := (C.adj hm ht).1 ha; unfold CycleAdjacent at this; omega
      · have := (hc.2 t ht).1 ha; unfold CycleAdjacent at this; omega
    · by_cases hqon : ∃ i < n, q = C.vertex i
      · obtain ⟨i, hi, rfl⟩ := hqon
        have hit := (C.adj hi ht).1 hqt
        rcases hpos with rfl | ⟨_, hc⟩
        · have := (C.adj hm hi).1 hvq
          unfold CycleAdjacent at this hit; omega
        · have := (hc.2 i hi).1 hvq
          unfold CycleAdjacent at this hit; omega
      · push_neg at hqon
        obtain ⟨mq, hcq⟩ := hcent q hqon
        have htq := (hcq.2 t ht).1 hqt
        rcases hpos with rfl | ⟨hout, hc⟩
        · have := (hcq.2 m hm).1 hvq.symm
          unfold CycleAdjacent at this htq; omega
        · by_cases h1 : m + 2 = mq ∨ m + 2 = mq + n
          · exact C.two_nonadj hgap hpath hn hcent hout hqon hc hcq h1 hvq
          by_cases h2 : mq + 2 = m ∨ mq + 2 = m + n
          · exact C.two_nonadj hgap hpath hn hcent hqon hout hcq hc h2 hvq.symm
          apply C.far_nonadj hcf hn hout hc hcq _ hvq
          intro i hi hiq hnear
          have := hcq.1
          unfold CycleAdjacent at hiq hnear htq; omega
  have f1 := far (if m + 3 < n then m + 3 else m + 3 - n) (by split_ifs <;> omega)
    (by split_ifs <;> omega)
  have f2 := far (if 3 ≤ m then m - 3 else m + n - 3) (by split_ifs <;> omega)
    (by split_ifs <;> omega)
  have e1 := (hfar _).1 f1
  have e2 := (hfar _).1 f2
  have := C.inj (by split_ifs <;> omega) (by split_ifs <;> omega) (e1.trans e2.symm)
  split_ifs at this <;> omega

/-- Claw-freeness in the two formulations. -/
theorem clawFree_of_not_hasClaw (h : ¬ HasClaw G) : ClawFree G := by
  intro r a b c hab hac hbc hra hrb hrc
  by_contra hc
  push_neg at hc
  exact h ⟨r, a, b, c, hra, hrb, hrc, hab, hac, hbc, hc.1, hc.2.1, hc.2.2⟩

theorem adj_dist_le (hG : G.Connected) {v u w : V} (h : G.Adj u w) :
    G.dist v w ≤ G.dist v u + 1 := by
  have := hG.dist_triangle (u := v) (v := u) (w := w)
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr h] at this
  exact this

/-- The configuration `z, y, a, v, a', x` is an induced `P₆` or `C₆`. -/
theorem six (hG : G.Connected) (hcf : ClawFree G) (hrad : ∀ u, ∃ w, 3 ≤ G.dist u w)
    {v z : V} (hfar : ∀ w, 3 ≤ G.dist v w ↔ w = z) :
    Nonempty (IndPath G 6) ∨ Nonempty (Cyc G 6) := by
  have hz3 : 3 ≤ G.dist v z := (hfar z).2 rfl
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist v z
  have hd3 : G.dist v z = 3 := by
    by_contra hne
    have := (geodesic_vertex_dist hG p hp (i := 3) (by omega)).1
    have hz := (hfar (p.getVert 3)).1 (by omega)
    rw [hz] at this; omega
  have hpl : p.length = 3 := hp.trans hd3
  set a := p.getVert 1 with ha
  set y := p.getVert 2 with hy
  have hva : G.Adj v a := by
    have := p.adj_getVert_succ (i := 0) (by omega)
    rwa [SimpleGraph.Walk.getVert_zero] at this
  have hay : G.Adj a y := p.adj_getVert_succ (i := 1) (by omega)
  have hyz : G.Adj y z := by
    have := p.adj_getVert_succ (i := 2) (by omega)
    rwa [show 2 + 1 = p.length by omega, SimpleGraph.Walk.getVert_length] at this
  have dva : G.dist v a = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hva
  have dvy : G.dist v y = 2 := (geodesic_vertex_dist hG p hp (i := 2) (by omega)).1
  obtain ⟨x, hax⟩ := hrad a
  have daz : G.dist a z ≤ 2 := by
    have := G.dist_le (SimpleGraph.Walk.cons hay (SimpleGraph.Walk.cons hyz .nil))
    simpa using this
  have hxz : x ≠ z := by rintro rfl; omega
  have dvx : G.dist v x = 2 := by
    have h1 : ¬ 3 ≤ G.dist v x := fun h => hxz ((hfar x).1 h)
    have tri := hG.dist_triangle (u := a) (v := v) (w := x)
    have dav : G.dist a v = 1 := by rw [SimpleGraph.dist_comm]; exact dva
    omega
  obtain ⟨q, hq⟩ := hG.exists_walk_length_eq_dist v x
  set a' := q.getVert 1 with ha'
  have hva' : G.Adj v a' := by
    have := q.adj_getVert_succ (i := 0) (by omega)
    rwa [SimpleGraph.Walk.getVert_zero] at this
  have ha'x : G.Adj a' x := by
    have := q.adj_getVert_succ (i := 1) (by omega)
    rwa [show 1 + 1 = q.length by omega, SimpleGraph.Walk.getVert_length] at this
  have dva' : G.dist v a' = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hva'
  have dvv : G.dist v v = 0 := SimpleGraph.dist_self
  -- adjacent vertices have distances from `v` differing by at most one
  have lip : ∀ {s t : V}, G.Adj s t → G.dist v t ≤ G.dist v s + 1 ∧
      G.dist v s ≤ G.dist v t + 1 := fun h => ⟨adj_dist_le hG h, adj_dist_le hG h.symm⟩
  have two : ∀ {s t r : V}, G.Adj s t → G.Adj t r → G.dist s r ≤ 2 := by
    intro s t r h1 h2
    have := G.dist_le (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 .nil))
    simpa using this
  have naa' : ¬ G.Adj a a' := fun h => by have := two h ha'x; omega
  have nax : ¬ G.Adj a x := fun h => by
    have := SimpleGraph.dist_eq_one_iff_adj.mpr h; omega
  have nyx : ¬ G.Adj y x := fun h => by have := two hay h; omega
  have nza : ¬ G.Adj z a := fun h => by have := lip h; omega
  have nzv : ¬ G.Adj z v := fun h => by have := lip h; omega
  have nza' : ¬ G.Adj z a' := fun h => by have := lip h; omega
  have nyv : ¬ G.Adj y v := fun h => by have := lip h; omega
  have nvx : ¬ G.Adj v x := fun h => by have := lip h; omega
  have hne_aa' : a ≠ a' := fun h => nax (h ▸ ha'x)
  have hne_az : a ≠ z := fun h => by rw [h] at dva; omega
  have hne_a'z : a' ≠ z := fun h => by rw [h] at dva'; omega
  have nya' : ¬ G.Adj y a' := by
    intro h
    have hcl := hcf (r := y) (a := a) (b := a') (c := z) hne_aa' hne_az hne_a'z hay.symm h hyz
    rcases hcl with h' | h' | h'
    · exact naa' h'
    · exact nza h'.symm
    · exact nza' h'.symm
  -- distinctness from the distance profile `3, 2, 1, 0, 1, 2`
  have hne_yx : y ≠ x := fun h => by
    have := SimpleGraph.dist_eq_one_iff_adj.mpr hay; rw [h] at this; omega
  let f : ℕ → V := fun i =>
    if i = 0 then z else if i = 1 then y else if i = 2 then a else if i = 3 then v else
      if i = 4 then a' else x
  have f0 : f 0 = z := by simp [f]
  have f1 : f 1 = y := by simp [f]
  have f2 : f 2 = a := by simp [f]
  have f3 : f 3 = v := by simp [f]
  have f4 : f 4 = a' := by simp [f]
  have f5 : f 5 = x := by simp [f]
  have finj : ∀ ⦃i j⦄, i < 6 → j < 6 → f i = f j → i = j := by
    intro i j hi hj h
    interval_cases i <;> interval_cases j <;> simp only [f0, f1, f2, f3, f4, f5] at h <;>
      first
      | rfl
      | exact absurd h hne_aa' | exact absurd h.symm hne_aa'
      | exact absurd h hne_yx | exact absurd h.symm hne_yx
      | (exfalso; have := congrArg (G.dist v) h
         simp only [hd3, dvy, dva, dvv, dva', dvx] at this; omega)
  have s1 : ¬ G.Adj a' a := fun h => naa' h.symm
  have s2 : ¬ G.Adj x a := fun h => nax h.symm
  have s3 : ¬ G.Adj x y := fun h => nyx h.symm
  have s4 : ¬ G.Adj a z := fun h => nza h.symm
  have s5 : ¬ G.Adj v z := fun h => nzv h.symm
  have s6 : ¬ G.Adj a' z := fun h => nza' h.symm
  have s7 : ¬ G.Adj v y := fun h => nyv h.symm
  have s8 : ¬ G.Adj x v := fun h => nvx h.symm
  have s9 : ¬ G.Adj a' y := fun h => nya' h.symm
  have t1 := hyz.symm
  have t2 := hay.symm
  have t3 := hva.symm
  have t4 := hva'.symm
  have t5 := ha'x.symm
  by_cases hzx : G.Adj z x
  · right
    have t6 := hzx.symm
    refine ⟨⟨by omega, f, finj, fun i j hi hj => ?_⟩⟩
    unfold CycleAdjacent
    interval_cases i <;> interval_cases j <;>
      simp [f0, f1, f2, f3, f4, f5, hyz, hay, hva, hva', ha'x, hzx, t1, t2, t3, t4, t5, t6,
        naa', nax, nyx, nza, nzv, nza', nyv, nvx, nya', s1, s2, s3, s4, s5, s6, s7, s8, s9]
  · left
    have t6 : ¬ G.Adj x z := fun h => hzx h.symm
    refine ⟨⟨f, finj, fun i j hi hj => ?_⟩⟩
    interval_cases i <;> interval_cases j <;>
      simp [f0, f1, f2, f3, f4, f5, hyz, hay, hva, hva', ha'x, hzx, t1, t2, t3, t4, t5, t6,
        naa', nax, nyx, nza, nzv, nza', nyv, nvx, nya', s1, s2, s3, s4, s5, s6, s7, s8, s9]

/-- A longest induced cycle: odd, of order at least seven, with no induced path
of the same order. -/
theorem longest_hole (hG : G.Connected) (hgap : ¬ Gap G 2) (hcf : ClawFree G)
    (h6 : Nonempty (IndPath G 6) ∨ Nonempty (Cyc G 6)) :
    ∃ ℓ, 7 ≤ ℓ ∧ Nonempty (Cyc G ℓ) ∧ ¬ Nonempty (IndPath G ℓ) := by
  let N := Fintype.card V
  have hP6 : ∃ k, 6 ≤ k ∧ Nonempty (IndPath G k) := by
    rcases h6 with hP | hQ
    · exact ⟨6, le_rfl, hP⟩
    · obtain ⟨Q⟩ := hQ
      rcases Q.even_grow hG hgap hcf (by norm_num) le_rfl with hP | hQ'
      · exact ⟨7, by norm_num, hP⟩
      · obtain ⟨Q'⟩ := hQ'
        exact ⟨6, le_rfl, ⟨Q'.toPath⟩⟩
  obtain ⟨k₀, hk₀, ⟨P₀⟩⟩ := hP6
  let mP := Nat.findGreatest (fun k => Nonempty (IndPath G k)) N
  have hmP : Nonempty (IndPath G mP) := Nat.findGreatest_spec (P := fun k =>
    Nonempty (IndPath G k)) P₀.le_card ⟨P₀⟩
  have hmP_ge : k₀ ≤ mP := Nat.le_findGreatest P₀.le_card ⟨P₀⟩
  have pathmax : ∀ k, Nonempty (IndPath G k) → k ≤ mP := fun k ⟨P⟩ =>
    Nat.le_findGreatest P.le_card ⟨P⟩
  obtain ⟨Pm⟩ := hmP
  have hC : Nonempty (Cyc G (mP + 1)) := by
    rcases Pm.close_or_extend hG hgap (by omega) with hP | hC
    · have := pathmax _ hP; omega
    · exact hC
  obtain ⟨C₀⟩ := hC
  let mH := Nat.findGreatest (fun k => Nonempty (Cyc G k)) N
  have hmH : Nonempty (Cyc G mH) := Nat.findGreatest_spec (P := fun k =>
    Nonempty (Cyc G k)) C₀.le_card ⟨C₀⟩
  have hmH_ge : mP + 1 ≤ mH := Nat.le_findGreatest C₀.le_card ⟨C₀⟩
  have cycmax : ∀ k, Nonempty (Cyc G k) → k ≤ mH := fun k ⟨C⟩ =>
    Nat.le_findGreatest C.le_card ⟨C⟩
  refine ⟨mH, by omega, hmH, fun ⟨P⟩ => by have := pathmax _ ⟨P⟩; omega⟩

/-- The core case is impossible. -/
theorem core_false (hcore : CoreCase G) : False := by
  obtain ⟨hG, hclaw, hgap, hrad, v, z, hfar⟩ := hcore
  have hcf := clawFree_of_not_hasClaw hclaw
  obtain ⟨ℓ, hℓ, ⟨C⟩, hpath⟩ := longest_hole hG hgap hcf (six hG hcf hrad hfar)
  exact C.final hG hcf hgap hrad hfar hℓ hpath

end GraffitiPC
