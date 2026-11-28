import GraffitiPC.Proof183.Extend
import GraffitiPC.Proof183.Attachments

/-!
# Induced paths and induced cycles

An induced path of order `p` and an induced cycle of order `n` are recorded as
functions `ℕ → V`, injective on the relevant range, with the prescribed
adjacencies.  Under the hypothesis that there is no gap of two, the extension
lemma forces vertices attached only to the ends of a path or to one edge of an
even cycle; this is the engine of Lemma 3 of the paper.
-/

namespace GraffitiPC

set_option linter.unusedSectionVars false

open Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- An induced path of order `p`. -/
structure IndPath (G : SimpleGraph V) (p : ℕ) where
  f : ℕ → V
  inj : ∀ ⦃i j⦄, i < p → j < p → f i = f j → i = j
  adj : ∀ ⦃i j⦄, i < p → j < p → (G.Adj (f i) (f j) ↔ i + 1 = j ∨ j + 1 = i)

/-- An induced cycle of order `n ≥ 4`. -/
structure Cyc (G : SimpleGraph V) (n : ℕ) where
  len : 4 ≤ n
  vertex : ℕ → V
  inj : ∀ ⦃i j⦄, i < n → j < n → vertex i = vertex j → i = j
  adj : ∀ ⦃i j⦄, i < n → j < n → (G.Adj (vertex i) (vertex j) ↔ CycleAdjacent n i j)

/-- A long induced cycle is a hole in the sense of `Attachments`. -/
def Cyc.toHole {n : ℕ} (C : Cyc G n) (h : 7 ≤ n) : Hole G n :=
  ⟨h, C.vertex, C.inj, C.adj⟩

/-! ### Generic set constructions -/

/-- The image of a chain of consecutive adjacent vertices is connected. -/
theorem connSet_chain (g : ℕ → V) (a b : ℕ)
    (h : ∀ i, a ≤ i → i < b → G.Adj (g i) (g (i + 1))) :
    ConnSet G ((Finset.Icc a b).image g) := by
  have mem : ∀ i, a ≤ i → i ≤ b → g i ∈ (Finset.Icc a b).image g := fun i h1 h2 =>
    Finset.mem_image.2 ⟨i, Finset.mem_Icc.2 ⟨h1, h2⟩, rfl⟩
  have walk : ∀ k, a ≤ k → k ≤ b →
      ∃ p : G.Walk (g k) (g a), WalkIn ((Finset.Icc a b).image g) p := by
    intro k hak
    induction k, hak using Nat.le_induction with
    | base => exact fun hab => ⟨SimpleGraph.Walk.nil, walkIn_nil (mem a le_rfl hab)⟩
    | succ k hak ih =>
      intro hkb
      obtain ⟨p, hp⟩ := ih (by omega)
      have hadj := (h k hak (by omega)).symm
      exact ⟨SimpleGraph.Walk.cons hadj p, walkIn_cons hadj (mem (k + 1) (by omega) hkb) hp⟩
  apply connSet_of_root (r := g a)
  intro u hu
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hu
  obtain ⟨hak, hkb⟩ := Finset.mem_Icc.1 hk
  exact walk k hak hkb

/-- Colouring an image by the parity of the index. -/
theorem bip_of_parity (g : ℕ → V) (I : Finset ℕ) (hinj : Set.InjOn g I)
    (h : ∀ i ∈ I, ∀ j ∈ I, G.Adj (g i) (g j) → i % 2 ≠ j % 2) :
    InducesBipartite G (I.image g) := by
  refine ⟨fun v => decide (∃ i ∈ I, g i = v ∧ i % 2 = 0), ?_⟩
  have col : ∀ i ∈ I, decide (∃ i' ∈ I, g i' = g i ∧ i' % 2 = 0) = decide (i % 2 = 0) := by
    intro i hi
    apply decide_eq_decide.2
    constructor
    · rintro ⟨i', hi', he, hp⟩
      rw [← hinj hi' hi he]; exact hp
    · intro hp; exact ⟨i, hi, rfl, hp⟩
  intro u hu w hw huw
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hu
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hw
  dsimp only
  rw [col i hi, col j hj]
  have := h i hi j hj huw
  intro he
  apply this
  have h1 := decide_eq_decide.1 he
  omega

/-- Without a gap of two, a local configuration with `|S| ≥ |D| + 2` leaves a
vertex of `N[S]` undominated by `D`. -/
theorem exists_undominated (hG : G.Connected) (hgap : ¬ Gap G 2) {S D : Finset V}
    (hSne : S.Nonempty) (hSb : InducesBipartite G S) (hDne : D.Nonempty) (hD : ConnSet G D)
    (hk : D.card + 2 ≤ S.card) : ∃ x, InClosed G S x ∧ ¬ Dominated G D x := by
  by_contra h
  push_neg at h
  exact hgap (gap_of_local hG hSne hSb hDne hD h hk)

theorem card_image_range {g : ℕ → V} {I : Finset ℕ} (hinj : Set.InjOn g I) :
    (I.image g).card = I.card := Finset.card_image_of_injOn hinj

/-! ### Bounds on orders -/

theorem IndPath.le_card {p : ℕ} (P : IndPath G p) : p ≤ Fintype.card V := by
  have : ((Finset.range p).image P.f).card = p := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj h
    exact P.inj (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) h
  rw [← this]; exact Finset.card_le_univ _

theorem Cyc.le_card {n : ℕ} (C : Cyc G n) : n ≤ Fintype.card V := by
  have : ((Finset.range n).image C.vertex).card = n := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj h
    exact C.inj (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) h
  rw [← this]; exact Finset.card_le_univ _

/-- Deleting a vertex of an induced cycle leaves an induced path. -/
def Cyc.toPath {n : ℕ} (C : Cyc G n) : IndPath G (n - 1) where
  f := C.vertex
  inj := fun i j hi hj h => C.inj (by omega) (by omega) h
  adj := fun i j hi hj => by
    rw [C.adj (by omega) (by omega)]
    unfold CycleAdjacent
    omega

/-! ### Paths -/

/-- Reversing a path. -/
def IndPath.reverse {p : ℕ} (P : IndPath G p) : IndPath G p where
  f := fun i => P.f (p - 1 - i)
  inj := fun i j hi hj h => by
    have := P.inj (by omega) (by omega) h
    omega
  adj := fun i j hi hj => by
    rw [P.adj (by omega) (by omega)]
    omega

/-- Appending a vertex adjacent exactly to the last vertex. -/
def IndPath.snoc {p : ℕ} (P : IndPath G p) (w : V) (hout : ∀ i < p, w ≠ P.f i)
    (hw : ∀ i < p, (G.Adj w (P.f i) ↔ i + 1 = p)) : IndPath G (p + 1) where
  f := fun i => if i < p then P.f i else w
  inj := fun i j hi hj h => by
    by_cases hi' : i < p <;> by_cases hj' : j < p <;> simp only [hi', hj', if_true,
      if_false] at h
    · exact P.inj hi' hj' h
    · exact absurd h.symm (hout i hi')
    · exact absurd h (hout j hj')
    · omega
  adj := fun i j hi hj => by
    by_cases hi' : i < p <;> by_cases hj' : j < p <;> simp only [hi', hj', if_true,
      if_false]
    · exact P.adj hi' hj'
    · rw [SimpleGraph.adj_comm, hw i hi']; omega
    · rw [hw j hj']; omega
    · have : i = j := by omega
      subst this; simp

/-- Closing a path by a vertex adjacent exactly to both ends. -/
def IndPath.close {p : ℕ} (P : IndPath G p) (hp : 3 ≤ p) (w : V) (hout : ∀ i < p, w ≠ P.f i)
    (hw : ∀ i < p, (G.Adj w (P.f i) ↔ i = 0 ∨ i + 1 = p)) : Cyc G (p + 1) where
  len := by omega
  vertex := fun i => if i < p then P.f i else w
  inj := fun i j hi hj h => by
    by_cases hi' : i < p <;> by_cases hj' : j < p <;> simp only [hi', hj', if_true,
      if_false] at h
    · exact P.inj hi' hj' h
    · exact absurd h.symm (hout i hi')
    · exact absurd h (hout j hj')
    · omega
  adj := fun i j hi hj => by
    unfold CycleAdjacent
    by_cases hi' : i < p <;> by_cases hj' : j < p <;> simp only [hi', hj', if_true,
      if_false]
    · rw [P.adj hi' hj']; omega
    · rw [SimpleGraph.adj_comm, hw i hi']; omega
    · rw [hw j hj']; omega
    · have : i = j := by omega
      subst this; simp; omega

/-- The vertex set of a path and its interior. -/
theorem IndPath.local_sets {p : ℕ} (P : IndPath G p) (hp : 3 ≤ p) :
    ((Finset.range p).image P.f).Nonempty ∧
    InducesBipartite G ((Finset.range p).image P.f) ∧
    ((Finset.Icc 1 (p - 2)).image P.f).Nonempty ∧
    ConnSet G ((Finset.Icc 1 (p - 2)).image P.f) ∧
    ((Finset.Icc 1 (p - 2)).image P.f).card + 2 ≤ ((Finset.range p).image P.f).card := by
  have injR : Set.InjOn P.f (Finset.range p) := fun i hi j hj h =>
    P.inj (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) h
  have injI : Set.InjOn P.f (Finset.Icc 1 (p - 2)) := fun i hi j hj h =>
    P.inj (by have := (Finset.mem_Icc.1 hi).2; omega)
      (by have := (Finset.mem_Icc.1 hj).2; omega) h
  refine ⟨⟨P.f 0, Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by omega), rfl⟩⟩, ?_,
    ⟨P.f 1, Finset.mem_image.2 ⟨1, Finset.mem_Icc.2 ⟨le_rfl, by omega⟩, rfl⟩⟩, ?_, ?_⟩
  · apply bip_of_parity _ _ injR
    intro i hi j hj h
    rw [P.adj (Finset.mem_range.1 hi) (Finset.mem_range.1 hj)] at h
    omega
  · apply connSet_chain
    intro i hi1 hi2
    exact (P.adj (by omega) (by omega)).2 (Or.inl rfl)
  · rw [card_image_range injR, card_image_range injI, Nat.card_Icc, Finset.card_range]
    omega

/-- Without a gap of two, some outside vertex sees a path only at its ends. -/
theorem IndPath.exists_end_witness (hG : G.Connected) (hgap : ¬ Gap G 2) {p : ℕ}
    (P : IndPath G p) (hp : 3 ≤ p) :
    ∃ w, (∀ i < p, w ≠ P.f i) ∧ (∃ i < p, G.Adj w (P.f i)) ∧
      ∀ i < p, G.Adj w (P.f i) → i = 0 ∨ i + 1 = p := by
  obtain ⟨hSne, hSb, hDne, hD, hk⟩ := P.local_sets hp
  obtain ⟨x, hxS, hxD⟩ := exists_undominated hG hgap hSne hSb hDne hD hk
  have inD : ∀ i, 1 ≤ i → i ≤ p - 2 → P.f i ∈ (Finset.Icc 1 (p - 2)).image P.f :=
    fun i h1 h2 => Finset.mem_image.2 ⟨i, Finset.mem_Icc.2 ⟨h1, h2⟩, rfl⟩
  have hout : ∀ i < p, x ≠ P.f i := by
    intro i hi he
    subst he
    apply hxD
    by_cases h1 : 1 ≤ i ∧ i ≤ p - 2
    · exact Or.inl (inD i h1.1 h1.2)
    · by_cases h0 : i = 0
      · subst h0
        exact Or.inr ⟨P.f 1, inD 1 le_rfl (by omega), (P.adj (by omega) (by omega)).2
          (Or.inl rfl)⟩
      · exact Or.inr ⟨P.f (p - 2), inD (p - 2) (by omega) le_rfl,
          (P.adj hi (by omega)).2 (Or.inr (by omega))⟩
  refine ⟨x, hout, ?_, ?_⟩
  · rcases hxS with hx | ⟨s, hs, hxs⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      exact absurd rfl (hout i (Finset.mem_range.1 hi))
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hs
      exact ⟨i, Finset.mem_range.1 hi, hxs⟩
  · intro i hi hadj
    by_contra hmid
    exact hxD (Or.inr ⟨P.f i, inD i (by omega) (by omega), hadj⟩)

/-- A longest induced path of order at least three closes into an induced
cycle one longer. -/
theorem IndPath.close_or_extend (hG : G.Connected) (hgap : ¬ Gap G 2) {p : ℕ}
    (P : IndPath G p) (hp : 3 ≤ p) :
    Nonempty (IndPath G (p + 1)) ∨ Nonempty (Cyc G (p + 1)) := by
  obtain ⟨w, hout, ⟨i₀, hi₀, hw₀⟩, hends⟩ := P.exists_end_witness hG hgap hp
  by_cases h0 : G.Adj w (P.f 0) <;> by_cases h1 : G.Adj w (P.f (p - 1))
  · refine Or.inr ⟨P.close hp w hout fun i hi => ⟨hends i hi, ?_⟩⟩
    rintro (rfl | h)
    · exact h0
    · have : i = p - 1 := by omega
      subst this; exact h1
  · -- only the first end: extend the reversed path
    left
    refine ⟨P.reverse.snoc w (fun i hi => hout _ (by omega)) fun i hi => ?_⟩
    change G.Adj w (P.f (p - 1 - i)) ↔ i + 1 = p
    constructor
    · intro h
      rcases hends _ (by omega) h with h' | h'
      · omega
      · have : p - 1 - i = p - 1 := by omega
        rw [this] at h; exact absurd h h1
    · intro h
      have : p - 1 - i = 0 := by omega
      rw [this]; exact h0
  · left
    refine ⟨P.snoc w hout fun i hi => ?_⟩
    constructor
    · intro h
      rcases hends i hi h with rfl | h'
      · exact absurd h h0
      · exact h'
    · intro h
      have : i = p - 1 := by omega
      subst this; exact h1
  · exfalso
    rcases hends i₀ hi₀ hw₀ with rfl | h'
    · exact h0 hw₀
    · have : i₀ = p - 1 := by omega
      subst this; exact h1 hw₀

/-! ### Rotations and even cycles -/

/-- Cyclic shift of positions by `j`. -/
def rot (n j k : ℕ) : ℕ := if j + k < n then j + k else j + k - n

theorem rot_lt {n j k : ℕ} (hj : j < n) (hk : k < n) : rot n j k < n := by
  unfold rot; split_ifs <;> omega

theorem rot_inj {n j a b : ℕ} (ha : a < n) (hb : b < n) (h : rot n j a = rot n j b) :
    a = b := by
  unfold rot at h; split_ifs at h <;> omega

theorem cycleAdjacent_rot {n j a b : ℕ} (hn : 3 ≤ n) (hj : j < n) (ha : a < n) (hb : b < n) :
    CycleAdjacent n (rot n j a) (rot n j b) ↔ CycleAdjacent n a b := by
  unfold rot CycleAdjacent; split_ifs <;> omega

/-- The induced cycle read from position `j`. -/
def Cyc.rotate {c : ℕ} (Q : Cyc G c) (j : ℕ) (hj : j < c) : Cyc G c where
  len := Q.len
  vertex := fun k => Q.vertex (rot c j k)
  inj := fun a b ha hb h => rot_inj ha hb (Q.inj (rot_lt hj ha) (rot_lt hj hb) h)
  adj := fun a b ha hb => by
    rw [Q.adj (rot_lt hj ha) (rot_lt hj hb), cycleAdjacent_rot (by have := Q.len; omega) hj ha hb]

/-- Without a gap of two, the edge `{vertex 0, vertex 1}` of an even induced
cycle has a private neighbour adjacent to its two ends and to nothing else on
the cycle. -/
theorem Cyc.edge_witness (hG : G.Connected) (hgap : ¬ Gap G 2) (hcf : ClawFree G) {c : ℕ}
    (Q : Cyc G c) (heven : c % 2 = 0) :
    ∃ w, (∀ i < c, w ≠ Q.vertex i) ∧ ∀ i < c, (G.Adj w (Q.vertex i) ↔ i = 0 ∨ i = 1) := by
  have hc := Q.len
  have injR : Set.InjOn Q.vertex (Finset.range c) := fun i hi j hj h =>
    Q.inj (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) h
  have injI : Set.InjOn Q.vertex (Finset.Icc 2 (c - 1)) := fun i hi j hj h =>
    Q.inj (by have := (Finset.mem_Icc.1 hi).2; omega)
      (by have := (Finset.mem_Icc.1 hj).2; omega) h
  have hSb : InducesBipartite G ((Finset.range c).image Q.vertex) := by
    apply bip_of_parity _ _ injR
    intro i hi j hj h
    rw [Q.adj (Finset.mem_range.1 hi) (Finset.mem_range.1 hj)] at h
    have := Finset.mem_range.1 hi
    have := Finset.mem_range.1 hj
    unfold CycleAdjacent at h
    omega
  have hD : ConnSet G ((Finset.Icc 2 (c - 1)).image Q.vertex) := by
    apply connSet_chain
    intro i h1 h2
    exact (Q.adj (by omega) (by omega)).2 (Or.inl rfl)
  have hk : ((Finset.Icc 2 (c - 1)).image Q.vertex).card + 2 ≤
      ((Finset.range c).image Q.vertex).card := by
    rw [card_image_range injR, card_image_range injI, Nat.card_Icc, Finset.card_range]
    omega
  have inD : ∀ i, 2 ≤ i → i ≤ c - 1 → Q.vertex i ∈ (Finset.Icc 2 (c - 1)).image Q.vertex :=
    fun i h1 h2 => Finset.mem_image.2 ⟨i, Finset.mem_Icc.2 ⟨h1, h2⟩, rfl⟩
  obtain ⟨x, hxS, hxD⟩ := exists_undominated hG hgap
    ⟨Q.vertex 0, Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by omega), rfl⟩⟩ hSb
    ⟨Q.vertex 2, inD 2 le_rfl (by omega)⟩ hD hk
  have hout : ∀ i < c, x ≠ Q.vertex i := by
    intro i hi' he
    subst he
    apply hxD
    by_cases h1 : 2 ≤ i
    · exact Or.inl (inD i h1 (by omega))
    · by_cases h0 : i = 0
      · subst h0
        exact Or.inr ⟨Q.vertex (c - 1), inD (c - 1) (by omega) le_rfl,
          (Q.adj (by omega) (by omega)).2 (by unfold CycleAdjacent; omega)⟩
      · exact Or.inr ⟨Q.vertex 2, inD 2 le_rfl (by omega),
          (Q.adj hi' (by omega)).2 (by unfold CycleAdjacent; omega)⟩
  have hnb : ∀ i < c, G.Adj x (Q.vertex i) → i = 0 ∨ i = 1 := by
    intro i hi' hadj
    by_contra hmid
    exact hxD (Or.inr ⟨Q.vertex i, inD i (by omega) (by omega), hadj⟩)
  have hsome : ∃ i < c, G.Adj x (Q.vertex i) := by
    rcases hxS with hx | ⟨s, hs, hxs⟩
    · obtain ⟨i, hi', rfl⟩ := Finset.mem_image.1 hx
      exact absurd rfl (hout i (Finset.mem_range.1 hi'))
    · obtain ⟨i, hi', rfl⟩ := Finset.mem_image.1 hs
      exact ⟨i, Finset.mem_range.1 hi', hxs⟩
  -- a claw at `vertex t` with leaves `vertex u`, `vertex s` and `x`
  have claw_at : ∀ t u s, t < c → u < c → s < c → CycleAdjacent c t u →
      CycleAdjacent c t s → u ≠ s → ¬ CycleAdjacent c u s → G.Adj x (Q.vertex t) →
      ¬ G.Adj x (Q.vertex u) → ¬ G.Adj x (Q.vertex s) → False := by
    intro t u s ht hu hs htu hts hus hnus hxt hxu hxs
    have := hcf (a := Q.vertex u) (b := Q.vertex s) (c := x)
      (fun h => hus (Q.inj hu hs h)) (fun h => hout u hu h.symm)
      (fun h => hout s hs h.symm) ((Q.adj ht hu).2 htu) ((Q.adj ht hs).2 hts) hxt.symm
    rcases this with h | h | h
    · exact hnus ((Q.adj hu hs).1 h)
    · exact hxu h.symm
    · exact hxs h.symm
  have notfar : ∀ i < c, 2 ≤ i → ¬ G.Adj x (Q.vertex i) := fun i hi h2 h => by
    have := hnb i hi h; omega
  have h0 : G.Adj x (Q.vertex 0) := by
    by_contra h0
    obtain ⟨i, hi', hxi⟩ := hsome
    have hi1 : i = 1 := by rcases hnb i hi' hxi with rfl | h <;> [exact absurd hxi h0; exact h]
    subst hi1
    exact claw_at 1 0 2 (by omega) (by omega) (by omega) (by unfold CycleAdjacent; omega)
      (by unfold CycleAdjacent; omega) (by omega) (by unfold CycleAdjacent; omega) hxi h0
      (notfar 2 (by omega) le_rfl)
  have h1 : G.Adj x (Q.vertex 1) := by
    by_contra h1
    exact claw_at 0 (c - 1) 1 (by omega) (by omega) (by omega)
      (by unfold CycleAdjacent; omega) (by unfold CycleAdjacent; omega) (by omega)
      (by unfold CycleAdjacent; omega) h0 (notfar (c - 1) (by omega) (by omega)) h1
  refine ⟨x, hout, fun i hi' => ⟨hnb i hi', ?_⟩⟩
  rintro (rfl | rfl)
  · exact h0
  · exact h1

/-- An even induced cycle of order at least six yields an induced path or an
induced cycle one longer. -/
theorem Cyc.even_grow (hG : G.Connected) (hgap : ¬ Gap G 2) (hcf : ClawFree G) {c : ℕ}
    (Q : Cyc G c) (heven : c % 2 = 0) (h6 : 6 ≤ c) :
    Nonempty (IndPath G (c + 1)) ∨ Nonempty (Cyc G (c + 1)) := by
  obtain ⟨β, hβo, hβ⟩ := Q.edge_witness hG hgap hcf heven
  obtain ⟨α, hαo', hα'⟩ := (Q.rotate (c - 1) (by omega)).edge_witness hG hgap hcf heven
  -- position `i` of `Q` is position `back i` of the rotated cycle
  have back : ∀ i < c, ∃ k < c, rot c (c - 1) k = i ∧ (k = 0 ∨ k = 1 ↔ i = c - 1 ∨ i = 0) := by
    intro i hi
    refine ⟨if i = c - 1 then 0 else i + 1, by split_ifs <;> omega, ?_, ?_⟩
    · unfold rot; split_ifs <;> omega
    · by_cases hic : i = c - 1
      · simp [hic]
      · rw [if_neg hic]
        constructor
        · rintro (h | h)
          · omega
          · exact Or.inr (by omega)
        · rintro (h | h)
          · exact absurd h hic
          · exact Or.inr (by omega)
  have hαo : ∀ i < c, α ≠ Q.vertex i := by
    intro i hi
    obtain ⟨k, hk, hrot, -⟩ := back i hi
    have := hαo' k hk
    simp only [Cyc.rotate, hrot] at this
    exact this
  have hα : ∀ i < c, (G.Adj α (Q.vertex i) ↔ i = c - 1 ∨ i = 0) := by
    intro i hi
    obtain ⟨k, hk, hrot, hiff⟩ := back i hi
    have := hα' k hk
    simp only [Cyc.rotate, hrot] at this
    rw [this, hiff]
  have hαβ : α ≠ β := by
    intro h
    subst h
    have := (hα (c - 1) (by omega)).2 (Or.inl rfl)
    rcases (hβ (c - 1) (by omega)).1 this with h | h <;> omega
  let g : ℕ → V := fun k => if k = 0 then β else if k < c then Q.vertex k else α
  have g0 : g 0 = β := by simp [g]
  have gc : g c = α := by simp [g]; omega
  have gk : ∀ k, 1 ≤ k → k < c → g k = Q.vertex k := by
    intro k h1 h2; simp only [g]; rw [if_neg (by omega), if_pos h2]
  have ginj : ∀ ⦃i j⦄, i < c + 1 → j < c + 1 → g i = g j → i = j := by
    intro i j hi hj h
    rcases Nat.eq_zero_or_pos i with rfl | hi0 <;> rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rfl
    · rw [g0] at h
      by_cases hjc : j < c
      · rw [gk j hj0 hjc] at h; exact absurd h (hβo j hjc)
      · have : j = c := by omega
        subst this; rw [gc] at h; exact absurd h.symm hαβ
    · rw [g0] at h
      by_cases hic : i < c
      · rw [gk i hi0 hic] at h; exact absurd h.symm (hβo i hic)
      · have : i = c := by omega
        subst this; rw [gc] at h; exact absurd h hαβ
    · by_cases hic : i < c <;> by_cases hjc : j < c
      · rw [gk i hi0 hic, gk j hj0 hjc] at h; exact Q.inj hic hjc h
      · have : j = c := by omega
        subst this; rw [gk i hi0 hic, gc] at h; exact absurd h.symm (hαo i hic)
      · have : i = c := by omega
        subst this; rw [gk j hj0 hjc, gc] at h; exact absurd h (hαo j hjc)
      · omega
  -- adjacency on the new vertex sequence, apart from the pair `β, α`
  have gadj : ∀ ⦃i j⦄, i < c + 1 → j < c + 1 → ¬ (i = 0 ∧ j = c) → ¬ (i = c ∧ j = 0) →
      (G.Adj (g i) (g j) ↔ i + 1 = j ∨ j + 1 = i) := by
    intro i j hi hj hn1 hn2
    rcases Nat.eq_zero_or_pos i with rfl | hi0 <;> rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp
    · rw [g0, gk j hj0 (by omega), hβ j (by omega)]; omega
    · rw [g0, gk i hi0 (by omega), SimpleGraph.adj_comm, hβ i (by omega)]; omega
    · by_cases hic : i < c <;> by_cases hjc : j < c
      · rw [gk i hi0 hic, gk j hj0 hjc, Q.adj hic hjc]; unfold CycleAdjacent; omega
      · have : j = c := by omega
        subst this; rw [gk i hi0 hic, gc, SimpleGraph.adj_comm, hα i hic]; omega
      · have : i = c := by omega
        subst this; rw [gk j hj0 hjc, gc, hα j hjc]; omega
      · have : i = j := by omega
        subst this; simp
  by_cases hab : G.Adj α β
  · right
    refine ⟨⟨by omega, g, ginj, fun i j hi hj => ?_⟩⟩
    unfold CycleAdjacent
    by_cases h1 : i = 0 ∧ j = c
    · obtain ⟨rfl, rfl⟩ := h1; rw [g0, gc]
      exact ⟨fun _ => Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), fun _ => hab.symm⟩
    by_cases h2 : i = c ∧ j = 0
    · obtain ⟨rfl, rfl⟩ := h2; rw [g0, gc]
      exact ⟨fun _ => Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), fun _ => hab⟩
    rw [gadj hi hj h1 h2]; omega
  · left
    refine ⟨⟨g, ginj, fun i j hi hj => ?_⟩⟩
    by_cases h1 : i = 0 ∧ j = c
    · obtain ⟨rfl, rfl⟩ := h1; rw [g0, gc]
      exact ⟨fun h => absurd h.symm hab, fun h => by omega⟩
    by_cases h2 : i = c ∧ j = 0
    · obtain ⟨rfl, rfl⟩ := h2; rw [g0, gc]
      exact ⟨fun h => absurd h hab, fun h => by omega⟩
    exact gadj hi hj h1 h2

end GraffitiPC
