import Graffiti183.IndexGeometry
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Finite

namespace Graffiti183

variable {V : Type*}

/-- An induced cycle with its vertices numbered cyclically from zero. -/
structure Hole (G : SimpleGraph V) (n : Nat) where
  length_ge : 7 ≤ n
  vertex : Nat → V
  vertex_inj : ∀ ⦃i j⦄, i < n → j < n → vertex i = vertex j → i = j
  adj_iff : ∀ ⦃i j⦄, i < n → j < n → (G.Adj (vertex i) (vertex j) ↔ CycleAdjacent n i j)

variable {G : SimpleGraph V} {n : Nat}

def Hole.Outside (C : Hole G n) (x : V) : Prop :=
  ∀ ⦃i⦄, i < n → x ≠ C.vertex i

/-- An outside vertex whose neighbours on the hole are precisely the edges
incident with at least one of the positions `a,b`. -/
def Hole.Attachment (C : Hole G n) (x : V) (a b : Nat) : Prop :=
  C.Outside x ∧ ∀ ⦃i⦄, i < n → (G.Adj x (C.vertex i) ↔ Touches n a b i)

def Hole.Realized (C : Hole G n) (a b : Nat) : Prop :=
  ∃ x, C.Attachment x a b

def Hole.AllAttachments (C : Hole G n) : Prop :=
  ∀ ⦃x⦄, C.Outside x → ∃ a b, a < b ∧ b < n ∧ C.Attachment x a b

def ClawFree (G : SimpleGraph V) : Prop :=
  ∀ ⦃r a b c⦄, a ≠ b → a ≠ c → b ≠ c → G.Adj r a → G.Adj r b → G.Adj r c →
    G.Adj a b ∨ G.Adj a c ∨ G.Adj b c

/-- A relation expressing distance at most two without requiring connectedness. -/
def WithinTwo (G : SimpleGraph V) (u v : V) : Prop :=
  u = v ∨ G.Adj u v ∨ ∃ w, G.Adj u w ∧ G.Adj w v

theorem dist_le_two_of_withinTwo {u v : V} (h : WithinTwo G u v) :
    G.dist u v ≤ 2 := by
  rcases h with rfl | h | ⟨w, huw, hwv⟩
  · rw [SimpleGraph.dist_self]
    decide
  · rw [SimpleGraph.dist_eq_one_iff_adj.mpr h]
    decide
  · exact G.dist_le (SimpleGraph.Walk.cons huw (SimpleGraph.Walk.cons hwv SimpleGraph.Walk.nil))

private theorem touches_at_shared {a b s i : Nat} (hs : s = a ∨ s = b)
    (hi : Incident n s i) : Touches n a b i := by
  rcases hs with rfl | rfl
  · exact Or.inl hi
  · exact Or.inr hi

theorem Hole.adj_of_long_shares_position (C : Hole G n) (hf : ClawFree G)
    {x y : V} {a b p q s : Nat} (hab : a < b) (hb : b < n)
    (hx : C.Attachment x a b) (hy : C.Attachment y p q)
    (hl : LongPair n p q) (hxs : s = a ∨ s = b) (hys : s = p ∨ s = q)
    (hxy : x ≠ y) : G.Adj x y := by
  have hs : s < n := by
    rcases hxs with rfl | rfl <;> omega
  obtain ⟨hleft, hright, hadjL, hadjR, hiL, hiR⟩ := flank_geometry C.length_ge hs
  have hpred := predIndex_lt (by have := C.length_ge; omega) hs
  obtain ⟨hyL, hyR⟩ := long_pair_misses_flanks hl hys
  have useFlank {i j : Nat} (hi : i < n) (hj : j < n) (ha : CycleAdjacent n i j)
      (hI : Incident n s i) (hX : ¬Touches n a b j) (hY : ¬Touches n p q j) : G.Adj x y := by
    have h₁ := ((hx.2 hi).2 (touches_at_shared hxs hI)).symm
    have h₂ := ((hy.2 hi).2 (touches_at_shared hys hI)).symm
    have h₃ := (C.adj_iff hi hj).2 ha
    exact (hf hxy (hx.1 hj) (hy.1 hj) h₁ h₂ h₃).resolve_right
      (fun h => h.elim (fun h => hX ((hx.2 hj).1 h)) (fun h => hY ((hy.2 hj).1 h)))
  rcases shared_endpoint_misses_flank C.length_ge hab hb hxs with hX | hX
  · exact useFlank hpred hleft hadjL hiL hX hyL
  · exact useFlank hs hright hadjR hiR hX hyR

private def Hole.Represented (C : Hole G n) (x : V) (a b : Nat) : Prop :=
  (∃ j, j < n ∧ x = C.vertex j ∧ Incident n a j ∧ Incident n b j) ∨
    C.Attachment x a b

private theorem Hole.exists_representation (C : Hole G n) (h : C.AllAttachments) (u : V) :
    ∃ a b, a < b ∧ b < n ∧ C.Represented u a b := by
  classical
  by_cases hon : ∃ j, j < n ∧ u = C.vertex j
  · obtain ⟨j, hj, rfl⟩ := hon
    by_cases hh : j + 1 = n
    · exact ⟨0, j, by have := C.length_ge; omega, hj,
        Or.inl ⟨j, hj, rfl, Or.inr (Or.inr ⟨rfl, hh⟩), Or.inl rfl⟩⟩
    · exact ⟨j, j + 1, by omega, by omega,
        Or.inl ⟨j, hj, rfl, Or.inl rfl, Or.inr (Or.inl rfl)⟩⟩
  · obtain ⟨a,b,hab,hb,hatt⟩ := h (fun j hj eq => hon ⟨j, hj, eq⟩)
    exact ⟨a,b,hab,hb,Or.inr hatt⟩

private theorem Hole.near_cycle_of_representation (C : Hole G n)
    {u : V} {a b s i : Nat} (hrep : C.Represented u a b)
    (hs : s = a ∨ s = b) (hi : i < n) (hI : Incident n s i) :
    u = C.vertex i ∨ G.Adj u (C.vertex i) := by
  rcases hrep with ⟨j,hj,rfl,hIa,hIb⟩ | hatt
  · by_cases he : j = i
    · exact Or.inl (congrArg C.vertex he)
    · have hJ : Incident n s j := by
        rcases hs with rfl | rfl
        · exact hIa
        · exact hIb
      exact Or.inr ((C.adj_iff hj hi).mpr (edges_with_common_position hj hi he hJ hI))
  · exact Or.inr ((hatt.2 hi).mpr (touches_at_shared hs hI))

private theorem Hole.rep_adj_to_long (C : Hole G n) (hf : ClawFree G)
    {u y : V} {a b p q s : Nat} (hab : a < b) (hb : b < n)
    (hu : C.Represented u a b) (hy : C.Attachment y p q) (hpq : LongPair n p q)
    (hus : s = a ∨ s = b) (hys : s = p ∨ s = q) (hne : u ≠ y) : G.Adj u y := by
  rcases hu with ⟨j,hj,rfl,h₁,h₂⟩ | h
  · have hJ : Incident n s j := by
      rcases hus with rfl | rfl
      · exact h₁
      · exact h₂
    exact ((hy.2 hj).mpr (touches_at_shared hys hJ)).symm
  · exact C.adj_of_long_shares_position hf hab hb h hy hpq hus hys hne

private theorem Hole.attachment_unique_pair (C : Hole G n)
    {u : V} {a b p q : Nat} (hab : a < b) (hb : b < n) (hpq : LongPair n p q)
    (hu : C.Represented u a b) (hy : C.Attachment u p q) : a = p ∧ b = q := by
  rcases hu with ⟨j,hj,eq,_,_⟩ | hatt
  · exact False.elim (hy.1 hj eq)
  · apply subset_of_separated_pairs hpq hab hb
    exact fun _ hi h => (hy.2 hi).mp ((hatt.2 hi).mpr h)

/-- If all long pairs occur, the first vertex of the hole is within two
edges of every vertex. This is the graph-theoretic radius step. -/
theorem Hole.withinTwo_of_all_long (C : Hole G n) (hf : ClawFree G)
    (hall : C.AllAttachments) (hreal : ∀ ⦃a b⦄, LongPair n a b → C.Realized a b) :
    ∀ u, WithinTwo G (C.vertex 0) u := by
  classical
  intro u
  have hn := C.length_ge
  have h₀ : 0 < n := by omega
  obtain ⟨a,b,hab,hb,hu⟩ := C.exists_representation hall u
  by_cases hmeet : (0 = a ∨ 0 = b) ∨ (1 = a ∨ 1 = b)
  · have near : u = C.vertex 0 ∨ G.Adj u (C.vertex 0) := by
      rcases hmeet with h | h
      · exact C.near_cycle_of_representation hu h h₀ (Or.inl rfl)
      · exact C.near_cycle_of_representation hu h h₀ (Or.inr (Or.inl rfl))
    exact near.elim (fun h => Or.inl h.symm) (fun h => Or.inr (Or.inl h.symm))
  have ha : 2 ≤ a := by omega
  by_cases hlink : ∃ p q, (p = 0 ∨ p = 1) ∧ (q = a ∨ q = b) ∧ LongPair n p q
  · obtain ⟨p,q,hp,hq,hl⟩ := hlink
    obtain ⟨y,hy⟩ := hreal hl
    have hy₀ : G.Adj (C.vertex 0) y := by
      apply SimpleGraph.Adj.symm
      apply (hy.2 h₀).mpr
      apply Or.inl
      rcases hp with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    have hne : u ≠ y := by
      intro he
      subst y
      have eq := (C.attachment_unique_pair hab hb hl hu hy).1
      omega
    have huy := C.rep_adj_to_long hf hab hb hu hy hl hq (Or.inr rfl) hne
    exact Or.inr (Or.inr ⟨y,hy₀,huy.symm⟩)
  have no₀a : ¬LongPair n 0 a := fun h => hlink ⟨0,a,Or.inl rfl,Or.inl rfl,h⟩
  have no₁a : ¬LongPair n 1 a := fun h => hlink ⟨1,a,Or.inr rfl,Or.inl rfl,h⟩
  have no₀b : ¬LongPair n 0 b := fun h => hlink ⟨0,b,Or.inl rfl,Or.inr rfl,h⟩
  have no₁b : ¬LongPair n 1 b := fun h => hlink ⟨1,b,Or.inr rfl,Or.inr rfl,h⟩
  obtain ⟨_,hbe⟩ := no_long_pair_to_first_edge hn hab hb ha no₀a no₁a no₀b no₁b
  have edge : G.Adj (C.vertex 0) (C.vertex b) :=
    (C.adj_iff h₀ hb).2 (Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩)))
  rcases C.near_cycle_of_representation hu (Or.inr rfl) hb (Or.inl rfl) with eu | eu
  · exact Or.inr (Or.inl (eu.symm ▸ edge))
  · exact Or.inr (Or.inr ⟨C.vertex b,edge,eu.symm⟩)

end Graffiti183
