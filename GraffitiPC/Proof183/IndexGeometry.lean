import GraffitiPC.Proof183.Crossing

namespace GraffitiPC

/-- Edge `i` has endpoints `i` and its cyclic successor. -/
def Incident (n a i : Nat) : Prop :=
  i = a ∨ i + 1 = a ∨ (a = 0 ∧ i + 1 = n)

/-- An edge of the cycle of positions touches at least one endpoint of the pair. -/
def Touches (n a b i : Nat) : Prop :=
  Incident n a i ∨ Incident n b i

def CycleAdjacent (n i j : Nat) : Prop :=
  i + 1 = j ∨ j + 1 = i ∨ (i = 0 ∧ j + 1 = n) ∨ (j = 0 ∧ i + 1 = n)

def FirstArc (p q i : Nat) : Prop :=
  p < i ∧ i + 1 < q

def SecondArc (n p q i : Nat) : Prop :=
  (q < i ∧ (i + 1 < n ∨ 0 < p)) ∨ i + 1 < p

theorem retained_iff_arcs {n p q i : Nat} (hpq : LongPair n p q) (hi : i < n) :
    ¬ Touches n p q i ↔ FirstArc p q i ∨ SecondArc n p q i := by
  unfold Touches Incident FirstArc SecondArc LongPair at *
  omega

theorem firstArc_contact {n p q a : Nat} (hpq : LongPair n p q) (ha : p < a ∧ a < q) :
    ∃ i, i < n ∧ FirstArc p q i ∧ Incident n a i := by
  unfold LongPair at hpq
  by_cases h : a + 1 < q
  · refine ⟨a, by omega, ⟨ha.1, h⟩, Or.inl rfl⟩
  · refine ⟨a - 1, by omega, ⟨by omega, by omega⟩, Or.inr (Or.inl (by omega))⟩

theorem secondArc_contact {n p q a : Nat} (hpq : LongPair n p q) (ha : a < n)
    (harc : a < p ∨ q < a) :
    ∃ i, i < n ∧ SecondArc n p q i ∧ Incident n a i := by
  unfold LongPair at hpq
  rcases harc with h | h
  · by_cases h' : a + 1 < p
    · exact ⟨a, ha, Or.inr h', Or.inl rfl⟩
    · by_cases hz : a = 0
      · exact ⟨n - 1, by omega, Or.inl ⟨by omega, Or.inr (by omega)⟩,
          Or.inr (Or.inr ⟨hz, by omega⟩)⟩
      · exact ⟨a - 1, by omega, Or.inr (by omega), Or.inr (Or.inl (by omega))⟩
  · by_cases h' : a + 1 < n ∨ 0 < p
    · exact ⟨a, ha, Or.inl ⟨h, h'⟩, Or.inl rfl⟩
    · exact ⟨a - 1, by omega, Or.inl ⟨by omega, Or.inl (by omega)⟩,
        Or.inr (Or.inl (by omega))⟩

def predIndex (n i : Nat) : Nat := if i = 0 then n - 1 else i - 1
def succIndex (n i : Nat) : Nat := if i + 1 = n then 0 else i + 1

theorem removed_has_retained_neighbor {n p q i : Nat} (hpq : LongPair n p q)
    (hi : i < n) (hit : Touches n p q i) :
    ∃ j, j < n ∧ CycleAdjacent n i j ∧ ¬Touches n p q j := by
  rcases hit with h | h
  · by_cases hcurrent : i = p
    · refine ⟨succIndex n i, ?_⟩
      unfold succIndex CycleAdjacent Touches Incident LongPair at *
      split <;> omega
    · refine ⟨predIndex n i, ?_⟩
      unfold predIndex CycleAdjacent Touches Incident LongPair at *
      split <;> omega
  · by_cases hcurrent : i = q
    · refine ⟨succIndex n i, ?_⟩
      unfold succIndex CycleAdjacent Touches Incident LongPair at *
      split <;> omega
    · refine ⟨predIndex n i, ?_⟩
      unfold predIndex CycleAdjacent Touches Incident LongPair at *
      split <;> omega

theorem retained_same_arc_next {n p q i j : Nat} (hpq : LongPair n p q) (hj : j < n)
    (h : FirstArc p q i ∧ FirstArc p q j ∨
      (q < i ∧ (i + 1 < n ∨ 0 < p)) ∧ (q < j ∧ (j + 1 < n ∨ 0 < p)) ∨
      i + 1 < p ∧ j + 1 < p) :
    ∀ k, i ≤ k → k ≤ j → k < n ∧ ¬ Touches n p q k := by
  intro k hik hkj
  apply And.intro (by omega)
  rw [retained_iff_arcs hpq (by omega)]
  unfold FirstArc SecondArc at *
  omega

theorem touching_distinct_pairs {n p q : Nat} (hl : LongPair n p q) :
    p ≠ q ∧ predIndex n p ≠ predIndex n q ∧ predIndex n p ≠ p ∧
      predIndex n q ≠ q ∧ predIndex n q ≠ p ∧ predIndex n p ≠ q := by
  unfold predIndex LongPair at *
  split <;> split <;> omega

theorem subset_of_separated_pairs {n p q a b : Nat} (hl : LongPair n p q)
    (hab : a < b) (hb : b < n)
    (h : ∀ i, i < n → Touches n a b i → Touches n p q i) :
    a = p ∧ b = q := by
  have aux : ∀ j, j < n → (∀ i, i < n → Incident n j i → Touches n p q i) →
      j = p ∨ j = q := by
    intro j hj hj'
    have h1 := hj' j hj (Or.inl rfl)
    have h2 : Touches n p q (predIndex n j) := by
      apply hj'
      · unfold predIndex LongPair at *
        split <;> omega
      · unfold predIndex Incident
        split <;> omega
    unfold predIndex Touches Incident LongPair at *
    split at h2 <;> omega
  have ea := aux a (by omega) (fun i hi hia => h i hi (Or.inl hia))
  have eb := aux b hb (fun i hi hib => h i hi (Or.inr hib))
  unfold LongPair at hl
  omega

theorem predIndex_lt {n i : Nat} (hn : 0 < n) (hi : i < n) :
    predIndex n i < n := by
  unfold predIndex
  split <;> omega

theorem incident_iff {n a i : Nat} (ha : a < n) (hi : i < n) :
    Incident n a i ↔ i = a ∨ i = predIndex n a := by
  unfold Incident predIndex
  split <;> omega

def leftFlank (n a : Nat) : Nat := if a < 2 then n + a - 2 else a - 2

theorem flank_geometry {n a : Nat} (hn : 7 ≤ n) (ha : a < n) :
    leftFlank n a < n ∧ succIndex n a < n ∧
    CycleAdjacent n (predIndex n a) (leftFlank n a) ∧
    CycleAdjacent n a (succIndex n a) ∧
    Incident n a (predIndex n a) ∧ Incident n a a := by
  unfold leftFlank succIndex predIndex CycleAdjacent Incident
  split <;> split <;> split <;> omega

theorem shared_endpoint_misses_flank {n a b s : Nat} (hn : 7 ≤ n)
    (hab : a < b) (hb : b < n) (hs : s = a ∨ s = b) :
    ¬ Touches n a b (leftFlank n s) ∨ ¬ Touches n a b (succIndex n s) := by
  rcases hs with rfl | rfl <;>
    unfold Touches Incident leftFlank succIndex <;> split <;> split <;> omega

theorem long_pair_misses_flanks {n a b s : Nat} (hab : LongPair n a b)
    (hs : s = a ∨ s = b) :
    ¬ Touches n a b (leftFlank n s) ∧ ¬ Touches n a b (succIndex n s) := by
  rcases hs with rfl | rfl <;>
    unfold Touches Incident leftFlank succIndex LongPair at * <;>
    split <;> split <;> omega

/-- The only disjoint pair with no long connection to position 0 or 1. -/
theorem no_long_pair_to_first_edge {n a b : Nat} (hn : 7 ≤ n) (hab : a < b)
    (hb : b < n) (ha : 2 ≤ a)
    (no₀a : ¬ LongPair n 0 a) (no₁a : ¬ LongPair n 1 a)
    (no₀b : ¬ LongPair n 0 b) (no₁b : ¬ LongPair n 1 b) :
    a = 2 ∧ b = n - 1 := by
  unfold LongPair at *
  omega

end GraffitiPC

namespace GraffitiPC

theorem edges_with_common_position {n s i j : Nat} (hi : i < n) (hj : j < n)
    (hne : i ≠ j) (h : Incident n s i) (h' : Incident n s j) :
    CycleAdjacent n i j := by
  unfold Incident CycleAdjacent at *
  omega

end GraffitiPC
