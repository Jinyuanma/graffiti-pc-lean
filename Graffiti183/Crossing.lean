import Lean.Elab.Tactic.Omega

/-! The odd-hole proof uses an ordered pair of positions to specify an attachment.
The crossing closure of any realized long pair contains every long pair. -/

namespace Graffiti183

/-- The two cyclic arcs between the ordered positions have at least three edges. -/
def LongPair (n a b : Nat) : Prop :=
  a + 3 ≤ b ∧ b + 3 ≤ n + a ∧ b < n

/-- The endpoints of the two ordered pairs alternate. -/
def Crosses (a b p q : Nat) : Prop :=
  (a < p ∧ p < b ∧ b < q) ∨ (p < a ∧ a < q ∧ q < b)

private theorem realize_same_span {n d : Nat} (R : Nat → Nat → Prop)
    (close : ∀ ⦃a b p q⦄, LongPair n a b → LongPair n p q →
      Crosses a b p q → R a b → R p q)
    (hd : 3 ≤ d) (hdn : d + 3 ≤ n) :
    ∀ a, a + d < n → (R a (a + d) ↔ R 0 d) := by
  intro a
  induction a with
  | zero => simp
  | succ a ih =>
    intro ha
    have h₁ : LongPair n a (a + d) := by
      unfold LongPair
      omega
    have h₂ : LongPair n (a + 1) (a + 1 + d) := by
      unfold LongPair
      omega
    have cross₁ : Crosses a (a + d) (a + 1) (a + 1 + d) :=
      Or.inl ⟨by omega, by omega, by omega⟩
    have cross₂ : Crosses (a + 1) (a + 1 + d) a (a + d) :=
      Or.inr ⟨by omega, by omega, by omega⟩
    have step : R a (a + d) ↔ R (a + 1) (a + 1 + d) :=
      ⟨close h₁ h₂ cross₁, close h₂ h₁ cross₂⟩
    exact step.symm.trans (ih (by omega))

private theorem realize_next_span {n d : Nat} (R : Nat → Nat → Prop)
    (close : ∀ ⦃a b p q⦄, LongPair n a b → LongPair n p q →
      Crosses a b p q → R a b → R p q)
    (hd : 3 ≤ d) (hdn : d + 4 ≤ n) :
    R 0 d ↔ R 0 (d + 1) := by
  have h₁ : LongPair n 0 d := by
    unfold LongPair
    omega
  have h₂ : LongPair n 1 (d + 2) := by
    unfold LongPair
    omega
  have cross₁ : Crosses 0 d 1 (d + 2) := Or.inl ⟨by omega, by omega, by omega⟩
  have cross₂ : Crosses 1 (d + 2) 0 d := Or.inr ⟨by omega, by omega, by omega⟩
  have step : R 0 d ↔ R 1 (d + 2) :=
    ⟨close h₁ h₂ cross₁, close h₂ h₁ cross₂⟩
  have he : 1 + (d + 1) = d + 2 := by omega
  have same := realize_same_span R close (d := d + 1) (by omega) (by omega) 1 (by omega)
  exact step.trans (he ▸ same)

private theorem realize_span_of_three {n d : Nat} (R : Nat → Nat → Prop)
    (close : ∀ ⦃a b p q⦄, LongPair n a b → LongPair n p q →
      Crosses a b p q → R a b → R p q) (hd : 3 ≤ d) (hdn : d + 3 ≤ n) :
    R 0 d ↔ R 0 3 := by
  have aux : ∀ k, 3 + k + 3 ≤ n → (R 0 (3 + k) ↔ R 0 3) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      have step := realize_next_span R close (d := 3 + k) (by omega) (by omega)
      exact step.symm.trans (ih (by omega))
  have he : 3 + (d - 3) = d := by omega
  simpa only [he] using aux (d - 3) (by omega)

/-- A nonempty collection of long pairs closed under crossings contains all long pairs. -/
theorem allLongPairsOfCrossingClosure {n : Nat} (R : Nat → Nat → Prop)
    (close : ∀ ⦃a b p q⦄, LongPair n a b → LongPair n p q →
      Crosses a b p q → R a b → R p q)
    {a b : Nat} (hab : LongPair n a b) (hr : R a b) :
    ∀ ⦃p q⦄, LongPair n p q → R p q := by
  have row : ∀ ⦃u v⦄, LongPair n u v → (R u v ↔ R 0 3) := by
    intro u v huv
    unfold LongPair at huv
    have he : u + (v - u) = v := by omega
    have hrow := realize_same_span R close (d := v - u) (by omega) (by omega) u (by omega)
    exact (he ▸ hrow).trans (realize_span_of_three R close (by omega) (by omega))
  intro p q hpq
  exact (row hpq).mpr ((row hab).mp hr)

end Graffiti183
