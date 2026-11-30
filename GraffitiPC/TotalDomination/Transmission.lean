import GraffitiPC.TotalDomination.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A charging proof of the transmission bound in WOW II 310. -/

namespace GraffitiPC

open SimpleGraph
open scoped BigOperators

/-- The sum of distances from one vertex. -/
noncomputable def transmission {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) : ℕ :=
  ∑ w, G.dist v w

namespace TotalDomination

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
/-- A parent chosen along a shortest path to the root decreases distance by one. -/
private theorem exists_shortest_parent (hG : G.Connected) (r : V) :
    ∃ p : V → V, ∀ v ≠ r, G.Adj v (p v) ∧ G.dist r (p v) + 1 = G.dist r v := by
  classical
  have step (v : V) : ∃ u, v ≠ r → G.Adj v u ∧ G.dist r u + 1 = G.dist r v := by
    by_cases hv : v = r
    · exact ⟨r, fun h => (h hv).elim⟩
    obtain ⟨w, hw⟩ := hG.exists_walk_length_eq_dist v r
    cases w with
    | nil => exact (hv rfl).elim
    | @cons _ u _ hadj q =>
      refine ⟨u, fun _ => ⟨hadj, ?_⟩⟩
      have h1 := dist_le q
      have h2 : G.dist v r ≤ G.dist v u + G.dist u r := hG.dist_triangle
      rw [dist_eq_one_iff_adj.mpr hadj] at h2
      rw [dist_comm (u := r) (v := u), dist_comm (u := r) (v := v)]
      simp only [Walk.length_cons] at hw
      omega
  choose p hp using step
  exact ⟨p, hp⟩

/-- A bound at every root. The term `(transmission + 2) / 3` represents the ceiling. -/
theorem totalDominationNumber_le_transmission (hG : G.Connected) (hn : 2 ≤ Fintype.card V)
    (r : V) : totalDominationNumber G ≤ 1 + (transmission G r + 2) / 3 := by
  classical
  let d := G.dist r
  obtain ⟨p, hp⟩ := exists_shortest_parent hG r
  let I : Finset V := Finset.univ.filter fun v => ∃ x ≠ r, p x = v
  have hI (v : V) : v ∈ I ↔ ∃ x ≠ r, p x = v := by simp [I]
  have hpI (v : V) (hv : v ≠ r) : p v ∈ I := (hI _).mpr ⟨v, hv, rfl⟩
  have hd0 (v : V) : d v = 0 ↔ v = r := by rw [hG.dist_eq_zero_iff, eq_comm]
  have hrI : r ∈ I := by
    obtain ⟨v, hv⟩ := exists_adj_of_connected hG hn r
    obtain ⟨_, h⟩ := hp v hv.ne.symm
    rw [dist_eq_one_iff_adj.mpr hv] at h
    have he : d (p v) = 0 := by change d (p v) + 1 = 1 at h; omega
    exact (hI r).mpr ⟨v, hv.ne.symm, (hd0 _).mp he⟩
  let A₁ := Finset.univ.filter fun v => v ∈ I ∧ d v = 1
  by_cases hA₁ : A₁.Nonempty
  · obtain ⟨u, hu⟩ := hA₁
    have hmu : u ∈ I ∧ d u = 1 := by simpa [A₁] using hu
    have hD : IsTotalDominating G I := by
      intro v
      by_cases hv : v = r
      · exact ⟨u, hmu.1, hv ▸ dist_eq_one_iff_adj.mp hmu.2⟩
      · exact ⟨p v, hpI v hv, (hp v hv).1⟩
    let A₂ := Finset.univ.filter fun v => v ∈ I ∧ d v = 2
    let B₂ := Finset.univ.filter fun v => d v = 2
    let Deep := Finset.univ.filter fun v => v ∈ I ∧ 3 ≤ d v
    let Bonus := Finset.univ.filter fun v => 3 ≤ d v ∧ v ∉ I
    have h₁ : A₁.card ≤ B₂.card := by
      refine (Finset.card_le_card (t := B₂.image p) ?_).trans Finset.card_image_le
      intro v hv
      have ha : v ∈ I ∧ d v = 1 := by simpa [A₁] using hv
      obtain ⟨x, hx, he⟩ := (hI _).mp ha.1
      have hd := (hp x hx).2
      change d (p x) + 1 = d x at hd
      rw [he, ha.2] at hd
      exact Finset.mem_image.mpr ⟨x, by simp [B₂, ← hd], he⟩
    have hdesc (x : V) :
        ∃ y, d x ≤ d y ∧ y ∉ I ∧ (p^[d y - d x]) y = x := by
      let height := Finset.univ.sup d
      have hheight (v : V) : d v ≤ height := Finset.le_sup (Finset.mem_univ v)
      induction hk : height - d x using Nat.strong_induction_on generalizing x with
      | h k ih =>
        by_cases hx : x ∈ I
        · obtain ⟨a, ha, hax⟩ := (hI x).mp hx
          have hstep := (hp a ha).2
          change d (p a) + 1 = d a at hstep
          rw [hax] at hstep
          have hbound := hheight a
          obtain ⟨y, hy, hyI, hya⟩ := ih _ (by omega) a rfl
          refine ⟨y, by omega, hyI, ?_⟩
          have he : d y - d x = (d y - d a) + 1 := by omega
          rw [he, Function.iterate_succ_apply', hya, hax]
        · exact ⟨x, le_rfl, hx, by simp⟩
    have h₂ : A₂.card ≤ Bonus.card := by
      let f := fun v => (p^[d v - 2]) v
      refine (Finset.card_le_card (t := Bonus.image f) ?_).trans Finset.card_image_le
      intro v hv
      have ha : v ∈ I ∧ d v = 2 := by simpa [A₂] using hv
      obtain ⟨x, hx, he⟩ := (hI _).mp ha.1
      have hd := (hp x hx).2
      change d (p x) + 1 = d x at hd
      rw [he, ha.2] at hd
      obtain ⟨y, hy, hyI, hyx⟩ := hdesc x
      refine Finset.mem_image.mpr ⟨y, by simp [Bonus, hyI, show 3 ≤ d y by omega], ?_⟩
      have hs : d y - 2 = (d y - d x) + 1 := by omega
      simp only [f, hs, Function.iterate_succ_apply', hyx, he]
    have hparts : I.card = 1 + A₁.card + A₂.card + Deep.card := by
      have hcount (v : V) :
          (if v ∈ I then 1 else 0 : ℕ) =
            (if v = r then 1 else 0) + (if v ∈ A₁ then 1 else 0) +
            (if v ∈ A₂ then 1 else 0) + (if v ∈ Deep then 1 else 0) := by
        by_cases he : v = r
        · subst v
          have h0 : d r = 0 := (hd0 r).mpr rfl
          simp [A₁, A₂, Deep, hrI, h0]
        · have h0 : d v ≠ 0 := (hd0 v).not.mpr he
          by_cases hv : v ∈ I
          · by_cases h1 : d v = 1 <;> by_cases h2 : d v = 2 <;> by_cases h3 : 3 ≤ d v
            all_goals simp [A₁, A₂, Deep, hv, h1, h2, h3, he] <;> omega
          · simp [A₁, A₂, Deep, hv, he]
      have hs := Finset.sum_congr (rfl : (Finset.univ : Finset V) = Finset.univ)
        (fun v _ => hcount v)
      simp only [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul,
        mul_one, mul_zero, add_zero] at hs
      have hroot : (Finset.univ.filter fun x : V => x = r) = {r} := by
        ext v
        simp
      rw [hroot, Finset.card_singleton] at hs
      simpa using hs
    have hcharge : A₁.card + 2 * B₂.card + 3 * Deep.card + 3 * Bonus.card ≤ transmission G r := by
      let charge : V → ℕ := fun v =>
        (if v ∈ A₁ then 1 else 0) + (if v ∈ B₂ then 2 else 0) +
          (if v ∈ Deep then 3 else 0) + (if v ∈ Bonus then 3 else 0)
      have hlocal (v : V) : charge v ≤ d v := by
        dsimp [charge]
        by_cases hv : v ∈ I
        all_goals by_cases h1 : d v = 1 <;> by_cases h2 : d v = 2 <;> by_cases hdeep : 3 ≤ d v
        all_goals simp [A₁, B₂, Deep, Bonus, hv, h1, h2, hdeep]
      have hs : (∑ v, charge v) ≤ (∑ v, d v) :=
        Finset.sum_le_sum fun v _ => hlocal v
      simpa [charge, Finset.sum_add_distrib, Finset.sum_ite, Nat.mul_comm, transmission, d] using hs
    have hg := totalDominationNumber_le_card hD
    omega
  · have huni (v : V) (hv : v ≠ r) : G.Adj r v := by
      have hp' := (hp v hv).2
      change d (p v) + 1 = d v at hp'
      have hi : d (p v) = 0 := by
        apply Classical.byContradiction
        intro hne
        -- A vertex of distance at least two has an ancestor at distance two.
        have hanc (x : V) (hx : 2 ≤ d x) : ∃ y, d y = 2 := by
          induction ht : d x using Nat.strong_induction_on generalizing x with
          | h k ih =>
            by_cases he : d x = 2
            · exact ⟨x, he⟩
            · have hxne : x ≠ r := fun hh => by have := (hd0 _).mpr hh; omega
              have hdx := (hp x hxne).2
              change d (p x) + 1 = d x at hdx
              exact ih (d (p x)) (by omega) (p x) (by omega) rfl
        have hlarge : 2 ≤ d v := by omega
        obtain ⟨y, hy⟩ := hanc v hlarge
        have hyne : y ≠ r := fun he => by have := (hd0 _).mpr he; omega
        have hy' := (hp y hyne).2
        change d (p y) + 1 = d y at hy'
        exact hA₁ ⟨p y, by simp [A₁, hpI y hyne, show d (p y) = 1 by omega]⟩
      exact dist_eq_one_iff_adj.mp (by change d v = 1; omega)
    obtain ⟨a, ha⟩ := exists_adj_of_connected hG hn r
    have hpair : IsTotalDominating G {r, a} := by
      intro v
      by_cases hv : v = r
      · exact ⟨a, by simp, hv ▸ ha⟩
      · exact ⟨r, by simp, (huni v hv).symm⟩
    have hg := totalDominationNumber_le_card hpair
    rw [Finset.card_pair ha.ne] at hg
    have hs : 1 ≤ transmission G r := by
      unfold transmission
      have h := Finset.single_le_sum (f := fun x => G.dist r x)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
      dsimp only at h
      rwa [dist_eq_one_iff_adj.mpr ha] at h
    omega

end TotalDomination

/-- WOW II 310. Minimizing the bound over all roots gives its catalogue form. -/
theorem graffiti_pc_310 {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hn : 2 ≤ Fintype.card V) :
    totalDominationNumber G ≤ 1 +
      (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr hG.nonempty) (transmission G) + 2) / 3 := by
  obtain ⟨r, _, hr⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty_iff.mpr hG.nonempty)
    (transmission G)
  rw [hr]
  exact TotalDomination.totalDominationNumber_le_transmission hG hn r

end GraffitiPC
