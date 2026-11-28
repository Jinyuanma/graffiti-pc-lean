import GraffitiPC.Proof183.Paths

/-!
# Neighbourhoods on a long hole (index arithmetic)

Let `N` be the set of positions on a cycle of length `n ≥ 7` seen by a vertex
outside the hole.  Claw-freeness gives:

* every position in `N` has a cyclic neighbour in `N`;
* `N` has no three pairwise non-adjacent positions;

and the absence of an induced path on `n` vertices excludes `N` being a single
pair of consecutive positions.  Then `N` is the set of cycle edges touching some
pair of positions `{a, b}` (three consecutive, four consecutive, or two
separated pairs of consecutive positions).
-/

namespace GraffitiPC

theorem exists_succ {n i : ℕ} (hi : i < n) : ∃ s < n, i + 1 = s ∨ (s = 0 ∧ i + 1 = n) := by
  by_cases h : i + 1 < n
  · exact ⟨i + 1, h, Or.inl rfl⟩
  · exact ⟨0, by omega, Or.inr ⟨rfl, by omega⟩⟩

set_option maxHeartbeats 1000000 in
theorem classify {n : ℕ} (hn : 7 ≤ n) (N : ℕ → Prop)
    (h1 : ∀ i < n, N i → ∃ k < n, CycleAdjacent n i k ∧ N k)
    (h2 : ∀ i j k, i < n → j < n → k < n → N i → N j → N k → i ≠ j → i ≠ k → j ≠ k →
      ¬ CycleAdjacent n i j → ¬ CycleAdjacent n i k → ¬ CycleAdjacent n j k → False)
    (h3 : ∀ j k, j < n → k < n → CycleAdjacent n j k → ¬ ∀ i < n, (N i ↔ i = j ∨ i = k))
    (hne : ∃ i < n, N i) :
    ∃ a b, a < b ∧ b < n ∧ ∀ i < n, (N i ↔ Touches n a b i) := by
  -- a position of `N` whose predecessor is not in `N`
  have hstart : ∃ j pj, j < n ∧ pj < n ∧ (pj + 1 = j ∨ (j = 0 ∧ pj + 1 = n)) ∧
      N j ∧ ¬ N pj := by
    by_contra hc
    push_neg at hc
    obtain ⟨i₀, hi₀, hN₀⟩ := hne
    have down : ∀ m, m ≤ i₀ → N (i₀ - m) := by
      intro m
      induction m with
      | zero => intro _; simpa using hN₀
      | succ m ih =>
        intro hm
        exact hc (i₀ - m) (i₀ - (m + 1)) (by omega) (by omega) (Or.inl (by omega))
          (ih (by omega))
    have hz : N 0 := by simpa using down i₀ le_rfl
    have hlast : N (n - 1) := hc 0 (n - 1) (by omega) (by omega) (Or.inr ⟨rfl, by omega⟩) hz
    have down' : ∀ m, m < n → N (n - 1 - m) := by
      intro m
      induction m with
      | zero => intro _; simpa using hlast
      | succ m ih =>
        intro hm
        exact hc (n - 1 - m) (n - 1 - (m + 1)) (by omega) (by omega) (Or.inl (by omega))
          (ih (by omega))
    have h2' := down' (n - 3) (by omega)
    have h4' := down' (n - 5) (by omega)
    rw [show n - 1 - (n - 3) = 2 by omega] at h2'
    rw [show n - 1 - (n - 5) = 4 by omega] at h4'
    exact h2 0 2 4 (by omega) (by omega) (by omega) hz h2' h4' (by omega) (by omega) (by omega)
      (by unfold CycleAdjacent; omega) (by unfold CycleAdjacent; omega)
      (by unfold CycleAdjacent; omega)
  obtain ⟨j, pj, hj, hpj, hpjrel, hNj, hNpj⟩ := hstart
  obtain ⟨s1, hs1, hs1rel⟩ := exists_succ hj
  obtain ⟨s2, hs2, hs2rel⟩ := exists_succ hs1
  obtain ⟨s3, hs3, hs3rel⟩ := exists_succ hs2
  have hNs1 : N s1 := by
    obtain ⟨k, hk, hadj, hNk⟩ := h1 j hj hNj
    have : k = pj ∨ k = s1 := by unfold CycleAdjacent at hadj; omega
    rcases this with rfl | rfl
    · exact absurd hNk hNpj
    · exact hNk
  -- sorting an unordered pair of distinct positions
  have sorted : ∀ p q, p < n → q < n → p ≠ q → (∀ i < n, (N i ↔ Touches n p q i)) →
      ∃ a b, a < b ∧ b < n ∧ ∀ i < n, (N i ↔ Touches n a b i) := by
    intro p q hp hq hpq h
    by_cases hlt : p < q
    · exact ⟨p, q, hlt, hq, h⟩
    · refine ⟨q, p, by omega, hp, fun i hi => (h i hi).trans ?_⟩
      unfold Touches; exact Or.comm
  by_cases hNs2 : N s2
  · by_cases hNs3 : N s3
    · -- four consecutive positions: the pair `{s1, s3}`
      apply sorted s1 s3 hs1 hs3 (by omega)
      intro i hi
      constructor
      · intro hNi
        by_contra hT
        unfold Touches Incident at hT
        have hip : i ≠ pj := fun h => hNpj (h ▸ hNi)
        exact h2 j s2 i hj hs2 hi hNj hNs2 hNi (by omega) (by omega) (by omega)
          (by unfold CycleAdjacent; omega) (by unfold CycleAdjacent; omega)
          (by unfold CycleAdjacent; omega)
      · intro hT
        unfold Touches Incident at hT
        have : i = j ∨ i = s1 ∨ i = s2 ∨ i = s3 := by omega
        rcases this with h | h | h | h <;> rw [h] <;> assumption
    · -- three consecutive positions: the pair `{s1, s2}`
      apply sorted s1 s2 hs1 hs2 (by omega)
      intro i hi
      constructor
      · intro hNi
        by_contra hT
        unfold Touches Incident at hT
        have hip : i ≠ pj := fun h => hNpj (h ▸ hNi)
        have hi3 : i ≠ s3 := fun h => hNs3 (h ▸ hNi)
        exact h2 j s2 i hj hs2 hi hNj hNs2 hNi (by omega) (by omega) (by omega)
          (by unfold CycleAdjacent; omega) (by unfold CycleAdjacent; omega)
          (by unfold CycleAdjacent; omega)
      · intro hT
        unfold Touches Incident at hT
        have : i = j ∨ i = s1 ∨ i = s2 := by omega
        rcases this with h | h | h <;> rw [h] <;> assumption
  · -- a second pair of consecutive positions
    have hpair : ¬ ∀ i < n, (N i ↔ i = j ∨ i = s1) :=
      h3 j s1 hj hs1 (by unfold CycleAdjacent; omega)
    push_neg at hpair
    obtain ⟨i, hi, hiff⟩ := hpair
    have hNi : N i ∧ i ≠ j ∧ i ≠ s1 := by
      rcases hiff with ⟨hNi, hne⟩ | ⟨hn', heq⟩
      · exact ⟨hNi, hne.1, hne.2⟩
      · rcases heq with rfl | rfl
        · exact absurd hNj hn'
        · exact absurd hNs1 hn'
    obtain ⟨hNi, hij, his1⟩ := hNi
    have hipj : i ≠ pj := fun h => hNpj (h ▸ hNi)
    have his2 : i ≠ s2 := fun h => hNs2 (h ▸ hNi)
    obtain ⟨k', hk', hadj', hNk'⟩ := h1 i hi hNi
    -- the pair is `{K, K1}` with `K1` the successor of `K`
    obtain ⟨K, K1, hK, hK1, hKrel, hNK, hNK1, hKi⟩ : ∃ K K1, K < n ∧ K1 < n ∧
        (K + 1 = K1 ∨ (K1 = 0 ∧ K + 1 = n)) ∧ N K ∧ N K1 ∧ (K = i ∨ K1 = i) := by
      unfold CycleAdjacent at hadj'
      rcases hadj' with h | h | h | h
      · exact ⟨i, k', hi, hk', Or.inl h, hNi, hNk', Or.inl rfl⟩
      · exact ⟨k', i, hk', hi, Or.inl h, hNk', hNi, Or.inr rfl⟩
      · exact ⟨k', i, hk', hi, Or.inr h, hNk', hNi, Or.inr rfl⟩
      · exact ⟨i, k', hi, hk', Or.inr ⟨h.1, h.2⟩, hNi, hNk', Or.inl rfl⟩
    have hKpj : K ≠ pj := fun h => hNpj (h ▸ hNK)
    have hK1pj : K1 ≠ pj := fun h => hNpj (h ▸ hNK1)
    have hKs2 : K ≠ s2 := fun h => hNs2 (h ▸ hNK)
    have hK1s2 : K1 ≠ s2 := fun h => hNs2 (h ▸ hNK1)
    have hKj : K ≠ j ∧ K ≠ s1 ∧ K1 ≠ j ∧ K1 ≠ s1 := by omega
    obtain ⟨hKj, hKs1, hK1j, hK1s1⟩ := hKj
    clear hKi hiff hadj' hNk' hk' k' hs3rel hs3 s3 hNi his1 hij hipj his2 hi i
    apply sorted s1 K1 hs1 hK1 (by omega)
    intro t ht
    constructor
    · intro hNt
      by_contra hT
      unfold Touches Incident at hT
      have htne : t ≠ j ∧ t ≠ s1 ∧ t ≠ K ∧ t ≠ K1 := by omega
      obtain ⟨htj, hts1, htK, htK1⟩ := htne
      clear hT
      have htpj : t ≠ pj := fun h => hNpj (h ▸ hNt)
      have hts2 : t ≠ s2 := fun h => hNs2 (h ▸ hNt)
      by_cases hadj : CycleAdjacent n t K
      · -- `t` precedes `K`
        exact h2 s1 K1 t hs1 hK1 ht hNs1 hNK1 hNt (by omega) (by omega)
          (by unfold CycleAdjacent at hadj; omega) (by unfold CycleAdjacent; omega)
          (by unfold CycleAdjacent; omega)
          (by unfold CycleAdjacent at hadj ⊢; omega)
      · exact h2 j K t hj hK ht hNj hNK hNt (by omega) (by omega) (by omega)
          (by unfold CycleAdjacent; omega) (by unfold CycleAdjacent; omega)
          (by intro h; exact hadj (by unfold CycleAdjacent at h ⊢; omega))
    · intro hT
      unfold Touches Incident at hT
      have : t = j ∨ t = s1 ∨ t = K ∨ t = K1 := by omega
      rcases this with h | h | h | h <;> rw [h] <;> assumption

end GraffitiPC
