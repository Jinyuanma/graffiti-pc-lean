import GraffitiPC.Proof235.DominatingEdge
import Mathlib.Tactic.IntervalCases

/-! The total domination inequality of Graffiti.pc Conjecture 235. -/

namespace GraffitiPC

open Classical SimpleGraph

/-- The bipartite correction is one for a graph admitting a proper
two-colouring and zero otherwise. -/
noncomputable def bipartiteIndicator {V : Type*} (G : SimpleGraph V) : ℕ :=
  if G.Colorable 2 then 1 else 0

private theorem conjecture235_arithmetic {e k : ℕ}
    (hbound : 3 * e + 1 ≤ 4 * k) (hmin : 2 ≤ k)
    (h₂ : e = 2 → 3 ≤ k) (h₅ : e = 5 → 5 ≤ k) :
    2 * e + 3 ≤ 3 * k := by
  by_cases hlarge : 9 ≤ e
  · omega
  have hsmall : e ≤ 8 := by omega
  interval_cases e <;> omega

/-- Graffiti.pc Conjecture 235. In a finite simple connected graph of
order at least two, the total domination number is at least two thirds of the
eccentricity of the periphery, plus one if the graph is bipartite. -/
theorem graffiti_pc_235 {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.Connected)
    (hn : 2 ≤ Fintype.card V) :
    (2 : ℚ) / 3 * (peripheryEccentricity G : ℚ) + (bipartiteIndicator G : ℚ) ≤
      (totalDominationNumber G : ℚ) := by
  letI := hG.nonempty
  obtain ⟨D, hD, hmin⟩ := exists_minimum_totalDominating hG hn
  have hbound := Proof235.periphery_bound hG hD
  have hcard := Proof235.totalDominating_card_ge_two hD
  have hscaled : 2 * peripheryEccentricity G + 3 * bipartiteIndicator G ≤ 3 * D.card := by
    by_cases hb : G.Colorable 2
    · rw [bipartiteIndicator, if_pos hb]
      apply conjecture235_arithmetic hbound hcard
      · intro he
        by_contra! hlt
        have htwo : D.card = 2 := by omega
        have hle := Proof235.periphery_le_one_of_totalDominating_pair hG hb hD htwo
        omega
      · intro he
        exact Proof235.totalDominating_card_ge_five_of_peripheryEccentricity hG hD (by omega)
    · rw [bipartiteIndicator, if_neg hb]
      omega
  rw [← hmin]
  have hrat :
      2 * (peripheryEccentricity G : ℚ) + 3 * (bipartiteIndicator G : ℚ) ≤
        3 * (D.card : ℚ) := by exact_mod_cast hscaled
  linarith

end GraffitiPC
