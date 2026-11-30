import GraffitiPC.Proof235.TotalDomination

/-! Finite vertex sets and the basic upper bound used in the total domination proofs. -/

namespace GraffitiPC

open SimpleGraph
open scoped BigOperators

variable {V : Type*} {G : SimpleGraph V}

theorem totalDominationNumber_le_card [Fintype V] {D : Finset V}
    (hD : IsTotalDominating G D) : totalDominationNumber G ≤ D.card :=
  Nat.sInf_le ⟨D, hD, rfl⟩

/-- Vertices of degree one. -/
def leaves {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Finset V :=
  Finset.univ.filter fun v => G.degree v = 1

/-- Vertices with at least one leaf neighbor. -/
def supports {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Finset V :=
  Finset.univ.filter fun v => ∃ w ∈ leaves G, G.Adj v w

/-- Vertices isolated in the graph induced by the support vertices. -/
def isolatedSupports {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Finset V :=
  (supports G).filter fun v => ∀ w ∈ supports G, ¬G.Adj v w

/-- Vertices of degree two. -/
def degreeTwoVertices [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  Finset.univ.filter fun v => G.degree v = 2

theorem isolatedSupports_subset_supports [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : isolatedSupports G ⊆ supports G := by
  intro v hv
  simp only [isolatedSupports, Finset.mem_filter] at hv
  exact hv.1

end GraffitiPC
