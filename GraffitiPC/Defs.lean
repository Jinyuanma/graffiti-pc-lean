import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Rat.Cast.Order

/-!
# The invariants in Graffiti.pc Conjectures 183–185

Everything a reader needs to check the *statements* of the three conjectures is in
this file.  The graph `G` is a `SimpleGraph` on a finite vertex type `V`.

* `square G` is the square `G²`: distinct vertices are adjacent when they are
  joined by a path of length one or two in `G`.
* `leafCount T` is the number of vertices of degree one in `T`.
* `maxLeaf G` is `L_s(G)`, the maximum of `leafCount T` over all spanning trees
  `T ≤ G` (a spanning tree is a subgraph on the same vertex type that is a tree).
* `InducesBipartite G S` says that the subgraph induced by the vertex set `S`
  admits a proper two-colouring.
* `bipNum G` is `b(G)`, the largest order of such a set.
* `averageDistance G` averages the distances over ordered pairs of distinct vertices.
* `peripheryAverageDistance G` restricts the first endpoint to the graph periphery,
  the vertices of maximum eccentricity.
* `averageDistanceWithSelf G` and `peripheryAverageDistanceWithSelf G` are the same
  averages with each vertex also paired with itself.

In both averages, the diagonal contributes zero to the numerator and is excluded
from the denominator.  The variants `averageDistanceWithSelf` and
`peripheryAverageDistanceWithSelf` instead keep the diagonal in the denominator,
so each vertex is also paired with itself at distance zero.

Maximum degree (`SimpleGraph.maxDegree`) and radius (`SimpleGraph.radius`,
valued in `ℕ∞`) are taken from Mathlib.
-/

open scoped BigOperators

namespace GraffitiPC

open Classical

variable {V : Type*}

/-- The square of a graph: distinct vertices at distance one or two are adjacent. -/
def square (G : SimpleGraph V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (G.Adj u v ∨ ∃ w, G.Adj u w ∧ G.Adj w v)
  symm := by
    rintro u v ⟨hne, h | ⟨w, hu, hv⟩⟩
    · exact ⟨hne.symm, Or.inl h.symm⟩
    · exact ⟨hne.symm, Or.inr ⟨w, hv.symm, hu.symm⟩⟩
  loopless := fun _ h => h.1 rfl

variable [Fintype V]

/-- The number of leaves (vertices with exactly one neighbour) of a graph. -/
noncomputable def leafCount (T : SimpleGraph V) : ℕ :=
  (Finset.univ.filter fun v => ∃! w, T.Adj v w).card

/-- `L_s(G)`: the maximum number of leaves of a spanning tree of `G`. -/
noncomputable def maxLeaf (G : SimpleGraph V) : ℕ :=
  (Finset.univ.filter fun T : SimpleGraph V => T ≤ G ∧ T.IsTree).sup leafCount

/-- The set `S` induces a bipartite subgraph of `G`. -/
def InducesBipartite (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∃ f : V → Bool, ∀ u ∈ S, ∀ w ∈ S, G.Adj u w → f u ≠ f w

/-- `b(G)`: the maximum order of an induced bipartite subgraph of `G`. -/
noncomputable def bipNum (G : SimpleGraph V) : ℕ :=
  (Finset.univ.filter (InducesBipartite G)).sup Finset.card

variable {W : Type*} [Fintype W]

/-- The average distance over all ordered pairs of distinct vertices. -/
noncomputable def averageDistance (G : SimpleGraph W) : ℚ :=
  ((∑ u : W, ∑ v : W, G.dist u v : ℕ) : ℚ) /
    (Fintype.card W * (Fintype.card W - 1) : ℕ)

/-- The vertices of maximum eccentricity. -/
noncomputable def periphery (G : SimpleGraph W) : Finset W := by
  classical
  exact Finset.univ.filter fun u => G.eccent u = G.ediam

/-- The average distance over ordered distinct pairs whose first vertex is peripheral. -/
noncomputable def peripheryAverageDistance (G : SimpleGraph W) : ℚ :=
  ((∑ u ∈ periphery G, ∑ v : W, G.dist u v : ℕ) : ℚ) /
    ((periphery G).card * (Fintype.card W - 1) : ℕ)

/-- The average distance over all ordered pairs, including each vertex paired with itself. -/
noncomputable def averageDistanceWithSelf (G : SimpleGraph W) : ℚ :=
  ((∑ u : W, ∑ v : W, G.dist u v : ℕ) : ℚ) / (Fintype.card W * Fintype.card W : ℕ)

/-- The average distance over ordered pairs whose first vertex is peripheral,
including each peripheral vertex paired with itself. -/
noncomputable def peripheryAverageDistanceWithSelf (G : SimpleGraph W) : ℚ :=
  ((∑ u ∈ periphery G, ∑ v : W, G.dist u v : ℕ) : ℚ) /
    ((periphery G).card * Fintype.card W : ℕ)

end GraffitiPC
