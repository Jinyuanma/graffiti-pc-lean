import GraffitiPC.Proof235.TotalDomination
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Matching

/-! Shared graph invariants and certificates for the total domination examples. -/

namespace GraffitiPC

open SimpleGraph
open scoped BigOperators

variable {V : Type*} {G : SimpleGraph V}

theorem totalDominationNumber_le_card [Fintype V] {D : Finset V}
    (hD : IsTotalDominating G D) : totalDominationNumber G ≤ D.card :=
  Nat.sInf_le ⟨D, hD, rfl⟩

/-- Maximum number of edges in a matching. A matching on its used vertices has
exactly half as many edges as vertices. -/
noncomputable def matchingNumber [Fintype V] (G : SimpleGraph V) : ℕ :=
  sSup {k | ∃ M : G.Subgraph, M.IsMatching ∧ Nat.card M.verts / 2 = k}

theorem matchingNumber_le_half [Fintype V] (G : SimpleGraph V) :
    matchingNumber G ≤ Fintype.card V / 2 := by
  apply csSup_le
  · exact ⟨0, ⊥, (by simp [SimpleGraph.Subgraph.IsMatching]), by simp⟩
  rintro k ⟨M, _, rfl⟩
  exact Nat.div_le_div_right (by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)

/-- A list of vertex-disjoint paths covering all vertices. Singletons are allowed. -/
def IsPathCover (G : SimpleGraph V) (ps : List (List V)) : Prop :=
  (∀ p ∈ ps, p ≠ [] ∧ List.Chain' G.Adj p) ∧ ps.flatten.Nodup ∧ ∀ v, v ∈ ps.flatten

/-- Minimum size of a vertex-disjoint path cover. -/
noncomputable def pathCoverNumber [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ ps, IsPathCover G ps ∧ ps.length = k}

/-- Local independence in the open neighborhood of a vertex. -/
noncomputable def localIndependence [Fintype V] (G : SimpleGraph V) (v : V) : ℕ := by
  classical
  exact (Finset.univ : Finset (Finset V)).sup fun S =>
    if G.IsIndepSet (↑S : Set V) ∧ ∀ w ∈ S, G.Adj v w then S.card else 0

theorem card_le_localIndependence [Fintype V] {S : Finset V} {v : V}
    (hS : G.IsIndepSet (↑S : Set V)) (hN : ∀ w ∈ S, G.Adj v w) :
    S.card ≤ localIndependence G v := by
  classical
  unfold localIndependence
  have h := Finset.le_sup (f := fun A : Finset V =>
    if G.IsIndepSet (↑A : Set V) ∧ ∀ w ∈ A, G.Adj v w then A.card else 0)
    (Finset.mem_univ S)
  dsimp only at h
  rwa [if_pos ⟨hS, hN⟩] at h

/-- Number of vertices attaining the smallest local independence value. -/
noncomputable def minimumLocalIndependenceFrequency [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact (Finset.univ.filter fun v => ∀ w, localIndependence G v ≤ localIndependence G w).card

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

theorem mem_isolatedSupports [Fintype V] [DecidableRel G.Adj] {v : V} :
    v ∈ isolatedSupports G ↔ v ∈ supports G ∧ ∀ w ∈ supports G, ¬G.Adj v w := by
  simp only [isolatedSupports, Finset.mem_filter]

namespace TotalDomination

/-- Construct a simple graph from either orientation of a decidable edge relation. -/
def labelledGraph {n : ℕ} (edge : Fin n → Fin n → Bool) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ (edge u v || edge v u) = true
  symm := fun _ _ h => ⟨h.1.symm, by simpa [Bool.or_comm] using h.2⟩
  loopless := fun _ h => h.1 rfl

instance {n : ℕ} (edge : Fin n → Fin n → Bool) :
    DecidableRel (labelledGraph edge).Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

instance [DecidableRel G.Adj] (D : Finset V) [Fintype V] :
    Decidable (IsTotalDominating G D) :=
  inferInstanceAs (Decidable (∀ x, ∃ y ∈ D, G.Adj x y))

theorem connected_of_parent {r : V} (depth : V → ℕ)
    (h : ∀ v ≠ r, ∃ u, G.Adj v u ∧ depth u < depth v) : G.Connected := by
  have reach (v : V) : G.Reachable v r := by
    induction hv : depth v using Nat.strong_induction_on generalizing v with
    | h k ih =>
      by_cases he : v = r
      · subst v
        exact SimpleGraph.Reachable.rfl
      · obtain ⟨u, hadj, hlt⟩ := h v he
        exact hadj.reachable.trans (ih (depth u) (hv ▸ hlt) u rfl)
  exact { preconnected := fun u v => (reach u).trans (reach v).symm, nonempty := ⟨r⟩ }

theorem totalDominating_card_of_blocks [DecidableEq V] [Fintype V]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (blocks : ι → Finset V) (k : ι → ℕ)
    (hdis : Pairwise fun i j => Disjoint (blocks i) (blocks j))
    (hlocal : ∀ D, IsTotalDominating G D → ∀ i, k i ≤ (D ∩ blocks i).card)
    (hG : G.Connected) (hn : 2 ≤ Fintype.card V) :
    (∑ i, k i) ≤ totalDominationNumber G := by
  obtain ⟨D, hD, hcard⟩ := exists_minimum_totalDominating hG hn
  rw [← hcard]
  calc
    (∑ i, k i) ≤ ∑ i, (D ∩ blocks i).card :=
      Finset.sum_le_sum fun i _ => hlocal D hD i
    _ = (Finset.univ.biUnion fun i => D ∩ blocks i).card := by
      rw [Finset.card_biUnion]
      intro i _ j _ hij
      exact (hdis hij).mono (Finset.inter_subset_right ..) (Finset.inter_subset_right ..)
    _ ≤ D.card := Finset.card_le_card (by
      intro v hv
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hv
      exact (Finset.mem_inter.mp hi).1)

/-- The pendant two-edge paths of a 2-corona force two dominators per vertex. -/
theorem twoCorona_lower [DecidableEq V] [Fintype V] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (base middle leaf : ι → V)
    (hdis : Pairwise fun i j => Disjoint ({base i, middle i, leaf i} : Finset V)
      {base j, middle j, leaf j})
    (hl : ∀ i v, G.Adj (leaf i) v → v = middle i)
    (hm : ∀ i v, G.Adj (middle i) v → v = base i ∨ v = leaf i)
    (hG : G.Connected) (hn : 2 ≤ Fintype.card V) :
    2 * Fintype.card ι ≤ totalDominationNumber G := by
  have h := totalDominating_card_of_blocks (fun i => {base i, middle i, leaf i})
    (fun _ => 2) hdis ?_ hG hn
  · simpa [Nat.mul_comm] using h
  intro D hD i
  obtain ⟨x, hx, hadj⟩ := hD (leaf i)
  obtain ⟨y, hy, hmy⟩ := hD (middle i)
  have hx' : middle i ∈ D := hl i x hadj ▸ hx
  rw [← Finset.card_pair hmy.ne]
  apply Finset.card_le_card
  have hy' : y ∈ ({base i, middle i, leaf i} : Finset V) := by
    rcases hm i y hmy with h | h <;> simp [h]
  rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
  exact ⟨Finset.mem_inter.mpr ⟨hx', by simp⟩, Finset.mem_inter.mpr ⟨hy, hy'⟩⟩

end TotalDomination
end GraffitiPC
