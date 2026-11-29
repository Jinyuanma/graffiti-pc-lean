import GraffitiPC.Proof258To260.LeafBounds
import GraffitiPC.SquareMetric
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-! Graffiti.pc Conjecture 258 on the number of vertices at even distance. -/

namespace GraffitiPC

open Classical SimpleGraph
open scoped BigOperators

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Vertices whose distance from `x` is even, including `x` itself. -/
noncomputable def evenDistanceVertices (G : SimpleGraph V) (x : V) : Finset V :=
  Finset.univ.filter fun y => G.dist x y % 2 = 0

/-- The largest cardinality of an even-distance set. -/
noncomputable def maxEvenDistanceCount (G : SimpleGraph V) : ℕ :=
  Finset.univ.sup fun x => (evenDistanceVertices G x).card

namespace Proof258To260

omit [Fintype V] in
private theorem exists_connected_parity_subgraph (hG : G.Connected) (x : V) :
    ∃ H ≤ G, H.Connected ∧
      (∀ {u v}, H.Adj u v → G.dist x u % 2 ≠ G.dist x v % 2) := by
  let H : SimpleGraph V :=
    { Adj := fun u v => G.Adj u v ∧ G.dist x u % 2 ≠ G.dist x v % 2
      symm := fun _ _ h => ⟨h.1.symm, h.2.symm⟩
      loopless := fun v h => G.loopless v h.1 }
  have hreach (y : V) : H.Reachable x y := by
    obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist x y
    have hprefix (i : ℕ) (hi : i ≤ p.length) : H.Reachable x (p.getVert i) := by
      induction i with
      | zero => rw [p.getVert_zero]
      | succ i ih =>
        have hfirst := (geodesic_vertex_dist hG p hp (i := i) (by omega)).1
        have hsecond := (geodesic_vertex_dist hG p hp (i := i + 1) hi).1
        have hadj : H.Adj (p.getVert i) (p.getVert (i + 1)) := by
          refine ⟨p.adj_getVert_succ (by omega), ?_⟩
          rw [hfirst, hsecond]
          omega
        exact (ih (by omega)).trans hadj.reachable
    simpa only [p.getVert_length] using hprefix p.length le_rfl
  have hHC : H.Connected :=
    { preconnected := fun u v => (hreach u).symm.trans (hreach v), nonempty := ⟨x⟩ }
  exact ⟨H, fun _ _ h => h.1, hHC, fun h => h.2⟩

private theorem evenDistanceCount_le (hG : G.Connected)
    (hn : 2 ≤ Fintype.card V) (x : V) :
    2 * (evenDistanceVertices G x).card + 1 ≤ Fintype.card V + maxLeaf G := by
  classical
  let E := evenDistanceVertices G x
  let O := Eᶜ
  obtain ⟨H, hHG, hHC, hparity⟩ := exists_connected_parity_subgraph hG x
  obtain ⟨T, hTH, hT⟩ := hHC.exists_isTree_le
  have hmem (v : V) : v ∈ E ↔ G.dist x v % 2 = 0 := by simp [E, evenDistanceVertices]
  have hparts : T.IsBipartiteWith (O : Set V) (E : Set V) := by
    refine ⟨?_, ?_⟩
    · exact Set.disjoint_left.mpr fun v hvO hvE => (Finset.mem_compl.mp hvO) hvE
    · intro u v huv
      have hp := hparity (hTH huv)
      by_cases hu : u ∈ E
      · have hv : v ∉ E := fun h => hp ((hmem u).mp hu |>.trans ((hmem v).mp h).symm)
        exact Or.inr ⟨hu, Finset.mem_compl.mpr hv⟩
      · have hv : v ∈ E := (hmem v).mpr (by
          have hu' : G.dist x u % 2 ≠ 0 := fun h => hu ((hmem u).mpr h)
          omega)
        exact Or.inl ⟨Finset.mem_compl.mpr hu, hv⟩
  have hdeg := isBipartiteWith_sum_degrees_eq_card_edges hparts
  have hsum := (tree_degree_bounds hT hn O).2
  rw [hdeg] at hsum
  have he : T.edgeFinset.card + 1 = Fintype.card V := hT.card_edgeFinset
  have hc : O.card = Fintype.card V - E.card := Finset.card_compl E
  have hnE := E.card_le_univ
  have hl := leafCount_le_maxLeaf (hTH.trans hHG) hT
  change 2 * E.card + 1 ≤ _
  omega

end Proof258To260

/-- Graffiti.pc Conjecture 258 for finite simple connected graphs of order at least two. -/
theorem graffiti_pc_258 (G : SimpleGraph V) (hG : G.Connected) (hn : 2 ≤ Fintype.card V) :
    (2 * (maxEvenDistanceCount G : ℚ)) / (maxLeaf G : ℚ) ≤ (totalDominationNumber G : ℚ) := by
  apply Proof258To260.ratio_le_totalDomination hG hn
  let k := totalDominationNumber G
  let L := maxLeaf G
  have hk : 2 ≤ k := Proof258To260.two_le_totalDomination hG hn
  have hl : 2 ≤ L := Proof258To260.two_le_maxLeaf hG hn
  have horder : Fintype.card V + 2 ≤ L + 2 * k :=
    Proof258To260.order_le_leaves_add_twice_totalDomination hG hn
  have hcount : 2 * maxEvenDistanceCount G + 1 ≤ Fintype.card V + L := by
    letI := hG.nonempty
    obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset V) Finset.univ_nonempty
      (fun x => (evenDistanceVertices G x).card)
    change maxEvenDistanceCount G = _ at hx
    rw [hx]
    exact Proof258To260.evenDistanceCount_le hG hn x
  change 2 * maxEvenDistanceCount G ≤ k * L
  by_cases hk2 : k = 2
  · rw [hk2, two_mul]
    omega
  by_cases hl2 : L = 2
  · rw [hl2, mul_two]
    omega
  have hprod : 1 ≤ ((k : ℤ) - 2) * ((L : ℤ) - 2) :=
    one_le_mul_of_one_le_of_one_le (by omega) (by omega)
  have hbound : 2 * (L : ℤ) + 2 * (k : ℤ) - 3 ≤ (k : ℤ) * (L : ℤ) := by
    linarith only [hprod]
  have hcast : 2 * (maxEvenDistanceCount G : ℤ) ≤ (k : ℤ) * (L : ℤ) := by
    linarith only [hbound, (show (Fintype.card V : ℤ) + 2 ≤ L + 2 * k by exact_mod_cast horder),
      (show 2 * (maxEvenDistanceCount G : ℤ) + 1 ≤ Fintype.card V + L by exact_mod_cast hcount)]
  exact_mod_cast hcast

end GraffitiPC
