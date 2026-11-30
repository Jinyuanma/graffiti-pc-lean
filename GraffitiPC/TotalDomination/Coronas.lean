import GraffitiPC.TotalDomination.Certificates

/-! 2-corona counterexamples to WOW II 287 and 308. -/

namespace GraffitiPC

open SimpleGraph

private def insertDegree (d : ℕ) : List ℕ → List ℕ
  | [] => [d]
  | x :: xs => if d ≥ x then d :: x :: xs else x :: insertDegree d xs

private def orderDegrees (ds : List ℕ) : List ℕ := ds.foldr insertDegree []

/-- Count the Havel–Hakimi steps through the first sequence containing zero.
The input is a decreasing graphic sequence; fuel is its original length. -/
private def havelHakimiSteps : ℕ → List ℕ → ℕ
  | 0, _ => 0
  | _ + 1, [] => 0
  | fuel + 1, d :: ds =>
    if (d :: ds).contains 0 then 0 else
      let next := ((ds.take d).map (· - 1)) ++ ds.drop d
      1 + havelHakimiSteps fuel (orderDegrees next)

/-- The number of Havel–Hakimi iterations through the first zero entry. -/
def havelHakimiZeroStep {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℕ :=
  havelHakimiSteps n (orderDegrees ((List.finRange n).map fun v => G.degree v))

/-- The neighborhood of either endpoint of a given pair. For an edge this is the
usual open edge neighborhood. -/
def edgeNeighborhood {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) : Finset V :=
  Finset.univ.filter fun w => G.Adj u w ∨ G.Adj v w

private def degreeWithin {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (s : Finset V) (u : V) : ℕ :=
  (s.filter fun v => G.Adj u v).card

private def maxineAux {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℕ → Finset V → ℕ
  | 0, s => s.card
  | fuel + 1, s =>
    let d := s.sup (degreeWithin G s)
    if d = 0 then s.card else
      (s.filter fun u => degreeWithin G s u = d).sup fun u =>
        maxineAux G fuel (s.erase u)

/-- Largest remaining order under greedy maximum-degree deletion, maximizing
over every tie at each step. Each recursive step deletes one surviving vertex. -/
def maxine {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℕ :=
  maxineAux G (Fintype.card V) Finset.univ

namespace TotalDomination

private def coronaEdge {n : ℕ} (e : Fin n → Fin n → Bool)
    (u v : Fin (3 * n)) : Bool :=
  if huv : u.val / 3 < n ∧ v.val / 3 < n then
    (u.val % 3 == 0 && v.val % 3 == 0 && e ⟨u.val / 3, huv.1⟩ ⟨v.val / 3, huv.2⟩) ||
      (u.val / 3 == v.val / 3 && u.val % 3 + 1 == v.val % 3)
  else false

private def corona {n : ℕ} (e : Fin n → Fin n → Bool) :=
  labelledGraph (coronaEdge e)

private def base {n : ℕ} (i : Fin n) : Fin (3 * n) := ⟨3 * i.val, by have := i.isLt; omega⟩
private def middle {n : ℕ} (i : Fin n) : Fin (3 * n) := ⟨3 * i.val + 1, by have := i.isLt; omega⟩
private def leaf {n : ℕ} (i : Fin n) : Fin (3 * n) := ⟨3 * i.val + 2, by have := i.isLt; omega⟩

private theorem corona_blocks (n : ℕ) :
    Pairwise fun i j : Fin n => Disjoint ({base i, middle i, leaf i} : Finset (Fin (3 * n)))
      {base j, middle j, leaf j} := by
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro v hi hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
  have hi' : v.val / 3 = i.val := by rcases hi with rfl | rfl | rfl <;>
    simp only [base, middle, leaf] <;> omega
  have hj' : v.val / 3 = j.val := by rcases hj with rfl | rfl | rfl <;>
    simp only [base, middle, leaf] <;> omega
  exact hij (Fin.ext (hi'.symm.trans hj'))

private def starEdge (u _v : Fin 11) : Bool := u == 0

/-- The 2-corona of the ten-leaf star. -/
def starCorona : SimpleGraph (Fin 33) := corona starEdge

instance : DecidableRel starCorona.Adj := inferInstanceAs (DecidableRel (labelledGraph (coronaEdge starEdge)).Adj)

private def wheelEdge (u v : Fin 5) : Bool :=
  u == 0 || (u.val + 1 == v.val) || (u == 1 && v == 4)

/-- The 2-corona of the wheel with a four-vertex rim. -/
def wheelCorona : SimpleGraph (Fin 15) := corona wheelEdge

instance : DecidableRel wheelCorona.Adj := inferInstanceAs (DecidableRel (labelledGraph (coronaEdge wheelEdge)).Adj)

set_option maxRecDepth 4096 in
private theorem starCorona_connected : starCorona.Connected := by
  apply connected_of_parent (r := 0) Fin.val
  decide +kernel

private theorem wheelCorona_connected : wheelCorona.Connected := by
  apply connected_of_parent (r := 0) Fin.val
  decide +kernel

private theorem starCorona_lower : 22 ≤ totalDominationNumber starCorona := by
  apply twoCorona_lower base middle leaf (corona_blocks 11) ?_ ?_ starCorona_connected
    (by decide)
  · decide +kernel
  · decide +kernel

private theorem wheelCorona_lower : 10 ≤ totalDominationNumber wheelCorona := by
  apply twoCorona_lower base middle leaf (corona_blocks 5) ?_ ?_ wheelCorona_connected
    (by decide)
  · decide +kernel
  · decide +kernel

end TotalDomination

open TotalDomination

/-- WOW II 287 fails for the 2-corona of the ten-leaf star. -/
theorem graffiti_pc_287_counterexample :
    ∃ (G : SimpleGraph (Fin 33)) (_ : DecidableRel G.Adj), G.Connected ∧
      havelHakimiZeroStep G + matchingNumber Gᶜ < totalDominationNumber G := by
  refine ⟨starCorona, inferInstance, starCorona_connected, ?_⟩
  have hstep : havelHakimiZeroStep starCorona = 5 := by decide +kernel
  have hm : matchingNumber starCoronaᶜ ≤ 16 := matchingNumber_le_half _
  have hg := starCorona_lower
  omega

/-- WOW II 308 fails for the 2-corona of the four-rim wheel. The two
opposite rim vertices form an edge in the complement. -/
theorem graffiti_pc_308_counterexample :
    ∃ (G : SimpleGraph (Fin 15)) (_ : DecidableRel G.Adj), G.Connected ∧
      ∃ u v, Gᶜ.Adj u v ∧
        maxine G + (edgeNeighborhood Gᶜ u v).card < 2 * totalDominationNumber G := by
  refine ⟨wheelCorona, inferInstance, wheelCorona_connected, 3, 9, by decide, ?_⟩
  have hmax : maxine wheelCorona = 7 := by decide +kernel
  have he : (edgeNeighborhood wheelCoronaᶜ 3 9).card = 12 := by decide +kernel
  have hg := wheelCorona_lower
  omega

end GraffitiPC
