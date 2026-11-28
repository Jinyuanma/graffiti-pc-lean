import GraffitiPC.Defs

namespace GraffitiPC

variable {V : Type*} {G : SimpleGraph V}

/-- A relation expressing distance at most two without requiring connectedness. -/
def WithinTwo (G : SimpleGraph V) (u v : V) : Prop :=
  u = v ∨ G.Adj u v ∨ ∃ w, G.Adj u w ∧ G.Adj w v

theorem dist_le_two_of_withinTwo {u v : V} (h : WithinTwo G u v) :
    G.dist u v ≤ 2 := by
  rcases h with rfl | h | ⟨w, huw, hwv⟩
  · rw [SimpleGraph.dist_self]
    decide
  · rw [SimpleGraph.dist_eq_one_iff_adj.mpr h]
    decide
  · exact G.dist_le (SimpleGraph.Walk.cons huw (SimpleGraph.Walk.cons hwv SimpleGraph.Walk.nil))

theorem le_square (G : SimpleGraph V) : G ≤ square G :=
  fun _ _ h => ⟨h.ne, Or.inl h⟩

theorem connected_square (hG : G.Connected) : (square G).Connected :=
  hG.mono (le_square G)

private theorem square_adj_dist_le {u v : V} (h : (square G).Adj u v) : G.dist u v ≤ 2 :=
  dist_le_two_of_withinTwo (Or.inr h.2)

private theorem dist_le_twice_square_walk (hG : G.Connected) {u v : V}
    (p : (square G).Walk u v) : G.dist u v ≤ 2 * p.length := by
  induction p with
  | nil => rw [SimpleGraph.dist_self]; exact Nat.zero_le _
  | @cons u w v h p ih =>
    have tri := hG.dist_triangle (u := u) (v := w) (w := v)
    have step := square_adj_dist_le h
    simp only [SimpleGraph.Walk.length_cons]
    omega

private theorem square_dist_le_half_walk (hG : G.Connected) {u v : V}
    (p : G.Walk u v) : (square G).dist u v ≤ (p.length + 1) / 2 := by
  match p with
  | .nil => rw [SimpleGraph.dist_self]; exact Nat.zero_le _
  | .cons e .nil =>
    have he : (square G).Adj _ _ := le_square G e
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr he]
    simp [SimpleGraph.Walk.length_cons]
  | @SimpleGraph.Walk.cons _ _ u t v e
      (@SimpleGraph.Walk.cons _ _ _ w _ f rest) =>
    have hR := square_dist_le_half_walk hG rest
    by_cases hUW : u = w
    · have hdist : (square G).dist u v = (square G).dist w v :=
        congrArg (fun a => (square G).dist a v) hUW
      rw [hdist]
      simp only [SimpleGraph.Walk.length_cons]
      omega
    · have hstep : (square G).dist u w = 1 :=
        SimpleGraph.dist_eq_one_iff_adj.mpr ⟨hUW, Or.inr ⟨t,e,f⟩⟩
      have tri := (connected_square hG).dist_triangle (u := u) (v := w) (w := v)
      simp only [SimpleGraph.Walk.length_cons]
      omega
termination_by p.length
decreasing_by simp_wf; omega

/-- Distances in the square of a connected graph are half the original
distances rounded up. -/
theorem square_dist (hG : G.Connected) (u v : V) :
    (square G).dist u v = (G.dist u v + 1) / 2 := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
  obtain ⟨q, hq⟩ := (connected_square hG).exists_walk_length_eq_dist u v
  have upper := square_dist_le_half_walk hG p
  have lower := dist_le_twice_square_walk hG q
  omega

theorem square_adj_iff_dist (hG : G.Connected) {u v : V} :
    (square G).Adj u v ↔ u ≠ v ∧ G.dist u v ≤ 2 := by
  constructor
  · exact fun h => ⟨h.1, square_adj_dist_le h⟩
  · rintro ⟨hne, hle⟩
    have hpos := hG.pos_dist_of_ne hne
    apply SimpleGraph.dist_eq_one_iff_adj.mp
    rw [square_dist hG]
    omega

private theorem walk_start_dist_le (hG : G.Connected) {u v : V}
    (p : G.Walk u v) (i : Nat) (hi : i ≤ p.length) :
    G.dist u (p.getVert i) ≤ i := by
  induction i with
  | zero => rw [p.getVert_zero, SimpleGraph.dist_self]
  | succ i ih =>
    have step := SimpleGraph.dist_eq_one_iff_adj.mpr (p.adj_getVert_succ (by omega : i < p.length))
    have tri := hG.dist_triangle (u := u) (v := p.getVert i) (w := p.getVert (i + 1))
    have prev := ih (by omega)
    omega

/-- A vertex in position `i` of a shortest walk is at distance `i` from its
start and at distance `length - i` from its end. -/
theorem geodesic_vertex_dist (hG : G.Connected) {u v : V} (p : G.Walk u v)
    (hp : p.length = G.dist u v) {i : Nat} (hi : i ≤ p.length) :
    G.dist u (p.getVert i) = i ∧ G.dist (p.getVert i) v = p.length - i := by
  have front := walk_start_dist_le hG p i hi
  have back := walk_start_dist_le hG p.reverse (p.length - i) (by
    rw [SimpleGraph.Walk.length_reverse]
    omega)
  rw [p.getVert_reverse, Nat.sub_sub_self hi, SimpleGraph.dist_comm] at back
  have tri := hG.dist_triangle (u := u) (v := p.getVert i) (w := v)
  omega

end GraffitiPC
