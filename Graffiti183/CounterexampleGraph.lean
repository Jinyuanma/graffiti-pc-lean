import Graffiti183.Defs

/-!
# A common counterexample to Graffiti.pc 184 and 185

Vertices 0 through 5 form the central clique. Vertices 6 through 41 form
three disjoint cliques of order 12. Each outer clique has two halves of
order 6, and every vertex in a half has exactly one central neighbour,
the connector assigned to that half.
-/

namespace Graffiti183.Counterexample

open SimpleGraph

/-- The 42 labelled vertices of the counterexample. -/
abbrev V := Fin 42

/-- Whether a vertex is in the central clique. -/
def core (v : V) : Prop := v.val < 6

instance (v : V) : Decidable (core v) := inferInstanceAs (Decidable (v.val < 6))

/-- The outer clique of an outer vertex, numbered from 0 to 2. -/
def group (v : V) : ℕ := (v.val - 6) / 12

/-- The label of the central connector of an outer vertex. -/
def connector (v : V) : ℕ := (v.val - 6) / 6

theorem connector_lt_six (v : V) : connector v < 6 := by
  have := v.isLt
  unfold connector
  omega

/-- The central vertex to which an outer vertex is joined. -/
def parent (v : V) : V := ⟨connector v, (connector_lt_six v).trans (by decide)⟩

@[simp] theorem parent_val (v : V) : (parent v).val = connector v := rfl

@[simp] theorem core_parent (v : V) : core (parent v) := connector_lt_six v

private def adjacent (u v : V) : Prop :=
  u ≠ v ∧
    (if core u then core v ∨ u.val = connector v
     else if core v then v.val = connector u else group u = group v)

private instance adjacentDecidable : DecidableRel adjacent := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧
    (if core u then core v ∨ u.val = connector v
     else if core v then v.val = connector u else group u = group v)))

/-- A central clique with three outer cliques attached using pairs of connectors. -/
def graph : SimpleGraph V where
  Adj := adjacent
  symm := by
    intro u v huv
    change adjacent u v at huv
    unfold adjacent at huv ⊢
    refine ⟨huv.1.symm, ?_⟩
    by_cases hu : core u <;> by_cases hv : core v
    · simp [hu, hv]
    · simpa [hu, hv] using huv.2
    · simpa [hu, hv] using huv.2
    · simpa [hu, hv, eq_comm] using huv.2
  loopless := fun _ h => h.1 rfl

instance : DecidableRel graph.Adj := adjacentDecidable

theorem graph_adj_iff {u v : V} :
    graph.Adj u v ↔ u ≠ v ∧
      (if core u then core v ∨ u.val = connector v
       else if core v then v.val = connector u else group u = group v) := Iff.rfl

theorem adj_of_core {u v : V} (hu : core u) (hv : core v) (hne : u ≠ v) :
    graph.Adj u v :=
  graph_adj_iff.mpr ⟨hne, by simp [hu, hv]⟩

theorem adj_parent {v : V} (hv : ¬ core v) : graph.Adj v (parent v) :=
  graph_adj_iff.mpr ⟨fun h => hv (h ▸ core_parent v), by simp [hv]⟩

theorem adj_of_outer_group {u v : V} (hu : ¬ core u) (hv : ¬ core v)
    (hg : group u = group v) (hne : u ≠ v) : graph.Adj u v :=
  graph_adj_iff.mpr ⟨hne, by simpa [hu, hv] using hg⟩

theorem graph_connected : graph.Connected := by
  have hzero : core (0 : V) := by decide
  have hcore : ∀ v : V, core v → graph.Reachable v 0 := by
    intro v hv
    by_cases h : v = 0
    · subst v
      exact Reachable.rfl
    · exact (adj_of_core hv hzero h).reachable
  have hreach : ∀ v : V, graph.Reachable v 0 := by
    intro v
    by_cases hv : core v
    · exact hcore v hv
    · exact (adj_parent hv).reachable.trans (hcore (parent v) (core_parent v))
  exact { preconnected := fun u v => (hreach u).trans (hreach v).symm, nonempty := ⟨0⟩ }

end Graffiti183.Counterexample
