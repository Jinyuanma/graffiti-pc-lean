import Graffiti183.Defs

/-!
# Connected sets, domination and the leaf/bipartite gap

A finite set `D` is *connected* (`ConnSet`) when any two of its vertices are
joined by a walk of `G` staying inside `D`.  A connected dominating set is a
nonempty connected set that dominates every vertex.  `Gap G k` says that some
induced bipartite set is larger by at least `k` than some connected dominating
set; by the spanning tree lemma this gives `L_s + b ≥ n + k`.
-/

namespace Graffiti183

set_option linter.unusedSectionVars false

open Classical

variable {V : Type*} {G : SimpleGraph V}

/-- `D` induces a connected subgraph (walks may be taken inside `D`). -/
def ConnSet (G : SimpleGraph V) (D : Finset V) : Prop :=
  ∀ u ∈ D, ∀ w ∈ D, ∃ p : G.Walk u w, ∀ x ∈ p.support, x ∈ D

/-- `x` lies in `D` or has a neighbour in `D`. -/
def Dominated (G : SimpleGraph V) (D : Finset V) (x : V) : Prop :=
  x ∈ D ∨ ∃ y ∈ D, G.Adj x y

/-- `x` lies in the closed neighbourhood `N[S]`. -/
def InClosed (G : SimpleGraph V) (S : Finset V) (x : V) : Prop :=
  x ∈ S ∨ ∃ s ∈ S, G.Adj x s

/-- A connected dominating set. -/
def IsCDS (G : SimpleGraph V) (D : Finset V) : Prop :=
  D.Nonempty ∧ ConnSet G D ∧ ∀ x, Dominated G D x

/-- A proper two-colouring of the subgraph induced by `S`. -/
def Colors (G : SimpleGraph V) (f : V → Bool) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ w ∈ S, G.Adj u w → f u ≠ f w

theorem inducesBipartite_iff {S : Finset V} [Fintype V] :
    InducesBipartite G S ↔ ∃ f, Colors G f S := Iff.rfl

variable [Fintype V]

/-- Some induced bipartite set exceeds some connected dominating set by `k`. -/
def Gap (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ S D : Finset V, InducesBipartite G S ∧ IsCDS G D ∧ D.card + k ≤ S.card

theorem Gap.mono {j k : ℕ} (h : Gap G k) (hjk : j ≤ k) : Gap G j := by
  obtain ⟨S, D, hS, hD, hc⟩ := h
  exact ⟨S, D, hS, hD, by omega⟩

/-- Without a gap of `k`, every connected dominating set is large. -/
theorem card_le_of_not_gap {k : ℕ} (h : ¬ Gap G k) {S D : Finset V}
    (hS : InducesBipartite G S) (hD : IsCDS G D) : S.card < D.card + k := by
  by_contra hc
  exact h ⟨S, D, hS, hD, by omega⟩

/-! ### Walk helpers -/

/-- Walks whose support lies in a set. -/
def WalkIn (D : Finset V) {u w : V} (p : G.Walk u w) : Prop :=
  ∀ x ∈ p.support, x ∈ D

theorem walkIn_reverse {D : Finset V} {u w : V} {p : G.Walk u w} (h : WalkIn D p) :
    WalkIn D p.reverse := by
  intro x hx
  rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hx
  exact h x hx

theorem walkIn_append {D : Finset V} {u v w : V} {p : G.Walk u v} {q : G.Walk v w}
    (hp : WalkIn D p) (hq : WalkIn D q) : WalkIn D (p.append q) := by
  intro x hx
  rcases (SimpleGraph.Walk.mem_support_append_iff p q).1 hx with h | h
  · exact hp x h
  · exact hq x h

theorem walkIn_mono {D E : Finset V} {u w : V} {p : G.Walk u w} (h : WalkIn D p)
    (hDE : D ⊆ E) : WalkIn E p := fun x hx => hDE (h x hx)

theorem walkIn_nil {D : Finset V} {u : V} (hu : u ∈ D) :
    WalkIn D (SimpleGraph.Walk.nil : G.Walk u u) := by
  intro x hx
  rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
  exact hx ▸ hu

theorem walkIn_cons {D : Finset V} {u v w : V} (h : G.Adj u v) {p : G.Walk v w}
    (hu : u ∈ D) (hp : WalkIn D p) : WalkIn D (SimpleGraph.Walk.cons h p) := by
  intro x hx
  rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
  rcases hx with rfl | hx
  · exact hu
  · exact hp x hx

theorem walkIn_start {D : Finset V} {u w : V} {p : G.Walk u w} (h : WalkIn D p) : u ∈ D :=
  h u p.start_mem_support

theorem walkIn_end {D : Finset V} {u w : V} {p : G.Walk u w} (h : WalkIn D p) : w ∈ D :=
  h w p.end_mem_support

/-- A set is connected as soon as every vertex is joined to a fixed root. -/
theorem connSet_of_root {D : Finset V} {r : V}
    (h : ∀ u ∈ D, ∃ p : G.Walk u r, WalkIn D p) : ConnSet G D := by
  intro u hu w hw
  obtain ⟨p, hp⟩ := h u hu
  obtain ⟨q, hq⟩ := h w hw
  exact ⟨p.append q.reverse, walkIn_append hp (walkIn_reverse hq)⟩

theorem connSet_singleton (v : V) : ConnSet G {v} := by
  intro u hu w hw
  rw [Finset.mem_singleton] at hu hw
  subst hu; subst hw
  exact ⟨SimpleGraph.Walk.nil, walkIn_nil (Finset.mem_singleton_self _)⟩

/-- Two connected sets joined by an edge (or sharing a vertex) form a connected set. -/
theorem ConnSet.union {A B : Finset V} (hA : ConnSet G A) (hB : ConnSet G B)
    {a b : V} (ha : a ∈ A) (hb : b ∈ B) (hab : a = b ∨ G.Adj a b) :
    ConnSet G (A ∪ B) := by
  have hsubA : A ⊆ A ∪ B := Finset.subset_union_left
  have hsubB : B ⊆ A ∪ B := Finset.subset_union_right
  apply connSet_of_root (r := a)
  intro u hu
  rcases Finset.mem_union.1 hu with hu | hu
  · obtain ⟨p, hp⟩ := hA u hu a ha
    exact ⟨p, walkIn_mono hp hsubA⟩
  · obtain ⟨p, hp⟩ := hB u hu b hb
    rcases hab with rfl | hab
    · exact ⟨p, walkIn_mono hp hsubB⟩
    · refine ⟨p.append (SimpleGraph.Walk.cons hab.symm SimpleGraph.Walk.nil), ?_⟩
      exact walkIn_append (walkIn_mono hp hsubB)
        (walkIn_cons _ (hsubB hb) (walkIn_nil (hsubA ha)))

theorem ConnSet.cons {A : Finset V} (hA : ConnSet G A) {x a : V} (ha : a ∈ A)
    (hxa : x = a ∨ G.Adj x a) : ConnSet G (insert x A) := by
  rw [Finset.insert_eq]
  exact (connSet_singleton x).union hA (Finset.mem_singleton_self x) ha hxa

/-- A vertex dominated by a connected set can be added to it. -/
theorem ConnSet.insert_dominated {A : Finset V} (hA : ConnSet G A) {x : V}
    (hx : Dominated G A x) : ConnSet G (insert x A) := by
  rcases hx with hx | ⟨a, ha, hxa⟩
  · rw [Finset.insert_eq_of_mem hx]; exact hA
  · exact hA.cons ha (Or.inr hxa)

/-- Connectivity of the induced subgraph gives connectivity in the walk sense. -/
theorem connSet_of_induce_connected {D : Finset V}
    (h : (G.induce (D : Set V)).Connected) : ConnSet G D := by
  intro u hu w hw
  obtain ⟨p⟩ := h.preconnected ⟨u, hu⟩ ⟨w, hw⟩
  refine ⟨p.map (SimpleGraph.Embedding.induce (D : Set V)).toHom, ?_⟩
  intro x hx
  rw [SimpleGraph.Walk.support_map, List.mem_map] at hx
  obtain ⟨y, _, rfl⟩ := hx
  exact y.2

/-- A walk from a vertex with property `P` to one without it crosses an edge
leaving `P`. -/
theorem exists_boundary_edge (P : V → Prop) {u w : V} (p : G.Walk u w)
    (hu : P u) (hw : ¬ P w) : ∃ a b, G.Adj a b ∧ P a ∧ ¬ P b := by
  induction p with
  | nil => exact absurd hu hw
  | @cons x y z h q ih =>
    by_cases hy : P y
    · exact ih hy hw
    · exact ⟨x, y, h, hu, hy⟩

/-- In a connected graph a property closed under adjacency and holding
somewhere holds everywhere. -/
theorem forall_of_closed (hG : G.Connected) (P : V → Prop) {v : V} (hv : P v)
    (hclosed : ∀ a b, G.Adj a b → P a → P b) (w : V) : P w := by
  by_contra hw
  obtain ⟨p⟩ := hG.preconnected v w
  obtain ⟨a, b, hab, ha, hb⟩ := exists_boundary_edge P p hv hw
  exact hb (hclosed a b hab ha)

/-- In a connected graph with at least two vertices, every vertex has a neighbour. -/
theorem exists_adj_of_connected (hG : G.Connected) (hn : 2 ≤ Fintype.card V) (v : V) :
    ∃ w, G.Adj v w := by
  obtain ⟨w, hw⟩ : ∃ w, w ≠ v := by
    by_contra h
    push_neg at h
    have : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.2 (fun a b => (h a).trans (h b).symm)
    omega
  obtain ⟨p⟩ := hG.preconnected v w
  cases p with
  | nil => exact absurd rfl hw
  | cons h _ => exact ⟨_, h⟩

end Graffiti183
