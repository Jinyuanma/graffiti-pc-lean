import Graffiti183.CounterexampleGraph
import Graffiti183.Tree
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The maximum leaf number of the common counterexample

In each of the three branches (an outer clique and its two connectors), a
connected dominating set must use a connector to stay connected to the
rest of the graph, and needs a second vertex to dominate the other half.
The central clique attains this lower bound.
-/

namespace Graffiti183.Counterexample

open Classical SimpleGraph
open scoped BigOperators

private noncomputable def nonLeafSet {W : Type*} [Fintype W]
    (T : SimpleGraph W) : Finset W :=
  Finset.univ.filter fun v => ¬ ∃! w, T.Adj v w

private theorem mem_nonLeafSet {W : Type*} [Fintype W] {T : SimpleGraph W} {v : W} :
    v ∈ nonLeafSet T ↔ ¬ ∃! w, T.Adj v w := by
  simp [nonLeafSet]

/-- If the ambient graph has at least three vertices, a leaf's neighbour is not a leaf. -/
private theorem not_leaf_of_adj_leaf {W : Type*} [Fintype W] {T : SimpleGraph W}
    (hT : T.Connected) (hn : 3 ≤ Fintype.card W) {u v : W} (huv : T.Adj u v)
    (hu : ∃! w, T.Adj u w) : ¬ ∃! w, T.Adj v w := by
  intro hv
  obtain ⟨u', _, hu_unique⟩ := hu
  obtain ⟨v', _, hv_unique⟩ := hv
  have hu' := hu_unique v huv
  have hv' := hv_unique u huv.symm
  have hclosed : ∀ a b, T.Adj a b → a ∈ ({u, v} : Finset W) → b ∈ ({u, v} : Finset W) := by
    intro a b hab ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
    rcases ha with rfl | rfl
    · exact Or.inr ((hu_unique b hab).trans hu'.symm)
    · exact Or.inl ((hv_unique b hab).trans hv'.symm)
  have hfull : ({u, v} : Finset W) = Finset.univ := by
    apply Finset.eq_univ_of_forall
    exact forall_of_closed hT (fun a => a ∈ ({u, v} : Finset W)) (by simp : u ∈ ({u, v} : Finset W))
      hclosed
  have hcard := congrArg Finset.card hfull
  rw [Finset.card_pair huv.ne, Finset.card_univ] at hcard
  omega

/-- The non-leaves in a connected spanning subgraph form a connected dominating set. -/
private theorem nonLeafSet_isCDS {W : Type*} [Fintype W] {G T : SimpleGraph W}
    (hTG : T ≤ G) (hT : T.Connected) (hn : 3 ≤ Fintype.card W) :
    IsCDS G (nonLeafSet T) := by
  have hdom : ∀ x, Dominated G (nonLeafSet T) x := by
    intro x
    by_cases hx : ∃! y, T.Adj x y
    · have hx' := hx
      obtain ⟨y, hxy, _⟩ := hx'
      exact Or.inr ⟨y, mem_nonLeafSet.mpr (not_leaf_of_adj_leaf hT hn hxy hx), hTG hxy⟩
    · exact Or.inl (mem_nonLeafSet.mpr hx)
  obtain ⟨x⟩ := hT.nonempty
  have hnonempty : (nonLeafSet T).Nonempty := by
    rcases hdom x with hx | ⟨y, hy, _⟩
    · exact ⟨x, hx⟩
    · exact ⟨y, hy⟩
  refine ⟨hnonempty, ?_, hdom⟩
  intro u hu v hv
  obtain ⟨p, hp, _⟩ := hT.exists_path_of_dist u v
  refine ⟨p.map (Hom.ofLE hTG), ?_⟩
  intro w hw
  rw [SimpleGraph.Walk.support_map, List.mem_map] at hw
  obtain ⟨z, hz, rfl⟩ := hw
  change z ∈ nonLeafSet T
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hz
  by_cases hi0 : i = 0
  · simpa [hi0] using hu
  by_cases hil : i = p.length
  · simpa [hil, p.getVert_length] using hv
  apply mem_nonLeafSet.mpr
  rintro ⟨j, _, huniq⟩
  have h₁ : T.Adj (p.getVert i) (p.getVert (i - 1)) := by
    have h := (p.adj_getVert_succ (i := i - 1) (by omega)).symm
    simpa only [show i - 1 + 1 = i by omega] using h
  have h₂ : T.Adj (p.getVert i) (p.getVert (i + 1)) :=
    p.adj_getVert_succ (by omega)
  have heq : i - 1 = i + 1 := hp.getVert_injOn
    (by change i - 1 ≤ p.length; omega) (by change i + 1 ≤ p.length; omega)
    ((huniq _ h₁).trans (huniq _ h₂).symm)
  omega

private def branch (v : V) : ℕ := if core v then v.val / 2 else group v

private def halfRepresentative (i : Fin 3) (j : Fin 2) : V :=
  ⟨6 + 12 * i.val + 6 * j.val, by have := i.isLt; have := j.isLt; omega⟩

private theorem halfRepresentative_outer (i : Fin 3) (j : Fin 2) :
    ¬ core (halfRepresentative i j) := by
  change ¬ 6 + 12 * i.val + 6 * j.val < 6
  omega

private theorem halfRepresentative_group (i : Fin 3) (j : Fin 2) :
    group (halfRepresentative i j) = i.val := by
  have := j.isLt
  change (6 + 12 * i.val + 6 * j.val - 6) / 12 = i.val
  omega

private theorem halfRepresentative_connector (i : Fin 3) (j : Fin 2) :
    connector (halfRepresentative i j) = 2 * i.val + j.val := by
  change (6 + 12 * i.val + 6 * j.val - 6) / 6 = 2 * i.val + j.val
  omega

private theorem branch_of_outer {v : V} (h : ¬ core v) : branch v = group v := by
  simp [branch, h]

private theorem branch_of_core {v : V} (h : core v) : branch v = v.val / 2 := by
  simp [branch, h]

private theorem branch_lt_three (v : V) : branch v < 3 := by
  by_cases h : core v
  · rw [branch_of_core h]
    unfold core at h
    omega
  · rw [branch_of_outer h]
    have := v.isLt
    unfold group
    omega

/-- A neighbour of an outer vertex is either in the same outer clique or is its connector. -/
private theorem outer_adj {u v : V} (hu : ¬ core u) (h : graph.Adj u v) :
    (core v ∧ v.val = connector u) ∨ (¬ core v ∧ group v = group u) := by
  by_cases hv : core v
  · exact Or.inl ⟨hv, by simpa [hu, hv] using (graph_adj_iff.mp h).2⟩
  · exact Or.inr ⟨hv, by simpa [hu, hv, eq_comm] using (graph_adj_iff.mp h).2⟩

private theorem outer_adj_same_branch {u v : V} (hu : ¬ core u) (h : graph.Adj u v) :
    branch v = group u := by
  rcases outer_adj hu h with ⟨hcore, hv⟩ | ⟨houter, hv⟩
  · rw [branch_of_core hcore, hv]
    unfold connector group
    omega
  · rw [branch_of_outer houter, hv]

private theorem exists_in_branch {D : Finset V} (hD : IsCDS graph D) (i : Fin 3) :
    ∃ v ∈ D, branch v = i.val := by
  let u := halfRepresentative i 0
  have hu := halfRepresentative_outer i 0
  have hgroup := halfRepresentative_group i 0
  rcases hD.2.2 u with huD | ⟨v, hvD, huv⟩
  · exact ⟨u, huD, (branch_of_outer hu).trans hgroup⟩
  · exact ⟨v, hvD, (outer_adj_same_branch hu huv).trans hgroup⟩

private theorem exists_core_in_branch {D : Finset V} (hD : IsCDS graph D) (i : Fin 3) :
    ∃ v ∈ D, core v ∧ branch v = i.val := by
  obtain ⟨u, huD, hub⟩ := exists_in_branch hD i
  by_cases hu : core u
  · exact ⟨u, huD, hu, hub⟩
  let j : Fin 3 := if i = 0 then 1 else 0
  have hji : j.val ≠ i.val := by
    intro h
    have h' : j = i := Fin.ext h
    by_cases hi : i = 0
    · simp [j, hi] at h'
    · exact hi (h'.symm.trans (if_neg hi : j = 0))
  obtain ⟨v, hvD, hvb⟩ := exists_in_branch hD j
  obtain ⟨p, hp⟩ := hD.2.1 u huD v hvD
  let P : V → Prop := fun w => ¬ core w ∧ group w = i.val
  have huP : P u := ⟨hu, (branch_of_outer hu).symm.trans hub⟩
  have hvP : ¬ P v := fun ⟨hc, hg⟩ => hji (hvb.symm.trans ((branch_of_outer hc).trans hg))
  have hwalk : ∀ {u v : V} (q : graph.Walk u v), WalkIn D q →
      P u → ¬ P v → ∃ a b, b ∈ D ∧ graph.Adj a b ∧ P a ∧ ¬ P b := by
    intro x y q
    induction q with
    | nil =>
      intro _ hx hy
      exact False.elim (hy hx)
    | @cons a b c hab q ih =>
      intro hq ha hc
      have htail : WalkIn D q := fun z hz => hq z (by simp [hz])
      by_cases hb : P b
      · exact ih htail hb hc
      · exact ⟨a, b, walkIn_start htail, hab, ha, hb⟩
  obtain ⟨a, b, hbD, hab, ⟨haOuter, haGroup⟩, hb⟩ := hwalk p hp huP hvP
  have hbCore : core b := by
    rcases outer_adj haOuter hab with ⟨hc, _⟩ | ⟨hc, hgroup⟩
    · exact hc
    · exact False.elim (hb ⟨hc, hgroup.trans haGroup⟩)
  exact ⟨b, hbD, hbCore, (outer_adj_same_branch haOuter hab).trans haGroup⟩

private theorem two_le_branch_card {D : Finset V} (hD : IsCDS graph D) (i : Fin 3) :
    2 ≤ (D.filter fun v => branch v = i.val).card := by
  obtain ⟨v, hvD, hvCore, hvBranch⟩ := exists_core_in_branch hD i
  let j : Fin 2 := if v.val = 2 * i.val then 1 else 0
  let u := halfRepresentative i j
  have huOuter : ¬ core u := halfRepresentative_outer i j
  have huGroup : group u = i.val := halfRepresentative_group i j
  have hconnector : v.val ≠ connector u := by
    rw [halfRepresentative_connector i j]
    by_cases h : v.val = 2 * i.val
    · simp [j, h]
    · simp [j, h]
  have hv' : v ∈ D.filter (fun w => branch w = i.val) :=
    Finset.mem_filter.mpr ⟨hvD, hvBranch⟩
  apply Finset.one_lt_card.mpr
  refine ⟨v, hv', ?_⟩
  rcases hD.2.2 u with huD | ⟨w, hwD, huw⟩
  · exact ⟨u, Finset.mem_filter.mpr ⟨huD, (branch_of_outer huOuter).trans huGroup⟩,
      fun heq => huOuter (heq ▸ hvCore)⟩
  · refine ⟨w, Finset.mem_filter.mpr ⟨hwD, (outer_adj_same_branch huOuter huw).trans huGroup⟩, ?_⟩
    intro heq
    subst w
    exact hconnector (by simpa [huOuter, hvCore] using (graph_adj_iff.mp huw).2)

private theorem six_le_cds_card {D : Finset V} (hD : IsCDS graph D) : 6 ≤ D.card := by
  have hmap : (D : Set V).MapsTo branch (Finset.range 3 : Set ℕ) := by
    intro v _
    exact Finset.mem_range.mpr (branch_lt_three v)
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  calc
    6 = ∑ _i ∈ Finset.range 3, (2 : ℕ) := by decide
    _ ≤ _ := Finset.sum_le_sum fun i hi => two_le_branch_card hD ⟨i, Finset.mem_range.mp hi⟩

private def centralSet : Finset V := Finset.univ.filter core

private theorem centralSet_isCDS : IsCDS graph centralSet := by
  refine ⟨⟨0, by decide⟩, ?_, ?_⟩
  · intro u hu v hv
    by_cases h : u = v
    · subst v
      exact ⟨Walk.nil, walkIn_nil hu⟩
    · have a := adj_of_core (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2 h
      exact ⟨Walk.cons a Walk.nil, walkIn_cons a hu (walkIn_nil hv)⟩
  · intro v
    by_cases hv : core v
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
    · exact Or.inr ⟨parent v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, core_parent v⟩,
        adj_parent hv⟩

private theorem maxLeaf_le_of_cds_card_lower_bound {W : Type*} [Fintype W]
    {G : SimpleGraph W} (hn : 3 ≤ Fintype.card W) {k : ℕ}
    (hcard : ∀ D : Finset W, IsCDS G D → k ≤ D.card) :
    maxLeaf G ≤ Fintype.card W - k := by
  unfold maxLeaf
  apply Finset.sup_le
  intro T hT
  obtain ⟨hsub, htree⟩ := (Finset.mem_filter.mp hT).2
  have hD := nonLeafSet_isCDS hsub htree.isConnected hn
  have hmin := hcard (nonLeafSet T) hD
  have hpartition : Finset.univ \ nonLeafSet T = Finset.univ.filter (fun v => ∃! w, T.Adj v w) := by
    ext v
    simp [nonLeafSet]
  have hsum := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (nonLeafSet T))
  rw [hpartition, Finset.card_univ] at hsum
  unfold leafCount
  omega

/-- The maximum number of leaves of a spanning tree of the witness is exactly 36. -/
theorem maxLeaf_graph : maxLeaf graph = 36 := by
  apply Nat.le_antisymm
  · exact maxLeaf_le_of_cds_card_lower_bound (by decide) (fun _ => six_le_cds_card)
  · have h := le_maxLeaf_of_cds (by decide : 2 ≤ Fintype.card V) centralSet_isCDS
    have hcard : centralSet.card = 6 := by decide
    rw [hcard, Fintype.card_fin] at h
    omega

end Graffiti183.Counterexample
