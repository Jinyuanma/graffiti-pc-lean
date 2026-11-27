import Graffiti183.Sets

/-!
# Spanning trees from connected dominating sets

If `D` is a connected dominating set, joining every vertex outside `D` to one
neighbour in `D` gives a connected spanning subgraph in which those vertices
have degree one.  Any spanning tree of it keeps them as leaves, so
`L_s(G) ≥ n - |D|`.
-/

namespace Graffiti183

set_option linter.unusedSectionVars false

open Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

theorem leafCount_le_maxLeaf {T : SimpleGraph V} (hT : T ≤ G) (htree : T.IsTree) :
    leafCount T ≤ maxLeaf G := by
  unfold maxLeaf
  exact Finset.le_sup (f := leafCount) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hT, htree⟩)

theorem le_maxLeaf_of_cds (hn : 2 ≤ Fintype.card V) {D : Finset V} (hD : IsCDS G D) :
    Fintype.card V ≤ maxLeaf G + D.card := by
  obtain ⟨⟨d₀, hd₀⟩, hconn, hdom⟩ := hD
  -- a parent in `D` for every vertex outside `D`
  have hpar : ∀ x, x ∉ D → ∃ y ∈ D, G.Adj x y := fun x hx =>
    (hdom x).resolve_left hx
  let π : V → V := fun x => if hx : x ∈ D then x else Classical.choose (hpar x hx)
  have hπ : ∀ x, x ∉ D → π x ∈ D ∧ G.Adj x (π x) := by
    intro x hx
    simp only [π, dif_neg hx]
    exact Classical.choose_spec (hpar x hx)
  let H : SimpleGraph V :=
    { Adj := fun u w => G.Adj u w ∧
        ((u ∈ D ∧ w ∈ D) ∨ (u ∉ D ∧ w = π u) ∨ (w ∉ D ∧ u = π w))
      symm := by
        rintro u w ⟨h, h' | h' | h'⟩
        · exact ⟨h.symm, Or.inl ⟨h'.2, h'.1⟩⟩
        · exact ⟨h.symm, Or.inr (Or.inr h')⟩
        · exact ⟨h.symm, Or.inr (Or.inl h')⟩
      loopless := fun u h => G.loopless u h.1 }
  have hHG : H ≤ G := fun _ _ h => h.1
  -- walks inside `D` are walks of `H`
  have inD : ∀ {u w : V} (p : G.Walk u w), WalkIn D p → H.Reachable u w := by
    intro u w p
    induction p with
    | nil => exact fun _ => SimpleGraph.Reachable.rfl
    | @cons a b c h q ih =>
      intro hp
      have ha := walkIn_start hp
      have hq : WalkIn D q := fun x hx => hp x (by
        rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ hx)
      have hb := walkIn_start hq
      exact (SimpleGraph.Adj.reachable (G := H) ⟨h, Or.inl ⟨ha, hb⟩⟩).trans (ih hq)
  have hreach : ∀ u, H.Reachable d₀ u := by
    intro u
    by_cases hu : u ∈ D
    · obtain ⟨p, hp⟩ := hconn d₀ hd₀ u hu
      exact inD p hp
    · obtain ⟨hπD, hπadj⟩ := hπ u hu
      obtain ⟨p, hp⟩ := hconn d₀ hd₀ (π u) hπD
      exact (inD p hp).trans
        (SimpleGraph.Adj.reachable (G := H) ⟨hπadj.symm, Or.inr (Or.inr ⟨hu, rfl⟩)⟩)
  have hHconn : H.Connected :=
    { preconnected := fun u w => (hreach u).symm.trans (hreach w)
      nonempty := ⟨d₀⟩ }
  obtain ⟨T, hTH, htree⟩ := hHconn.exists_isTree_le
  have hleaf : ∀ x, x ∉ D → ∃! w, T.Adj x w := by
    intro x hx
    obtain ⟨w, hw⟩ := exists_adj_of_connected htree.isConnected hn x
    refine ⟨w, hw, fun w' hw' => ?_⟩
    have key : ∀ y, T.Adj x y → y = π x := by
      intro y hy
      rcases (hTH hy).2 with h | h | h
      · exact absurd h.1 hx
      · exact h.2
      · exact absurd (h.2 ▸ (hπ y h.1).1) hx
    rw [key w' hw', key w hw]
  have hcount : (Finset.univ \ D).card ≤ leafCount T := by
    unfold leafCount
    apply Finset.card_le_card
    intro x hx
    rw [Finset.mem_sdiff] at hx
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hleaf x hx.2⟩
  have hle := leafCount_le_maxLeaf (le_trans hTH hHG) htree
  have hsd : (Finset.univ \ D).card = Fintype.card V - D.card := by
    rw [Finset.card_sdiff (Finset.subset_univ D), Finset.card_univ]
  have hDle : D.card ≤ Fintype.card V := Finset.card_le_univ D
  omega

theorem le_bipNum {S : Finset V} (hS : InducesBipartite G S) : S.card ≤ bipNum G := by
  unfold bipNum
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hS⟩)

/-- A gap of `k` yields the bound `n + k ≤ L_s + b`. -/
theorem le_of_gap (hn : 2 ≤ Fintype.card V) {k : ℕ} (h : Gap G k) :
    Fintype.card V + k ≤ maxLeaf G + bipNum G := by
  obtain ⟨S, D, hS, hD, hc⟩ := h
  have h1 := le_maxLeaf_of_cds hn hD
  have h2 := le_bipNum hS
  omega

end Graffiti183
