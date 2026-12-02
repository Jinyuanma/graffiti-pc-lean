import GraffitiPC.Sets
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Graffiti.pc Conjecture 137 -/

namespace GraffitiPC

open SimpleGraph Finset

variable {V : Type*} [Fintype V]

/-- A path allowed in a vertex-disjoint path cover, including a singleton. -/
structure CoverPath (G : SimpleGraph V) where
  start : V
  finish : V
  path : G.Path start finish

/-- A cover of the vertices by exactly `k` disjoint paths. -/
def HasPathCover (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ paths : Fin k → CoverPath G, ∀ v : V, ∃! i : Fin k, v ∈ (paths i).path.val.support

private theorem singleton_pathCover (G : SimpleGraph V) : HasPathCover G (Fintype.card V) := by
  classical
  let e := Fintype.equivFin V
  refine ⟨fun i => ⟨e.symm i, e.symm i, ⟨.nil, by simp⟩⟩, fun v => ⟨e v, ?_, ?_⟩⟩
  · simp
  · intro j hj
    simp at hj
    simpa using congrArg e hj.symm

private theorem exists_pathCover (G : SimpleGraph V) : ∃ k, HasPathCover G k :=
  ⟨_, singleton_pathCover G⟩

/-- Minimum number of vertex-disjoint paths covering all vertices. -/
noncomputable def pathCoverNum (G : SimpleGraph V) : ℕ := by
  classical
  exact Nat.find (exists_pathCover G)

private theorem hasPathCover_pathCoverNum (G : SimpleGraph V) : HasPathCover G (pathCoverNum G) := by
  classical
  exact Nat.find_spec (exists_pathCover G)

private theorem pathCoverNum_le {G : SimpleGraph V} {k : ℕ} (h : HasPathCover G k) :
    pathCoverNum G ≤ k := by
  classical
  exact Nat.find_min' (exists_pathCover G) h

private theorem pathCoverNum_pos {G : SimpleGraph V} [Nonempty V] : 0 < pathCoverNum G := by
  by_contra! h
  have heq : pathCoverNum G = 0 := Nat.eq_zero_of_le_zero h
  have hc := hasPathCover_pathCoverNum G
  rw [heq] at hc
  obtain ⟨_, hpaths⟩ := hc
  inhabit V
  obtain ⟨i, _, _⟩ := hpaths default
  exact Fin.elim0 i

omit [Fintype V] in
private theorem connected_of_pathCover_one {G : SimpleGraph V}
    (h : HasPathCover G 1) : G.Connected := by
  obtain ⟨paths, hp⟩ := h
  let p := (paths 0).path.val
  have hin (v : V) : v ∈ p.support := by
    obtain ⟨i, hi, _⟩ := hp v
    have he : i = 0 := Subsingleton.elim _ _
    subst i
    exact hi
  letI : Nonempty V := ⟨(paths 0).start⟩
  apply Connected.mk
  intro u v
  let A : Set V := {w | w ∈ p.support}
  obtain ⟨q⟩ := p.connected_induce_support.preconnected (⟨u, hin u⟩ : A) ⟨v, hin v⟩
  exact ⟨q.map (SimpleGraph.Embedding.induce A).toHom⟩

/-- Maximum order of an induced path, expressed using graph embeddings. -/
noncomputable def inducedPathNum (G : SimpleGraph V) : ℕ :=
  sSup {k | Nonempty (pathGraph k ↪g G)}

private theorem inducedPathNum_le_card (G : SimpleGraph V) :
    inducedPathNum G ≤ Fintype.card V := by
  apply csSup_le
  · exact ⟨0, ⟨⟨⟨Fin.elim0, fun a => a.elim0⟩, fun {a} => a.elim0⟩⟩⟩
  rintro k ⟨f⟩
  simpa using Fintype.card_le_of_injective f f.injective

private theorem le_inducedPathNum {G : SimpleGraph V} {k : ℕ} (f : pathGraph k ↪g G) :
    k ≤ inducedPathNum G := by
  apply le_csSup (s := {k | Nonempty (pathGraph k ↪g G)})
  · refine ⟨Fintype.card V, ?_⟩
    rintro k ⟨e⟩
    simpa using Fintype.card_le_of_injective e e.injective
  · exact ⟨f⟩

omit [Fintype V] in
private theorem path_two_of_adj {G : SimpleGraph V} {a b : V} (h : G.Adj a b) :
    Nonempty (pathGraph 2 ↪g G) := by
  let f : Fin 2 → V := ![a, b]
  refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
  · intro i j h'
    fin_cases i <;> fin_cases j <;> simp_all [f, h.ne, h.ne.symm]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [f, pathGraph_adj, h, h.symm]

omit [Fintype V] in
private theorem path_four_of_edges {G : SimpleGraph V} {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hac : ¬G.Adj a c) (had : ¬G.Adj a d) (hbd : ¬G.Adj b d)
    (hne_ac : a ≠ c) (hne_ad : a ≠ d) (hne_bd : b ≠ d) : Nonempty (pathGraph 4 ↪g G) := by
  let f : Fin 4 → V := ![a, b, c, d]
  refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
  · intro i j h'
    fin_cases i <;> fin_cases j <;>
      simp_all [f, hab.ne, hbc.ne, hcd.ne, hne_ac, hne_ad, hne_bd,
        hab.ne.symm, hbc.ne.symm, hcd.ne.symm, hne_ac.symm, hne_ad.symm, hne_bd.symm]
  · intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [f, pathGraph_adj, hab, hbc, hcd, hab.symm, hbc.symm, hcd.symm,
        hac, had, hbd, G.adj_comm c a, G.adj_comm d a, G.adj_comm d b]

omit [Fintype V] in
private theorem first_exit {G : SimpleGraph V} (P : V → Prop) {u z : V}
    (p : G.Walk u z) (hu : P u) (hz : ¬P z) :
    ∃ a b, G.Adj a b ∧ ¬P b ∧ b ∈ p.support ∧
      ∃ q : G.Walk u a, ∀ v ∈ q.support, P v := by
  induction p with
  | nil => exact (hz hu).elim
  | @cons u v z huv p ih =>
    by_cases hv : P v
    · obtain ⟨a, b, hab, hb, hbp, q, hq⟩ := ih hv hz
      refine ⟨a, b, hab, hb, by simp [hbp], .cons huv q, ?_⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact hu
      · exact hq w hw
    · exact ⟨u, v, huv, hv, by simp, .nil, by simpa using hu⟩

/-- A connected graph with connected complement contains an induced four-vertex path. -/
theorem inducedP4_of_connected_complement (G : SimpleGraph V) (hG : G.Connected)
    (hH : Gᶜ.Connected) (hn : 2 ≤ Fintype.card V) : Nonempty (pathGraph 4 ↪g G) := by
  classical
  let H := Gᶜ
  obtain ⟨r⟩ := hG.nonempty
  obtain ⟨s, hrs⟩ := exists_adj_of_connected hG hn r
  let candidates := (univ : Finset (Finset V)).filter (fun A => ¬ConnSet H A)
  have hpair : ¬ConnSet H {r, s} := by
    intro hc
    obtain ⟨p, hp⟩ := hc r (by simp) s (by simp)
    obtain ⟨a, b, hab, hb, hbp, q, hq⟩ :=
      first_exit (· = r) p rfl (Ne.symm hrs.ne)
    have ha : a = r := hq a q.end_mem_support
    have hbs : b = s := by
      simpa [hb] using hp b hbp
    subst a
    subst b
    exact ((G.compl_adj r s).1 hab).2 hrs
  obtain ⟨A, hAc, hmax⟩ := exists_max_image candidates Finset.card
    ⟨{r, s}, mem_filter.mpr ⟨mem_univ _, hpair⟩⟩
  have hA : ¬ConnSet H A := (mem_filter.mp hAc).2
  have hAne : A.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h] at hA
    exact hA (by simp [ConnSet])
  obtain ⟨u, hu⟩ := hAne
  obtain ⟨v, hv⟩ : ∃ v, v ∉ A := by
    by_contra! h
    apply hA
    intro a _ b _
    obtain ⟨p⟩ := hH.preconnected a b
    exact ⟨p, fun z _ => h z⟩
  obtain ⟨p⟩ := hG.preconnected u v
  obtain ⟨y, x, hyx, hy, hx⟩ := exists_boundary_edge (· ∈ A) p hu hv
  have hAx : ConnSet H (insert x A) := by
    by_contra h
    have hbig := hmax _ (mem_filter.mpr ⟨mem_univ _, h⟩)
    rw [card_insert_of_not_mem hx] at hbig
    omega
  have attach (z : V) (hz : z ∈ A) :
      ∃ w ∈ A, H.Adj w x ∧ ∃ q : H.Walk z w, WalkIn A q := by
    obtain ⟨q, hq⟩ := hAx z (mem_insert_of_mem hz) x (mem_insert_self _ _)
    obtain ⟨w, t, hwt, ht, htq, q', hq'⟩ := first_exit (· ∈ A) q hz hx
    have ht' : t = x := by simpa [ht] using hq t htq
    exact ⟨w, hq' w q'.end_mem_support, ht' ▸ hwt, q', hq'⟩
  obtain ⟨z, hz, hzx, q, hq⟩ := attach y hy
  have hxz : ¬G.Adj x z := ((G.compl_adj x z).1 hzx.symm).2
  obtain ⟨a, b, hab, hb, hbq, q', hq'⟩ :=
    first_exit (fun t => t ∈ A ∧ G.Adj x t) q ⟨hy, hyx.symm⟩ (fun h => hxz h.2)
  have haA : a ∈ A := (hq' a q'.end_mem_support).1
  have hxa : G.Adj x a := (hq' a q'.end_mem_support).2
  have hbA : b ∈ A := hq b hbq
  have hxb : ¬G.Adj x b := fun he => hb ⟨hbA, he⟩
  have hqa : WalkIn A q' := fun z hz => (hq' z hz).1
  have hqb : ∃ p : H.Walk y b, WalkIn A p := by
    refine ⟨q'.append (.cons hab .nil), walkIn_append hqa ?_⟩
    exact walkIn_cons hab haA (walkIn_nil hbA)
  obtain ⟨t, ht, hyt⟩ : ∃ t ∈ A, ¬∃ p : H.Walk y t, WalkIn A p := by
    by_contra! h
    apply hA
    intro s hs t ht
    obtain ⟨ps, hs⟩ := h s hs
    obtain ⟨pt, ht⟩ := h t ht
    exact ⟨ps.reverse.append pt, walkIn_append (walkIn_reverse hs) ht⟩
  obtain ⟨w, hw, hwx, ptw, hptw⟩ := attach t ht
  have separate (c : V) (hc : c ∈ A) (hyc : ∃ p : H.Walk y c, WalkIn A p) :
      G.Adj c w := by
    obtain ⟨p, hp⟩ := hyc
    by_contra hcw
    by_cases heq : c = w
    · subst c
      exact hyt ⟨p.append ptw.reverse, walkIn_append hp (walkIn_reverse hptw)⟩
    · have he : H.Adj c w := (G.compl_adj c w).2 ⟨heq, hcw⟩
      exact hyt ⟨p.append (.cons he ptw.reverse),
        walkIn_append hp (walkIn_cons he hc (walkIn_reverse hptw))⟩
  exact path_four_of_edges hxa (separate a haA ⟨q', hqa⟩) (separate b hbA hqb).symm
    ((G.compl_adj x w).1 hwx.symm).2 hxb ((G.compl_adj a b).1 hab).2
    (fun h => hx (h ▸ hw)) (fun h => hx (h ▸ hbA)) hab.ne

/-- Conjecture 137 for finite simple connected graphs of order at least two. -/
theorem graffiti_pc_137 (G : SimpleGraph V) (hG : G.Connected) (hn : 2 ≤ Fintype.card V) :
    (4 : ℝ) / pathCoverNum Gᶜ ≤ inducedPathNum G := by
  letI : Nonempty V := hG.nonempty
  have hp : 0 < pathCoverNum Gᶜ := pathCoverNum_pos
  by_cases he : pathCoverNum Gᶜ = 1
  · have hcov := hasPathCover_pathCoverNum Gᶜ
    rw [he] at hcov
    obtain ⟨f⟩ := inducedP4_of_connected_complement G hG (connected_of_pathCover_one hcov) hn
    have hf : (4 : ℝ) ≤ inducedPathNum G := by exact_mod_cast le_inducedPathNum f
    simpa [he] using hf
  · have htwo : (2 : ℝ) ≤ pathCoverNum Gᶜ := by
      exact_mod_cast (by omega : 2 ≤ pathCoverNum Gᶜ)
    obtain ⟨r⟩ := hG.nonempty
    obtain ⟨s, hrs⟩ := exists_adj_of_connected hG hn r
    obtain ⟨f⟩ := path_two_of_adj hrs
    have hf : (2 : ℝ) ≤ inducedPathNum G := by
      exact_mod_cast le_inducedPathNum f
    apply le_trans _ hf
    apply (div_le_iff₀ (by linarith : (0 : ℝ) < pathCoverNum Gᶜ)).2
    linarith

/-- The two invariants on the one-vertex graph. -/
theorem graffiti_pc_137_singleton_values :
    pathCoverNum (⊥ : SimpleGraph Unit)ᶜ = 1 ∧ inducedPathNum (⊥ : SimpleGraph Unit) = 1 := by
  have hp : pathCoverNum (⊥ : SimpleGraph Unit)ᶜ = 1 := by
    have hle := pathCoverNum_le (singleton_pathCover (⊥ : SimpleGraph Unit)ᶜ)
    rw [show Fintype.card Unit = 1 by simp] at hle
    have hpos : 0 < pathCoverNum (⊥ : SimpleGraph Unit)ᶜ := pathCoverNum_pos
    omega
  have h : inducedPathNum (⊥ : SimpleGraph Unit) ≤ 1 := by
    simpa using inducedPathNum_le_card (⊥ : SimpleGraph Unit)
  have hge : 1 ≤ inducedPathNum (⊥ : SimpleGraph Unit) := by
    apply le_inducedPathNum
    refine ⟨⟨fun _ => (), fun _ _ _ => Subsingleton.elim _ _⟩, ?_⟩
    intro i j
    have he : j = i := Subsingleton.elim _ _
    subst j
    simp
  exact ⟨hp, le_antisymm h hge⟩

/-- The single-vertex graph refutes the wording of Conjecture 137 without an order hypothesis. -/
theorem graffiti_pc_137_singleton :
    (⊥ : SimpleGraph Unit).Connected ∧
      ¬((4 : ℝ) / pathCoverNum (⊥ : SimpleGraph Unit)ᶜ ≤
        inducedPathNum (⊥ : SimpleGraph Unit)) := by
  refine ⟨Connected.mk ?_, ?_⟩
  · intro a b
    cases a
    cases b
    exact ⟨.nil⟩
  · rw [graffiti_pc_137_singleton_values.1, graffiti_pc_137_singleton_values.2]
    norm_num

end GraffitiPC
