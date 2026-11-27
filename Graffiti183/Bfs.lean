import Graffiti183.Sets

/-!
# Breadth-first search trees inside a connected set

For a connected set `B` with root `c` we measure the length `bd z` of a shortest
walk from `c` to `z` inside `B` and pick a parent one step closer to the root.
Deleting vertices that are nobody's parent keeps `B` connected, and each
deleted vertex stays adjacent to its parent.  A farthest vertex is such a leaf,
and every branch below a neighbour of the root contains one.
-/

namespace Graffiti183

set_option linter.unusedSectionVars false

open Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- The last step of a walk of positive length. -/
theorem exists_penultimate : ∀ {u v : V} (p : G.Walk u v), 0 < p.length →
    ∃ w, ∃ q : G.Walk u w, G.Adj w v ∧ q.length + 1 = p.length ∧
      ∀ x ∈ q.support, x ∈ p.support
  | _, _, .nil, h => absurd h (lt_irrefl 0)
  | _, _, .cons h .nil, _ => ⟨_, .nil, h, rfl, by
      intro x hx
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
      simp [hx]⟩
  | _, _, .cons h (.cons h' q), _ => by
      obtain ⟨w, q', hw, hl, hs⟩ := exists_penultimate (.cons h' q) (by simp)
      refine ⟨w, .cons h q', hw, ?_, ?_⟩
      · simp only [SimpleGraph.Walk.length_cons] at hl ⊢
        omega
      · intro x hx
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
        rw [SimpleGraph.Walk.support_cons, List.mem_cons]
        rcases hx with rfl | hx
        · exact Or.inl rfl
        · exact Or.inr (hs x hx)

section BFS

variable (G) (B : Finset V) (c : V)

/-- `z` is reached from the root by a walk of length `k` inside `B`. -/
def ReachIn (z : V) (k : ℕ) : Prop :=
  ∃ p : G.Walk c z, WalkIn B p ∧ p.length = k

/-- Length of a shortest walk inside `B` from the root. -/
noncomputable def bd (z : V) : ℕ :=
  if h : ∃ k, ReachIn G B c z k then Nat.find h else 0

/-- `y` is a valid parent of `z`: a neighbour in `B` one step closer to the root. -/
def ParentOK (z y : V) : Prop :=
  y ∈ B ∧ G.Adj z y ∧ bd G B c y + 1 = bd G B c z

/-- The chosen parent (the root itself whenever possible). -/
noncomputable def par (z : V) : V :=
  if ParentOK G B c z c then c
  else if h : ∃ y, ParentOK G B c z y then Classical.choose h else z

/-- The ancestor of `z` at distance one from the root. -/
noncomputable def anc (z : V) : V :=
  (par G B c)^[bd G B c z - 1] z

end BFS

variable {B : Finset V} {c : V}

theorem bd_spec (hB : ConnSet G B) (hc : c ∈ B) {z : V} (hz : z ∈ B) :
    ReachIn G B c z (bd G B c z) := by
  have h : ∃ k, ReachIn G B c z k := by
    obtain ⟨p, hp⟩ := hB c hc z hz
    exact ⟨p.length, p, hp, rfl⟩
  unfold bd
  rw [dif_pos h]
  exact Nat.find_spec h

theorem bd_le {z : V} (p : G.Walk c z) (hp : WalkIn B p) : bd G B c z ≤ p.length := by
  have h : ∃ k, ReachIn G B c z k := ⟨p.length, p, hp, rfl⟩
  unfold bd
  rw [dif_pos h]
  exact Nat.find_min' h ⟨p, hp, rfl⟩

theorem bd_root (hc : c ∈ B) : bd G B c c = 0 := by
  have := bd_le (G := G) (B := B) (SimpleGraph.Walk.nil : G.Walk c c) (walkIn_nil hc)
  simpa using this

theorem eq_root_of_bd_eq_zero (hB : ConnSet G B) (hc : c ∈ B) {z : V} (hz : z ∈ B)
    (h : bd G B c z = 0) : z = c := by
  obtain ⟨p, _, hl⟩ := bd_spec hB hc hz
  rw [h] at hl
  exact (SimpleGraph.Walk.eq_of_length_eq_zero hl).symm

theorem bd_pos (hB : ConnSet G B) (hc : c ∈ B) {z : V} (hz : z ∈ B) (hzc : z ≠ c) :
    0 < bd G B c z := by
  by_contra h
  exact hzc (eq_root_of_bd_eq_zero hB hc hz (by omega))

theorem bd_adj (hB : ConnSet G B) (hc : c ∈ B) {u w : V} (hu : u ∈ B) (hw : w ∈ B)
    (h : G.Adj u w) : bd G B c w ≤ bd G B c u + 1 := by
  obtain ⟨p, hp, hl⟩ := bd_spec hB hc hu
  have hq : WalkIn B (p.concat h) := by
    intro x hx
    rw [SimpleGraph.Walk.support_concat, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hp x hx
    · exact hw
  have := bd_le (p.concat h) hq
  rw [SimpleGraph.Walk.length_concat] at this
  omega

theorem exists_parentOK (hB : ConnSet G B) (hc : c ∈ B) {z : V} (hz : z ∈ B) (hzc : z ≠ c) :
    ∃ y, ParentOK G B c z y := by
  obtain ⟨p, hp, hl⟩ := bd_spec hB hc hz
  have hpos := bd_pos hB hc hz hzc
  obtain ⟨w, q, hw, hql, hqs⟩ := exists_penultimate p (by omega)
  have hqB : WalkIn B q := fun x hx => hp x (hqs x hx)
  have hwB : w ∈ B := walkIn_end hqB
  have h1 := bd_le q hqB
  have h2 := bd_adj hB hc hwB hz hw
  exact ⟨w, hwB, hw.symm, by omega⟩

theorem par_spec (hB : ConnSet G B) (hc : c ∈ B) {z : V} (hz : z ∈ B) (hzc : z ≠ c) :
    ParentOK G B c z (par G B c z) := by
  unfold par
  split_ifs with h1 h2
  · exact h1
  · exact Classical.choose_spec h2
  · exact absurd (exists_parentOK hB hc hz hzc) h2

theorem bd_eq_one (hc : c ∈ B) {l : V} (hl : l ∈ B) (hlc : G.Adj c l) (hB : ConnSet G B) :
    bd G B c l = 1 := by
  have h1 := bd_adj hB hc hc hl hlc
  rw [bd_root hc] at h1
  have h2 := bd_pos hB hc hl hlc.ne.symm
  omega

theorem par_of_adj_root (hB : ConnSet G B) (hc : c ∈ B) {l : V} (hl : l ∈ B)
    (hlc : G.Adj c l) : par G B c l = c := by
  unfold par
  rw [if_pos ⟨hc, hlc.symm, by rw [bd_root hc, bd_eq_one hc hl hlc hB]⟩]

/-- Deleting vertices that are nobody's parent: every remaining vertex walks
to the root through remaining vertices. -/
theorem walk_to_root (hB : ConnSet G B) (hc : c ∈ B) {R : Finset V} (hRc : c ∉ R)
    (hR : ∀ z ∈ B, z ≠ c → par G B c z ∉ R) :
    ∀ u ∈ B \ R, ∃ p : G.Walk u c, WalkIn (B \ R) p := by
  intro u
  induction hk : bd G B c u using Nat.strong_induction_on generalizing u with
  | _ k ih =>
    intro hu
    have huB := (Finset.mem_sdiff.1 hu).1
    by_cases huc : u = c
    · subst huc
      exact ⟨SimpleGraph.Walk.nil, walkIn_nil hu⟩
    · obtain ⟨hpB, hadj, hbd⟩ := par_spec hB hc huB huc
      have hpR := hR u huB huc
      have hpmem : par G B c u ∈ B \ R := Finset.mem_sdiff.2 ⟨hpB, hpR⟩
      obtain ⟨p, hp⟩ := ih (bd G B c (par G B c u)) (by omega) _ rfl hpmem
      exact ⟨SimpleGraph.Walk.cons hadj p, walkIn_cons hadj hu hp⟩

theorem connSet_sdiff (hB : ConnSet G B) (hc : c ∈ B) {R : Finset V} (hRc : c ∉ R)
    (hR : ∀ z ∈ B, z ≠ c → par G B c z ∉ R) : ConnSet G (B \ R) :=
  connSet_of_root (walk_to_root hB hc hRc hR)

/-- Some vertex other than the root is nobody's parent. -/
theorem exists_leaf (hB : ConnSet G B) (hc : c ∈ B) (h2 : 2 ≤ B.card) :
    ∃ y ∈ B, y ≠ c ∧ ∀ z ∈ B, z ≠ c → par G B c z ≠ y := by
  have hne : (B.erase c).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hc]
    omega
  obtain ⟨y, hy, hmax⟩ := Finset.exists_max_image (B.erase c) (bd G B c) hne
  obtain ⟨hyc, hyB⟩ := Finset.mem_erase.1 hy
  refine ⟨y, hyB, hyc, fun z hz hzc heq => ?_⟩
  have := (par_spec hB hc hz hzc).2.2
  rw [heq] at this
  have := hmax z (Finset.mem_erase.2 ⟨hzc, hz⟩)
  omega

theorem iterate_par (hB : ConnSet G B) (hc : c ∈ B) :
    ∀ k z, z ∈ B → k ≤ bd G B c z →
      (par G B c)^[k] z ∈ B ∧ bd G B c ((par G B c)^[k] z) + k = bd G B c z := by
  intro k
  induction k with
  | zero => intro z hz _; exact ⟨hz, by simp⟩
  | succ k ih =>
    intro z hz hk
    obtain ⟨hwB, hwbd⟩ := ih z hz (by omega)
    rw [Function.iterate_succ_apply']
    have hwc : (par G B c)^[k] z ≠ c := by
      intro h
      rw [h, bd_root hc] at hwbd
      omega
    obtain ⟨hpB, _, hpbd⟩ := par_spec hB hc hwB hwc
    exact ⟨hpB, by omega⟩

theorem anc_par (hB : ConnSet G B) (hc : c ∈ B) {z : V} (hz : z ∈ B)
    (h2 : 2 ≤ bd G B c z) : anc G B c (par G B c z) = anc G B c z := by
  have hzc : z ≠ c := by
    intro h; rw [h, bd_root hc] at h2; omega
  obtain ⟨_, _, hpbd⟩ := par_spec hB hc hz hzc
  unfold anc
  have he : bd G B c z - 1 = (bd G B c (par G B c z) - 1) + 1 := by omega
  rw [he, Function.iterate_succ_apply]

theorem anc_of_bd_one {z : V} (h : bd G B c z = 1) : anc G B c z = z := by
  unfold anc
  rw [h]
  rfl

/-- Every neighbour of the root lies above a leaf of its own branch. -/
theorem exists_leaf_below (hB : ConnSet G B) (hc : c ∈ B) {l : V} (hl : l ∈ B)
    (hlc : G.Adj c l) :
    ∃ y ∈ B, y ≠ c ∧ anc G B c y = l ∧ ∀ z ∈ B, z ≠ c → par G B c z ≠ y := by
  let Br := B.filter fun z => z ≠ c ∧ anc G B c z = l
  have hlBr : l ∈ Br := Finset.mem_filter.2
    ⟨hl, hlc.ne.symm, anc_of_bd_one (bd_eq_one hc hl hlc hB)⟩
  obtain ⟨y, hy, hmax⟩ := Finset.exists_max_image Br (bd G B c) ⟨l, hlBr⟩
  obtain ⟨hyB, hyc, hya⟩ := Finset.mem_filter.1 hy
  refine ⟨y, hyB, hyc, hya, fun z hz hzc heq => ?_⟩
  have hzbd := (par_spec hB hc hz hzc).2.2
  rw [heq] at hzbd
  have hypos := bd_pos hB hc hyB hyc
  have hza : anc G B c z = l := by
    rw [← anc_par hB hc hz (by omega), heq, hya]
  have := hmax z (Finset.mem_filter.2 ⟨hz, hzc, hza⟩)
  omega

end Graffiti183
