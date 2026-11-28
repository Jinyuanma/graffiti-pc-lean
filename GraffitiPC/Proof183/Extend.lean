import GraffitiPC.Proof183.Bfs
import GraffitiPC.Tree

/-!
# Growing bipartite sets (DeLaViña–Waller)

`extend` is the greedy construction of DeLaViña and Waller in local form
(Lemma 2 of the paper): if `S` induces a bipartite graph and a connected set
`D` dominates `N[S]`, then some bipartite set and some connected dominating set
have the same difference of orders.

From it we obtain DeLaViña–Waller Theorem 4 (`gap_one`, i.e. `L_s + b ≥ n + 1`)
and the induced-claw case of their Theorem 5 (`gap_two_of_claw`, i.e.
`L_s + b ≥ n + 2`).
-/

namespace GraffitiPC

set_option linter.unusedSectionVars false

open Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

theorem Dominated.mono {D E : Finset V} {x : V} (h : Dominated G D x) (hDE : D ⊆ E) :
    Dominated G E x := by
  rcases h with h | ⟨y, hy, hxy⟩
  · exact Or.inl (hDE h)
  · exact Or.inr ⟨y, hDE hy, hxy⟩

/-- Maximal connected bipartite sets inside a region: every vertex of the
region adjacent to the set sees both colour classes. -/
theorem exists_max_bip (R K : Finset V) (hKR : K ⊆ R) (hK : ConnSet G K)
    (hKb : InducesBipartite G K) :
    ∃ B : Finset V, ∃ f : V → Bool, K ⊆ B ∧ B ⊆ R ∧ ConnSet G B ∧ Colors G f B ∧
      ∀ w ∈ R, w ∉ B → (∃ b ∈ B, G.Adj w b) →
        ∃ b₁ ∈ B, ∃ b₂ ∈ B, G.Adj w b₁ ∧ G.Adj w b₂ ∧ f b₁ ≠ f b₂ := by
  let F := R.powerset.filter fun B => K ⊆ B ∧ ConnSet G B ∧ InducesBipartite G B
  have hKF : K ∈ F := Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hKR, le_refl K, hK, hKb⟩
  obtain ⟨B, hBF, hmax⟩ := Finset.exists_max_image F Finset.card ⟨K, hKF⟩
  obtain ⟨hBR, hKB, hBc, f, hf⟩ := Finset.mem_filter.1 hBF
  refine ⟨B, f, hKB, Finset.mem_powerset.1 hBR, hBc, hf, ?_⟩
  intro w hwR hwB ⟨b₀, hb₀, hwb₀⟩
  by_contra hcon
  push_neg at hcon
  let f' : V → Bool := fun v => if v = w then !(f b₀) else f v
  have hf' : Colors G f' (insert w B) := by
    intro u hu v hv huv
    have mem : ∀ t, t ∈ insert w B → t ≠ w → t ∈ B := fun t ht htw =>
      (Finset.mem_insert.1 ht).resolve_left htw
    by_cases hu' : u = w <;> by_cases hv' : v = w
    · subst hu'; subst hv'; exact absurd huv (G.loopless _)
    · subst hu'
      have hvB := mem v hv hv'
      simp only [f', if_pos rfl, if_neg hv', hcon b₀ hb₀ v hvB hwb₀ huv]
      cases f b₀ <;> simp
    · subst hv'
      have huB := mem u hu hu'
      simp only [f', if_pos rfl, if_neg hu', hcon b₀ hb₀ u huB hwb₀ huv.symm]
      cases f b₀ <;> simp
    · simp only [f', if_neg hu', if_neg hv']
      exact hf u (mem u hu hu') v (mem v hv hv') huv
  have hins : insert w B ∈ F := by
    refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 ?_, ?_, hBc.cons hb₀ (Or.inr hwb₀),
      f', hf'⟩
    · exact Finset.insert_subset hwR (Finset.mem_powerset.1 hBR)
    · exact hKB.trans (Finset.subset_insert _ _)
  have := hmax _ hins
  rw [Finset.card_insert_of_not_mem hwB] at this
  omega

/-- After deleting a monochromatic set of leaves from a maximal set `B`, what is
left still dominates `N[B]` (within the region). -/
theorem dom_after_delete {R B Y : Finset V} {f : V → Bool}
    (hmax : ∀ w ∈ R, w ∉ B → (∃ b ∈ B, G.Adj w b) →
      ∃ b₁ ∈ B, ∃ b₂ ∈ B, G.Adj w b₁ ∧ G.Adj w b₂ ∧ f b₁ ≠ f b₂)
    (hmono : ∀ a ∈ Y, ∀ b ∈ Y, f a = f b) (hpar : ∀ y ∈ Y, ∃ z ∈ B \ Y, G.Adj y z)
    {v : V} (hv : InClosed G B v) (hvR : v ∉ B → v ∈ R) : Dominated G (B \ Y) v := by
  by_cases hvB : v ∈ B
  · by_cases hvY : v ∈ Y
    · obtain ⟨z, hz, hvz⟩ := hpar v hvY
      exact Or.inr ⟨z, hz, hvz⟩
    · exact Or.inl (Finset.mem_sdiff.2 ⟨hvB, hvY⟩)
  · have hadj : ∃ b ∈ B, G.Adj v b := hv.resolve_left hvB
    obtain ⟨b₁, hb₁, b₂, hb₂, h₁, h₂, hne⟩ := hmax v (hvR hvB) hvB hadj
    by_cases hY₁ : b₁ ∈ Y
    · by_cases hY₂ : b₂ ∈ Y
      · exact absurd (hmono b₁ hY₁ b₂ hY₂) hne
      · exact Or.inr ⟨b₂, Finset.mem_sdiff.2 ⟨hb₂, hY₂⟩, h₂⟩
    · exact Or.inr ⟨b₁, Finset.mem_sdiff.2 ⟨hb₁, hY₁⟩, h₁⟩

/-- The extension lemma: a local gap extends to a global one. -/
theorem extend (hG : G.Connected) : ∀ (m : ℕ) (S D : Finset V),
    (Finset.univ.filter fun x => ¬ InClosed G S x).card = m →
    S.Nonempty → InducesBipartite G S → D.Nonempty → ConnSet G D →
    (∀ x, InClosed G S x → Dominated G D x) →
    ∃ S' D' : Finset V, InducesBipartite G S' ∧ IsCDS G D' ∧
      D'.card + S.card ≤ S'.card + D.card := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro S D hm hSne hSb hDne hD hdom
  by_cases hall : ∀ x, InClosed G S x
  · exact ⟨S, D, hSb, ⟨hDne, hD, fun x => hdom x (hall x)⟩, le_of_eq (Nat.add_comm _ _)⟩
  push_neg at hall
  obtain ⟨x₀, hx₀⟩ := hall
  obtain ⟨s₀, hs₀⟩ := hSne
  obtain ⟨p⟩ := hG.preconnected s₀ x₀
  obtain ⟨q, x, hqx, hq, hx⟩ :=
    exists_boundary_edge (InClosed G S) p (Or.inl hs₀) hx₀
  let R := Finset.univ.filter fun v => ¬ InClosed G S v
  have hxR : x ∈ R := Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩
  obtain ⟨B, fB, hxB, hBR, hBc, hfB, hmax⟩ :=
    exists_max_bip R {x} (Finset.singleton_subset_iff.2 hxR) (connSet_singleton x)
      ⟨fun _ => true, fun u hu w hw h => by
        rw [Finset.mem_singleton] at hu hw; subst hu; subst hw
        exact absurd h (G.loopless _)⟩
  have hxB' : x ∈ B := hxB (Finset.mem_singleton_self x)
  have hBout : ∀ v ∈ B, ¬ InClosed G S v := fun v hv => (Finset.mem_filter.1 (hBR hv)).2
  have hdisj : Disjoint S B := by
    rw [Finset.disjoint_left]
    intro v hvS hvB
    exact hBout v hvB (Or.inl hvS)
  -- the union is bipartite
  obtain ⟨fS, hfS⟩ := hSb
  have hSBb : InducesBipartite G (S ∪ B) := by
    refine ⟨fun v => if v ∈ S then fS v else fB v, ?_⟩
    intro u hu w hw huw
    rcases Finset.mem_union.1 hu with hu | hu <;> rcases Finset.mem_union.1 hw with hw | hw
    · simp only [if_pos hu, if_pos hw]; exact hfS u hu w hw huw
    · exact absurd (Or.inr ⟨u, hu, huw.symm⟩) (hBout w hw)
    · exact absurd (Or.inr ⟨w, hw, huw⟩) (hBout u hu)
    · have hu' : u ∉ S := fun h => hBout u hu (Or.inl h)
      have hw' : w ∉ S := fun h => hBout w hw (Or.inl h)
      simp only [if_neg hu', if_neg hw']; exact hfB u hu w hw huw
  -- the measure decreases
  have hmono : ∀ v, InClosed G S v → InClosed G (S ∪ B) v := by
    rintro v (hv | ⟨s, hs, hvs⟩)
    · exact Or.inl (Finset.mem_union_left _ hv)
    · exact Or.inr ⟨s, Finset.mem_union_left _ hs, hvs⟩
  have hlt : (Finset.univ.filter fun v => ¬ InClosed G (S ∪ B) v).card < m := by
    rw [← hm]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨x, hxR, ?_⟩
      rw [Finset.mem_filter]
      exact fun h => h.2 (Or.inl (Finset.mem_union_right _ hxB'))
    · intro v hv
      rw [Finset.mem_filter] at hv ⊢
      exact ⟨hv.1, fun h => hv.2 (hmono v h)⟩
  have hcardSB : (S ∪ B).card = S.card + B.card := Finset.card_union_of_disjoint hdisj
  have hqD := hdom q hq
  have hDq : ConnSet G (insert q D) := hD.insert_dominated hqD
  -- vertices of `N[S ∪ B]` outside `N[S]` lie in `N[B]` and in the region
  have hsplit : ∀ v, InClosed G (S ∪ B) v → ¬ InClosed G S v → InClosed G B v ∧ v ∈ R := by
    intro v hv hvS
    refine ⟨?_, Finset.mem_filter.2 ⟨Finset.mem_univ _, hvS⟩⟩
    rcases hv with hv | ⟨s, hs, hvs⟩
    · rcases Finset.mem_union.1 hv with hv | hv
      · exact absurd (Or.inl hv) hvS
      · exact Or.inl hv
    · rcases Finset.mem_union.1 hs with hs | hs
      · exact absurd (Or.inr ⟨s, hs, hvs⟩) hvS
      · exact Or.inr ⟨s, hs, hvs⟩
  by_cases h1 : B.card = 1
  · -- `B = {x}`: add only `q`
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h1
    have hBx : B = {x} := by
      rw [ha] at hxB' ⊢; rw [Finset.mem_singleton] at hxB'; rw [hxB']
    have hdom' : ∀ v, InClosed G (S ∪ B) v → Dominated G (insert q D) v := by
      intro v hv
      by_cases hvS : InClosed G S v
      · exact (hdom v hvS).mono (Finset.subset_insert _ _)
      · obtain ⟨hvB, hvR⟩ := hsplit v hv hvS
        by_cases hvB' : v ∈ B
        · rw [hBx, Finset.mem_singleton] at hvB'
          subst hvB'
          exact Or.inr ⟨q, Finset.mem_insert_self _ _, hqx.symm⟩
        · obtain ⟨b₁, hb₁, b₂, hb₂, _, _, hne⟩ :=
            hmax v hvR hvB' (hvB.resolve_left hvB')
          rw [hBx, Finset.mem_singleton] at hb₁ hb₂
          exact absurd (hb₁.trans hb₂.symm ▸ rfl) hne
    obtain ⟨S', D', hS', hD', hc⟩ := ih _ hlt (S ∪ B) (insert q D) rfl
      ⟨s₀, Finset.mem_union_left _ hs₀⟩ hSBb ⟨q, Finset.mem_insert_self _ _⟩ hDq hdom'
    refine ⟨S', D', hS', hD', ?_⟩
    have := Finset.card_insert_le q D
    omega
  · -- delete a leaf `y ≠ x` of `B`
    have h2 : 2 ≤ B.card := by
      have := Finset.card_pos.2 ⟨x, hxB'⟩
      omega
    obtain ⟨y, hyB, hyx, hleaf⟩ := exists_leaf hBc hxB' h2
    have hyR : ∀ z ∈ B, z ≠ x → par G B x z ∉ ({y} : Finset V) := by
      intro z hz hzx
      rw [Finset.mem_singleton]
      exact hleaf z hz hzx
    have hBy : ConnSet G (B \ {y}) :=
      connSet_sdiff hBc hxB' (by rw [Finset.mem_singleton]; exact hyx.symm) hyR
    have hxBy : x ∈ B \ {y} := Finset.mem_sdiff.2 ⟨hxB', by
      rw [Finset.mem_singleton]; exact hyx.symm⟩
    have hpar : ∀ z ∈ ({y} : Finset V), ∃ w ∈ B \ {y}, G.Adj z w := by
      intro z hz
      rw [Finset.mem_singleton] at hz
      subst hz
      obtain ⟨hpB, hadj, _⟩ := par_spec hBc hxB' hyB hyx
      exact ⟨_, Finset.mem_sdiff.2 ⟨hpB, hyR z hyB hyx⟩, hadj⟩
    let D' := insert q D ∪ (B \ {y})
    have hD'c : ConnSet G D' :=
      hDq.union hBy (Finset.mem_insert_self _ _) hxBy (Or.inr hqx)
    have hdom' : ∀ v, InClosed G (S ∪ B) v → Dominated G D' v := by
      intro v hv
      by_cases hvS : InClosed G S v
      · exact (hdom v hvS).mono
          ((Finset.subset_insert _ _).trans Finset.subset_union_left)
      · obtain ⟨hvB, hvR⟩ := hsplit v hv hvS
        have := dom_after_delete (Y := {y}) hmax
          (fun a ha b hb => by rw [Finset.mem_singleton] at ha hb; rw [ha, hb]) hpar hvB
          (fun _ => hvR)
        exact this.mono Finset.subset_union_right
    obtain ⟨S', D'', hS', hD'', hc⟩ := ih _ hlt (S ∪ B) D' rfl
      ⟨s₀, Finset.mem_union_left _ hs₀⟩ hSBb ⟨q, Finset.mem_union_left _
        (Finset.mem_insert_self _ _)⟩ hD'c hdom'
    refine ⟨S', D'', hS', hD'', ?_⟩
    have e1 : D'.card ≤ (insert q D).card + (B \ {y}).card := Finset.card_union_le _ _
    have e2 := Finset.card_insert_le q D
    have e3 : (B \ {y}).card = B.card - 1 := by
      rw [Finset.card_sdiff (Finset.singleton_subset_iff.2 hyB), Finset.card_singleton]
    omega

/-- A local gap gives a global gap. -/
theorem gap_of_local (hG : G.Connected) {S D : Finset V} {k : ℕ} (hSne : S.Nonempty)
    (hSb : InducesBipartite G S) (hDne : D.Nonempty) (hD : ConnSet G D)
    (hdom : ∀ x, InClosed G S x → Dominated G D x) (hk : D.card + k ≤ S.card) :
    Gap G k := by
  obtain ⟨S', D', hS', hD', hc⟩ := extend hG _ S D rfl hSne hSb hDne hD hdom
  exact ⟨S', D', hS', hD', by omega⟩

/-- DeLaViña–Waller, Theorem 4: `L_s + b ≥ n + 1`. -/
theorem gap_one (hG : G.Connected) (hn : 2 ≤ Fintype.card V) : Gap G 1 := by
  obtain ⟨x₀⟩ := hG.nonempty
  obtain ⟨w, hw⟩ := exists_adj_of_connected hG hn x₀
  obtain ⟨B, f, hxB, -, hBc, hf, hmax⟩ :=
    exists_max_bip Finset.univ {x₀} (Finset.subset_univ _) (connSet_singleton x₀)
      ⟨fun _ => true, fun u hu w hw h => by
        rw [Finset.mem_singleton] at hu hw; subst hu; subst hw
        exact absurd h (G.loopless _)⟩
  have hx₀ : x₀ ∈ B := hxB (Finset.mem_singleton_self _)
  have h2 : 2 ≤ B.card := by
    by_contra hlt
    have h1 : B.card = 1 := by have := Finset.card_pos.2 ⟨x₀, hx₀⟩; omega
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h1
    rw [ha, Finset.mem_singleton] at hx₀
    subst hx₀
    have hwB : w ∉ B := by rw [ha, Finset.mem_singleton]; exact hw.ne.symm
    obtain ⟨b₁, hb₁, b₂, hb₂, _, _, hne⟩ :=
      hmax w (Finset.mem_univ _) hwB ⟨x₀, by rw [ha]; exact Finset.mem_singleton_self _, hw.symm⟩
    rw [ha, Finset.mem_singleton] at hb₁ hb₂
    exact hne (hb₁ ▸ hb₂ ▸ rfl)
  obtain ⟨y, hyB, hyx, hleaf⟩ := exists_leaf hBc hx₀ h2
  have hyR : ∀ z ∈ B, z ≠ x₀ → par G B x₀ z ∉ ({y} : Finset V) := by
    intro z hz hzx; rw [Finset.mem_singleton]; exact hleaf z hz hzx
  have hBy : ConnSet G (B \ {y}) :=
    connSet_sdiff hBc hx₀ (by rw [Finset.mem_singleton]; exact hyx.symm) hyR
  have hpar : ∀ z ∈ ({y} : Finset V), ∃ w ∈ B \ {y}, G.Adj z w := by
    intro z hz
    rw [Finset.mem_singleton] at hz
    subst hz
    obtain ⟨hpB, hadj, _⟩ := par_spec hBc hx₀ hyB hyx
    exact ⟨_, Finset.mem_sdiff.2 ⟨hpB, hyR z hyB hyx⟩, hadj⟩
  have e3 : (B \ {y}).card = B.card - 1 := by
    rw [Finset.card_sdiff (Finset.singleton_subset_iff.2 hyB), Finset.card_singleton]
  exact gap_of_local hG ⟨x₀, hx₀⟩ ⟨f, hf⟩
    ⟨x₀, Finset.mem_sdiff.2 ⟨hx₀, by rw [Finset.mem_singleton]; exact hyx.symm⟩⟩ hBy
    (fun v hv => dom_after_delete (Y := {y}) hmax
      (fun a ha b hb => by rw [Finset.mem_singleton] at ha hb; rw [ha, hb]) hpar hv
      (fun _ => Finset.mem_univ _))
    (by omega)

/-- An induced claw `K_{1,3}`. -/
def HasClaw (G : SimpleGraph V) : Prop :=
  ∃ c l₁ l₂ l₃ : V, G.Adj c l₁ ∧ G.Adj c l₂ ∧ G.Adj c l₃ ∧
    l₁ ≠ l₂ ∧ l₁ ≠ l₃ ∧ l₂ ≠ l₃ ∧ ¬ G.Adj l₁ l₂ ∧ ¬ G.Adj l₁ l₃ ∧ ¬ G.Adj l₂ l₃

/-- DeLaViña–Waller, Theorem 5 for local independence at least three:
an induced claw gives `L_s + b ≥ n + 2`. -/
theorem gap_two_of_claw (hG : G.Connected) (hclaw : HasClaw G) : Gap G 2 := by
  obtain ⟨c, l₁, l₂, l₃, h₁, h₂, h₃, n₁₂, n₁₃, n₂₃, a₁₂, a₁₃, a₂₃⟩ := hclaw
  let K : Finset V := insert l₃ (insert l₂ (insert l₁ {c}))
  have hKc : ConnSet G K :=
    ((((connSet_singleton c).cons (Finset.mem_singleton_self c) (Or.inr h₁.symm)).cons
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self c)) (Or.inr h₂.symm)).cons
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self c)))
      (Or.inr h₃.symm))
  have hKb : InducesBipartite G K := by
    refine ⟨fun v => decide (v = c), ?_⟩
    intro u hu w hw huw
    simp only [K, Finset.mem_insert, Finset.mem_singleton] at hu hw
    have hc₁ := h₁.ne; have hc₂ := h₂.ne; have hc₃ := h₃.ne
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd huw (G.loopless _)
      | exact absurd huw a₁₂ | exact absurd huw a₁₃ | exact absurd huw a₂₃
      | exact absurd huw.symm a₁₂ | exact absurd huw.symm a₁₃ | exact absurd huw.symm a₂₃
      | simp [hc₁, hc₂, hc₃, hc₁.symm, hc₂.symm, hc₃.symm]
  obtain ⟨B, f, hKB, -, hBc, hf, hmax⟩ := exists_max_bip Finset.univ K
    (Finset.subset_univ _) hKc hKb
  have hcB : c ∈ B := hKB (by simp [K])
  have hl₁ : l₁ ∈ B := hKB (by simp [K])
  have hl₂ : l₂ ∈ B := hKB (by simp [K])
  have hl₃ : l₃ ∈ B := hKB (by simp [K])
  obtain ⟨y₁, hy₁, hy₁c, ha₁, hp₁⟩ := exists_leaf_below hBc hcB hl₁ h₁
  obtain ⟨y₂, hy₂, hy₂c, ha₂, hp₂⟩ := exists_leaf_below hBc hcB hl₂ h₂
  obtain ⟨y₃, hy₃, hy₃c, ha₃, hp₃⟩ := exists_leaf_below hBc hcB hl₃ h₃
  -- two leaves of the same colour
  have pick : ∀ a b : V, a ∈ B → b ∈ B → a ≠ c → b ≠ c → a ≠ b → f a = f b →
      (∀ z ∈ B, z ≠ c → par G B c z ≠ a) → (∀ z ∈ B, z ≠ c → par G B c z ≠ b) →
      Gap G 2 := by
    intro a b ha hb hac hbc hab hfab hpa hpb
    let Y : Finset V := {a, b}
    have hcY : c ∉ Y := by simp [Y, hac.symm, hbc.symm]
    have hYR : ∀ z ∈ B, z ≠ c → par G B c z ∉ Y := by
      intro z hz hzc
      simp only [Y, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hpa z hz hzc, hpb z hz hzc⟩
    have hBY : ConnSet G (B \ Y) := connSet_sdiff hBc hcB hcY hYR
    have hpar : ∀ z ∈ Y, ∃ w ∈ B \ Y, G.Adj z w := by
      intro z hz
      have hzB : z ∈ B := by
        simp only [Y, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have hzc : z ≠ c := fun h => hcY (h ▸ hz)
      obtain ⟨hpB, hadj, _⟩ := par_spec hBc hcB hzB hzc
      exact ⟨_, Finset.mem_sdiff.2 ⟨hpB, hYR z hzB hzc⟩, hadj⟩
    have hmono : ∀ u ∈ Y, ∀ v ∈ Y, f u = f v := by
      intro u hu v hv
      simp only [Y, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp [hfab]
    have hYB : Y ⊆ B := by
      intro z hz
      simp only [Y, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hcard : (B \ Y).card + 2 = B.card := by
      rw [Finset.card_sdiff hYB, Finset.card_pair hab]
      have : Y.card ≤ B.card := Finset.card_le_card hYB
      rw [Finset.card_pair hab] at this
      omega
    exact gap_of_local hG ⟨c, hcB⟩ ⟨f, hf⟩ ⟨c, Finset.mem_sdiff.2 ⟨hcB, hcY⟩⟩ hBY
      (fun v hv => dom_after_delete hmax hmono hpar hv (fun _ => Finset.mem_univ _))
      (by omega)
  have d₁₂ : y₁ ≠ y₂ := fun h => n₁₂ (ha₁.symm.trans (h ▸ ha₂))
  have d₁₃ : y₁ ≠ y₃ := fun h => n₁₃ (ha₁.symm.trans (h ▸ ha₃))
  have d₂₃ : y₂ ≠ y₃ := fun h => n₂₃ (ha₂.symm.trans (h ▸ ha₃))
  by_cases e₁₂ : f y₁ = f y₂
  · exact pick y₁ y₂ hy₁ hy₂ hy₁c hy₂c d₁₂ e₁₂ hp₁ hp₂
  by_cases e₁₃ : f y₁ = f y₃
  · exact pick y₁ y₃ hy₁ hy₃ hy₁c hy₃c d₁₃ e₁₃ hp₁ hp₃
  have e₂₃ : f y₂ = f y₃ := by
    revert e₁₂ e₁₃; cases f y₁ <;> cases f y₂ <;> cases f y₃ <;> simp
  exact pick y₂ y₃ hy₂ hy₃ hy₂c hy₃c d₂₃ e₂₃ hp₂ hp₃

end GraffitiPC
