import GraffitiPC.TotalDomination.ForestColor

/-! A support-vertex bound for total domination in non-star trees. -/

namespace GraffitiPC

open SimpleGraph

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The non-leaf neighbors of one vertex. -/
def nonLeafNeighbors [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  Finset.univ.filter fun w => G.Adj v w ∧ w ∉ leaves G

/-- The isolated support vertices having exactly one non-leaf neighbor. -/
def isolatedSupportsWithOneNonLeafNeighbor [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset V :=
  (isolatedSupports G).filter fun v => (nonLeafNeighbors G v).card = 1

namespace TotalDomination

theorem leaf_unique {v a b : V} (hv : v ∈ leaves G) (ha : G.Adj v a) (hb : G.Adj v b) :
    a = b := by
  have hdeg : G.degree v = 1 := (Finset.mem_filter.mp hv).2
  have hcard : (G.neighborFinset v).card ≤ 1 := by rw [card_neighborFinset_eq_degree, hdeg]
  exact Finset.card_le_one.mp hcard _ ((G.mem_neighborFinset _ _).2 ha)
    _ ((G.mem_neighborFinset _ _).2 hb)

omit [Fintype V] [DecidableRel G.Adj] in
private theorem closed_set_eq_univ (hG : G.Connected) {S : Set V} {v : V}
    (hv : v ∈ S) (hS : ∀ ⦃a b⦄, a ∈ S → G.Adj a b → b ∈ S) : S = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  have walk {a b : V} (p : G.Walk a b) (ha : a ∈ S) : b ∈ S := by
    induction p with
    | nil => exact ha
    | cons h _ ih => exact ih (hS ha h)
  obtain ⟨p⟩ := hG v x
  exact walk p hv

private theorem leaf_support_disjoint (hG : G.Connected) (hn : 3 ≤ Fintype.card V) :
    Disjoint (leaves G) (supports G) := by
  classical
  apply Finset.disjoint_left.mpr
  intro v hl hs
  obtain ⟨a, ha, hva⟩ := (Finset.mem_filter.mp hs).2
  have he := closed_set_eq_univ hG (S := ({v, a} : Finset V)) (v := v)
    (by simp) (by
      intro x y hx hxy
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (leaf_unique hl hxy hva))
      · obtain rfl := Finset.mem_singleton.mp hx
        rw [leaf_unique ha hxy hva.symm]
        simp)
  have hU : ({v, a} : Finset V) = Finset.univ := by
    exact Finset.coe_injective (by simpa using he)
  have hcard := congrArg Finset.card hU
  rw [Finset.card_pair hva.ne, Finset.card_univ] at hcard
  omega

private theorem nonLeafNeighbors_nonempty [DecidableEq V] (hG : G.Connected)
    (hNoStar : ¬ ∃ v, ∀ w ≠ v, G.Adj v w) (v : V) :
    (nonLeafNeighbors G v).Nonempty := by
  classical
  apply Classical.byContradiction
  intro h
  have hl (u : V) (hu : G.Adj v u) : u ∈ leaves G := by
    by_cases hlu : u ∈ leaves G
    · exact hlu
    · exact (h ⟨u, by simp [nonLeafNeighbors, hu, hlu]⟩).elim
  have he := closed_set_eq_univ hG (S := {u | u = v ∨ G.Adj v u}) (v := v)
    (Or.inl rfl) (by
      intro a b ha hab
      rcases ha with rfl | hva
      · exact Or.inr hab
      · exact Or.inl (leaf_unique (hl _ hva) hab hva.symm))
  exact hNoStar ⟨v, fun w hw => by
    have hmem : w ∈ {u | u = v ∨ G.Adj v u} := he ▸ Set.mem_univ w
    exact hmem.resolve_left hw⟩

end TotalDomination

open TotalDomination

/-- The sharpened support bound for a non-star tree. The non-star hypothesis
rules out a vertex adjacent to every other vertex. The bound is written with
the leaf count on the left to avoid truncated subtraction. -/
theorem totalDominationNumber_support_bound [DecidableEq V] (hT : G.IsTree) (hn : 3 ≤ Fintype.card V)
    (hNoStar : ¬ ∃ v, ∀ w ≠ v, G.Adj v w) :
    2 * totalDominationNumber G + (leaves G).card ≤
      Fintype.card V + (supports G).card + (isolatedSupportsWithOneNonLeafNeighbor G).card := by
  classical
  let L := leaves G
  let S := supports G
  let I := isolatedSupports G
  let Q := isolatedSupportsWithOneNonLeafNeighbor G
  let W := Finset.univ \ (L ∪ S)
  have hdis := leaf_support_disjoint hT.isConnected hn
  have hpart : W.card + (L.card + S.card) = Fintype.card V := by
    unfold W
    rw [← Finset.card_union_of_disjoint hdis,
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ]
  have hiso {v : V} : v ∈ I ↔ v ∈ S ∧ ∀ w ∈ S, ¬G.Adj v w := by
    simp only [I, S, isolatedSupports, Finset.mem_filter]
  have hq {v : V} : v ∈ Q ↔ v ∈ I ∧ (nonLeafNeighbors G v).card = 1 := by
    simp only [Q, I, isolatedSupportsWithOneNonLeafNeighbor, Finset.mem_filter]
  have hN {v w : V} : w ∈ nonLeafNeighbors G v ↔ G.Adj v w ∧ w ∉ L := by
    simp [nonLeafNeighbors, L]
  have hnbr {v w : V} (hv : v ∈ I) (hw : w ∈ nonLeafNeighbors G v) : w ∈ W := by
    have h := hN.mp hw
    have hnot : w ∉ S := fun hwS => (hiso.mp hv).2 w hwS h.1
    simp [W, h.2, hnot]
  have hW {x : V} : x ∈ W ↔ x ∉ L ∧ x ∉ S := by simp [W]
  have hp : ∀ v : V, v ∈ Q → ∃ w, w ∈ W ∧ G.Adj v w := by
    intro v hv
    obtain ⟨w, hw⟩ := nonLeafNeighbors_nonempty hT.isConnected hNoStar v
    exact ⟨w, hnbr (hq.mp hv).1 hw, (hN.mp hw).1⟩
  have hchoice : ∀ v : V, ∃ w, v ∈ Q → w ∈ W ∧ G.Adj v w := by
    intro v
    by_cases hv : v ∈ Q
    · obtain ⟨w, hw⟩ := hp v hv
      exact ⟨w, fun _ => hw⟩
    · exact ⟨v, fun h => (hv h).elim⟩
  choose f hf using hchoice
  let R := Q.image f
  have hR : R ⊆ W := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    exact (hf v hv).1
  have Rcard : R.card ≤ Q.card := Finset.card_image_le
  let W₀ := W.filter fun v => ∀ w ∈ S, ¬G.Adj v w
  let X := (W₀ ∪ (I \ Q)).filter fun v => ∀ w ∈ R, ¬G.Adj v w
  let A := (W ∪ I) \ R
  have hxW {x y : V} (hw : x ∈ W₀) (hy : G.Adj x y) : y ∈ W := by
    have h := (Finset.mem_filter.mp hw)
    refine hW.mpr ⟨?_, fun hS => h.2 _ hS hy⟩
    intro hL
    exact (hW.mp h.1).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hL, hy⟩)
  have hxA {x : V} (hx : x ∈ X) : x ∈ A := by
    have hs := Finset.mem_filter.mp hx
    have hu : x ∈ W ∪ I := by
      rcases Finset.mem_union.mp hs.1 with hw | hi
      · exact Finset.mem_union_left _ (Finset.mem_filter.mp hw).1
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mp hi).1
    -- Only members of R that have support neighbors lie outside W₀.
    have hxR : x ∉ R := by
      intro hr
      obtain ⟨v, hv, he⟩ := Finset.mem_image.mp hr
      have hs' := (hiso.mp (hq.mp hv).1).1
      have hadj : G.Adj x v := he ▸ (hf v hv).2.symm
      rcases Finset.mem_union.mp hs.1 with hw | hi
      · exact (Finset.mem_filter.mp hw).2 v hs' hadj
      · exact (hW.mp (hR hr)).2 (hiso.mp (Finset.mem_sdiff.mp hi).1).1
    exact Finset.mem_sdiff.mpr ⟨hu, hxR⟩
  have hxNeighbor {x y : V} (hx : x ∈ X) (hy : y ∈ A) (hadj : G.Adj x y) : y ∈ W := by
    rcases Finset.mem_union.mp (Finset.mem_filter.mp hx).1 with hw | hi
    · exact hxW hw hadj
    · rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hy).1 with hw | hs
      · exact hw
      · exact ((hiso.mp (Finset.mem_sdiff.mp hi).1).2 y (hiso.mp hs).1 hadj).elim
  have htwo : ∀ x ∈ X, TwoNeighbors G A x := by
    intro x hx
    have hs := Finset.mem_filter.mp hx
    have hg : ∃ u v, G.Adj x u ∧ G.Adj x v ∧ u ∈ W ∧ v ∈ W ∧ u ≠ v := by
      rcases Finset.mem_union.mp hs.1 with hw | hi
      · have hdeg : 2 ≤ (G.neighborFinset x).card := by
          have hd : G.degree x ≠ 1 := fun h => (hW.mp (Finset.mem_filter.mp hw).1).1
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          obtain ⟨u, hu⟩ := exists_adj_of_connected hT.isConnected (by omega : 2 ≤ Fintype.card V) x
          have hpos := Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset _ _).2 hu⟩
          rw [card_neighborFinset_eq_degree] at *
          omega
        obtain ⟨u, hu, v, hv, hne⟩ := Finset.one_lt_card.mp hdeg
        have ha := (G.mem_neighborFinset _ _).1 hu
        have hb := (G.mem_neighborFinset _ _).1 hv
        exact ⟨u, v, ha, hb, hxW hw ha, hxW hw hb, hne⟩
      · obtain ⟨hiI, hiQ⟩ := Finset.mem_sdiff.mp hi
        have hp := Finset.card_pos.mpr (nonLeafNeighbors_nonempty hT.isConnected hNoStar x)
        have hne : (nonLeafNeighbors G x).card ≠ 1 := fun h => hiQ (hq.mpr ⟨hiI, h⟩)
        obtain ⟨u, hu, v, hv, hne'⟩ := Finset.one_lt_card.mp (by omega : 1 < (nonLeafNeighbors G x).card)
        exact ⟨u, v, (hN.mp hu).1, (hN.mp hv).1,
          hnbr hiI hu, hnbr hiI hv, hne'⟩
    obtain ⟨u, v, hu, hv, huW, hvW, hne⟩ := hg
    exact ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ huW, fun h => hs.2 _ h hu⟩,
      v, Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hvW, fun h => hs.2 _ h hv⟩,
      hu, hv, hne⟩
  obtain ⟨Y, hY, hcover, hcost⟩ := forest_half hT.IsAcyclic A X W (fun _ => hxA) htwo
  let D := S ∪ R ∪ (Y ∩ W)
  have hDs : S ⊆ D := fun _ hs => Finset.mem_union_left _ (Finset.mem_union_left _ hs)
  have hDr : R ⊆ D := fun _ hs => Finset.mem_union_left _ (Finset.mem_union_right _ hs)
  have hDy : Y ∩ W ⊆ D := fun _ hs => Finset.mem_union_right _ hs
  have hremaining (x : V) (hx : x ∈ W₀ ∪ (I \ Q)) : ∃ y ∈ D, G.Adj x y := by
    by_cases hh : x ∈ X
    · obtain ⟨y, hy, ha⟩ := hcover x hh
      exact ⟨y, hDy (Finset.mem_inter.mpr ⟨hy, hxNeighbor hh (hY hy) ha⟩), ha⟩
    · have he : ¬∀ w ∈ R, ¬G.Adj x w := fun h => hh (Finset.mem_filter.mpr ⟨hx, h⟩)
      push_neg at he
      obtain ⟨y, hy, ha⟩ := he
      exact ⟨y, hDr hy, ha⟩
  have hD : IsTotalDominating G D := by
    intro x
    by_cases hxL : x ∈ L
    · obtain ⟨w, hw⟩ := exists_adj_of_connected hT.isConnected (by omega : 2 ≤ Fintype.card V) x
      exact ⟨w, hDs (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hxL, hw.symm⟩), hw⟩
    by_cases hxS : x ∈ S
    · by_cases hxI : x ∈ I
      · by_cases hxQ : x ∈ Q
        · exact ⟨f x, hDr (Finset.mem_image_of_mem f hxQ), (hf x hxQ).2⟩
        · exact hremaining x (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxI, hxQ⟩))
      · have he : ¬∀ w ∈ S, ¬G.Adj x w := fun hh => hxI (hiso.mpr ⟨hxS, hh⟩)
        push_neg at he
        obtain ⟨w, hw, ha⟩ := he
        exact ⟨w, hDs hw, ha⟩
    · have hw : x ∈ W := hW.mpr ⟨hxL, hxS⟩
      by_cases hx₀ : x ∈ W₀
      · exact hremaining x (Finset.mem_union_left _ hx₀)
      · have he : ¬∀ w ∈ S, ¬G.Adj x w := fun hh => hx₀ (Finset.mem_filter.mpr ⟨hw, hh⟩)
        push_neg at he
        obtain ⟨v, hv, ha⟩ := he
        exact ⟨v, hDs hv, ha⟩
  have hc : (A ∩ W).card + R.card = W.card := by
    have he : A ∩ W = W \ R := by ext x; simp [A]; tauto
    rw [he, Finset.card_sdiff_add_card_eq_card hR]
  have hd : D.card ≤ S.card + R.card + (Y ∩ W).card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  have hmin := totalDominationNumber_le_card hD
  change 2 * totalDominationNumber G + L.card ≤ Fintype.card V + S.card + Q.card
  omega

end GraffitiPC
