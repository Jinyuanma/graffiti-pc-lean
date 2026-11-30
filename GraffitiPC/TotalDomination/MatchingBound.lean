import GraffitiPC.TotalDomination.DegreeTwoSupports
import GraffitiPC.TotalDomination.WellTotal

/-! The degree-two matching condition in WOW II 326. -/

namespace GraffitiPC

open SimpleGraph
open TotalDomination

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private def edgesWithin (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset ∩ S.sym2

private def neighborsWithin (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : V) :
    Finset V := S.filter fun w => G.Adj v w

private theorem mem_edgesWithin {S : Finset V} {u v : V} :
    s(u, v) ∈ edgesWithin G S ↔ G.Adj u v ∧ u ∈ S ∧ v ∈ S := by
  simp [edgesWithin]

omit [Fintype V] [DecidableEq V] in
private theorem mem_neighborsWithin {S : Finset V} {u v : V} :
    v ∈ neighborsWithin G S u ↔ v ∈ S ∧ G.Adj u v := Finset.mem_filter

omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem matchingNumber_le_of_witness {M : G.Subgraph} (_hM : M.IsMatching) :
    Nat.card M.verts / 2 ≤ matchingNumber G := by
  unfold matchingNumber
  apply le_csSup
  · use Fintype.card V / 2
    rintro _ ⟨N, _, rfl⟩
    apply Nat.div_le_div_right
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  · exact ⟨M, _hM, rfl⟩

private theorem incident_card (S : Finset V) {u : V} (hu : u ∈ S) :
    ((edgesWithin G S).filter fun e => u ∈ e).card = (neighborsWithin G S u).card := by
  classical
  let f := fun v : V => s(u, v)
  have hinj : Function.Injective f := by
    intro v w h
    rcases Sym2.eq_iff.mp h with h' | h'
    · exact h'.2
    · exact h'.2.trans h'.1
  have he : ((edgesWithin G S).filter fun e => u ∈ e) = (neighborsWithin G S u).image f := by
    ext e
    induction e using Sym2.inductionOn with
    | hf a b =>
      rw [Finset.mem_filter, mem_edgesWithin]
      simp only [Sym2.mem_iff, Finset.mem_image, mem_neighborsWithin, f, Sym2.eq_iff]
      constructor
      · rintro ⟨⟨ha, haS, hbS⟩, rfl | rfl⟩
        · exact ⟨b, ⟨hbS, ha⟩, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨a, ⟨haS, ha.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
      · rintro ⟨v, ⟨hv, hadj⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact ⟨⟨hadj, hu, hv⟩, Or.inl rfl⟩
        · exact ⟨⟨hadj.symm, hv, hu⟩, Or.inr rfl⟩
  rw [he, Finset.card_image_of_injective _ hinj]

private theorem removed_edges_bound (S : Finset V) {u v : V}
    (hu : u ∈ S) (hv : v ∈ S) (hadj : G.Adj u v) :
    (edgesWithin G S).card + 1 ≤ (edgesWithin G (S.erase u |>.erase v)).card +
      (neighborsWithin G S u).card + (neighborsWithin G S v).card := by
  classical
  let I := (edgesWithin G S).filter fun e => u ∈ e
  let J := (edgesWithin G S).filter fun e => v ∈ e
  have he : (edgesWithin G S) \ (I ∪ J) = edgesWithin G (S.erase u |>.erase v) := by
    ext e
    induction e using Sym2.inductionOn with
    | hf a b =>
      simp [I, J, mem_edgesWithin, Sym2.mem_iff, Finset.mem_erase, eq_comm]
      tauto
  have hsub : I ∪ J ⊆ edgesWithin G S :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hdecomp := Finset.card_sdiff_add_card_eq_card hsub
  rw [he] at hdecomp
  have hIJ : 1 ≤ (I ∩ J).card := by
    have h := mem_edgesWithin.mpr ⟨hadj, hu, hv⟩
    exact Finset.card_pos.mpr ⟨s(u, v), by simp [I, J, h, Sym2.mem_iff]⟩
  have hcard := Finset.card_union_add_card_inter I J
  have hI : I.card = (neighborsWithin G S u).card := incident_card S hu
  have hJ : J.card = (neighborsWithin G S v).card := incident_card S hv
  omega

omit [DecidableRel G.Adj] in
private theorem matching_sup_edge {M : G.Subgraph} {u v : V}
    (hm : M.IsMatching) (hu : u ∉ M.verts) (hv : v ∉ M.verts) (ha : G.Adj u v) :
    let N := M ⊔ G.subgraphOfAdj ha
    N.IsMatching ∧ Nat.card N.verts = Nat.card M.verts + 2 := by
  classical
  intro N
  have hd : Disjoint M.verts (G.subgraphOfAdj ha).verts := by
    rw [SimpleGraph.subgraphOfAdj_verts, Set.disjoint_left]
    intro x hx hx'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx'
    rcases hx' with rfl | rfl
    · exact hu hx
    · exact hv hx
  have hM := hm.sup (Subgraph.IsMatching.subgraphOfAdj ha) (by
    rw [hm.support_eq_verts, (Subgraph.IsMatching.subgraphOfAdj ha).support_eq_verts]
    exact hd)
  refine ⟨hM, ?_⟩
  have he : ((G.subgraphOfAdj ha).verts).toFinset = {u, v} := by
    ext x
    simp
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Set.toFinset_card,
    ← Set.toFinset_card, show N.verts = M.verts ∪ (G.subgraphOfAdj ha).verts from rfl,
    Set.toFinset_union, Finset.card_union_of_disjoint (Set.disjoint_toFinset.mpr hd),
    he, Finset.card_pair ha.ne]

private theorem sparse_matching (S : Finset V)
    (hdeg : ∀ v ∈ S, (neighborsWithin G S v).card ≤ 2)
    (htri : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, G.Adj a b → G.Adj b c → ¬G.Adj a c) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.verts ⊆ (S : Set V) ∧
      2 * (edgesWithin G S).card ≤ 3 * Nat.card M.verts ∧
      ((edgesWithin G S).Nonempty → 2 * (edgesWithin G S).card < 3 * Nat.card M.verts) := by
  classical
  induction hk : S.card using Nat.strong_induction_on generalizing S with
  | h k ih =>
    by_cases he : (edgesWithin G S).Nonempty
    · have hpick : ∃ u v, u ∈ S ∧ v ∈ S ∧ G.Adj u v ∧
          ((∃ x ∈ S, (neighborsWithin G S x).card = 1) →
            (neighborsWithin G S u).card = 1) := by
        by_cases h : ∃ x ∈ S, (neighborsWithin G S x).card = 1
        · obtain ⟨u, hu, h1⟩ := h
          obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (neighborsWithin G S u).card)
          exact ⟨u, v, hu, (mem_neighborsWithin.mp hv).1, (mem_neighborsWithin.mp hv).2, fun _ => h1⟩
        · obtain ⟨e, hm⟩ := he
          induction e using Sym2.inductionOn with
          | hf u v =>
            obtain ⟨ha, hu, hv⟩ := mem_edgesWithin.mp hm
            exact ⟨u, v, hu, hv, ha, fun h' => (h h').elim⟩
      obtain ⟨u, v, hu, hv, ha, hp⟩ := hpick
      let R := S.erase u |>.erase v
      have hRS : R ⊆ S := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      have hlt : R.card < k := by
        rw [← hk]
        exact (Finset.card_le_card (Finset.erase_subset _ _)).trans_lt
          (Finset.card_erase_lt_of_mem hu)
      obtain ⟨M, hM, hMS, hcle, hclt⟩ := ih _ hlt R
        (fun x hx => (Finset.card_le_card fun y hy =>
          mem_neighborsWithin.mpr ⟨hRS (mem_neighborsWithin.mp hy).1, (mem_neighborsWithin.mp hy).2⟩).trans
          (hdeg x (hRS hx)))
        (fun a ha b hb c hc => htri a (hRS ha) b (hRS hb) c (hRS hc)) rfl
      have hmu : u ∉ M.verts := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hMS h)).2).1 rfl
      have hmv : v ∉ M.verts := fun h => (Finset.mem_erase.mp (hMS h)).1 rfl
      obtain ⟨hN, hNc⟩ := matching_sup_edge hM hmu hmv ha
      let N := M ⊔ G.subgraphOfAdj ha
      have hNsub : N.verts ⊆ (S : Set V) := by
        intro x hx
        rcases hx with hx | hx
        · exact hRS (hMS hx)
        · simp only [SimpleGraph.subgraphOfAdj_verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
          rcases hx with rfl | rfl
          · exact hu
          · exact hv
      have hh := removed_edges_bound (G := G) S hu hv ha
      change (edgesWithin G S).card + 1 ≤ (edgesWithin G R).card +
        (neighborsWithin G S u).card + (neighborsWithin G S v).card at hh
      change Nat.card N.verts = Nat.card M.verts + 2 at hNc
      have h1 := hdeg u hu
      have h2 := hdeg v hv
      have hstrict : 2 * (edgesWithin G S).card < 3 * Nat.card N.verts := by
        by_cases hl : ∃ x ∈ S, (neighborsWithin G S x).card = 1
        · have h := hp hl
          omega
        · have hdegree {x y : V} (hx : x ∈ S) (hy : y ∈ S) (hxy : G.Adj x y) :
              1 < (neighborsWithin G S x).card := by
            have hp := Finset.card_pos.mpr ⟨y, mem_neighborsWithin.mpr ⟨hy, hxy⟩⟩
            have hn : (neighborsWithin G S x).card ≠ 1 := fun h => hl ⟨x, hx, h⟩
            omega
          obtain ⟨x, hx, hxu⟩ := Finset.exists_ne_of_one_lt_card (hdegree hv hu ha.symm) u
          obtain ⟨hxS, hvx⟩ := mem_neighborsWithin.mp hx
          obtain ⟨y, hy, hyv⟩ := Finset.exists_ne_of_one_lt_card (hdegree hxS hv hvx.symm) v
          obtain ⟨hyS, hxy⟩ := mem_neighborsWithin.mp hy
          have hyu : y ≠ u := fun h => htri u hu v hv x hxS ha hvx (h ▸ hxy.symm)
          have hR : (edgesWithin G R).Nonempty := ⟨s(x, y), mem_edgesWithin.mpr
            ⟨hxy, by simp [R, hxS, hxu, hvx.ne.symm], by simp [R, hyS, hyu, hyv]⟩⟩
          have hs := hclt hR
          omega
      exact ⟨N, hN, hNsub, Nat.le_of_lt hstrict, fun _ => hstrict⟩
    · have hem := Finset.not_nonempty_iff_eq_empty.mp he
      refine ⟨⊥, ?_, Set.empty_subset _, by simp [hem], fun h => (he h).elim⟩
      simp [Subgraph.IsMatching]

omit [Fintype V] [DecidableRel G.Adj] in
private theorem wellTotallyDominated_of_complete (h : ∀ u v : V, u ≠ v → G.Adj u v)
    [Nonempty V] : WellTotallyDominated G := by
  classical
  have hc (D : Finset V) (hD : IsMinimalTotalDominating G D) : D.card = 2 := by
    obtain ⟨u, hu, _⟩ := hD.1 (Classical.arbitrary V)
    obtain ⟨v, hv, huv⟩ := hD.1 u
    have hpair : IsTotalDominating G {u, v} := by
      intro x
      by_cases hx : x = u
      · exact ⟨v, by simp, hx ▸ huv⟩
      · exact ⟨u, by simp, h x u hx⟩
    have hsub : ({u, v} : Finset V) ⊆ D := by
      rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨hu, hv⟩
    have he := hD.2 {u, v} hsub hpair
    rw [← he, Finset.card_pair huv.ne]
  exact fun D E hD hE => (hc D hD).trans (hc E hE).symm

/-- WOW II 326. The edge set is that of the subgraph induced by all degree-two vertices. -/
theorem graffiti_pc_326 (hG : G.Connected) (hn : 2 ≤ Fintype.card V)
    (h : 3 * matchingNumber G ≤
      Nat.card (G.induce (↑(degreeTwoVertices G) : Set V)).edgeSet) :
    WellTotallyDominated G := by
  classical
  let S := degreeTwoVertices G
  let s : Set V := S
  have hE : Nat.card (G.induce s).edgeSet = (edgesWithin G S).card := by
    letI : Fintype s := Subtype.fintype (· ∈ s)
    have hm := SimpleGraph.map_edgeFinset_induce (G := G) (s := s)
    have hc := congrArg Finset.card hm
    rw [Finset.card_map] at hc
    have hS : s.toFinset = S := by ext v; simp [s]
    have hc' : (G.induce s).edgeFinset.card = (edgesWithin G S).card := by
      simpa only [edgesWithin, hS] using hc
    exact Nat.card_eq_fintype_card.trans ((edgeFinset_card (G := G.induce s)).symm.trans hc')
  change 3 * matchingNumber G ≤ Nat.card (G.induce s).edgeSet at h
  rw [hE] at h
  by_cases ht : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, G.Adj a b → G.Adj b c → ¬G.Adj a c
  · have hdeg : ∀ v ∈ S, (neighborsWithin G S v).card ≤ 2 := by
      intro v hv
      have hd : G.degree v = 2 := (Finset.mem_filter.mp hv).2
      have hs : neighborsWithin G S v ⊆ G.neighborFinset v := fun w hw =>
        (G.mem_neighborFinset _ _).mpr (mem_neighborsWithin.mp hw).2
      have hh := Finset.card_le_card hs
      rwa [card_neighborFinset_eq_degree, hd] at hh
    obtain ⟨M, hm, _, _, hstrict⟩ := sparse_matching S hdeg ht
    have hmatch := matchingNumber_le_of_witness hm
    have heven : Even (Nat.card M.verts) := by
      have he := hm.even_card
      simpa [Nat.card_eq_fintype_card] using he
    obtain ⟨t, ht'⟩ := heven
    by_cases he : (edgesWithin G S).Nonempty
    · have hs := hstrict he
      omega
    · obtain ⟨x⟩ := hG.nonempty
      obtain ⟨y, hy⟩ := exists_adj_of_connected hG hn x
      have hc : Nat.card (G.subgraphOfAdj hy).verts = 2 := by
        rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
        have he' : (G.subgraphOfAdj hy).verts.toFinset = {x, y} := by ext v; simp
        rw [he', Finset.card_pair hy.ne]
      have hm' := matchingNumber_le_of_witness (Subgraph.IsMatching.subgraphOfAdj hy)
      have hz : (edgesWithin G S).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp he)
      omega
  · push_neg at ht
    obtain ⟨a, ha, b, hb, c, hc, hab, hbc, hac⟩ := ht
    have hA : G.degree a = 2 := (Finset.mem_filter.mp ha).2
    have hB : G.degree b = 2 := (Finset.mem_filter.mp hb).2
    have hC : G.degree c = 2 := (Finset.mem_filter.mp hc).2
    let T : Set V := {a, b, c}
    have hclosed : ∀ ⦃u v : V⦄, u ∈ T → G.Adj u v → v ∈ T := by
      intro u v hu hv
      rcases hu with rfl | rfl | rfl
      · rcases neighbors_of_degree_two hA hab hac hbc.ne v hv with rfl | rfl <;> simp [T]
      · rcases neighbors_of_degree_two hB hab.symm hbc hac.ne v hv with rfl | rfl <;> simp [T]
      · rcases neighbors_of_degree_two hC hac.symm hbc.symm hab.ne v hv with rfl | rfl <;> simp [T]
    have hT := closed_set_eq_univ hG (v := a) (by simp [T]) hclosed
    letI := hG.nonempty
    apply wellTotallyDominated_of_complete
    intro u v huv
    have hu : u ∈ T := hT ▸ Set.mem_univ u
    have hv : v ∈ T := hT ▸ Set.mem_univ v
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    all_goals first | exact (huv rfl).elim | exact hab | exact hab.symm | exact hbc | exact hbc.symm | exact hac | exact hac.symm

end GraffitiPC
