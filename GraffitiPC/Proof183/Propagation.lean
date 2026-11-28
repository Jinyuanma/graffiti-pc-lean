import GraffitiPC.Proof183.Attachments

namespace GraffitiPC

variable {V : Type*} {G : SimpleGraph V} {n : Nat}

def Dominates (G : SimpleGraph V) (D : Set V) : Prop :=
  ∀ x, x ∈ D ∨ ∃ y ∈ D, G.Adj x y

def IsConnectedDominating (G : SimpleGraph V) (D : Finset V) : Prop :=
  (G.induce (D : Set V)).Connected ∧ Dominates G D

private noncomputable def Hole.kept (C : Hole G n) (p q : Nat) : Finset V := by
  classical
  exact ((Finset.range n).filter fun i => ¬ Touches n p q i).image C.vertex

private theorem Hole.mem_kept_iff (C : Hole G n) {p q : Nat} {u : V} :
    u ∈ C.kept p q ↔ ∃ i, i < n ∧ ¬ Touches n p q i ∧ u = C.vertex i := by
  classical
  simp only [Hole.kept, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun ⟨i,⟨hi,hn⟩,he⟩ => ⟨i,hi,hn,he.symm⟩,
    fun ⟨i,hi,hn,he⟩ => ⟨i,⟨hi,hn⟩,he.symm⟩⟩

private theorem Hole.card_kept (C : Hole G n) {p q : Nat} (hpq : LongPair n p q) :
    (C.kept p q).card = n - 4 := by
  classical
  have hq := hpq.2.2
  have hp : p < n := by have := hpq.1; omega
  have hn : 0 < n := by omega
  let X : Finset Nat := {p, predIndex n p, q, predIndex n q}
  obtain ⟨hpq',hpred,hselfp,hselfq,hpqpred,hqppred⟩ := touching_distinct_pairs hpq
  have hcard : X.card = 4 := by
    simp [X, Finset.card_insert_of_not_mem, Finset.mem_insert, Finset.mem_singleton,
      hpq', hpred, hselfp, hselfq, hpqpred, hqppred,
      Ne.symm hpq', Ne.symm hselfp, Ne.symm hselfq, Ne.symm hpqpred]
  have hsub : X ⊆ Finset.range n := by
    intro i hi
    simp only [X, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact Finset.mem_range.mpr hp
    · exact Finset.mem_range.mpr (predIndex_lt hn hp)
    · exact Finset.mem_range.mpr hq
    · exact Finset.mem_range.mpr (predIndex_lt hn hq)
  have he : ((Finset.range n).filter fun i => ¬ Touches n p q i) = Finset.range n \ X := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_range]
    refine and_congr_right fun hi => not_congr ?_
    simp [Touches, incident_iff hp hi, incident_iff hq hi, X, or_assoc]
  rw [Hole.kept, Finset.card_image_of_injOn, he, Finset.card_sdiff hsub, Finset.card_range, hcard]
  intro a ha b hb e
  exact C.vertex_inj (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
    (Finset.mem_range.mp (Finset.mem_filter.mp hb).1) e

private theorem Hole.range_reachable (C : Hole G n) {D : Finset V} {i j : Nat}
    (hle : i ≤ j) (hj : j < n) (hmem : ∀ k, i ≤ k → k ≤ j → C.vertex k ∈ D) :
    (G.induce (D : Set V)).Reachable
      ⟨C.vertex i, hmem i (Nat.le_refl _) hle⟩ ⟨C.vertex j, hmem j hle (Nat.le_refl _)⟩ := by
  induction j with
  | zero =>
    have hie : i = 0 := by omega
    subst i
    exact SimpleGraph.Reachable.rfl
  | succ j ih =>
    by_cases he : i = j + 1
    · subst i
      exact SimpleGraph.Reachable.rfl
    · have hle' : i ≤ j := by omega
      have hj' : j < n := by omega
      have fromI := ih hle' hj' (fun k hik hkj => hmem k hik (by omega))
      have edge : (G.induce (D : Set V)).Adj
          ⟨C.vertex j,hmem j hle' (by omega)⟩
          ⟨C.vertex (j + 1),hmem (j + 1) hle (by omega)⟩ :=
        (C.adj_iff hj' hj).2 (Or.inl rfl)
      exact fromI.trans edge.reachable

private abbrev HighArc (n p q i : Nat) : Prop :=
  q < i ∧ (i + 1 < n ∨ 0 < p)

private theorem Hole.retained_arc_reachable (C : Hole G n) {D : Finset V} {p q i j : Nat}
    (hpq : LongPair n p q) (hcover : ∀ k, k < n → ¬Touches n p q k → C.vertex k ∈ D)
    (hi : i < n) (hj : j < n) (hiD : C.vertex i ∈ D) (hjD : C.vertex j ∈ D)
    (h : FirstArc p q i ∧ FirstArc p q j ∨ SecondArc n p q i ∧ SecondArc n p q j) :
    (G.induce (D : Set V)).Reachable ⟨C.vertex i,hiD⟩ ⟨C.vertex j,hjD⟩ := by
  let K := G.induce (D : Set V)
  let same := fun u v =>
    FirstArc p q u ∧ FirstArc p q v ∨ HighArc n p q u ∧ HighArc n p q v ∨
      u + 1 < p ∧ v + 1 < p
  have segment {u v : Nat} (hu : u < n) (hv : v < n)
      (huD : C.vertex u ∈ D) (hvD : C.vertex v ∈ D) (hs : same u v) :
      K.Reachable ⟨C.vertex u,huD⟩ ⟨C.vertex v,hvD⟩ := by
    by_cases huv : u ≤ v
    · exact C.range_reachable huv hv (fun k hu hkv =>
        let hret := retained_same_arc_next hpq hv hs k hu hkv
        hcover k hret.1 hret.2)
    · have hs' : same v u := by
        rcases hs with h | h | h
        · exact Or.inl h.symm
        · exact Or.inr (Or.inl h.symm)
        · exact Or.inr (Or.inr h.symm)
      exact (C.range_reachable (by omega) hu (fun k hv hku =>
        let hret := retained_same_arc_next hpq hu hs' k hv hku
        hcover k hret.1 hret.2)).symm
  have across {u v : Nat} (hu : u < n) (hv : v < n)
      (huD : C.vertex u ∈ D) (hvD : C.vertex v ∈ D)
      (hU : HighArc n p q u) (hV : v + 1 < p) :
      K.Reachable ⟨C.vertex u,huD⟩ ⟨C.vertex v,hvD⟩ := by
    have hlast : n - 1 < n := by omega
    have hzero : 0 < n := by omega
    have hHl : HighArc n p q (n - 1) := ⟨by have := hU.1; omega, Or.inr (by omega)⟩
    have hLz : 0 + 1 < p := by omega
    have hlD := hcover (n - 1) hlast ((retained_iff_arcs hpq hlast).2 (Or.inr (Or.inl hHl)))
    have hzD := hcover 0 hzero ((retained_iff_arcs hpq hzero).2 (Or.inr (Or.inr hLz)))
    have step : K.Adj ⟨C.vertex (n - 1),hlD⟩ ⟨C.vertex 0,hzD⟩ :=
      (C.adj_iff hlast hzero).2 (Or.inr (Or.inr (Or.inr ⟨rfl,by omega⟩)))
    exact (segment hu hlast huD hlD (Or.inr (Or.inl ⟨hU,hHl⟩))).trans
      (step.reachable.trans (segment hzero hv hzD hvD (Or.inr (Or.inr ⟨hLz,hV⟩))))
  rcases h with h | ⟨hI,hJ⟩
  · exact segment hi hj hiD hjD (Or.inl h)
  · rcases hI with hI | hI <;> rcases hJ with hJ | hJ
    · exact segment hi hj hiD hjD (Or.inr (Or.inl ⟨hI,hJ⟩))
    · exact across hi hj hiD hjD hI hJ
    · exact (across hj hi hjD hiD hJ hI).symm
    · exact segment hi hj hiD hjD (Or.inr (Or.inr ⟨hI,hJ⟩))

/-- Deleting the two separated pairs indexed by a crossing pair and adding
the original outside vertex gives a small connected set dominating the hole. -/
private theorem Hole.crossing_witness (C : Hole G n) {a b p q : Nat} {x : V}
    (hab : a < b) (hb : b < n) (hpq : LongPair n p q) (across : Crosses a b p q)
    (hx : C.Attachment x a b) :
    ∃ D : Finset V, D.card = n - 3 ∧ (G.induce (D : Set V)).Connected ∧
      ∀ w, ¬(w ∈ D ∨ ∃ y ∈ D, G.Adj w y) →
        C.Outside w ∧ ∀ ⦃i⦄, i < n → G.Adj w (C.vertex i) → Touches n p q i := by
  classical
  let D := insert x (C.kept p q)
  have hn := C.length_ge
  have hcover : ∀ i, i < n → ¬Touches n p q i → C.vertex i ∈ D :=
    fun i hi hret => Finset.mem_insert_of_mem ((C.mem_kept_iff).2 ⟨i,hi,hret,rfl⟩)
  have hxD : x ∈ D := Finset.mem_insert_self _ _
  have hxnot : x ∉ C.kept p q := fun hxK =>
    let ⟨_,hi,_,eq⟩ := (C.mem_kept_iff).1 hxK
    hx.1 hi eq
  have cardD : D.card = n - 3 := by
    change (insert x (C.kept p q)).card = n - 3
    rw [Finset.card_insert_of_not_mem hxnot, C.card_kept hpq]
    omega
  have pos : ∃ j, p < j ∧ j < q ∧ (j = a ∨ j = b) := by
    rcases across with ⟨_,h₁,h₂⟩ | ⟨h₁,h₂,_⟩
    · exact ⟨b,h₁,h₂,Or.inr rfl⟩
    · exact ⟨a,h₁,h₂,Or.inl rfl⟩
  have pos' : ∃ j, j < n ∧ (j < p ∨ q < j) ∧ (j = a ∨ j = b) := by
    rcases across with ⟨h₁,_,_⟩ | ⟨_,_,h₁⟩
    · exact ⟨a,by omega,Or.inl h₁,Or.inl rfl⟩
    · exact ⟨b,hb,Or.inr h₁,Or.inr rfl⟩
  obtain ⟨j₁,h₁,h₂,hs₁⟩ := pos
  obtain ⟨j₂,h₃,h₄,hs₂⟩ := pos'
  obtain ⟨i₁,hi₁,harc₁,hit₁⟩ := firstArc_contact hpq ⟨h₁,h₂⟩
  obtain ⟨i₂,hi₂,harc₂,hit₂⟩ := secondArc_contact hpq h₃ h₄
  have hi₁D := hcover i₁ hi₁ ((retained_iff_arcs hpq hi₁).2 (Or.inl harc₁))
  have hi₂D := hcover i₂ hi₂ ((retained_iff_arcs hpq hi₂).2 (Or.inr harc₂))
  have supports {i j : Nat} (hi : i < n) (hs : j = a ∨ j = b) (hit : Incident n j i) :
      G.Adj x (C.vertex i) := by
    apply (hx.2 hi).2
    rcases hs with rfl | rfl
    · exact Or.inl hit
    · exact Or.inr hit
  let K := G.induce (D : Set V)
  have contact₁ : K.Adj ⟨x,hxD⟩ ⟨C.vertex i₁,hi₁D⟩ := supports hi₁ hs₁ hit₁
  have contact₂ : K.Adj ⟨x,hxD⟩ ⟨C.vertex i₂,hi₂D⟩ := supports hi₂ hs₂ hit₂
  have hconn : K.Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable K).2
    refine ⟨⟨x,hxD⟩,?_⟩
    rintro ⟨w,hw⟩
    change w ∈ insert x (C.kept p q) at hw
    rcases Finset.mem_insert.mp hw with rfl | hkeep
    · exact SimpleGraph.Reachable.rfl
    · obtain ⟨i,hi,hret,rfl⟩ := (C.mem_kept_iff).1 hkeep
      rcases (retained_iff_arcs hpq hi).1 hret with arc | arc
      · exact contact₁.reachable.trans
          (C.retained_arc_reachable hpq hcover hi₁ hi hi₁D hw (Or.inl ⟨harc₁,arc⟩))
      · exact contact₂.reachable.trans
          (C.retained_arc_reachable hpq hcover hi₂ hi hi₂D hw (Or.inr ⟨harc₂,arc⟩))
  refine ⟨D,cardD,hconn,?_⟩
  intro w hw
  constructor
  · intro i hi eq
    subst w
    by_cases hit : Touches n p q i
    · obtain ⟨j,hj,hadj,hret⟩ := removed_has_retained_neighbor hpq hi hit
      exact hw (Or.inr ⟨C.vertex j,hcover j hj hret,(C.adj_iff hi hj).2 hadj⟩)
    · exact hw (Or.inl (hcover i hi hit))
  · intro i hi adj
    by_cases ht : Touches n p q i
    · exact ht
    · exact (hw (Or.inr ⟨C.vertex i,hcover i hi ht,adj⟩)).elim

/-- An attachment with alternating endpoints forces a long attachment if
there is no connected dominating set of size `n - 3`. -/
theorem Hole.realized_of_crossing (C : Hole G n) (hatt : C.AllAttachments)
    (hcds : ∀ S : Finset V, S.card = n - 3 → ¬ IsConnectedDominating G S)
    ⦃a b p q : Nat⦄ (hab : a < b) (hb : b < n) (hpq : LongPair n p q)
    (hcross : Crosses a b p q) (hreal : C.Realized a b) : C.Realized p q := by
  classical
  obtain ⟨x,hx⟩ := hreal
  obtain ⟨D,hD_card,hconn,hD⟩ := C.crossing_witness hab hb hpq hcross hx
  have hfail : ¬ Dominates G D := fun hd => hcds D hD_card ⟨hconn,hd⟩
  obtain ⟨w,hw⟩ := not_forall.mp hfail
  obtain ⟨hout,hsub⟩ := hD w hw
  obtain ⟨r,s,hrs,hs,hws⟩ := hatt hout
  have eq := subset_of_separated_pairs hpq hrs hs (fun _ hi hit =>
    hsub hi ((hws.2 hi).2 hit))
  exact ⟨w,eq.1 ▸ eq.2 ▸ hws⟩

/-- The long-pair branch of the proof, for the graph and its induced hole. -/
theorem Hole.no_long_attachment (C : Hole G n) (hf : ClawFree G) (hatt : C.AllAttachments)
    (hcds : ∀ S : Finset V, S.card = n - 3 → ¬ IsConnectedDominating G S)
    (hfar : ∃ v, 2 < G.dist (C.vertex 0) v)
    ⦃a b : Nat⦄ (hab : LongPair n a b) : ¬ C.Realized a b := by
  intro hr
  have closed : ∀ ⦃i j p q⦄, LongPair n i j → LongPair n p q →
      Crosses i j p q → C.Realized i j → C.Realized p q := by
    intro i j p q h₁ h₂ hx hrs
    exact C.realized_of_crossing hatt hcds (by have := h₁.1; omega) h₁.2.2 h₂ hx hrs
  have hall := allLongPairsOfCrossingClosure C.Realized closed hab hr
  obtain ⟨v,hv⟩ := hfar
  exact (Nat.not_le_of_gt hv) (dist_le_two_of_withinTwo (C.withinTwo_of_all_long hf hatt hall v))

end GraffitiPC

namespace GraffitiPC

variable {V : Type*} {G : SimpleGraph V} {n : Nat}

private theorem long_crosses_short {a b : Nat} (hn : 7 ≤ n) (hb : b < n)
    (hshort : b = a + 2 ∨ b + 2 = n + a) :
    ∃ p q, LongPair n p q ∧ Crosses a b p q := by
  rcases hshort with he | he
  · by_cases upper : a + 4 < n
    · exact ⟨a + 1,a + 4,⟨by omega,by omega,upper⟩,Or.inl ⟨by omega,by omega,by omega⟩⟩
    · exact ⟨a + 4 - n,a + 1,⟨by omega,by omega,by omega⟩,
        Or.inr ⟨by omega,by omega,by omega⟩⟩
  · by_cases upper : b + 1 < n
    · exact ⟨a + 3,b + 1,⟨by omega,by omega,upper⟩,
        Or.inl ⟨by omega,by omega,by omega⟩⟩
    · exact ⟨0,a + 3,⟨by omega,by omega,by omega⟩,
        Or.inr ⟨by omega,by omega,by omega⟩⟩

/-- The same crossing construction excludes four consecutive neighbours.
The endpoints of every realized pair must therefore be consecutive. -/
theorem Hole.realized_only_consecutive (C : Hole G n) (hf : ClawFree G)
    (hatt : C.AllAttachments)
    (hcds : ∀ S : Finset V, S.card = n - 3 → ¬ IsConnectedDominating G S)
    (hfar : ∃ v, 2 < G.dist (C.vertex 0) v)
    {a b : Nat} (hab : a < b) (hb : b < n) (hr : C.Realized a b) :
    b = a + 1 ∨ (a = 0 ∧ b + 1 = n) := by
  have hn := C.length_ge
  have nlong : ¬ LongPair n a b := fun hl => C.no_long_attachment hf hatt hcds hfar hl hr
  have notShort : ¬(b = a + 2 ∨ b + 2 = n + a) := by
    intro hs
    obtain ⟨p,q,hl,hx⟩ := long_crosses_short hn hb hs
    exact C.no_long_attachment hf hatt hcds hfar hl
      (C.realized_of_crossing hatt hcds hab hb hl hx hr)
  unfold LongPair at nlong
  omega

end GraffitiPC
