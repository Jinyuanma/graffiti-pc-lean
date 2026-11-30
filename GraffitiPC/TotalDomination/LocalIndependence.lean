import GraffitiPC.TotalDomination.Certificates

/-! A common counterexample to WOW II 281 and 300. -/

namespace GraffitiPC
namespace TotalDomination

open SimpleGraph
open scoped BigOperators

private abbrev V := Fin 19

/-- A path on four base vertices with attached length-two paths, joined
through one vertex to two triangles. -/
private def edge (u v : V) : Bool :=
  (u.val < 12 && u.val / 3 == v.val / 3 && u.val + 1 == v.val) ||
  (u.val < 9 && u.val % 3 == 0 && u.val + 3 == v.val) ||
  (u == 0 && v == 12) ||
  (u == 12 && (v == 13 || v == 16)) ||
  ((13 ≤ u.val && v.val ≤ 15 || 16 ≤ u.val) && u.val < v.val)

def twoTriangles : SimpleGraph V := labelledGraph edge

instance : DecidableRel twoTriangles.Adj :=
  inferInstanceAs (DecidableRel (labelledGraph edge).Adj)

private theorem connected : twoTriangles.Connected := by
  apply connected_of_parent (r := 0) Fin.val
  decide +kernel

private def blocks (i : Fin 5) : Finset V :=
  Finset.univ.filter fun v => min (v.val / 3) 4 = i.val

private def tests (i : Fin 5) : Finset V :=
  (blocks i).filter fun v => if i = 4 then v ≠ 12 else v.val % 3 ≠ 0

private def contribution (i : Fin 5) : ℕ := if i = 4 then 3 else 2

private theorem lower : 11 ≤ totalDominationNumber twoTriangles := by
  have hdis : ∀ i j : Fin 5, i ≠ j → Disjoint (blocks i) (blocks j) := by decide +kernel
  have hclosed : ∀ (i : Fin 5), ∀ v ∈ tests i, ∀ w, twoTriangles.Adj v w → w ∈ blocks i := by
    decide +kernel
  have hpair : ∀ a b : V, ∃ v ∈ tests 4, ¬twoTriangles.Adj v a ∧ ¬twoTriangles.Adj v b := by
    decide +kernel
  have hsingle : ∀ i : Fin 5, i ≠ 4 → ∀ a : V, ∃ v ∈ tests i, ¬twoTriangles.Adj v a := by
    decide +kernel
  have hlocal (D : Finset V) (hD : IsTotalDominating twoTriangles D) (i : Fin 5) :
      contribution i ≤ (D ∩ blocks i).card := by
    have hhit (U : Finset V) (hsub : D ∩ blocks i ⊆ U) (v : V) (hv : v ∈ tests i) :
        ∃ w ∈ U, twoTriangles.Adj v w := by
      obtain ⟨w, hw, hadj⟩ := hD v
      exact ⟨w, hsub (Finset.mem_inter.mpr ⟨hw, hclosed i v hv w hadj⟩), hadj⟩
    by_cases hi : i = 4
    · subst i
      change 3 ≤ (D ∩ blocks 4).card
      by_contra! hlt
      obtain ⟨U, hDU, _, hc⟩ := Finset.exists_subsuperset_card_eq
        (Finset.subset_univ (D ∩ blocks 4)) (show (D ∩ blocks 4).card ≤ 2 by omega)
        (by decide : 2 ≤ (Finset.univ : Finset V).card)
      obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp hc
      obtain ⟨v, hv, ha, hb⟩ := hpair a b
      obtain ⟨w, hw, hadj⟩ := hhit _ hDU v hv
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact ha hadj
      · exact hb ((Finset.mem_singleton.mp hw) ▸ hadj)
    · rw [contribution, if_neg hi]
      by_contra! hlt
      obtain ⟨U, hDU, _, hc⟩ := Finset.exists_subsuperset_card_eq
        (Finset.subset_univ (D ∩ blocks i)) (show (D ∩ blocks i).card ≤ 1 by omega)
        (by decide : 1 ≤ (Finset.univ : Finset V).card)
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc
      obtain ⟨v, hv, ha⟩ := hsingle i hi a
      obtain ⟨w, hw, hadj⟩ := hhit _ hDU v hv
      exact ha ((Finset.mem_singleton.mp hw) ▸ hadj)
  have h := totalDominating_card_of_blocks blocks contribution hdis hlocal connected (by decide)
  have hsum : (∑ i, contribution i) = 11 := by decide +kernel
  rwa [hsum] at h

/-- A purely finite formulation of a clique in the complement of a closed neighborhood. -/
private def localClique (v : V) (S : Finset V) : Prop :=
  (∀ a ∈ S, twoTrianglesᶜ.Adj v a) ∧
    ∀ a ∈ S, ∀ b ∈ S, a ≠ b → twoTriangles.Adj a b

private theorem localClique_iff {v : V} {S : Finset V} :
    localClique v S ↔ twoTrianglesᶜ.IsIndepSet (↑S : Set V) ∧
      ∀ a ∈ S, twoTrianglesᶜ.Adj v a := by
  rw [localClique, and_comm, SimpleGraph.isIndepSet_iff]
  refine and_congr_left fun _ => ?_
  simp only [Set.Pairwise, Finset.mem_coe, SimpleGraph.compl_adj]
  exact ⟨fun h _ ha _ hb hne h' => h'.2 (h _ ha _ hb hne),
    fun h _ ha _ hb hne => not_not.mp (fun hn => h ha hb hne ⟨hne, hn⟩)⟩

private theorem localHub : localIndependence twoTrianglesᶜ 12 ≤ 2 := by
  classical
  have hno : ∀ a b c : V, twoTrianglesᶜ.Adj 12 a → twoTrianglesᶜ.Adj 12 b →
      twoTrianglesᶜ.Adj 12 c → twoTriangles.Adj a b → twoTriangles.Adj a c →
        ¬ twoTriangles.Adj b c := by
    decide +kernel
  unfold localIndependence
  apply Finset.sup_le
  intro S _
  split_ifs with h
  · by_contra hn
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ :=
      Finset.two_lt_card.mp (by omega : 2 < S.card)
    obtain ⟨hN, hA⟩ := localClique_iff.mpr h
    exact hno a b c (hN a ha) (hN b hb) (hN c hc)
      (hA a ha b hb hab) (hA a ha c hc hac) (hA b hb c hc hbc)
  · decide

private def survivingTriangle (v : V) : Finset V :=
  if 13 ≤ v.val ∧ v.val ≤ 15 then {16, 17, 18} else {13, 14, 15}

private theorem localElsewhere (v : V) (hv : v ≠ 12) :
    3 ≤ localIndependence twoTrianglesᶜ v := by
  have hcert : ∀ w : V, w ≠ 12 →
      (survivingTriangle w).card = 3 ∧ localClique w (survivingTriangle w) := by
    unfold localClique
    decide +kernel
  obtain ⟨hc, ht⟩ := hcert v hv
  obtain ⟨hS, hN⟩ := localClique_iff.mp ht
  exact hc ▸ card_le_localIndependence hS hN

private theorem frequency : minimumLocalIndependenceFrequency twoTrianglesᶜ = 1 := by
  classical
  unfold minimumLocalIndependenceFrequency
  apply Finset.card_eq_one.mpr
  refine ⟨12, ?_⟩
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro h
    by_contra hv
    have h1 := localElsewhere v hv
    have h2 := h 12
    have h3 := localHub
    omega
  · rintro rfl w
    by_cases hw : w = 12
    · simp [hw]
    · exact localHub.trans (Nat.le_of_lt (localElsewhere w hw))

end TotalDomination

/-- WOW II 281 fails on a 19-vertex member of the two-triangle family. -/
theorem graffiti_pc_281_counterexample :
    ∃ G : SimpleGraph (Fin 19), G.Connected ∧
      minimumLocalIndependenceFrequency Gᶜ + matchingNumber G < totalDominationNumber G := by
  refine ⟨TotalDomination.twoTriangles, TotalDomination.connected, ?_⟩
  rw [TotalDomination.frequency]
  have hm : matchingNumber TotalDomination.twoTriangles ≤ 9 := matchingNumber_le_half _
  have hg := TotalDomination.lower
  omega

/-- The same 19-vertex graph refutes WOW II 300. -/
theorem graffiti_pc_300_counterexample :
    ∃ G : SimpleGraph (Fin 19), G.Connected ∧
      19 + minimumLocalIndependenceFrequency Gᶜ < 2 * totalDominationNumber G := by
  refine ⟨TotalDomination.twoTriangles, TotalDomination.connected, ?_⟩
  rw [TotalDomination.frequency]
  have hg := TotalDomination.lower
  omega

end GraffitiPC
