import GraffitiPC.TotalDomination.Certificates

/-! The 19-vertex caterpillar witnessing failure of WOW II 358 and 359. -/

namespace GraffitiPC

open SimpleGraph

/-- Eccentricity of a vertex set, using the distance to its nearest member. -/
noncomputable def setEccentricity {V : Type*} [Fintype V] (G : SimpleGraph V)
    (S : Set V) : ℕ :=
  Finset.univ.sup fun v => sInf {d | ∃ w ∈ S, G.dist v w = d}

private theorem le_centerEccentricity {V : Type*} [Fintype V] {G : SimpleGraph V}
    (v : V) (k : ℕ) (hcenter : G.center.Nonempty)
    (h : ∀ w ∈ G.center, k ≤ G.dist v w) :
    k ≤ setEccentricity G G.center := by
  classical
  apply le_trans _ (Finset.le_sup (f := fun u => sInf {d | ∃ w ∈ G.center, G.dist u w = d})
    (Finset.mem_univ v))
  have hn : {d | ∃ w ∈ G.center, G.dist v w = d}.Nonempty := by
    obtain ⟨w, hw⟩ := hcenter
    exact ⟨_, w, hw, rfl⟩
  obtain ⟨w, hw, he⟩ := Nat.sInf_mem hn
  dsimp only
  rw [← he]
  exact h w hw

namespace TotalDomination

private abbrev V := Fin 19

/-- The attachment point of each pendant leaf, and the identity on the spine. -/
private def foot (v : V) : ℕ :=
  if v.val < 13 then v.val else [0, 2, 5, 7, 10, 12][v.val - 13]!

private def edge (u v : V) : Bool :=
  u.val < 13 && (if v.val < 13 then u.val + 1 == v.val else u.val == foot v)

/-- A 13-vertex spine with pendant leaves at positions 0, 2, 5, 7, 10 and 12. -/
def caterpillar : SimpleGraph V := labelledGraph edge

instance : DecidableRel caterpillar.Adj :=
  inferInstanceAs (DecidableRel (labelledGraph edge).Adj)

private theorem caterpillarConnected : caterpillar.Connected := by
  apply connected_of_parent (r := 0) Fin.val
  decide +kernel

private theorem caterpillarTree : caterpillar.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨caterpillarConnected, ?_⟩
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card]
  decide +kernel

private theorem caterpillarDomination : totalDominationNumber caterpillar ≤ 9 := by
  let D : Finset V := {0, 1, 2, 5, 6, 7, 10, 11, 12}
  have hD : IsTotalDominating caterpillar D := by decide +kernel
  exact totalDominationNumber_le_card hD |>.trans (by decide)

private def depthFromMiddle (v : V) : ℕ :=
  foot v - 6 + (6 - foot v) + if v.val < 13 then 0 else 1

private theorem middleDistLe (v : V) : caterpillar.dist 6 v ≤ depthFromMiddle v := by
  have hparent : ∀ v : V, v ≠ 6 → ∃ u,
      caterpillar.Adj u v ∧ depthFromMiddle u + 1 = depthFromMiddle v := by
    decide +kernel
  induction hv : depthFromMiddle v using Nat.strong_induction_on generalizing v with
  | h k ih =>
    by_cases he : v = 6
    · rw [he, SimpleGraph.dist_self]
      exact Nat.zero_le _
    · obtain ⟨u, hadj, hu⟩ := hparent v he
      have hd := ih _ (by omega) u rfl
      have htri : caterpillar.dist 6 v ≤ caterpillar.dist 6 u + caterpillar.dist u v :=
        caterpillarConnected.dist_triangle
      rw [dist_eq_one_iff_adj.mpr hadj] at htri
      omega

private theorem middleEccentLe : caterpillar.eccent 6 ≤ 7 := by
  rw [SimpleGraph.eccent_def, iSup_le_iff]
  intro v
  obtain ⟨p, hp⟩ := caterpillarConnected.exists_walk_length_eq_dist 6 v
  have hm : depthFromMiddle v ≤ 7 :=
    (by decide +kernel : ∀ u : V, depthFromMiddle u ≤ 7) v
  have h : p.length ≤ 7 := hp ▸ (middleDistLe v).trans hm
  exact (edist_le p).trans (by exact_mod_cast h)

private def depthFromLeft (v : V) : ℕ :=
  if v = 13 then 0 else foot v + 1 + if v.val < 13 then 0 else 1

private theorem endpointDist : 14 ≤ caterpillar.dist 13 18 := by
  have hstep : ∀ u v : V, caterpillar.Adj u v →
      depthFromLeft v ≤ depthFromLeft u + 1 := by decide +kernel
  have hw {u v : V} (p : caterpillar.Walk u v) :
      depthFromLeft v ≤ depthFromLeft u + p.length := by
    induction p with
    | nil => simp
    | cons hadj p ih =>
      have h := hstep _ _ hadj
      simp only [Walk.length_cons]
      omega
  obtain ⟨p, hp⟩ := caterpillarConnected.exists_walk_length_eq_dist 13 18
  have h := hw p
  rw [hp] at h
  change 14 ≤ 0 + caterpillar.dist 13 18 at h
  simpa only [zero_add] using h

private theorem centerEccentricity : 7 ≤ setEccentricity caterpillar caterpillar.center := by
  have he : caterpillar.center.Nonempty := caterpillar.center_nonempty
  apply le_centerEccentricity 13 7 he
  intro c hc
  have hr : caterpillar.eccent c ≤ 7 := by
    rw [(mem_center_iff c).mp hc]
    exact radius_le_eccent.trans middleEccentLe
  have hd : caterpillar.dist c 18 ≤ 7 := by
    have hd' : caterpillar.edist c 18 ≤ 7 := edist_le_eccent.trans hr
    exact ENat.toNat_le_of_le_coe hd'
  have htri : caterpillar.dist 13 18 ≤ caterpillar.dist 13 c + caterpillar.dist c 18 :=
    caterpillarConnected.dist_triangle
  have hend := endpointDist
  omega

private def supportLeafPair (i : Fin 6) : V := ⟨13 + i.val, by have := i.isLt; omega⟩
private def pairIndex (v : V) : ℕ :=
  if v.val ≥ 13 then v.val - 13 else [0, 2, 5, 7, 10, 12].idxOf v.val

private theorem caterpillarComponents :
    6 ≤ Nat.card (caterpillar.induce (↑(supports caterpillar ∪ leaves caterpillar) : Set V)).ConnectedComponent := by
  let S : Set V := ↑(supports caterpillar ∪ leaves caterpillar)
  let H := caterpillar.induce S
  let f : Fin 6 → S := fun i => ⟨supportLeafPair i,
    (by decide +kernel : ∀ i : Fin 6, supportLeafPair i ∈ supports caterpillar ∪ leaves caterpillar) i⟩
  have hidx' : ∀ u v : V, u ∈ supports caterpillar ∪ leaves caterpillar →
      v ∈ supports caterpillar ∪ leaves caterpillar → caterpillar.Adj u v →
        pairIndex u = pairIndex v := by decide +kernel
  have hidx {u v : S} (p : H.Walk u v) : pairIndex u.val = pairIndex v.val := by
    induction p with
    | nil => rfl
    | @cons a b _ hadj p ih =>
      exact (hidx' a.val b.val a.property b.property hadj).trans ih
  have hinj : Function.Injective fun i => H.connectedComponentMk (f i) := by
    intro i j hij
    obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact hij
    have he := hidx p
    apply Fin.ext
    simpa [f, pairIndex, supportLeafPair] using he
  have hc : Nat.card (Fin 6) = 6 := by simp
  rw [← hc]
  exact Nat.card_le_card_of_injective _ hinj

end TotalDomination

open TotalDomination

/-- WOW II 358 fails on a 19-vertex tree. -/
theorem graffiti_pc_358_counterexample :
    ∃ (T : SimpleGraph (Fin 19)) (_ : DecidableRel T.Adj), T.IsTree ∧
      2 * totalDominationNumber T < setEccentricity T T.center + 2 * (isolatedSupports T).card := by
  refine ⟨caterpillar, inferInstance, caterpillarTree, ?_⟩
  have hsup : (isolatedSupports caterpillar).card = 6 := by decide +kernel
  have hd := caterpillarDomination
  have he := centerEccentricity
  omega

/-- WOW II 359 fails on the same tree as 358. -/
theorem graffiti_pc_359_counterexample :
    ∃ (T : SimpleGraph (Fin 19)) (_ : DecidableRel T.Adj), T.IsTree ∧
      2 * totalDominationNumber T < setEccentricity T T.center +
        2 * Nat.card (T.induce (↑(supports T ∪ leaves T) : Set (Fin 19))).ConnectedComponent := by
  refine ⟨caterpillar, inferInstance, caterpillarTree, ?_⟩
  have hcomp := caterpillarComponents
  have hd := caterpillarDomination
  have he := centerEccentricity
  omega

end GraffitiPC
