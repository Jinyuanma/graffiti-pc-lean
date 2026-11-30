import GraffitiPC.TotalDomination.Certificates
import Mathlib.Data.List.Chain

/-! A cut-vertex bound on path covers and the degree-eight counterexample to WOW II 247. -/

namespace GraffitiPC
namespace TotalDomination

open SimpleGraph

variable {V I : Type*} [DecidableEq V] [DecidableEq I] {G : SimpleGraph V}

private def groups (hub : V) (group : V → I) (vs : List V) : Finset I :=
  (vs.toFinset.erase hub).image group

private theorem groups_append (hub : V) (group : V → I) (xs ys : List V) :
    groups hub group (xs ++ ys) = groups hub group xs ∪ groups hub group ys := by
  ext i
  simp only [groups, Finset.mem_image, Finset.mem_erase, List.mem_toFinset,
    List.mem_append, Finset.mem_union]
  constructor
  · rintro ⟨x, ⟨hn, hx | hx⟩, rfl⟩
    · exact Or.inl ⟨x, ⟨hn, hx⟩, rfl⟩
    · exact Or.inr ⟨x, ⟨hn, hx⟩, rfl⟩
  · rintro (⟨x, ⟨hn, hx⟩, rfl⟩ | ⟨x, ⟨hn, hx⟩, rfl⟩)
    · exact ⟨x, ⟨hn, Or.inl hx⟩, rfl⟩
    · exact ⟨x, ⟨hn, Or.inr hx⟩, rfl⟩

variable {hub : V} {group : V → I}
variable (hgroup : ∀ u v, u ≠ hub → v ≠ hub → G.Adj u v → group u = group v)

include hgroup in
omit [DecidableEq V] [DecidableEq I] in
private theorem group_eq_of_chain (x : V) (xs : List V)
    (hn : hub ∉ x :: xs) (hp : List.Chain G.Adj x xs) :
    ∀ y ∈ x :: xs, group y = group x := by
  induction xs generalizing x with
  | nil => simp
  | cons z zs ih =>
    rw [List.chain_cons] at hp
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · rfl
    · have hx : x ≠ hub := fun he => hn (by simp [he])
      have hz : z ≠ hub := fun he => hn (by simp [he])
      exact (ih z (fun hm => hn (.tail _ hm)) hp.2 y hy).trans
        ((hgroup x z hx hz hp.1).symm)

include hgroup in
private theorem groups_card_of_chain (p : List V)
    (hn : hub ∉ p) (hp : List.Chain' G.Adj p) :
    (groups hub group p).card ≤ 1 := by
  cases p with
  | nil => simp [groups]
  | cons x xs =>
    have hs : groups hub group (x :: xs) ⊆ {group x} := by
      intro i hi
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hi
      simpa using group_eq_of_chain hgroup x xs hn hp y
        (List.mem_toFinset.mp (Finset.mem_erase.mp hy).2)
    exact (Finset.card_le_card hs).trans_eq (Finset.card_singleton _)

include hgroup in
private theorem groups_card_of_path (p : List V)
    (hn : p.Nodup) (hp : List.Chain' G.Adj p) :
    (groups hub group p).card ≤ 1 + if hub ∈ p then 1 else 0 := by
  by_cases hm : hub ∈ p
  · obtain ⟨xs, ys, rfl⟩ := List.append_of_mem hm
    have hu := List.nodup_append.mp hn
    have hx : hub ∉ xs := fun h => hu.2.2 h (by simp)
    have hy : hub ∉ ys := (List.nodup_cons.mp hu.2.1).1
    have hs : groups hub group (hub :: ys) = groups hub group ys := by
      ext i
      simp [groups, Finset.mem_image, Finset.mem_erase]
    rw [if_pos hm, groups_append, hs]
    apply (Finset.card_union_le _ _).trans
    exact Nat.add_le_add (groups_card_of_chain hgroup xs hx hp.left_of_append)
      (groups_card_of_chain hgroup ys hy
        (hp.right_of_append.tail))
  · simpa [hm] using groups_card_of_chain hgroup p hm hp

include hgroup in
private theorem groups_card_of_paths (ps : List (List V))
    (hn : ps.flatten.Nodup) (hp : ∀ p ∈ ps, List.Chain' G.Adj p) :
    (groups hub group ps.flatten).card ≤ ps.length + if hub ∈ ps.flatten then 1 else 0 := by
  induction ps with
  | nil => simp [groups]
  | cons p ps ih =>
    rw [List.flatten_cons, groups_append, List.length_cons]
    have hd := List.nodup_append.mp hn
    have ha := groups_card_of_path hgroup p hd.1 (hp p (by simp))
    have hb := ih hd.2.1 (fun q hq => hp q (.tail _ hq))
    refine (Finset.card_union_le _ _).trans ((Nat.add_le_add ha hb).trans ?_)
    by_cases h1 : hub ∈ p <;> by_cases h2 : hub ∈ ps.flatten
    · exact (hd.2.2 h1 h2).elim
    all_goals simp [h1, h2]; omega

/-- If removing a hub leaves at least one representative of every group,
and there are no edges between groups, any path cover uses at least one
fewer path than there are groups. -/
theorem pathCoverLower_of_hub [Fintype V] [Fintype I]
    (hgroup : ∀ u v, u ≠ hub → v ≠ hub → G.Adj u v → group u = group v)
    (hreps : ∀ i, ∃ v ≠ hub, group v = i) :
    Fintype.card I ≤ pathCoverNumber G + 1 := by
  classical
  have hex : {k | ∃ ps, IsPathCover G ps ∧ ps.length = k}.Nonempty := by
    let ps := (Finset.univ : Finset V).toList.map fun v => [v]
    have hflat (l : List V) : (l.map fun v => [v]).flatten = l := by
      induction l <;> simp_all
    have he : ps.flatten = (Finset.univ : Finset V).toList := hflat _
    refine ⟨ps.length, ps, ⟨?_, ?_, ?_⟩, rfl⟩
    · intro p hp
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hp
      simp
    · simpa [he] using (Finset.univ : Finset V).nodup_toList
    · intro v
      simp [he]
  obtain ⟨ps, hp, hl⟩ := Nat.sInf_mem hex
  have he : groups hub group ps.flatten = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    obtain ⟨v, hv, rfl⟩ := hreps i
    exact Finset.mem_image.mpr ⟨v, Finset.mem_erase.mpr ⟨hv, List.mem_toFinset.mpr (hp.2.2 v)⟩, rfl⟩
  have h := groups_card_of_paths hgroup ps hp.2.1 (fun p hm => (hp.1 p hm).2)
  rwa [he, Finset.card_univ, if_pos (hp.2.2 hub), hl] at h

private abbrev U := Fin 37

private def block (v : U) : Fin 4 :=
  ⟨(v.val - 1) / 9, by have := v.isLt; omega⟩

private def pos (v : U) : ℕ := (v.val - 1) % 9

private def hubEdge (u v : U) : Bool :=
  if u == 0 then v != 0 && pos v < 2 else
    v != 0 && block u == block v && !(pos u < 2 && pos v < 2)

/-- The hub attached to four copies of a nine-vertex clique with one edge removed. -/
def regularHub : SimpleGraph U := labelledGraph hubEdge

instance : DecidableRel regularHub.Adj :=
  inferInstanceAs (DecidableRel (labelledGraph hubEdge).Adj)

set_option maxRecDepth 4096 in
private theorem regularHubConnected : regularHub.Connected := by
  apply connected_of_parent (r := 0) Fin.val
  decide +kernel

private theorem regularHubDegree : ∀ u, regularHub.degree u = 8 := by decide +kernel

private theorem regularHubCover : 3 ≤ pathCoverNumber regularHub := by
  have hg : ∀ u v : U, u ≠ 0 → v ≠ 0 → regularHub.Adj u v → block u = block v := by
    decide +kernel
  have hr : ∀ i : Fin 4, ∃ v : U, v ≠ 0 ∧ block v = i := by decide +kernel
  have h := pathCoverLower_of_hub hg hr
  have hc : Fintype.card (Fin 4) = 4 := by decide
  omega

private theorem regularHubDomination : totalDominationNumber regularHub ≤ 5 := by
  let D : Finset U := {0, 1, 10, 19, 28}
  have hD : IsTotalDominating regularHub D := by decide +kernel
  exact totalDominationNumber_le_card hD |>.trans (by decide)

end TotalDomination

open TotalDomination

/-- WOW II 247 fails on a connected eight-regular graph. -/
theorem graffiti_pc_247_counterexample :
    ∃ (G : SimpleGraph (Fin 37)) (_ : DecidableRel G.Adj),
      G.Connected ∧ (∀ v, G.degree v = 8) ∧
      totalDominationNumber G < 2 * pathCoverNumber G := by
  refine ⟨regularHub, inferInstance, regularHubConnected, regularHubDegree, ?_⟩
  have hp := regularHubCover
  have hg := regularHubDomination
  omega

end GraffitiPC
