import GraffitiPC.Proof258To260.LeafBounds
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Combinatorics.SimpleGraph.Circulant

/-! A finite connected graph with degree two at every vertex has constant eccentricity. -/

namespace GraffitiPC.Proof258To260

open Classical SimpleGraph

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

private theorem exists_cycle_iso (hG : G.Connected)
    (hreg : ∀ v, G.degree v = 2) : ∃ n : ℕ, Nonempty (cycleGraph (n + 3) ≃g G) := by
  classical
  letI := hG.nonempty
  let x : V := Classical.arbitrary V
  have hcycles : G.IsCycles := by
    intro v _
    rw [Set.ncard_eq_toFinset_card', show (G.neighborSet v).toFinset = G.neighborFinset v from rfl,
      card_neighborFinset_eq_degree]
    exact hreg v
  have hsupp (v : V) : v ∈ (G.connectedComponentMk x).supp :=
    (ConnectedComponent.mem_supp_iff _ _).mpr (ConnectedComponent.eq.mpr (hG v x))
  have hx : (G.neighborSet x).Nonempty := by
    have hp : 0 < G.degree x := by rw [hreg]; decide
    exact (G.degree_pos_iff_exists_adj x).mp hp
  obtain ⟨c, hc, hs⟩ := hcycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (hsupp x) hx
  let p := c.tail
  have hnonnil := hc.not_nil
  have hp : p.IsPath := by
    rw [Walk.isPath_def, c.support_tail hnonnil]
    exact hc.support_nodup
  have hlen : p.length + 1 = c.length := Walk.length_tail_add_one hnonnil
  have hc3 := hc.three_le_length
  let n := p.length - 2
  have hn : p.length + 1 = n + 3 := by unfold n; omega
  let f (i : Fin (n + 3)) := p.getVert i.val
  have hinj : Function.Injective f := by
    intro a b hab
    apply Fin.ext
    exact hp.getVert_injOn (show a.val ≤ p.length by omega)
      (show b.val ≤ p.length by omega) hab
  have hsurj : Function.Surjective f := by
    intro u
    have hv : u ∈ c.support := c.mem_verts_toSubgraph.mp (hs ▸ hsupp u)
    have hvp : u ∈ p.support := by
      rw [c.support_tail hnonnil]
      rcases (c.mem_support_iff.mp hv) with rfl | htail
      · exact Walk.end_mem_tail_support hnonnil
      · exact htail
    obtain ⟨i, hi, hie⟩ := Walk.mem_support_iff_exists_getVert.mp hvp
    exact ⟨⟨i, by omega⟩, hi⟩
  have hnext (i : Fin (n + 3)) : G.Adj (f i) (f (i + 1)) := by
    by_cases hi : i.val + 1 < n + 3
    · have hval : (i + 1).val = i.val + 1 := by
        simp [Fin.val_add, Nat.mod_eq_of_lt hi]
      simpa only [f, hval] using p.adj_getVert_succ (by omega : i.val < p.length)
    · have hilast : i.val = p.length := by omega
      have hval : (i + 1).val = 0 := by
        simp [Fin.val_add, hilast, hn]
      simpa only [f, hilast, p.getVert_length, hval, p.getVert_zero] using c.adj_snd hnonnil
  have hmap {a b : Fin (n + 3)} (h : (cycleGraph (n + 3)).Adj a b) :
      G.Adj (f a) (f b) := by
    rcases cycleGraph_adj.mp h with hba | hab
    · rw [sub_eq_iff_eq_add'] at hba
      exact hba ▸ (hnext b).symm
    · rw [sub_eq_iff_eq_add'] at hab
      exact hab ▸ hnext a
  refine ⟨n, ⟨{ toEquiv := Equiv.ofBijective f ⟨hinj, hsurj⟩, map_rel_iff' := ?_ }⟩⟩
  intro a b
  change G.Adj (f a) (f b) ↔ (cycleGraph (n + 3)).Adj a b
  refine ⟨?_, hmap⟩
  have hsub : ((cycleGraph (n + 3)).neighborFinset a).image f ⊆ G.neighborFinset (f a) := by
    intro v hv
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
    exact (G.mem_neighborFinset (f a) (f b)).mpr
      (hmap (((cycleGraph (n + 3)).mem_neighborFinset a b).mp hb))
  have heq := Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_image_of_injective _ hinj, card_neighborFinset_eq_degree,
      card_neighborFinset_eq_degree, cycleGraph_degree_three_le, hreg])
  intro hab
  have hb : f b ∈ ((cycleGraph (n + 3)).neighborFinset a).image f := by
    rw [heq]
    exact (G.mem_neighborFinset (f a) (f b)).mpr hab
  obtain ⟨b', hb', hbb'⟩ := Finset.mem_image.mp hb
  exact (hinj hbb') ▸ ((cycleGraph (n + 3)).mem_neighborFinset a b').mp hb'

omit [Fintype V] in
private theorem iso_edist_le {W : Type*} {H : SimpleGraph W}
    (e : G ≃g H) (hG : G.Connected) (u v : V) :
    H.edist (e u) (e v) ≤ G.edist u v := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_edist u v
  have h := H.edist_le (p.map e.toHom)
  rwa [Walk.length_map, hp] at h

private theorem iso_eccent {W : Type*} [Fintype W] {H : SimpleGraph W}
    (e : G ≃g H) (hG : G.Connected) (hH : H.Connected) (u : V) :
    H.eccent (e u) = G.eccent u := by
  have hd (v : V) : H.edist (e u) (e v) = G.edist u v := by
    refine le_antisymm (iso_edist_le e hG u v) ?_
    simpa using iso_edist_le e.symm hH (e u) (e v)
  obtain ⟨a, ha⟩ := G.exists_edist_eq_eccent_of_finite u
  obtain ⟨b, hb⟩ := H.exists_edist_eq_eccent_of_finite (e u)
  obtain ⟨v, rfl⟩ := e.surjective b
  exact le_antisymm ((hb.symm.trans (hd v)).trans_le edist_le_eccent)
    ((ha.symm.trans (hd a).symm).trans_le edist_le_eccent)

private theorem cycle_eccent_eq (n : ℕ) (a b : Fin (n + 3)) :
    (cycleGraph (n + 3)).eccent a = (cycleGraph (n + 3)).eccent b := by
  let rotate : cycleGraph (n + 3) ≃g cycleGraph (n + 3) :=
    { toEquiv := Equiv.addRight (b - a)
      map_rel_iff' := fun {_ _} => circulantGraph_adj_translate }
  have hrotate : rotate a = b := by
    change a + (b - a) = b
    rw [add_comm a, sub_add_cancel]
  have hconn : (cycleGraph (n + 3)).Connected := cycleGraph_connected
  have h := iso_eccent rotate hconn hconn a
  rw [hrotate] at h
  exact h.symm

/-- Every vertex of a finite connected 2-regular graph is peripheral. -/
theorem eccent_eq_ediam_of_degree_two (hG : G.Connected)
    (hreg : ∀ v, G.degree v = 2) (v : V) : G.eccent v = G.ediam := by
  letI := hG.nonempty
  obtain ⟨w, hw⟩ := G.exists_eccent_eq_ediam_of_finite
  obtain ⟨n, ⟨e⟩⟩ := exists_cycle_iso hG hreg
  obtain ⟨i, rfl⟩ := e.surjective v
  obtain ⟨j, rfl⟩ := e.surjective w
  have hconn : (cycleGraph (n + 3)).Connected := cycleGraph_connected
  exact (iso_eccent e hconn hG i).trans
    ((cycle_eccent_eq n i j).trans ((iso_eccent e hconn hG j).symm.trans hw))

end GraffitiPC.Proof258To260
