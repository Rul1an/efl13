module
public import EFL13.M34Low.Normalize
public import EFL13.BKWResult
@[expose] public section

namespace EFLM34Low
open Finset EFL13Geometry EFLThreeFivesM25

private def edge (p : Fin 13 × Fin 13) : Line := {p.1,p.2}

theorem color_bipartite_degree_two (G : Family) (gp : PairGraph G)
    (degree : ∀ x : Fin 13, deg G x ≤ 2) (X : Line)
    (crossing : ∀ L ∈ G, (L ∩ X).card = 1)
    (Λ : Line → Finset (Fin 11)) (lists : ∀ L ∈ G, 2 ≤ (Λ L).card) :
    ∃ c : Line → Fin 11, (∀ L ∈ G, c L ∈ Λ L) ∧
      ∀ L ∈ G, ∀ M ∈ G, L ≠ M → (L ∩ M).Nonempty → c L ≠ c M := by
  classical
  let E := ((univ : Line).product univ).filter (fun p => p.1 ∈ X ∧ p.2 ∉ X ∧ edge p ∈ G)
  have spec {p : Fin 13 × Fin 13} : p ∈ E ↔ p.1 ∈ X ∧ p.2 ∉ X ∧ edge p ∈ G := by simp [E]
  have inject : Set.InjOn edge (E : Set (Fin 13 × Fin 13)) := by
    intro p hp q hq same
    obtain ⟨px,py,_⟩ := spec.mp hp
    obtain ⟨qx,qy,_⟩ := spec.mp hq
    have one : p.1 ∈ edge q := same ▸ (by simp [edge] : p.1 ∈ edge p)
    have two : p.2 ∈ edge q := same ▸ (by simp [edge] : p.2 ∈ edge p)
    simp only [edge,mem_insert,mem_singleton] at one two
    exact Prod.ext (one.resolve_right (fun h => qy (h ▸ px))) (two.resolve_left (fun h => py (h.symm ▸ qx)))
  have count (x : Fin 13) (first : Bool) :
      (E.filter (fun p => (if first then p.1 else p.2) = x)).card ≤ deg G x := by
    let F := E.filter (fun p => (if first then p.1 else p.2) = x)
    have inc : F.image edge ⊆ incident G x := by
      intro L l
      obtain ⟨p,hp,rfl⟩ := mem_image.mp l
      obtain ⟨ep,k⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨(spec.mp ep).2.2,by rw [← k]; cases first <;> simp [edge]⟩
    have b := card_le_card inc
    rw [card_image_of_injOn (fun a ha b hb => inject (mem_filter.mp ha).1 (mem_filter.mp hb).1)] at b
    exact b
  have large (p : Fin 13 × Fin 13) (l : p ∈ E) :
      max (BKW.degL E p.1) (BKW.degR E p.2) ≤ (Λ (edge p)).card :=
    (max_le ((count p.1 true).trans (degree p.1)) ((count p.2 false).trans (degree p.2))).trans
      (lists _ (spec.mp l).2.2)
  obtain ⟨d,dMem,dProper⟩ := BKW.list_edge_colouring E (fun p => Λ (edge p)) large
  have repr (L : Line) (l : L ∈ G) : ∃ p : ↥E, edge p.val = L := by
    obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp (gp L l)
    have h := crossing {x,y} l
    by_cases hx : x ∈ X
    · have hy : y ∉ X := by
        intro hy
        rw [inter_eq_left.mpr (insert_subset hx (singleton_subset_iff.mpr hy)),card_pair ne] at h
        contradiction
      exact ⟨⟨(x,y),spec.mpr ⟨hx,hy,l⟩⟩,rfl⟩
    · have hy : y ∈ X := by
        obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0 < (({x,y} : Line) ∩ X).card)
        obtain ⟨za,zb⟩ := mem_inter.mp hz
        rcases mem_insert.mp za with rfl | za
        · exact (hx zb).elim
        · rwa [← mem_singleton.mp za]
      have eq : edge (y,x) = {x,y} := pair_comm _ _
      exact ⟨⟨(y,x),spec.mpr ⟨hy,hx,eq.symm ▸ l⟩⟩,eq⟩
  let c (L : Line) : Fin 11 := if l : L ∈ G then d (repr L l).choose.val else 0
  refine ⟨c,?_,?_⟩
  · intro L l
    have := dMem (repr L l).choose.val (repr L l).choose.property
    rw [(repr L l).choose_spec] at this
    simpa [c,l] using this
  · intro L l M m ne hit eq
    let p : ↥E := (repr L l).choose
    let q : ↥E := (repr M m).choose
    have pe : edge p.val = L := (repr L l).choose_spec
    have qe : edge q.val = M := (repr M m).choose_spec
    have pq : p.val ≠ q.val := fun e => ne (pe.symm.trans (e ▸ qe))
    rw [← pe,← qe] at hit
    obtain ⟨z,hz⟩ := hit
    obtain ⟨a,b⟩ := mem_inter.mp hz
    obtain ⟨px,py,_⟩ := spec.mp p.property
    obtain ⟨qx,qy,_⟩ := spec.mp q.property
    simp only [edge,mem_insert,mem_singleton] at a b
    have touch : p.val.1 = q.val.1 ∨ p.val.2 = q.val.2 := by
      rcases a with h | h <;> rcases b with j | j
      · exact Or.inl (h.symm.trans j)
      · exact (qy ((h.symm.trans j) ▸ px)).elim
      · exact (py ((h.symm.trans j).symm ▸ qx)).elim
      · exact Or.inr (h.symm.trans j)
    exact dProper p.val p.property q.val q.property pq touch (by simpa [c,l,m] using eq)

end EFLM34Low
