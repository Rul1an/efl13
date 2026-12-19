module
public import EFL13.M33Three.QuadNineDozen
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 4200000
variable {F : Finset Line} {L : Line}
theorem Quad.vacant (S : Quad F L) (a : Point) (ha : a ∈ L) :
    (hidden F L).card + 2 * r F L a ≤ 9 := by
  have row := S.matching ha
  have sub : hidden F L ∪ support (pairsAt F L a) ⊆ outside L := by
    intro x h
    rcases mem_union.mp h with k|k
    · exact (mem_filter.mp k).1
    obtain ⟨e,m,q⟩ := mem_biUnion.mp k
    exact row.inside e m q
  have le := card_le_card sub
  rw [card_union_of_disjoint (disjoint_left.mpr fun _ h => hidden_off h),
    row.card,S.pairCount,S.nine] at le
  omega

theorem Order4.shield (T : Order4 F L) (S : Quad F L)
    (bound3 : (hidden F L).card ≤ 3)
    (avoid : (hidden F L).card ≤ 2 ∨ 3 ≤ (T.R 2).card ∨ (T.R 3).card = 0) :
    ∃ p u, Good (outside L) p u T.R ∧
      (∀ e : Line, e ⊆ hidden F L → e.card = 2 → middle p e ≠ u) := by
  classical
  let D := (hidden F L).powersetCard 2
  have bound : D.card ≤ 3 := by
    rw [card_powersetCard]
    exact (Nat.choose_le_choose 2 bound3).trans (by decide)
  let f : ↥D → Fin 4 := fun e => Fin.castLE (show D.card ≤ 4 by omega)
    ((Fintype.equivFinOfCardEq (Fintype.card_coe D)) e)
  have inj : Function.Injective f := by
    intro e d eq
    exact (Fintype.equivFinOfCardEq (Fintype.card_coe D)).injective
      (Fin.ext (congrArg (fun i : Fin 4 => i.val) eq))
  let B (i : Fin 4) := D.attach.filter (fun e => f e = i)
  let A (i : Fin 4) := T.R i ∪ (B i).image Subtype.val
  have get {i : Fin 4} {e : Line} (h : e ∈ (B i).image Subtype.val) :
      ∃ m : e ∈ D, f ⟨e,m⟩ = i := by
    obtain ⟨⟨d,m⟩,k,rfl⟩ := mem_image.mp h
    exact ⟨m,(mem_filter.mp k).2⟩
  have free {i : Fin 4} {e : Line} (m : e ∈ D) : e ∉ T.R i := by
    obtain ⟨sub,two⟩ := mem_powersetCard.mp m
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < e.card by omega)
    exact fun k => hidden_off (a := (T.anchor i).val) (sub hx) (mem_biUnion.mpr ⟨e,k,hx⟩)
  have row (i : Fin 4) : Row (outside L) (A i) := by
    unfold A
    rcases ((B i).image Subtype.val).eq_empty_or_nonempty with z|⟨e,h⟩
    · rw [z,union_empty];exact T.edge S i
    obtain ⟨m,eq⟩ := get h
    obtain ⟨sub,two⟩ := mem_powersetCard.mp m
    have one : (B i).image Subtype.val = {e} := by
      apply eq_singleton_iff_unique_mem.mpr
      refine ⟨h,?_⟩
      intro d k
      obtain ⟨n,t⟩ := get k
      exact congrArg Subtype.val (inj (t.trans eq.symm))
    rw [one,union_comm,singleton_union]
    exact (T.edge S i).attach (fun _ x => (mem_filter.mp (sub x)).1) two
      (fun _ x => hidden_off (sub x))
  have apart (i j : Fin 4) (ne : i ≠ j) : Disjoint (A i) (A j) := by
    apply disjoint_left.mpr
    intro e h k
    rcases mem_union.mp h with a|a <;> rcases mem_union.mp k with b|b
    · exact disjoint_left.mp (T.apart S ne) a b
    · exact free (get b).choose a
    · exact free (get a).choose b
    · exact ne ((get a).choose_spec.symm.trans (get b).choose_spec)
  obtain ⟨p,u,ok⟩ := (nineBank S.nine).reduce S.nine A row
    (apart 0 1 (by decide)) (apart 2 3 (by decide))
  refine ⟨p,u,⟨ok.lab, fun i => (ok.rain i).shrink subset_union_left,?_⟩,?_⟩
  · rcases avoid with small | big | zero
    · have le : D.card ≤ 1 := by
        rw [card_powersetCard]
        exact (Nat.choose_le_choose 2 small).trans (by decide)
      have eq (i : Fin 4) (hi : 2 ≤ i.val) : A i = T.R i := by
        apply Subset.antisymm _ subset_union_left
        intro e h
        rcases mem_union.mp h with m|m
        · exact m
        obtain ⟨m,hm⟩ := get m
        let v : ↥D := ⟨e,m⟩
        have lt : (f v).val < D.card := ((Fintype.equivFinOfCardEq (Fintype.card_coe D)) v).isLt
        rw [show f v = i from hm] at lt
        omega
      rw [← eq 2 (by decide),← eq 3 (by decide)]
      exact ok.extra
    · exact ⟨fun h => by omega,fun h => by omega⟩
    · exact ⟨fun _ h => by omega,fun _ h => by omega⟩
  · intro e sub two
    let d : ↥D := ⟨e,mem_powersetCard.mpr ⟨sub,two⟩⟩
    exact (ok.rain (f d)).spare e (mem_union_right _ (mem_image.mpr
      ⟨d,mem_filter.mpr ⟨mem_attach _ _,rfl⟩,rfl⟩))

end EFL13M33Three.QuadNine
