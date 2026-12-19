module
public import EFL13.M33Three.QuadNineOneEnd
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
open EFL13Geometry (Family count)
set_option maxHeartbeats 4200000
variable {F : Family} {L : Line}

def freeLow (F : Family) (L : Line) (c : Line → Fin 13) (a z : Point) :=
  univ.filter (fun i : Shade => low i ∉ cols F L c a ∪ cols F L c z)

theorem Quad.lowAtDouble (S : Quad F L) (p : Lab) (u : Shade) (H : Line → Fin 4)
    {z a : Point} (pair : (a,z) ∈ E F L) (two : deg (outer F L) z = 2) :
    4 ≤ (freeLow F L (combined F L p u H) a z).card + r F L a := by
  obtain ⟨ha,hz,_⟩ := mem_E.mp pair
  let c := combined F L p u H
  let A := thru (Vacancy.core F L) z
  let B := thru (outer F L) z
  have sub : B ⊆ A := by
    intro M h
    obtain ⟨m,v⟩ := mem_thru.mp h
    exact mem_thru.mpr ⟨mem_union_right _ (mem_filter.mp m).1,v⟩
  have small : (A \ B).card ≤ 4 := by
    rw [card_sdiff_of_subset sub]
    have lim := S.degree z (mem_sdiff.mpr ⟨mem_univ _,hz⟩)
    change deg (Vacancy.core F L) z - deg (outer F L) z ≤ 4
    omega
  let D := univ \ freeLow F L c a z
  have incl : D.image low ⊆ cols F L c a ∪ (A \ B).image c := by
    intro v h
    obtain ⟨i,m,rfl⟩ := mem_image.mp h
    have hit : low i ∈ cols F L c a ∪ cols F L c z := by
      by_contra n
      exact (mem_sdiff.mp m).2 (mem_filter.mpr ⟨mem_univ _,n⟩)
    rcases mem_union.mp hit with left|right
    · exact mem_union_left _ left
    obtain ⟨M,mem,eq⟩ := mem_image.mp right
    obtain ⟨hp,x⟩ := mem_thru.mp mem
    refine mem_union_right _ (mem_image.mpr ⟨M,mem_sdiff.mpr ⟨mem_thru.mpr ⟨?_,x⟩,?_⟩,eq⟩)
    · rcases hp_cases hp with same|anc|out
      · exact (hz (same ▸ x)).elim
      · exact mem_union_left _ anc
      · exact mem_union_right _ out
    · intro inB
      have ext := (mem_thru.mp inB).1
      unfold c combined at eq
      rw [ite_eq_left ext] at eq
      exact (by decide +kernel : ∀ i j, high i ≠ low j) _ _ eq
  have le := (card_le_card incl).trans (card_union_le _ _)
  rw [card_image_of_injective _ low_inj] at le
  have la := cols_left (F:=F) c ha
  have lb : ((A \ B).image c).card ≤ 4 := card_image_le.trans small
  have balance := card_sdiff_add_card_eq_card (subset_univ (freeLow F L c a z))
  rw [card_univ,Fintype.card_fin] at balance
  change 4 ≤ (freeLow F L c a z).card + r F L a
  unfold D at le
  omega

theorem Quad.vacantAt (S : Quad F L) {z a : Point} (pair : (a,z) ∈ E F L)
    (seen : deg (Anc F L) z ≠ 0) : (hidden F L).card + 2 * r F L a ≤ 8 := by
  obtain ⟨ha,hz,ok⟩ := mem_E.mp pair
  have sub : insert z (hidden F L) ⊆ (outside L).filter (fun x => ({a,x} : Line) ∈ F) := by
    intro x h
    rcases mem_insert.mp h with rfl|u
    · exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hz⟩,ok⟩
    exact mem_filter.mpr ⟨(mem_filter.mp u).1,(mem_E.mp
      (S.spoke ha (mem_filter.mp u).1 (hidden_off u))).2.2⟩
  have le := card_le_card sub
  rw [card_insert_of_notMem (show z ∉ hidden F L from fun h => seen (mem_filter.mp h).2)] at le
  have size := S.exactLeft ha
  rw [degL_eq ha] at size
  have count : (hidden F L).card + 1 + 2 * r F L a ≤ 9 := by
    exact (Nat.add_le_add_right le (2 * r F L a)).trans_eq size
  omega
end EFL13M33Three.QuadNine
