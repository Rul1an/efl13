module
public import EFL13.M33Three.QuadNineFlex
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
open EFL13Geometry (Family count)
set_option maxHeartbeats 4200000
variable {F : Family} {L : Line}

variable {R : Point → Board} {c : Line → Fin 13}
theorem PartialRows.remaining (patch : PartialRows F L c R) (g : Space F) (four : L.card=4)
    (a) (ha : a ∈ L) :
    BKW.degL (rest F L R) a + (R a).card + 2*r F L a ≤ 9 := by
  let A := (rest F L R).filter (fun e => e.1=a)
  let f (z : Cell) := (a,z.1)
  have inj : Set.InjOn f (R a) := fun _ h _ k e => patch.points a ha h k (Prod.mk.inj e).2
  have dis : Disjoint A ((R a).image f) := by
    apply disjoint_left.mpr
    intro e h k
    obtain ⟨z,hz,rfl⟩ := mem_image.mp k
    exact (mem_filter.mp (mem_filter.mp h).1).2 ⟨z.2,hz⟩
  have sub : A ∪ (R a).image f ⊆ (E F L).filter (fun e => e.1=a) := by
    intro e h
    rcases mem_union.mp h with left|right
    · exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp left).1).1,(mem_filter.mp left).2⟩
    obtain ⟨z,hz,rfl⟩ := mem_image.mp right
    exact mem_filter.mpr ⟨(patch.valid a ha z hz).1,rfl⟩
  have le := card_le_card sub
  rw [card_union_of_disjoint dis,card_image_of_injOn inj] at le
  change A.card + (R a).card ≤ BKW.degL (E F L) a at le
  have lim := left_budget g ha
  rw [card_sdiff_of_subset (subset_univ L),card_univ,Fintype.card_fin,four] at lim
  change A.card + (R a).card + 2*r F L a ≤ 9
  omega


theorem PartialRows.reserve (q : PartialRows F L c R) (S : Quad F L) (u : Shade)
    (proper : ∀ M ∈ Hp F L, ∀ N ∈ Hp F L, M ≠ N → ¬ Disjoint M N → c M ≠ c N)
    (limit : ∀ M ∈ Hp F L, (c M).val ≤ u.val)
    (small : ∀ a ∈ L, ∀ z ∈ R a, z.2.val ≤ u.val)
    (quota : ∀ a ∈ L, u.val ≤ 3 + 2*r F L a + (R a).card) : Colorable F := by
  apply q.flex S.g S.hl proper
  intro e he
  have m : (e.1,e.2) ∈ E F L := (mem_filter.mp he).1
  obtain ⟨hl,hx,_⟩ := mem_E.mp m
  have left := q.remaining S.g S.four _ hl
  have budget := quota _ hl
  have right : BKW.degR (rest F L R) e.2 ≤ BKW.degR (E F L) e.2 :=
    card_le_card (filter_subset_filter _ (filter_subset _ _))
  have bd := right_budget S.g hx
  rw [S.four] at bd
  let f (i : Fin (12 - u.val)) : Fin 13 := ⟨u.val+1+i.val,by omega⟩
  have inj : Function.Injective f := by
    intro i j h
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h : u.val+1+i.val = u.val+1+j.val))
  have sub : univ.image f ⊆ flexible F L c R e := by
    intro v h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    have big : u.val < (f i).val := by change u.val < u.val+1+i.val; omega
    have avoid (x) : f i ∉ cols F L c x := by
      intro taken
      obtain ⟨M,hM,eq⟩ := mem_image.mp taken
      have l := limit M (mem_thru.mp hM).1
      rw [eq] at l
      omega
    refine mem_filter.mpr ⟨mem_univ _,fun h => (mem_union.mp h).elim (avoid _) (avoid _),?_⟩
    intro d hd _ j used eq
    have ha := (mem_E.mp (show (d.1,d.2) ∈ E F L from hd)).1
    have ub : (low j).val ≤ u.val := small d.1 ha _ used
    rw [eq] at ub
    omega
  have bound := card_le_card sub
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin] at bound
  omega
end EFL13M33Three.QuadNine
