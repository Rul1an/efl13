module
public import EFL13.M33Three.ShortWalkSix
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Walk
open EFL13Geometry EFL13Completion EFLFan Finset
abbrev C := Fin 6
def groupOf (Q : Family) (c : Line → C) (i : C) := (tri Q).filter (fun T => c T = i)
def large (Q : Family) (c : Line → C) := univ.filter (fun i => 4 ≤ (groupOf Q c i).card)
def zoneOf (Q : Family) (c : Line → C) (i : C) : Line := (groupOf Q c i).biUnion id
variable {Q : Family} {c : Line → C}

theorem population (ok : Paint (tri Q) c) (i : C) :
    (zoneOf Q c i).card = (groupOf Q c i).card * 3 ∧ (groupOf Q c i).card ≤ 4 := by
  have dis (X) (hx : X ∈ groupOf Q c i) (Y) (hy : Y ∈ groupOf Q c i) (ne : X ≠ Y) :
      Disjoint (id X) (id Y) := by
    obtain ⟨a,b⟩ := mem_filter.mp hx
    obtain ⟨d,e⟩ := mem_filter.mp hy
    exact disjoint_left.mpr fun p hp hq => ok X a Y d ne ⟨p,mem_inter.mpr ⟨hp,hq⟩⟩ (b.trans e.symm)
  have size (X) (hx : X ∈ groupOf Q c i) : (id X).card = 3 :=
    (mem_filter.mp (mem_filter.mp hx).1).2
  have eq : (zoneOf Q c i).card = (groupOf Q c i).card * 3 := by
    rw [zoneOf,card_biUnion dis,sum_congr rfl size,sum_const,smul_eq_mul]
  have lim : (zoneOf Q c i).card ≤ 13 := card_le_univ _
  exact ⟨eq,by omega⟩

theorem improve (hi : count Q 3 ≤ 12) (ok : Paint (tri Q) c)
    {i : C} (big : i ∈ large Q c) :
    ∃ b, Paint (tri Q) b ∧ large Q b ⊂ large Q c := by
  have lower := (mem_filter.mp big).2
  have upper := (population ok i).2
  obtain ⟨j,few⟩ : ∃ j : C, (groupOf Q c j).card ≤ 1 := by
    by_contra! h
    have parts : (∑ j, (groupOf Q c j).card) = (tri Q).card := by
      have eq : (∑ j, (groupOf Q c j).card) =
          ((tri Q).filter (fun T => c T ∈ (univ : Finset C))).card :=
        sum_card_fiberwise_eq_card_filter _ _ _
      simpa using eq
    have many := sum_le_sum (s:=univ.erase i)
      (fun j _ => (show 2 ≤ (groupOf Q c j).card from h j))
    rw [sum_const,smul_eq_mul,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin] at many
    rw [← add_sum_erase _ _ (mem_univ i)] at parts
    change (tri Q).card ≤ 12 at hi
    omega
  have ji : j ≠ i := by rintro rfl; omega
  have small : (zoneOf Q c j).card ≤ 3 := by have := (population ok j).1; omega
  obtain ⟨T,ht,free⟩ : ∃ T ∈ groupOf Q c i, Disjoint T (zoneOf Q c j) := by
    by_contra! h
    have meet (X) (hx : X ∈ groupOf Q c i) : ∃ p ∈ X, p ∈ zoneOf Q c j := by
      simpa only [disjoint_left,not_forall,exists_prop,not_not] using h X hx
    choose v hv using meet
    have le : (groupOf Q c i).card ≤ (zoneOf Q c j).card := by
      apply card_le_card_of_injOn (fun X => if h : X ∈ groupOf Q c i then v X h else 0)
      · intro X hX
        change X ∈ groupOf Q c i at hX
        simp only [dite_eq_left hX]
        exact (hv X hX).2
      intro X hX Y hY e
      change X ∈ groupOf Q c i at hX
      change Y ∈ groupOf Q c i at hY
      simp only [dite_eq_left hX,dite_eq_left hY] at e
      by_contra ne
      exact ok _ (mem_filter.mp hX).1 _ (mem_filter.mp hY).1 ne
        ⟨_,mem_inter.mpr ⟨(hv X hX).1,e.symm ▸ (hv Y hY).1⟩⟩
        ((mem_filter.mp hX).2.trans (mem_filter.mp hY).2.symm)
    omega
  let b := fun U => if U = T then j else c U
  have miss (U) (hu : U ∈ tri Q) (hit : (T ∩ U).Nonempty) : j ≠ c U := by
    obtain ⟨p,hp⟩ := hit
    exact fun e => disjoint_left.mp free (mem_inter.mp hp).1
      (mem_biUnion.mpr ⟨U,mem_filter.mpr ⟨hu,e.symm⟩,(mem_inter.mp hp).2⟩)
  have incl (a : C) (na : a ≠ j) : groupOf Q b a ⊆ (groupOf Q c a).erase T := by
    intro U hu
    obtain ⟨m,e⟩ := mem_filter.mp hu
    have ne : U ≠ T := by rintro rfl; simp [b,Ne.symm na] at e
    exact mem_erase.mpr ⟨ne,mem_filter.mpr ⟨m,by simpa [b,ne] using e⟩⟩
  refine ⟨b,?_,?_,?_⟩
  · intro X hx Y hy ne hit
    by_cases eq : X = T
    · subst X; simpa [b,ne.symm] using miss Y hy hit
    by_cases ey : Y = T
    · subst Y; rw [inter_comm] at hit; simpa [b,eq] using (miss X hx hit).symm
    simpa [b,eq,ey] using ok X hx Y hy ne hit
  · intro a ha
    have high := (mem_filter.mp ha).2
    by_cases aj : a = j
    · subst a
      have sub : groupOf Q b j ⊆ insert T (groupOf Q c j) := by
        intro U hu
        obtain ⟨m,e⟩ := mem_filter.mp hu
        by_cases ne : U = T
        · exact mem_insert.mpr (.inl ne)
        exact mem_insert.mpr (.inr (mem_filter.mpr ⟨m,by simpa [b,ne] using e⟩))
      have := (card_le_card sub).trans (card_insert_le _ _)
      omega
    exact mem_filter.mpr ⟨mem_univ _,high.trans (card_le_card ((incl a aj).trans (erase_subset _ _)))⟩
  intro rev
  have lo := (mem_filter.mp (rev big)).2
  have le := card_le_card (incl i ji.symm)
  rw [card_erase_of_mem ht] at le
  omega

theorem balance (hi : count Q 3 ≤ 12) (six : Six (tri Q)) :
    ∃ c, Paint (tri Q) c ∧ ∀ i, (zoneOf Q c i).card ≤ 9 := by
  obtain ⟨c,ok⟩ := six
  suffices lift : ∀ F : Finset C, ∀ b, Paint (tri Q) b → large Q b = F →
      ∃ c, Paint (tri Q) c ∧ ∀ i, (zoneOf Q c i).card ≤ 9 from lift _ c ok rfl
  intro F
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    intro b good eq
    by_cases ex : (large Q b).Nonempty
    · obtain ⟨i,hi'⟩ := ex
      obtain ⟨a,ha,ss⟩ := improve hi good hi'
      exact ih _ (eq ▸ ss) a ha rfl
    refine ⟨b,good,fun i => ?_⟩
    have lt : (groupOf Q b i).card < 4 :=
      lt_of_not_ge (fun ge => ex ⟨i,mem_filter.mpr ⟨mem_univ i,ge⟩⟩)
    have := (population good i).1
    omega
end EFL13M33Three.Outside.Regular.Walk
