module
public import EFL13.M33Three.PlaneErase
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Reserve
open EFL13Geometry EFL13Completion EFLFan Finset Single
variable {Q A S R M : Family} {T L : Line} {x y z : Fin 13}

def One (S : Family) : Prop :=
  ∀ L ∈ S, ∀ U ∈ S, L ≠ U → ¬ (L ∩ U).Nonempty

theorem maximal (R : Family) (T : Line) (pair : Pairs R) :
    ∃ M ⊆ insert T R, T ∈ M ∧ One M ∧
      ∀ L ∈ R, ∃ U ∈ M, (L ∩ U).Nonempty := by
  classical
  let W := (insert T R).powerset.filter (fun S => T ∈ S ∧ One S)
  have ex : W.Nonempty := by
    refine ⟨{T},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr (mem_insert_self _ _)),
      mem_singleton_self _,?_⟩⟩
    simp [One]
  obtain ⟨M,hm,best⟩ := exists_max_image W card ex
  obtain ⟨sub,tm,one⟩ := mem_filter.mp hm
  refine ⟨M,mem_powerset.mp sub,tm,one,?_⟩
  intro L hl
  by_cases lm : L ∈ M
  · exact ⟨L,lm,by rw [inter_self]; exact card_pos.mp (by rw [pair L hl]; decide)⟩
  by_contra! no
  have yes : insert L M ∈ W := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset (mem_insert_of_mem hl)
      (mem_powerset.mp sub)),mem_insert_of_mem tm,?_⟩
    intro X hx Y hy ne
    rcases mem_insert.mp hx with rfl|a <;> rcases mem_insert.mp hy with rfl|b
    · contradiction
    · simp [no Y b]
    · rw [inter_comm]; simp [no X a]
    · exact one X a Y b ne
  have := best _ yes
  rw [card_insert_of_notMem lm] at this
  omega

theorem spare (pair : Pairs R)
    (room : ∀ p, (atPt R p).card ≤ 6)
    (inside : ∀ p ∈ T, (atPt R p).card ≤ 5) :
    ∃ M, T ∈ M ∧ One M ∧ Six (R \ M) := by
  obtain ⟨M,ms,tm,one,meet⟩ := maximal R T pair
  have sub (p) : atPt (R \ M) p ⊆ atPt R p := filter_subset_filter _ sdiff_subset
  have bound (p) := (card_le_card (sub p)).trans (room p)
  have free (p) (hp : (atPt (R \ M) p).card = 6) (U) (hu : U ∈ M) : p ∉ U := by
    intro pu
    have eq := eq_of_subset_of_card_le (sub p) ((room p).trans hp.ge)
    by_cases ut : U = T
    · have h := inside p (ut ▸ pu)
      rw [← eq] at h
      omega
    have inR : U ∈ R := (mem_insert.mp (ms hu)).resolve_left ut
    have hit : U ∈ atPt R p := mem_filter.mpr ⟨inR,pu⟩
    rw [← eq] at hit
    exact (mem_sdiff.mp (mem_filter.mp hit).1).2 hu
  have sep (p q) (pq : ({p,q} : Line) ∈ R \ M) (d : (atPt (R \ M) p).card = 6) :
      (atPt (R \ M) q).card < 6 := by
    by_contra! hi
    obtain ⟨U,hu,r,hr⟩ := meet _ (mem_sdiff.mp pq).1
    obtain ⟨h,ru⟩ := mem_inter.mp hr
    rw [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · exact free _ d _ hu ru
    · exact free _ (le_antisymm (bound _) hi) _ hu ru
  obtain ⟨c,ok⟩ := independent (C:=Fin 6) (R \ M) (fun L h => pair L (mem_sdiff.mp h).1)
    (by simpa using bound) (by simpa using sep)
  refine ⟨M,tm,one,c,?_⟩
  rintro X hx Y hy ne ⟨p,hp⟩ e
  exact ne (ok p (mem_filter.mpr ⟨hx,(mem_inter.mp hp).1⟩)
    (mem_filter.mpr ⟨hy,(mem_inter.mp hp).2⟩) e)
end EFL13M33Three.Outside.Regular.Reserve
