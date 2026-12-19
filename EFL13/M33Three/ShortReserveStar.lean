module
public import EFL13.M33Three.ShortReservePaint
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Walk
open EFL13Geometry EFL13Completion EFLFan Finset
variable {Q : Family} {c : Line → C} {x y : P}

def weak (Q : Family) := univ.filter (fun p : P => degree Q p = 2)

theorem deficit (top : ∀ p, degree Q p ≤ 3) (lo : 11 ≤ count Q 3)
    (dx : degree Q x = 0) : (weak Q).card ≤ 3 := by
  let W := (univ : Line).erase x
  have n : W.card = 12 := by simp [W]
  have sub : weak Q ⊆ W := by
    intro p hp
    have := (mem_filter.mp hp).2
    exact mem_erase.mpr ⟨by rintro rfl; omega,mem_univ _⟩
  have total : ∑ p ∈ W, degree Q p = count Q 3 * 3 := by
    have mass : ∑ p : Fin 13, degree Q p = count Q 3 * 3 := by
      rw [incidence]
      simp only [univ_inter]
      have three (U : Line) (ht : U ∈ tri Q) : U.card = 3 := (mem_filter.mp ht).2
      rw [sum_congr rfl three,sum_const,smul_eq_mul]
      rfl
    rw [← add_sum_erase _ _ (mem_univ x),dx,zero_add] at mass
    exact mass
  have le := sum_le_sum (s:=W \ weak Q) (fun p _ => top p)
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset sub,n] at le
  have ones : ∑ p ∈ weak Q, degree Q p = (weak Q).card * 2 := by
    have two (p) (hp : p ∈ weak Q) : degree Q p = 2 := (mem_filter.mp hp).2
    rw [sum_congr rfl two,sum_const,smul_eq_mul]
  rw [← sum_sdiff sub,ones] at total
  have := card_le_card sub
  rw [n] at this
  have h := Nat.add_le_add_right le ((weak Q).card * 2)
  have cap : count Q 3 * 3 ≤ (12 - (weak Q).card)*3 + (weak Q).card*2 := total ▸ h
  omega

theorem reserveStar (ok : Paint (tri Q) c) (top : ∀ p, degree Q p ≤ 3)
    (small : ∀ i, (zoneOf Q c i).card ≤ 9) (lo : 11 ≤ count Q 3) (dx : degree Q x = 0)
    (z : C) :
    ∃ (f : C → P) (b : Line → C), Function.Injective f ∧ weak Q ⊆ univ.image f ∧
      Valid (tri Q ∪ moved Q x f) b ∧
      ∀ T ∈ tri Q ∪ moved Q x f, b T = z → T ∈ tri Q ∧ c T = z := by
  have many (p) (hp : p ∈ weak Q) :
      (weak Q).card ≤ (univ.filter fun i => p ∈ places Q c x z i).card := by
    have dp := (mem_filter.mp hp).2
    have px : p ≠ x := by rintro rfl; omega
    have sub : (insert z (used (tri Q) c p))ᶜ ⊆ univ.filter fun i => p ∈ places Q c x z i := by
      intro i hi
      have m := not_or.mp (fun h => mem_compl.mp hi (mem_insert.mpr h))
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rw [places,ite_eq_right m.1]
      refine mem_erase.mpr ⟨px,mem_compl.mpr ?_⟩
      intro h
      obtain ⟨T,ht,pt⟩ := mem_biUnion.mp h
      exact m.2 (mem_image.mpr ⟨T,mem_filter.mpr ⟨(mem_filter.mp ht).1,pt⟩,(mem_filter.mp ht).2⟩)
    have le := card_le_card sub
    rw [card_compl,Fintype.card_fin] at le
    have usedle : (used (tri Q) c p).card ≤ degree Q p := card_image_le
    have := card_insert_le z (used (tri Q) c p)
    have := deficit top lo dx
    omega
  obtain ⟨f,inj,hf,all⟩ := prioritize _ _ many (reserveHall top small x z)
  have held : f z = x := by simpa [places] using hf z
  have good (i) : f i ∈ avail Q c x i := by
    by_cases iz : i = z
    · rw [iz,held]; exact mem_insert_self _ _
    have hi := hf i
    rw [places,ite_eq_right iz] at hi
    refine mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_univ _,?_,?_⟩))
    · intro m
      have le : (used (tri Q) c x).card ≤ degree Q x := card_image_le
      have := card_pos.mpr (show (used (tri Q) c x).Nonempty from ⟨i,m⟩)
      omega
    intro m
    obtain ⟨T,ht,e⟩ := mem_image.mp m
    exact mem_compl.mp (mem_erase.mp hi).2
      (mem_biUnion.mpr ⟨T,mem_filter.mpr ⟨(mem_filter.mp ht).1,e⟩,(mem_filter.mp ht).2⟩)
  obtain ⟨b,hb,saved⟩ := protectedGifts ok f good held
  exact ⟨f,b,inj,all,hb,saved⟩
end EFL13M33Three.Outside.Regular.Walk
