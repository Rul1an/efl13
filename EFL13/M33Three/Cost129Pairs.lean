module
public import EFL13.M33Three.Cost129Geometry
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Cost129
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve
variable {Q : Family} {T A B : Line} {x y h : Fin 13}

theorem Data.sizes (d : Data Q) :
    (low Q 2).card = 3 ∧ (normal Q).card = 4 ∧ (low Q 4).card = 5 := by
  have t := d.histogram
  simp only [hist,Prod.mk.injEq] at t
  exact t.2.2

def ordinary (Q : Family) := (tri Q).filter fun T => (normal Q ∩ T).card = 2

theorem full (d : Data Q) :
    (ordinary Q).image (fun T => normal Q ∩ T) = (normal Q).powersetCard 2 := by
  have inj : Set.InjOn (fun T => normal Q ∩ T) ↑(ordinary Q) := by
    intro A a B b eq
    obtain ⟨ta,na⟩ := mem_filter.mp a
    obtain ⟨tb,_⟩ := mem_filter.mp b
    change normal Q ∩ A = normal Q ∩ B at eq
    by_contra ne
    have le := (card_le_card (show normal Q ∩ A ⊆ A ∩ B from
      subset_inter inter_subset_right (by rw [eq]; exact inter_subset_right))).trans
      (d.lin A (mem_filter.mp ta).1 B (mem_filter.mp tb).1 ne)
    omega
  apply eq_of_subset_of_card_le
  · intro P hp
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hp
    exact mem_powersetCard.mpr ⟨inter_subset_left,(mem_filter.mp ht).2⟩
  rw [card_image_of_injOn inj,card_powersetCard,d.sizes.2.1,ordinary,ordinary_six d]
  decide

theorem no_pair (d : Data Q) (tq : T ∈ Q) (two : T.card = 2) :
    (T ∩ normal Q).card ≤ 1 := by
  by_contra! no
  have sub := inter_eq_left.mp (eq_of_subset_of_card_le (inter_subset_left (s₁:=T) (s₂:=normal Q))
    (by omega))
  obtain ⟨A,ha,eq⟩ := mem_image.mp (show T ∈ (ordinary Q).image (fun A => normal Q ∩ A) by
    rw [full d]; exact mem_powersetCard.mpr ⟨sub,two⟩)
  obtain ⟨aq,three⟩ := mem_filter.mp (mem_filter.mp ha).1
  have ne : T ≠ A := by intro e; rw [e] at two; omega
  have le := d.lin T tq A aq ne
  rw [inter_eq_left.mpr (show T ⊆ A by rw [← eq]; exact inter_subset_right)] at le
  omega

theorem repeat_high (d : Data Q) :
    ∃ A ∈ ordinary Q, ∃ B ∈ ordinary Q, A ≠ B ∧ ∃ h ∈ low Q 4, h ∈ A ∧ h ∈ B := by
  have one (A) (a : A ∈ ordinary Q) : (low Q 4 ∩ A).card = 1 := by
    obtain ⟨ta,na⟩ := mem_filter.mp a
    rcases classify d A ta with u|u
    · exact u.2
    omega
  have sub : (ordinary Q).image (fun T => low Q 4 ∩ T) ⊆ (low Q 4).powersetCard 1 := by
    intro P hp
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hp
    exact mem_powersetCard.mpr ⟨inter_subset_left,one _ ht⟩
  by_contra no
  have inj : Set.InjOn (fun T => low Q 4 ∩ T) ↑(ordinary Q) := by
    intro A a B b eq
    change low Q 4 ∩ A = low Q 4 ∩ B at eq
    obtain ⟨h,hh⟩ := card_pos.mp (show 0 < (low Q 4 ∩ A).card by rw [one A a]; decide)
    by_contra ne
    exact no ⟨A,a,B,b,ne,h,(mem_inter.mp hh).1,(mem_inter.mp hh).2,(mem_inter.mp (eq ▸ hh : h ∈ low Q 4 ∩ B)).2⟩
  have le := card_le_card sub
  rw [card_image_of_injOn inj,card_powersetCard,d.sizes.2.2,ordinary,ordinary_six d] at le
  exact (by decide : ¬ 6 ≤ Nat.choose 5 1) le
end EFL13M33Three.Outside.Regular.Cost129
