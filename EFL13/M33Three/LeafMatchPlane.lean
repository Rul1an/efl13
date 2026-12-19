module
public import EFL13.M33Three.LeafMatchCubic
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace DoubleStar
open EFLF3 EFL13M33Three.Outside.ShortPure Sharp
variable {x y z p : P} {U V W T D : Line} {B S : Family} {f : Line → Line}

theorem meets (lin : Linear Q) (pl : Plane Q L) (u : U ∈ frame Q L) (v : V ∈ frame Q L)
    (ne : U ≠ V) : (U ∩ V).Nonempty := by
  let S := frame Q L
  obtain ⟨sz,regular⟩ := frameInfo lin pl
  have eq : tri S = S := filter_true_of_mem fun T m => (mem_filter.mp (mem_filter.mp m).1).2
  have d3 (p) (hp : p ∈ U) : degree S p = 3 := by
    unfold degree
    rw [eq]
    exact regular p ((mem_filter.mp u).2 hp)
  have size := (mem_filter.mp (mem_filter.mp u).1).2
  have g : V ∈ S.erase U := mem_erase.mpr ⟨ne.symm,v⟩
  have total := incidence S U
  rw [sum_congr rfl d3,sum_const,smul_eq_mul,size,eq,← sum_erase_add _ _ u,
    inter_self,size,← sum_erase_add _ _ g] at total
  have other (T) (m : T ∈ (S.erase U).erase V) : (U ∩ T).card ≤ 1 :=
    lin U (mem_filter.mp (mem_filter.mp u).1).1 T
      (mem_filter.mp (mem_filter.mp (mem_erase.mp (mem_erase.mp m).2).2).1).1
      (mem_erase.mp (mem_erase.mp m).2).1.symm
  have le := sum_le_sum other
  change S.card = 7 at sz
  rw [sum_const,smul_eq_mul,card_erase_of_mem g,card_erase_of_mem u,sz] at le
  exact card_pos.mp (by omega)

theorem impossible (lin : Linear Q) (pl : Plane Q L) : ¬ Six (tri Q) := by
  rintro ⟨c,ok⟩
  have inj : Set.InjOn c ↑(frame Q L) := by
    intro U u V v e
    by_contra ne
    exact ok U (mem_filter.mp u).1 V (mem_filter.mp v).1 ne (meets lin pl u v ne) e
  have bound : ((frame Q L).image c).card ≤ 6 := by
    simpa using card_le_univ ((frame Q L).image c)
  rw [card_image_of_injOn inj,(frameInfo lin pl).1] at bound
  omega

theorem iffNoPlane (lin : Linear Q) (t : count Q 3 = 11)
    (top : ∀ p, degree Q p ≤ 4) (sep : apart Q) :
    Six (tri Q) ↔ ¬ ∃ F, Plane Q F :=
  ⟨fun h ⟨_,pl⟩ => impossible lin pl h,fun no => by_contra (fun bad => no (plane lin t top sep bad))⟩

theorem sixOrDone (lin : Linear Q) (sz : ∀ T ∈ Q, 2 ≤ T.card) (cap : ∀ T ∈ Q, T.card ≤ 3)
    (t : count Q 3 = 11) (top : ∀ p, degree Q p ≤ 4) (sep : apart Q) :
    Six (tri Q) ∨ Colorable Q := by
  by_cases ok : Six (tri Q)
  · exact Or.inl ok
  obtain ⟨_,pl⟩ := plane lin t top sep ok
  exact Or.inr (Pad.planeEleven lin sz cap t top sep pl)

end DoubleStar
end EFL13M33Three.Outside.Regular.Leaf
