module
public import EFL13.M33Three.QuadNineForkExtend
@[expose] public section
namespace EFL13M33Three.QuadNine.Fork
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {F : Finset Line} {L : Line} {x y : Point} {i j : Fin 4} {e f M : Line}
namespace Setup
variable (B : Setup F L)

open scoped Classical
def regular (x : Point) := (B.longRows x).card + deg (outer F L) x ≤ 3

theorem feasible (hx : x ∈ outside L) : ∃ f, B.valid x f := by
  have n : (B.opts x 3).Nonempty := card_pos.mp (lt_of_lt_of_le (by simp) (B.listSize hx 3))
  obtain ⟨f,h,_⟩ := B.extend hx _ (Subset.refl _) n subset_union_left
  exact ⟨f,h⟩

theorem canLow (m : x ∈ B.gap 3) (off : low (B.p x) ∉ cols F L B.base (B.anchor 3)) :
    ∃ c ∈ B.allow x, c ∉ palette := by
  have hx := (mem_sdiff.mp m).1
  let D := B.opts x 3 \ palette
  have pos : D.Nonempty := by
    refine ⟨_,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,?_⟩,lowOff (B.p x)⟩⟩
    exact fun h => (mem_union.mp h).elim off (B.pointFree hx)
  have covers : B.opts x 3 ⊆ D ∪ B.highs x := by
    intro c h
    by_cases q : c ∈ palette
    · exact mem_union_right _ (B.highOnly h q)
    exact mem_union_left _ (mem_sdiff.mpr ⟨h,q⟩)
  obtain ⟨f,v,l⟩ := B.extend hx D sdiff_subset pos covers
  exact ⟨_,mem_filter.mpr ⟨mem_univ _,f,v,rfl⟩,
    (mem_sdiff.mp (l (mem_filter.mpr ⟨mem_univ _,m⟩))).2⟩

theorem allOpts (q : 3 ∈ B.rows x) (r : B.regular x) : B.opts x 3 ⊆ B.allow x := by
  intro c m
  let V := fun i : Fin 4 => if i = 3 then ({c} : Finset (Fin 13)) else B.highs x
  have hall (U) (s : U ⊆ B.rows x) : U.card ≤ (U.biUnion V).card := by
    by_cases q : ∃ i ∈ U, i ≠ (3 : Fin 4)
    · obtain ⟨i,n,g⟩ := q
      have sub : B.highs x ⊆ U.biUnion V := fun _ h => mem_biUnion.mpr ⟨i,n,by simpa [V,g] using h⟩
      have u := card_le_card s
      have t := pred_card_le_card_erase (s := B.rows x) (a := 3)
      have k := B.highsSize x
      unfold regular longRows at r
      exact le_trans (by omega) (card_le_card sub)
    push Not at q
    rcases U.eq_empty_or_nonempty with rfl|⟨i,n⟩
    · simp
    have cap : U.card ≤ 1 := card_le_one.mpr (fun _ a _ b => (q _ a).trans (q _ b).symm)
    exact cap.trans (card_pos.mpr ⟨c,mem_biUnion.mpr ⟨i,n,by simp [V,q i n]⟩⟩)
  obtain ⟨f,inj,v⟩ := matchOn (B.rows x) V hall
  refine mem_filter.mpr ⟨mem_univ _,f,⟨inj,?_⟩,by simpa [V] using v 3 q⟩
  intro i n
  by_cases e : i = 3
  · subst i
    rwa [show f 3 = c by simpa [V] using v 3 q]
  exact B.highList x i (by simpa [V,e] using v i n)

end Setup
end EFL13M33Three.QuadNine.Fork
