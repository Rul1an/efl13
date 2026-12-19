module
public import EFL13.M33Three.QuadNineNarrow
public import EFL13.M33Three.QuadNineWide
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg doubleCount)
open EFL13Geometry (count)
set_option maxHeartbeats 4200000
variable {F : Finset Line} {L : Line}
theorem Quad.density (S : Quad F L) (x : Point) (hx : x ∈ outside L) :
    deg (Anc F L) x + 2*deg (outer F L) x ≤ 8 := by
  have degBound := S.degree x hx
  have both : deg (Anc F L) x + deg (outer F L) x ≤ deg (Vacancy.core F L) x := by
    unfold deg
    have d : Disjoint (thru (Anc F L) x) (thru (outer F L) x) :=
      disjoint_filter_filter (anc_disjoint_out.mono_right (filter_subset _ _))
    rw [← card_union_of_disjoint d]
    apply card_le_card
    intro N n
    rcases mem_union.mp n with a|b
    · exact mem_thru.mpr ⟨mem_union_left _ (mem_thru.mp a).1,(mem_thru.mp a).2⟩
    · exact mem_thru.mpr ⟨mem_union_right _ (mem_filter.mp (mem_thru.mp b).1).1,(mem_thru.mp b).2⟩
  omega

theorem Quad.triangleBound (S : Quad F L) :
    count F 3 + 2*(outer F L).card ≤ 36 := by
  have mass : (∑ x ∈ outside L, deg (Anc F L) x) = 2*(Anc F L).card := by
    apply doubleCount
    intro M h
    have eq : M ∩ outside L = M \ L := by ext; simp [outside]
    rw [eq]
    exact (S.anc h).2.2
  have tr : (∑ x ∈ outside L, deg (outer F L) x) = 3*(outer F L).card := by
    apply doubleCount
    intro M h
    rw [inter_eq_left.mpr (exteriorSub h)]
    exact (mem_filter.mp h).2
  have total : (∑ x ∈ outside L, (deg (Anc F L) x + 2*deg (outer F L) x)) ≤
      ∑ _x ∈ outside L, 8 := sum_le_sum S.density
  rw [sum_add_distrib,← mul_sum,mass,tr,sum_const,S.nine,smul_eq_mul] at total
  rw [S.tally]
  omega

def LowAnchor (F : Finset Line) (L : Line) :=
  count F 3 ≤ 14 + (outer F L).card ∧ ∃ a ∈ L, r F L a ≤ 2

def Hub (F : Finset Line) (L : Line) :=
  ∃ x ∈ outside L, 2 ≤ deg (outer F L) x ∧ deg (outer F L) x ≤ 4 ∧
    deg (Anc F L) x < deg (outer F L) x ∧ deg (Anc F L) x ≤ 2 ∧
    deg (Anc F L) x + 2*deg (outer F L) x ≤ 8

theorem Quad.lanes (S : Quad F L) (fail : ¬Colorable F) : LowAnchor F L ∨ Hub F L := by
  by_cases many : ∀ a ∈ L, 3 ≤ r F L a
  · right
    have bad : ¬ ∀ e ∈ E F L, deg (outer F L) e.2 ≤ max 1 (deg (Anc F L) e.2) :=
      fun h => fail (S.wide many h)
    push Not at bad
    obtain ⟨e,m,q⟩ := bad
    have hx : e.2 ∈ outside L :=
      mem_sdiff.mpr ⟨mem_univ _,(mem_E.mp (show (e.1,e.2) ∈ E F L from m)).2.1⟩
    have d := S.density _ hx
    exact ⟨e.2,hx,by omega,by omega,by omega,by omega,d⟩
  left
  push Not at many
  obtain ⟨x,hx,lo⟩ := many
  have rows : (∑ x ∈ L, r F L x) = (Anc F L).card := by
    simpa only [one_mul,deg,r] using doubleCount (Anc F L) L 1
      (fun _ hm => (S.anc hm).2.1)
  have bd : (∑ y ∈ L.erase x, r F L y) ≤ ∑ _y ∈ L.erase x, 4 :=
    sum_le_sum fun y h => (S.row y (mem_erase.mp h).2).1
  rw [sum_const,card_erase_of_mem hx,S.four,smul_eq_mul] at bd
  rw [← add_sum_erase L _ hx] at rows
  rw [LowAnchor,S.tally]
  exact ⟨by omega,x,hx,by omega⟩

theorem Quad.sieve (S : Quad F L) (many : 15 ≤ count F 3) :
    Colorable F ∨ (Crossing F L ∧ count F 3 + 2*(outer F L).card ≤ 36 ∧
      (LowAnchor F L ∨ Hub F L)) := by
  by_cases done : Colorable F
  · exact Or.inl done
  have choice := (S.dichotomy.resolve_left done).2.2
  exact Or.inr ⟨choice.resolve_right (fun k => by have := k.1; omega),S.triangleBound,S.lanes done⟩

end EFL13M33Three.QuadNine
