module
public import EFL13.M33Three.QuadNineDone
public import EFL13.M33Three.QuadNineDemand
public import EFL13.M33Three.FiveVacancyCounts
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer doubleCount deg)
set_option maxHeartbeats 2600000
variable {F : Finset Line} {L M : Line}

structure Quad (F : Finset Line) (L : Line) : Prop where
  g : Space F
  hl : L ∈ F
  four : L.card = 4
  cap : ∀ M ∈ F, M ≠ L → M.card ≤ 3
  many : 8 ≤ EFL13Geometry.count F 3

def demand (F : Finset Line) (L : Line) := ∑ x ∈ L, need (r F L x)
def saturated (F : Finset Line) (L : Line) := L.filter (fun x => r F L x = 4)

theorem Quad.anc (S : Quad F L) (m : M ∈ Anc F L) :
    M.card = 3 ∧ (M ∩ L).card = 1 ∧ (M \ L).card = 2 := by
  obtain ⟨fm,ne,d,two⟩ := mem_filter.mp m
  have one := meet_le S.g S.hl fm ne
  have pos : (M ∩ L).card ≠ 0 := fun eq => d
    (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp eq))
  have sz := S.cap M fm ne
  have eq := card_sdiff_add_card_inter M L
  omega

theorem Quad.tally (S : Quad F L) :
    EFL13Geometry.count F 3 = (Anc F L).card + (outer F L).card := by
  have d : Disjoint (Anc F L) (outer F L) :=
    anc_disjoint_out.mono_right (filter_subset _ _)
  rw [← card_union_of_disjoint d]
  unfold EFL13Geometry.count
  apply congrArg Finset.card
  ext M
  constructor
  · intro hm
    obtain ⟨m,sz⟩ := mem_filter.mp hm
    by_cases dis : Disjoint M L
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨m,dis⟩,sz⟩)
    have ne : M ≠ L := by rintro rfl; have := S.four; omega
    have one := meet_le S.g S.hl m ne
    have c := card_sdiff_add_card_inter M L
    exact mem_union_left _ (mem_filter.mpr ⟨m,ne,dis,by omega⟩)
  · intro hm
    rcases mem_union.mp hm with a|o
    · exact mem_filter.mpr ⟨(mem_filter.mp a).1,(S.anc a).1⟩
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp o).1).1,(mem_filter.mp o).2⟩

theorem Quad.row (S : Quad F L) (x) (hx : x ∈ L) :
    r F L x ≤ 4 ∧ r F L x ≤ degree3 F x := by
  have b := left_budget S.g hx
  rw [card_sdiff_of_subset (subset_univ L),card_univ,Fintype.card_fin,S.four] at b
  refine ⟨by omega,card_le_card ?_⟩
  intro M hm
  obtain ⟨a,ma⟩ := mem_thru.mp hm
  exact mem_filter.mpr ⟨(mem_filter.mp a).1,(S.anc a).1,ma⟩

theorem Quad.inequalities (S : Quad F L) :
    4*demand F L + 5*(Anc F L).card ≤ 80 ∧
    3*demand F L + 5*(Anc F L).card ≤ 60 + 5*(saturated F L).card := by
  have rows : (∑ x ∈ L, r F L x) = (Anc F L).card := by
    simpa only [one_mul,deg,r] using doubleCount (Anc F L) L 1
      (fun _ hm => (S.anc hm).2.1)
  have hits : (∑ x ∈ L, if r F L x = 4 then 5 else 0) = 5*(saturated F L).card := by
    rw [← sum_filter,sum_const,smul_eq_mul,Nat.mul_comm]
    rfl
  unfold demand
  rw [← rows,← hits]
  constructor
  · rw [mul_sum,mul_sum,← sum_add_distrib]
    calc
      _ ≤ ∑ _x ∈ L, 20 := by
        apply sum_le_sum
        intro x hx
        have := (S.row x hx).1
        unfold need
        omega
      _ = 80 := by rw [sum_const,S.four];decide
  · rw [mul_sum,mul_sum,← sum_add_distrib]
    have eq : 60 = ∑ _x ∈ L, 15 := by rw [sum_const,S.four];decide
    rw [eq,← sum_add_distrib]
    apply sum_le_sum
    intro x hx
    have := (S.row x hx).1
    unfold need
    split <;> omega

theorem Quad.budget (S : Quad F L) :
    Colorable F ∨ demand F L ≤ 8 + 3*(outer F L).card := by
  by_cases ok : demand F L ≤ 8 + 3*(outer F L).card
  · exact Or.inr ok
  have t := S.tally
  have many := S.many
  obtain ⟨a,b⟩ := S.inequalities
  have big : 1 < (saturated F L).card := by omega
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp big
  obtain ⟨lx,dx⟩ := mem_filter.mp hx
  obtain ⟨ly,dy⟩ := mem_filter.mp hy
  exact .inl (twoFull S.g.size S.g.linear S.hl S.four S.cap (by omega)
    lx ly ne (dx ▸ (S.row x lx).2) (dy ▸ (S.row y ly).2))

end EFL13M33Three.QuadNine
