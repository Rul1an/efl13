module
public import EFL13.M33Three.FanoFull52
@[expose] public section
namespace EFL13M33Three.Outside.Regular
open EFL13Geometry EFL13Completion Finset
variable {Q S : Family}

def AllMeet (S : Family) := ∀ T ∈ S, ∀ U ∈ S, (T ∩ U).Nonempty

theorem clique_support (lin : Linear Q) (sub : S ⊆ tri Q) (num : S.card = 7)
    (meet : AllMeet S) : ∃ F : Line, F.card = 7 ∧ (withinSet Q F).card = 7 := by
  have ts : tri S = S := filter_eq_self.mpr fun T ht => (mem_filter.mp (sub ht)).2
  have ls : Linear S := fun T ht U hu => lin T (mem_filter.mp (sub ht)).1 U (mem_filter.mp (sub hu)).1
  have atMost (p : Fin 13) : degree S p ≤ 3 := by
    let B := (tri S).filter (p ∈ ·)
    have le : B.card ≤ 6 := degree_le_six ls p
    have bs : B ⊆ S := ts ▸ filter_subset (p ∈ ·) (tri S)
    obtain ⟨T,st,out⟩ := exists_mem_notMem_of_card_lt_card (show B.card < S.card by omega)
    have np : p ∉ T := fun h => out (mem_filter.mpr ⟨ts.symm ▸ st,h⟩)
    have non (L : Line) (hl : L ∈ B) : (T ∩ L).Nonempty := meet T st L (bs hl)
    choose v hv using non
    refine le_trans (card_le_card_of_injOn (s:=B) (t:=T) (fun L => if h : L ∈ B then v L h else p) ?_ ?_) (mem_filter.mp (sub st)).2.le
    · intro L hl
      change L ∈ B at hl
      simp only [dite_eq_left hl]
      exact (mem_inter.mp (hv L hl)).1
    · intro L hl M hm he
      change L ∈ B at hl
      change M ∈ B at hm
      simp only [dite_eq_left hl,dite_eq_left hm] at he
      by_contra ne
      have dis := EFL13M33Three.punctured_disjoint ls p (bs hl) (bs hm)
        (mem_filter.mp hl).2 (mem_filter.mp hm).2 ne
      have a := mem_inter.mp (hv L hl)
      have b := mem_inter.mp (hv M hm)
      have vn : v L hl ≠ p := fun e => np (e ▸ a.1)
      exact disjoint_left.mp dis (mem_erase.mpr ⟨vn,a.2⟩) (mem_erase.mpr ⟨vn,he.symm ▸ b.2⟩)
  let F : Line := S.biUnion id
  have full (p) (hp : p ∈ F) : degree S p = 3 := by
    obtain ⟨T,st,pt⟩ := mem_biUnion.mp hp
    change p ∈ T at pt
    have eq := hits_exact ls (show T ∈ tri S from ts.symm ▸ st)
    have emp : away S T = ∅ := by
      apply eq_empty_of_forall_notMem
      intro U hu
      obtain ⟨tu,zero⟩ := mem_filter.mp hu
      exact (card_pos.mpr (meet T st U (ts ▸ tu))).ne' zero
    change _ + _ = (tri S).card + 2 at eq
    rw [ts,num,emp,card_empty,← add_sum_erase _ _ pt] at eq
    have bound := sum_le_sum (s:=T.erase p) (fun y _ => atMost y)
    rw [sum_const,smul_eq_mul,card_erase_of_mem pt,(mem_filter.mp (sub st)).2] at bound
    have := atMost p
    omega
  have inside (T) (ht : T ∈ S) : T ⊆ F := fun _ hz => mem_biUnion.mpr ⟨T,ht,hz⟩
  have size : F.card = 7 := by
    have h := incidence S F
    have val (T) (ht : T ∈ S) : (F ∩ T).card = 3 := by
      rw [inter_eq_right.mpr (inside T ht),(mem_filter.mp (sub ht)).2]
    rw [ts,sum_congr rfl full,sum_congr rfl val,sum_const,sum_const,smul_eq_mul,smul_eq_mul,num] at h
    omega
  have incl : S ⊆ withinSet Q F := fun T ht => mem_filter.mpr ⟨sub ht,inside T ht⟩
  have upper := sum_le_sum (s:=F) (fun p hp => point_room lin F p hp)
  rw [sum_add_distrib,← mul_sum,inside_sum,sum_const,sum_const,smul_eq_mul,smul_eq_mul,size] at upper
  have := card_le_card incl
  exact ⟨F,size,by omega⟩
end EFL13M33Three.Outside.Regular
