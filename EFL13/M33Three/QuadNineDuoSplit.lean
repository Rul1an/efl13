module
public import EFL13.M33Three.QuadNineDuoFinish
@[expose] public section
namespace EFL13M33Three.QuadNine.Duo
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable {F : Finset Line} {L : Line} {x y : Point} {i j : Fin 4} {e f M : Line}

structure Split (F : Finset Line) (L : Line) (H : Line → Fin 4) : Prop where
  good : OutsideProper F L H
  count : ((outer F L).filter (fun M => H M ≠ 3)).card = 3
  unique : ∀ M ∈ outer F L, ∀ N ∈ outer F L, H M ≠ 3 → H M = H N → M = N

theorem splitFive (n : (outer F L).card = 5)
    (u : e ∈ outer F L) (v : f ∈ outer F L) (ne : e ≠ f) (dis : Disjoint e f) :
    ∃ H, Split F L H := by
  classical
  let T := ((outer F L).erase e).erase f
  have t : T.card = 3 := by
    rw [show T = _ from rfl,card_erase_of_mem (mem_erase.mpr ⟨ne.symm,v⟩),
      card_erase_of_mem u,n]
  let g : ↥T ≃ Fin 3 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,t])
  let H (M : Line) : Fin 4 := if h : M ∈ T then (g ⟨M,h⟩).castSucc else 3
  have inside (M) : H M ≠ 3 ↔ M ∈ T := by
    by_cases q : M ∈ T
    · simp only [H,dite_eq_left q,iff_true_intro q,iff_true]
      exact (by decide : ∀ i : Fin 3, i.castSucc ≠ 3) _
    simp [H,q]
  have sep (M N : Line) (d : H M ≠ 3) (eq : H M = H N) : M = N := by
    have m := (inside M).mp d
    have w := (inside N).mp (eq ▸ d)
    simp only [H,dite_eq_left m,dite_eq_left w,Fin.castSucc_inj] at eq
    exact congrArg Subtype.val (g.injective eq)
  have last (M) (m : M ∈ outer F L) (q : H M = 3) : M = e ∨ M = f := by
    by_contra! h
    exact (inside M).mpr (mem_erase.mpr ⟨h.2,mem_erase.mpr ⟨h.1,m⟩⟩) q
  refine ⟨H,?_,?_,fun M _ N _ => sep M N⟩
  · intro M m N w d h eq
    by_cases z : H M = 3
    · have a := last M m z
      have b := last N w (eq.symm.trans z)
      rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> first | exact d rfl | exact h dis | exact h dis.symm
    exact d (sep M N z eq)
  have sub : T ⊆ outer F L := fun _ h => (mem_erase.mp (mem_erase.mp h).2).2
  have eq : (outer F L).filter (fun M => H M ≠ 3) = T := by
    ext M
    rw [mem_filter,inside]
    exact ⟨And.right,fun m => ⟨sub m,m⟩⟩
  rwa [eq]

theorem sixPoints (S : Quad F L) {R : Finset Line} (sub : R ⊆ outer F L)
    (sz : R.card = 3) : 6 ≤ (R.biUnion id).card := by
  obtain ⟨A,B,C,ab,ac,bc,rfl⟩ := card_eq_three.mp sz
  have m := sub (show A ∈ ({A,B,C} : Finset Line) by simp)
  have n := sub (show B ∈ ({A,B,C} : Finset Line) by simp)
  have p := sub (show C ∈ ({A,B,C} : Finset Line) by simp)
  have small {U V} (a : U ∈ outer F L) (b : V ∈ outer F L) (d : U ≠ V) :
      (U ∩ V).card ≤ 1 :=
    S.g.linear U (mem_filter.mp (mem_filter.mp a).1).1 V (mem_filter.mp (mem_filter.mp b).1).1 d
  have d := small m n ab
  have h := small m p ac
  have k := small n p bc
  have g := card_union_add_card_inter B C
  have w := card_union_add_card_inter A (B ∪ C)
  have ub := card_union_le (A ∩ B) (A ∩ C)
  rw [inter_union_distrib_left] at w
  rw [(mem_filter.mp n).2,(mem_filter.mp p).2] at g
  rw [(mem_filter.mp m).2] at w
  have eq : ({A,B,C} : Finset Line).biUnion id = A ∪ (B ∪ C) := by
    ext x
    simp
  rw [eq]
  omega

end EFL13M33Three.QuadNine.Duo
