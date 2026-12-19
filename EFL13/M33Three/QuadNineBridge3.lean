module
public import EFL13.M33Three.QuadNineCold3
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 3600000
variable {F : Finset Line} {L M N : Line} {p : Lab} {u : Shade}
namespace Stripe3
open Cells
open EFLOuter (mask)
open EFL13Geometry (Family)
variable {D : Board} {G : Line} {roots : List ℕ} {rs : List Ticket} {b cut : ℕ}

theorem certify (ls : Listed (model G) roots) (ok : check roots D = true)
    (index : tickets roots D = rs) (checked : pass b cut rs D = true)
    (hb : b ≤ 4) (cost : deg (model G) 0 = b+1) (g : G.card = 3) : Bank3 G := by
  intro R h n sub apart bound
  have tr : ∀ M ∈ model G, M.card = 3 := by
    intro M m
    simp only [model,mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl
    · decide +kernel
    · decide +kernel
    · exact g
  have tickets4 (i : Fin 4) : ∃ v ∈ rs, Matches D (R i) v := by
    rw [← index]
    exact match_ticket D ls tr (h i) (n i) (sub i)
  choose f mem m using tickets4
  have inj : Function.Injective f := by
    intro i j e
    by_contra ne
    obtain ⟨M,q⟩ := card_pos.mp (by rw [n i];decide : 0 < (R i).card)
    have bit := ((m i).mem (mask M)).mpr (mem_image_of_mem _ q)
    exact clash ((m i).apart (m j) (apart i j ne)) bit (e ▸ bit)
  let A := univ.image f
  have size : A.card = 4 := by rw [show A = univ.image f from rfl,card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  have dis : Apart A := by
    intro x hx y hy d
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact (m i).apart (m j) (apart i j (fun e => d (congrArg f e)))
  have cap : charge A ≤ b := by
    unfold charge A
    rw [sum_image inj.injOn]
    simp only [fun i => (m i).cost,← sum_filter,sum_const,smul_eq_mul,mul_one]
    rw [cost] at bound
    exact Nat.le_of_lt_succ bound
  have incl (v : Ticket) (i : v ∈ A) : v ∈ rs := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp i
    exact mem j
  obtain ⟨k,live,common⟩ := pass_ok hb checked size dis incl cap
  obtain ⟨c,w,pick⟩ := colors ls ok live
  refine ⟨c,w,?_⟩
  intro i
  exact (m i).valid k c (common (f i) (mem_image_of_mem _ (mem_univ i)))
    (fun M j => pick M (sub i j))
end Stripe3
end EFL13M33Three.QuadNine
