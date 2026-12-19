module
public import EFL13.M33Three.ReciprocalTwoBatchLongLast
@[expose] public section
namespace EFL13M33Three.QuadNine.OddThree.LongRows
open Finset LL Mono39 Walk8 Fork7 EFL13Completion
open EFL13Geometry (Family count)
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 4800000
set_option autoImplicit false

def ThirdFull : Prop :=
  ∀ t ∈ lev5, ∀ T, Stripe3.Listed T t → (∀ M ∈ T, M.card = 3) →
  ∀ R : Rows4, ValidRows T R → (∀ i, (R i).card = if i = 3 then 0 else 4) →
    ∃ (σ : Point ↪ Point) (f : Line → Shade) (v : Shade) (p : Board),
      firstNine.map σ = firstNine ∧ send σ T = T ∧ Works firstNine T f ∧
      LongBranches T f v p ∧ ∀ i, Fits (fun e => f (e.map σ)) v (R i)

theorem triplePlan (bank : ThirdFull) {t : Rep} (ht : t ∈ lev5)
    {T : Family} (ls : Stripe3.Listed T t) (tri : ∀ M ∈ T, M.card = 3)
    {R : Rows4} (valid : ValidRows T R)
    (shape : ∀ i, (R i).card = if i = 3 then 0 else 4) :
    Nonempty (OddTwo.Plan firstNine T R) := by
  obtain ⟨σ,f,u,p,sy,st,good,cells,fit⟩ := bank t ht _ ls tri _ valid shape
  have large : 8 ≤ mass (fun i => send σ (R i)) := by
    simp only [mass,send_size,shape]
    decide +kernel
  have ret : Nonempty (OddTwo.Plan (firstNine.map σ) (send σ T) (fun i => send σ (R i))) := by
    rw [sy,st]
    exact longPlan (moveValid valid sy st) large good (fun i => pushFits (fit i)) cells.robust
  obtain ⟨D⟩ := ret
  exact D.pull

theorem tripleLast (bank : ThirdFull) : LastTriple := by
  intro F L S _ n P size
  have stage := stage5 S
  obtain ⟨t,g,σ,y,lab⟩ := stage _ (Subset.rfl : outer F L ⊆ outer F L) n
  have ls : Stripe3.Listed (send σ (outer F L)) t := by
    simpa only [Stripe3.Listed,reprOf,send,image_image,Function.comp_def] using lab
  let R (i : Fin 4) := send σ (P.R i)
  have rows (i : Fin 4) : Row firstNine (R i) := y ▸ (P.edge S i).sendTo σ
  have sub (i : Fin 4) : R i ⊆ net firstNine (send σ (outer F L)) := by
    intro e h
    obtain ⟨M,m,rfl⟩ := mem_image.mp h
    rw [← y]
    exact inNet_send σ (S.onRows P i m)
  have dis (i j : Fin 4) (ne : i ≠ j) := send_apart σ (P.apart S ne)
  have tr : ∀ M ∈ send σ (outer F L), M.card = 3 := by
    intro M m
    obtain ⟨N,h,rfl⟩ := mem_image.mp m
    rw [card_map]
    exact (mem_filter.mp h).2
  have valid : ValidRows (send σ (outer F L)) R := ⟨rows,sub,dis⟩
  have shape (i : Fin 4) : (R i).card = if i = 3 then 0 else 4 := by
    unfold R
    rw [send_size,size]
  have lift : Nonempty (OddTwo.Plan ((outside L).map σ) (send σ (outer F L)) R) := by
    rw [y]
    exact triplePlan bank g ls tr valid shape
  obtain ⟨D⟩ := lift
  obtain ⟨D'⟩ := OddTwo.Plan.pull (A := P.R) (σ := σ) D
  exact D'.finish S
end EFL13M33Three.QuadNine.OddThree.LongRows
