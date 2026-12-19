module
public import EFL13.M33Three.TwinFanFibres
public import EFL13.M33Three.TwinFanCheck0
public import EFL13.M33Three.TwinFanCheck1
public import EFL13.M33Three.TwinFanCheck2
public import EFL13.M33Three.TwinFanCheck3
public import EFL13.M33Three.TwinFanCheck4
@[expose] public section
namespace EFL13M33Three.Outside.Regular.TwinFan
open EFL13Geometry EFL13Completion Finset EFLMask
variable {F L M A B G T : Line} {Q : Family}

theorem matchAll (e : signature F L M = signature G A B) :
    ∃ σ : Equiv.Perm (Fin 13), F.map σ.toEmbedding = G ∧
        L.map σ.toEmbedding = A ∧ M.map σ.toEmbedding = B := by
  classical
  let src := labels F L M
  let dst := labels G A B
  let maps (t) := Fintype.equivOfCardEq (agree e t)
  let σ := (Equiv.sigmaFiberEquiv src).symm.trans
    ((Equiv.sigmaCongrRight maps).trans (Equiv.sigmaFiberEquiv dst))
  have eq (p) : dst (σ p) = src p := (maps (src p) ⟨p,rfl⟩).property
  refine ⟨σ,?_,?_,?_⟩
  all_goals
    ext z
    obtain ⟨p,rfl⟩ := σ.surjective z
    have := eq p
    simp only [src,dst,labels,Prod.mk.injEq,decide_eq_decide] at this
    simp only [mem_map_equiv]
    grind

theorem transport (r : Root G A B) (lin : Linear Q)
    (sizes : ∀ T ∈ Q, T.card = 2 ∨ T.card = 3) (all : Shape Q F L M)
    (eq : signature F L M = signature G A B) : Colorable Q := by
  obtain ⟨σ,hf,hl,hm⟩ := matchAll eq
  exact r.colour lin sizes all σ hf hl hm

theorem two (lin : Linear Q) (sizes : ∀ T ∈ Q, T.card = 2 ∨ T.card = 3)
    (all : Shape Q F L M) (seven : F.card = 7)
    (l : L.card = 3) (m : M.card = 3) (a : (F ∩ L).card = 1) (b : (F ∩ M).card = 1)
    (le : (L ∩ M).card ≤ 1) : Colorable Q := by
  have n := card_le_card (show F ∩ (L ∩ M) ⊆ L ∩ M from inter_subset_right)
  rcases (by omega : (L ∩ M).card = 0 ∨ (L ∩ M).card = 1) with e|e
  · apply transport root2 lin sizes all
    have z : (F ∩ (L ∩ M)).card = 0 := by omega
    rw [signature,seven,l,m,a,b,e,z]
    decide +kernel
  rcases (by omega : (F ∩ (L ∩ M)).card = 0 ∨ (F ∩ (L ∩ M)).card = 1) with z|z
  · apply transport root3 lin sizes all
    rw [signature,seven,l,m,a,b,e,z]
    decide +kernel
  apply transport root4 lin sizes all
  rw [signature,seven,l,m,a,b,e,z]
  decide +kernel

theorem one (lin : Linear Q) (sizes : ∀ T ∈ Q, T.card = 2 ∨ T.card = 3)
    (all : Shape Q F L ∅) (seven : F.card = 7) (l : L.card = 3)
    (a : (F ∩ L).card = 1) : Colorable Q := by
  apply transport root1 lin sizes all
  rw [signature,seven,l,a,inter_empty,inter_empty,inter_empty]
  decide +kernel

theorem none (lin : Linear Q) (sizes : ∀ T ∈ Q, T.card = 2 ∨ T.card = 3)
    (all : Shape Q F ∅ ∅) (seven : F.card = 7) : Colorable Q := by
  apply transport root0 lin sizes all
  rw [signature,seven,inter_empty,inter_empty,inter_empty]
  decide +kernel

end EFL13M33Three.Outside.Regular.TwinFan
