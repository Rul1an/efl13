module
public import EFL13.M33Three.ReciprocalFourSpokes
public import EFL13.M33Three.ReciprocalRowObstruction
@[expose] public section
namespace EFL13M33Three.NineSplit
open EFL13Geometry EFL13Completion Finset Outside
open QuadNine (net Row Works Shade)
set_option maxHeartbeats 4800000
variable {Q A B C R G : Family} {T M N : Line} {a b c x y : Fin 13}

def lay (A : Family) (f g : Line → Fin 13) (L : Line) := if L ∈ A then f L else g L

theorem layOK {f g : Line → Fin 13} (u : Proper A f) (v : Proper B g)
    (ok : ∀ M ∈ B, ¬ Blocks A f M (g M)) : Proper (A ∪ B) (lay A f g) := by
  intro L l M m ne hit
  unfold lay
  split <;> split
  · next x y => exact u _ x _ y ne hit
  · next x y =>
    intro e
    exact ok _ ((mem_union.mp m).resolve_left y) ⟨L,x,hit,e⟩
  · next x y =>
    intro e
    exact ok _ ((mem_union.mp l).resolve_left x) ⟨M,y,by rwa [inter_comm],e.symm⟩
  next x y => exact v _ ((mem_union.mp l).resolve_left x) _ ((mem_union.mp m).resolve_left y) ne hit

theorem injOK {f : Line → Fin 13} (h : Set.InjOn f (↑A : Set Line)) : Proper A f :=
  fun _ m _ n ne _ e => ne (h m n e)

theorem joinThree (lin : Linear Q)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (aq : A ⊆ Q) (bq : B ⊆ Q) (cq : C ⊆ Q)
    (ha : ∀ L ∈ A, a ∈ L ∧ b ∉ L ∧ c ∉ L ∧ L.card ≤ 3)
    (hb : ∀ L ∈ B, b ∈ L ∧ a ∉ L ∧ c ∉ L ∧ L.card = 2)
    (hc : ∀ L ∈ C, c ∈ L ∧ a ∉ L ∧ b ∉ L ∧ L.card = 2)
    (sa : A.card ≤ 4) (sb : B.card ≤ 4) (sc : C.card ≤ 4) :
    ∃ f : Line → Fin 13, Proper (A ∪ B ∪ C) f ∧ ∀ L ∈ A ∪ B ∪ C, 9 ≤ (f L).val := by
  obtain ⟨u,iu,hu⟩ := fourSpokes A sa (fun _ _ => False) (fun _ _ => False)
    (by simp) (by simp) (by simp) (by simp)
  have ab' := rowObstruction lin ab aq bq
    (fun L l => ⟨(ha L l).1,(ha L l).2.1,(ha L l).2.2.2⟩)
    (fun L l => ⟨(hb L l).1,(hb L l).2.1,(hb L l).2.2.2⟩) u iu
  obtain ⟨v,iv,hv⟩ := fourSpokes B sb (Blocks A u) (fun _ _ => False)
    ab'.1 (by simp) ab'.2.1 (by simp)
  have ac' := rowObstruction lin ac aq cq
    (fun L l => ⟨(ha L l).1,(ha L l).2.2⟩)
    (fun L l => ⟨(hc L l).1,(hc L l).2.1,(hc L l).2.2.2⟩) u iu
  have bc' := rowObstruction lin bc bq cq
    (fun L l => ⟨(hb L l).1,(hb L l).2.2.1,by have := (hb L l).2.2.2; omega⟩)
    (fun L l => ⟨(hc L l).1,(hc L l).2.2⟩) v iv
  obtain ⟨w,iw,hw⟩ := fourSpokes C sc (Blocks A u) (Blocks B v)
    ac'.1 bc'.1 ac'.2.1 (bc'.2.2 (fun L l => (hb L l).2.2.2))
  have p := layOK (injOK iu) (injOK iv) (fun M m => (hv M m).2.1)
  refine ⟨_,layOK p (injOK iw) ?_,?_⟩
  · rintro M m ⟨L,l,h,e⟩
    unfold lay at e
    split at e
    · next x => exact (hw M m).2.1 ⟨L,x,h,e⟩
    next x => exact (hw M m).2.2 ⟨L,(mem_union.mp l).resolve_left x,h,e⟩
  intro L l
  simp only [lay]
  split
  · next h =>
    split
    · next x => exact (hu L x).1
    next x => exact (hv L ((mem_union.mp h).resolve_left x)).1
  next h => exact (hw L ((mem_union.mp l).resolve_left h)).1

theorem layLowHigh {f g : Line → Fin 13}
    (pf : Proper A f) (lo : ∀ L ∈ A, (f L).val < 9)
    (pg : Proper B g) (hi : ∀ L ∈ B, 9 ≤ (g L).val)
    (incl : Q ⊆ A ∪ B) : Colorable Q := by
  have h := layOK pf pg (by
    rintro M m ⟨L,l,_,e⟩
    have := lo L l
    have := hi M m
    omega)
  refine ⟨fun L => lay A f g L.val,?_⟩
  intro M N ne hit
  obtain ⟨i,u,v⟩ := hit
  exact h _ (incl M.property) _ (incl N.property) (fun eq => ne (Subtype.ext eq)) ⟨i,mem_inter.mpr ⟨u,v⟩⟩

end EFL13M33Three.NineSplit
