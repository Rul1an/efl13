module
public import EFL13.M33Three.FiveThird
public import EFL13.M33Three.FiveLast
public import EFL13.M33Three.FiveConnect

@[expose] public section
namespace EFL13M33Three.TriFive
open Tri345 FourRepair EFL13Geometry EFL13Completion Finset BKW NineSplit
open Outside Outside.Regular FiveBoard
variable {Q H : Family} {T A B C : Line} {a b c k x y z : Fin 13} {g : Line → Fin 13}

set_option maxHeartbeats 600000 in
theorem plan245 (lin : Linear Q) (bc : b ≠ c) (eq : T = {a,b,c}) (ht : T ∈ tri Q)
    (dc : degree Q c = 2)
    (na : (adj Q a).card = 2) (nb : (adj Q b).card = 4) (nc : (adj Q c).card = 8)
    (four : (away Q T).card = 4)
    (low : ∀ L ∈ core Q T, (g L).val < 9) (pg : Proper (core Q T) g)
    (lk : k.val < 9) (blankK : ∀ L ∈ core Q T, (L ∩ T).Nonempty → g L ≠ k) :
    ∃ ms, Plan Q T g k a b c ms := by
  let W := adj Q a ∩ adj Q b ∩ adj Q c
  have ct : c ∈ T := by simp [eq]
  have both := overlap lin ht (b := b) (c := c) (by simp [eq]) ct (by omega)
  have pair : ∀ x y, x ≠ y → freq Q T x + freq Q T y ≤ 5 := fun _ _ h => freqPair lin four h
  have few (x) : freq Q T x ≤ 4 := (card_le_card (filter_subset _ _)).trans_eq four
  let S := avail Q T c g k
  let s := fun x => (S x).card
  have sup (x) (hx : x ∈ adj Q c) :
      5 + mark (adj Q a) x + mark (adj Q b) x ≤ s x + freq Q T x := by
    have := supplyFive lin eq ht g k hx
    unfold s S freq mark
    omega
  obtain ⟨x,hx,y,hy,xy,lx,ly,rem⟩ :=
    orderEight (W := W) rfl na nc both (freqSum four _) pair few sup
  obtain ⟨i,hi,j,hj,ij,si,sj,dij⟩ :=
    firstPair (W := W) (x := x) (y := y) S c g Q T lx ly
  obtain ⟨z,hz,zx,zy,three,last⟩ := third8 nc rem pair (fun w h => by have := sup w h;omega)
  have le : ({i,j} : Line).card ≤ 2 := (card_insert_le _ _).trans (by simp)
  obtain ⟨l,hl,no⟩ := fresh (A := S z) (D := {i,j}) (by change 3 ≤ (S z).card at three;omega)
  simp only [mem_insert,mem_singleton,not_or] at no
  obtain ⟨P,seven,sub⟩ := sevenLeft ht ct dc low lk blankK
  obtain ⟨w,hw,wx,wy,wz,q,hq,qi,qj,ql,diff⟩ :=
    close8 pg seven sub nc ij no.1 no.2 hi hj hl last
  refine ⟨[⟨c,x,i⟩,⟨c,y,j⟩,⟨c,z,l⟩,⟨c,w,q⟩],le_rfl,?_,?_,chargeFour si sj dij diff,?_,?_⟩
  · simp [compatible,xy,zx.symm,zy.symm,wx.symm,wy.symm,wz.symm,ij,
      Ne.symm no.1,Ne.symm no.2,qi.symm,qj.symm,ql.symm]
  · intro m hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl
    · exact ⟨.inr rfl,hx,hi⟩
    · exact ⟨.inr rfl,hy,hj⟩
    · exact ⟨.inr rfl,hz,hl⟩
    exact ⟨.inr rfl,hw,hq⟩
  · simp [starts,bc.symm,nb]
  · simp [starts,nc]
end EFL13M33Three.TriFive
