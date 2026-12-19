module
public import EFL13.M33Three.FiveCross
public import EFL13.M33Three.FiveConnect

@[expose] public section
namespace EFL13M33Three.TriFive
open Tri345 FourRepair EFL13Geometry EFL13Completion Finset BKW NineSplit
open Outside Outside.Regular FiveBoard
variable {Q H : Family} {T A B C : Line} {a b c k x y z : Fin 13} {g : Line → Fin 13}

theorem supply3 (lin : Linear Q) (eq : T = {a,b,c}) (ht : T ∈ tri Q)
    (dc : degree Q c = 3) (g : Line → Point) (k : Point) (x) (hx : x ∈ adj Q c) :
    4 + mark (adj Q a) x + mark (adj Q b) x ≤ (avail Q T c g k x).card + freq Q T x := by
  have := supplyFive lin eq ht g k hx
  unfold mark freq
  omega

set_option maxHeartbeats 600000 in
theorem plan335 (lin : Linear Q) (bc : b ≠ c) (eq : T = {a,b,c}) (ht : T ∈ tri Q)
    (db : degree Q b = 3) (dc : degree Q c = 3)
    (na : (adj Q a).card = 2) (nb : (adj Q b).card = 6) (nc : (adj Q c).card = 6)
    (four : (away Q T).card = 4) (g : Line → Point) (k : Point) :
    ∃ ms, Plan Q T g k a b c ms := by
  let W := adj Q a ∩ adj Q b ∩ adj Q c
  have both := overlap lin ht (b := b) (c := c) (by simp [eq]) (by simp [eq]) (by omega)
  have pair : ∀ x y, x ≠ y → freq Q T x + freq Q T y ≤ 5 := fun _ _ h => freqPair lin four h
  have few (x) : freq Q T x ≤ 4 := (card_le_card (filter_subset _ _)).trans_eq four
  obtain ⟨x,hx,y,hy,xy,lx,ly,rv⟩ :=
    sixPick (W := W) rfl na nb nc both pair few (freqSum four _)
  have eq' : T = {a,c,b} := by rw [eq,pair_comm b c]
  let S := avail Q T b g k
  have room (w) (hw : w ∈ adj Q b) (j) (h : firstRoom (adj Q a) (adj Q c) W (freq Q T) w j) :
      W.card + j ≤ (S w).card + mark W w := by
    have := supply3 lin eq' ht db g k w hw
    unfold firstRoom at h
    unfold S
    omega
  obtain ⟨i,hi,j,hj,ij,si,sj,dij⟩ := firstPair S b g Q T (room x hx 1 lx) (room y hy 3 ly)
  let P := avail Q T c g k
  obtain ⟨u,hu,v,hv,uv,one,three⟩ :=
    pickC nc hx hy rv (supply3 lin eq ht dc g k) pair i j
  obtain ⟨s,hs,r,hr,sr,dsr⟩ := finalPair (x := u) (y := v)
    (fun w => trim (P w) x i y j w) c g Q T one three
  obtain ⟨su,xu,yu⟩ := trimSpec xy bc hs
  obtain ⟨sv,xv,yv⟩ := trimSpec xy bc hr
  refine ⟨[⟨b,x,i⟩,⟨b,y,j⟩,⟨c,u,s⟩,⟨c,v,r⟩],by exact le_rfl,?_,?_,chargeFour si sj dij dsr,?_,?_⟩
  · have c1 : compatible ⟨b,x,i⟩ ⟨b,y,j⟩ := ⟨.inr xy,.inl ij⟩
    have c2 : compatible ⟨c,u,s⟩ ⟨c,v,r⟩ := ⟨.inr uv,.inl sr⟩
    simp [c1,c2,xu,yu,xv,yv]
  · intro m hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl
    · exact ⟨.inl rfl,hx,hi⟩
    · exact ⟨.inl rfl,hy,hj⟩
    · exact ⟨.inr rfl,hu,su⟩
    exact ⟨.inr rfl,hv,sv⟩
  · simp [starts,bc.symm,nb]
  · simp [starts,bc,nc]
end EFL13M33Three.TriFive
