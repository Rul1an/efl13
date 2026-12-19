module
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCells
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPalette
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFive
open Finset LL NineRows Mono39 Walk8 OddThree.OrbitRows
open OddFour (Layout Takes Short Sound hue ink)
open EFL13Geometry (Family)
open EFLOuter (mask img img_mask mask_injective)
open OddTwo.Small (colour)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

/-- A full layout remains full under an automorphism of the outside triples. -/
theorem pullFull {σ : Point ↪ Point} {T : Family} {g : Line → Shade} {u : Shade}
    (h : readyFull T g u) (sy : firstNine.map σ = firstNine) (st : send σ T = T) :
    readyFull T (fun e => g (e.map σ)) u := by
  obtain ⟨V₀,ok₀,big₀⟩ := h
  let f := Equiv.ofBijective σ ⟨σ.injective,Finite.surjective_of_injective σ.injective⟩
  let τ := f.symm.toEmbedding
  let b (z : Cell) : Cell := (f.symm z.1,z.2)
  have binj : Function.Injective b := fun _ _ e =>
    Prod.ext (f.symm.injective (Prod.mk.inj e).1) (Prod.mk.inj e).2
  have inv (x : Point) : τ (σ x) = x := f.symm_apply_apply x
  have left (A : Family) : send τ (send σ A) = A := by
    have e (M : Line) : (M.map σ).map τ = M := by
      ext x
      constructor
      · intro hx
        obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
        obtain ⟨z,hz,rfl⟩ := mem_map.mp hy
        rwa [inv]
      exact fun m => mem_map.mpr ⟨σ x,mem_map_of_mem σ m,inv x⟩
    ext M
    constructor
    · intro m
      obtain ⟨N,n,rfl⟩ := mem_image.mp m
      obtain ⟨Q,q,rfl⟩ := mem_image.mp n
      rwa [e]
    exact fun m => mem_image.mpr ⟨M.map σ,mem_image_of_mem (fun z : Line => z.map σ) m,e M⟩
  let g' (M : Line) := g (M.map σ)
  let pull (V : Layout) : Layout := fun j => (V j).image b
  have size (V : Layout) (j) : (pull V j).card = (V j).card :=
    card_image_of_injective _ binj
  have move (A : Family) (ha : Short T g' u A) : Short T g u (send σ A) := by
    refine ⟨sy ▸ ha.1.sendTo σ,?_,OddThree.pushFits ha.2.2.1,?_,?_⟩
    · intro e he
      obtain ⟨M,m,rfl⟩ := mem_image.mp he
      have q := inNet_send σ (ha.2.1 m)
      rwa [sy,st] at q
    · rw [← card_pos,send_size]
      exact card_pos.mpr ha.2.2.2.1
    rw [send_size]
    exact ha.2.2.2.2
  have takesBack (A : Family) (W : Board) (ok : Takes g (send σ A) W) :
      Takes g' A (W.image b) := by
    have sub : (OddThree.options W g (send σ A)).image b ⊆
        OddThree.options (W.image b) g' A := by
      intro z hz
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
      obtain ⟨m,spare,avoid⟩ := mem_filter.mp hv
      refine mem_filter.mpr ⟨mem_image_of_mem b m,?_,?_⟩
      · intro mem
        have atx := (support_send σ A (b v).1).mpr mem
        have back : σ (b v).1 = v.1 := f.apply_symm_apply _
        exact spare (back ▸ atx)
      intro mem
      obtain ⟨e,he,eq⟩ := mem_image.mp mem
      exact avoid (mem_image.mpr ⟨e.map σ,mem_image_of_mem (fun z : Line => z.map σ) he,eq⟩)
    have le := card_le_card sub
    rw [card_image_of_injective _ binj] at le
    unfold Takes at ok
    rw [send_size] at ok
    exact ok.trans (Nat.add_le_add_left le _)
  have sound (V : Layout) (ok : Sound T g u V) : Sound T g' u (pull V) := by
    refine ⟨?_,?_,?_,?_,fun j hj => by rw [size]; exact ok.full j hj,?_⟩
    · intro j z m
      obtain ⟨v,hv,rfl⟩ := mem_image.mp m
      obtain ⟨pt,res,fresh⟩ := ok.free j v hv
      rw [← sy] at pt
      obtain ⟨x,hx,eq⟩ := mem_map.mp pt
      have fst : (b v).1 = x := by change τ v.1 = x; rw [← eq,inv]
      rw [fst]
      refine ⟨hx,res,?_⟩
      intro e he m
      have q := inNet_send σ he
      rw [sy,st] at q
      exact fresh _ q (mem_map.mpr ⟨x,m,eq⟩)
    · intro j z m w n eq
      obtain ⟨v,hv,rfl⟩ := mem_image.mp m
      obtain ⟨a,ha,rfl⟩ := mem_image.mp n
      exact congrArg b (ok.points j hv ha (f.symm.injective eq))
    · intro j z m w n eq
      obtain ⟨v,hv,rfl⟩ := mem_image.mp m
      obtain ⟨a,ha,rfl⟩ := mem_image.mp n
      exact congrArg b (ok.shades j hv ha eq)
    · intro i j z m n
      obtain ⟨v,hv,rfl⟩ := mem_image.mp m
      obtain ⟨a,ha,eq⟩ := mem_image.mp n
      exact ok.separate i j v hv (binj eq ▸ ha)
    intro J hj
    obtain ⟨j,m,big⟩ := hj
    rw [size] at big
    obtain ⟨D,lim,closed⟩ := ok.bound J ⟨j,m,big⟩
    have count : (D.image (send τ)).card ≤ D.card := card_image_le
    refine ⟨D.image (send τ),by omega,?_⟩
    intro A ha fails
    exact mem_image.mpr ⟨_,closed _ (move _ ha)
      (fun i mi yes => fails i mi (takesBack _ _ yes)),left A⟩
  exact ⟨pull V₀, sound V₀ ok₀, by rw [size]; exact big₀⟩

variable {r : Rep} (K : Slim.Kit r)

private theorem useWord (cell : Cells.CellsOK K) {k : ℕ} (hk : k < K.size) :
    Works firstNine (base r) (ink K k) ∧ readyFull (base r) (ink K k) (hue K k) := by
  have hi : K.index k < K.palette.length := (Nat.div_lt_iff_lt_mul K.pos).mpr hk
  have mem : K.entry (K.index k) ∈ K.palette := by
    rw [Slim.Kit.entry,List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi
  have sy : firstNine.map (K.back k) = firstNine := by
    apply mask_injective
    rw [← img_mask (K.code k) _ (fun _ => rfl),firstMask,(K.code_ok k).2.1]
  have st : send (K.back k) (base r) = base r :=
    moveEdgeOK_sound (K.code_ok k).1 (K.code_ok k).2.2
  have w := Slim.proper_sound K.lab (List.all_eq_true.mp K.properAll _ mem)
  exact ⟨pullWorks (σ:=K.back k) (by rw [sy,st]; exact w),pullFull (cell _ mem) sy st⟩

theorem oneRoot (cell : Cells.CellsOK K) (book : K.Checked)
    {R : Rows4} (valid : ValidRows (base r) R) (shape : sizes4 R ∈ shape7) :
    ∃ f u, Works firstNine (base r) f ∧ readyFull (base r) f u ∧ ∀ i, Fits f u (R i) := by
  have lim : 2 ≤ (R 0).card ∧ (R 0).card ≤ 4 := by
    simp only [sizes4,shape7,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at shape
    omega
  obtain ⟨σ,sy,st,can⟩ := K.norm _ lim.1 lim.2 _ ⟨valid.rows 0,valid.sub 0,rfl⟩
  obtain ⟨t,mt,eq⟩ := List.mem_map.mp can
  have move := OddThree.moveValid valid sy st
  have el (i : Fin 4) : OddThree.Eligible (base r) (R i).card (send σ (R i)) :=
    ⟨move.rows i,move.sub i,send_size _ _⟩
  unfold sizes4 at shape
  obtain ⟨groups,pass⟩ := book _ _ _ _ shape _ mt
  obtain ⟨k,hk,A,B,C,D⟩ := OddFour.piece K (el 1) (el 2) (el 3) pass
  obtain ⟨w,h⟩ := useWord K cell hk
  rw [eq] at A
  refine ⟨fun e => ink K k (e.map σ),hue K k,pullWorks (σ:=σ) (by rw [sy,st]; exact w),
    pullFull h sy st,?_⟩
  intro i
  apply pullFits
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl
  · exact A
  · exact B
  · exact C
  · exact D

def Input : Prop := ∀ t ∈ lev5, ∃ kit : Slim.Kit t, Cells.CellsOK kit ∧ kit.Checked

theorem fromPending (sheets : ∀ t ∈ lev5, ∃ kit : Slim.Kit t, ∃ pack : Slim.Kit.Bundle,
    Cells.CellsOK kit ∧ kit.Pending pack) : Input := by
  intro t ht
  obtain ⟨kit,pack,cell,check⟩ := sheets t ht
  exact ⟨kit,cell,fun a b c d hs q hq => ⟨kit.lookup pack a b q,check a b c d hs q hq⟩⟩

theorem palette (bank : Input) : SevenPalette lev5 readyFull := by
  intro t ht T ls _ R v shape
  obtain ⟨kit,cell,check⟩ := bank t ht
  have eq : T = base t := image_injective mask_injective
    ((show T.image mask = t.toFinset from ls).trans
      (show (base t).image mask = t.toFinset from kit.lab).symm)
  subst T
  exact oneRoot kit cell check v shape

end EFL13M33Three.QuadNine.OddFive
