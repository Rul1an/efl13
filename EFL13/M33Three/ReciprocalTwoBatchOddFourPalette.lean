module
public import EFL13.M33Three.ReciprocalTwoBatchOddFourHall
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour
open Finset LL NineRows Mono39 Walk8 OddThree.OrbitRows
open EFL13Geometry (Family)
open EFLOuter (mask img img_mask mask_injective)
open OddTwo.Small (col colour)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

/-- All layouts, in the same order, are pulled along the same automorphism. -/
theorem pullReady {σ : Point ↪ Point} {T : Family} {g : Line → Shade} {u : Shade}
    (h : ready T g u) (sy : firstNine.map σ = firstNine) (st : send σ T = T) :
    ready T (fun e => g (e.map σ)) u := by
  obtain ⟨vs,ne,all,B,bound,miss⟩ := h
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
  have sound (V : Layout) (hv : V ∈ vs) : Sound T g' u (pull V) := by
    have ok := all V hv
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
  refine ⟨vs.map pull,by simpa using ne,?_,B.image (send τ),?_,?_⟩
  · intro V m
    obtain ⟨U,hu,rfl⟩ := List.mem_map.mp m
    exact sound U hu
  · have inj : Function.Injective (send τ) := image_injective (map_injective τ)
    rw [sum_image inj.injOn]
    simpa only [send_size] using bound
  intro A ha fails
  refine mem_image.mpr ⟨_,miss _ (move _ ha) ?_,left A⟩
  intro V hv
  obtain ⟨short,no⟩ := fails (pull V) (List.mem_map.mpr ⟨V,hv,rfl⟩)
  rw [size] at short
  exact ⟨short,fun yes => no (takesBack _ _ yes)⟩

variable {r : Rep} (K : Slim.Kit r)

def CellsOK : Prop := ∀ z ∈ K.palette, ready (base r) (colour z.1) z.2
def hue (k : ℕ) := (K.entry (K.index k)).2
def ink (k : ℕ) (e : Line) := colour (K.entry (K.index k)).1 (e.map (K.back k))

private theorem useWord (cell : CellsOK K) {k : ℕ} (hk : k < K.size) :
    Works firstNine (base r) (ink K k) ∧ ready (base r) (ink K k) (hue K k) := by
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
  exact ⟨pullWorks (σ:=K.back k) (by rw [sy,st]; exact w),pullReady (cell _ mem) sy st⟩

private theorem quick {k : ℕ} {t : Rep} (ok : K.quick k t = true) :
    Fits (ink K k) (hue K k) (base t) := by
  simp only [Slim.Kit.quick,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,
    Bool.or_eq_true,beq_iff_eq] at ok
  have val (m : ℕ) (hm : m ∈ t) :
      ink K k (EFLMask.decode 13 m) = K.paint k m := by
    have low : mask (EFLMask.decode 13 m) = m := EFLMask.mask_decode (n:=13) (ok m hm).1.1
    change col (K.entry (K.index k)).1 (mask ((EFLMask.decode 13 m).map (K.back k))) =
      col (K.entry (K.index k)).1 (img (K.code k) m)
    rw [← img_mask (K.code k) _ (fun _ => rfl),low]
  constructor
  · intro e he f hf eq
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hf)
    rw [val m hm,val n hn] at eq
    exact congrArg (EFLMask.decode 13) (((ok m hm).2 n hn).resolve_right (fun ne => ne eq))
  intro e he
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
  rw [val m hm]
  exact (ok m hm).1.2

private theorem packed (l : List Bool) : Bundles.scatter 1 l < 2 ^ l.length := by
  induction l with
  | nil => simp [Bundles.scatter]
  | cons a t ih =>
    rw [Bundles.scatter,List.length_cons,pow_one,pow_succ]
    split <;> omega

private theorem readBit {k n : ℕ} {i : Fin (rows r n).length}
    (bit : (K.bits n k).testBit i.val = true) :
    K.quick k ((rows r n).get i) = true := by
  have len : i.val < (K.marks n k).length := by
    rw [Slim.Kit.marks,List.length_map]
    exact i.isLt
  have eq := Bundles.rectangle (w:=1) (v:=1) (i:=0) (by decide) (by decide) len
  have one : (1 : ℕ).testBit 0 = true := by decide
  unfold Slim.Kit.bits at bit
  have yes : (K.marks n k)[i.val] = true := by
    simpa only [one_mul,Nat.add_zero,one,Bool.and_true,bit] using eq.symm
  exact (List.getElem_map (K.quick k) (l:=rows r n) (i:=i.val) (h:=len)).symm.trans yes

theorem piece {t : Rep} {B C D : Family} {b c d : ℕ} {groups : List (List ℕ)}
    (v : OddThree.Eligible (base r) b B) (w : OddThree.Eligible (base r) c C)
    (x : OddThree.Eligible (base r) d D) (test : K.Piece b c d t groups = true) :
    ∃ k, k < K.size ∧ Fits (ink K k) (hue K k) (base t) ∧
      Fits (ink K k) (hue K k) B ∧ Fits (ink K k) (hue K k) C ∧
      Fits (ink K k) (hue K k) D := by
  obtain ⟨i,rfl⟩ := position K.tr v.1 v.2.1 v.2.2
  obtain ⟨j,rfl⟩ := position K.tr w.1 w.2.1 w.2.2
  obtain ⟨l,rfl⟩ := position K.tr x.1 x.2.1 x.2.2
  have lt : (rows r d).length * j.val + l.val < (rows r d).length * (rows r c).length := by
    have := Nat.mul_le_mul_left (rows r d).length j.isLt
    rw [Nat.mul_succ] at this
    omega
  unfold Slim.Kit.Piece at test
  obtain ⟨_,_,k,_,flag,mb,tail⟩ := Bundles.sound test i.isLt lt
  have len : j.val < (K.marks c k).length := by
    rw [Slim.Kit.marks,List.length_map]
    exact j.isLt
  have bounded : K.bits d k < 2^(rows r d).length := by
    have h := packed ((rows r d).map (K.quick k))
    rw [List.length_map] at h
    exact h
  rw [Slim.Kit.lastBits,Bundles.rectangle bounded l.isLt len,Bool.and_eq_true] at tail
  obtain ⟨hk,q⟩ := Bool.and_eq_true_iff.mp flag
  have mc : K.quick k ((rows r c).get j) = true :=
    (List.getElem_map (K.quick k) (l:=rows r c) (i:=j.val) (h:=len)).symm.trans tail.1
  exact ⟨k,of_decide_eq_true hk,quick K q,quick K (readBit K (i:=i) mb),quick K mc,
    quick K (readBit K (i:=l) tail.2)⟩

theorem oneRoot (cell : CellsOK K) (book : K.Checked)
    {R : Rows4} (valid : ValidRows (base r) R) (shape : sizes4 R ∈ shape7) :
    ∃ f u, Works firstNine (base r) f ∧ ready (base r) f u ∧ ∀ i, Fits f u (R i) := by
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
  obtain ⟨k,hk,A,B,C,D⟩ := piece K (el 1) (el 2) (el 3) pass
  obtain ⟨w,h⟩ := useWord K cell hk
  rw [eq] at A
  refine ⟨fun e => ink K k (e.map σ),hue K k,pullWorks (σ:=σ) (by rw [sy,st]; exact w),
    pullReady h sy st,?_⟩
  intro i
  apply pullFits
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl
  · exact A
  · exact B
  · exact C
  · exact D

def Input : Prop := ∀ t ∈ lev4, ∃ kit : Slim.Kit t, CellsOK kit ∧ kit.Checked

theorem fromPending (sheets : ∀ t ∈ lev4, ∃ kit : Slim.Kit t, ∃ pack : Slim.Kit.Bundle,
    CellsOK kit ∧ kit.Pending pack) : Input := by
  intro t ht
  obtain ⟨kit,pack,cell,check⟩ := sheets t ht
  exact ⟨kit,cell,fun a b c d hs q hq => ⟨kit.lookup pack a b q,check a b c d hs q hq⟩⟩

theorem palette (bank : Input) : SevenPalette lev4 ready := by
  intro t ht T ls _ R v shape
  obtain ⟨kit,cell,check⟩ := bank t ht
  have eq : T = base t := image_injective mask_injective
    ((show T.image mask = t.toFinset from ls).trans
      (show (base t).image mask = t.toFinset from kit.lab).symm)
  subst T
  exact oneRoot kit cell check v shape

theorem solve (bank : Input) {t : ℕ} (lo : 8 ≤ t) (hi : t ≤ 11) :
    AtCross t 4 := atFour (palette bank) lo hi

end EFL13M33Three.QuadNine.OddFour
