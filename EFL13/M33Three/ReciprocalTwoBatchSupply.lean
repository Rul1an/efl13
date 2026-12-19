module
public import EFL13.M33Three.ReciprocalTwoBatchHalf
public import EFL13.M33Three.ReciprocalTouch
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.Few
open EFL13Geometry Finset Outside Batch
open EFLOuter (mask)
set_option maxHeartbeats 5400000

variable {D : Stripe3.Board} {roots r : Rep} {k : ℕ} {A T : Family}

def singleInk (D : Stripe3.Board) (roots : Rep) :=
  (edges roots).all fun m => (List.range 8).all fun i =>
    D.ink m &&& (D.ink m >>> (D.w*(i+1))) == 0

theorem singleInkOK (ok : singleInk D roots = true) (ls : Stripe3.Listed T roots)
    {M : Line} (mem : M ∈ net firstTen T) {i j : Shade}
    (a : Stripe3.lit D k M i) (b : Stripe3.lit D k M j) : i = j := by
  have one (u v : Shade) (x : Stripe3.lit D k M u) (y : Stripe3.lit D k M v)
      (lt : u.val < v.val) : False := by
    let l := v.val - u.val - 1
    have hl : l ∈ List.range 8 := List.mem_range.mpr (by unfold l; omega)
    have h := beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp ok _ (listed_edges ls mem)) _ hl)
    have eq : D.w*(l+1)+(D.w*u.val+k) = D.w*v.val+k := by
      rw [← Nat.add_assoc,← Nat.mul_add,show l+1+u.val=v.val by unfold l; omega]
    have hit := congrArg (fun q : ℕ => q.testBit (D.w*u.val+k)) h
    unfold Stripe3.lit at x y
    simp [Nat.testBit_and,Nat.testBit_shiftRight,eq,x,y] at hit
  exact Fin.ext (Nat.le_antisymm (Nat.le_of_not_gt (one j i b a)) (Nat.le_of_not_gt (one i j a b)))

def supply (D : Stripe3.Board) (need : ℕ) (r : Rep) :=
  let v := eightScan D.w (Stripe3.pack D r)
  if need == 1 then v.1 else v.2.1

theorem supplyOK {need : ℕ} {g : Line → Shade}
    (lim : need ≤ 2) (ok : singleInk D roots = true) (ls : Stripe3.Listed T roots)
    (ar : A.image mask = r.toFinset) (sa : A ⊆ net firstTen T)
    (pick : ∀ M ∈ net firstTen T, Stripe3.lit D k M (g M))
    (h : (supply D need r).testBit k = true) :
    need ≤ ((A.image g).erase 8).card := by
  have one (i : ℕ) (lt : i < 8)
      (hit : (Stripe3.pack D r >>> (D.w*i)).testBit k = true) :
      (⟨i,by omega⟩ : Shade) ∈ (A.image g).erase 8 := by
    rw [Nat.testBit_shiftRight] at hit
    obtain ⟨m,u,v⟩ := unpack hit
    have mem := List.mem_toFinset.mpr u
    rw [← ar] at mem
    obtain ⟨L,ml,rfl⟩ := mem_image.mp mem
    apply mem_erase.mpr
    refine ⟨fun e => (Nat.ne_of_lt lt) (congrArg Fin.val e),mem_image.mpr ⟨L,ml,?_⟩⟩
    exact singleInkOK ok ls (sa ml) (pick L (sa ml)) v
  have bits := tripleScanOK (fun i => Stripe3.pack D r >>> (D.w*i)) 8 k
  unfold supply at h
  split at h
  next e =>
    obtain ⟨i,u,v⟩ := bits.1 h
    rw [beq_iff_eq.mp e]
    exact card_pos.mpr ⟨_,one i u v⟩
  next =>
    obtain ⟨j,hj,i,hi,a,b⟩ := bits.2.1 h
    exact lim.trans (one_lt_card.mpr ⟨_,one i (hi.trans hj) a,_,one j hj b,
      fun e => (Nat.ne_of_lt hi) (congrArg Fin.val e)⟩)

end EFL13M33Three.QuadNine.Walk10.Few
