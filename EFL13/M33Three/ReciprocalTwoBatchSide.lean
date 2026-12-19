module
public import EFL13.M33Three.ReciprocalTwoBatchProductCheck
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.Few
open EFL13Geometry Finset Outside Batch EFLOuter
set_option maxHeartbeats 5400000

def eightScan (w m : ℕ) := tripleScan (fun i => m >>> (w*i)) 8

def side (w : ℕ) (f : ℕ → ℕ) :=
  (tripleScan (fun x => (eightScan w (f x)).1) 10).2.1 &&&
    (eightScan w (tripleScan f 10).1).2.1

def sideBit (w k : ℕ) (f : ℕ → ℕ) (x : Fin 10) (i : Shade) :=
  i.val < 8 ∧ (f x.val).testBit (w*i.val+k) = true

theorem sideHits {w k : ℕ} {f : ℕ → ℕ}
    (h : (side w f).testBit k = true) :
    (∃ x y i j, x ≠ y ∧ sideBit w k f x i ∧ sideBit w k f y j) ∧
    ∃ x y i j, i ≠ j ∧ sideBit w k f x i ∧ sideBit w k f y j := by
  rw [side,Nat.testBit_and,Bool.and_eq_true] at h
  have one (x : Fin 10) (hit : (eightScan w (f x.val)).1.testBit k = true) :
      ∃ i, sideBit w k f x i := by
    obtain ⟨i,u,v⟩ := (tripleScanOK (fun i => f x.val >>> (w*i)) 8 k).1 hit
    rw [Nat.testBit_shiftRight] at v
    exact ⟨⟨i,by omega⟩,u,v⟩
  constructor
  · obtain ⟨y,hy,x,hx,a,b⟩ := (tripleScanOK (fun x => (eightScan w (f x)).1) 10 k).2.1 h.1
    obtain ⟨i,p⟩ := one ⟨x,by omega⟩ a
    obtain ⟨j,q⟩ := one ⟨y,hy⟩ b
    exact ⟨_,_,_,_,fun e => (Nat.ne_of_lt hx) (congrArg Fin.val e),p,q⟩
  obtain ⟨j,hj,i,hi,a,b⟩ := (tripleScanOK (fun i => (tripleScan f 10).1 >>> (w*i)) 8 k).2.1 h.2
  rw [Nat.testBit_shiftRight] at a b
  obtain ⟨x,hx,p⟩ := (tripleScanOK f 10 (w*i+k)).1 a
  obtain ⟨y,hy,q⟩ := (tripleScanOK f 10 (w*j+k)).1 b
  exact ⟨⟨x,hx⟩,⟨y,hy⟩,⟨i,by omega⟩,⟨j,by omega⟩,fun e => (Nat.ne_of_lt hi)
    (congrArg Fin.val e),⟨by exact hi.trans hj,p⟩,⟨hj,q⟩⟩

def reserved (D : Stripe3.Board) (r : Rep) :=
  let used := Stripe3.pack D r >>> (D.w*8)
  possible D r ^^^ (possible D r &&& used)

theorem reservedOK {D : Stripe3.Board} {r : Rep} {k : ℕ} {C : Family}
    (ls : C.image mask = r.toFinset)
    {g : EFL13Geometry.Line → Shade} (valid : ∀ M ∈ C, Stripe3.lit D k M (g M))
    (ok : (reserved D r).testBit k = true) :
    Rain60 g C ∧ (8 : Shade) ∉ C.image g := by
  simp only [reserved,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftRight] at ok
  have both : (possible D r).testBit k = true ∧
      (Stripe3.pack D r).testBit (D.w*8+k) = false := by
    cases u : (possible D r).testBit k <;> cases v : (Stripe3.pack D r).testBit (D.w*8+k) <;> simp_all
  refine ⟨rowOK ls both.1 valid,?_⟩
  intro hit
  obtain ⟨L,h,e⟩ := mem_image.mp hit
  have b := valid L h
  rw [e] at b
  have m : mask L ∈ r := by rw [← List.mem_toFinset,← ls]; exact mem_image_of_mem _ h
  have tr : (Stripe3.pack D r).testBit (D.w*8+k) = true := Stripe3.packed m b
  simp [both.2] at tr

theorem reservedLive {D : Stripe3.Board} {r : Rep} {k : ℕ}
    (ok : (reserved D r).testBit k = true) : (Stripe3.full D).testBit k = true := by
  apply (good (D:=D) (r:=r) (k:=k) ?_).1
  simp only [reserved,Nat.testBit_xor,Nat.testBit_and] at ok
  cases e : (possible D r).testBit k <;> simp_all
end EFL13M33Three.QuadNine.Walk10.Few
