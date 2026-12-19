module
public import EFL13.M33Three.ReciprocalTwoBatchBridge333
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.Few
open EFL13Geometry Finset Outside Batch EFLOuter
set_option maxHeartbeats 6000000

def combine333 (bits : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (k,plane)::xs => (if bits.testBit k then plane else 0) ||| combine333 bits xs

theorem hit333 {bits j : ℕ} {planes : List (ℕ × ℕ)}
    (h : (combine333 bits planes).testBit j = true) :
    ∃ k v, (k,v) ∈ planes ∧ bits.testBit k = true ∧ v.testBit j = true := by
  induction planes with
  | nil => simp [combine333] at h
  | cons p xs ih =>
    obtain ⟨k,v⟩ := p
    rw [combine333,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with hit|hit
    · split at hit
      · exact ⟨k,v,List.mem_cons_self,by assumption,hit⟩
      simp at hit
    obtain ⟨l,u,m,b,i⟩ := ih hit
    exact ⟨l,u,List.mem_cons_of_mem _ m,b,i⟩

def full333 (Y Z : List Card10) := pack Z.length (fun _ => 2^Z.length - 1) Y
theorem full333OK {Y Z : List Card10} {j l : ℕ} (hj : j < Y.length) (hl : l < Z.length) :
    (full333 Y Z).testBit (Z.length*j+l) = true := by
  unfold full333
  induction Y generalizing j with
  | nil => simp at hj
  | cons a xs ih =>
    cases j with
    | zero =>
      rw [Nat.mul_zero,Nat.zero_add,pack,Batch.low _ _ hl,Nat.testBit_two_pow_sub_one]
      exact decide_eq_true hl
    | succ j =>
      rw [Nat.mul_add,Nat.mul_one,Nat.add_comm ((Z.length)*j),Nat.add_assoc,pack,Batch.high]
      exact ih (by simpa using hj)

def cover333 (D : Stripe3.Board) (X Y Z : List Rep) :=
  let B := Y.map (cardOf D)
  let C := Z.map (cardOf D)
  let planes := (List.range D.w).map (fun k => (k,rowMatrix D.w k B C))
  let target := full333 B C
  X.all (fun r => combine333 (possible D r) planes == target)

theorem cover333OK {D : Stripe3.Board} {X Y Z : List Rep} (test : cover333 D X Y Z = true)
    {r s t : Rep} (mr : r ∈ X) (ms : s ∈ Y) (mt : t ∈ Z) :
    ∃ k, (possible D r).testBit k = true ∧
        (possible D s).testBit k = true ∧ (possible D t).testBit k = true ∧
        ∃ i : Shade, (Stripe3.pack D s).testBit (D.w*i.val+k) = true ∧
          (Stripe3.pack D t).testBit (D.w*i.val+k) = true := by
  let B := Y.map (cardOf D)
  let C := Z.map (cardOf D)
  obtain ⟨j,hj,l,hl,hit⟩ := rowMatrixOK (D:=D) (r:=s) (s:=t) (Y:=B) (Z:=C)
    (List.mem_map_of_mem ms) (List.mem_map_of_mem mt)
  have f := full333OK hj hl
  unfold cover333 at test
  have eq := beq_iff_eq.mp (List.all_eq_true.mp test r mr)
  unfold B C at f
  rw [← eq] at f
  obtain ⟨k,v,mem,b,lit⟩ := hit333 f
  obtain ⟨p,_,e⟩ := List.mem_map.mp mem
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl,rfl⟩ := e
  exact ⟨_,b,hit _ lit⟩

theorem entry333 {D : Stripe3.Board} {roots : Rep} (ok : check roots D = true)
    (test : cover333 D (rowMasks roots 3) (rowMasks roots 3) (rowMasks roots 3) = true) :
    Entry333 roots := by
  intro T A B C ls tr ra rb rc sa sb sc x y z
  obtain ⟨r,m,d⟩ := rowList ls tr ra x sa
  obtain ⟨s,n,e⟩ := rowList ls tr rb y sb
  obtain ⟨t,o,f⟩ := rowList ls tr rc z sc
  obtain ⟨k,b,i⟩ := cover333OK test m n o
  obtain ⟨g,w,l,v,u,j⟩ := matrixColors ls ok e f sb sc i
  exact ⟨g,w,rowOK d b (fun _ m => l _ (sa m)),v,u,j⟩
end EFL13M33Three.QuadNine.Walk10.Few
