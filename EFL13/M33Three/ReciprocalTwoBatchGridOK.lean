module
public import EFL13.M33Three.ReciprocalTwoBatchGridSquare
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.Few
open EFL13Geometry Finset Outside Batch EFLOuter
set_option maxHeartbeats 5400000

theorem planeHit {w k j l : ℕ} {B : List Card10}
    (hj : j < B.length) (hl : l < B.length)
    (h : (planeGrid w k B 9).testBit ((B.length+1)*j+l) = true) :
    ∃ i : Shade, (pickGrid w i.val B).testBit ((B.length+1)*j+k) = true ∧
      (pickGrid w i.val B).testBit ((B.length+1)*l+k) = true := by
  suffices ∀ m : ℕ, (planeGrid w k B m).testBit ((B.length+1)*j+l) = true →
      ∃ i < m, (pickGrid w i B).testBit ((B.length+1)*j+k) = true ∧
        (pickGrid w i B).testBit ((B.length+1)*l+k) = true by
    obtain ⟨i,u,v⟩ := this _ h
    exact ⟨⟨i,u⟩,v⟩
  intro m
  induction m with
  | zero => simp [planeGrid]
  | succ m ih =>
    intro e
    rw [planeGrid,Nat.testBit_or,Bool.or_eq_true] at e
    rcases e with hit|rest
    · obtain ⟨a,b⟩ := squareHit hj hl hit
      simp only [Nat.testBit_and,Nat.testBit_shiftRight,Bool.and_eq_true] at a b
      exact ⟨m,by omega,by rw [Nat.add_comm]; exact a.1,by rw [Nat.add_comm]; exact b.1⟩
    obtain ⟨i,u,v⟩ := ih rest
    exact ⟨i,by omega,v⟩

theorem checkGridOK {D : Stripe3.Board} {R : List Rep} (test : checkGrid D R = true)
    {r s t : Rep} (mr : r ∈ R) (ms : s ∈ R) (mt : t ∈ R) :
    ∃ k, (possible D r).testBit k = true ∧
        (possible D s).testBit k = true ∧ (possible D t).testBit k = true ∧
        ∃ i : Shade, (Stripe3.pack D s).testBit (D.w*i.val+k) = true ∧
          (Stripe3.pack D t).testBit (D.w*i.val+k) = true := by
  let B := R.map (cardOf D)
  obtain ⟨j,hj,b⟩ := position (show cardOf D s ∈ B from List.mem_map_of_mem ms) (B.length+1)
  obtain ⟨l,hl,c⟩ := position (show cardOf D t ∈ B from List.mem_map_of_mem mt) (B.length+1)
  unfold checkGrid at test
  obtain ⟨sz,all⟩ := Bool.and_eq_true_iff.mp test
  have size : D.w ≤ B.length := of_decide_eq_true sz
  have eq := beq_iff_eq.mp (List.all_eq_true.mp all r mr)
  have f : (pack (B.length+1) (fun _ => 2^B.length-1) B).testBit ((B.length+1)*j+l) = true := by
    rw [b _ _ (by omega),Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hl
  unfold B at f
  rw [← eq] at f
  obtain ⟨k,v,mem,a,lit⟩ := hit333 f
  obtain ⟨p,hp,e⟩ := List.mem_map.mp mem
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl,rfl⟩ := e
  have lim : p < D.w := List.mem_range.mp hp
  obtain ⟨i,y,z⟩ := planeHit hj hl lit
  rw [pickGrid,b _ _ (by omega)] at y
  rw [pickGrid,c _ _ (by omega)] at z
  simp only [cardOf,Nat.testBit_and,Nat.testBit_shiftRight,Bool.and_eq_true] at y z
  exact ⟨p,a,y.1,z.1,i,y.2,z.2⟩

theorem entryGrid {D : Stripe3.Board} {roots : Rep} (ok : check roots D = true)
    (test : checkGrid D (rowMasks roots 3) = true) :
    Entry333 roots := by
  intro T A B C ls tr ra rb rc sa sb sc x y z
  obtain ⟨r,m,d⟩ := rowList ls tr ra x sa
  obtain ⟨s,n,e⟩ := rowList ls tr rb y sb
  obtain ⟨t,o,f⟩ := rowList ls tr rc z sc
  obtain ⟨k,b,i⟩ := checkGridOK test m n o
  obtain ⟨g,w,l,v,u,j⟩ := matrixColors ls ok e f sb sc i
  exact ⟨g,w,rowOK d b (fun _ m => l _ (sa m)),v,u,j⟩

end EFL13M33Three.QuadNine.Walk10.Few
