module
public import EFL13.M33Three.ReciprocalTwoBatchGridOK
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.Few
open EFL13Geometry Finset Outside Batch EFLOuter
set_option maxHeartbeats 5400000

def rect (D : Stripe3.Board) (R X : List Rep) :=
  let B := R.map (cardOf D)
  let planes := (List.range D.w).map (fun k => (k,planeGrid D.w k B 9))
  let target := pack (B.length+1) (fun _ => 2^B.length - 1) B
  decide (D.w ≤ B.length) && X.all (fun r => combine333 (possible D r) planes == target)

theorem rectOK {D : Stripe3.Board} {R X : List Rep} (test : rect D R X = true)
    {r s t : Rep} (mr : r ∈ X) (ms : s ∈ R) (mt : t ∈ R) :
    ∃ k, (possible D r).testBit k = true ∧
        (possible D s).testBit k = true ∧ (possible D t).testBit k = true ∧
        ∃ i : Shade, (Stripe3.pack D s).testBit (D.w*i.val+k) = true ∧
          (Stripe3.pack D t).testBit (D.w*i.val+k) = true := by
  let B := R.map (cardOf D)
  obtain ⟨j,hj,b⟩ := position (show cardOf D s ∈ B from List.mem_map_of_mem ms) (B.length+1)
  obtain ⟨l,hl,c⟩ := position (show cardOf D t ∈ B from List.mem_map_of_mem mt) (B.length+1)
  unfold rect at test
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

theorem entryRect {D : Stripe3.Board} {roots : Rep} (ok : check roots D = true)
    (test : ∀ s ∈ rowMasks roots 3, ∀ t ∈ rowMasks roots 3, ∃ R, s ∈ R ∧ t ∈ R ∧ rect D R (rowMasks roots 3) = true) :
    Entry333 roots := by
  intro T A B C ls tr ra rb rc sa sb sc x y z
  obtain ⟨r,m,d⟩ := rowList ls tr ra x sa
  obtain ⟨s,n,e⟩ := rowList ls tr rb y sb
  obtain ⟨t,o,f⟩ := rowList ls tr rc z sc
  obtain ⟨R,x,y,h⟩ := test _ n _ o
  obtain ⟨k,b,i⟩ := rectOK h m x y
  obtain ⟨g,w,l,v,u,j⟩ := matrixColors ls ok e f sb sc i
  exact ⟨g,w,rowOK d b (fun _ m => l _ (sa m)),v,u,j⟩


theorem threeRects {D : Stripe3.Board} {roots : Rep} (ok : check roots D = true)
    {A B C : List Rep}
    (split : rowMasks roots 3 = A ++ (B ++ C))
    (ab : rect D (A ++ B) (rowMasks roots 3) = true)
    (ac : rect D (A ++ C) (rowMasks roots 3) = true)
    (bc : rect D (B ++ C) (rowMasks roots 3) = true) :
    Entry333 roots := by
  apply entryRect ok
  intro s hs t ht
  simp only [split,List.mem_append] at hs ht
  rcases hs with h|h|h <;> rcases ht with k|k|k
  · exact ⟨A ++ B,by simp [h],by simp [k],ab⟩
  · exact ⟨A ++ B,by simp [h],by simp [k],ab⟩
  · exact ⟨A ++ C,by simp [h],by simp [k],ac⟩
  · exact ⟨A ++ B,by simp [h],by simp [k],ab⟩
  · exact ⟨A ++ B,by simp [h],by simp [k],ab⟩
  · exact ⟨B ++ C,by simp [h],by simp [k],bc⟩
  · exact ⟨A ++ C,by simp [h],by simp [k],ac⟩
  · exact ⟨B ++ C,by simp [h],by simp [k],bc⟩
  · exact ⟨B ++ C,by simp [h],by simp [k],bc⟩
end EFL13M33Three.QuadNine.Walk10.Few
