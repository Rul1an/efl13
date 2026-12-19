module
public import EFL13.M33Three.ReciprocalTwoBatchRect
public import EFL13.M33Three.ReciprocalTwoBatchLink332
public import EFL13.M33Three.ReciprocalTwoBatchSlimCheck
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.Few
open EFL13Geometry Finset Outside Batch EFLOuter
set_option maxHeartbeats 5400000

def linked (w : ℕ) (long short : Rep → ℕ) (R X : List Rep) :=
  let B : List Card10 := R.map (fun v => (0,long v))
  let lanes := pack (B.length+1) Prod.snd B
  let planes := (List.range w).map (fun k => (k,squared B ((lanes >>> k) &&& oneGrid B)))
  let target := pack (B.length+1) (fun _ => 2^B.length - 1) B
  decide (w ≤ B.length) && X.all (fun r => combine333 (short r) planes == target)

theorem linkedOK {w : ℕ} {long short : Rep → ℕ} {R X : List Rep}
    (test : linked w long short R X = true)
    {r s t : Rep} (mr : r ∈ X) (ms : s ∈ R) (mt : t ∈ R) :
    ∃ k, (short r).testBit k = true ∧ (long s).testBit k = true ∧
        (long t).testBit k = true := by
  let B : List Card10 := R.map (fun v => (0,long v))
  obtain ⟨j,hj,b⟩ := position (show (0,long s) ∈ B from List.mem_map.mpr ⟨_,ms,rfl⟩) (B.length+1)
  obtain ⟨l,hl,c⟩ := position (show (0,long t) ∈ B from List.mem_map.mpr ⟨_,mt,rfl⟩) (B.length+1)
  unfold linked at test
  obtain ⟨sz,all⟩ := Bool.and_eq_true_iff.mp test
  have size : w ≤ B.length := of_decide_eq_true sz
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
  have lim : p < w := List.mem_range.mp hp
  obtain ⟨y,z⟩ := squareHit hj hl lit
  simp only [Nat.testBit_and,Nat.testBit_shiftRight,Bool.and_eq_true] at y z
  have y' := y.1
  have z' := z.1
  rw [Nat.add_comm p,b _ _ (by omega)] at y'
  rw [Nat.add_comm p,c _ _ (by omega)] at z'
  exact ⟨p,a,y',z'⟩

def oneShort (D : Stripe3.Board) (roots : Rep) :=
  linked D.w (possible D) (chosen D roots) (rowMasks roots 3) (rowMasks roots 2)

theorem shortOK {D : Stripe3.Board} {roots : Rep} (ok : check roots D = true)
    (test : oneShort D roots = true) :
    ∀ (T A B C : Family), Stripe3.Listed T roots → (∀ M ∈ T, M.card = 3) →
    Row firstTen A → Row firstTen B → Row firstTen C →
    A ⊆ net firstTen T → B ⊆ net firstTen T → C ⊆ net firstTen T →
    A.card = 3 → B.card = 3 → C.card = 2 →
    Ready332 firstTen T A B C := by
  intro T A B C ls tr ra rb rc sa sb sc x y z
  obtain ⟨r,m,d⟩ := rowList ls tr ra x sa
  obtain ⟨s,n,e⟩ := rowList ls tr rb y sb
  obtain ⟨t,o,f⟩ := rowList ls tr rc z sc
  obtain ⟨k,b,i,j⟩ := linkedOK test o m n
  obtain ⟨g,w,l,v,u,h⟩ := extractSlim ls ok e f sb sc j b
  exact Ready332.ofSlimFree (by omega) g w (rowOK d i (fun _ q => l _ (sa q))) v u h
end EFL13M33Three.QuadNine.Walk10.Few
