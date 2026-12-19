module
public import EFL13.M33Three.ReciprocalTwoBatchThreeHits
@[expose] public section

namespace EFL13M33Three.QuadNine.Walk10.Few
open EFL13Geometry EFL13Completion Finset Outside NineSplit
set_option maxHeartbeats 6000000

/-- A surviving bit had a strictly lower neighbour in the original mask. -/
theorem lowerBit {p k : ℕ} (hit : (p &&& (p-1)).testBit k = true) :
    p.testBit k = true ∧ ∃ i < k, p.testBit i = true := by
  induction k generalizing p with
  | zero =>
    rw [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_zero,Nat.testBit_zero,decide_eq_true_eq,decide_eq_true_eq] at hit
    omega
  | succ k ih =>
    rw [Nat.testBit_and,Bool.and_eq_true] at hit
    refine ⟨hit.1,?_⟩
    by_cases odd : p % 2 = 1
    · exact ⟨0,Nat.succ_pos _,Nat.mod_two_eq_one_iff_testBit_zero.mp odd⟩
    have div : (p-1) / 2 = p / 2 - 1 := by omega
    rw [Nat.testBit_succ,Nat.testBit_succ,div] at hit
    obtain ⟨_,i,lt,h⟩ := ih (p:=p/2) (by rwa [Nat.testBit_and,Bool.and_eq_true])
    exact ⟨i+1,Nat.succ_lt_succ lt,by rwa [Nat.testBit_succ]⟩

def testBits (D : Stripe3.Board) (roots : Rep) :=
  (rowMasks roots 4).all fun r =>
    let p := possible D r
    let q := p &&& (p-1)
    q &&& (q-1) != 0

theorem twinBits {D : Stripe3.Board} {roots : Rep} (ok : check roots D = true)
    (screen : screenPairs D roots (fun n => 1 <<< n) = true)
    (hit : testBits D roots = true) : twinEntry roots := by
  intro T A B C ls tr ra rb rc sa sb sc x y z
  obtain ⟨s,m,d⟩ := rowList ls tr rc z sc
  let p := possible D s
  let q := p &&& (p-1)
  have nz : q &&& (q-1) ≠ 0 := bne_iff_ne.mp (List.all_eq_true.mp hit s m)
  obtain ⟨k,high⟩ := Nat.exists_testBit_of_ne_zero nz
  obtain ⟨qk,j,hj,qj⟩ := lowerBit high
  obtain ⟨pj,i,hi,pi⟩ := lowerBit qj
  have pk := (lowerBit qk).1
  have u : (possible D s).testBit i = true ∧ (possible D s).testBit j = true ∧
      (possible D s).testBit k = true := ⟨pi,pj,pk⟩
  have hk : k < D.w := by
    have live := (good u.2.2).1
    rwa [Stripe3.full,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one,
      decide_eq_true_eq] at live
  obtain ⟨g,wg,vg⟩ := colors ls ok (good u.1).1
  obtain ⟨f,wf,vf⟩ := colors ls ok (good u.2.1).1
  obtain ⟨h,wh,vh⟩ := colors ls ok (good u.2.2).1
  have rg : Rain60 g C := rowOK d u.1 (fun _ m => vg _ (sc m))
  have rf : Rain60 f C := rowOK d u.2.1 (fun _ m => vf _ (sc m))
  have rh : Rain60 h C := rowOK d u.2.2 (fun _ m => vh _ (sc m))
  have ij := offDiag screen (show i < D.w by omega) (show j < D.w by omega) (by omega)
  have ik := offDiag screen (show i < D.w by omega) hk (by omega)
  have jk := offDiag screen (show j < D.w by omega) hk (by omega)
  have agf := oneVaried x (compat_sound ls tr ra sa ij vg vf)
  have agh := oneVaried x (compat_sound ls tr ra sa ik vg vh)
  have afh := oneVaried x (compat_sound ls tr ra sa jk vf vh)
  have bgf := oneVaried y (compat_sound ls tr rb sb ij vg vf)
  have bgh := oneVaried y (compat_sound ls tr rb sb ik vg vh)
  have bfh := oneVaried y (compat_sound ls tr rb sb jk vf vh)
  by_cases a : varied44 g A
  · by_cases b : varied44 g B
    · exact ⟨g,wg,a,b,rg⟩
    exact afh.elim (fun v => ⟨f,wf,v,bgf.resolve_left b,rf⟩)
      (fun v => ⟨h,wh,v,bgh.resolve_left b,rh⟩)
  exact bfh.elim (fun v => ⟨f,wf,agf.resolve_left a,v,rf⟩)
    (fun v => ⟨h,wh,agh.resolve_left a,v,rh⟩)

end EFL13M33Three.QuadNine.Walk10.Few
