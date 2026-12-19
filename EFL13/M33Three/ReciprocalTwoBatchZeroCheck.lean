module
public import EFL13.M33Three.ReciprocalTwoBatchZeroPull
public import EFL13.M33Three.ReciprocalTwoBatchFiveCompat
public import EFL13.M33Three.ReciprocalTwoBatchLooseRow
public import EFL13.M33Three.ReciprocalPairAll
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10
open EFL13Geometry EFL13Completion Finset Outside NineSplit
set_option maxHeartbeats 6000000

namespace Few
open Batch

def looseCover (D : Stripe3.Board) (X Y : List Rep) : Bool :=
  let Z : List Card10 := Y.map (fun v => (0,possible D v))
  let f := flags D.w Z
  let c := pack (D.w+1) Prod.snd Z
  decide (Z.length ≤ 2^10) &&
    X.all (fun r => twoFlags D.w Z (tile (D.w+1) (loose D r) 10 &&& c) &&& f == f)

def looseHits (D : Stripe3.Board) (r s : Rep) :=
  ∃ k < D.w, ∃ l < D.w, k ≠ l ∧
    ((loose D r).testBit k = true ∧ (possible D s).testBit k = true) ∧
    ((loose D r).testBit l = true ∧ (possible D s).testBit l = true)

theorem looseCoverOK {D : Stripe3.Board} {X Y : List Rep}
    (ok : looseCover D X Y = true) : ∀ r ∈ X, ∀ s ∈ Y, looseHits D r s := by
  intro r mr s ms
  unfold looseCover at ok
  obtain ⟨len,all⟩ := Bool.and_eq_true_iff.mp ok
  let Z : List Card10 := Y.map (fun v => (0,possible D v))
  have size : Z.length ≤ 2^10 := of_decide_eq_true len
  have mem : (0,possible D s) ∈ Z := List.mem_map.mpr ⟨s,ms,rfl⟩
  obtain ⟨j,hj,pos⟩ := position mem (D.w+1)
  have eq := congrArg (fun u : ℕ => u.testBit ((D.w+1)*j+D.w))
    (beq_iff_eq.mp (List.all_eq_true.mp all r mr))
  rw [Nat.testBit_and,flagsOK D.w hj,Bool.and_true] at eq
  obtain ⟨i,hi,l,hl,ne,a,b⟩ := twoFlags_sound hj eq
  have bi : i < D.w+1 := by omega
  have bl : l < D.w+1 := by omega
  rw [Nat.testBit_and,Bool.and_eq_true,tile_bit _ bi (hj.trans_le size),pos _ _ bi] at a
  rw [Nat.testBit_and,Bool.and_eq_true,tile_bit _ bl (hj.trans_le size),pos _ _ bl] at b
  exact ⟨i,hi,l,hl,ne,a,b⟩

theorem emptyOK {D : Stripe3.Board} (ok : check [] D = true)
    (screen : screenPairs5 D [] (fun n => 1 <<< n) = true)
    (test : ∀ r ∈ rowMasks [] 5, ∀ s ∈ rowMasks [] 5, looseHits D r s) : emptyEntry := by
  intro A B C ra rb rc sa sb sc x y z
  have ls : Stripe3.Listed ∅ [] := by simp [Stripe3.Listed]
  have tr : ∀ M ∈ (∅ : Family), M.card = 3 := by simp
  obtain ⟨r,m,d⟩ := rowList ls tr rb y sb
  obtain ⟨s,n,e⟩ := rowList ls tr rc z sc
  obtain ⟨k,hk,l,hl,ne,⟨bk,ck⟩,bl,cl⟩ := test r m s n
  obtain ⟨g,wg,vg⟩ := colors ls ok (good ck).1
  obtain ⟨f,wf,vf⟩ := colors ls ok (good cl).1
  rcases chooseFive ls tr ra sa x screen hk hl ne vg vf with first|second
  · exact ⟨g,wg,first,looseOK d bk (fun _ q => vg _ (sb q)),rowOK e ck (fun _ q => vg _ (sc q))⟩
  exact ⟨f,wf,second,looseOK d bl (fun _ q => vf _ (sb q)),rowOK e cl (fun _ q => vf _ (sc q))⟩
end Few
end EFL13M33Three.QuadNine.Walk10
