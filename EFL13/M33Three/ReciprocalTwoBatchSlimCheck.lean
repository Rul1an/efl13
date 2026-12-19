module
public import EFL13.M33Three.ReciprocalTwoBatchSlimPull
public import EFL13.M33Three.ReciprocalTwoBatchSlimBits
public import EFL13.M33Three.ReciprocalTwoBatchSlimOptions
public import EFL13.M33Three.ReciprocalPairAll
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10
open EFL13Geometry EFL13Completion Finset Outside NineSplit
set_option maxHeartbeats 6000000

namespace Few
open Batch EFLOuter
def chosen (D : Stripe3.Board) (roots r : Rep) :=
  possible D r &&& slimBits D.w (options D roots r)

def slimCover (D : Stripe3.Board) (roots : Rep) (X Y : List Rep) : Bool :=
  let Z : List Card10 := Y.map (fun v => (0,chosen D roots v))
  let f := flags D.w Z
  let c := pack (D.w+1) Prod.snd Z
  decide (Z.length ≤ 2^10) &&
    X.all (fun r => twoFlags D.w Z (tile (D.w+1) (possible D r) 10 &&& c) &&& f == f)

def slimHits (D : Stripe3.Board) (roots r s : Rep) :=
  ∃ k < D.w, ∃ l < D.w, k ≠ l ∧
    ((possible D r).testBit k = true ∧ (chosen D roots s).testBit k = true) ∧
    ((possible D r).testBit l = true ∧ (chosen D roots s).testBit l = true)

theorem slimCoverOK {D : Stripe3.Board} {roots : Rep} {X Y : List Rep}
    (ok : slimCover D roots X Y = true) : ∀ r ∈ X, ∀ s ∈ Y, slimHits D roots r s := by
  intro r mr s ms
  unfold slimCover at ok
  obtain ⟨len,all⟩ := Bool.and_eq_true_iff.mp ok
  let Z : List Card10 := Y.map (fun v => (0,chosen D roots v))
  have size : Z.length ≤ 2^10 := of_decide_eq_true len
  have mem : (0,chosen D roots s) ∈ Z := List.mem_map.mpr ⟨s,ms,rfl⟩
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

variable {D : Stripe3.Board} {roots r s : Rep} {T A B C : Family} {k : ℕ}

theorem extractSlim (ls : Stripe3.Listed T roots) (ok : check roots D = true)
    (br : B.image mask = r.toFinset) (cs : C.image mask = s.toFinset)
    (sb : B ⊆ net firstTen T) (sc : C ⊆ net firstTen T)
    (b : (possible D r).testBit k = true) (c : (chosen D roots s).testBit k = true) :
    ∃ g, Works firstTen T g ∧ (∀ L ∈ net firstTen T, Stripe3.lit D k L (g L)) ∧
      Rain60 g B ∧ Rain60 g C ∧ SlimFree firstTen T C g := by
  rw [chosen,Nat.testBit_and,Bool.and_eq_true] at c
  have live := (good b).1
  obtain ⟨g,w,f⟩ := colors ls ok live
  refine ⟨g,w,f,rowOK br b (fun _ q => f _ (sb q)),rowOK cs c.1 (fun _ q => f _ (sc q)),?_⟩
  intro t _
  obtain ⟨x,y,i,j,n,m,u,v,h,e⟩ := slimBitsOK c.2 t
  exact ⟨tenEmb x,tenEmb y,i,j,fun a => n (tenEmb.injective a),m,
    optionsOK ls cs sc f live x i t u h,optionsOK ls cs sc f live y j t v e⟩

theorem slimOK {a b : ℕ} (big : 4 ≤ a) (ok : check roots D = true)
    (screen : screenPairs D roots (fun n => 1 <<< n) = true)
    (test : ∀ r ∈ rowMasks roots b, ∀ s ∈ rowMasks roots 2, slimHits D roots r s) :
    SlimEntry roots a b := by
  intro T A B C ls tr _ ra rb rc sa sb sc x y z
  obtain ⟨r,m,d⟩ := rowList ls tr rb y sb
  obtain ⟨s,n,e⟩ := rowList ls tr rc z sc
  obtain ⟨k,hk,l,hl,ne,⟨bk,ck⟩,bl,cl⟩ := test r m s n
  obtain ⟨g,wg,vg,gb,gc,eg⟩ := extractSlim ls ok d e sb sc bk ck
  obtain ⟨f,wf,vf,fb,fc,ef⟩ := extractSlim ls ok d e sb sc bl cl
  rcases oneVaried (show 4 ≤ A.card by omega)
    (compat_sound ls tr ra sa (offDiag screen hk hl ne) vg vf) with i|i
  · exact ⟨g,wg,i,gb,gc,eg⟩
  exact ⟨f,wf,i,fb,fc,ef⟩
end Few
end EFL13M33Three.QuadNine.Walk10
