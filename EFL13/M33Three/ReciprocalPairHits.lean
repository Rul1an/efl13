module
public import EFL13.M33Three.ReciprocalPairMask
public import EFL13.M33Three.ReciprocalPairSignal
public import EFL13.M33Three.ReciprocalTouch
public import EFL13.M33Three.ReciprocalPullSep
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.Few
open Finset EFLOuter NineSplit Outside
open EFL13Geometry (Family)
open Stripe3 (lit Listed)
set_option maxHeartbeats 4800000
variable {T A B C : Family} {D : Stripe3.Board} {roots r s : Rep} {k : ℕ}

def hits (D : Stripe3.Board) (r s : Rep) :=
  ∃ k < D.w, ∃ l < D.w, k ≠ l ∧
    (pairSignal D r s).testBit k = true ∧ (pairSignal D r s).testBit l = true

theorem extractHit (ls : Listed T roots) (ok : check roots D = true)
    (br : B.image mask = r.toFinset) (cs : C.image mask = s.toFinset)
    (sb : B ⊆ net firstTen T) (sc : C ⊆ net firstTen T)
    (p : (pairSignal D r s).testBit k = true) :
    ∃ g, Works firstTen T g ∧ (∀ L ∈ net firstTen T, lit D k L (g L)) ∧
      Rain60 g B ∧ Rain60 g C ∧ ((B ∪ C).image g).card ≤ 6 := by
  obtain ⟨live,cert⟩ := pairSignalOK br cs p
  obtain ⟨g,w,f⟩ := colors ls ok live
  exact ⟨g,w,f,cert g (fun _ m => f _ (union_subset sb sc m))⟩

def rowMasks (roots : Rep) (x : ℕ) := Pool.grow roots (10-x) x 1023

theorem pairEntry {b c : ℕ} (ok : check roots D = true)
    (screen : screenPairs D roots (fun n => 1 <<< n) = true)
    (hit : ∀ r ∈ rowMasks roots b, ∀ s ∈ rowMasks roots c, hits D r s) :
    SepEntry roots 4 b c := by
  intro T A B C ls tr ra rb rc sa sb sc _ _ _ x y z
  obtain ⟨j,n,d⟩ := rowList ls tr rb y sb
  obtain ⟨u,p,e⟩ := rowList ls tr rc z sc
  obtain ⟨k,kl,l,ll,ne,a,v⟩ := hit j n u p
  obtain ⟨g,wg,vg,gb,gc,ug⟩ := extractHit ls ok d e sb sc a
  obtain ⟨f,wf,vf,fb,fc,uf⟩ := extractHit ls ok d e sb sc v
  exact twoWordSolve g f wg wf gb gc fb fc ug uf x
    (compat_sound ls tr ra sa (offDiag screen kl ll ne) vg vf)

end EFL13M33Three.QuadNine.Walk10.Few
