module
public import EFL13.M33Three.ReciprocalTwoBatchWideBridge
public import EFL13.M33Three.ReciprocalTwoBatchSupply
public import EFL13.M33Three.ReciprocalTwoBatchOptionPair
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.Few
open EFL13Geometry Finset Outside Batch
open EFLOuter (mask)
set_option maxHeartbeats 5400000

def wideTest (D : Stripe3.Board) (roots : Rep) (size w n : ℕ) :=
  Options.paired w (supply D (6-size)) (reserved D)
    (selectedSide D roots (fun _ => 0) false)
    (rowMasks roots size) (rowMasks roots 2) n

theorem wideOK {D : Stripe3.Board} {roots : Rep} {size w n : ℕ}
    (big : 4 ≤ size) (ok : check roots D = true) (unique : singleInk D roots = true)
    (test : wideTest D roots size w n = true) : Wide.Entry size roots := by
  intro T A B C ls tr ra rb rc sa sb sc x y z
  obtain ⟨r,m,d⟩ := rowList ls tr ra x sa
  obtain ⟨s,o,e⟩ := rowList ls tr rb y sb
  obtain ⟨t,p,f⟩ := rowList ls tr rc z sc
  obtain ⟨k,i,j,b⟩ := Options.pairedOK test m o p
  obtain ⟨g,good,l⟩ := colors ls ok (reservedLive j)
  obtain ⟨bb,kb⟩ := reservedOK e (fun _ q => l _ (sb q)) j
  obtain ⟨cc,kc,X,Y,I,J,xy,ij,hx,hy,_⟩ := halfHits ls f sc l b
  exact ⟨g,good,bb,cc,8,kb,kc,supplyOK (by omega) unique ls d sa l i,X,Y,I,J,xy,ij,hx,hy⟩
end EFL13M33Three.QuadNine.Walk10.Few
