module
public import EFL13.M33Three.ReciprocalTwoBatchHalf
public import EFL13.M33Three.ReciprocalTwoBatchNeonShort
public import EFL13.M33Three.ReciprocalTwoBatchLinked
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.Few
open EFL13Geometry Finset Outside Batch
open EFLOuter (mask)
set_option maxHeartbeats 5400000

def divided (D : Stripe3.Board) (roots : Rep) (cut : ℕ → ℕ) :=
  productCheck D.w (selectedSide D roots cut false) (selectedSide D roots cut true)
    (reserved D) (rowMasks roots 2) (rowMasks roots 3)

theorem entry322 {D : Stripe3.Board} {roots : Rep} {cut : ℕ → ℕ}
    (ok : check roots D = true) (test : divided D roots cut = true) : Entry322 roots := by
  intro T A B C ls tr ra rb rc sa sb sc x y z
  obtain ⟨r,m,d⟩ := rowList ls tr ra x sa
  obtain ⟨s,n,e⟩ := rowList ls tr rb y sb
  obtain ⟨t,o,f⟩ := rowList ls tr rc z sc
  obtain ⟨k,b,i,j⟩ := productCheckOK test m n o
  obtain ⟨g,w,l⟩ := colors ls ok (reservedLive b)
  obtain ⟨aa,ka⟩ := reservedOK d (fun _ q => l _ (sa q)) b
  obtain ⟨bb,kb,U,V,P,Q,uv,pq,u,v,fu,fv⟩ := halfHits ls e sb l i
  obtain ⟨cc,kc,X,Y,I,J,xy,ij,hx,hy,tx,ty⟩ := halfHits ls f sc l j
  refine ⟨g,w,aa,bb,cc,8,ka,kb,kc,X,Y,I,J,U,V,P,Q,xy,ij,hx,hy,uv,pq,u,v,?_,?_,?_,?_⟩
  · intro a
    rw [a,fu] at tx
    contradiction
  · intro a
    rw [a,fu] at ty
    contradiction
  · intro a
    rw [a,fv] at tx
    contradiction
  · intro a
    rw [a,fv] at ty
    contradiction

theorem entry332 {D : Stripe3.Board} {roots : Rep}
    (ok : check roots D = true) (test : oneShort D roots = true) : Entry332 roots :=
  shortOK ok test
end EFL13M33Three.QuadNine.Walk10.Few
