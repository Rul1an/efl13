module
public import EFL13.M33Three.ReciprocalTwoBatchSide
public import EFL13.M33Three.ReciprocalTwoBatchSplit322
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.Few
open EFL13Geometry Finset Outside Batch
open EFLOuter (mask)
set_option maxHeartbeats 5400000

def portion (cut : ℕ → ℕ) (b : Bool) (x v : ℕ) : ℕ :=
  if b then v &&& cut x else v ^^^ (v &&& cut x)

def selectedSide (D : Stripe3.Board) (roots : Rep) (cut : ℕ → ℕ) (b : Bool) (r : Rep) :=
  reserved D r &&& side D.w (fun x => portion cut b x (options D roots r x))

def cellOwner (D : Stripe3.Board) (cut : ℕ → ℕ) (k : ℕ) (p : Fin 13 × Shade) :=
  (cut p.1.val).testBit (D.w*p.2.val+k)

theorem halfHits {D : Stripe3.Board} {roots r : Rep} {cut : ℕ → ℕ} {k : ℕ}
    {T C : Family} {g : Line → Shade} {b : Bool}
    (ls : Stripe3.Listed T roots) (cs : C.image mask = r.toFinset)
    (sc : C ⊆ net firstTen T)
    (valid : ∀ L ∈ net firstTen T, Stripe3.lit D k L (g L))
    (ok : (selectedSide D roots cut b r).testBit k = true) :
    Rain60 g C ∧ (8 : Shade) ∉ C.image g ∧
    ∃ x y i j, x ≠ y ∧ i ≠ j ∧ SlimAt firstTen T C g 8 x i ∧ SlimAt firstTen T C g 8 y j ∧
      cellOwner D cut k (x,i) = b ∧ cellOwner D cut k (y,j) = b := by
  rw [selectedSide,Nat.testBit_and,Bool.and_eq_true] at ok
  have v := reservedOK cs (fun _ m => valid _ (sc m)) ok.1
  let f := fun x => portion cut b x (options D roots r x)
  obtain ⟨⟨x,y,i,j,n,u,v'⟩,⟨z,t,o,p,d,h,l⟩⟩ := sideHits ok.2
  obtain ⟨X,I,Y,J,XI,YJ,ne,ij⟩ := twoRel322 (sideBit D.w k f)
    ⟨x,i,y,j,u,v',n⟩ ⟨z,o,t,p,h,l,d⟩
  have actual (a : Fin 10) (c : Shade) (hit : sideBit D.w k f a c) :
      SlimAt firstTen T C g 8 (tenEmb a) c ∧ cellOwner D cut k (tenEmb a,c) = b := by
    obtain ⟨low,hc⟩ := hit
    have facts : (options D roots r a.val).testBit (D.w*c.val+k) = true ∧
        (cut a.val).testBit (D.w*c.val+k) = b := by
      unfold f portion at hc
      cases b <;> cases u : (cut a.val).testBit (D.w*c.val+k) <;>
        cases v : (options D roots r a.val).testBit (D.w*c.val+k) <;>
        simp [Nat.testBit_and,Nat.testBit_xor,u,v] at hc ⊢
    exact ⟨optionsOK ls cs sc valid (reservedLive ok.1) a c 8
      (fun e => (Nat.ne_of_lt low) (congrArg Fin.val e)) facts.1,facts.2⟩
  have ax := actual X I XI
  have ay := actual Y J YJ
  exact ⟨v.1,v.2,tenEmb X,tenEmb Y,I,J,fun e => ne (tenEmb.injective e),ij,
    ax.1,ay.1,ax.2,ay.2⟩
end EFL13M33Three.QuadNine.Walk10.Few
