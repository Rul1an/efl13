module
public import EFL13.M33Three.ReciprocalPairHits
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10
open EFL13Geometry EFL13Completion Finset Outside NineSplit
set_option maxHeartbeats 6000000

def varied44 (g : Line → Shade) (A : Family) : Prop :=
  ∃ L ∈ A, ∃ M ∈ A, g L ≠ g M

def twinEntry (r : Rep) : Prop :=
  ∀ (T A B C : Family), Stripe3.Listed T r → (∀ M ∈ T, M.card = 3) →
  Row firstTen A → Row firstTen B → Row firstTen C →
  A ⊆ net firstTen T → B ⊆ net firstTen T → C ⊆ net firstTen T →
  4 ≤ A.card → 4 ≤ B.card → C.card = 4 →
  ∃ g, Works firstTen T g ∧ varied44 g A ∧ varied44 g B ∧ Rain60 g C

def twinPanel (source : Layer) := ∀ r ∈ source, twinEntry r

namespace Few
variable {T A B C : Family} {D : Stripe3.Board} {roots r : Rep}

theorem oneVaried {g f : Line → Shade} (big : 4 ≤ A.card)
    (lim : ∀ i j : Shade, (A.filter (fun L => g L = i ∧ f L = j)).card ≤ 3) :
    varied44 g A ∨ varied44 f A := by
  obtain ⟨L,l⟩ := card_pos.mp (show 0 < A.card by omega)
  unfold varied44
  by_contra! same
  have sub : A ⊆ A.filter (fun M => g M = g L ∧ f M = f L) := by
    intro M m
    exact mem_filter.mpr ⟨m,same.1 M m L l,same.2 M m L l⟩
  have := (card_le_card sub).trans (lim (g L) (f L))
  omega

def threeLive (p w : ℕ) : Bool :=
  (tripleScan (fun i => p >>> i) w).2.2.testBit 0

def testTwin (D : Stripe3.Board) (roots : Rep) :=
  (rowMasks roots 4).all fun r => threeLive (possible D r) D.w

theorem twin (ok : check roots D = true)
    (screen : screenPairs D roots (fun n => 1 <<< n) = true)
    (hit : testTwin D roots = true) : twinEntry roots := by
  intro T A B C ls tr ra rb rc sa sb sc x y z
  obtain ⟨s,m,d⟩ := rowList ls tr rc z sc
  obtain ⟨k,hk,j,hj,i,hi,u⟩ := (tripleScanOK (fun l => possible D s >>> l) D.w 0).2.2
    (List.all_eq_true.mp hit s m)
  simp only [Nat.testBit_shiftRight] at u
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

end Few
end EFL13M33Three.QuadNine.Walk10
