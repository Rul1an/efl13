module
public import EFL13.M33Three.ReciprocalTwoBatchMini57Limits
import all Mathlib.Data.List.Sort
@[expose] public section
namespace EFL13M33Three.QuadNine.OddTwo.Small
open Stripe3.Two.Next (permutes)
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
def band2_0 : Band := ⟨[(true,3582863420437008),(true,3582859676881728),(true,3582854612398608),(false,3582859173504048),(true,3582863451755568),(true,3582859126456848),(false,3582851104850448),(true,3582858874721328),(false,3582850853053248),(true,3582855147110688),(true,3582859126456608),(true,3582858906178368),(true,3582855367311648),(true,3582859676881968),(true,3582859126379568),(false,3582863703552288),(true,3582855147110928),(false,3582863687762448),(true,3582859173503808),(true,3582859661292048),(false,3582850853114928),(true,3582858874659648),(false,3582859676820528),(true,3582859173565488),(true,3582859661091648),(false,3582863703491088),(true,3582855147033408),(true,3582863451694128),(false,3582859676881728),(true,3582858906117168),(false,3582850853192208)],6,15,0⟩
def band2_1 : Band := ⟨[(true,3582855398691888),(true,3582859126379328),(true,3582858906178608),(true,3582863703413808),(true,3582859173642528),(true,3582855367373088),(true,3582863168717088),(true,3582859126518288),(false,3582859173642768),(false,3582863451894288),(true,3582854612336928),(false,3582854596608288),(false,3582859173703968),(true,3582863420298288),(true,3582859676959248),(false,3582855398630448),(true,3582863703490848),(true,3582858874859808),(true,3582859661230368)],4,9,0⟩
def band2_2 : Band := ⟨[(true,3582859677020688),(true,3582854612398608),(true,3582859126518288),(true,3582858874659888),(true,3582855398691888),(false,3582851104911648),(true,3582863168640048),(false,3582859676959248),(true,3582859126456848),(false,3582863703552528),(true,3582863420375328),(true,3582858874659648),(true,3582863703491088),(true,3582855367172928),(true,3582859676959008),(false,3582859173703968),(false,3582863703352128),(true,3582858906255888),(true,3582863420298048),(true,3582863168578608),(true,3582855398769168),(true,3582858906178608),(true,3582859661091888),(false,3582863703491088),(false,3582859173504048),(false,3582850853114928),(true,3582858874721088)],5,13,0⟩
private abbrev trio2 : Trio := (band2_0,band2_1,band2_2)
private theorem all_drop {α : Type} (p : α → Bool) (l : List α) (n k : ℕ)
    (h1 : ((l.drop n).take k).all p = true)
    (h2 : (l.drop (n + k)).all p = true) :
    (l.drop n).all p = true := by
  have hdd : (l.drop n).drop k = l.drop (n + k) :=
    List.drop_drop.trans (congrArg (fun m => l.drop m) (by omega))
  rw [← List.take_append_drop k (l.drop n), List.all_append, hdd, h1, h2]
  rfl
private theorem h_r0 : ready [33, 192] 2 band2_0 = true := by decide +kernel
private theorem h_r1 : ready [33, 192] 2 band2_1 = true := by decide +kernel
private theorem h_r2 : ready [33, 192] 2 band2_2 = true := by decide +kernel
private theorem h_m0 : (matching 0).all (abundant trio2 0) = true := by decide +kernel
private theorem h_m1 : (matching 1).all (abundant trio2 1) = true := by decide +kernel
private theorem h_m2_0 : (((matching 2).drop 0).take 35).all (abundant trio2 2) = true := by decide +kernel
private theorem h_m2_1 : (((matching 2).drop 35).take 35).all (abundant trio2 2) = true := by decide +kernel
private theorem h_m2_2 : (((matching 2).drop 70).take 35).all (abundant trio2 2) = true := by decide +kernel
private theorem h_m2_3 : (((matching 2).drop 105).take 35).all (abundant trio2 2) = true := by decide +kernel
private theorem h_m2_4 : (((matching 2).drop 140).take 35).all (abundant trio2 2) = true := by decide +kernel
private theorem h_m2_5 : (((matching 2).drop 175).take 35).all (abundant trio2 2) = true := by decide +kernel
private theorem h_m2_6 : (((matching 2).drop 210).take 35).all (abundant trio2 2) = true := by decide +kernel
private theorem h_m2_7 : ((matching 2).drop 245).all (abundant trio2 2) = true := by decide +kernel
private theorem h_m2 : (matching 2).all (abundant trio2 2) = true := by
  have h6 := all_drop _ _ 210 35 h_m2_6 h_m2_7
  have h5 := all_drop _ _ 175 35 h_m2_5 h6
  have h4 := all_drop _ _ 140 35 h_m2_4 h5
  have h3 := all_drop _ _ 105 35 h_m2_3 h4
  have h2 := all_drop _ _ 70 35 h_m2_2 h3
  have h1 := all_drop _ _ 35 35 h_m2_1 h2
  exact all_drop _ _ 0 35 h_m2_0 h1
theorem proved2 : ∃ t, tests [33, 192] 2 t = true := by
  refine ⟨trio2, ?_⟩
  unfold tests
  rw [show List.range (min 2 (6 - 2) + 1) = [0, 1, 2] from rfl,
    List.all_cons, List.all_cons, List.all_cons, List.all_nil,
    h_r0, h_r1, h_r2, h_m0, h_m1, h_m2]
  rfl
end EFL13M33Three.QuadNine.OddTwo.Small
