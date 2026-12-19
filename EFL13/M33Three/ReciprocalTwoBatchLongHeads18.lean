module
import all Mathlib.Data.List.Sort
public import EFL13.M33Three.ReciprocalTwoBatchOddFourWindows
@[expose] public section
namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.HeadMap
open LL Finset NineRows OddFour.Tables
open EFL13Geometry (Family)
open EFLOuter (mask img emb mask_injective img_mask)
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable {r : Rep} {heads xs : Layer} {cs : List ℕ}
private theorem hit {t : Rep} (h : jumps r heads xs cs = true) (m : t ∈ xs) :
    ∃ code, OddFour.Tables.jump r heads t code = true := by
  induction xs generalizing cs with
  | nil => simp at m
  | cons a rest ih =>
    cases cs with
    | nil => simp [jumps] at h
    | cons b tail =>
      rw [jumps,Bool.and_eq_true] at h
      rcases List.mem_cons.mp m with rfl|u
      · exact ⟨b,h.1⟩
      exact ih h.2 u


theorem reduce (ok : jumps r heads xs cs = true) (A : Family) (m : A ∈ xs.map base) :
    ∃ σ : Point ↪ Point, firstNine.map σ = firstNine ∧ send σ (base r) = base r ∧
      send σ A ∈ heads.map base := by
  obtain ⟨t,mt,rfl⟩ := List.mem_map.mp m
  obtain ⟨code,h⟩ := hit ok mt
  simp only [OddFour.Tables.jump] at h
  split at h
  · contradiction
  next dst eq =>
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨⟨⟨full,nine⟩,root⟩,move⟩ := h
    refine ⟨emb _ full,?_,moveEdgeOK_sound full root,
      List.mem_map.mpr ⟨dst,List.mem_of_getElem? eq,(moveEdgeOK_sound full move).symm⟩⟩
    apply mask_injective
    rw [← img_mask (code >>> 7) _ (fun _ => rfl),firstMask,nine]


def root18 : Rep := [224, 259, 292, 328, 400]
def wide18 : Layer := [[5, 34, 80, 136], [5, 40, 80, 130], [5, 48, 66, 136], [6, 33, 80, 136], [6, 40, 80, 129], [6, 48, 65, 136], [9, 34, 80, 132], [9, 48, 66, 132], [9, 48, 68, 130], [10, 33, 80, 132], [10, 48, 65, 132], [10, 48, 68, 129], [12, 33, 80, 130], [12, 34, 80, 129], [12, 48, 65, 130], [12, 48, 66, 129], [17, 34, 68, 136], [17, 40, 66, 132], [17, 40, 68, 130], [18, 33, 68, 136], [18, 40, 65, 132], [18, 40, 68, 129], [20, 33, 66, 136], [20, 34, 65, 136], [20, 40, 65, 130], [20, 40, 66, 129], [24, 33, 66, 132], [24, 33, 68, 130], [24, 34, 65, 132], [24, 34, 68, 129], [5, 10, 48], [5, 10, 80], [5, 18, 40], [5, 18, 136], [5, 24, 34], [5, 24, 66], [5, 24, 130], [5, 40, 66], [5, 48, 130], [6, 9, 48], [6, 9, 80], [6, 17, 40], [6, 17, 136], [6, 24, 33], [6, 24, 65], [6, 24, 129], [6, 40, 65], [6, 48, 129], [9, 18, 68], [9, 18, 132], [9, 20, 34], [9, 20, 66], [9, 20, 130], [9, 34, 68], [9, 80, 130], [10, 17, 68], [10, 17, 132], [10, 20, 33], [10, 20, 65], [10, 20, 129], [10, 33, 68], [10, 80, 129], [12, 17, 34], [12, 17, 66], [12, 17, 130], [12, 18, 33], [12, 18, 65], [12, 18, 129], [12, 33, 66], [12, 34, 65], [17, 34, 132], [17, 66, 136], [18, 33, 132], [18, 65, 136], [20, 33, 130], [20, 34, 129], [24, 65, 130], [24, 66, 129], [40, 80, 132], [48, 68, 136]]
def heads18 : Layer := [[5, 34, 80, 136], [5, 40, 80, 130], [12, 33, 80, 130], [5, 10, 48], [5, 24, 34], [5, 24, 66], [5, 40, 66], [12, 33, 66], [40, 80, 132]]
def codes18 : List ℕ := [458606521834604544, 458606554054723585, 458606521834604545, 458606521834602624, 458606554054721665, 458606521834602625, 458606517807089665, 458606517807089664, 458606552040966145, 458606517807087745, 458606517807087744, 458606552040964225, 458606554054723586, 458606554054721666, 458606552040966146, 458606552040964226, 458606485586970625, 458606487600728065, 458606485586970624, 458606485586968705, 458606487600726145, 458606485586968704, 458606521834604546, 458606521834602626, 458606487600726146, 458606487600728066, 458606517807087746, 458606485586968706, 458606517807089666, 458606485586970626, 458606554054723587, 458606552040964227, 458606521834604547, 458606487600726147, 458606521834604548, 458606554054723589, 458606521834604549, 458606554054723590, 458606521834604550, 458606554054721667, 458606552040966147, 458606521834602627, 458606487600728067, 458606521834602628, 458606554054721669, 458606521834602629, 458606554054721670, 458606521834602630, 458606517807089667, 458606485586968707, 458606552040966149, 458606517807089668, 458606517807089669, 458606552040966150, 458606517807089670, 458606517807087747, 458606485586970627, 458606552040964229, 458606517807087748, 458606517807087749, 458606552040964230, 458606517807087750, 458606487600728069, 458606485586970629, 458606485586970628, 458606487600726149, 458606485586968709, 458606485586968708, 458606552040964231, 458606552040966151, 458606487600728070, 458606485586970630, 458606487600726150, 458606485586968710, 458606487600726151, 458606487600728071, 458606485586968711, 458606485586970631, 458606487600726152, 458606485586968712]
theorem first : jumps root18 heads18 (win wide18 0 40) (win codes18 0 40) = true := by decide +kernel
theorem last : jumps root18 heads18 (win wide18 40 40) (win codes18 40 40) = true := by decide +kernel
theorem all18 : jumps root18 heads18 wide18 codes18 = true :=
  endNorm (n:=80) (by decide +kernel) (by decide +kernel)
    (splitNorm (i:=0) (n:=40) (m:=40) first last)
theorem reject : jumps root18 heads18 wide18 (127::codes18.tail) = false := by decide +kernel
end EFL13M33Three.QuadNine.OddThree.OrbitRows.HeadMap
