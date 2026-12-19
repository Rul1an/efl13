module
public import EFL13.M33Three.QuadNineRowVerify
public import EFL13.M33Three.QuadNineMasksOf
public import EFL13.M33Three.QuadNineEightGrid
@[expose] public section
namespace EFL13M33Three.QuadNine.NineRows
open Finset LL EFL13Completion
open EFL13Geometry (Family)
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
namespace Bits
def unclass (z : ℕ) : ℕ → Rep
  | 0 => []
  | n+1 => if z == 0 then [] else (z &&& 8191) :: unclass (z >>> 13) n
def unpack (z : ℕ) : Classes := (List.range 12).map fun i => unclass (z >>> (78*i)) 6
def fits (q : Four) (z : ℕ) := smallRows q && ok (masksOf q) (unpack z)
def check : List Four → List ℕ → Bool
  | [], [] => true
  | q :: qs, z :: zs => fits q z && check qs zs
  | _, _ => false
theorem sound {q : Four} {z : ℕ} (h : fits q z = true) : Direct q := by
  obtain ⟨low,works⟩ := Bool.and_eq_true_iff.mp h
  exact viaDirect q _ _ (masksOf_eq low) (ok_sound works)
def Each (qs : List Four) := ∀ q ∈ qs, Direct q
theorem each {qs : List Four} (zs : List ℕ) (h : check qs zs = true) : Each qs := by
  intro q hq
  induction qs generalizing zs with
  | nil => simp at hq
  | cons x xs ih =>
    cases zs with
    | nil => simp [check] at h
    | cons z zs =>
      rw [check,Bool.and_eq_true] at h
      rcases List.mem_cons.mp hq with rfl|m
      · exact sound h.1
      · exact ih zs h.2 m

theorem append {a b : List Four} (ha : Each a) (hb : Each b) : Each (a ++ b) := by
  intro q h
  exact (List.mem_append.mp h).elim (ha q) (hb q)
def slice (t : PairState) (c d : ℕ) :=
  (EFLSlots.matches c (EFLOuter.gen (t.1 ++ t.2) 9 2 511)).flatMap fun r =>
    (EFLSlots.matches d (EFLOuter.gen (t.1 ++ t.2 ++ r) 9 2 511)).map fun s =>
      (t.1,t.2,r,s)
theorem grid {ts : List PairState} {c d : ℕ} (h : ∀ t ∈ ts, Each (slice t c d)) :
    Grid ts c d := by
  intro t ht r hr s hs
  exact h t ht _ (List.mem_flatMap.mpr ⟨r,hr,List.mem_map.mpr ⟨s,hs,rfl⟩⟩)

end Bits
end EFL13M33Three.QuadNine.NineRows
