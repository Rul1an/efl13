module
public import EFL13.M33Three.QuadNineEight
public import EFL13.M33Three.QuadNinePaint3
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 3600000
variable {F : Finset Line} {L M N : Line} {p : Lab} {u : Shade}
namespace Stripe3
open EFLOuter (mask bit_mask)
variable {T : Finset Line} {roots : List ℕ} {D : Board} {k : ℕ}
/-- Nine extra singleton rows encode a permutation of low shades in each column.
Shade 8 marks the omitted point. It is allowed to occur on incident lines. -/
def badge (D : Board) (x : ℕ) := D.ink (1 <<< x)
def seals (roots : List ℕ) (D : Board) :=
  let pts := List.range 9
  pts.all fun x =>
    ((spread D.w (badge D x) 9 &&& full D) == full D) &&
    (pts.all fun y => x == y || (badge D x &&& badge D y) == 0) &&
    (edges roots).all fun m =>
      !(m.testBit x) || (spread D.w (badge D x &&& D.ink m) 8 &&& full D) == 0

theorem badgeVacant (ls : Listed T roots) (ok : seals roots D = true)
    (live : (full D).testBit k = true) {c : Line → Shade}
    (litC : ∀ M ∈ net firstNine T, lit D k M (c M)) :
    ∃ p, Vacant firstNine T c p 8 := by
  classical
  simp only [seals,List.all_eq_true,List.mem_range,Bool.and_eq_true,beq_iff_eq,
    Bool.or_eq_true,Bool.not_eq_true'] at ok
  have bound (x : Point) (h : x ∈ firstNine) : x.val < 9 := by
    obtain ⟨i,_,rfl⟩ := mem_map.mp h
    exact i.isLt
  have avail (x : Point) (h : x ∈ firstNine) :
      ∃ v : Shade, (badge D x.val).testBit (D.w*v.val+k) = true := by
    have r := (ok _ (bound x h)).1.1
    have b := congrArg (fun z : ℕ => z.testBit k) r
    simp only [Nat.testBit_and,live,Bool.and_true] at b
    obtain ⟨j,hj,e⟩ := (spread_bit 9).mp b
    exact ⟨⟨j,hj⟩,e⟩
  let lab (x : Point) := if h : x ∈ firstNine then Classical.choose (avail x h) else (0 : Shade)
  have pick (x : Point) (hx : x ∈ firstNine) :
      (badge D x.val).testBit (D.w*(lab x).val+k) = true := by
    simp only [lab,dite_eq_left hx]
    exact Classical.choose_spec (avail x hx)
  refine ⟨lab,?_,?_⟩
  · intro x hx y hy same
    rcases (ok _ (bound x hx)).1.2 _ (bound y hy) with eq|miss
    · exact Fin.ext eq
    · have h := pick x hx
      rw [same] at h
      exact (clash miss h (pick y hy)).elim
  · intro x hx ne M m xm eq
    have pos := (bit_mask M x).mpr xm
    have sep := (ok _ (bound x hx)).2 _ (listed_edges ls m)
    have z : spread D.w (badge D x.val &&& D.ink (mask M)) 8 &&& full D = 0 := by
      simpa [pos] using sep
    refine clash z ?_ live
    apply (spread_bit 8).mpr
    have lt : (lab x).val < 8 := by
      have neq : (lab x).val ≠ 8 := fun h => ne (Fin.ext h)
      omega
    refine ⟨_,lt,?_⟩
    have h := litC M m
    rw [eq] at h
    rw [Nat.testBit_and,pick x hx,Bool.true_and]
    exact h
end Stripe3
end EFL13M33Three.QuadNine
