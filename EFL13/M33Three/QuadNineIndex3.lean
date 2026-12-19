module
public import EFL13.M33Three.QuadNineFit3
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 3600000
variable {F : Finset Line} {L M N : Line} {p : Lab} {u : Shade}
namespace Stripe3
open EFLOuter (mask mask_injective bit_mask)
open EFL13Geometry (Family)
abbrev Ticket := ℕ × ℕ × ℕ
def marks : List ℕ → ℕ
  | [] => 0
  | m::ms => (1 <<< m) ||| marks ms
def record (D : Board) (r : List ℕ) : Ticket :=
  (marks r, if r.any (fun m => m.testBit 0) then 1 else 0, useful D r)
def tickets (roots : List ℕ) (D : Board) :=
  (((allRows 4).filter (fun r => r.all (allowed roots))).map (record D)).reverse

theorem marks_bit (r : List ℕ) (i : ℕ) : (marks r).testBit i = true ↔ i ∈ r := by
  induction r with
  | nil => simp [marks]
  | cons m ms ih =>
    rw [marks,Nat.testBit_or,Bool.or_eq_true,ih,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow]
    simp [eq_comm]

structure Matches (D : Board) (R : Family) (v : Ticket) : Prop where
  mem : ∀ i, v.1.testBit i = true ↔ i ∈ R.image mask
  cost : v.2.1 = if (0 : Point) ∈ support R then 1 else 0
  valid : ∀ (k : ℕ) (c : Line → Shade), v.2.2.testBit k = true →
    (∀ M ∈ R, lit D k M (c M)) → Fits c 8 R
  live : ∀ k, v.2.2.testBit k = true → (full D).testBit k = true

variable {T R S : Family} {roots : List ℕ} {D : Board} {v u : Ticket}
theorem match_ticket (D : Board) (ls : Listed T roots) (tr : ∀ M ∈ T, M.card = 3) (h : Row firstNine R)
    (size : R.card = 4) (sub : R ⊆ net firstNine T) :
    ∃ v ∈ tickets roots D, Matches D R v := by
  obtain ⟨r,m,eq,_⟩ := allRows_cover 4 R h size
  have allowedAll : r.all (allowed roots) = true := by
    apply List.all_eq_true.mpr
    intro e he
    have j := List.mem_toFinset.mpr he
    rw [← eq] at j
    obtain ⟨M,n,rfl⟩ := mem_image.mp j
    rcases mem_union.mp (sub n) with t|t
    · have h3 := tr _ t
      have := h.size M n
      omega
    · exact avoids ls (mem_filter.mp t).2
  refine ⟨record D r,List.mem_reverse.mpr (List.mem_map.mpr
    ⟨r,List.mem_filter.mpr ⟨m,allowedAll⟩,rfl⟩),?_⟩
  constructor
  · intro i
    rw [record,eq,List.mem_toFinset]
    exact marks_bit r i
  · have iff0 : r.any (fun m => m.testBit 0) = true ↔ (0 : Point) ∈ support R := by
      rw [List.any_eq_true]
      constructor
      · rintro ⟨a,ma,bit⟩
        have j := List.mem_toFinset.mpr ma
        rw [← eq] at j
        obtain ⟨M,n,rfl⟩ := mem_image.mp j
        exact mem_biUnion.mpr ⟨M,n,(bit_mask M 0).mp bit⟩
      · intro i
        obtain ⟨M,n,e⟩ := mem_biUnion.mp i
        exact ⟨mask M,List.mem_toFinset.mp (eq ▸ mem_image_of_mem mask n),(bit_mask M 0).mpr e⟩
    simp only [record,iff0]
  · exact fun _ _ z valid => rowOK eq z valid
  · exact fun _ z => (good (D := D) (r := r) z).1

theorem Matches.apart (a : Matches D R v) (b : Matches D S u) (d : Disjoint R S) :
    v.1 &&& u.1 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_and,Bool.and_eq_true,a.mem,b.mem]
  simp only [Nat.zero_testBit,Bool.false_eq_true,iff_false]
  rintro ⟨m,n⟩
  obtain ⟨M,h,rfl⟩ := mem_image.mp m
  obtain ⟨N,j,eq⟩ := mem_image.mp n
  exact disjoint_left.mp d h (mask_injective eq ▸ j)
end Stripe3
end EFL13M33Three.QuadNine
