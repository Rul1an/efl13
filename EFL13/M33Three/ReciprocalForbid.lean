module
public import EFL13.M33Three.ReciprocalEntry
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.Forbid
open Finset EFLOuter
open EFL13Geometry (Family)
set_option maxHeartbeats 3200000
def unionBits (f : ℕ → ℕ) : Rep → ℕ
  | [] => 0
  | m::ms => f m ||| unionBits f ms
def blanket (f : ℕ → ℕ) (x tag : ℕ) :=
  (allRows x).all fun r => unionBits f r &&& tag == tag
def safe (f : ℕ → ℕ) (idx : ℕ) (roots exceptions : Rep) :=
  (gen [] 10 2 1023).all fun m =>
    !(f m).testBit idx || !Stripe3.allowed roots m || exceptions.contains m

variable {f : ℕ → ℕ} {idx tag x b c : ℕ} {roots exceptions r : Rep}

theorem bit {r : Rep} (h : (unionBits f r).testBit idx = true) :
    ∃ m ∈ r, (f m).testBit idx = true := by
  induction r with
  | nil => simp [unionBits] at h
  | cons m ms ih =>
    rw [unionBits,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with z|z
    · exact ⟨m,by simp,z⟩
    obtain ⟨a,p,q⟩ := ih z
    exact ⟨a,List.mem_cons_of_mem _ p,q⟩

structure Obstruction (roots : Rep) (x : ℕ) (exceptions : Rep) : Prop where
  must : ∀ (T R : Family), Stripe3.Listed T roots → (∀ M ∈ T, M.card = 3) →
    Row firstTen R → R ⊆ net firstTen T → R.card = x →
    ∃ M ∈ R, mask M ∈ exceptions

theorem obstruction (h : blanket f x tag = true) (live : tag.testBit idx = true)
    (ok : safe f idx roots exceptions = true) : Obstruction roots x exceptions := by
  constructor
  intro T R ls tr row sub sz
  obtain ⟨r,m,eq,_⟩ := allRows_cover x R row sz
  have v := congrArg (fun a : ℕ => a.testBit idx) (eq_of_beq (List.all_eq_true.mp h r m))
  rw [Nat.testBit_and,live,Bool.and_true] at v
  obtain ⟨e,i,j⟩ := bit v
  have l := List.mem_toFinset.mpr i
  rw [← eq] at l
  obtain ⟨M,n,rfl⟩ := mem_image.mp l
  have allow : Stripe3.allowed roots (mask M) = true := by
    rcases mem_union.mp (sub n) with t|t
    · have h3 := tr _ t
      have := row.size M n
      omega
    exact Stripe3.avoids ls (mem_filter.mp t).2
  have g := genTen (row.size M n) (row.inside M n) (Subset.rfl : firstTen ⊆ firstTen)
  rw [firstMask] at g
  have u := List.all_eq_true.mp ok (mask M) g
  exact ⟨M,n,by simpa [j,allow] using u⟩

theorem empty (h : Obstruction roots x []) : Entry roots x b c := by
  intro T A B C ls tr ra rb rc sa sb sc ab ac bc xA xB xC
  obtain ⟨_,_,u⟩ := h.must T A ls tr ra sa xA
  simp at u

theorem single {p : ℕ} (h : Obstruction roots x [p]) : Entry roots x x c := by
  intro T A B C ls tr ra rb rc sa sb sc ab ac bc xA xB xC
  obtain ⟨M,m,u⟩ := h.must T A ls tr ra sa xA
  obtain ⟨N,n,v⟩ := h.must T B ls tr rb sb xB
  have eq := mask_injective ((List.mem_singleton.mp u).trans (List.mem_singleton.mp v).symm)
  exact False.elim (disjoint_left.mp ab m (eq.symm ▸ n))

theorem double {p q : ℕ} (h : Obstruction roots x [p,q]) : Entry roots x x x := by
  intro T A B C ls tr ra rb rc sa sb sc ab ac bc xA xB xC
  obtain ⟨M,m,u⟩ := h.must T A ls tr ra sa xA
  obtain ⟨N,n,v⟩ := h.must T B ls tr rb sb xB
  obtain ⟨L,l,w⟩ := h.must T C ls tr rc sc xC
  have mn : mask M ≠ mask N := fun e => disjoint_left.mp ab m ((mask_injective e).symm ▸ n)
  have ml : mask M ≠ mask L := fun e => disjoint_left.mp ac m ((mask_injective e).symm ▸ l)
  have nl : mask N ≠ mask L := fun e => disjoint_left.mp bc n ((mask_injective e).symm ▸ l)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at u v w
  exfalso
  rcases u with u|u <;> rcases v with v|v <;> rcases w with w|w <;> omega
end EFL13M33Three.QuadNine.Walk10.Forbid
