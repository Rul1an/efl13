module
public import EFL13.M33Three.QuadNineIndex3
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 3600000
variable {F : Finset Line} {L M N : Line} {p : Lab} {u : Shade}
namespace Stripe3
def visit (f : Ticket → List Ticket → Bool) : List Ticket → Bool
  | [] => true
  | x :: xs => f x xs && visit f xs

theorem firstVisit {f : Ticket → List Ticket → Bool} {xs : List Ticket} {S : Finset Ticket}
    (ok : visit f xs = true) (has : ∃ v ∈ S, v ∈ xs) :
    ∃ x ∈ S, ∃ tail, f x tail = true ∧ ∀ v ∈ S.erase x, v ∈ xs → v ∈ tail := by
  induction xs with
  | nil => simp at has
  | cons x xs ih =>
    rw [visit,Bool.and_eq_true] at ok
    by_cases h : x ∈ S
    · exact ⟨x,h,xs,ok.1,fun v m s => (List.mem_cons.mp s).resolve_left (mem_erase.mp m).1⟩
    · have sub (v) (m : v ∈ S) (s : v ∈ x::xs) : v ∈ xs :=
        (List.mem_cons.mp s).resolve_left (fun eq => h (eq ▸ m))
      obtain ⟨v,m,s⟩ := has
      obtain ⟨y,my,tail,t,all⟩ := ih ok.2 ⟨v,m,sub v m s⟩
      exact ⟨y,my,tail,t,fun z mz sz => all z mz (sub z (mem_of_mem_erase mz) sz)⟩

def neighbors (x : Ticket) (xs : List Ticket) :=
  xs.filter (fun y => (x.1 &&& y.1) == 0)
def Apart (S : Finset Ticket) :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x.1 &&& y.1 = 0
def Shared (S : Finset Ticket) (z : ℕ) :=
  ∃ k, z.testBit k = true ∧ ∀ v ∈ S, v.2.2.testBit k = true
def HotOnly (hs : List Ticket) := ∀ v ∈ hs, 1 ≤ v.2.1
def charge (S : Finset Ticket) := ∑ x ∈ S, x.2.1

variable {S : Finset Ticket} {x : Ticket} {z : ℕ}
theorem finish (_h : x ∈ S) (y : Shared (S.erase x) (z &&& x.2.2)) :
    Shared S z := by
  obtain ⟨k,bit,all⟩ := y
  rw [Nat.testBit_and,Bool.and_eq_true] at bit
  refine ⟨k,bit.1,?_⟩
  intro v m
  rcases eq_or_ne v x with rfl|d
  · exact bit.2
  · exact all v (mem_erase.mpr ⟨d,m⟩)

theorem subnear {xs : List Ticket} (dis : Apart S) (m : x ∈ S)
    {v : Ticket} (e : v ∈ S.erase x) (n : v ∈ xs) : v ∈ neighbors x xs :=
  List.mem_filter.mpr ⟨n,beq_iff_eq.mpr (dis x m v (mem_of_mem_erase e) (mem_erase.mp e).1.symm)⟩

theorem subapart (dis : Apart S) (x : Ticket) : Apart (S.erase x) :=
  fun i a j b => dis i (mem_of_mem_erase a) j (mem_of_mem_erase b)

def walk : ℕ → List Ticket → ℕ → Bool
  | 0,_,z => z != 0
  | n+1,xs,z => visit (fun x tail => walk n (neighbors x tail) (z &&& x.2.2)) xs

theorem walk_ok (n : ℕ) {xs : List Ticket} (h : walk n xs z = true) (size : S.card = n)
    (dis : Apart S) (sub : ∀ v ∈ S, v ∈ xs) : Shared S z := by
  induction n generalizing S xs z with
  | zero =>
    rw [walk,bne_iff_ne] at h
    have pos : ∃ k, z.testBit k = true := by
      by_contra! e
      exact h (Nat.eq_of_testBit_eq (fun k => by simp [e k]))
    obtain ⟨k,q⟩ := pos
    exact ⟨k,q,by simp [card_eq_zero.mp size]⟩
  | succ n ih =>
    obtain ⟨v,m⟩ := card_pos.mp (by omega : 0 < S.card)
    rw [walk] at h
    obtain ⟨x,i,tail,ok,t⟩ := firstVisit h ⟨v,m,sub v m⟩
    exact finish i (ih ok (by rw [card_erase_of_mem i,size];omega) (subapart dis x)
      (fun y e => subnear dis i e (t y e (sub y (mem_of_mem_erase e)))))
end Stripe3
end EFL13M33Three.QuadNine
