module
public import EFL13.M33Three.QuadNineVisit3
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 3600000
variable {F : Finset Line} {L M N : Line} {p : Lab} {u : Shade}
namespace Stripe3
abbrev Piles := ℕ → List Ticket
def SoundPiles (B : Piles) := ∀ j, ∀ v ∈ B j, v.2.1 = j
def slide (B : Piles) (j : ℕ) (x : Ticket) (tail : List Ticket) : Piles :=
  fun i => neighbors x (if i = j then tail else B i)
def maxima (n cap m : ℕ) :=
  (List.range (cap+1)).filter fun j => decide (j ≤ m ∧ m ≤ n*j)
def flow : ℕ → ℕ → ℕ → Piles → ℕ → Bool
  | 0,_,_,_,z => z != 0
  | 1,_,m,B,z => (B m).all fun v => (z &&& v.2.2) != 0
  | n+2,cap,m,B,z => (maxima (n+2) cap m).all fun j =>
     visit (fun v tail => flow (n+1) j (m-j) (slide B j v tail) (z &&& v.2.2)) (B j)

theorem visitFirst8 {f : Ticket → List Ticket → Bool} {xs : List Ticket} {S : Finset Ticket}
    (ok : visit f xs = true) (has : ∃ v ∈ S, v ∈ xs) :
    ∃ x ∈ S, x ∈ xs ∧ ∃ tail, (∀ v ∈ tail, v ∈ xs) ∧ f x tail = true ∧
        ∀ v ∈ S.erase x, v ∈ xs → v ∈ tail := by
  induction xs with
  | nil => simp at has
  | cons x xs ih =>
    rw [visit,Bool.and_eq_true] at ok
    by_cases h : x ∈ S
    · exact ⟨x,h,List.mem_cons_self,xs,fun _ => List.mem_cons_of_mem _,ok.1,
        fun v m s => (List.mem_cons.mp s).resolve_left (mem_erase.mp m).1⟩
    · have sub (v) (m : v ∈ S) (s : v ∈ x::xs) : v ∈ xs :=
        (List.mem_cons.mp s).resolve_left (fun eq => h (eq ▸ m))
      obtain ⟨v,m,s⟩ := has
      obtain ⟨y,my,xy,tail,all,t,last⟩ := ih ok.2 ⟨v,m,sub v m s⟩
      exact ⟨y,my,List.mem_cons_of_mem _ xy,tail,fun a b => List.mem_cons_of_mem _ (all a b),t,
        fun z mz sz => last z mz (sub z (mem_of_mem_erase mz) sz)⟩

theorem flow_ok (n : ℕ) {cap m z : ℕ} {B : Piles} {S : Finset Ticket}
    (ok : flow n cap m B z = true) (sizes : SoundPiles B)
    (len : S.card = n) (dis : Apart S) (total : charge S = m)
    (lim : ∀ v ∈ S, v.2.1 ≤ cap) (sub : ∀ v ∈ S, v ∈ B v.2.1) : Shared S z := by
  induction n generalizing S B cap m z with
  | zero =>
    apply walk_ok 0 (xs := []) ok len dis
    simp [card_eq_zero.mp len]
  | succ n ih =>
    cases n with
    | zero =>
      obtain ⟨x,rfl⟩ := card_eq_one.mp len
      simp only [charge,sum_singleton] at total
      subst m
      rw [flow] at ok
      have nz := List.all_eq_true.mp ok _ (sub x (mem_singleton_self _))
      apply finish (mem_singleton_self x)
      simp only [erase_singleton]
      exact walk_ok 0 (xs := []) nz rfl (by simp [Apart]) (by simp)
    | succ n =>
      have pos : S.Nonempty := card_pos.mp (by omega)
      obtain ⟨a,ma,mx⟩ := S.exists_max_image (fun x => x.2.1) pos
      let j := a.2.1
      have high : m ≤ (n+2)*j := by
        have h : charge S ≤ ∑ _v ∈ S, j := sum_le_sum mx
        rw [sum_const,smul_eq_mul,len,total] at h
        exact h
      have low : j ≤ m := by
        unfold charge at total
        rw [← add_sum_erase S _ ma] at total
        unfold j
        omega
      have member : j ∈ maxima (n+2) cap m :=
        List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_succ_of_le (lim a ma)),
          decide_eq_true ⟨low,high⟩⟩
      rw [flow] at ok
      obtain ⟨x,h,hx,tail,all,t,rest⟩ := visitFirst8
        (List.all_eq_true.mp ok j member) (S := S) ⟨a,ma,sub a ma⟩
      have val := sizes j x hx
      apply finish h
      refine ih t ?_ ?_ (subapart dis x) ?_ ?_ ?_
      · intro i v hv
        unfold slide neighbors at hv
        have g := (List.mem_filter.mp hv).1
        by_cases eq : i = j
        · subst i
          exact sizes j v (all _ (by simpa using g))
        · exact sizes i v (by simpa only [eq,↓reduceIte] using g)
      · rw [card_erase_of_mem h,len]
        omega
      · unfold charge at *
        rw [← add_sum_erase S _ h] at total
        omega
      · exact fun _ e => mx _ (mem_of_mem_erase e)
      · intro v e
        unfold slide
        apply subnear dis h e
        have mem := sub v (mem_of_mem_erase e)
        split
        · rename_i eq
          rw [eq] at mem
          exact rest v e mem
        · exact mem
end Stripe3
end EFL13M33Three.QuadNine
