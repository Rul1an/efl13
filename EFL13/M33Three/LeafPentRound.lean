module
public import EFL13.M33Three.LeafPentCut
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Pent
open EFLF3 EFL13M33Three.Outside.ShortPure Sharp DoubleStar
variable {x y z p : P} {U V W T D F : Line} {B S : Family} {f : Line → Line}

namespace Round

abbrev Edges := List (ℕ × ℕ)

def chain (offset n : ℕ) : Edges :=
  (List.range n).map fun i => (offset + 2*i,offset + 2*i+1)

def loopB (u k : ℕ) : Edges :=
  if k = 0 then [] else (u+2*k-1,u) :: chain (u+1) (k-1)

def rowA (r s k l : ℕ) : Edges :=
  (2*r,2*r) :: (chain 0 r ++ chain (2*r+1) (s+k+l))

def rowB (r s k l : ℕ) : Edges :=
  let u := 2*r+1
  let v := u+2*s
  let odd := if s = 0 then [] else (u,u) :: (v-1,v-1) :: chain (u+1) (s-1)
  (0,0) :: (chain 1 r ++ odd ++ loopB v k ++ loopB (v+2*k) l)

def palette (w : List ℕ) (E : Edges) : List ℕ :=
  E.map fun e => (w[e.1]?.getD 99 + w[e.2]?.getD 99) % 11

def valid (r s k l : ℕ) (w : List ℕ) : Bool :=
  let a := palette w (rowA r s k l)
  let b := palette w (rowB r s k l)
  w.length == 11 && w.all (· < 11) && decide w.Nodup &&
    decide a.Nodup && decide b.Nodup &&
    (r != 0 || s == 0 || (a.filter fun c => b.contains c).length ≤ 4)

def Shape (r s k l : ℕ) : Prop :=
  r+s+k+l = 5 ∧ (k = 0 ∨ 2 ≤ k) ∧ (l = 0 ∨ (2 ≤ k ∧ k ≤ l))

theorem label0 : ∃ w, valid 4 1 0 0 w := ⟨[6,7,10,5,4,1,9,0,3,8,2],by decide⟩
theorem label1 : ∃ w, valid 2 1 2 0 w := ⟨[1,5,10,3,7,8,4,9,0,6,2],by decide⟩
theorem label2 : ∃ w, valid 1 1 3 0 w := ⟨[7,4,9,3,5,2,0,1,8,10,6],by decide⟩
theorem label3 : ∃ w, valid 0 1 2 2 w := ⟨[9,4,1,0,3,6,5,7,8,2,10],by decide⟩
theorem label4 : ∃ w, valid 0 1 4 0 w := ⟨[6,7,9,8,2,4,0,5,3,10,1],by decide⟩
theorem label5 : ∃ w, valid 3 2 0 0 w := ⟨[7,4,6,2,10,3,8,1,5,0,9],by decide⟩
theorem label6 : ∃ w, valid 1 2 2 0 w := ⟨[3,9,5,10,1,4,2,6,8,0,7],by decide⟩
theorem label7 : ∃ w, valid 0 2 3 0 w := ⟨[1,5,0,8,7,4,2,9,10,6,3],by decide⟩
theorem label8 : ∃ w, valid 2 3 0 0 w := ⟨[5,1,3,8,10,7,9,0,4,2,6],by decide⟩
theorem label9 : ∃ w, valid 0 3 2 0 w := ⟨[1,5,0,8,7,4,2,3,6,10,9],by decide⟩
theorem label10 : ∃ w, valid 1 4 0 0 w := ⟨[9,0,3,8,2,6,7,10,5,4,1],by decide⟩
theorem label11 : ∃ w, valid 0 5 0 0 w := ⟨[3,7,9,6,8,0,4,5,2,10,1],by decide⟩
theorem label12 : ∃ w, valid 5 0 0 0 w := ⟨[8,2,6,7,10,5,4,1,9,0,3],by decide⟩
theorem label13 : ∃ w, valid 3 0 2 0 w := ⟨[5,0,8,7,4,2,1,3,6,10,9],by decide⟩
theorem label14 : ∃ w, valid 2 0 3 0 w := ⟨[8,9,3,7,10,5,6,1,2,0,4],by decide⟩
theorem label15 : ∃ w, valid 1 0 2 2 w := ⟨[10,1,5,4,2,9,3,6,8,0,7],by decide⟩
theorem label16 : ∃ w, valid 1 0 4 0 w := ⟨[10,6,9,5,7,3,1,2,4,8,0],by decide⟩
theorem label17 : ∃ w, valid 0 0 2 3 w := ⟨[2,1,4,7,6,5,3,10,8,0,9],by decide⟩
theorem label18 : ∃ w, valid 0 0 5 0 w := ⟨[9,10,6,0,8,4,2,1,3,7,5],by decide⟩

theorem labels (r s k l : ℕ) (h : Shape r s k l) : ∃ w, valid r s k l w := by
  unfold Shape at h
  have pairs : (k = 0 ∧ l = 0) ∨
      (k = 2 ∧ l = 0) ∨
      (k = 3 ∧ l = 0) ∨
      (k = 2 ∧ l = 2) ∨
      (k = 4 ∧ l = 0) ∨
      (k = 2 ∧ l = 3) ∨
      (k = 5 ∧ l = 0) := by omega
  rcases pairs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have values : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 0 := by omega
    rcases values with rfl|rfl|rfl|rfl|rfl|rfl
    · have eq : r = 4 := by omega
      subst r
      exact label0
    · have eq : r = 3 := by omega
      subst r
      exact label5
    · have eq : r = 2 := by omega
      subst r
      exact label8
    · have eq : r = 1 := by omega
      subst r
      exact label10
    · have eq : r = 0 := by omega
      subst r
      exact label11
    · have eq : r = 5 := by omega
      subst r
      exact label12
  · have values : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 0 := by omega
    rcases values with rfl|rfl|rfl|rfl
    · have eq : r = 2 := by omega
      subst r
      exact label1
    · have eq : r = 1 := by omega
      subst r
      exact label6
    · have eq : r = 0 := by omega
      subst r
      exact label9
    · have eq : r = 3 := by omega
      subst r
      exact label13
  · have values : s = 1 ∨ s = 2 ∨ s = 0 := by omega
    rcases values with rfl|rfl|rfl
    · have eq : r = 1 := by omega
      subst r
      exact label2
    · have eq : r = 0 := by omega
      subst r
      exact label7
    · have eq : r = 2 := by omega
      subst r
      exact label14
  · have values : s = 1 ∨ s = 0 := by omega
    rcases values with rfl|rfl
    · have eq : r = 0 := by omega
      subst r
      exact label3
    · have eq : r = 1 := by omega
      subst r
      exact label15
  · have values : s = 1 ∨ s = 0 := by omega
    rcases values with rfl|rfl
    · have eq : r = 0 := by omega
      subst r
      exact label4
    · have eq : r = 1 := by omega
      subst r
      exact label16
  · have values : s = 0 := by omega
    rcases values with rfl
    · have eq : r = 0 := by omega
      subst r
      exact label17
  · have values : s = 0 := by omega
    rcases values with rfl
    · have eq : r = 0 := by omega
      subst r
      exact label18

end Round
end Pent
end EFL13M33Three.Outside.Regular.Leaf
