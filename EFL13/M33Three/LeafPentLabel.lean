module
public import EFL13.M33Three.LeafPentNormal
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Pent
open EFLF3 EFL13M33Three.Outside.ShortPure Sharp DoubleStar
namespace Round
variable {a b : P → P} {O : Line} {t i j : ℕ} {u : ℕ → P}

def label (w : List ℕ) (i : ℕ) := w[i]?.getD 99
def ink (d : P → ℕ) (p q : P) := (d p + d q) % 11

theorem inkSymm (d : P → ℕ) (p q : P) : ink d p q = ink d q p := by
  simp only [ink,Nat.add_comm]

variable {w : List ℕ} {E : Edges} {d : P → ℕ}

theorem labelGet (m : i < w.length) : label w i = w[i] := by simp [label,m]

theorem edge.witness (e : edge E i j) (w : List ℕ) :
    ∃ r ∈ E, (r = (i,j) ∨ r = (j,i)) ∧
      (label w r.1 + label w r.2)%11 = (label w i + label w j)%11 := by
  rcases e with x|x
  · exact ⟨_,x,.inl rfl,rfl⟩
  exact ⟨_,x,.inr rfl,by simp [Nat.add_comm]⟩

theorem edge.mem (e : edge E i j) (w : List ℕ) :
    (label w i + label w j)%11 ∈ colours w E := by
  obtain ⟨r,m,_,v⟩ := e.witness w
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨r,m,v⟩)

theorem edge.rigid {k l : ℕ} (e : edge E i j) (f : edge E k l)
    (nd : (palette w E).Nodup)
    (eq : (label w i + label w j)%11 = (label w k + label w l)%11) :
    k = i ∨ k = j := by
  obtain ⟨r,m,h,v⟩ := e.witness w
  obtain ⟨s,n,p,q⟩ := f.witness w
  have t : r = s := List.inj_on_of_nodup_map nd m n (v.trans (eq.trans q.symm))
  grind

structure Rainbow (O : Line) (a : P → P) (d : P → ℕ) (M : Finset ℕ) : Prop where
  use : ∀ p ∈ O, ink d p (a p) ∈ M
  sep : ∀ p ∈ O, ∀ q ∈ O, ink d p (a p) = ink d q (a q) → q = p ∨ q = a p

theorem rainbow (i : Set.InjOn d ↑O) (ac : ∀ p ∈ O, a p ∈ O)
    (sub : ∀ p ∈ O, edge E (d p) (d (a p))) (nd : (palette w E).Nodup) :
    Rainbow O a (label w ∘ d) (colours w E) := by
  refine ⟨fun p m => (sub p m).mem w,?_⟩
  intro p m q n e
  exact ((sub p m).rigid (sub q n) nd e).imp (i n m) (i n (ac p m))

structure Numbered (O : Line) (a b : P → P) (d : P → ℕ) (M N : Finset ℕ) : Prop where
  small : ∀ p ∈ O, d p < 11
  inj : Set.InjOn d ↑O
  first : Rainbow O a d M
  secondRow : Rainbow O b d N
  overlap : ∀ z ∈ O, a z = z → b z = z → (still O b).card = 3 → (M ∩ N).card ≤ 4

theorem Board.number (g : Board O a b) (size : O.card = 11)
    (one : (still O a).card = 1) (nb : (still O b).card = 1 ∨ (still O b).card = 3) :
    ∃ d M N, Numbered O a b d M N := by
  obtain ⟨r,s,k,l,h,szero,v,i,p⟩ := g.normal size one nb
  obtain ⟨w,len,all,nd,ok1,ok2,cap⟩ := rows r s k l h
  have lt (x) (m : x ∈ O) : v x < w.length := by rw [len]; exact (p x m).2.1
  refine ⟨label w ∘ v,_,_,?_,?_,rainbow i g.ac (fun x m => (p x m).2.2.1) ok1,
    rainbow i g.bc (fun x m => (p x m).2.2.2) ok2,?_⟩
  · intro x m
    rw [Function.comp_apply,labelGet (lt x m)]
    apply mem_range.mp
    rw [← all]
    exact List.mem_toFinset.mpr (List.getElem_mem _)
  · intro x m y n e
    rw [Function.comp_apply,Function.comp_apply,labelGet (lt x m),labelGet (lt y n)] at e
    exact i m n (nd.getElem_inj_iff.mp e)
  intro z m ae be cb
  obtain ⟨_,_,j,q⟩ := p z m
  rw [ae] at j
  rw [be] at q
  exact cap (shared h j q) (by omega)

end Round
end Pent
end EFL13M33Three.Outside.Regular.Leaf
