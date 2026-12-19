module
public import EFL13.M33Three.LeafFiveMenu
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Five
abbrev Duo := C × C
abbrev Goal := Duo → Duo → Duo → Duo → Prop
def fit (σ : C → C) (x : Duo) (U : Finset C) : Prop :=
  if x.1 = x.2 then U.card ≤ 2 else U ⊆ {σ x.1,σ x.2}

def Positioned (T : Goal) (z : C) (J : Line) (F : P → Finset C) :=
  ∃ (a b d e : P) (σ : C → C) (x y u v : Duo),
    four a b d e = J ∧ Function.Injective σ ∧ σ 0 = z ∧
    fit σ x (F a) ∧ fit σ y (F b) ∧ fit σ u (F d) ∧ fit σ v (F e) ∧ T x y u v

def State (T : Goal) (x y u v : Duo) : Prop :=
  ∀ (a b d e : P) (σ : C → C) (F : P → Finset C), Function.Injective σ →
    fit σ x (F a) → fit σ y (F b) → fit σ u (F d) → fit σ v (F e) →
    Positioned T (σ 0) (four a b d e) F

variable {T : Goal} {x y u v : Duo}

theorem start (h : T x y u v) : State T x y u v := by
  intro a b d e σ F g aa bb dd ee
  exact ⟨a,b,d,e,σ,x,y,u,v,rfl,g,rfl,aa,bb,dd,ee,h⟩

theorem State.l (h : State T x y u v) : State T y x u v := by
  intro a b d e σ F g aa bb dd ee
  exact (show four b a d e = four a b d e by simp [four,insert_comm]) ▸ h b a d e σ F g bb aa dd ee

theorem State.m (h : State T x y u v) : State T x u y v := by
  intro a b d e σ F g aa bb dd ee
  exact (show four a d b e = four a b d e by simp [four,insert_comm]) ▸ h a d b e σ F g aa dd bb ee

theorem State.r (h : State T x y u v) : State T x y v u := by
  intro a b d e σ F g aa bb dd ee
  exact (show four a b e d = four a b d e by simp [four,pair_comm]) ▸ h a b e d σ F g aa bb ee dd

def shift (f : C → C) (p : Duo) : Duo :=
  if f p.1 ≤ f p.2 then (f p.1,f p.2) else (f p.2,f p.1)
theorem shiftFit {σ f : C → C} (inj : Function.Injective f) {U : Finset C}
    (m : fit σ (shift f x) U) : fit (σ ∘ f) x U := by
  unfold shift at m
  split at m
  · simpa [fit,inj.eq_iff] using m
  · simpa [fit,inj.eq_iff,eq_comm (a:=x.2) (b:=x.1),pair_comm (σ (f x.2)) (σ (f x.1))] using m

theorem State.rename (h : State T x y u v) (f : C → C) (inj : Function.Injective f)
    (fix : f 0 = 0) : State T (shift f x) (shift f y) (shift f u) (shift f v) := by
  intro a b d e σ F g aa bb dd ee
  have k := h a b d e (σ ∘ f) F (g.comp inj) (shiftFit inj aa)
    (shiftFit inj bb) (shiftFit inj dd) (shiftFit inj ee)
  simpa only [Function.comp_apply,fix] using k
theorem extend
    (h01 : State T x y u (0,1))
    (h02 : State T x y u (0,2))
    (h03 : State T x y u (0,3))
    (h04 : State T x y u (0,4))
    (h05 : State T x y u (0,5))
    (h12 : State T x y u (1,2))
    (h13 : State T x y u (1,3))
    (h14 : State T x y u (1,4))
    (h15 : State T x y u (1,5))
    (h23 : State T x y u (2,3))
    (h24 : State T x y u (2,4))
    (h25 : State T x y u (2,5))
    (h34 : State T x y u (3,4))
    (h35 : State T x y u (3,5))
    (h45 : State T x y u (4,5))
    : State T x y u (0,0) := by
  intro a b d e σ F g aa bb dd ee
  have step (i j : C) (lt : i < j) : State T x y u (i,j) := by
    have pairs : ∀ i j : C, i < j → (i,j) = (0,1) ∨ (i,j) = (0,2) ∨ (i,j) = (0,3) ∨ (i,j) = (0,4) ∨ (i,j) = (0,5) ∨ (i,j) = (1,2) ∨ (i,j) = (1,3) ∨ (i,j) = (1,4) ∨ (i,j) = (1,5) ∨ (i,j) = (2,3) ∨ (i,j) = (2,4) ∨ (i,j) = (2,5) ∨ (i,j) = (3,4) ∨ (i,j) = (3,5) ∨ (i,j) = (4,5) := by decide
    rcases pairs i j lt with k|k|k|k|k|k|k|k|k|k|k|k|k|k|k <;> rw [k] <;> assumption
  have small : (F e).card ≤ 2 := by simpa [fit] using ee
  obtain ⟨U,sub,sz⟩ := exists_superset_card_eq small (by decide)
  obtain ⟨m,n,ne,rfl⟩ := card_eq_two.mp sz
  have onto := Finite.surjective_of_injective g
  obtain ⟨i,rfl⟩ := onto m
  obtain ⟨j,rfl⟩ := onto n
  rcases lt_or_gt_of_ne (ne_of_apply_ne σ ne) with ij|ji
  · exact step i j ij a b d e σ F g aa bb dd (by simpa [fit,ij.ne] using sub)
  exact step j i ji a b d e σ F g aa bb dd
    (by simpa [fit,ji.ne,pair_comm (σ j) (σ i)] using sub)

theorem position (h : State T (0,0) (0,0) (0,0) (0,0)) (z : C) (J : Line) (F : P → Finset C)
    (size : J.card = 4) (small : ∀ p ∈ J, (F p).card ≤ 2) : Positioned T z J F := by
  obtain ⟨a,b,d,e,_,_,_,_,_,_,rfl⟩ := card_eq_four.mp size
  have g (p) (hp : p ∈ four a b d e) : fit (Equiv.swap 0 z) (0,0) (F p) := by
    simpa [fit] using small p hp
  simpa only [Equiv.swap_apply_left,four] using h a b d e (Equiv.swap 0 z) F
    (Equiv.swap 0 z).injective (g a (by simp [four])) (g b (by simp [four]))
    (g d (by simp [four])) (g e (by simp [four]))
end Five
end EFL13M33Three.Outside.Regular.Leaf
