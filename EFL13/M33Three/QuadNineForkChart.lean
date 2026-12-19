module
public import EFL13.M33Three.QuadNineForkHall
public import EFL13.M33Three.QuadNineFourteenSplit
@[expose] public section
namespace EFL13M33Three.QuadNine.Fork
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {F : Finset Line} {L : Line} {x y : Point} {i j : Fin 4} {e f M : Line}

structure Setup (F : Finset Line) (L : Line) where
  S : Quad F L
  P : Order4 F L
  lengths : SmallEnd P
  three : (outer F L).card = 3
  p : Lab
  u : Shade
  lab : Set.InjOn p (↑(outside L) : Set Point)
  rain : ∀ i, Rainbow p u (P.R i)
  H : Line → Fin 4
  pin : Set.InjOn H (↑(outer F L) : Set Line)

namespace Setup
theorem make (S : Quad F L) (P : Order4 F L) (l : SmallEnd P) (t : (outer F L).card = 3) :
    Nonempty (Setup F L) := by
  classical
  obtain ⟨p,u,ok⟩ := (nineBank S.nine).reduce S.nine P.R (P.edge S)
    (P.apart S (by decide)) (P.apart S (by decide))
  let g : ↥(outer F L) ≃ Fin 3 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,t])
  let H (e : Line) : Fin 4 := if h : e ∈ outer F L then (g ⟨e,h⟩).castSucc else 3
  refine ⟨⟨S,P,l,t,p,u,ok.lab,ok.rain,H,?_⟩⟩
  intro e he f hf eq
  have a : e ∈ outer F L := he
  have b : f ∈ outer F L := hf
  simp only [H,dite_eq_left a,dite_eq_left b,Fin.castSucc_inj] at eq
  exact congrArg Subtype.val (g.injective eq)

variable (B : Setup F L)
def anchor (i : Fin 4) := (B.P.anchor i).val
def gap (i : Fin 4) := outside L \ support (B.P.R i)
def base := combined F L B.p B.u B.H
def opts (x : Point) (i : Fin 4) :=
  univ \ (cols F L B.base (B.anchor i) ∪ cols F L B.base x)
def tag (x y : Point) : Shade := B.p y - B.p x
def scale (x : Point) (b : Shade) : Shade := (b - B.p x) + (b - B.p x)
def edge (x : Point) (e : Line) := e.image (B.tag x)
def grid (x : Point) (i : Fin 4) := (B.P.R i).image (B.edge x)
theorem gapCard (i : Fin 4) : (B.gap i).card = if i = 3 then 5 else 1 := by
  have g := B.P.edge B.S i
  rw [gap,card_sdiff_of_subset g.subset,B.S.nine,g.card,B.lengths]
  split <;> decide

theorem tagInj (x : Point) : Set.InjOn (B.tag x) (↑(outside L) : Set Point) := by
  intro i hi j hj h
  exact B.lab hi hj (sub_left_inj.mp h)
theorem tagZero (x : Point) : B.tag x x = 0 := sub_self _
theorem scaleInj (x : Point) : Function.Injective (B.scale x) := by
  have dbl : ∀ a b : Shade, a+a=b+b → a=b := by decide +kernel
  intro a b eq
  exact sub_left_inj.mp (dbl _ _ eq)
theorem scaleBoth (x y : Point) (h : x ≠ y) :
    B.scale x (middle B.p {x,y}) = B.tag x y := by
  have t : ∀ a b c : Shade, c.val = (5*(a.val+b.val))%9 → (c-a)+(c-a) = b-a := by decide +kernel
  exact t _ _ _ (middle_pair B.p h)
theorem edgeTwo (x : Point) (sub : e ⊆ outside L) (two : e.card = 2) :
    (B.edge x e).card = 2 :=
  (card_image_of_injOn (fun _ m _ n => B.tagInj x (sub m) (sub n))).trans two
theorem edgeInk (x : Point) (sub : e ⊆ outside L) (two : e.card = 2) :
    ink (B.edge x e) = B.scale x (middle B.p e) := by
  obtain ⟨r,s,ne,rfl⟩ := card_eq_two.mp two
  have diff : B.tag x r ≠ B.tag x s := fun eq => ne (B.tagInj x (sub (by simp)) (sub (by simp)) eq)
  rw [edge,image_insert,image_singleton,pairInk diff]
  have t : ∀ a b c : Shade, c.val = (5*(a.val+b.val))%9 → a+b = c+c := by decide +kernel
  unfold tag scale
  rw [sub_add_sub_comm,sub_add_sub_comm,t _ _ _ (middle_pair B.p ne)]
theorem edgeInj (x : Point) (s : e ⊆ outside L) (t : f ⊆ outside L)
    (h : B.edge x e = B.edge x f) : e = f := by
  have aux {a b : Line} (p : a ⊆ outside L) (q : b ⊆ outside L)
      (g : B.edge x a = B.edge x b) : a ⊆ b := by
    intro w m
    obtain ⟨v,n,eq⟩ := mem_image.mp (show B.tag x w ∈ B.edge x b from g ▸ mem_image_of_mem _ m)
    exact B.tagInj x (q n) (p m) eq ▸ n
  exact Subset.antisymm (aux s t h) (aux t s h.symm)
end Setup
end EFL13M33Three.QuadNine.Fork
