module
public import EFL13.M33Three.LeafTableGridCount
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Table
open EFLF3 EFL13M33Three.Outside.ShortPure Five
variable {ι : Type} [Fintype ι] {v : ι → P}
variable {B : ι → ι → Option C} {W F : ι → Finset C} {T : Finset C}
variable {G : ι → ι → Prop} {p q : P} {U V : Line} {a b : ι}

theorem allow0022 : Allows (quad 0 0 2 2) := by
  intro G F h size
  have x := card_eq_zero.mp (show (F 0).card = 0 from size 0)
  have y := card_eq_zero.mp (show (F 1).card = 0 from size 1)
  have u : (F 2).card = 2 := size 2
  have w : (F 3).card = 2 := size 3
  obtain ⟨a,ma,b,mb,e,me,f,mf,ab,ef,ae,bf,ua,ub,we,wf⟩ := grid _ _ u.le w.le
  have a4 := not4 ma
  have b4 := not4 mb
  have e4 := not4 me
  have f4 := not4 mf
  have mustG (p q) (m : must p q) : G p q := by
    by_contra n
    obtain ⟨i,r,s⟩ := h.share p q m.1 n
    rcases m.2 with rfl|rfl|rfl|rfl
    · simp [x] at r
    · simp [y] at r
    · simp [x] at s
    · simp [y] at s
  have gap (p q) (n : gridB a b e f p q = none) : ¬ must p q :=
    fun m => (gridMask a b e f p q).mpr m n
  refine ⟨gridB a b e f,gridW a b e f,gridSymm _ _ _ _,
    fun p q m => mustG p q ((gridMask _ _ _ _ p q).mp m),?_,
    gridProper _ _ _ _ ab ef ae bf a4 b4 e4 f4,?_,?_,?_,?_,gridTwice _ _ _ _⟩
  · intro p q i m
    rcases index4 p with rfl|rfl|rfl|rfl <;> rcases index4 q with rfl|rfl|rfl|rfl <;>
      simp [gridB,quad] at m
    all_goals subst i
    all_goals simp [gridW,quad,x,y,ua,ub,we,wf,pale]
  · intro p
    rw [size]
    exact gridPay ma mb me mf ae bf p
  · intro p q r g j k l
    exact gridGap p q r (fun eq => h.irr _ (eq ▸ g)) (fun eq => h.irr _ (eq ▸ j))
      (gap _ _ k) (gap _ _ l)
  · intro p q g n
    have ne : p ≠ q := by rintro rfl; exact h.irr _ g
    have a0 : p ≠ 0 := fun eq => gap p q n ⟨ne,.inl eq⟩
    have a1 : p ≠ 1 := fun eq => gap p q n ⟨ne,.inr (.inl eq)⟩
    simp [gridW,quad,a0,a1]
  · intro p i m
    rcases index4 p with rfl|rfl|rfl|rfl <;> simp [gridW,quad] at m
    · exact ⟨m.2.2,by simp [x]⟩
    · exact ⟨m.2.2,by simp [y]⟩

end Table
end EFL13M33Three.Outside.Regular.Leaf
