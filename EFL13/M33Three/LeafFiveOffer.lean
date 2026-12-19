module
public import EFL13.M33Three.LeafFiveCheck
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Five

abbrev Rel5 := I → I → Prop
def Twice (G : Rel5) (i : I) := ∃ j k, j ≠ k ∧ G i j ∧ G i k
def Spare (G : Rel5) (i : I) :=
  if i = 0 then ∀ j, j ≠ 0 → G 0 j else Twice G i
def Keep (G : Rel5) (i j : I) := G i j → Spare G i ∧ Spare G j

def Offered (G : Rel5) :=
    ((Keep G 1 2 ∧ Keep G 3 4) ∨ (Keep G 1 3 ∧ Keep G 2 4) ∨ (Keep G 1 4 ∧ Keep G 2 3)) ∧
    ((Keep G 0 1 ∧ Keep G 2 3) ∨ (Keep G 0 1 ∧ Keep G 2 4) ∨
      (Keep G 0 2 ∧ Keep G 1 3) ∨ (Keep G 0 3 ∧ Keep G 1 4) ∨ (Keep G 0 4 ∧ Keep G 1 2))

variable {G : Rel5}
theorem offer (symm : ∀ i j, G i j → G j i) (irr : ∀ i, ¬ G i i)
    (two : Twice G 0) (tail : ∃ i j, i ≠ 0 ∧ j ≠ 0 ∧ G i j) : Offered G := by
  have split : ∀ i : I, i ≠ 0 → i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
  have leaf : (G 0 1 ∧ (G 0 2 ∨ G 0 3 ∨ G 0 4)) ∨ (G 0 2 ∧ (G 0 3 ∨ G 0 4)) ∨ (G 0 3 ∧ G 0 4) := by
    obtain ⟨i,j,ne,a,b⟩ := two
    have := split i (by rintro rfl; exact irr 0 a)
    have := split j (by rintro rfl; exact irr 0 b)
    grind
  have other : G 1 2 ∨ G 1 3 ∨ G 1 4 ∨ G 2 3 ∨ G 2 4 ∨ G 3 4 := by
    obtain ⟨i,j,a,b,m⟩ := tail
    have := split i a
    have := split j b
    have := symm _ _ m
    have := irr i
    grind
  have complete (m : G 0 1 ∧ G 0 2 ∧ G 0 3 ∧ G 0 4) : Spare G 0 := by
    rw [Spare,ite_eq_left rfl]
    intro i ne
    have := split i ne
    grind
  have another {i j : I} (ne : i ≠ 0) (e : G i j) (extra : ∃ k, k ≠ j ∧ G i k) : Spare G i := by
    rw [Spare,ite_eq_right ne]
    obtain ⟨k,d,b⟩ := extra
    exact ⟨k,j,d,b,e⟩
  have a01 (h : G 0 1 → (G 0 2 ∧ G 0 3 ∧ G 0 4) ∧ (G 1 2 ∨ G 1 3 ∨ G 1 4)) : Keep G 0 1 := by
    intro m
    obtain ⟨x,y⟩ := h m
    constructor
    · apply complete
      grind
    · apply another (by decide) (symm _ _ m)
      rcases y with l|l|l
      · exact ⟨2,by decide,l⟩
      · exact ⟨3,by decide,l⟩
      · exact ⟨4,by decide,l⟩
  have a02 (h : G 0 2 → (G 0 1 ∧ G 0 3 ∧ G 0 4) ∧ (G 1 2 ∨ G 2 3 ∨ G 2 4)) : Keep G 0 2 := by
    intro m
    obtain ⟨x,y⟩ := h m
    constructor
    · apply complete
      grind
    · apply another (by decide) (symm _ _ m)
      rcases y with l|l|l
      · exact ⟨1,by decide,symm _ _ l⟩
      · exact ⟨3,by decide,l⟩
      · exact ⟨4,by decide,l⟩
  have a03 (h : G 0 3 → (G 0 1 ∧ G 0 2 ∧ G 0 4) ∧ (G 1 3 ∨ G 2 3 ∨ G 3 4)) : Keep G 0 3 := by
    intro m
    obtain ⟨x,y⟩ := h m
    constructor
    · apply complete
      grind
    · apply another (by decide) (symm _ _ m)
      rcases y with l|l|l
      · exact ⟨1,by decide,symm _ _ l⟩
      · exact ⟨2,by decide,symm _ _ l⟩
      · exact ⟨4,by decide,l⟩
  have a04 (h : G 0 4 → (G 0 1 ∧ G 0 2 ∧ G 0 3) ∧ (G 1 4 ∨ G 2 4 ∨ G 3 4)) : Keep G 0 4 := by
    intro m
    obtain ⟨x,y⟩ := h m
    constructor
    · apply complete
      grind
    · apply another (by decide) (symm _ _ m)
      rcases y with l|l|l
      · exact ⟨1,by decide,symm _ _ l⟩
      · exact ⟨2,by decide,symm _ _ l⟩
      · exact ⟨3,by decide,symm _ _ l⟩
  have a12 (h : G 1 2 → (G 0 1 ∨ G 1 3 ∨ G 1 4) ∧ (G 0 2 ∨ G 2 3 ∨ G 2 4)) : Keep G 1 2 := by
    intro m
    obtain ⟨x,y⟩ := h m
    constructor
    · apply another (by decide) m
      rcases x with l|l|l
      · exact ⟨0,by decide,symm _ _ l⟩
      · exact ⟨3,by decide,l⟩
      · exact ⟨4,by decide,l⟩
    · apply another (by decide) (symm _ _ m)
      rcases y with l|l|l
      · exact ⟨0,by decide,symm _ _ l⟩
      · exact ⟨3,by decide,l⟩
      · exact ⟨4,by decide,l⟩
  have a13 (h : G 1 3 → (G 0 1 ∨ G 1 2 ∨ G 1 4) ∧ (G 0 3 ∨ G 2 3 ∨ G 3 4)) : Keep G 1 3 := by
    intro m
    obtain ⟨x,y⟩ := h m
    constructor
    · apply another (by decide) m
      rcases x with l|l|l
      · exact ⟨0,by decide,symm _ _ l⟩
      · exact ⟨2,by decide,l⟩
      · exact ⟨4,by decide,l⟩
    · apply another (by decide) (symm _ _ m)
      rcases y with l|l|l
      · exact ⟨0,by decide,symm _ _ l⟩
      · exact ⟨2,by decide,symm _ _ l⟩
      · exact ⟨4,by decide,l⟩
  have a14 (h : G 1 4 → (G 0 1 ∨ G 1 2 ∨ G 1 3) ∧ (G 0 4 ∨ G 2 4 ∨ G 3 4)) : Keep G 1 4 := by
    intro m
    obtain ⟨x,y⟩ := h m
    constructor
    · apply another (by decide) m
      rcases x with l|l|l
      · exact ⟨0,by decide,symm _ _ l⟩
      · exact ⟨2,by decide,l⟩
      · exact ⟨3,by decide,l⟩
    · apply another (by decide) (symm _ _ m)
      rcases y with l|l|l
      · exact ⟨0,by decide,symm _ _ l⟩
      · exact ⟨2,by decide,symm _ _ l⟩
      · exact ⟨3,by decide,symm _ _ l⟩
  have a23 (h : G 2 3 → (G 0 2 ∨ G 1 2 ∨ G 2 4) ∧ (G 0 3 ∨ G 1 3 ∨ G 3 4)) : Keep G 2 3 := by
    intro m
    obtain ⟨x,y⟩ := h m
    constructor
    · apply another (by decide) m
      rcases x with l|l|l
      · exact ⟨0,by decide,symm _ _ l⟩
      · exact ⟨1,by decide,symm _ _ l⟩
      · exact ⟨4,by decide,l⟩
    · apply another (by decide) (symm _ _ m)
      rcases y with l|l|l
      · exact ⟨0,by decide,symm _ _ l⟩
      · exact ⟨1,by decide,symm _ _ l⟩
      · exact ⟨4,by decide,l⟩
  have a24 (h : G 2 4 → (G 0 2 ∨ G 1 2 ∨ G 2 3) ∧ (G 0 4 ∨ G 1 4 ∨ G 3 4)) : Keep G 2 4 := by
    intro m
    obtain ⟨x,y⟩ := h m
    constructor
    · apply another (by decide) m
      rcases x with l|l|l
      · exact ⟨0,by decide,symm _ _ l⟩
      · exact ⟨1,by decide,symm _ _ l⟩
      · exact ⟨3,by decide,l⟩
    · apply another (by decide) (symm _ _ m)
      rcases y with l|l|l
      · exact ⟨0,by decide,symm _ _ l⟩
      · exact ⟨1,by decide,symm _ _ l⟩
      · exact ⟨3,by decide,symm _ _ l⟩
  have a34 (h : G 3 4 → (G 0 3 ∨ G 1 3 ∨ G 2 3) ∧ (G 0 4 ∨ G 1 4 ∨ G 2 4)) : Keep G 3 4 := by
    intro m
    obtain ⟨x,y⟩ := h m
    constructor
    · apply another (by decide) m
      rcases x with l|l|l
      · exact ⟨0,by decide,symm _ _ l⟩
      · exact ⟨1,by decide,symm _ _ l⟩
      · exact ⟨2,by decide,symm _ _ l⟩
    · apply another (by decide) (symm _ _ m)
      rcases y with l|l|l
      · exact ⟨0,by decide,symm _ _ l⟩
      · exact ⟨1,by decide,symm _ _ l⟩
      · exact ⟨2,by decide,symm _ _ l⟩
  have z := fiveChoices (G 0 1) (G 0 2) (G 0 3) (G 0 4) (G 1 2) (G 1 3) (G 1 4) (G 2 3) (G 2 4) (G 3 4) leaf other
  obtain ⟨A,B⟩ := z
  constructor
  · rcases A with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
    · exact .inl ⟨a12 a,a34 b⟩
    · exact .inr (.inl ⟨a13 a,a24 b⟩)
    · exact .inr (.inr ⟨a14 a,a23 b⟩)
  rcases B with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  · exact .inl ⟨a01 a,a23 b⟩
  · exact .inr (.inl ⟨a01 a,a24 b⟩)
  · exact .inr (.inr (.inl ⟨a02 a,a13 b⟩))
  · exact .inr (.inr (.inr (.inl ⟨a03 a,a14 b⟩)))
  · exact .inr (.inr (.inr (.inr ⟨a04 a,a12 b⟩)))
end Five
end EFL13M33Three.Outside.Regular.Leaf
