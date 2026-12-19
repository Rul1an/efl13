module
public import EFL13.M33Three.LeafDuoStar
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Duo
open EFLF3 EFL13M33Three.Outside.ShortPure Five
variable {x y z a b e p : P} {J U V : Line}

theorem lower (p : P) (J : Line) (m : ∀ i ∈ J, ({p,i} : Line) ∈ H) : J.card ≤ d H p := by
  let f := fun i : P => ({p,i} : Line)
  have inj : Function.Injective f := by
    intro u v eq
    unfold f at eq
    have a : u ∈ ({p,v} : Line) := eq ▸ (show u ∈ ({p,u} : Line) by simp)
    have b : v ∈ ({p,u} : Line) := eq.symm ▸ (show v ∈ ({p,v} : Line) by simp)
    simp only [mem_insert,mem_singleton] at a b
    grind
  have sub : J.image f ⊆ atPt H p := by
    intro U h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨m i hi,by simp [f]⟩
  have := card_le_card sub
  rw [card_image_of_injective _ inj] at this
  exact this

theorem limits (lin : Linear Q) (sub : block x y z a b e ⊆ pairs Q)
    (diff : distinct x y z a b e)
    (dx : degree Q x = 1) (dy : degree Q y = 1) (dz : degree Q z = 2)
    (da : degree Q a = 2) (db : degree Q b = 2) (de : degree Q e = 2)
    (rest : ∀ p ∉ ({x,y,z,a,b,e} : Line), 3 ≤ degree Q p) (p : P) :
    d (pairs Q \ block x y z a b e) p ≤ 7 ∧
    (d (pairs Q \ block x y z a b e) p = 7 → p = x ∨ p = y ∨ p = z) := by
  obtain ⟨xy,xz,xa,xb,xe,yz,ya,yb,ye,za,zb,ze,ab,ae,be⟩ := diff
  by_cases out : p ∉ ({x,y,z,a,b,e} : Line)
  · have := rest p out
    have := decrease lin sub p (by omega)
    omega
  simp only [not_not,mem_insert,mem_singleton] at out
  rcases out with rfl|rfl|rfl|rfl|rfl|rfl
  · have l := lower (H:=block p y z a b e) p ({a,b,e} : Line) (by
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl|rfl <;> simp [block])
    have s : ({a,b,e} : Line).card = 3 := by simp [ab,ae,be]
    have := decrease lin sub p (by omega)
    exact ⟨by omega,by simp⟩
  · have l := lower (H:=block x p z a b e) p ({a,b,e} : Line) (by
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl|rfl <;> simp [block])
    have s : ({a,b,e} : Line).card = 3 := by simp [ab,ae,be]
    have := decrease lin sub p (by omega)
    exact ⟨by omega,by simp⟩
  · have l := lower (H:=block x y p a b e) p ({a} : Line) (by
      intro i hi
      simp only [mem_singleton] at hi
      subst i; simp [block])
    have s : ({a} : Line).card = 1 := by simp
    have := decrease lin sub p (by omega)
    exact ⟨by omega,by simp⟩
  · have l := lower (H:=block x y z p b e) p ({x,y} : Line) (by
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rw [pair_comm p i]
      rcases hi with rfl|rfl <;> simp [block])
    have s : ({x,y} : Line).card = 2 := by simp [xy]
    have := decrease lin sub p (by omega)
    omega
  · have l := lower (H:=block x y z a p e) p ({x,y} : Line) (by
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rw [pair_comm p i]
      rcases hi with rfl|rfl <;> simp [block])
    have s : ({x,y} : Line).card = 2 := by simp [xy]
    have := decrease lin sub p (by omega)
    omega
  · have l := lower (H:=block x y z a b p) p ({x,y} : Line) (by
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rw [pair_comm p i]
      rcases hi with rfl|rfl <;> simp [block])
    have s : ({x,y} : Line).card = 2 := by simp [xy]
    have := decrease lin sub p (by omega)
    omega

end Duo
end EFL13M33Three.Outside.Regular.Leaf
