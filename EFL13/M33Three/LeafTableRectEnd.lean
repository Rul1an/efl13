module
public import EFL13.M33Three.LeafTableFunds
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Table
open EFLF3 EFL13M33Three.Outside.ShortPure Five
variable {ι : Type} [Fintype ι] {v : ι → P}
variable {B : ι → ι → Option C} {W F : ι → Finset C} {T : Finset C}
variable {G : ι → ι → Prop} {p q : P} {U V : Line} {a b : ι}

theorem rowPair {F : I4 → Finset C} {G : I4 → I4 → Prop}
    (h : Local G F) (x : F 0 = ∅) (y : (F 1).card ≤ 1) (u : (F 2).card = 2)
    (w : (F 3).card = 2) : Works G F pale := by
  classical
  obtain ⟨B,r⟩ := chooseRect F x y u.le w.le
  let S := fun p q => if G p q then B p q else none
  let A : Finset I4 := {0,1}
  have full (p) (n : 0 ≠ p) : G 0 p := by
    by_contra no
    obtain ⟨i,m,_⟩ := h.share 0 p n no
    simp [x] at m
  have keep (p q) (e : S p q ≠ none) : G p q := by
    by_contra no
    simp [S,no] at e
  have was (p q i) (e : S p q = some i) : B p q = some i := by
    have := keep p q (by simp [e])
    simpa [S,this] using e
  have ne (p q) (g : G p q) : p ≠ q := by rintro rfl; exact h.irr _ g
  have done (p) (m : p ∈ A) (q) (g : G p q) : S p q ≠ none := by
    have d : must p q := ⟨ne p q g,by simp [A] at m; grind⟩
    simpa [S,g] using (r.mask p q).mpr d
  refine fewRows (B:=S) A (by decide) ?_ keep (fun p q i e => r.free _ _ _ (was p q i e))
    (fun p q d i j k => r.proper p q d i (was p q i j) (was p d i k)) ?_ done ?_ ?_
  · intro p q
    have rev : G p q ↔ G q p := ⟨h.rev _ _,h.rev _ _⟩
    simp only [S,rev,r.symm p q]
  · intro p q d g j k l
    have n (a b) (ab : G a b) (e : S a b = none) : ¬ must a b := by
      intro f
      exact (r.mask a b).mpr f (by simpa [S,ab] using e)
    exact gridGap p q d (ne p q g) (ne p d j) (n p q g k) (n p d j l)
  · intro p m z
    obtain ⟨q,d,i,n,e⟩ := r.dark p (by simpa [A] using m)
    have g : G p q := by
      by_contra no
      obtain ⟨j,l,_⟩ := h.share p q d.1 no
      simp [card_eq_zero.mp z] at l
    exact ⟨q,i,n,by simp [S,g,e]⟩
  intro p out
  have size : (F p).card = 2 := by
    rcases index4 p with rfl|rfl|rfl|rfl <;> simp [A] at out
    · exact u
    · exact w
  have n : 0 ≠ p := by rintro rfl; simp [A] at out
  have g := h.rev _ _ (full p n)
  have pay : 0 ∈ assigned S p := mem_filter.mpr ⟨mem_univ _,by
    simp only [S,ite_eq_left g]
    exact (r.mask p 0).mpr ⟨n.symm,.inr (.inr (.inl rfl))⟩⟩
  have := card_pos.mpr ⟨0,pay⟩
  omega

theorem allow0122 : Allows (quad 0 1 2 2) := by
  intro G F h size
  exact rowPair h (card_eq_zero.mp (size 0)) (size 1).le (size 2) (size 3)

end Table
end EFL13M33Three.Outside.Regular.Leaf
