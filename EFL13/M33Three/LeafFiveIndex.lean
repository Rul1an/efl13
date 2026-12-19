module
public import EFL13.M33Three.LeafFiveChoice
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Five
variable {p a b d e : P} {J : Line} {F : P → Finset C} {σ : C → C} {x y u v : Duo}

theorem indices : ∀ i : I, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide

structure Labels (p : P) (J : Line) (f : I → P) : Prop where
  inj : Function.Injective f
  leaf : f 0 = p
  reach : ∀ z, z ∈ insert p J ↔ ∃ i, f i = z

theorem labels (ext : p ∉ J) (size : J.card = 4) (q : four a b d e = J) :
    Labels p J (tab p a b d e) := by
  let f := tab p a b d e
  have reach (z : P) : z ∈ insert p J ↔ ∃ i, f i = z := by
    rw [← q]
    simp only [four,mem_insert,mem_singleton]
    constructor
    · rintro (rfl|rfl|rfl|rfl|rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
      · exact ⟨3,rfl⟩
      · exact ⟨4,rfl⟩
    rintro ⟨i,rfl⟩
    rcases indices i with rfl|rfl|rfl|rfl|rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr (.inl rfl)))
    · exact .inr (.inr (.inr (.inr rfl)))
  have eq : univ.image f = insert p J := by
    ext z
    simp [reach z]
  have len : (univ.image f).card = (univ : Finset I).card := by
    rw [eq,card_insert_of_notMem ext,size,card_univ,Fintype.card_fin]
  exact ⟨fun i j h => card_image_iff.mp len (mem_univ i) (mem_univ j) h,rfl,reach⟩

def banned (F : P → Finset C) (f : I → P) (σ : C → C) (x y u v : Duo) :=
  ∀ i, F (f i) ⊆ {σ (tab (0,0) x y u v i).1,σ (tab (0,0) x y u v i).2}

theorem bans (ok : menu x y u v) (one : F p ⊆ {σ 0})
    (aa : fit σ x (F a)) (bb : fit σ y (F b)) (dd : fit σ u (F d)) (ee : fit σ v (F e)) :
    banned F (tab p a b d e) σ x y u v := by
  obtain ⟨sx,sy,su,sv,_⟩ := ok
  simp only [fit,sx,sy,su,sv] at aa bb dd ee
  intro i
  rcases indices i with rfl|rfl|rfl|rfl|rfl
  · change F p ⊆ {σ 0,σ 0}
    simpa using one
  · exact aa
  · exact bb
  · exact dd
  · exact ee
end Five
end EFL13M33Three.Outside.Regular.Leaf
