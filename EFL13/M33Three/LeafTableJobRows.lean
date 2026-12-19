module
public import EFL13.M33Three.LeafTableJobHand
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Table
open EFLF3 EFL13M33Three.Outside.ShortPure Five
variable {ι : Type} [Fintype ι] {v : ι → P}
variable {B : ι → ι → Option C} {W F : ι → Finset C} {T : Finset C}
variable {G : ι → ι → Prop} {p q : P} {U V : Line} {a b : ι}
namespace Job
variable {n k : ℕ} {S : Scheme n k} {D : Fin n → ℕ} {A : Fin n → Finset C} {E : Fin n → Fin n → Prop}

theorem row3 {F : Finset C} {f : Fin k → C} {x y z}
    (m : f x ∉ F) (n : f y ∉ F) (p : f z ∉ F)
    (a : f x ≠ f y) (b : f x ≠ f z) (c : f y ≠ f z) : clean F f {x,y,z} :=
  add m (by simp [a,b]) (add n (by simp [c]) (single p))

theorem openRow {F : Finset C} {f : Fin k → C} {x y z}
    (m : f x ∉ F) (n : f y ∉ F) (a : f x ≠ f y) (q : openAt F (f x) (f y) (f z)) :
    clean F f {x,y,z} :=
  row3 m n q.2.1 a q.2.2.1 q.2.2.2

theorem quotaGrid {f : Fin 9 → C} (diff : f 6 ≠ f 7 ∨ f 7 ≠ f 8) (i : C) :
    (univ.filter fun a => i ∈ (rectangle5.ask a).image f).card ≤ 2 := by
  let U : Finset I5 := {0,1,2}
  let R := univ.filter fun a => i ∈ (rectangle5.ask a).image f
  have sub : R ⊂ U := by
    constructor
    · intro a ha
      rcases index5 a with rfl|rfl|rfl|rfl|rfl <;> simp [U,R,rectangle5,quint] at *
    intro incl
    have x := mem_filter.mp (incl (show 0 ∈ U by decide)) |>.2
    have y := mem_filter.mp (incl (show 1 ∈ U by decide)) |>.2
    have z := mem_filter.mp (incl (show 2 ∈ U by decide)) |>.2
    simp [rectangle5,quint] at x y z
    exact diff.elim (fun h => h (x.symm.trans y)) (fun h => h (y.symm.trans z))
  have := card_lt_card sub
  rw [show U.card = 3 by decide] at this
  exact Nat.le_of_lt_succ this

theorem quotaStar (f : Fin 8 → C) (i : C) :
    (univ.filter fun a => i ∈ (star5.ask a).image f).card ≤ 2 := by
  apply le_trans _ (show ({1,2} : Finset I5).card ≤ 2 by decide)
  apply card_le_card
  intro a ha
  rcases index5 a with rfl|rfl|rfl|rfl|rfl <;> simp [star5,quint] at *

theorem twinLeaf (h : Local E A) {x y} (s : (A x).card = 1) (t : (A y).card = 1)
    (ne : x ≠ y) (no : ¬ E x y) : A y = A x := by
  obtain ⟨i,u,v⟩ := h.share _ _ ne no
  obtain ⟨a,e⟩ := card_eq_one.mp s
  obtain ⟨b,l⟩ := card_eq_one.mp t
  rw [e,mem_singleton] at u
  rw [l,mem_singleton] at v
  rw [l,e,← u,← v]

end Job
end Table
end EFL13M33Three.Outside.Regular.Leaf
