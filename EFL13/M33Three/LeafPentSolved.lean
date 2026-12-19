module
public import EFL13.M33Three.LeafPentAssign
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Pent
open EFLF3 EFL13M33Three.Outside.ShortPure Sharp DoubleStar
namespace Round
variable {a b : P → P} {O : Line} {t i j : ℕ} {u : ℕ → P}
variable {x y p q z : P} {U V : Line} {d : P → ℕ} {M N : Finset ℕ}

/-- Two high points without a shared triple. Other points may have any degree. -/
theorem disjointStars (lin : Linear Q) (lo : ∀ U ∈ Q, 2 ≤ U.card) (hi : ∀ U ∈ Q, U.card ≤ 3)
    (t : count Q 3 = 11) (ne : x ≠ y) (free : Free Q x y)
    (dx : degree Q x = 5) (dy : degree Q y = 4 ∨ degree Q y = 5) : Colorable Q := by
  obtain ⟨a,b,d,M,N,ga,gb,ca,cb,h⟩ := projected lin ne free dx dy
  have cnt := extraSize t free dx
  have few : (extra Q x y).card ≤ 2 := by omega
  obtain ⟨f,paint⟩ := extraPaint _ few
  obtain ⟨R,c,pat⟩ := patch lin h ca (by omega) few paint
  obtain ⟨k,diff,fresh⟩ : ∃ k : ℕ, c ≠ k ∧ (k = 11 ∨ k = 12) := by
    by_cases eq : c = 11
    · exact ⟨12,by omega,.inr rfl⟩
    exact ⟨11,eq,.inl rfl⟩
  have pick (U : ↥Q) : ∃ l : Fin 13, Grant Q x y a b d f R c k U.val l.val :=
    pat.allocate paint fresh lin ne ga gb free U.property (lo _ U.property) (hi _ U.property)
  choose col ok using pick
  refine ⟨col,?_⟩
  rintro U V distinct ⟨p,m,n⟩ eq
  have u := ok U
  rw [eq] at u
  exact distinct (Subtype.ext (compatible lin ga gb h pat paint diff fresh U.property V.property u (ok V) m n))

theorem secondDone (lin : Linear Q) (lo : ∀ U ∈ Q, 2 ≤ U.card) (hi : ∀ U ∈ Q, U.card ≤ 3)
    (t : count Q 3 = 11) (s : second Q x y) : Colorable Q := by
  obtain ⟨ne,dx,dy,dis,_⟩ := s
  apply disjointStars lin lo hi t ne _ dx dy
  intro T m i j
  exact disjoint_left.mp dis (mem_filter.mpr ⟨m,i⟩) (mem_filter.mpr ⟨m,j⟩)

theorem lastOnly (lin : Linear Q) (lo : ∀ U ∈ Q, 2 ≤ U.card) (hi : ∀ U ∈ Q, U.card ≤ 3)
    (t : count Q 3 = 11) (no : ¬ Colorable Q) : joinedFour Q := by
  rcases cutEleven lin lo hi t no with j|⟨_,x,y,s⟩
  · exact j
  exact (no (secondDone lin lo hi t s)).elim

theorem separate (lin : Linear Q) (lo : ∀ U ∈ Q, 2 ≤ U.card) (hi : ∀ U ∈ Q, U.card ≤ 3)
    (t : count Q 3 = 11)
    (sep : ∀ T ∈ tri Q, ∀ x ∈ T, degree Q x = 4 → ∀ y ∈ T, y ≠ x → degree Q y ≠ 4) :
    Colorable Q := by
  by_contra no
  obtain ⟨_,x,y,⟨ne,⟨T,m,i,j⟩,_⟩,dx,dy,_⟩ := lastOnly lin lo hi t no
  exact sep T m x i dx y j ne.symm dy

theorem highPoint (lin : Linear Q) (lo : ∀ U ∈ Q, 2 ≤ U.card) (hi : ∀ U ∈ Q, U.card ≤ 3)
    (t : count Q 3 = 11) (big : 5 ≤ degree Q x) : Colorable Q := by
  by_contra no
  have := (lastOnly lin lo hi t no).1 x
  omega

theorem reduce (lin : Linear Q) (lo : ∀ U ∈ Q, 2 ≤ U.card) (hi : ∀ U ∈ Q, U.card ≤ 3)
    (t : count Q 3 = 11) (last : joinedFour Q → Colorable Q) : Colorable Q := by
  by_contra no
  exact no (last (lastOnly lin lo hi t no))

end Round
end Pent
end EFL13M33Three.Outside.Regular.Leaf
