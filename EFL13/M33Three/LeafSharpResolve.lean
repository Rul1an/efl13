module
public import EFL13.M33Three.LeafSharpDivide
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Sharp
open EFLF3 EFL13M33Three.Outside.ShortPure
variable {S : Family} {p q : P} {U : Line}
variable {F : Line} {z : P}

theorem planeColour (lin : Linear Q) (t : count Q 3 = 11)
    (sz : ∀ T ∈ Q, 2 ≤ T.card) (cap : ∀ T ∈ Q, T.card ≤ 3) (pl : Plane Q F)
    (pf : p ∈ F) (zout : z ∉ F) (dp : degree Q p = 4) (dz : degree Q z = 1)
    (inner : ∀ x ∈ F, x ≠ p → degree Q x = 3)
    (outer : ∀ x ∉ F, x ≠ z → degree Q x = 2) : Colorable Q := by
  let S := tri Q \ frame Q F
  have n := pl.1
  obtain ⟨len,deg⟩ := frameInfo lin pl
  have six : Fᶜ.card = 6 := by rw [card_compl,Fintype.card_fin,n]
  have sub : S ⊆ tri Q := sdiff_subset
  have subF : frame Q F ⊆ tri Q := filter_subset _ _
  have small : S.card = 4 := by
    change (tri Q).card = 11 at t
    unfold S
    rw [card_sdiff_of_subset subF,t,len]
  have all (T) (h : T ∈ S) : T ⊆ insert p Fᶜ := by
    intro x hx
    by_cases ne : x = p
    · exact mem_insert.mpr (.inl ne)
    apply mem_insert_of_mem
    apply mem_compl.mpr
    intro xf
    have q := remainder (Q:=Q) (F:=F) x
    rw [deg x xf,inner x xf ne] at q
    have pos : 0 < d (tri Q \ frame Q F) x := card_pos.mpr ⟨T,mem_filter.mpr ⟨h,hx⟩⟩
    omega
  have take (T) (h : T ∈ tri Q) (_ : p ∈ T) (m : z ∈ T) : T ∈ S :=
    mem_sdiff.mpr ⟨h,fun k => zout ((mem_filter.mp k).2 m)⟩
  have sp : d S p = 1 := by
    have q := remainder (Q:=Q) (F:=F) p
    rw [deg p pf,dp] at q
    change d S p + 3 = 4 at q
    omega
  have outside (x) (hx : x ∉ F) : d S x = degree Q x := by
    have q := remainder (Q:=Q) (F:=F) x
    rw [off hx,Nat.add_zero] at q
    exact q
  have py : p ∉ Fᶜ := by simpa using pf
  have zy := mem_compl.mpr zout
  have bound := sideBound lin sz cap six py zy all sub small take sp ((outside z zout).trans dz)
    (fun x hx ne => (outside x (mem_compl.mp hx)).trans (outer x (mem_compl.mp hx) ne))
  apply hinge (H:=frame Q F) (side Q Fᶜ p z)
    (show (F.erase p).card = 6 by rw [card_erase_of_mem pf,n]) six
    (disjoint_left.mpr (fun x a b => (mem_compl.mp b) (mem_erase.mp a).2)) (notMem_erase _ _) py zy
    _ (fun U u => (sideIn u).2) (fun U u => (mem_filter.mp (subF u)).2) len.le (deg p pf).le
    (fun U u => sz U (sideIn u).1) (fun U u => cap U (sideIn u).1) bound
    (sideTop lin sz cap n pf) (splitLines lin pl sz cap all)
  intro U u
  rw [insert_erase pf]
  exact (mem_filter.mp u).2

theorem leafOrSix (lin : Linear Q) (t : count Q 3 = 11)
    (sz : ∀ T ∈ Q, 2 ≤ T.card) (cap : ∀ T ∈ Q, T.card ≤ 3)
    (top : ∀ x, degree Q x ≤ 4) (sep : apart Q) (pos : 0 < (centres Q).card)
    (one : degree Q z = 1) (low : ∀ x, x ≠ z → 2 ≤ degree Q x) :
    Colorable Q ∨ Six (tri Q) := by
  rcases oneLeaf lin t top sep pos one low with six|⟨num,pl⟩
  · exact .inr six
  obtain ⟨p,hp⟩ := card_eq_one.mp num
  have four (x) : degree Q x = 4 ↔ x = p := by
    have h := Finset.ext_iff.mp hp x
    simpa [centres] using h
  have pf : p ∈ high Q ∪ centres Q := mem_union_right _ (by simp [hp])
  have zout : z ∉ high Q ∪ centres Q := by simp [high,centres,one]
  refine .inl (planeColour lin t sz cap pl pf zout ((four p).mpr rfl) one ?_ ?_)
  · intro x hx ne
    exact (mem_filter.mp ((mem_union.mp hx).resolve_right (fun k => ne ((four x).mp (mem_filter.mp k).2)))).2
  intro x hx ne
  simp only [high,centres,mem_union,mem_filter,mem_univ,true_and,not_or] at hx
  have := top x
  have := low x ne
  omega
end Sharp
end EFL13M33Three.Outside.Regular.Leaf
