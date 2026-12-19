module
public import EFL13.M33Three.LeafPadPlane
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Pad
open EFLF3 EFL13M33Three.Outside.ShortPure Sharp
variable {p q : P} {D : Finset C} {J : Finset (C ⊕ C)}
variable {F M V W : Line}

theorem meetsOnce (lin : Linear Q) (pl : Plane Q F) (h : L ∈ Q) (out : L ∉ frame Q F) :
    (F ∩ L).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨xf,xl⟩ := mem_inter.mp hx
  obtain ⟨yf,yl⟩ := mem_inter.mp hy
  by_contra ne
  obtain ⟨T,ht,inside,xt,yt⟩ := pl.2 x xf y yf ne
  have eq := Five.same lin h (mem_filter.mp ht).1 ne xl yl xt yt
  exact out (eq.symm ▸ (show T ∈ frame Q F from mem_filter.mpr ⟨ht,inside⟩))

structure Layout (Q : Family) (F L M : Line) : Prop where
  plane : Plane Q F
  a : L ∈ tri Q \ frame Q F
  b : M ∈ tri Q \ frame Q F
  ne : L ≠ M
  first : (F ∩ L).card = 1
  second : (F ∩ M).card = 1
  other : ∀ T ∈ tri Q \ frame Q F, T ≠ L → T ≠ M → T ⊆ Fᶜ
  outside : ∀ x ∈ Fᶜ, degree Q x ≤ 2

theorem layout (lin : Linear Q) (sep : apart Q) (num : (centres Q).card = 2)
    (eq : F = high Q ∪ centres Q) (pl : Plane Q F) (top : ∀ x, degree Q x ≤ 4) :
    ∃ L M, Layout Q F L M := by
  obtain ⟨x,y,xy,cent⟩ := card_eq_two.mp num
  have four (z : P) : degree Q z = 4 ↔ z = x ∨ z = y := by
    have := Finset.ext_iff.mp cent z
    simpa [centres] using this
  have inside (z) (h : degree Q z = 4) : z ∈ F := by
    rw [eq]; exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩)
  let A := tri Q \ frame Q F
  have count (z) (hz : z ∈ F) : d A z + 3 = degree Q z := by
    have n := remainder (Q:=Q) (F:=F) z
    rw [(frameInfo lin pl).2 z hz] at n
    exact n
  have pick (z) (dz : degree Q z = 4) :
      ∃ T ∈ A, z ∈ T ∧ (F ∩ T).card = 1 ∧ ∀ V ∈ A, z ∈ V → V = T := by
    have m := inside z dz
    have := count z m
    obtain ⟨T,h⟩ := card_eq_one.mp (show (atPt A z).card = 1 by change d A z = 1; omega)
    have mem : T ∈ atPt A z := by simp [h]
    obtain ⟨u,v⟩ := mem_filter.mp mem
    have upper := meetsOnce lin pl (mem_filter.mp (mem_sdiff.mp u).1).1 (mem_sdiff.mp u).2
    have lower : 0 < (F ∩ T).card := card_pos.mpr ⟨z,mem_inter.mpr ⟨m,v⟩⟩
    refine ⟨T,u,v,by omega,?_⟩
    intro V n k
    have a : V ∈ atPt A z := mem_filter.mpr ⟨n,k⟩
    simpa [h] using a
  have dx := (four x).mpr (.inl rfl)
  have dy := (four y).mpr (.inr rfl)
  obtain ⟨L,l,xl,lf,al⟩ := pick x dx
  obtain ⟨M,m,ym,mf,am⟩ := pick y dy
  have ne : L ≠ M := by
    rintro rfl
    have := sep L (mem_sdiff.mp l).1 x xl dx y ym xy.symm
    omega
  refine ⟨L,M,pl,l,m,ne,lf,mf,?_,?_⟩
  · intro T ht nl nm z hz
    apply mem_compl.mpr
    intro f
    have pos : 0 < d A z := card_pos.mpr ⟨T,mem_filter.mpr ⟨ht,hz⟩⟩
    have := count z f
    have := top z
    rcases (four z).mp (by omega) with rfl|rfl
    · exact nl (al T ht hz)
    exact nm (am T ht hz)
  intro z hz
  have n := mem_compl.mp hz
  simp only [eq,high,centres,mem_union,mem_filter,mem_univ,true_and,not_or] at n
  have := top z
  omega

end Pad
end EFL13M33Three.Outside.Regular.Leaf
