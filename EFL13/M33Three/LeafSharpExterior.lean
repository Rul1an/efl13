module
public import EFL13.M33Three.LeafSharpInside
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Sharp
open EFLF3 EFL13M33Three.Outside.ShortPure
variable {S : Family} {p q : P} {U : Line}
variable {Y : Line} {z : P}

def side (Q : Family) (Y : Line) (p z : P) :=
  (Q.filter (· ⊆ insert p Y)).erase ({p,z} : Line)

theorem sideIn (u : U ∈ side Q Y p z) : U ∈ Q ∧ U ⊆ insert p Y :=
  mem_filter.mp (mem_erase.mp u).2

theorem sideBound (lin : Linear Q) (sz : ∀ T ∈ Q, 2 ≤ T.card) (cap : ∀ T ∈ Q, T.card ≤ 3)
    (n : Y.card = 6) (py : p ∉ Y) (zy : z ∈ Y)
    (all : ∀ T ∈ S, T ⊆ insert p Y) (sub : S ⊆ tri Q) (count : S.card = 4)
    (take : ∀ U ∈ tri Q, p ∈ U → z ∈ U → U ∈ S)
    (sp : d S p = 1) (sz' : d S z = 1) (two : ∀ x ∈ Y, x ≠ z → d S x = 2) :
    ∀ x, d (side Q Y p z) x ≤ 4 := by
  let A := side Q Y p z
  let D := insert p Y
  have large : D.card = 7 := by unfold D; rw [card_insert_of_notMem py,n]
  have subA : A ⊆ Q := fun _ h => (sideIn h).1
  have subS : S ⊆ tri A := by
    intro T ht
    obtain ⟨m,k⟩ := mem_filter.mp (sub ht)
    have ne : T ≠ {p,z} := by
      intro eq
      have := card_insert_le p ({z} : Line)
      rw [eq] at k
      rw [card_singleton] at this
      omega
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨ne,mem_filter.mpr ⟨m,all T ht⟩⟩,k⟩
  have notBoth (T) (h : T ∈ A) (pt : p ∈ T) (zt : z ∈ T) : False := by
    have ne : p ≠ z := by rintro rfl; exact py zy
    by_cases small : T.card = 2
    · exact (mem_erase.mp h).1 (eq_of_subset_of_card_le
        (show ({p,z} : Line) ⊆ T from insert_subset pt (singleton_subset_iff.mpr zt))
        (by simp [small,ne])).symm
    have miss : ∀ U ∈ S, U ≠ T → p ∉ U → z ∉ U → U ⊆ Y.erase z := by
      intro U u _ o l y m
      exact mem_erase.mpr ⟨by rintro rfl; exact l m,(mem_insert.mp (all U u m)).resolve_left
        (by rintro rfl; exact o m)⟩
    have separate (x) (dx : d S x = 1) :
        ∃ V ∈ S, x ∈ V ∧ ∀ U ∈ S, U ≠ V → x ∉ U := by
      obtain ⟨V,e⟩ := card_eq_one.mp dx
      have v : V ∈ atPt S x := by rw [e]; simp
      obtain ⟨r,j⟩ := mem_filter.mp v
      exact ⟨V,r,j,fun U u q k => q (mem_singleton.mp (e ▸ (show U ∈ atPt S x from mem_filter.mpr ⟨u,k⟩)))⟩
    have q := cap T (subA h)
    have s := sz T (subA h)
    have tS := take T (mem_filter.mpr ⟨subA h,by omega⟩) pt zt
    obtain ⟨P₁,_,_,hp⟩ := separate p sp
    obtain ⟨Z₁,_,_,hz⟩ := separate z sz'
    have r : T = P₁ := by by_contra e; exact hp T tS e pt
    have l : T = Z₁ := by by_contra e; exact hz T tS e zt
    subst P₁
    subst Z₁
    apply noThree lin ((erase_subset T S).trans sub)
      (by rw [card_erase_of_mem tS,count]) (F:=Y.erase z) (by rw [card_erase_of_mem zy,n])
    intro U u
    obtain ⟨d,a⟩ := mem_erase.mp u
    exact miss U a d (hp U a d) (hz U a d)
  intro x
  change d A x ≤ 4
  have lo : d S x ≤ degree A x := card_le_card (filter_subset_filter _ subS)
  by_cases hx : x ∈ D
  · have narrow (y) (hy : y ∈ D) (ne : x ≠ y) (m : ∀ U ∈ A, x ∈ U → y ∉ U)
        (k : d S x = 1) : d A x ≤ 4 := by
      have le := capacity lin sz cap A subA x (F:=D.erase y)
        (fun U u j i t => mem_erase.mpr ⟨by rintro rfl; exact m U u j t,(sideIn u).2 t⟩)
        (mem_erase.mpr ⟨ne,hx⟩)
      rw [card_erase_of_mem hy,large] at le
      omega
    have ne : p ≠ z := by rintro rfl; exact py zy
    rcases mem_insert.mp hx with rfl|a
    · exact narrow z (mem_insert_of_mem zy) ne notBoth sp
    by_cases e : x = z
    · subst x
      exact narrow p (mem_insert_self _ _) ne.symm (fun U u j k => notBoth U u k j) sz'
    have le := capacity lin sz cap A subA x (F:=D) (fun U u _ => (sideIn u).2) hx
    have := two x a e
    rw [large] at le
    omega
  have zero : atPt A x = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro U h
    obtain ⟨u,k⟩ := mem_filter.mp h
    exact hx ((sideIn u).2 k)
  change (atPt A x).card ≤ 4
  rw [zero,card_empty]
  decide
end Sharp
end EFL13M33Three.Outside.Regular.Leaf
