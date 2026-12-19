module
public import EFL13.M33Three.ReciprocalNet
@[expose] public section
namespace EFL13M33Three.Outside
open EFL13Geometry EFL13Completion Finset NineSplit
open QuadNine (net Row Works Shade)
set_option maxHeartbeats 4400000
variable {Q : Family} {T M N : Line} {a b c : Fin 13}
def Rain60 (g : Line → Shade) (A : Family) := Set.InjOn g (↑A : Set Line)

def Bank60 : Prop := ∀ (Y : Line) (D A B C : Family),
    Y.card = 10 → Linear D → (∀ M ∈ D, M ⊆ Y ∧ M.card = 3) →
    Row Y A → Row Y B → Row Y C →
    A ⊆ net Y D → B ⊆ net Y D → C ⊆ net Y D →
    Disjoint A B → Disjoint A C → Disjoint B C →
    (A.card+1,B.card+1,C.card+1,D.card) ∈ remaining60 →
    ∃ g, Works Y D g ∧ Rain60 g A ∧ Rain60 g B ∧ Rain60 g C

theorem physical60 (q : LL.Space Q) (t : T ∈ tri Q)
    (cap : ∀ M ∈ Q, M.card ≤ 3) (g : Line → Shade) (proper : Works Tᶜ (away Q T) g)
    (rain : ∀ x ∈ T, Rain60 g (row60 Q T x)) : NineCore Q T := by
  let f (M : Line) : Fin 13 := ⟨(g (M \ T)).val,by have := (g (M \ T)).isLt; omega⟩
  refine ⟨f,fun M _ => (g (M \ T)).isLt,?_⟩
  intro M m N n ne hit e
  have v : g (M \ T) = g (N \ T) := Fin.ext (congrArg (fun z : Fin 13 => z.val) e)
  obtain ⟨w,h⟩ := projected60 q cap t m
  have k := (projected60 q cap t n).1
  have d : M \ T ≠ N \ T := fun u => ne (same60 q
    (mem_erase.mp (mem_filter.mp m).1).2 (mem_erase.mp (mem_filter.mp n).1).2 h u)
  obtain ⟨x,hx⟩ := hit
  obtain ⟨xm,xn⟩ := mem_inter.mp hx
  by_cases xt : x ∈ T
  · have row (L) (l : L ∈ core Q T) (xl : x ∈ L) : L \ T ∈ row60 Q T x := by
      obtain ⟨u,i⟩ := mem_filter.mp l
      obtain ⟨lne,lq⟩ := mem_erase.mp u
      exact mem_image.mpr ⟨L,mem_erase.mpr ⟨lne,mem_filter.mpr ⟨mem_filter.mpr
        ⟨lq,i.resolve_right (fun dis => disjoint_left.mp dis xl xt)⟩,xl⟩⟩,rfl⟩
    exact d (rain x xt (row M m xm) (row N n xn) v)
  exact proper _ w _ k d (not_disjoint_iff.mpr ⟨x,mem_sdiff.mpr ⟨xm,xt⟩,mem_sdiff.mpr ⟨xn,xt⟩⟩) v

theorem apply60 (bank : Bank60) (q : LL.Space Q) (cap : ∀ M ∈ Q, M.card ≤ 3)
    (h : Centre60 Q T a b c)
    (shape : (degree Q a,degree Q b,degree Q c,(away Q T).card) ∈ remaining60) : NineCore Q T := by
  have y : Tᶜ.card = 10 := by rw [card_compl,Fintype.card_fin,(mem_filter.mp h.mem).2]
  have sub (M) (m : M ∈ away Q T) := (mem_filter.mp (mem_filter.mp m).1).1
  have lin : Linear (away Q T) := fun M m N n => q.linear M (sub M m) N (sub N n)
  have out (M) (m : M ∈ away Q T) : M ⊆ Tᶜ ∧ M.card = 3 := by
    obtain ⟨mt,sz⟩ := mem_filter.mp m
    have d := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp sz)
    exact ⟨fun _ u => mem_compl.mpr (fun z => disjoint_left.mp d z u),(mem_filter.mp mt).2⟩
  have row (x) : row60 Q T x ⊆ net Tᶜ (away Q T) := by
    intro e he
    obtain ⟨M,m,rfl⟩ := mem_image.mp he
    obtain ⟨ne,hx⟩ := mem_erase.mp m
    obtain ⟨mq,d⟩ := mem_filter.mp (mem_filter.mp hx).1
    exact (projected60 q cap h.mem (M := M)
      (mem_filter.mpr ⟨mem_erase.mpr ⟨ne,mq⟩,Or.inl d⟩)).1
  have ha : a ∈ T := by simp [h.shape]
  have hb : b ∈ T := by simp [h.shape]
  have hc : c ∈ T := by simp [h.shape]
  obtain ⟨ra,sa⟩ := rowLaw60 q h.mem ha
  obtain ⟨rb,sb⟩ := rowLaw60 q h.mem hb
  obtain ⟨rc,sc⟩ := rowLaw60 q h.mem hc
  obtain ⟨g,w,pa,pb,pc⟩ := bank _ _ _ _ _ y lin out ra rb rc (row a) (row b) (row c)
    (apart60 q h.mem ha hb h.ab) (apart60 q h.mem ha hc h.ac) (apart60 q h.mem hb hc h.bc)
    (by rw [sa,sb,sc];exact shape)
  apply physical60 q h.mem cap g w
  intro x hx
  simp only [h.shape,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl
  · exact pa
  · exact pb
  exact pc

theorem twenty60 (bank : Bank60) (lin : Linear Q) (sz : ∀ M ∈ Q, 2 ≤ M.card)
    (cap : ∀ M ∈ Q, M.card ≤ 3) (t : count Q 3 = 20) : Colorable Q := by
  obtain ⟨_,u,li,sm,top⟩ := full20 lin sz cap t
  apply of_completion
  rcases window20 li sm top u with done|⟨T,a,b,c,h,m,_,no⟩
  · exact done
  exact (no (apply60 bank ⟨sm,li,covers_completion _⟩ top h m)).elim
end EFL13M33Three.Outside
