module
public import EFL13.M33Three.ReciprocalFork18
public import EFL13.M33Three.ReciprocalBank57
@[expose] public section
namespace EFL13M33Three.Outside
open EFL13Geometry EFL13Completion Finset NineSplit
open QuadNine (net Row Works Shade)
set_option maxHeartbeats 4400000
variable {Q : Family} {T M N : Line} {a b c : Fin 13}
theorem full18 (lin : Linear Q) (sz : ∀ M ∈ Q, 2 ≤ M.card)
    (cap : ∀ M ∈ Q, M.card ≤ 3) (t : count Q 3 = 18) :
    tri (completion Q) = tri Q ∧ count (completion Q) 3 = 18 ∧
    Linear (completion Q) ∧ (∀ M ∈ completion Q, 2 ≤ M.card) ∧
    ∀ M ∈ completion Q, M.card ≤ 3 := by
  have eq : tri (completion Q) = tri Q := by
    refine Subset.antisymm ?_ (filter_subset_filter _ (subset_completion Q))
    intro M h
    obtain ⟨m,c⟩ := mem_filter.mp h
    rcases mem_union.mp m with old|new
    · exact mem_filter.mpr ⟨old,c⟩
    have := (mem_missing.mp new).1
    omega
  refine ⟨eq,?_,linear_completion lin,length_completion sz,?_⟩
  · change (tri (completion Q)).card = 18
    rw [eq]
    exact t
  intro M h
  rcases mem_union.mp h with orig|new
  · exact cap _ orig
  have := (mem_missing.mp new).1
  omega

def Bank54 : Prop := ∀ (Y : Line) (D A B C : Family),
    Y.card = 10 → Linear D → (∀ M ∈ D, M ⊆ Y ∧ M.card = 3) →
    Row Y A → Row Y B → Row Y C →
    A ⊆ net Y D → B ⊆ net Y D → C ⊆ net Y D →
    Disjoint A B → Disjoint A C → Disjoint B C →
    (A.card+1,B.card+1,C.card+1,D.card) ∈ remaining54 →
    ∃ g, Works Y D g ∧ Rain60 g A ∧ Rain60 g B ∧ Rain60 g C

theorem apply54 (bank : Bank54) (q : LL.Space Q) (cap : ∀ M ∈ Q, M.card ≤ 3)
    (h : Centre60 Q T a b c)
    (shape : (degree Q a,degree Q b,degree Q c,(away Q T).card) ∈ remaining54) : NineCore Q T := by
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



def Small54 : Prop := ∀ Q : Family, LL.Space Q → (∀ M ∈ Q, M.card ≤ 3) → count Q 3 = 18 →
    (∃ p, degree Q p = 6) → (∀ x ∈ (upper18 Q)ᶜ, degree Q x = 3) →
    (((upper18 Q).card = 7 ∧ ∀ T ∈ tri Q, (upper18 Q ∩ T).card = 2) ∨
    ((upper18 Q).card = 6 ∧ (∀ T ∈ tri Q, (upper18 Q ∩ T).card ∈ ({1,2} : Finset ℕ)) ∧
        ((tri Q).filter (fun T => (upper18 Q ∩ T).card = 2)).card = 15)) → Colorable Q

theorem eighteen54 (bank : Bank54) (small : Small54) (lin : Linear Q)
    (sz : ∀ M ∈ Q, 2 ≤ M.card) (cap : ∀ M ∈ Q, M.card ≤ 3) (t : count Q 3 = 18) :
    Colorable Q := by
  obtain ⟨_,u,li,sm,top⟩ := full18 lin sz cap t
  apply of_completion
  have space : LL.Space (completion Q) := ⟨sm,li,covers_completion _⟩
  by_cases n : narrow18 (completion Q)
  · exact small _ space top u (pivot18 li u n) (lower18_all li u n) (pattern18 li u n)
  obtain ⟨T,a,b,c,h,m⟩ := window18 li u n
  have limits : ∀ v ∈ remaining54, 5 ≤ v.1 ∧ 4 ≤ v.2.2.1 := by decide +kernel
  obtain ⟨da,dc⟩ := limits _ m
  exact wide_finish li sm top h da dc (apply54 bank space top h m)
end EFL13M33Three.Outside
