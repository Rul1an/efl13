module
public import EFL13.M33Three.ReciprocalNoPeak
public import EFL13.M33Three.ReciprocalBank57
@[expose] public section
namespace EFL13M33Three.Outside
open EFL13Geometry EFL13Completion Finset NineSplit
open QuadNine (net Row Works Shade)
set_option maxHeartbeats 4400000
variable {Q : Family} {T M N : Line} {a b c : Fin 13}
def remainingSeven : List Shape60 :=
  [(6,4,4,7),(5,5,4,7),(6,5,4,6),(6,6,4,5),(5,5,5,6),(6,5,5,5),(6,6,5,4)]
theorem windowSeven (lin : Linear Q) (t : count Q 3 = 19) :
    ∃ T a b c, Centre60 Q T a b c ∧
      (degree Q a,degree Q b,degree Q c,(away Q T).card) ∈ remainingSeven := by
  obtain ⟨T,ht,tiny,proper⟩ := notAllSix lin t
  obtain ⟨a,b,c,ab,ac,bc,e,lo,hi⟩ := ordered60 ht
  have pos : 0 < degree Q c := card_pos.mpr ⟨T,mem_filter.mpr ⟨ht,by simp [e]⟩⟩
  have z := hits_exact lin ht
  have sum3 (f : Fin 13 → ℕ) : (∑ x ∈ T, f x) = f a + f b + f c := by
    simp [e,ab,ac,bc,Nat.add_assoc]
  unfold charged19 weight60 at tiny
  rw [sum3] at tiny z
  have h : Centre60 Q T a b c :=
    ⟨ht,ab,ac,bc,e,⟨lo,hi⟩,pos,degree_le_six lin a,by rw [t];omega,z⟩
  refine ⟨T,a,b,c,h,?_⟩
  have key := h.classified (by omega) (by omega)
  rw [t] at key
  change _ ∈ (6,6,3,6) :: (remainingSeven ++ [(6,6,6,3)]) at key
  rw [List.mem_cons,List.mem_append,List.mem_singleton] at key
  rcases key with bad|ok|last
  · simp only [Prod.mk.injEq] at bad
    obtain ⟨i,j,k,_⟩ := bad
    have eq : sixSet Q ∩ T = {a,b} := by
      ext x
      simp only [sixSet,e,mem_inter,mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
      constructor
      · rintro ⟨v,rfl|rfl|rfl⟩ <;> first | simp | omega
      · rintro (rfl|rfl) <;> simp [i,j]
    rw [i,j,k,eq,card_pair ab] at tiny
    exfalso
    exact (by decide : ¬ (60/6 + 60/6 + 60/3 + 2 * Nat.choose 2 2 ≤ 41)) tiny
  · exact ok
  · simp only [Prod.mk.injEq] at last
    obtain ⟨i,j,k,_⟩ := last
    exfalso
    apply proper
    intro x m
    simp only [e,mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl <;> simp [sixSet,i,j,k]

def BankSeven : Prop := ∀ (Y : Line) (D A B C : Family),
    Y.card = 10 → Linear D → (∀ M ∈ D, M ⊆ Y ∧ M.card = 3) →
    Row Y A → Row Y B → Row Y C →
    A ⊆ net Y D → B ⊆ net Y D → C ⊆ net Y D →
    Disjoint A B → Disjoint A C → Disjoint B C →
    (A.card+1,B.card+1,C.card+1,D.card) ∈ remainingSeven →
    ∃ g, Works Y D g ∧ Rain60 g A ∧ Rain60 g B ∧ Rain60 g C

theorem applySeven (bank : BankSeven) (q : LL.Space Q) (cap : ∀ M ∈ Q, M.card ≤ 3)
    (h : Centre60 Q T a b c)
    (shape : (degree Q a,degree Q b,degree Q c,(away Q T).card) ∈ remainingSeven) : NineCore Q T := by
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


theorem nineteenSeven (bank : BankSeven) (lin : Linear Q) (sz : ∀ M ∈ Q, 2 ≤ M.card)
    (cap : ∀ M ∈ Q, M.card ≤ 3) (t : count Q 3 = 19) : Colorable Q := by
  obtain ⟨_,u,li,sm,top⟩ := full19 lin sz cap t
  apply of_completion
  obtain ⟨T,a,b,c,h,m⟩ := windowSeven li u
  have limits : ∀ v ∈ remainingSeven, 5 ≤ v.1 ∧ 4 ≤ v.2.2.1 := by decide +kernel
  obtain ⟨da,dc⟩ := limits _ m
  exact wide_finish li sm top h da dc (applySeven bank ⟨sm,li,covers_completion _⟩ top h m)
end EFL13M33Three.Outside
