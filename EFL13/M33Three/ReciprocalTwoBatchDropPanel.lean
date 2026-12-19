module
public import EFL13.M33Three.ReciprocalTwoBatchDrop
public import EFL13.M33Three.ReciprocalTwoBatchShortTwenty
public import EFL13.M33Three.ReciprocalPullPanel
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10
open EFL13Geometry EFL13Completion Finset Outside NineSplit
set_option maxHeartbeats 6000000
variable {Q : Family} {T : Line} {a b c : Fin 13}


theorem fullTwentyAt {source : Layer} {s i j k : ℕ}
    (q : LL.Space Q) (cap : ∀ M ∈ Q, M.card ≤ 3) (h : Centre60 Q T a b c)
    (st : Stage s source) (p : Panel source i j k)
    (hs : (Outside.away Q T).card = s)
    (ai : degree Q a = i + 1) (bj : degree Q b = j + 1) (ck : degree Q c = k + 1) :
    NineCore Q T := by
  have y : Tᶜ.card = 10 := by rw [card_compl,Fintype.card_fin,(mem_filter.mp h.mem).2]
  have sub (M) (m : M ∈ Outside.away Q T) := (mem_filter.mp (mem_filter.mp m).1).1
  have lin : Linear (Outside.away Q T) := fun M m N n => q.linear M (sub M m) N (sub N n)
  have out (M) (m : M ∈ Outside.away Q T) : M ⊆ Tᶜ ∧ M.card = 3 := by
    obtain ⟨mt,sz⟩ := mem_filter.mp m
    have d := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp sz)
    exact ⟨fun _ u => mem_compl.mpr (fun z => disjoint_left.mp d z u),(mem_filter.mp mt).2⟩
  have row (x) : row60 Q T x ⊆ net Tᶜ (Outside.away Q T) := by
    intro e he
    obtain ⟨M,m,rfl⟩ := mem_image.mp he
    obtain ⟨ne,hx⟩ := mem_erase.mp m
    obtain ⟨mq,d⟩ := mem_filter.mp (mem_filter.mp hx).1
    exact (projected60 q cap h.mem (M := M)
      (mem_filter.mpr ⟨mem_erase.mpr ⟨ne,mq⟩,Or.inl d⟩)).1
  have ha : a ∈ T := by simp [h.shape]
  have hb : b ∈ T := by simp [h.shape]
  have hc : c ∈ T := by simp [h.shape]
  have ra := (rowLaw60 q h.mem ha).1
  have rb := (rowLaw60 q h.mem hb).1
  have rc := (rowLaw60 q h.mem hc).1
  have ca := (rowLaw60 q h.mem ha).2
  have cb := (rowLaw60 q h.mem hb).2
  have cc := (rowLaw60 q h.mem hc).2
  obtain ⟨g,w,pa,pb,pc⟩ := pullPanel st p y lin out ra rb rc (row a) (row b) (row c)
    (apart60 q h.mem ha hb h.ab) (apart60 q h.mem ha hc h.ac) (apart60 q h.mem hb hc h.bc)
    hs (by omega) (by omega) (by omega)
  apply physical60 q h.mem cap g w
  intro x hx
  simp only [h.shape,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl
  · exact pa
  · exact pb
  exact pc


theorem dropPanel {source : Layer} {s j : ℕ}
    (q : LL.Space Q) (cap : ∀ M ∈ Q, M.card ≤ 3) (h : Centre60 Q T a b c)
    (st : Stage s source) (p : SepPanel source 4 4 j)
    (hs : (Outside.away Q T).card = s)
    (da : 5 ≤ degree Q a) (db : degree Q b = j + 2) (dc : degree Q c = 5) :
    ∃ N ∈ fan60 Q T b, ∃ g, Works Tᶜ (Outside.away Q T) g ∧
      Rain60 g (((fan60 Q T b).erase N).image fun L => L \ T) ∧ Rain60 g (row60 Q T c) ∧
      Separates g (row60 Q T a) (((fan60 Q T b).erase N).image fun L => L \ T) (row60 Q T c) := by
  have y : Tᶜ.card = 10 := by rw [card_compl,Fintype.card_fin,(mem_filter.mp h.mem).2]
  have sub (M) (m : M ∈ Outside.away Q T) := (mem_filter.mp (mem_filter.mp m).1).1
  have lin : Linear (Outside.away Q T) := fun M m N n => q.linear M (sub M m) N (sub N n)
  have out (M) (m : M ∈ Outside.away Q T) : M ⊆ Tᶜ ∧ M.card = 3 := by
    obtain ⟨mt,sz⟩ := mem_filter.mp m
    have d := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp sz)
    exact ⟨fun _ u => mem_compl.mpr (fun z => disjoint_left.mp d z u),(mem_filter.mp mt).2⟩
  have row (x) : row60 Q T x ⊆ net Tᶜ (Outside.away Q T) := by
    intro e he
    obtain ⟨M,m,rfl⟩ := mem_image.mp he
    obtain ⟨ne,hx⟩ := mem_erase.mp m
    obtain ⟨mq,d⟩ := mem_filter.mp (mem_filter.mp hx).1
    exact (projected60 q cap h.mem (M := M)
      (mem_filter.mpr ⟨mem_erase.mpr ⟨ne,mq⟩,Or.inl d⟩)).1
  have ha : a ∈ T := by simp [h.shape]
  have hb : b ∈ T := by simp [h.shape]
  have hc : c ∈ T := by simp [h.shape]
  have ra := (rowLaw60 q h.mem ha).1
  have rb := (rowLaw60 q h.mem hb).1
  have rc := (rowLaw60 q h.mem hc).1
  have ca := (rowLaw60 q h.mem ha).2
  have cb := fanCount h.mem hb
  have cc := (rowLaw60 q h.mem hc).2
  obtain ⟨N,n⟩ := card_pos.mp (show 0 < (fan60 Q T b).card by omega)
  let S := (fan60 Q T b).erase N
  let B := S.image fun L => L \ T
  have subS : S ⊆ fan60 Q T b := erase_subset _ _
  have subB : B ⊆ row60 Q T b := image_subset_image subS
  have lenB : B.card = j := by
    unfold B
    rw [card_image_of_injOn (projInj q h.mem hb subS)]
    unfold S
    rw [card_erase_of_mem n]
    omega
  have shortB : Row Tᶜ B :=
    ⟨fun _ m => rb.inside _ (subB m),fun _ m => rb.size _ (subB m),
      fun _ m _ v => rb.apart _ (subB m) _ (subB v)⟩
  obtain ⟨A,subA,len⟩ := exists_subset_card_eq (show 4 ≤ (row60 Q T a).card by omega)
  have short : Row Tᶜ A :=
    ⟨fun _ m => ra.inside _ (subA m),fun _ m => ra.size _ (subA m),
      fun _ m _ v => ra.apart _ (subA m) _ (subA v)⟩
  obtain ⟨g,w,r,t,L,l,M,m,d,u,un,ul,um⟩ := pullSep st p y lin out short rc shortB
    (subA.trans (row a)) (row c) (subB.trans (row b))
    (Disjoint.mono_left subA (apart60 q h.mem ha hc h.ac))
    (Disjoint.mono subA subB (apart60 q h.mem ha hb h.ab))
    (Disjoint.mono_right subB (apart60 q h.mem hb hc h.bc).symm) hs len (by omega) lenB
  refine ⟨N,n,g,w,t,r,L,subA l,M,subA m,d,u,?_,ul,um⟩
  change u ∉ (B ∪ row60 Q T c).image g
  rw [union_comm]
  exact un

end EFL13M33Three.QuadNine.Walk10
