module
public import EFL13.M33Three.ReciprocalTwoBatchSlimPull
public import EFL13.M33Three.ReciprocalTwoBatchSlimFour
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10
open EFL13Geometry EFL13Completion Finset Outside NineSplit
set_option maxHeartbeats 6000000

variable {Q : Family} {T : Line} {a b c : Fin 13}

theorem resizeSlim {source : Layer} {u u' v : ℕ} (p : SlimPanel source u v)
    (le : u ≤ u') : SlimPanel source u' v := by
  intro r mr D A B C ls tr wide ra rb rc sa sb sc x y z
  obtain ⟨A',sub,sz⟩ := exists_subset_card_eq (show u ≤ A.card by omega)
  have row : Row firstTen A' :=
    ⟨fun _ h => ra.inside _ (sub h),fun _ h => ra.size _ (sub h),
      fun _ i _ j => ra.apart _ (sub i) _ (sub j)⟩
  obtain ⟨g,w,⟨L,l,M,m,d⟩,e,i,j⟩ :=
    p r mr D A' B C ls tr wide row rb rc (sub.trans sa) sb sc sz y z
  exact ⟨g,w,⟨L,sub l,M,sub m,d⟩,e,i,j⟩

theorem closeShift {source : Layer} {s u v : ℕ} (st : Stage s source) (p : SlimPanel source u v)
    (q : LL.Space Q) (cap : ∀ M ∈ Q, M.card ≤ 3) (h : Centre60 Q T a b c)
    (da : degree Q a = 5 ∨ degree Q a = 6) (db : 4 ≤ degree Q b)
    (dc : degree Q c = 3) (hs : (Outside.away Q T).card = s)
    (ha' : u+1 ≤ degree Q a) (hb' : degree Q b = v+1)
    (wide : s ≤ 4 → 7 ≤ (support (Outside.away Q T)).card) : Colorable Q := by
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
  obtain ⟨ra,sa⟩ := rowLaw60 q h.mem ha
  obtain ⟨rb,sb⟩ := rowLaw60 q h.mem hb
  obtain ⟨rc,sc⟩ := rowLaw60 q h.mem hc
  obtain ⟨g,w,f,e,i,j⟩ := pullSlim st (resizeSlim p (u' := (row60 Q T a).card) (by omega)) y lin out ra rb rc (row a) (row b) (row c)
    hs (by omega) (by omega) (by omega) wide
  have := degree_le_six q.linear b
  by_cases four : degree Q b = 4
  · exact slimFour q cap h da four dc g w f e i j
  exact slimSolve q cap h da (by omega) dc g w f e i j

end EFL13M33Three.QuadNine.Walk10
