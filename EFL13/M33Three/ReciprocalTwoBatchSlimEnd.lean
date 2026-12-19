module
public import EFL13.M33Three.ReciprocalTwoBatchSlimPull
public import EFL13.M33Three.ReciprocalTwoBatchPaschLow
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10
open EFL13Geometry EFL13Completion Finset Outside NineSplit
set_option maxHeartbeats 6000000

variable {Q : Family} {T : Line} {a b c : Fin 13}

theorem closeSlim {source : Layer} {s u v : ℕ} (st : Stage s source) (p : SlimPanel source u v)
    (q : LL.Space Q) (cap : ∀ M ∈ Q, M.card ≤ 3) (h : Centre60 Q T a b c)
    (da : degree Q a = 5 ∨ degree Q a = 6) (db : degree Q b = 5 ∨ degree Q b = 6)
    (dc : degree Q c = 3) (hs : (Outside.away Q T).card = s)
    (ha' : degree Q a = u+1) (hb' : degree Q b = v+1)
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
  obtain ⟨g,w,f,e,i,j⟩ := pullSlim st p y lin out ra rb rc (row a) (row b) (row c)
    hs (by omega) (by omega) (by omega) wide
  exact slimSolve q cap h da db dc g w f e i j

theorem seventeenFromTables (p : WideTables17) (u : SlimPanel lev6 4 4)
    (v : SlimPanel lev5 5 4) (w : SlimPanel lev4 5 5) (lin : Linear Q)
    (sz : ∀ M ∈ Q, 2 ≤ M.card) (cap : ∀ M ∈ Q, M.card ≤ 3)
    (t : count Q 3 = 17) : Colorable Q := by
  by_contra bad
  obtain ⟨T,a,b,c,h,m⟩ := onlyThree17 p lin sz cap t bad
  obtain ⟨_,u17,li,sm,top⟩ := fullLow17 lin sz cap t
  have q : LL.Space (completion Q) := ⟨sm,li,covers_completion _⟩
  have no : ¬ Colorable (completion Q) := fun col => bad (of_completion col)
  apply no
  simp only [slim17,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at m
  rcases m with ⟨i,j,k,r⟩|⟨i,j,k,r⟩|⟨i,j,k,r⟩
  · exact closeSlim stage6 u q top h (.inl i) (.inl j) k r i j (by omega)
  · exact closeSlim stage5 v q top h (.inr i) (.inl j) k r i j (by omega)
  exact closeSlim stage4 w q top h (.inr i) (.inr j) k r i j
    (fun _ => paschSize q h i j k r (sixLow44 p q top u17 no a i))
end EFL13M33Three.QuadNine.Walk10
