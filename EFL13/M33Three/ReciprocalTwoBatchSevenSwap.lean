module
public import EFL13.M33Three.ReciprocalTwoBatchJoin444
public import EFL13.M33Three.ReciprocalTwoBatchWideStage5433
public import EFL13.M33Three.ReciprocalTwoBatchNeonShort
public import EFL13.M33Three.ReciprocalTwoBatchNine48
public import EFL13.M33Three.ReciprocalTwoBatchThirteen46
public import EFL13.M33Three.ReciprocalTwoBatchWideStage4443
public import EFL13.M33Three.ReciprocalTwoBatchDual663Done
public import EFL13.M33Three.ReciprocalTwoBatchEight50
public import EFL13.M33Three.ReciprocalTwoBatchLow544Done
public import EFL13.M33Three.ReciprocalTwoBatchDual553Done
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10
open EFL13Geometry EFL13Completion Finset Outside NineSplit
set_option maxHeartbeats 6000000
variable {Q : Family} {T : Line} {a b c : Fin 13}

structure Swap48Panels : Prop where
  reuse : SepPanel lev4 4 3 3
  mixed4 : ShortPanel 3 4 Ready332
  mixed5 : ShortPanel 3 5 Ready332
  mixed6 : ShortPanel 3 6 Ready332
  short5 : ShortPanel 2 5 Ready322
  short6 : ShortPanel 2 6 Ready322

private theorem shortSwap48 {j s : ℕ} {ready : Line → Family → Family → Family → Family → Prop}
    (p : ShortPanel j s ready) (q : LL.Space Q) (h : Centre60 Q T a b c)
    (hs : (Outside.away Q T).card = s) :
    ∀ A B C : Family, Row Tᶜ A → Row Tᶜ B → Row Tᶜ C →
    A ⊆ net Tᶜ (Outside.away Q T) → B ⊆ net Tᶜ (Outside.away Q T) →
    C ⊆ net Tᶜ (Outside.away Q T) → A.card = 3 → B.card = j → C.card = 2 →
    ready Tᶜ (Outside.away Q T) A B C := by
  have y : Tᶜ.card = 10 := by rw [card_compl,Fintype.card_fin,(mem_filter.mp h.mem).2]
  have sub (M) (m : M ∈ Outside.away Q T) := (mem_filter.mp (mem_filter.mp m).1).1
  have lin : Linear (Outside.away Q T) := fun M m N n => q.linear M (sub M m) N (sub N n)
  have out (M) (m : M ∈ Outside.away Q T) : M ⊆ Tᶜ ∧ M.card = 3 := by
    obtain ⟨mt,sz⟩ := mem_filter.mp m
    have d := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp sz)
    exact ⟨fun _ u => mem_compl.mpr (fun z => disjoint_left.mp d z u),(mem_filter.mp mt).2⟩
  exact p _ _ y lin out hs

private theorem casesSwap48 (p : Swap48Panels) (q : LL.Space Q) (cap : ∀ M ∈ Q, M.card ≤ 3)
    (t : count Q 3 = 15) : Covers16 Q Nine48.types := by
  intro T a b c h mem
  simp only [key16,Nine48.types,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨da,db,dc,s⟩|⟨da,db,dc,s⟩|⟨da,db,dc,s⟩|⟨da,db,dc,s⟩|⟨da,db,dc,s⟩|⟨da,db,dc,s⟩|⟨da,db,dc,s⟩|⟨da,db,dc,s⟩|⟨da,db,dc,s⟩
  · exact apply332 q cap h (by omega) dc (shortSwap48 p.mixed6 q h s)
  · exact apply444 q cap h da db dc (shortSwap48 p.mixed5 q h s)
  · exact apply322 q cap h (by omega) db dc (shortSwap48 p.short6 q h s)
  · exact apply332 q cap h (by omega) dc (shortSwap48 p.mixed5 q h s)
  · have ha := (rowLaw60 q h.mem (show a ∈ T by simp [h.shape])).2
    have hb := (rowLaw60 q h.mem (show b ∈ T by simp [h.shape])).2
    have hc := (rowLaw60 q h.mem (show c ∈ T by simp [h.shape])).2
    exact finishSep q cap h (by omega) (by omega) (by omega) stage4 p.reuse s (by omega) (by omega)
  · exact apply332 q cap h (by omega) dc (shortSwap48 p.mixed4 q h s)
  · exact sharedHigh q cap h (by omega) (by omega) (by omega) (by omega)
  · exact apply322 q cap h (by omega) db dc (shortSwap48 p.short5 q h s)
  · exact apply332 q cap h (by omega) dc (shortSwap48 p.mixed4 q h s)


theorem swap48 (lin : Linear Q) (sz : ∀ M ∈ Q, 2 ≤ M.card)
    (cap : ∀ M ∈ Q, M.card ≤ 3) (z : count Q 3 = 15)
    (u4 : SepPanel lev4 4 3 3)
    (y4 : Panel332 lev4) (y5 : Panel332 lev5) (y6 : Panel332 lev6)
    (w5 : Panel322 lev5) (w6 : Panel322 lev6) : Colorable Q := by
  have p : Swap48Panels := ⟨u4,shortPanel332 stage4 y4,shortPanel332 stage5 y5,
    shortPanel332 stage6 y6,shortPanel322 stage5 w5,shortPanel322 stage6 w6⟩
  obtain ⟨_,u,li,sm,top⟩ := fullLowShared lin sz cap (rfl : count Q 3 = count Q 3)
  have q : LL.Space (completion Q) := ⟨sm,li,covers_completion _⟩
  obtain ⟨D,x,y,v,h,m⟩ := Nine48.reduce48 li (u.trans z)
  exact of_completion (casesSwap48 p q top (u.trans z) D x y v h m)
end EFL13M33Three.QuadNine.Walk10


namespace EFL13M33Three.QuadNine.Walk10.Swap46
open EFL13Geometry EFL13Completion Finset Outside NineSplit
set_option maxHeartbeats 6000000
variable {Q : Family} {T : Line} {a b c : Fin 13}

private theorem short {j s : ℕ} {ready : Line → Family → Family → Family → Family → Prop}
    (p : ShortPanel j s ready) (q : LL.Space Q) (h : Centre60 Q T a b c)
    (hs : (Outside.away Q T).card = s) :
    ∀ A B C : Family, Row Tᶜ A → Row Tᶜ B → Row Tᶜ C →
    A ⊆ net Tᶜ (Outside.away Q T) → B ⊆ net Tᶜ (Outside.away Q T) →
    C ⊆ net Tᶜ (Outside.away Q T) → A.card = 3 → B.card = j → C.card = 2 →
    ready Tᶜ (Outside.away Q T) A B C := by
  have y : Tᶜ.card = 10 := by rw [card_compl,Fintype.card_fin,(mem_filter.mp h.mem).2]
  have sub (M) (m : M ∈ Outside.away Q T) := (mem_filter.mp (mem_filter.mp m).1).1
  have lin : Linear (Outside.away Q T) := fun M m N n => q.linear M (sub M m) N (sub N n)
  have out (M) (m : M ∈ Outside.away Q T) : M ⊆ Tᶜ ∧ M.card = 3 := by
    obtain ⟨mt,sz⟩ := mem_filter.mp m
    have d := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp sz)
    exact ⟨fun _ u => mem_compl.mpr (fun z => disjoint_left.mp d z u),(mem_filter.mp mt).2⟩
  exact p _ _ y lin out hs


theorem six (lin : Linear Q) (sz : ∀ M ∈ Q, 2 ≤ M.card)
    (cap : ∀ M ∈ Q, M.card ≤ 3) (z : count Q 3 = 16)
    (u4 : SepPanel lev4 4 3 3)
    (y4 : Panel332 lev4) (y5 : Panel332 lev5) (y6 : Panel332 lev6) : Colorable Q := by
  obtain ⟨_,u,li,sm,top⟩ := fullLowShared lin sz cap z
  have q : LL.Space (completion Q) := ⟨sm,li,covers_completion _⟩
  apply of_completion
  obtain ⟨E,i,j,k,h,mem⟩ := Thirteen46.reduce46 li u
  have sa := (rowLaw60 q h.mem (show i ∈ E by simp [h.shape])).2
  have sb := (rowLaw60 q h.mem (show j ∈ E by simp [h.shape])).2
  have sc := (rowLaw60 q h.mem (show k ∈ E by simp [h.shape])).2
  simp only [Thirteen46.types,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨da,db,dc,s⟩|⟨da,db,dc,s⟩|⟨da,db,dc,s⟩|⟨da,db,dc,s⟩|⟨da,db,dc,s⟩|⟨da,db,dc,s⟩|⟨da,db,dc,s⟩|⟨da,db,dc,s⟩|⟨da,db,dc,s⟩|⟨da,db,dc,s⟩|⟨da,db,dc,s⟩|⟨da,db,dc,s⟩|⟨da,db,dc,s⟩
  · exact apply444 q top h da db dc (short (shortPanel332 stage6 y6) q h s)
  · exact apply332 q top h (by omega) dc (short (shortPanel332 stage6 y6) q h s)
  · exact finishSep q top h (by omega) (by omega) (by omega) stage5 layerWide5433 s (by omega) (by omega)
  · exact apply332 q top h (by omega) dc (short (shortPanel332 stage5 y5) q h s)
  · exact finishSep q top h (by omega) (by omega) (by omega) stage4 layerWide4443 s (by omega) (by omega)
  · exact sharedHigh q top h (by omega) (by omega) (by omega) (by omega)
  · exact apply332 q top h (by omega) dc (short (shortPanel332 stage5 y5) q h s)
  · exact finishSep q top h (by omega) (by omega) (by omega) stage4 u4 s (by omega) (by omega)
  · exact apply332 q top h (by omega) dc (short (shortPanel332 stage4 y4) q h s)
  · exact sharedHigh q top h (by omega) (by omega) (by omega) (by omega)
  · exact sharedHigh q top h (by omega) (by omega) (by omega) (by omega)
  · exact sharedHigh q top h (by omega) (by omega) (by omega) (by omega)
  · exact low663 q top h da db dc s
end EFL13M33Three.QuadNine.Walk10.Swap46


namespace EFL13M33Three.QuadNine.Walk10.Swap50
open EFL13Geometry EFL13Completion Finset Outside NineSplit
set_option maxHeartbeats 6000000
variable {Q : Family} {T : Line} {a b c : Fin 13}

private theorem short {j s : ℕ} {ready : Line → Family → Family → Family → Family → Prop}
    (p : ShortPanel j s ready) (q : LL.Space Q) (h : Centre60 Q T a b c)
    (hs : (Outside.away Q T).card = s) :
    ∀ A B C : Family, Row Tᶜ A → Row Tᶜ B → Row Tᶜ C →
    A ⊆ net Tᶜ (Outside.away Q T) → B ⊆ net Tᶜ (Outside.away Q T) →
    C ⊆ net Tᶜ (Outside.away Q T) → A.card = 3 → B.card = j → C.card = 2 →
    ready Tᶜ (Outside.away Q T) A B C := by
  have y : Tᶜ.card = 10 := by rw [card_compl,Fintype.card_fin,(mem_filter.mp h.mem).2]
  have sub (M) (m : M ∈ Outside.away Q T) := (mem_filter.mp (mem_filter.mp m).1).1
  have lin : Linear (Outside.away Q T) := fun M m N n => q.linear M (sub M m) N (sub N n)
  have out (M) (m : M ∈ Outside.away Q T) : M ⊆ Tᶜ ∧ M.card = 3 := by
    obtain ⟨mt,sz⟩ := mem_filter.mp m
    have d := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp sz)
    exact ⟨fun _ u => mem_compl.mpr (fun z => disjoint_left.mp d z u),(mem_filter.mp mt).2⟩
  exact p _ _ y lin out hs


theorem six (lin : Linear Q) (sz : ∀ M ∈ Q, 2 ≤ M.card)
    (cap : ∀ M ∈ Q, M.card ≤ 3) (z : count Q 3 = 14)
    (y4 : Panel332 lev4) (y5 : Panel332 lev5)
    (w4 : Panel322 lev4) (w5 : Panel322 lev5) (w6 : Panel322 lev6) : Colorable Q := by
  obtain ⟨_,u,li,sm,top⟩ := fullLowShared lin sz cap z
  have q : LL.Space (completion Q) := ⟨sm,li,covers_completion _⟩
  apply of_completion
  obtain ⟨E,i,j,k,h,mem⟩|⟨H,F,r,l⟩ := Eight50.reduce50 li u
  case inr => exact Rest50.colorable r li l sm top
  simp only [Eight50.types,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨da,db,dc,s⟩|⟨da,db,dc,s⟩|⟨da,db,dc,s⟩|⟨da,db,dc,s⟩|⟨da,db,dc,s⟩|⟨da,db,dc,s⟩|⟨da,db,dc,s⟩|⟨da,db,dc,s⟩
  · exact apply322 q top h (by omega) db dc (short (shortPanel322 stage6 w6) q h s)
  · exact apply332 q top h (by omega) dc (short (shortPanel332 stage5 y5) q h s)
  · exact apply444 q top h da db dc (short (shortPanel332 stage4 y4) q h s)
  · exact apply322 q top h (by omega) db dc (short (shortPanel322 stage5 w5) q h s)
  · exact apply332 q top h (by omega) dc (short (shortPanel332 stage4 y4) q h s)
  · exact low544 q top h (by omega) db dc s
  · exact low553 q top h da db dc s
  · exact apply322 q top h (by omega) db dc (short (shortPanel322 stage4 w4) q h s)
end EFL13M33Three.QuadNine.Walk10.Swap50


namespace EFL13M33Three.QuadNine.Walk10
open EFL13Geometry EFL13Completion Finset Outside NineSplit
set_option maxHeartbeats 6000000

structure SevenSwapPanels : Prop where
  reuse : SepPanel lev4 4 3 3
  y4 : Panel332 lev4
  y5 : Panel332 lev5
  y6 : Panel332 lev6
  w4 : Panel322 lev4
  w5 : Panel322 lev5
  w6 : Panel322 lev6

theorem sevenSwap {Q : Family} (p : SevenSwapPanels) (lin : Linear Q)
    (sz : ∀ M ∈ Q, 2 ≤ M.card) (cap : ∀ M ∈ Q, M.card ≤ 3)
    (lo : 14 ≤ count Q 3) (hi : count Q 3 ≤ 16) : Colorable Q := by
  rcases (show count Q 3 = 14 ∨ count Q 3 = 15 ∨ count Q 3 = 16 by omega) with z|z|z
  · exact Swap50.six lin sz cap z p.y4 p.y5 p.w4 p.w5 p.w6
  · exact swap48 lin sz cap z p.reuse p.y4 p.y5 p.y6 p.w5 p.w6
  · exact Swap46.six lin sz cap z p.reuse p.y4 p.y5 p.y6
end EFL13M33Three.QuadNine.Walk10
