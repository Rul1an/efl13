module
public import EFL13.M33Three.ReciprocalTwoBatchDegreeCuts
public import EFL13.M33Three.ReciprocalTwoBatchFinish50
public import EFL13.M33Three.ReciprocalTwoBatchLong333
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10
open EFL13Geometry EFL13Completion Finset Outside NineSplit
set_option maxHeartbeats 6000000
variable {Q : Family} {T : Line} {a b c : Fin 13}


def ShortPanel (j s : ℕ) (ready : Line → Family → Family → Family → Family → Prop) : Prop :=
  ∀ (Y : Line) (D : Family), Y.card = 10 → Linear D →
    (∀ M ∈ D, M ⊆ Y ∧ M.card = 3) → D.card = s →
    ∀ A B C : Family, Row Y A → Row Y B → Row Y C →
    A ⊆ net Y D → B ⊆ net Y D → C ⊆ net Y D →
    A.card = 3 → B.card = j → C.card = 2 → ready Y D A B C

structure TwelvePanels : Prop where
  square2 : Panel333 lev2
  square3 : Panel333 lev3
  square4 : Panel333 lev4
  square5 : Panel333 lev5
  square6 : Panel333 lev6
  mixed3 : ShortPanel 3 3 Ready332
  mixed4 : ShortPanel 3 4 Ready332
  mixed5 : ShortPanel 3 5 Ready332
  mixed6 : ShortPanel 3 6 Ready332
  short4 : ShortPanel 2 4 Ready322
  short5 : ShortPanel 2 5 Ready322
  short6 : ShortPanel 2 6 Ready322

private theorem shortRows {j s : ℕ} {ready : Line → Family → Family → Family → Family → Prop}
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

theorem exceptional50 (lin : Linear Q) (sz : ∀ M ∈ Q, 2 ≤ M.card)
    (cap : ∀ M ∈ Q, M.card ≤ 3) (t : count Q 3 = 14)
    (no : ¬ HasCentreType Q good50) : Colorable Q := by
  obtain ⟨H,F,r,z⟩ := reduce50 lin t no
  exact Rest50.colorable r lin z sz cap

private theorem handlemixed16 (p : TwelvePanels) (q : LL.Space Q) (cap : ∀ M ∈ Q, M.card ≤ 3)
    : Covers16 Q mixed16 := by
  intro T a b c h mem
  simp only [key16,mixed16,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨da,db,dc,s⟩|⟨da,db,dc,s⟩|⟨da,db,dc,s⟩|⟨da,db,dc,s⟩
  · exact apply332 q cap h (by omega) dc (shortRows p.mixed6 q h s)
  · exact apply332 q cap h (by omega) dc (shortRows p.mixed5 q h s)
  · exact apply332 q cap h (by omega) dc (shortRows p.mixed4 q h s)
  · exact apply332 q cap h (by omega) dc (shortRows p.mixed3 q h s)

private theorem handlelong16 (p : TwelvePanels) (q : LL.Space Q) (cap : ∀ M ∈ Q, M.card ≤ 3)
    : Covers16 Q long16 := by
  intro T a b c h mem
  simp only [key16,long16,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨da,db,dc,s⟩|⟨da,db,dc,s⟩|⟨da,db,dc,s⟩
  · exact apply333 stage4 p.square4 q cap h s dc
  · exact apply333 stage3 p.square3 q cap h s dc
  · exact apply333 stage2 p.square2 q cap h s dc

private theorem handlegood48 (p : TwelvePanels) (q : LL.Space Q) (cap : ∀ M ∈ Q, M.card ≤ 3)
    (t : count Q 3 = 15) : Covers16 Q good48 := by
  intro T a b c h mem
  simp only [key16,good48,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨da,db,dc,s⟩|⟨da,db,dc,s⟩|⟨da,db,dc,s⟩|⟨da,db,dc,s⟩|⟨da,db,dc,s⟩|⟨da,db,dc,s⟩|⟨da,db,dc,s⟩|⟨da,db,dc,s⟩|⟨da,db,dc,s⟩|⟨da,db,dc,s⟩|⟨da,db,dc,s⟩
  · exact apply332 q cap h (by omega) dc (shortRows p.mixed6 q h s)
  · exact apply333 stage5 p.square5 q cap h s dc
  · exact apply322 q cap h (by omega) db dc (shortRows p.short6 q h s)
  · exact apply332 q cap h (by omega) dc (shortRows p.mixed5 q h s)
  · exact apply333 stage4 p.square4 q cap h s dc
  · exact apply332 q cap h (by omega) dc (shortRows p.mixed4 q h s)
  · exact apply333 stage3 p.square3 q cap h s dc
  · exact sharedHigh q cap h (by omega) (by omega) (by omega) (by omega)
  · exact apply322 q cap h (by omega) db dc (shortRows p.short5 q h s)
  · exact apply332 q cap h (by omega) dc (shortRows p.mixed4 q h s)
  · exact apply333 stage3 p.square3 q cap h s dc

private theorem handlegood50 (p : TwelvePanels) (q : LL.Space Q) (cap : ∀ M ∈ Q, M.card ≤ 3)
    : Covers16 Q good50 := by
  intro T a b c h mem
  simp only [key16,good50,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨da,db,dc,s⟩|⟨da,db,dc,s⟩|⟨da,db,dc,s⟩|⟨da,db,dc,s⟩|⟨da,db,dc,s⟩|⟨da,db,dc,s⟩|⟨da,db,dc,s⟩|⟨da,db,dc,s⟩|⟨da,db,dc,s⟩|⟨da,db,dc,s⟩|⟨da,db,dc,s⟩
  · exact apply322 q cap h (by omega) db dc (shortRows p.short6 q h s)
  · exact apply332 q cap h (by omega) dc (shortRows p.mixed5 q h s)
  · exact apply333 stage4 p.square4 q cap h s dc
  · exact apply322 q cap h (by omega) db dc (shortRows p.short5 q h s)
  · exact apply332 q cap h (by omega) dc (shortRows p.mixed4 q h s)
  · exact apply333 stage3 p.square3 q cap h s dc
  · exact apply332 q cap h (by omega) dc (shortRows p.mixed3 q h s)
  · exact apply333 stage2 p.square2 q cap h s dc
  · exact apply322 q cap h (by omega) db dc (shortRows p.short4 q h s)
  · exact apply332 q cap h (by omega) dc (shortRows p.mixed3 q h s)
  · exact apply333 stage2 p.square2 q cap h s dc

theorem threeEven (p : TwelvePanels) (lin : Linear Q) (sz : ∀ M ∈ Q, 2 ≤ M.card)
    (cap : ∀ M ∈ Q, M.card ≤ 3) (lo : 14 ≤ count Q 3) (hi : count Q 3 ≤ 16) :
    Colorable Q := by
  obtain ⟨_,u,li,sm,top⟩ := fullLowShared lin sz cap (rfl : count Q 3 = count Q 3)
  have q : LL.Space (completion Q) := ⟨sm,li,covers_completion _⟩
  rcases (show count Q 3 = 14 ∨ count Q 3 = 15 ∨ count Q 3 = 16 by omega) with z|z|z
  · apply of_completion
    by_cases good : HasCentreType (completion Q) good50
    · obtain ⟨D,x,y,v,h,m⟩ := good
      exact handlegood50 p q top D x y v h m
    exact exceptional50 li sm top (u.trans z) good
  · obtain ⟨D,x,y,v,h,m⟩ := reduce48 li (u.trans z)
    exact of_completion (handlegood48 p q top (u.trans z) D x y v h m)
  exact sixteenFromShared lin sz cap z p.square4 p.square5 p.square6
    (handlemixed16 p q top) (handlelong16 p q top)
end EFL13M33Three.QuadNine.Walk10
