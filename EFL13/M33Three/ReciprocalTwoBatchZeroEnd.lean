module
public import EFL13.M33Three.ReciprocalTwoBatchZeroBoard
public import EFL13.M33Three.ReciprocalTwoBatchZeroSolve
public import EFL13.M33Three.ReciprocalTwoBatchWide17
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10
open EFL13Geometry EFL13Completion Finset Outside NineSplit
set_option maxHeartbeats 6000000

variable {Q : Family} {T : Line} {a b c : Fin 13}

theorem close666 (q : LL.Space Q) (cap : ∀ M ∈ Q, M.card ≤ 3) (h : Centre60 Q T a b c)
    (da : degree Q a = 6) (db : degree Q b = 6) (dc : degree Q c = 6)
    (one : (Outside.away Q T).card = 1) : Colorable Q := by
  have y : Tᶜ.card = 10 := by rw [card_compl,Fintype.card_fin,(mem_filter.mp h.mem).2]
  have row (x) (xt : x ∈ T) : row60 Q T x ⊆ net Tᶜ ∅ := by
    intro e he
    refine netPairEmpty (Q:=Q) ?_ ((rowLaw60 q h.mem xt).1.size e he)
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
  obtain ⟨g,w,f,e,i⟩ := pullEmpty Empty44.solved y ra rb rc (row a ha) (row b hb) (row c hc)
    (by omega) (by omega) (by omega)
  exact zeroSolve q cap h da db dc one g w f e i

def slim17 : List Shape60 := [(5,5,3,6),(6,5,3,5),(6,6,3,4)]

theorem onlyThree17 (p : WideTables17) (lin : Linear Q) (sz : ∀ M ∈ Q, 2 ≤ M.card)
    (cap : ∀ M ∈ Q, M.card ≤ 3) (t : count Q 3 = 17) (bad : ¬ Colorable Q) :
    ∃ T a b c, Centre60 (completion Q) T a b c ∧
      (degree (completion Q) a,degree (completion Q) b,degree (completion Q) c,
        (Outside.away (completion Q) T).card) ∈ slim17 := by
  obtain ⟨D,x,y,z,h,m⟩ := afterWide17 p lin sz cap t bad
  refine ⟨D,x,y,z,h,?_⟩
  simp only [rest17,slim17,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at m ⊢
  rcases m with i|i|i|⟨da,db,dc,one⟩
  · exact .inl i
  · exact .inr (.inl i)
  · exact .inr (.inr i)
  obtain ⟨_,_,li,sm,top⟩ := fullLow17 lin sz cap t
  exact (bad (of_completion (close666 ⟨sm,li,covers_completion _⟩ top h da db dc one))).elim
end EFL13M33Three.QuadNine.Walk10
