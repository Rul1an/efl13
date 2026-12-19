module
public import EFL13.M33Three.ReciprocalTwoBatchKeep444
public import EFL13.M33Three.ReciprocalTwoBatchSwapGeo
public import EFL13.M33Three.ReciprocalTwoBatchExchange444
public import EFL13.M33Three.ReciprocalTwoBatchNeonPaint444
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10
open EFL13Geometry EFL13Completion Finset Outside NineSplit NineSplit.Swap444
set_option maxHeartbeats 5500000
variable {Q : Family} {T : Line} {a b c : Fin 13}

theorem apply444 (q : LL.Space Q) (cap : ∀ L ∈ Q, L.card ≤ 3) (h : Centre60 Q T a b c)
    (da : degree Q a = 4) (db : degree Q b = 4) (dc : degree Q c = 4)
    (bank : ∀ A B C : Family, Row Tᶜ A → Row Tᶜ B → Row Tᶜ C →
      A ⊆ net Tᶜ (Outside.away Q T) → B ⊆ net Tᶜ (Outside.away Q T) →
      C ⊆ net Tᶜ (Outside.away Q T) → A.card = 3 → B.card = 3 → C.card = 2 →
      Ready332 Tᶜ (Outside.away Q T) A B C) : Colorable Q := by
  obtain ⟨U,mu,K,eq,sub,inside,small,f,pf,lo⟩ := keep444 q cap h da db dc bank
  obtain ⟨w,wt,pair⟩ := findW q cap h dc
  have ct : c ∈ T := by simp [h.shape]
  have size : 2 ≤ Tᶜ.card := by rw [card_compl,Fintype.card_fin,(mem_filter.mp h.mem).2]; decide
  obtain ⟨v,vt,wv,g,pg,low⟩ := exchange444 q cap sub inside small size wt
    (fun e => mem_compl.mp e ct) pair pf lo
  obtain ⟨A,B,P,oa,ob,ou,op,sa,sb,su,sp,di,wu,wp,cover⟩ := geometry q cap h da db dc mu wt pair
  rw [← eq] at cover
  have out : ∀ x ∈ A ∪ B ∪ (U \ T) ∪ P ∪ ({w,v} : Line), x ≠ a ∧ x ≠ b ∧ x ≠ c := by
    intro x m
    have both : ({w,v} : Line) ⊆ Tᶜ := insert_subset wt (singleton_subset_iff.mpr vt)
    have i : x ∈ Tᶜ := union_subset (union_subset (union_subset (union_subset oa ob) ou) op) both m
    simpa [h.shape] using mem_compl.mp i
  obtain ⟨r,pr,highs⟩ := paintFamily h.ab h.ac h.bc out sa sb su sp di wu wp wv
  apply layLowHigh pg low pr highs
  intro L l
  rcases mem_union.mp (cover l) with left|right
  · rcases mem_insert.mp left with e|m
    · exact mem_union_left _ (mem_insert.mpr (.inl e))
    by_cases miss : L = ({w,v} : Line)
    · exact mem_union_right _ (mem_union_right _ (mem_singleton.mpr miss))
    exact mem_union_left _ (mem_insert.mpr (.inr (mem_erase.mpr ⟨miss,m⟩)))
  exact mem_union_right _ (mem_union_left _ right)
end EFL13M33Three.QuadNine.Walk10
