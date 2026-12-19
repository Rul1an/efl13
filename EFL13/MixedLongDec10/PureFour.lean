module
public import EFL13.MixedLongDec10.Bridge
public import EFL13.Outer.O56_51_1_4_0_0.Main
public import EFL13.MixedLongDec10.RowFour_0
public import EFL13.MixedLongDec10.RowFour_1
public import EFL13.MixedLongDec10.RowFour_2
public import EFL13.MixedLongDec10.RowFour_3
public import EFL13.MixedLongDec10.RowFour_4
public import EFL13.MixedLongDec10.RowFour_5
public import EFL13.MixedLongDec10.RowFour_6
public import EFL13.MixedLongDec10.RowFour_7
public import EFL13.MixedLongDec10.RowFour_8
public import EFL13.MixedLongDec10.RowFour_9
public import EFL13.MixedLongDec10.RowFour_10
@[expose] public section

namespace EFLMixedLong
open EFLOuter
open EFL13Geometry EFL13Completion Finset
theorem pureFourCounts {Q : Family} (cap : ∀ L ∈ Q, L.card ≤ 5)
    (five : count Q 5 = 0) (quads : count Q 4 = 4) :
    ∀ l, 3 ≤ l → count (Q.filter (4 ≤ ·.card)) l = (List.replicate 4 4).count l := by
  intro l _
  by_cases eq : l = 4
  · subst l
    have e : (Q.filter (4 ≤ ·.card)).filter (·.card = 4) = Q.filter (·.card = 4) := by
      ext L
      simp only [mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by omega⟩,h.2⟩⟩
    simpa [count,e] using quads
  have empty5 : Q.filter (·.card = 5) = ∅ := card_eq_zero.mp five
  have e : (Q.filter (4 ≤ ·.card)).filter (·.card = l) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro L h
    obtain ⟨ha,rfl⟩ := mem_filter.mp h
    obtain ⟨hq,sz⟩ := mem_filter.mp ha
    have := cap L hq
    have in5 : L ∈ Q.filter (·.card = 5) := mem_filter.mpr ⟨hq,by omega⟩
    simp [empty5] at in5
  simp [count,e,Ne.symm eq]

theorem fourQuadsOnly {Q : Family} (sz : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q)
    (cap : ∀ L ∈ Q, L.card ≤ 5) (five : count Q 5 = 0) (quads : count Q 4 = 4) : Colorable Q := by
  apply from_rows sz lin (pureFourCounts cap five quads) (by decide) EFLOuter.O56_51_1_4_0_0.T (by rfl)
  · intro i h
    change i < 4 at h
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    · exact EFLOuter.O56_51_1_4_0_0.level0
    · exact EFLOuter.O56_51_1_4_0_0.level1
    · exact EFLOuter.O56_51_1_4_0_0.level2
    · exact EFLOuter.O56_51_1_4_0_0.level3
  · intro c hc R szR lr shape
    change ((((c = 3483647990621240 ∨ c = 3694722020410248) ∨ c = 3941534454907918) ∨ ((c = 3589156022272540 ∨ c = 3976169087504391) ∨ c = 3589188226221360)) ∨ (((c = 3800268693438479 ∨ c = 3589156030844420) ∨ c = 3391263249008134) ∨ (c = 3391274001893383 ∨ c = 3800268701895686))) at hc
    rcases hc with ((((rfl | rfl) | rfl) | ((rfl | rfl) | rfl)) | (((rfl | rfl) | rfl) | (rfl | rfl)))
    · exact colour500 szR lr (shape.trans (by decide : (unpack 16 3483647990621240).toFinset = core500.toFinset))
    · exact colour501 szR lr (shape.trans (by decide : (unpack 16 3694722020410248).toFinset = core501.toFinset))
    · exact colour502 szR lr (shape.trans (by decide : (unpack 16 3941534454907918).toFinset = core502.toFinset))
    · exact colour503 szR lr (shape.trans (by decide : (unpack 16 3589156022272540).toFinset = core503.toFinset))
    · exact colour504 szR lr (shape.trans (by decide : (unpack 16 3976169087504391).toFinset = core504.toFinset))
    · exact colour505 szR lr (shape.trans (by decide : (unpack 16 3589188226221360).toFinset = core505.toFinset))
    · exact colour506 szR lr (shape.trans (by decide : (unpack 16 3800268693438479).toFinset = core506.toFinset))
    · exact colour507 szR lr (shape.trans (by decide : (unpack 16 3589156030844420).toFinset = core507.toFinset))
    · exact colour508 szR lr (shape.trans (by decide : (unpack 16 3391263249008134).toFinset = core508.toFinset))
    · exact colour509 szR lr (shape.trans (by decide : (unpack 16 3391274001893383).toFinset = core509.toFinset))
    · exact colour510 szR lr (shape.trans (by decide : (unpack 16 3800268701895686).toFinset = core510.toFinset))

end EFLMixedLong
