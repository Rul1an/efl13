module
public import EFL13.Outer.O55_47_7_0_1_0.Main
public import EFL13.Outer.O55_48_4_3_0_0.Main
public import EFL13.Outer.O55_50_2_2_1_0.Main
public import EFL13.Outer.O56_50_4_1_1_0.Main
public import EFL13.Outer.O56_51_1_4_0_0.Main
public import EFL13.Outer.O56_51_4_0_0_1.Main
public import EFL13.Outer.O57_50_6_0_1_0.Main
public import EFL13.Outer.O57_51_3_3_0_0.Main
public import EFL13.Outer.O58_51_5_2_0_0.Main
public import EFL13.Outer.O58_53_3_1_1_0.Main
public import EFL13.Outer.O59_51_7_1_0_0.Main
public import EFL13.Outer.O59_53_5_0_1_0.Main
public import EFL13.Outer.O59_54_2_3_0_0.Main
public import EFL13.Outer.O60_51_9_0_0_0.Main
public import EFL13.Outer.O60_54_4_2_0_0.Main
public import EFL13.Outer.O61_54_6_1_0_0.Main
public import EFL13.Outer.O61_56_4_0_1_0.Main
public import EFL13.Outer.O62_54_8_0_0_0.Main
public import EFL13.Outer.O62_57_3_2_0_0.Main
public import EFL13.Outer.O63_57_5_1_0_0.Main
@[expose] public section

namespace EFLOuter
open EFL13Geometry EFL13Completion

/-- Long-line multiplicities with complete coverage and colouring proofs. -/
inductive CertifiedProfile : ℕ → ℕ → ℕ → ℕ → Prop where
  | O55_47_7_0_1_0 : CertifiedProfile 7 0 1 0
  | O55_48_4_3_0_0 : CertifiedProfile 4 3 0 0
  | O55_50_2_2_1_0 : CertifiedProfile 2 2 1 0
  | O56_50_4_1_1_0 : CertifiedProfile 4 1 1 0
  | O56_51_1_4_0_0 : CertifiedProfile 1 4 0 0
  | O56_51_4_0_0_1 : CertifiedProfile 4 0 0 1
  | O57_50_6_0_1_0 : CertifiedProfile 6 0 1 0
  | O57_51_3_3_0_0 : CertifiedProfile 3 3 0 0
  | O58_51_5_2_0_0 : CertifiedProfile 5 2 0 0
  | O58_53_3_1_1_0 : CertifiedProfile 3 1 1 0
  | O59_51_7_1_0_0 : CertifiedProfile 7 1 0 0
  | O59_53_5_0_1_0 : CertifiedProfile 5 0 1 0
  | O59_54_2_3_0_0 : CertifiedProfile 2 3 0 0
  | O60_51_9_0_0_0 : CertifiedProfile 9 0 0 0
  | O60_54_4_2_0_0 : CertifiedProfile 4 2 0 0
  | O61_54_6_1_0_0 : CertifiedProfile 6 1 0 0
  | O61_56_4_0_1_0 : CertifiedProfile 4 0 1 0
  | O62_54_8_0_0_0 : CertifiedProfile 8 0 0 0
  | O62_57_3_2_0_0 : CertifiedProfile 3 2 0 0
  | O63_57_5_1_0_0 : CertifiedProfile 5 1 0 0

theorem color_of_certified {t q f s : ℕ} (p : CertifiedProfile t q f s)
    (Q : Family) (size : ∀ L ∈ Q, 2 ≤ L.card) (linear : Linear Q)
    (cap : ∀ L ∈ Q, L.card ≤ 6) (h3 : count Q 3 = t) (h4 : count Q 4 = q)
    (h5 : count Q 5 = f) (h6 : count Q 6 = s) : Colorable Q := by
  cases p with
  | O55_47_7_0_1_0 => exact EFLOuter.color_55_47_7_0_1 Q size linear h3 h4 h5 h6 cap
  | O55_48_4_3_0_0 => exact EFLOuter.color_55_48_4_3 Q size linear h3 h4 h5 h6 cap
  | O55_50_2_2_1_0 => exact EFLOuter.color_55_50_2_2_1 Q size linear h3 h4 h5 h6 cap
  | O56_50_4_1_1_0 => exact EFLOuter.color_56_50_4_1_1 Q size linear h3 h4 h5 h6 cap
  | O56_51_1_4_0_0 => exact EFLOuter.color_56_51_1_4 Q size linear h3 h4 h5 h6 cap
  | O56_51_4_0_0_1 => exact EFLOuter.color_56_51_4_0_0_1 Q size linear h3 h4 h5 h6 cap
  | O57_50_6_0_1_0 => exact EFLOuter.color_57_50_6_0_1 Q size linear h3 h4 h5 h6 cap
  | O57_51_3_3_0_0 => exact EFLOuter.color_57_51_3_3 Q size linear h3 h4 h5 h6 cap
  | O58_51_5_2_0_0 => exact EFLOuter.color_58_51_5_2 Q size linear h3 h4 h5 h6 cap
  | O58_53_3_1_1_0 => exact EFLOuter.color_58_53_3_1_1 Q size linear h3 h4 h5 h6 cap
  | O59_51_7_1_0_0 => exact EFLOuter.color_59_51_7_1 Q size linear h3 h4 h5 h6 cap
  | O59_53_5_0_1_0 => exact EFLOuter.color_59_53_5_0_1 Q size linear h3 h4 h5 h6 cap
  | O59_54_2_3_0_0 => exact EFLOuter.color_59_54_2_3 Q size linear h3 h4 h5 h6 cap
  | O60_51_9_0_0_0 => exact EFLOuter.color_60_51_9 Q size linear h3 h4 h5 h6 cap
  | O60_54_4_2_0_0 => exact EFLOuter.color_60_54_4_2 Q size linear h3 h4 h5 h6 cap
  | O61_54_6_1_0_0 => exact EFLOuter.color_61_54_6_1 Q size linear h3 h4 h5 h6 cap
  | O61_56_4_0_1_0 => exact EFLOuter.color_61_56_4_0_1 Q size linear h3 h4 h5 h6 cap
  | O62_54_8_0_0_0 => exact EFLOuter.color_62_54_8 Q size linear h3 h4 h5 h6 cap
  | O62_57_3_2_0_0 => exact EFLOuter.color_62_57_3_2 Q size linear h3 h4 h5 h6 cap
  | O63_57_5_1_0_0 => exact EFLOuter.color_63_57_5_1 Q size linear h3 h4 h5 h6 cap

end EFLOuter
