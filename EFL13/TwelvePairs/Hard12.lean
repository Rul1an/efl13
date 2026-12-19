module
public import EFL13.M31Three.Models
public import EFL13.TwelvePairs.Extensions
@[expose] public section
namespace EFLTwelvePairs.Hard12
open Finset EFL13Geometry EFLRestColours EFLM36Census EFLM31Three.Models EFLM36Star EFLMask
attribute [local instance 2500] Finset.decidableDforallFinset
variable {k : Nat} [Regime k]
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def outside : List Nat := [192, 320, 384, 576, 640, 768, 1088, 1152, 1280, 1536, 2112, 2176, 2304, 2560, 3072, 4160, 4224, 4352, 4608, 5120, 6144]
def invalid : List Nat := [6, 24, 33, 40, 48, 65, 66, 68, 72, 80, 96, 129, 130, 132, 136, 144, 160, 257, 258, 260, 264, 272, 288, 513, 514, 516, 520, 528, 544, 1025, 1026, 1028, 1032, 1040, 1056, 2049, 2050, 2052, 2056, 2064, 2080, 4097, 4098, 4100, 4104, 4112, 4128]
omit [Regime k] in
theorem t0 : Under k (rawFamily key12) (insert (decode 13 6) (rawFamily key12)) := under_row 1 {3} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem t1 : Under k (rawFamily key12) (insert (decode 13 24) (rawFamily key12)) := under_odd (by decide +kernel)
omit [Regime k] in
theorem t2 : Under k (rawFamily key12) (insert (decode 13 33) (rawFamily key12)) := under_row 0 {3} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
omit [Regime k] in
theorem t3 : Under k (rawFamily key12) (insert (decode 13 40) (rawFamily key12)) := under_row 1 {5} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
omit [Regime k] in
theorem t4 : Under k (rawFamily key12) (insert (decode 13 48) (rawFamily key12)) := under_row 1 {5} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
omit [Regime k] in
theorem t5 : Under k (rawFamily key12) (insert (decode 13 65) (rawFamily key12)) := under_row 0 {3} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
omit [Regime k] in
theorem t6 : Under k (rawFamily key12) (insert (decode 13 66) (rawFamily key12)) := under_row 1 {3} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
omit [Regime k] in
theorem t7 : Under k (rawFamily key12) (insert (decode 13 68) (rawFamily key12)) := under_row 2 {3} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem t8 : Under k (rawFamily key12) (insert (decode 13 72) (rawFamily key12)) := under_odd (by decide +kernel)
theorem t9 : Under k (rawFamily key12) (insert (decode 13 80) (rawFamily key12)) := under_odd (by decide +kernel)
omit [Regime k] in
theorem t10 : Under k (rawFamily key12) (insert (decode 13 96) (rawFamily key12)) := under_row 1 {5} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
omit [Regime k] in
theorem t11 : Under k (rawFamily key12) (insert (decode 13 129) (rawFamily key12)) := under_row 0 {3} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
omit [Regime k] in
theorem t12 : Under k (rawFamily key12) (insert (decode 13 130) (rawFamily key12)) := under_row 1 {3} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
omit [Regime k] in
theorem t13 : Under k (rawFamily key12) (insert (decode 13 132) (rawFamily key12)) := under_row 2 {3} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem t14 : Under k (rawFamily key12) (insert (decode 13 136) (rawFamily key12)) := under_odd (by decide +kernel)
theorem t15 : Under k (rawFamily key12) (insert (decode 13 144) (rawFamily key12)) := under_odd (by decide +kernel)
omit [Regime k] in
theorem t16 : Under k (rawFamily key12) (insert (decode 13 160) (rawFamily key12)) := under_row 1 {5} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
omit [Regime k] in
theorem t17 : Under k (rawFamily key12) (insert (decode 13 257) (rawFamily key12)) := under_row 0 {3} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
omit [Regime k] in
theorem t18 : Under k (rawFamily key12) (insert (decode 13 258) (rawFamily key12)) := under_row 1 {3} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
omit [Regime k] in
theorem t19 : Under k (rawFamily key12) (insert (decode 13 260) (rawFamily key12)) := under_row 2 {3} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem t20 : Under k (rawFamily key12) (insert (decode 13 264) (rawFamily key12)) := under_odd (by decide +kernel)
theorem t21 : Under k (rawFamily key12) (insert (decode 13 272) (rawFamily key12)) := under_odd (by decide +kernel)
omit [Regime k] in
theorem t22 : Under k (rawFamily key12) (insert (decode 13 288) (rawFamily key12)) := under_row 1 {5} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
omit [Regime k] in
theorem t23 : Under k (rawFamily key12) (insert (decode 13 513) (rawFamily key12)) := under_row 0 {3} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
omit [Regime k] in
theorem t24 : Under k (rawFamily key12) (insert (decode 13 514) (rawFamily key12)) := under_row 1 {3} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
omit [Regime k] in
theorem t25 : Under k (rawFamily key12) (insert (decode 13 516) (rawFamily key12)) := under_row 2 {3} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem t26 : Under k (rawFamily key12) (insert (decode 13 520) (rawFamily key12)) := under_odd (by decide +kernel)
theorem t27 : Under k (rawFamily key12) (insert (decode 13 528) (rawFamily key12)) := under_odd (by decide +kernel)
omit [Regime k] in
theorem t28 : Under k (rawFamily key12) (insert (decode 13 544) (rawFamily key12)) := under_row 1 {5} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
omit [Regime k] in
theorem t29 : Under k (rawFamily key12) (insert (decode 13 1025) (rawFamily key12)) := under_row 0 {3} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
omit [Regime k] in
theorem t30 : Under k (rawFamily key12) (insert (decode 13 1026) (rawFamily key12)) := under_row 1 {3} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
omit [Regime k] in
theorem t31 : Under k (rawFamily key12) (insert (decode 13 1028) (rawFamily key12)) := under_row 2 {3} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem t32 : Under k (rawFamily key12) (insert (decode 13 1032) (rawFamily key12)) := under_odd (by decide +kernel)
theorem t33 : Under k (rawFamily key12) (insert (decode 13 1040) (rawFamily key12)) := under_odd (by decide +kernel)
omit [Regime k] in
theorem t34 : Under k (rawFamily key12) (insert (decode 13 1056) (rawFamily key12)) := under_row 1 {5} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
omit [Regime k] in
theorem t35 : Under k (rawFamily key12) (insert (decode 13 2049) (rawFamily key12)) := under_row 0 {3} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
omit [Regime k] in
theorem t36 : Under k (rawFamily key12) (insert (decode 13 2050) (rawFamily key12)) := under_row 1 {3} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
omit [Regime k] in
theorem t37 : Under k (rawFamily key12) (insert (decode 13 2052) (rawFamily key12)) := under_row 2 {3} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem t38 : Under k (rawFamily key12) (insert (decode 13 2056) (rawFamily key12)) := under_odd (by decide +kernel)
theorem t39 : Under k (rawFamily key12) (insert (decode 13 2064) (rawFamily key12)) := under_odd (by decide +kernel)
omit [Regime k] in
theorem t40 : Under k (rawFamily key12) (insert (decode 13 2080) (rawFamily key12)) := under_row 1 {5} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
omit [Regime k] in
theorem t41 : Under k (rawFamily key12) (insert (decode 13 4097) (rawFamily key12)) := under_row 0 {3} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
omit [Regime k] in
theorem t42 : Under k (rawFamily key12) (insert (decode 13 4098) (rawFamily key12)) := under_row 1 {3} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
omit [Regime k] in
theorem t43 : Under k (rawFamily key12) (insert (decode 13 4100) (rawFamily key12)) := under_row 2 {3} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem t44 : Under k (rawFamily key12) (insert (decode 13 4104) (rawFamily key12)) := under_odd (by decide +kernel)
theorem t45 : Under k (rawFamily key12) (insert (decode 13 4112) (rawFamily key12)) := under_odd (by decide +kernel)
omit [Regime k] in
theorem t46 : Under k (rawFamily key12) (insert (decode 13 4128) (rawFamily key12)) := under_row 1 {5} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem touched : ∀ e ∈ invalid, Under k (rawFamily key12) (insert (decode 13 e) (rawFamily key12)) := by
  apply mem_every
  exact ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30,t31,t32,t33,t34,t35,t36,t37,t38,t39,t40,t41,t42,t43,t44,t45,t46,True.intro⟩
end EFLTwelvePairs.Hard12
