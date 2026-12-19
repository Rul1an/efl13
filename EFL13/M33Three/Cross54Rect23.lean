module
public meta import CrossMasks
public import EFL13.M33Three.LeafCrossRect
public import EFL13.M33Three.CrossData23
public import EFL13.M33Three.LeafCrossQuick
@[expose] public section
namespace EFL13M33Three.Cross.Grid.Rect23
set_option maxHeartbeats 0
set_option maxRecDepth 8192
crossTints 23 357 328 0 67
def base : List Nat := [1033, 7, 50, 196, 17, 33, 65, 129, 257, 513, 10, 66, 130, 258, 514, 1026, 12, 20, 36, 260, 516, 1028, 24, 40, 72, 136, 264, 520, 80, 144, 272, 528, 1040, 96, 160, 288, 544, 1056, 320, 576, 1088, 384, 640, 1152, 768, 1280, 1536]
def edges : List Nat := [17, 33, 65, 129, 257, 513, 10, 66, 130, 258, 514, 12, 20, 36, 260, 516, 24, 40, 72, 136, 264, 520, 80, 144, 272, 528, 96, 160, 288, 544, 320, 576, 384, 640, 768]
def palette (e : Nat) : Tint := (if e < 528 then (if e < 130 then (if e < 40 then (if e < 20 then (if e < 12 then (if e < 10 then c1 else c10) else (if e < 17 then c16 else c4)) else (if e < 33 then (if e < 24 then c17 else c22) else (if e < 36 then c5 else c18))) else (if e < 72 then (if e < 65 then (if e < 50 then c23 else c2) else (if e < 66 then c6 else c11)) else (if e < 96 then (if e < 80 then c24 else c28) else (if e < 129 then c33 else c7)))) else (if e < 264 then (if e < 196 then (if e < 144 then (if e < 136 then c12 else c25) else (if e < 160 then c29 else c34)) else (if e < 258 then (if e < 257 then c3 else c8) else (if e < 260 then c13 else c19))) else (if e < 384 then (if e < 288 then (if e < 272 then c26 else c30) else (if e < 320 then c35 else c38)) else (if e < 514 then (if e < 513 then c41 else c9) else (if e < 516 then c14 else (if e < 520 then c20 else c27)))))) else (if e < 2056 then (if e < 1040 then (if e < 768 then (if e < 576 then (if e < 544 then c31 else c36) else (if e < 640 then c39 else c42)) else (if e < 1028 then (if e < 1026 then c44 else c15) else (if e < 1033 then c21 else c0))) else (if e < 1280 then (if e < 1088 then (if e < 1056 then c32 else c37) else (if e < 1152 then c40 else c43)) else (if e < 2049 then (if e < 1536 then c45 else c46) else (if e < 2050 then c47 else (if e < 2052 then c48 else c49))))) else (if e < 4098 then (if e < 2176 then (if e < 2080 then (if e < 2064 then c50 else c51) else (if e < 2112 then c52 else c53)) else (if e < 2560 then (if e < 2304 then c54 else c55) else (if e < 4097 then c56 else c57))) else (if e < 4128 then (if e < 4104 then (if e < 4100 then c58 else c59) else (if e < 4112 then c60 else c61)) else (if e < 4224 then (if e < 4160 then c62 else c63) else (if e < 4352 then c64 else (if e < 4608 then c65 else c66)))))))
theorem spots : (views palette base).all (pointTest 328) := by decide +kernel
theorem rectCut {n : Nat} {xs ys : List Nat} (k : Nat)
    (h₁ : rect n (xs.take k) ys) (h₂ : rect n (xs.drop k) ys) : rect n xs ys := by
  simp only [rect, crossCheck, Bool.and_eq_true_iff] at h₁ h₂ ⊢
  refine ⟨h₁.1, h₁.2.1, ?_⟩
  have ha := h₁.2.2
  have hb := h₂.2.2
  rw [← List.take_append_drop k xs, List.all_append, Bool.and_eq_true_iff]
  exact ⟨ha, hb⟩

theorem tabel4_3 : Quick.rectQ 328 palette edges 4 3 = true := by decide +kernel
theorem block0 : rect 328 ((masksFor 328 palette edges 4).take 794) (masksFor 328 palette edges 3) := Quick.rect_part (l := 4) (fun _ h => (List.mem_of_mem_take h)) tabel4_3
theorem block1 : rect 328 ((masksFor 328 palette edges 4).drop 794) (masksFor 328 palette edges 3) := Quick.rect_part (l := 4) (fun _ h => (List.mem_of_mem_drop h)) tabel4_3
theorem ok : rect 328 (masksFor 328 palette edges 4) (masksFor 328 palette edges 3) := by
  apply rectCut 794
  · exact block0
  · exact block1
theorem valid : Cleared 4 3 base edges := clear palette ok spots
end EFL13M33Three.Cross.Grid.Rect23
