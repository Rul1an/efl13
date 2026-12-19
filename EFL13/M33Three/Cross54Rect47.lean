module
public meta import CrossMasks
public import EFL13.M33Three.LeafCrossRect
public import EFL13.M33Three.CrossData47
public import EFL13.M33Three.LeafCrossQuick
@[expose] public section
namespace EFL13M33Three.Cross.Grid.Rect47
set_option maxHeartbeats 0
set_option maxRecDepth 8192
crossTints 47 373 337 0 67
def base : List Nat := [1027, 1036, 49, 194, 5, 9, 65, 129, 257, 513, 6, 10, 18, 34, 258, 514, 20, 36, 68, 132, 260, 516, 24, 40, 72, 136, 264, 520, 80, 144, 272, 528, 1040, 96, 160, 288, 544, 1056, 320, 576, 1088, 384, 640, 1152, 768, 1280, 1536]
def edges : List Nat := [5, 9, 65, 129, 257, 513, 6, 10, 18, 34, 258, 514, 20, 36, 68, 132, 260, 516, 24, 40, 72, 136, 264, 520, 80, 144, 272, 528, 96, 160, 288, 544, 320, 576, 384, 640, 768]
def palette (e : Nat) : Tint := (if e < 520 then (if e < 129 then (if e < 36 then (if e < 18 then (if e < 9 then (if e < 6 then c4 else c10) else (if e < 10 then c5 else c11)) else (if e < 24 then (if e < 20 then c12 else c16) else (if e < 34 then c22 else c13))) else (if e < 68 then (if e < 49 then (if e < 40 then c17 else c23) else (if e < 65 then c2 else c6)) else (if e < 80 then (if e < 72 then c18 else c24) else (if e < 96 then c28 else c33)))) else (if e < 260 then (if e < 160 then (if e < 136 then (if e < 132 then c7 else c19) else (if e < 144 then c25 else c29)) else (if e < 257 then (if e < 194 then c34 else c3) else (if e < 258 then c8 else c14))) else (if e < 320 then (if e < 272 then (if e < 264 then c20 else c26) else (if e < 288 then c30 else c35)) else (if e < 513 then (if e < 384 then c38 else c41) else (if e < 514 then c9 else (if e < 516 then c15 else c21)))))) else (if e < 2056 then (if e < 1040 then (if e < 640 then (if e < 544 then (if e < 528 then c27 else c31) else (if e < 576 then c36 else c39)) else (if e < 1027 then (if e < 768 then c42 else c44) else (if e < 1036 then c0 else c1))) else (if e < 1280 then (if e < 1088 then (if e < 1056 then c32 else c37) else (if e < 1152 then c40 else c43)) else (if e < 2049 then (if e < 1536 then c45 else c46) else (if e < 2050 then c47 else (if e < 2052 then c48 else c49))))) else (if e < 4098 then (if e < 2176 then (if e < 2080 then (if e < 2064 then c50 else c51) else (if e < 2112 then c52 else c53)) else (if e < 2560 then (if e < 2304 then c54 else c55) else (if e < 4097 then c56 else c57))) else (if e < 4128 then (if e < 4104 then (if e < 4100 then c58 else c59) else (if e < 4112 then c60 else c61)) else (if e < 4224 then (if e < 4160 then c62 else c63) else (if e < 4352 then c64 else (if e < 4608 then c65 else c66)))))))
theorem spots : (views palette base).all (pointTest 337) := by decide +kernel
theorem rectCut {n : Nat} {xs ys : List Nat} (k : Nat)
    (h₁ : rect n (xs.take k) ys) (h₂ : rect n (xs.drop k) ys) : rect n xs ys := by
  simp only [rect, crossCheck, Bool.and_eq_true_iff] at h₁ h₂ ⊢
  refine ⟨h₁.1, h₁.2.1, ?_⟩
  have ha := h₁.2.2
  have hb := h₂.2.2
  rw [← List.take_append_drop k xs, List.all_append, Bool.and_eq_true_iff]
  exact ⟨ha, hb⟩

theorem tabel4_3 : Quick.rectQ 337 palette edges 4 3 = true := by decide +kernel
theorem block0 : rect 337 ((masksFor 337 palette edges 4).take 702) (masksFor 337 palette edges 3) := Quick.rect_part (l := 4) (fun _ h => (List.mem_of_mem_take h)) tabel4_3
theorem block1 : rect 337 (((masksFor 337 palette edges 4).drop 702).take 702) (masksFor 337 palette edges 3) := Quick.rect_part (l := 4) (fun _ h => (List.mem_of_mem_drop (List.mem_of_mem_take h))) tabel4_3
theorem block2 : rect 337 (((masksFor 337 palette edges 4).drop 702).drop 702) (masksFor 337 palette edges 3) := Quick.rect_part (l := 4) (fun _ h => (List.mem_of_mem_drop (List.mem_of_mem_drop h))) tabel4_3
theorem ok : rect 337 (masksFor 337 palette edges 4) (masksFor 337 palette edges 3) := by
  apply rectCut 702
  · exact block0
  apply rectCut 702
  · exact block1
  · exact block2
theorem valid : Cleared 4 3 base edges := clear palette ok spots
end EFL13M33Three.Cross.Grid.Rect47
