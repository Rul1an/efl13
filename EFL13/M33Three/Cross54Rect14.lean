module
public meta import CrossMasks
public import EFL13.M33Three.LeafCrossRect
public import EFL13.M33Three.CrossData14
public import EFL13.M33Three.LeafCrossQuick
@[expose] public section
namespace EFL13M33Three.Cross.Grid.Rect14
set_option maxHeartbeats 0
set_option maxRecDepth 8192
crossTints 14 367 326 0 67
def base : List Nat := [1027, 13, 112, 896, 17, 33, 65, 129, 257, 513, 6, 10, 18, 34, 66, 130, 258, 514, 20, 36, 68, 132, 260, 516, 1028, 24, 40, 72, 136, 264, 520, 1032, 144, 272, 528, 1040, 160, 288, 544, 1056, 192, 320, 576, 1088, 1152, 1280, 1536]
def edges : List Nat := [17, 33, 65, 129, 257, 513, 6, 10, 18, 34, 66, 130, 258, 514, 20, 36, 68, 132, 260, 516, 24, 40, 72, 136, 264, 520, 144, 272, 528, 160, 288, 544, 192, 320, 576]
def palette (e : Nat) : Tint := (if e < 520 then (if e < 129 then (if e < 34 then (if e < 18 then (if e < 13 then (if e < 10 then c10 else c11) else (if e < 17 then c1 else c4)) else (if e < 24 then (if e < 20 then c12 else c18) else (if e < 33 then c25 else c5))) else (if e < 66 then (if e < 40 then (if e < 36 then c13 else c19) else (if e < 65 then c26 else c6)) else (if e < 72 then (if e < 68 then c14 else c20) else (if e < 112 then c27 else c2)))) else (if e < 258 then (if e < 144 then (if e < 132 then (if e < 130 then c7 else c15) else (if e < 136 then c21 else c28)) else (if e < 192 then (if e < 160 then c32 else c36) else (if e < 257 then c40 else c8))) else (if e < 288 then (if e < 264 then (if e < 260 then c16 else c22) else (if e < 272 then c29 else c33)) else (if e < 513 then (if e < 320 then c37 else c41) else (if e < 514 then c9 else (if e < 516 then c17 else c23)))))) else (if e < 2056 then (if e < 1040 then (if e < 896 then (if e < 544 then (if e < 528 then c30 else c34) else (if e < 576 then c38 else c42)) else (if e < 1028 then (if e < 1027 then c3 else c0) else (if e < 1032 then c24 else c31))) else (if e < 1280 then (if e < 1088 then (if e < 1056 then c35 else c39) else (if e < 1152 then c43 else c44)) else (if e < 2049 then (if e < 1536 then c45 else c46) else (if e < 2050 then c47 else (if e < 2052 then c48 else c49))))) else (if e < 4098 then (if e < 2176 then (if e < 2080 then (if e < 2064 then c50 else c51) else (if e < 2112 then c52 else c53)) else (if e < 2560 then (if e < 2304 then c54 else c55) else (if e < 4097 then c56 else c57))) else (if e < 4128 then (if e < 4104 then (if e < 4100 then c58 else c59) else (if e < 4112 then c60 else c61)) else (if e < 4224 then (if e < 4160 then c62 else c63) else (if e < 4352 then c64 else (if e < 4608 then c65 else c66)))))))
theorem spots : (views palette base).all (pointTest 326) := by decide +kernel
theorem rectCut {n : Nat} {xs ys : List Nat} (k : Nat)
    (h₁ : rect n (xs.take k) ys) (h₂ : rect n (xs.drop k) ys) : rect n xs ys := by
  simp only [rect, crossCheck, Bool.and_eq_true_iff] at h₁ h₂ ⊢
  refine ⟨h₁.1, h₁.2.1, ?_⟩
  have ha := h₁.2.2
  have hb := h₂.2.2
  rw [← List.take_append_drop k xs, List.all_append, Bool.and_eq_true_iff]
  exact ⟨ha, hb⟩

theorem tabel4_3 : Quick.rectQ 326 palette edges 4 3 = true := by decide +kernel
theorem block0 : rect 326 ((masksFor 326 palette edges 4).take 906) (masksFor 326 palette edges 3) := Quick.rect_part (l := 4) (fun _ h => (List.mem_of_mem_take h)) tabel4_3
theorem block1 : rect 326 ((masksFor 326 palette edges 4).drop 906) (masksFor 326 palette edges 3) := Quick.rect_part (l := 4) (fun _ h => (List.mem_of_mem_drop h)) tabel4_3
theorem ok : rect 326 (masksFor 326 palette edges 4) (masksFor 326 palette edges 3) := by
  apply rectCut 906
  · exact block0
  · exact block1
theorem valid : Cleared 4 3 base edges := clear palette ok spots
end EFL13M33Three.Cross.Grid.Rect14
