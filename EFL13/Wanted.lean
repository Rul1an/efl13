module
public import EFL13.Protection
@[expose] public section

namespace EFL4Long

namespace EflAux0385
def allCodes : List ℕ := [
  0, 1, 2, 3, 4, 5, 6, 7, 8, 16, 17, 18,
  19, 20, 21, 22, 23, 24, 32, 33, 34, 35, 36, 37,
  38, 39, 40, 48, 49, 50, 51, 52, 53, 54, 55, 56,
  64, 66, 68, 70, 128, 129, 130, 131, 132, 133, 134, 135,
  136, 144, 145, 146, 147, 148, 149, 150, 151, 152, 160, 161,
  162, 163, 164, 165, 166, 167, 168, 176, 177, 178, 179, 180,
  181, 182, 183, 184, 192, 194, 196, 198, 256, 257, 260, 261,
  288, 289, 292, 293, 512, 513, 514, 515, 528, 529, 530, 531,
  1024,
]

end EflAux0385
open EflAux0385 (allCodes)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem allCodes_eq : allCodes = (List.range 2048).filter compatible := by decide +kernel

def wanted (w : Widths) : List ℕ := allCodes.filter (fits w)

theorem wanted_of_shape {w s} (h : Shape w s) : word s ∈ wanted w := by
  apply List.mem_filter.mpr
  refine ⟨?_,fits_word h⟩
  rw [allCodes_eq]
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (word_lt h),compatible_word h⟩

theorem realized_of_table {w : Widths} (rows : List Model)
    (keys : rows.map Model.key = wanted w) (good : ∀ m ∈ rows, m.Good w)
    {k : ℕ} (hk : k ∈ wanted w) : Realized w k := by
  rw [← keys] at hk
  obtain ⟨m,hm,eq⟩ := List.mem_map.mp hk
  exact ⟨m,eq,good m hm⟩

end EFL4Long
