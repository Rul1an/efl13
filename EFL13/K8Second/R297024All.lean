module
public import EFL13.K8Second.R297024B00
public import EFL13.K8Second.R297024B01
@[expose] public section
namespace EFLK8Second.R297024
open EFLK8Rows EFLK8Rows.Matchings EFLMask
set_option maxRecDepth 32000
set_option maxHeartbeats 12000000
def keys : List Nat := R297024B00.rows.map Prod.fst ++ (R297024B01.rows.map Prod.fst)
theorem coverage : catalogue.all (fun B => !eligible 297024 B || keys.contains (mask B)) = true := by decide +kernel
theorem routes (ok : Admissible ms) (first : ms[0]?.getD 0 = 297024) :
    HasRoute 297024 (ms[1]?.getD 0) children := by
  have h := coveredWord coverage ok first
  simp only [keys,List.mem_append] at h
  rcases h with h | h
  · exact extractRoute R297024B00.valid h
  · exact extractRoute R297024B01.valid h
end EFLK8Second.R297024
