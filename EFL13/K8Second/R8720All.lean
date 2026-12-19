module
public import EFL13.K8Second.R8720B00
public import EFL13.K8Second.R8720B01
public import EFL13.K8Second.R8720B02
public import EFL13.K8Second.R8720B03
public import EFL13.K8Second.R8720B04
public import EFL13.K8Second.R8720B05
public import EFL13.K8Second.R8720B06
public import EFL13.K8Second.R8720B07
public import EFL13.K8Second.R8720B08
public import EFL13.K8Second.R8720B09
public import EFL13.K8Second.R8720B10
public import EFL13.K8Second.R8720B11
public import EFL13.K8Second.R8720B12
@[expose] public section
namespace EFLK8Second.R8720
open EFLK8Rows EFLK8Rows.Matchings EFLMask
set_option maxRecDepth 32000
set_option maxHeartbeats 12000000
def keys : List Nat := R8720B00.rows.map Prod.fst ++ (R8720B01.rows.map Prod.fst ++ (R8720B02.rows.map Prod.fst ++ (R8720B03.rows.map Prod.fst ++ (R8720B04.rows.map Prod.fst ++ (R8720B05.rows.map Prod.fst ++ (R8720B06.rows.map Prod.fst ++ (R8720B07.rows.map Prod.fst ++ (R8720B08.rows.map Prod.fst ++ (R8720B09.rows.map Prod.fst ++ (R8720B10.rows.map Prod.fst ++ (R8720B11.rows.map Prod.fst ++ (R8720B12.rows.map Prod.fst))))))))))))
theorem coverage : catalogue.all (fun B => !eligible 8720 B || keys.contains (mask B)) = true := by decide +kernel
theorem routes (ok : Admissible ms) (first : ms[0]?.getD 0 = 8720) :
    HasRoute 8720 (ms[1]?.getD 0) children := by
  have h := coveredWord coverage ok first
  simp only [keys,List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact extractRoute R8720B00.valid h
  · exact extractRoute R8720B01.valid h
  · exact extractRoute R8720B02.valid h
  · exact extractRoute R8720B03.valid h
  · exact extractRoute R8720B04.valid h
  · exact extractRoute R8720B05.valid h
  · exact extractRoute R8720B06.valid h
  · exact extractRoute R8720B07.valid h
  · exact extractRoute R8720B08.valid h
  · exact extractRoute R8720B09.valid h
  · exact extractRoute R8720B10.valid h
  · exact extractRoute R8720B11.valid h
  · exact extractRoute R8720B12.valid h
end EFLK8Second.R8720
