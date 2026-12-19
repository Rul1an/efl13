module
public import EFL13.K8Second.R132B00
public import EFL13.K8Second.R132B01
public import EFL13.K8Second.R132B02
public import EFL13.K8Second.R132B03
public import EFL13.K8Second.R132B04
public import EFL13.K8Second.R132B05
public import EFL13.K8Second.R132B06
public import EFL13.K8Second.R132B07
public import EFL13.K8Second.R132B08
public import EFL13.K8Second.R132B09
public import EFL13.K8Second.R132B10
public import EFL13.K8Second.R132B11
public import EFL13.K8Second.R132B12
public import EFL13.K8Second.R132B13
public import EFL13.K8Second.R132B14
public import EFL13.K8Second.R132B15
public import EFL13.K8Second.R132B16
public import EFL13.K8Second.R132B17
public import EFL13.K8Second.R132B18
public import EFL13.K8Second.R132B19
@[expose] public section
namespace EFLK8Second.R132
open EFLK8Rows EFLK8Rows.Matchings EFLMask
set_option maxRecDepth 32000
set_option maxHeartbeats 12000000
def keys : List Nat := R132B00.rows.map Prod.fst ++ (R132B01.rows.map Prod.fst ++ (R132B02.rows.map Prod.fst ++ (R132B03.rows.map Prod.fst ++ (R132B04.rows.map Prod.fst ++ (R132B05.rows.map Prod.fst ++ (R132B06.rows.map Prod.fst ++ (R132B07.rows.map Prod.fst ++ (R132B08.rows.map Prod.fst ++ (R132B09.rows.map Prod.fst ++ (R132B10.rows.map Prod.fst ++ (R132B11.rows.map Prod.fst ++ (R132B12.rows.map Prod.fst ++ (R132B13.rows.map Prod.fst ++ (R132B14.rows.map Prod.fst ++ (R132B15.rows.map Prod.fst ++ (R132B16.rows.map Prod.fst ++ (R132B17.rows.map Prod.fst ++ (R132B18.rows.map Prod.fst ++ (R132B19.rows.map Prod.fst)))))))))))))))))))
theorem coverage : catalogue.all (fun B => !eligible 132 B || keys.contains (mask B)) = true := by decide +kernel
theorem routes (ok : Admissible ms) (first : ms[0]?.getD 0 = 132) :
    HasRoute 132 (ms[1]?.getD 0) children := by
  have h := coveredWord coverage ok first
  simp only [keys,List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact extractRoute R132B00.valid h
  · exact extractRoute R132B01.valid h
  · exact extractRoute R132B02.valid h
  · exact extractRoute R132B03.valid h
  · exact extractRoute R132B04.valid h
  · exact extractRoute R132B05.valid h
  · exact extractRoute R132B06.valid h
  · exact extractRoute R132B07.valid h
  · exact extractRoute R132B08.valid h
  · exact extractRoute R132B09.valid h
  · exact extractRoute R132B10.valid h
  · exact extractRoute R132B11.valid h
  · exact extractRoute R132B12.valid h
  · exact extractRoute R132B13.valid h
  · exact extractRoute R132B14.valid h
  · exact extractRoute R132B15.valid h
  · exact extractRoute R132B16.valid h
  · exact extractRoute R132B17.valid h
  · exact extractRoute R132B18.valid h
  · exact extractRoute R132B19.valid h
end EFLK8Second.R132
