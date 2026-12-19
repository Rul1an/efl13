module
public import EFL13.K8Second.R1B00
public import EFL13.K8Second.R1B01
public import EFL13.K8Second.R1B02
public import EFL13.K8Second.R1B03
public import EFL13.K8Second.R1B04
public import EFL13.K8Second.R1B05
public import EFL13.K8Second.R1B06
public import EFL13.K8Second.R1B07
public import EFL13.K8Second.R1B08
public import EFL13.K8Second.R1B09
public import EFL13.K8Second.R1B10
public import EFL13.K8Second.R1B11
public import EFL13.K8Second.R1B12
public import EFL13.K8Second.R1B13
public import EFL13.K8Second.R1B14
public import EFL13.K8Second.R1B15
public import EFL13.K8Second.R1B16
public import EFL13.K8Second.R1B17
public import EFL13.K8Second.R1B18
public import EFL13.K8Second.R1B19
public import EFL13.K8Second.R1B20
public import EFL13.K8Second.R1B21
public import EFL13.K8Second.R1B22
@[expose] public section
namespace EFLK8Second.R1
open EFLK8Rows EFLK8Rows.Matchings EFLMask
set_option maxRecDepth 32000
set_option maxHeartbeats 12000000
def keys : List Nat := R1B00.rows.map Prod.fst ++ (R1B01.rows.map Prod.fst ++ (R1B02.rows.map Prod.fst ++ (R1B03.rows.map Prod.fst ++ (R1B04.rows.map Prod.fst ++ (R1B05.rows.map Prod.fst ++ (R1B06.rows.map Prod.fst ++ (R1B07.rows.map Prod.fst ++ (R1B08.rows.map Prod.fst ++ (R1B09.rows.map Prod.fst ++ (R1B10.rows.map Prod.fst ++ (R1B11.rows.map Prod.fst ++ (R1B12.rows.map Prod.fst ++ (R1B13.rows.map Prod.fst ++ (R1B14.rows.map Prod.fst ++ (R1B15.rows.map Prod.fst ++ (R1B16.rows.map Prod.fst ++ (R1B17.rows.map Prod.fst ++ (R1B18.rows.map Prod.fst ++ (R1B19.rows.map Prod.fst ++ (R1B20.rows.map Prod.fst ++ (R1B21.rows.map Prod.fst ++ (R1B22.rows.map Prod.fst))))))))))))))))))))))
theorem coverage : catalogue.all (fun B => !eligible 1 B || keys.contains (mask B)) = true := by decide +kernel
theorem routes (ok : Admissible ms) (first : ms[0]?.getD 0 = 1) :
    HasRoute 1 (ms[1]?.getD 0) children := by
  have h := coveredWord coverage ok first
  simp only [keys,List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact extractRoute R1B00.valid h
  · exact extractRoute R1B01.valid h
  · exact extractRoute R1B02.valid h
  · exact extractRoute R1B03.valid h
  · exact extractRoute R1B04.valid h
  · exact extractRoute R1B05.valid h
  · exact extractRoute R1B06.valid h
  · exact extractRoute R1B07.valid h
  · exact extractRoute R1B08.valid h
  · exact extractRoute R1B09.valid h
  · exact extractRoute R1B10.valid h
  · exact extractRoute R1B11.valid h
  · exact extractRoute R1B12.valid h
  · exact extractRoute R1B13.valid h
  · exact extractRoute R1B14.valid h
  · exact extractRoute R1B15.valid h
  · exact extractRoute R1B16.valid h
  · exact extractRoute R1B17.valid h
  · exact extractRoute R1B18.valid h
  · exact extractRoute R1B19.valid h
  · exact extractRoute R1B20.valid h
  · exact extractRoute R1B21.valid h
  · exact extractRoute R1B22.valid h
end EFLK8Second.R1
