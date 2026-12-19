module
public import EFL13.F2Q0.CoverRows01
public import EFL13.F2Q0.CoverRows06
public import EFL13.F2Q0.CoverRows11
public import EFL13.F2Q0.CoverRows16
public import EFL13.F2Q0.CoverRows21
public import EFL13.F2Q0.CoverRows26
public import EFL13.F2Q0.CoverRows31
public import EFL13.F2Q0.CoverRows36
public import EFL13.F2Q0.CoverRows41
public import EFL13.F2Q0.CoverRows46
@[expose] public section

namespace EFLF2Q0
structure RowSpec where
  layers : List Nat
  active : List Nat
  domain : (selectedMasks layers).toFinset = active.toFinset

/-- The order agrees with certificates[0] through certificates[48]. -/
def coverAtlas : List RowSpec := [
  ⟨layers01,active01,active_row_01⟩,
  ⟨layers02,active02,active_row_02⟩,
  ⟨layers03,active03,active_row_03⟩,
  ⟨layers04,active04,active_row_04⟩,
  ⟨layers05,active05,active_row_05⟩,
  ⟨layers06,active06,active_row_06⟩,
  ⟨layers07,active07,active_row_07⟩,
  ⟨layers08,active08,active_row_08⟩,
  ⟨layers09,active09,active_row_09⟩,
  ⟨layers10,active10,active_row_10⟩,
  ⟨layers11,active11,active_row_11⟩,
  ⟨layers12,active12,active_row_12⟩,
  ⟨layers13,active13,active_row_13⟩,
  ⟨layers14,active14,active_row_14⟩,
  ⟨layers15,active15,active_row_15⟩,
  ⟨layers16,active16,active_row_16⟩,
  ⟨layers17,active17,active_row_17⟩,
  ⟨layers18,active18,active_row_18⟩,
  ⟨layers19,active19,active_row_19⟩,
  ⟨layers20,active20,active_row_20⟩,
  ⟨layers21,active21,active_row_21⟩,
  ⟨layers22,active22,active_row_22⟩,
  ⟨layers23,active23,active_row_23⟩,
  ⟨layers24,active24,active_row_24⟩,
  ⟨layers25,active25,active_row_25⟩,
  ⟨layers26,active26,active_row_26⟩,
  ⟨layers27,active27,active_row_27⟩,
  ⟨layers28,active28,active_row_28⟩,
  ⟨layers29,active29,active_row_29⟩,
  ⟨layers30,active30,active_row_30⟩,
  ⟨layers31,active31,active_row_31⟩,
  ⟨layers32,active32,active_row_32⟩,
  ⟨layers33,active33,active_row_33⟩,
  ⟨layers34,active34,active_row_34⟩,
  ⟨layers35,active35,active_row_35⟩,
  ⟨layers36,active36,active_row_36⟩,
  ⟨layers37,active37,active_row_37⟩,
  ⟨layers38,active38,active_row_38⟩,
  ⟨layers39,active39,active_row_39⟩,
  ⟨layers40,active40,active_row_40⟩,
  ⟨layers41,active41,active_row_41⟩,
  ⟨layers42,active42,active_row_42⟩,
  ⟨layers43,active43,active_row_43⟩,
  ⟨layers44,active44,active_row_44⟩,
  ⟨layers45,active45,active_row_45⟩,
  ⟨layers46,active46,active_row_46⟩,
  ⟨layers47,active47,active_row_47⟩,
  ⟨layers48,active48,active_row_48⟩,
  ⟨layers49,active49,active_row_49⟩
]

theorem coverAtlas_count : coverAtlas.length = 49 := rfl
end EFLF2Q0
