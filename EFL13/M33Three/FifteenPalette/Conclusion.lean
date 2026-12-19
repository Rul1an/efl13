module
public import EFL13.M33Three.FifteenPalette.P00
public import EFL13.M33Three.FifteenPalette.P01
public import EFL13.M33Three.FifteenPalette.P02
public import EFL13.M33Three.FifteenPalette.P03
public import EFL13.M33Three.FifteenPalette.P04
public import EFL13.M33Three.FifteenPalette.P05
public import EFL13.M33Three.FifteenPalette.P06
public import EFL13.M33Three.FifteenPalette.P07
public import EFL13.M33Three.FifteenPalette.P08
public import EFL13.M33Three.FifteenPalette.P09
public import EFL13.M33Three.FifteenPalette.P10
public import EFL13.M33Three.FifteenPalette.P11
public import EFL13.M33Three.FifteenPalette.P12
public import EFL13.M33Three.FifteenPalette.P13
public import EFL13.M33Three.FifteenPalette.P14
public import EFL13.M33Three.FifteenPalette.P15
public import EFL13.M33Three.FifteenPalette.P16
public import EFL13.M33Three.FifteenPalette.P17
public import EFL13.M33Three.FifteenPalette.P18
public import EFL13.M33Three.FifteenPalette.P19
public import EFL13.M33Three.FifteenPalette.P20
public import EFL13.M33Three.FifteenPalette.P21
public import EFL13.M33Three.FifteenPalette.P22
public import EFL13.M33Three.FifteenPalette.P23
public import EFL13.M33Three.FifteenPalette.P24
public import EFL13.M33Three.FifteenPalette.P25
public import EFL13.M33Three.FifteenPalette.P26
public import EFL13.M33Three.FifteenPalette.P27
public import EFL13.M33Three.FifteenPalette.P28
public import EFL13.M33Three.FifteenPalette.P29
public import EFL13.M33Three.FifteenPalette.P30
public import EFL13.M33Three.FifteenPalette.P31
public import EFL13.M33Three.FifteenPalette.P32
public import EFL13.M33Three.FifteenPalette.P33
public import EFL13.M33Three.FifteenPalette.P34
public import EFL13.M33Three.FifteenPalette.P35
public import EFL13.M33Three.FifteenPalette.P36
public import EFL13.M33Three.FifteenPalette.P37
public import EFL13.M33Three.FifteenPalette.P38
public import EFL13.M33Three.FifteenPalette.P39
public import EFL13.M33Three.FifteenPalette.P40
public import EFL13.M33Three.FifteenPalette.P41
public import EFL13.M33Three.FifteenPalette.P42
public import EFL13.M33Three.FifteenPalette.P43
public import EFL13.M33Three.FifteenPalette.P44
public import EFL13.M33Three.FifteenPalette.P45
public import EFL13.M33Three.FifteenPalette.P46
public import EFL13.M33Three.FifteenPalette.P47
public import EFL13.M33Three.FifteenPalette.P48
public import EFL13.M33Three.FifteenPalette.P49
public import EFL13.M33Three.FifteenPalette.P50
public import EFL13.M33Three.FifteenPalette.P51
public import EFL13.M33Three.FifteenPalette.P52
public import EFL13.M33Three.FifteenPalette.P53
public import EFL13.M33Three.FifteenPalette.P54
public import EFL13.M33Three.FifteenPalette.P55
public import EFL13.M33Three.FifteenPalette.P56
public import EFL13.M33Three.FifteenPalette.P57
public import EFL13.M33Three.FifteenPalette.P58
public import EFL13.M33Three.FifteenPalette.P59
public import EFL13.M33Three.FifteenPalette.P60
public import EFL13.M33Three.FifteenPalette.P61
public import EFL13.M33Three.FifteenPalette.P62
public import EFL13.M33Three.FifteenPalette.Cover0
public import EFL13.M33Three.FifteenPalette.Cover1
public import EFL13.M33Three.FifteenPalette.Cover2
public import EFL13.M33Three.FifteenPalette.Cover3
public import EFL13.M33Three.FifteenPalette.Cover4
public import EFL13.M33Three.FifteenPalette.Cover5
public import EFL13.M33Three.FifteenPalette.Cover6
public import EFL13.M33Three.FifteenPalette.Cover7
public import EFL13.M33Three.FifteenPalette.Cover8
public import EFL13.M33Three.FifteenPalette.CoverComplete
public import EFL13.M33Three.FifteenPalette.Glue
@[expose] public section
namespace EFL13M33Three.FifteenPalette
open EFL13M33Three.NineMatch
set_option maxRecDepth 8192
set_option maxHeartbeats 0
private theorem validated : parts.all (fun rs => rs.all (fun r => usable r && compatible r)) = true := by
  simp only [parts,List.all_cons,List.all_nil,checked00,checked01,checked02,checked03,checked04,checked05,checked06,checked07,checked08,checked09,checked10,checked11,checked12,checked13,checked14,checked15,checked16,checked17,checked18,checked19,checked20,checked21,checked22,checked23,checked24,checked25,checked26,checked27,checked28,checked29,checked30,checked31,checked32,checked33,checked34,checked35,checked36,checked37,checked38,checked39,checked40,checked41,checked42,checked43,checked44,checked45,checked46,checked47,checked48,checked49,checked50,checked51,checked52,checked53,checked54,checked55,checked56,checked57,checked58,checked59,checked60,checked61,checked62,Bool.and_self]
theorem common_palette {p q : Pairing} (hp : p ∈ pairings (List.range 10))
    (hq : q ∈ pairings (List.range 10)) :
    ∃ l ∈ menu, legal l = true ∧ rainbow l p = true ∧ rainbow l q = true :=
  common_of_checks covered validated hp hq
end EFL13M33Three.FifteenPalette
