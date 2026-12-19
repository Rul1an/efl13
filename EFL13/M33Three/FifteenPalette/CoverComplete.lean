module
public import EFL13.M33Three.FifteenPalette.Cover0
public import EFL13.M33Three.FifteenPalette.Cover1
public import EFL13.M33Three.FifteenPalette.Cover2
public import EFL13.M33Three.FifteenPalette.Cover3
public import EFL13.M33Three.FifteenPalette.Cover4
public import EFL13.M33Three.FifteenPalette.Cover5
public import EFL13.M33Three.FifteenPalette.Cover6
public import EFL13.M33Three.FifteenPalette.Cover7
public import EFL13.M33Three.FifteenPalette.Cover8
@[expose] public section
namespace EFL13M33Three.FifteenPalette
open EFL13M33Three.NineMatch
set_option maxRecDepth 8192
set_option maxHeartbeats 0
theorem covered : entries.map Prod.fst = pairings (List.range 10) := by
  calc
    _ = [([part00,part01,part02,part03,part04,part05,part06].flatten.map Prod.fst),([part07,part08,part09,part10,part11,part12,part13].flatten.map Prod.fst),([part14,part15,part16,part17,part18,part19,part20].flatten.map Prod.fst),([part21,part22,part23,part24,part25,part26,part27].flatten.map Prod.fst),([part28,part29,part30,part31,part32,part33,part34].flatten.map Prod.fst),([part35,part36,part37,part38,part39,part40,part41].flatten.map Prod.fst),([part42,part43,part44,part45,part46,part47,part48].flatten.map Prod.fst),([part49,part50,part51,part52,part53,part54,part55].flatten.map Prod.fst),([part56,part57,part58,part59,part60,part61,part62].flatten.map Prod.fst)].flatten := by decide +kernel
    _ = _ := by
      rw [cover0,cover1,cover2,cover3,cover4,cover5,cover6,cover7,cover8]
      change _ = pairings (0 :: [1,2,3,4,5,6,7,8,9])
      rw [pairings]
      rfl
end EFL13M33Three.FifteenPalette
