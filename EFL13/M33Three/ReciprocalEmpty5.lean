module
public meta import RecBits
public import EFL13.M33Three.ReciprocalForbid
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.Forbid.Size5
set_option maxHeartbeats 9600000
set_option maxRecDepth 32768
def flags (m : ℕ) := ((recBits% 15 0x19c2b3842706ce0c9c15381e7014115821f0439a3bb4426882d0f9a1eb42a6852d0a1a1334256844d085a10341c6836d06938aa7144e269c3d38727084e0c9c0538020974120822d0449d573aa06edcd731a7e34f8692cd209a3e347a68b4d151a2934506898d129a2234426880d0e1a1b34344e409c69387270441308258eb71d6c3aa87548ea51bc435f06bd0d771a9635286a10d411a7c34f469c8d2d1a5434a46940d261a4a34886908d201a38346c68d09d613aa27504e989d213a227404e789ce139027184e289c4138627044e00837106a20d04198832106220b4416082b105420a4414082410461d8437f86f90dea1bd037986f20de21bc036586c90d901b1c36306c50d821af835e86b80d6e1ac035786ae0d5a1ab035586aa0d521aa035306a50d441a84350069f0d3c1a7434e069b0d3413dc27b04f509e813cc27904f109ce139827284e409c6109c21304250848108c21104210840107c20f041d0838106c20d04190830105c20b04150828104c2090411077c0ef41de03bb07740ee41d783ae075a0eb01d5838b07140e241c40387070c0e141c2038307040e041c0037f06fc0df41be037b06f40de41bc037706ec0dd41b8036f06dc0db41b6036b06d40da41b4036606ca0d881b0836006be0d781ae835c06b60d681438286050a0a10141828205020a0013f827e04fa09f013d827a04f209e013b827604ea09d0139827204e209c010f821e043a087010d821a0432085410a021304240844108020f041c0834106020b03d607a80f481e803ce07980f281e103bc07740ec81d803ae07440e801cf039c07340e601cb039407240e401c7038c07140e201c3038407040e001bf037c06f40de01bb037405380a50149027a046c08d01190230045c08b01150228044c08901110220043c087010d0218042c08501090210041c08301050202040007f80fe01fa03f007d80fa01f203e007b80f601ea03d007980f201e203c007780ee01da03b007580ea016602c805880b0015e02b805680ac015602a805480a8014e029805280a40146028805080a0013e027804e809c0132026004b8096012a0250049809201220240047808e011a0230045808a011202200438086010a0210041808200ca0190031806200c2018002f805e00ba017002d805a00b2016002b805600aa0150029805200a20140027804e) >>> (26*m)) &&& 16777215
theorem hit : blanket flags 5 16777215 = true := by decide +kernel
theorem e4555006 : Entry [7, 25, 97, 385] 5 5 5 :=
  single (obstruction (idx := 0) (roots := [7, 25, 97, 385]) (exceptions := [513])
    hit (by decide +kernel) (by decide +kernel))
theorem e5554012 : Entry [7, 25, 42, 97, 385] 5 5 4 :=
  single (obstruction (idx := 1) (roots := [7, 25, 42, 97, 385]) (exceptions := [513])
    hit (by decide +kernel) (by decide +kernel))
theorem e5554019 : Entry [7, 25, 42, 193, 769] 5 5 4 :=
  single (obstruction (idx := 2) (roots := [7, 25, 42, 193, 769]) (exceptions := [33])
    hit (by decide +kernel) (by decide +kernel))
theorem e6544000 : Entry [7, 25, 42, 52, 82, 97] 5 4 4 :=
  empty (obstruction (idx := 3) (roots := [7, 25, 42, 52, 82, 97]) (exceptions := [])
    hit (by decide +kernel) (by decide +kernel))
theorem e6553000 : Entry [7, 25, 42, 52, 82, 97] 5 5 3 :=
  empty (obstruction (idx := 4) (roots := [7, 25, 42, 52, 82, 97]) (exceptions := [])
    hit (by decide +kernel) (by decide +kernel))
theorem e6553001 : Entry [7, 25, 42, 52, 97, 146] 5 5 3 :=
  single (obstruction (idx := 5) (roots := [7, 25, 42, 52, 97, 146]) (exceptions := [12])
    hit (by decide +kernel) (by decide +kernel))
theorem e6553003 : Entry [7, 25, 42, 52, 97, 385] 5 5 3 :=
  single (obstruction (idx := 6) (roots := [7, 25, 42, 52, 97, 385]) (exceptions := [513])
    hit (by decide +kernel) (by decide +kernel))
theorem e6553009 : Entry [7, 25, 42, 52, 193, 769] 5 5 3 :=
  single (obstruction (idx := 7) (roots := [7, 25, 42, 52, 193, 769]) (exceptions := [33])
    hit (by decide +kernel) (by decide +kernel))
theorem e6553014 : Entry [7, 25, 42, 84, 97, 385] 5 5 3 :=
  single (obstruction (idx := 8) (roots := [7, 25, 42, 84, 97, 385]) (exceptions := [513])
    hit (by decide +kernel) (by decide +kernel))
theorem e6553021 : Entry [7, 25, 42, 84, 146, 322] 5 5 3 :=
  single (obstruction (idx := 9) (roots := [7, 25, 42, 84, 146, 322]) (exceptions := [514])
    hit (by decide +kernel) (by decide +kernel))
theorem e6553026 : Entry [7, 25, 42, 84, 146, 770] 5 5 3 :=
  single (obstruction (idx := 10) (roots := [7, 25, 42, 84, 146, 770]) (exceptions := [66])
    hit (by decide +kernel) (by decide +kernel))
theorem e6553030 : Entry [7, 25, 42, 84, 161, 321] 5 5 3 :=
  single (obstruction (idx := 11) (roots := [7, 25, 42, 84, 161, 321]) (exceptions := [513])
    hit (by decide +kernel) (by decide +kernel))
theorem e6553035 : Entry [7, 25, 42, 84, 161, 769] 5 5 3 :=
  single (obstruction (idx := 12) (roots := [7, 25, 42, 84, 161, 769]) (exceptions := [65])
    hit (by decide +kernel) (by decide +kernel))
theorem e6553048 : Entry [7, 25, 42, 84, 194, 770] 5 5 3 :=
  single (obstruction (idx := 13) (roots := [7, 25, 42, 84, 194, 770]) (exceptions := [18])
    hit (by decide +kernel) (by decide +kernel))
theorem e6553066 : Entry [7, 25, 42, 97, 385, 642] 5 5 3 :=
  single (obstruction (idx := 14) (roots := [7, 25, 42, 97, 385, 642]) (exceptions := [513])
    hit (by decide +kernel) (by decide +kernel))
theorem e6553067 : Entry [7, 25, 42, 97, 385, 644] 5 5 3 :=
  single (obstruction (idx := 15) (roots := [7, 25, 42, 97, 385, 644]) (exceptions := [513])
    hit (by decide +kernel) (by decide +kernel))
theorem e6553081 : Entry [7, 25, 42, 193, 352, 769] 5 5 3 :=
  single (obstruction (idx := 16) (roots := [7, 25, 42, 193, 352, 769]) (exceptions := [33])
    hit (by decide +kernel) (by decide +kernel))
theorem e7543000 : Entry [7, 25, 42, 52, 76, 82, 97] 5 4 3 :=
  empty (obstruction (idx := 17) (roots := [7, 25, 42, 52, 76, 82, 97]) (exceptions := [])
    hit (by decide +kernel) (by decide +kernel))
theorem e7543001 : Entry [7, 25, 42, 52, 82, 97, 140] 5 4 3 :=
  empty (obstruction (idx := 18) (roots := [7, 25, 42, 52, 82, 97, 140]) (exceptions := [])
    hit (by decide +kernel) (by decide +kernel))
theorem e7543002 : Entry [7, 25, 42, 52, 82, 97, 385] 5 4 3 :=
  empty (obstruction (idx := 19) (roots := [7, 25, 42, 52, 82, 97, 385]) (exceptions := [])
    hit (by decide +kernel) (by decide +kernel))
theorem e7543003 : Entry [7, 25, 42, 52, 82, 97, 388] 5 4 3 :=
  empty (obstruction (idx := 20) (roots := [7, 25, 42, 52, 82, 97, 388]) (exceptions := [])
    hit (by decide +kernel) (by decide +kernel))
theorem e7543004 : Entry [7, 25, 42, 52, 82, 97, 896] 5 4 3 :=
  empty (obstruction (idx := 21) (roots := [7, 25, 42, 52, 82, 97, 896]) (exceptions := [])
    hit (by decide +kernel) (by decide +kernel))
theorem e7543006 : Entry [7, 25, 42, 52, 97, 146, 268] 5 4 3 :=
  empty (obstruction (idx := 22) (roots := [7, 25, 42, 52, 97, 146, 268]) (exceptions := [])
    hit (by decide +kernel) (by decide +kernel))
theorem e7543106 : Entry [7, 25, 42, 84, 146, 304, 322] 5 4 3 :=
  empty (obstruction (idx := 23) (roots := [7, 25, 42, 84, 146, 304, 322]) (exceptions := [])
    hit (by decide +kernel) (by decide +kernel))
end EFL13M33Three.QuadNine.Walk10.Forbid.Size5
