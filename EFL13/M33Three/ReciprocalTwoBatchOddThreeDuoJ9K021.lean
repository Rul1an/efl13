module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeDuoCells
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeDuoSearch
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X3.Duo.J9K021
open Finset LL
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
def edges : List ℕ := [40, 132, 192, 6, 9, 10, 24, 33, 80, 129, 160, 257, 17, 18, 20, 66, 68, 3, 48, 72, 130, 5, 34]
def live : ℕ := 0x1fffff
def bits : List ℕ := [(recBits% 11 0xca08af159f13dd6baae95b2474889050da13422678cc0e31ba3543e875),
  (recBits% 11 0xde6bc776aeadbbb6349691d20a3926e27c447defa5b73626bcaf95ca19),
  (recBits% 11 0xea2d079fb10e1fc3d85f09e11c2183703e04c077fefedd7b6f6d250bec),
  0x0,
  0x0,
  (recBits% 11 0xc99892f9db8b616beb1d2523f43085cd019f33a3846d8760e01bc36069),
  (recBits% 11 0xdb9b6b6b2d55a9a4946e8c4ac9532964e3ee7dadb1b2ac057e9011f23d),
  (recBits% 11 0xe9fd37a674c696d27a3345e89d0fa0b3e61cc2583f05602bcf6b6d5d29),
  0x0,
  0x0,
  (recBits% 10 0x6bcaee4890e1d8721a8420e668e6394e4348771cc721c46e1b46b),
  (recBits% 11 0xc556d4da5b236358a91922a424748e110a2043e85907a0d32e3706b8d6),
  (recBits% 11 0xd2793b14a2844c896fa9f43e57c8f85ee36d6d0d816424b4928ed1ca37),
  (recBits% 11 0xdd9b756e2db5b3b5d4aa8fd1ea2f29a5249f934fadf33df7bcf6db836f),
  (recBits% 11 0xe9dd2fa4b42e81d0186b0760cbfd786efdbdb6549a90d1aa3345a55caa)]
def table : Flags := fun i r x =>
  ((bits.getD (5*i+r) 0) >>> (21 * (9*x.1.val + x.2.val))) &&& live

theorem solved : Success w9 3 p9 0 2 1 :=
  byBank (E:=edges) (live:=live) (F:=table)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end EFL13M33Three.QuadNine.OddThree.OrbitRows.X3.Duo.J9K021
