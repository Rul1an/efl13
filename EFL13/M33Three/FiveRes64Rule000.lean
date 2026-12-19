module
public import EFL13.M33Three.FiveRes64Start

@[expose] public section
namespace EFL13M33Three.Vacancy.R64
open EFLOuter8 Res
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
variable {P : Block → Block → Prop} (h : Instance P)
include h
theorem c1 : Clause (A P) 0 5 :=
  forbidPair leftWord rightWord 0 2 h.sym h.rule false false 10 20 36 (by decide +kernel)
theorem c2 : Clause (A P) 0 9 :=
  forbidPair leftWord rightWord 0 3 h.sym h.rule false false 10 20 48 (by decide +kernel)
theorem c3 : Clause (A P) 0 33 :=
  forbidPair leftWord rightWord 0 5 h.sym h.rule false false 10 20 68 (by decide +kernel)
theorem c4 : Clause (A P) 0 65 :=
  forbidPair leftWord rightWord 0 6 h.sym h.rule false false 10 20 80 (by decide +kernel)
theorem c5 : Clause (A P) 0 257 :=
  forbidPair leftWord rightWord 0 8 h.sym h.rule false false 10 20 132 (by decide +kernel)
theorem c6 : Clause (A P) 0 513 :=
  forbidPair leftWord rightWord 0 9 h.sym h.rule false false 10 20 144 (by decide +kernel)
theorem c7 : Clause (A P) 0 1073741825 :=
  forbidPair leftWord rightWord 0 30 h.sym h.rule true false 20 10 34 (by decide +kernel)
theorem c8 : Clause (A P) 0 2147483649 :=
  forbidPair leftWord rightWord 0 31 h.sym h.rule true false 20 10 40 (by decide +kernel)
theorem c9 : Clause (A P) 0 8589934593 :=
  forbidPair leftWord rightWord 0 33 h.sym h.rule true false 20 10 66 (by decide +kernel)
theorem c10 : Clause (A P) 0 17179869185 :=
  forbidPair leftWord rightWord 0 34 h.sym h.rule true false 20 10 72 (by decide +kernel)
theorem c11 : Clause (A P) 0 68719476737 :=
  forbidPair leftWord rightWord 0 36 h.sym h.rule true false 20 10 130 (by decide +kernel)
theorem c12 : Clause (A P) 0 137438953473 :=
  forbidPair leftWord rightWord 0 37 h.sym h.rule true false 20 10 136 (by decide +kernel)
theorem c13 : Clause (A P) 0 6 :=
  forbidPair leftWord rightWord 1 2 h.sym h.rule false false 10 33 36 (by decide +kernel)
theorem c14 : Clause (A P) 0 10 :=
  forbidPair leftWord rightWord 1 3 h.sym h.rule false false 10 33 48 (by decide +kernel)
theorem c15 : Clause (A P) 0 18 :=
  forbidPair leftWord rightWord 1 4 h.sym h.rule false false 10 33 65 (by decide +kernel)
theorem c16 : Clause (A P) 0 130 :=
  forbidPair leftWord rightWord 1 7 h.sym h.rule false false 10 33 129 (by decide +kernel)
theorem c17 : Clause (A P) 0 2050 :=
  forbidPair leftWord rightWord 1 11 h.sym h.rule true true 33 10 12 (by decide +kernel)
theorem c18 : Clause (A P) 0 1048578 :=
  forbidPair leftWord rightWord 1 20 h.sym h.rule true true 33 10 18 (by decide +kernel)
theorem c19 : Clause (A P) 0 274877906946 :=
  forbidPair leftWord rightWord 1 38 h.sym h.rule true false 33 10 66 (by decide +kernel)
theorem c20 : Clause (A P) 0 1099511627778 :=
  forbidPair leftWord rightWord 1 40 h.sym h.rule true false 33 10 72 (by decide +kernel)
theorem c21 : Clause (A P) 0 4398046511106 :=
  forbidPair leftWord rightWord 1 42 h.sym h.rule true false 33 10 130 (by decide +kernel)
theorem c22 : Clause (A P) 0 17592186044418 :=
  forbidPair leftWord rightWord 1 44 h.sym h.rule true false 33 10 136 (by decide +kernel)
theorem c23 : Clause (A P) 0 12 :=
  forbidPair leftWord rightWord 2 3 h.sym h.rule false false 10 36 48 (by decide +kernel)
theorem c24 : Clause (A P) 0 36 :=
  forbidPair leftWord rightWord 2 5 h.sym h.rule false false 10 36 68 (by decide +kernel)
theorem c25 : Clause (A P) 0 260 :=
  forbidPair leftWord rightWord 2 8 h.sym h.rule false false 10 36 132 (by decide +kernel)
theorem c26 : Clause (A P) 0 2097156 :=
  forbidPair leftWord rightWord 2 21 h.sym h.rule true true 36 10 18 (by decide +kernel)
theorem c27 : Clause (A P) 0 36028797018963972 :=
  forbidPair leftWord rightWord 2 55 h.sym h.rule true false 36 10 66 (by decide +kernel)
theorem c28 : Clause (A P) 0 72057594037927940 :=
  forbidPair leftWord rightWord 2 56 h.sym h.rule true false 36 10 72 (by decide +kernel)
theorem c29 : Clause (A P) 0 576460752303423492 :=
  forbidPair leftWord rightWord 2 59 h.sym h.rule true false 36 10 130 (by decide +kernel)
theorem c30 : Clause (A P) 0 1152921504606846980 :=
  forbidPair leftWord rightWord 2 60 h.sym h.rule true false 36 10 136 (by decide +kernel)
theorem c31 : Clause (A P) 0 72 :=
  forbidPair leftWord rightWord 3 6 h.sym h.rule false false 10 48 80 (by decide +kernel)
theorem c32 : Clause (A P) 0 520 :=
  forbidPair leftWord rightWord 3 9 h.sym h.rule false false 10 48 144 (by decide +kernel)
theorem c33 : Clause (A P) 0 8200 :=
  forbidPair leftWord rightWord 3 13 h.sym h.rule true true 48 10 12 (by decide +kernel)
theorem c34 : Clause (A P) 0 2361183241434822606856 :=
  forbidPair leftWord rightWord 3 71 h.sym h.rule true false 48 10 66 (by decide +kernel)
theorem c35 : Clause (A P) 0 9444732965739290427400 :=
  forbidPair leftWord rightWord 3 73 h.sym h.rule true false 48 10 72 (by decide +kernel)
theorem c36 : Clause (A P) 0 37778931862957161709576 :=
  forbidPair leftWord rightWord 3 75 h.sym h.rule true false 48 10 130 (by decide +kernel)
theorem c37 : Clause (A P) 0 151115727451828646838280 :=
  forbidPair leftWord rightWord 3 77 h.sym h.rule true false 48 10 136 (by decide +kernel)
theorem c38 : Clause (A P) 0 48 :=
  forbidPair leftWord rightWord 4 5 h.sym h.rule false false 10 65 68 (by decide +kernel)
theorem c39 : Clause (A P) 0 80 :=
  forbidPair leftWord rightWord 4 6 h.sym h.rule false false 10 65 80 (by decide +kernel)
theorem c40 : Clause (A P) 0 144 :=
  forbidPair leftWord rightWord 4 7 h.sym h.rule false false 10 65 129 (by decide +kernel)
theorem c41 : Clause (A P) 0 16400 :=
  forbidPair leftWord rightWord 4 14 h.sym h.rule true true 65 10 12 (by decide +kernel)
theorem c42 : Clause (A P) 0 8388624 :=
  forbidPair leftWord rightWord 4 23 h.sym h.rule true true 65 10 18 (by decide +kernel)
theorem c43 : Clause (A P) 0 70368744177680 :=
  forbidPair leftWord rightWord 4 46 h.sym h.rule true true 65 10 34 (by decide +kernel)
theorem c44 : Clause (A P) 0 4611686018427387920 :=
  forbidPair leftWord rightWord 4 62 h.sym h.rule true true 65 10 40 (by decide +kernel)
theorem c45 : Clause (A P) 0 302231454903657293676560 :=
  forbidPair leftWord rightWord 4 78 h.sym h.rule true false 65 10 130 (by decide +kernel)
theorem c46 : Clause (A P) 0 1208925819614629174706192 :=
  forbidPair leftWord rightWord 4 80 h.sym h.rule true false 65 10 136 (by decide +kernel)
theorem c47 : Clause (A P) 0 96 :=
  forbidPair leftWord rightWord 5 6 h.sym h.rule false false 10 68 80 (by decide +kernel)
theorem c48 : Clause (A P) 0 288 :=
  forbidPair leftWord rightWord 5 8 h.sym h.rule false false 10 68 132 (by decide +kernel)
theorem c49 : Clause (A P) 0 16777248 :=
  forbidPair leftWord rightWord 5 24 h.sym h.rule true true 68 10 18 (by decide +kernel)
theorem c50 : Clause (A P) 0 140737488355360 :=
  forbidPair leftWord rightWord 5 47 h.sym h.rule true true 68 10 34 (by decide +kernel)
theorem c51 : Clause (A P) 0 18446744073709551648 :=
  forbidPair leftWord rightWord 5 64 h.sym h.rule true true 68 10 40 (by decide +kernel)
theorem c52 : Clause (A P) 0 154742504910672534362390560 :=
  forbidPair leftWord rightWord 5 87 h.sym h.rule true false 68 10 130 (by decide +kernel)
theorem c53 : Clause (A P) 0 309485009821345068724781088 :=
  forbidPair leftWord rightWord 5 88 h.sym h.rule true false 68 10 136 (by decide +kernel)
theorem c54 : Clause (A P) 0 576 :=
  forbidPair leftWord rightWord 6 9 h.sym h.rule false false 10 80 144 (by decide +kernel)
theorem c55 : Clause (A P) 0 65600 :=
  forbidPair leftWord rightWord 6 16 h.sym h.rule true true 80 10 12 (by decide +kernel)
theorem c56 : Clause (A P) 0 562949953421376 :=
  forbidPair leftWord rightWord 6 49 h.sym h.rule true true 80 10 34 (by decide +kernel)
theorem c57 : Clause (A P) 0 36893488147419103296 :=
  forbidPair leftWord rightWord 6 65 h.sym h.rule true true 80 10 40 (by decide +kernel)
theorem c58 : Clause (A P) 0 39614081257132168796771975232 :=
  forbidPair leftWord rightWord 6 95 h.sym h.rule true false 80 10 130 (by decide +kernel)
theorem c59 : Clause (A P) 0 158456325028528675187087900736 :=
  forbidPair leftWord rightWord 6 97 h.sym h.rule true false 80 10 136 (by decide +kernel)
theorem c60 : Clause (A P) 0 384 :=
  forbidPair leftWord rightWord 7 8 h.sym h.rule false false 10 129 132 (by decide +kernel)
theorem c61 : Clause (A P) 0 640 :=
  forbidPair leftWord rightWord 7 9 h.sym h.rule false false 10 129 144 (by decide +kernel)
theorem c62 : Clause (A P) 0 131200 :=
  forbidPair leftWord rightWord 7 17 h.sym h.rule true true 129 10 12 (by decide +kernel)
theorem c63 : Clause (A P) 0 67108992 :=
  forbidPair leftWord rightWord 7 26 h.sym h.rule true true 129 10 18 (by decide +kernel)
theorem c64 : Clause (A P) 0 1125899906842752 :=
  forbidPair leftWord rightWord 7 50 h.sym h.rule true true 129 10 34 (by decide +kernel)
theorem c65 : Clause (A P) 0 73786976294838206592 :=
  forbidPair leftWord rightWord 7 66 h.sym h.rule true true 129 10 40 (by decide +kernel)
theorem c66 : Clause (A P) 0 4835703278458516698824832 :=
  forbidPair leftWord rightWord 7 82 h.sym h.rule true true 129 10 66 (by decide +kernel)
theorem c67 : Clause (A P) 0 1237940039285380274899124352 :=
  forbidPair leftWord rightWord 7 90 h.sym h.rule true true 129 10 72 (by decide +kernel)
theorem c68 : Clause (A P) 0 768 :=
  forbidPair leftWord rightWord 8 9 h.sym h.rule false false 10 132 144 (by decide +kernel)
theorem c69 : Clause (A P) 0 134217984 :=
  forbidPair leftWord rightWord 8 27 h.sym h.rule true true 132 10 18 (by decide +kernel)
theorem c70 : Clause (A P) 0 2251799813685504 :=
  forbidPair leftWord rightWord 8 51 h.sym h.rule true true 132 10 34 (by decide +kernel)
theorem c71 : Clause (A P) 0 295147905179352826112 :=
  forbidPair leftWord rightWord 8 68 h.sym h.rule true true 132 10 40 (by decide +kernel)
theorem c72 : Clause (A P) 0 9671406556917033397649664 :=
  forbidPair leftWord rightWord 8 83 h.sym h.rule true true 132 10 66 (by decide +kernel)
theorem c73 : Clause (A P) 0 4951760157141521099596497152 :=
  forbidPair leftWord rightWord 8 92 h.sym h.rule true true 132 10 72 (by decide +kernel)
theorem c74 : Clause (A P) 0 524800 :=
  forbidPair leftWord rightWord 9 19 h.sym h.rule true true 144 10 12 (by decide +kernel)
theorem c75 : Clause (A P) 0 9007199254741504 :=
  forbidPair leftWord rightWord 9 53 h.sym h.rule true true 144 10 34 (by decide +kernel)
theorem c76 : Clause (A P) 0 590295810358705652224 :=
  forbidPair leftWord rightWord 9 69 h.sym h.rule true true 144 10 40 (by decide +kernel)
theorem c77 : Clause (A P) 0 38685626227668133590598144 :=
  forbidPair leftWord rightWord 9 85 h.sym h.rule true true 144 10 66 (by decide +kernel)
theorem c78 : Clause (A P) 0 9903520314283042199192994304 :=
  forbidPair leftWord rightWord 9 93 h.sym h.rule true true 144 10 72 (by decide +kernel)
theorem c79 : Clause (A P) 0 5120 :=
  forbidPair leftWord rightWord 10 12 h.sym h.rule false false 12 18 34 (by decide +kernel)
theorem c80 : Clause (A P) 0 9216 :=
  forbidPair leftWord rightWord 10 13 h.sym h.rule false false 12 18 48 (by decide +kernel)
theorem c81 : Clause (A P) 0 33792 :=
  forbidPair leftWord rightWord 10 15 h.sym h.rule false false 12 18 66 (by decide +kernel)
theorem c82 : Clause (A P) 0 66560 :=
  forbidPair leftWord rightWord 10 16 h.sym h.rule false false 12 18 80 (by decide +kernel)
theorem c83 : Clause (A P) 0 263168 :=
  forbidPair leftWord rightWord 10 18 h.sym h.rule false false 12 18 130 (by decide +kernel)
theorem c84 : Clause (A P) 0 525312 :=
  forbidPair leftWord rightWord 10 19 h.sym h.rule false false 12 18 144 (by decide +kernel)
theorem c85 : Clause (A P) 0 2098176 :=
  forbidPair leftWord rightWord 10 21 h.sym h.rule true false 18 12 36 (by decide +kernel)
theorem c86 : Clause (A P) 0 4195328 :=
  forbidPair leftWord rightWord 10 22 h.sym h.rule true false 18 12 40 (by decide +kernel)
theorem c87 : Clause (A P) 0 16778240 :=
  forbidPair leftWord rightWord 10 24 h.sym h.rule true false 18 12 68 (by decide +kernel)
theorem c88 : Clause (A P) 0 33555456 :=
  forbidPair leftWord rightWord 10 25 h.sym h.rule true false 18 12 72 (by decide +kernel)
theorem c89 : Clause (A P) 0 134218752 :=
  forbidPair leftWord rightWord 10 27 h.sym h.rule true false 18 12 132 (by decide +kernel)
theorem c90 : Clause (A P) 0 268436480 :=
  forbidPair leftWord rightWord 10 28 h.sym h.rule true false 18 12 136 (by decide +kernel)
theorem c91 : Clause (A P) 0 6144 :=
  forbidPair leftWord rightWord 11 12 h.sym h.rule false false 12 33 34 (by decide +kernel)
theorem c92 : Clause (A P) 0 10240 :=
  forbidPair leftWord rightWord 11 13 h.sym h.rule false false 12 33 48 (by decide +kernel)
theorem c93 : Clause (A P) 0 18432 :=
  forbidPair leftWord rightWord 11 14 h.sym h.rule false false 12 33 65 (by decide +kernel)
theorem c94 : Clause (A P) 0 133120 :=
  forbidPair leftWord rightWord 11 17 h.sym h.rule false false 12 33 129 (by decide +kernel)
theorem c95 : Clause (A P) 0 536872960 :=
  forbidPair leftWord rightWord 11 29 h.sym h.rule true true 33 12 20 (by decide +kernel)
theorem c96 : Clause (A P) 0 549755815936 :=
  forbidPair leftWord rightWord 11 39 h.sym h.rule true false 33 12 68 (by decide +kernel)
theorem c97 : Clause (A P) 0 1099511629824 :=
  forbidPair leftWord rightWord 11 40 h.sym h.rule true false 33 12 72 (by decide +kernel)
theorem c98 : Clause (A P) 0 8796093024256 :=
  forbidPair leftWord rightWord 11 43 h.sym h.rule true false 33 12 132 (by decide +kernel)
theorem c99 : Clause (A P) 0 17592186046464 :=
  forbidPair leftWord rightWord 11 44 h.sym h.rule true false 33 12 136 (by decide +kernel)
theorem c100 : Clause (A P) 0 12288 :=
  forbidPair leftWord rightWord 12 13 h.sym h.rule false false 12 34 48 (by decide +kernel)
theorem c101 : Clause (A P) 0 36864 :=
  forbidPair leftWord rightWord 12 15 h.sym h.rule false false 12 34 66 (by decide +kernel)
theorem c102 : Clause (A P) 0 266240 :=
  forbidPair leftWord rightWord 12 18 h.sym h.rule false false 12 34 130 (by decide +kernel)
theorem c103 : Clause (A P) 0 1073745920 :=
  forbidPair leftWord rightWord 12 30 h.sym h.rule true true 34 12 20 (by decide +kernel)
theorem c104 : Clause (A P) 0 140737488359424 :=
  forbidPair leftWord rightWord 12 47 h.sym h.rule true false 34 12 68 (by decide +kernel)
theorem c105 : Clause (A P) 0 281474976714752 :=
  forbidPair leftWord rightWord 12 48 h.sym h.rule true false 34 12 72 (by decide +kernel)
theorem c106 : Clause (A P) 0 2251799813689344 :=
  forbidPair leftWord rightWord 12 51 h.sym h.rule true false 34 12 132 (by decide +kernel)
theorem c107 : Clause (A P) 0 4503599627374592 :=
  forbidPair leftWord rightWord 12 52 h.sym h.rule true false 34 12 136 (by decide +kernel)
theorem c108 : Clause (A P) 0 73728 :=
  forbidPair leftWord rightWord 13 16 h.sym h.rule false false 12 48 80 (by decide +kernel)
theorem c109 : Clause (A P) 0 532480 :=
  forbidPair leftWord rightWord 13 19 h.sym h.rule false false 12 48 144 (by decide +kernel)
theorem c110 : Clause (A P) 0 4722366482869645221888 :=
  forbidPair leftWord rightWord 13 72 h.sym h.rule true false 48 12 68 (by decide +kernel)
theorem c111 : Clause (A P) 0 9444732965739290435584 :=
  forbidPair leftWord rightWord 13 73 h.sym h.rule true false 48 12 72 (by decide +kernel)
theorem c112 : Clause (A P) 0 75557863725914323427328 :=
  forbidPair leftWord rightWord 13 76 h.sym h.rule true false 48 12 132 (by decide +kernel)
theorem c113 : Clause (A P) 0 151115727451828646846464 :=
  forbidPair leftWord rightWord 13 77 h.sym h.rule true false 48 12 136 (by decide +kernel)
theorem c114 : Clause (A P) 0 49152 :=
  forbidPair leftWord rightWord 14 15 h.sym h.rule false false 12 65 66 (by decide +kernel)
theorem c115 : Clause (A P) 0 81920 :=
  forbidPair leftWord rightWord 14 16 h.sym h.rule false false 12 65 80 (by decide +kernel)
theorem c116 : Clause (A P) 0 147456 :=
  forbidPair leftWord rightWord 14 17 h.sym h.rule false false 12 65 129 (by decide +kernel)
theorem c117 : Clause (A P) 0 4294983680 :=
  forbidPair leftWord rightWord 14 32 h.sym h.rule true true 65 12 20 (by decide +kernel)
theorem c118 : Clause (A P) 0 18014398509498368 :=
  forbidPair leftWord rightWord 14 54 h.sym h.rule true true 65 12 36 (by decide +kernel)
theorem c119 : Clause (A P) 0 4611686018427404288 :=
  forbidPair leftWord rightWord 14 62 h.sym h.rule true true 65 12 40 (by decide +kernel)
theorem c120 : Clause (A P) 0 604462909807314587369472 :=
  forbidPair leftWord rightWord 14 79 h.sym h.rule true false 65 12 132 (by decide +kernel)
theorem c121 : Clause (A P) 0 1208925819614629174722560 :=
  forbidPair leftWord rightWord 14 80 h.sym h.rule true false 65 12 136 (by decide +kernel)
theorem c122 : Clause (A P) 0 98304 :=
  forbidPair leftWord rightWord 15 16 h.sym h.rule false false 12 66 80 (by decide +kernel)
theorem c123 : Clause (A P) 0 294912 :=
  forbidPair leftWord rightWord 15 18 h.sym h.rule false false 12 66 130 (by decide +kernel)
theorem c124 : Clause (A P) 0 8589967360 :=
  forbidPair leftWord rightWord 15 33 h.sym h.rule true true 66 12 20 (by decide +kernel)
theorem c125 : Clause (A P) 0 36028797018996736 :=
  forbidPair leftWord rightWord 15 55 h.sym h.rule true true 66 12 36 (by decide +kernel)
theorem c126 : Clause (A P) 0 9223372036854808576 :=
  forbidPair leftWord rightWord 15 63 h.sym h.rule true true 66 12 40 (by decide +kernel)
theorem c127 : Clause (A P) 0 9671406556917033397682176 :=
  forbidPair leftWord rightWord 15 83 h.sym h.rule true false 66 12 132 (by decide +kernel)
theorem c128 : Clause (A P) 0 19342813113834066795331584 :=
  forbidPair leftWord rightWord 15 84 h.sym h.rule true false 66 12 136 (by decide +kernel)
theorem c129 : Clause (A P) 0 589824 :=
  forbidPair leftWord rightWord 16 19 h.sym h.rule false false 12 80 144 (by decide +kernel)
theorem c130 : Clause (A P) 0 144115188075921408 :=
  forbidPair leftWord rightWord 16 57 h.sym h.rule true true 80 12 36 (by decide +kernel)
theorem c131 : Clause (A P) 0 36893488147419168768 :=
  forbidPair leftWord rightWord 16 65 h.sym h.rule true true 80 12 40 (by decide +kernel)
theorem c132 : Clause (A P) 0 79228162514264337593544015872 :=
  forbidPair leftWord rightWord 16 96 h.sym h.rule true false 80 12 132 (by decide +kernel)
theorem c133 : Clause (A P) 0 158456325028528675187087966208 :=
  forbidPair leftWord rightWord 16 97 h.sym h.rule true false 80 12 136 (by decide +kernel)
theorem c134 : Clause (A P) 0 393216 :=
  forbidPair leftWord rightWord 17 18 h.sym h.rule false false 12 129 130 (by decide +kernel)
theorem c135 : Clause (A P) 0 655360 :=
  forbidPair leftWord rightWord 17 19 h.sym h.rule false false 12 129 144 (by decide +kernel)
theorem c136 : Clause (A P) 0 34359869440 :=
  forbidPair leftWord rightWord 17 35 h.sym h.rule true true 129 12 20 (by decide +kernel)
theorem c137 : Clause (A P) 0 288230376151842816 :=
  forbidPair leftWord rightWord 17 58 h.sym h.rule true true 129 12 36 (by decide +kernel)
theorem c138 : Clause (A P) 0 73786976294838337536 :=
  forbidPair leftWord rightWord 17 66 h.sym h.rule true true 129 12 40 (by decide +kernel)
theorem c139 : Clause (A P) 0 77371252455336267181326336 :=
  forbidPair leftWord rightWord 17 86 h.sym h.rule true true 129 12 68 (by decide +kernel)
theorem c140 : Clause (A P) 0 1237940039285380274899255296 :=
  forbidPair leftWord rightWord 17 90 h.sym h.rule true true 129 12 72 (by decide +kernel)
theorem c141 : Clause (A P) 0 786432 :=
  forbidPair leftWord rightWord 18 19 h.sym h.rule false false 12 130 144 (by decide +kernel)
theorem c142 : Clause (A P) 0 68719738880 :=
  forbidPair leftWord rightWord 18 36 h.sym h.rule true true 130 12 20 (by decide +kernel)
theorem c143 : Clause (A P) 0 576460752303685632 :=
  forbidPair leftWord rightWord 18 59 h.sym h.rule true true 130 12 36 (by decide +kernel)
theorem c144 : Clause (A P) 0 147573952589676675072 :=
  forbidPair leftWord rightWord 18 67 h.sym h.rule true true 130 12 40 (by decide +kernel)
theorem c145 : Clause (A P) 0 154742504910672534362652672 :=
  forbidPair leftWord rightWord 18 87 h.sym h.rule true true 130 12 68 (by decide +kernel)
theorem c146 : Clause (A P) 0 2475880078570760549798510592 :=
  forbidPair leftWord rightWord 18 91 h.sym h.rule true true 130 12 72 (by decide +kernel)
theorem c147 : Clause (A P) 0 2305843009214218240 :=
  forbidPair leftWord rightWord 19 61 h.sym h.rule true true 144 12 36 (by decide +kernel)
theorem c148 : Clause (A P) 0 590295810358706176000 :=
  forbidPair leftWord rightWord 19 69 h.sym h.rule true true 144 12 40 (by decide +kernel)
theorem c149 : Clause (A P) 0 618970019642690137450086400 :=
  forbidPair leftWord rightWord 19 89 h.sym h.rule true true 144 12 68 (by decide +kernel)
theorem c150 : Clause (A P) 0 9903520314283042199193518080 :=
  forbidPair leftWord rightWord 19 93 h.sym h.rule true true 144 12 72 (by decide +kernel)
end EFL13M33Three.Vacancy.R64
