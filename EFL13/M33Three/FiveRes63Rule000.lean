module
public import EFL13.M33Three.FiveRes63Start

@[expose] public section
namespace EFL13M33Three.Vacancy.R63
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
theorem c7 : Clause (A P) 0 17179869185 :=
  forbidPair leftWord rightWord 0 34 h.sym h.rule true false 20 10 40 (by decide +kernel)
theorem c8 : Clause (A P) 0 68719476737 :=
  forbidPair leftWord rightWord 0 36 h.sym h.rule true false 20 10 72 (by decide +kernel)
theorem c9 : Clause (A P) 0 274877906945 :=
  forbidPair leftWord rightWord 0 38 h.sym h.rule true false 20 10 130 (by decide +kernel)
theorem c10 : Clause (A P) 0 549755813889 :=
  forbidPair leftWord rightWord 0 39 h.sym h.rule true false 20 10 136 (by decide +kernel)
theorem c11 : Clause (A P) 0 6 :=
  forbidPair leftWord rightWord 1 2 h.sym h.rule false false 10 33 36 (by decide +kernel)
theorem c12 : Clause (A P) 0 10 :=
  forbidPair leftWord rightWord 1 3 h.sym h.rule false false 10 33 48 (by decide +kernel)
theorem c13 : Clause (A P) 0 18 :=
  forbidPair leftWord rightWord 1 4 h.sym h.rule false false 10 33 65 (by decide +kernel)
theorem c14 : Clause (A P) 0 130 :=
  forbidPair leftWord rightWord 1 7 h.sym h.rule false false 10 33 129 (by decide +kernel)
theorem c15 : Clause (A P) 0 1026 :=
  forbidPair leftWord rightWord 1 10 h.sym h.rule false false 10 33 160 (by decide +kernel)
theorem c16 : Clause (A P) 0 8194 :=
  forbidPair leftWord rightWord 1 13 h.sym h.rule true true 33 10 12 (by decide +kernel)
theorem c17 : Clause (A P) 0 4194306 :=
  forbidPair leftWord rightWord 1 22 h.sym h.rule true true 33 10 18 (by decide +kernel)
theorem c18 : Clause (A P) 0 8796093022210 :=
  forbidPair leftWord rightWord 1 43 h.sym h.rule true false 33 10 72 (by decide +kernel)
theorem c19 : Clause (A P) 0 35184372088834 :=
  forbidPair leftWord rightWord 1 45 h.sym h.rule true false 33 10 130 (by decide +kernel)
theorem c20 : Clause (A P) 0 140737488355330 :=
  forbidPair leftWord rightWord 1 47 h.sym h.rule true false 33 10 136 (by decide +kernel)
theorem c21 : Clause (A P) 0 12 :=
  forbidPair leftWord rightWord 2 3 h.sym h.rule false false 10 36 48 (by decide +kernel)
theorem c22 : Clause (A P) 0 36 :=
  forbidPair leftWord rightWord 2 5 h.sym h.rule false false 10 36 68 (by decide +kernel)
theorem c23 : Clause (A P) 0 260 :=
  forbidPair leftWord rightWord 2 8 h.sym h.rule false false 10 36 132 (by decide +kernel)
theorem c24 : Clause (A P) 0 1028 :=
  forbidPair leftWord rightWord 2 10 h.sym h.rule false false 10 36 160 (by decide +kernel)
theorem c25 : Clause (A P) 0 8388612 :=
  forbidPair leftWord rightWord 2 23 h.sym h.rule true true 36 10 18 (by decide +kernel)
theorem c26 : Clause (A P) 0 2251799813685252 :=
  forbidPair leftWord rightWord 2 51 h.sym h.rule true false 36 10 72 (by decide +kernel)
theorem c27 : Clause (A P) 0 18014398509481988 :=
  forbidPair leftWord rightWord 2 54 h.sym h.rule true false 36 10 130 (by decide +kernel)
theorem c28 : Clause (A P) 0 36028797018963972 :=
  forbidPair leftWord rightWord 2 55 h.sym h.rule true false 36 10 136 (by decide +kernel)
theorem c29 : Clause (A P) 0 72 :=
  forbidPair leftWord rightWord 3 6 h.sym h.rule false false 10 48 80 (by decide +kernel)
theorem c30 : Clause (A P) 0 520 :=
  forbidPair leftWord rightWord 3 9 h.sym h.rule false false 10 48 144 (by decide +kernel)
theorem c31 : Clause (A P) 0 1032 :=
  forbidPair leftWord rightWord 3 10 h.sym h.rule false false 10 48 160 (by decide +kernel)
theorem c32 : Clause (A P) 0 16392 :=
  forbidPair leftWord rightWord 3 14 h.sym h.rule true true 48 10 12 (by decide +kernel)
theorem c33 : Clause (A P) 0 295147905179352825864 :=
  forbidPair leftWord rightWord 3 68 h.sym h.rule true false 48 10 72 (by decide +kernel)
theorem c34 : Clause (A P) 0 1180591620717411303432 :=
  forbidPair leftWord rightWord 3 70 h.sym h.rule true false 48 10 130 (by decide +kernel)
theorem c35 : Clause (A P) 0 4722366482869645213704 :=
  forbidPair leftWord rightWord 3 72 h.sym h.rule true false 48 10 136 (by decide +kernel)
theorem c36 : Clause (A P) 0 48 :=
  forbidPair leftWord rightWord 4 5 h.sym h.rule false false 10 65 68 (by decide +kernel)
theorem c37 : Clause (A P) 0 80 :=
  forbidPair leftWord rightWord 4 6 h.sym h.rule false false 10 65 80 (by decide +kernel)
theorem c38 : Clause (A P) 0 144 :=
  forbidPair leftWord rightWord 4 7 h.sym h.rule false false 10 65 129 (by decide +kernel)
theorem c39 : Clause (A P) 0 2064 :=
  forbidPair leftWord rightWord 4 11 h.sym h.rule false false 10 65 192 (by decide +kernel)
theorem c40 : Clause (A P) 0 32784 :=
  forbidPair leftWord rightWord 4 15 h.sym h.rule true true 65 10 12 (by decide +kernel)
theorem c41 : Clause (A P) 0 33554448 :=
  forbidPair leftWord rightWord 4 25 h.sym h.rule true true 65 10 18 (by decide +kernel)
theorem c42 : Clause (A P) 0 288230376151711760 :=
  forbidPair leftWord rightWord 4 58 h.sym h.rule true true 65 10 40 (by decide +kernel)
theorem c43 : Clause (A P) 0 18889465931478580854800 :=
  forbidPair leftWord rightWord 4 74 h.sym h.rule true false 65 10 130 (by decide +kernel)
theorem c44 : Clause (A P) 0 75557863725914323419152 :=
  forbidPair leftWord rightWord 4 76 h.sym h.rule true false 65 10 136 (by decide +kernel)
theorem c45 : Clause (A P) 0 96 :=
  forbidPair leftWord rightWord 5 6 h.sym h.rule false false 10 68 80 (by decide +kernel)
theorem c46 : Clause (A P) 0 288 :=
  forbidPair leftWord rightWord 5 8 h.sym h.rule false false 10 68 132 (by decide +kernel)
theorem c47 : Clause (A P) 0 2080 :=
  forbidPair leftWord rightWord 5 11 h.sym h.rule false false 10 68 192 (by decide +kernel)
theorem c48 : Clause (A P) 0 67108896 :=
  forbidPair leftWord rightWord 5 26 h.sym h.rule true true 68 10 18 (by decide +kernel)
theorem c49 : Clause (A P) 0 576460752303423520 :=
  forbidPair leftWord rightWord 5 59 h.sym h.rule true true 68 10 40 (by decide +kernel)
theorem c50 : Clause (A P) 0 1208925819614629174706208 :=
  forbidPair leftWord rightWord 5 80 h.sym h.rule true false 68 10 130 (by decide +kernel)
theorem c51 : Clause (A P) 0 2417851639229258349412384 :=
  forbidPair leftWord rightWord 5 81 h.sym h.rule true false 68 10 136 (by decide +kernel)
theorem c52 : Clause (A P) 0 576 :=
  forbidPair leftWord rightWord 6 9 h.sym h.rule false false 10 80 144 (by decide +kernel)
theorem c53 : Clause (A P) 0 2112 :=
  forbidPair leftWord rightWord 6 11 h.sym h.rule false false 10 80 192 (by decide +kernel)
theorem c54 : Clause (A P) 0 65600 :=
  forbidPair leftWord rightWord 6 16 h.sym h.rule true true 80 10 12 (by decide +kernel)
theorem c55 : Clause (A P) 0 1152921504606847040 :=
  forbidPair leftWord rightWord 6 60 h.sym h.rule true true 80 10 40 (by decide +kernel)
theorem c56 : Clause (A P) 0 1237940039285380274899124288 :=
  forbidPair leftWord rightWord 6 90 h.sym h.rule true false 80 10 130 (by decide +kernel)
theorem c57 : Clause (A P) 0 4951760157141521099596496960 :=
  forbidPair leftWord rightWord 6 92 h.sym h.rule true false 80 10 136 (by decide +kernel)
theorem c58 : Clause (A P) 0 384 :=
  forbidPair leftWord rightWord 7 8 h.sym h.rule false false 10 129 132 (by decide +kernel)
theorem c59 : Clause (A P) 0 640 :=
  forbidPair leftWord rightWord 7 9 h.sym h.rule false false 10 129 144 (by decide +kernel)
theorem c60 : Clause (A P) 0 1152 :=
  forbidPair leftWord rightWord 7 10 h.sym h.rule false false 10 129 160 (by decide +kernel)
theorem c61 : Clause (A P) 0 2176 :=
  forbidPair leftWord rightWord 7 11 h.sym h.rule false false 10 129 192 (by decide +kernel)
theorem c62 : Clause (A P) 0 131200 :=
  forbidPair leftWord rightWord 7 17 h.sym h.rule true true 129 10 12 (by decide +kernel)
theorem c63 : Clause (A P) 0 268435584 :=
  forbidPair leftWord rightWord 7 28 h.sym h.rule true true 129 10 18 (by decide +kernel)
theorem c64 : Clause (A P) 0 2305843009213694080 :=
  forbidPair leftWord rightWord 7 61 h.sym h.rule true true 129 10 40 (by decide +kernel)
theorem c65 : Clause (A P) 0 19342813113834066795298944 :=
  forbidPair leftWord rightWord 7 84 h.sym h.rule true true 129 10 72 (by decide +kernel)
theorem c66 : Clause (A P) 0 768 :=
  forbidPair leftWord rightWord 8 9 h.sym h.rule false false 10 132 144 (by decide +kernel)
theorem c67 : Clause (A P) 0 1280 :=
  forbidPair leftWord rightWord 8 10 h.sym h.rule false false 10 132 160 (by decide +kernel)
theorem c68 : Clause (A P) 0 2304 :=
  forbidPair leftWord rightWord 8 11 h.sym h.rule false false 10 132 192 (by decide +kernel)
theorem c69 : Clause (A P) 0 536871168 :=
  forbidPair leftWord rightWord 8 29 h.sym h.rule true true 132 10 18 (by decide +kernel)
theorem c70 : Clause (A P) 0 9223372036854776064 :=
  forbidPair leftWord rightWord 8 63 h.sym h.rule true true 132 10 40 (by decide +kernel)
theorem c71 : Clause (A P) 0 77371252455336267181195520 :=
  forbidPair leftWord rightWord 8 86 h.sym h.rule true true 132 10 72 (by decide +kernel)
theorem c72 : Clause (A P) 0 1536 :=
  forbidPair leftWord rightWord 9 10 h.sym h.rule false false 10 144 160 (by decide +kernel)
theorem c73 : Clause (A P) 0 2560 :=
  forbidPair leftWord rightWord 9 11 h.sym h.rule false false 10 144 192 (by decide +kernel)
theorem c74 : Clause (A P) 0 524800 :=
  forbidPair leftWord rightWord 9 19 h.sym h.rule true true 144 10 12 (by decide +kernel)
theorem c75 : Clause (A P) 0 18446744073709552128 :=
  forbidPair leftWord rightWord 9 64 h.sym h.rule true true 144 10 40 (by decide +kernel)
theorem c76 : Clause (A P) 0 154742504910672534362391040 :=
  forbidPair leftWord rightWord 9 87 h.sym h.rule true true 144 10 72 (by decide +kernel)
theorem c77 : Clause (A P) 0 3072 :=
  forbidPair leftWord rightWord 10 11 h.sym h.rule false false 10 160 192 (by decide +kernel)
theorem c78 : Clause (A P) 0 1049600 :=
  forbidPair leftWord rightWord 10 20 h.sym h.rule true true 160 10 12 (by decide +kernel)
theorem c79 : Clause (A P) 0 2147484672 :=
  forbidPair leftWord rightWord 10 31 h.sym h.rule true true 160 10 18 (by decide +kernel)
theorem c80 : Clause (A P) 0 309485009821345068724782080 :=
  forbidPair leftWord rightWord 10 88 h.sym h.rule true true 160 10 72 (by decide +kernel)
theorem c81 : Clause (A P) 0 2099200 :=
  forbidPair leftWord rightWord 11 21 h.sym h.rule true true 192 10 12 (by decide +kernel)
theorem c82 : Clause (A P) 0 4294969344 :=
  forbidPair leftWord rightWord 11 32 h.sym h.rule true true 192 10 18 (by decide +kernel)
theorem c83 : Clause (A P) 0 36893488147419105280 :=
  forbidPair leftWord rightWord 11 65 h.sym h.rule true true 192 10 40 (by decide +kernel)
theorem c84 : Clause (A P) 0 20480 :=
  forbidPair leftWord rightWord 12 14 h.sym h.rule false false 12 18 48 (by decide +kernel)
theorem c85 : Clause (A P) 0 69632 :=
  forbidPair leftWord rightWord 12 16 h.sym h.rule false false 12 18 80 (by decide +kernel)
theorem c86 : Clause (A P) 0 266240 :=
  forbidPair leftWord rightWord 12 18 h.sym h.rule false false 12 18 130 (by decide +kernel)
theorem c87 : Clause (A P) 0 528384 :=
  forbidPair leftWord rightWord 12 19 h.sym h.rule false false 12 18 144 (by decide +kernel)
theorem c88 : Clause (A P) 0 8392704 :=
  forbidPair leftWord rightWord 12 23 h.sym h.rule true false 18 12 36 (by decide +kernel)
theorem c89 : Clause (A P) 0 16781312 :=
  forbidPair leftWord rightWord 12 24 h.sym h.rule true false 18 12 40 (by decide +kernel)
theorem c90 : Clause (A P) 0 67112960 :=
  forbidPair leftWord rightWord 12 26 h.sym h.rule true false 18 12 68 (by decide +kernel)
theorem c91 : Clause (A P) 0 134221824 :=
  forbidPair leftWord rightWord 12 27 h.sym h.rule true false 18 12 72 (by decide +kernel)
theorem c92 : Clause (A P) 0 536875008 :=
  forbidPair leftWord rightWord 12 29 h.sym h.rule true false 18 12 132 (by decide +kernel)
theorem c93 : Clause (A P) 0 1073745920 :=
  forbidPair leftWord rightWord 12 30 h.sym h.rule true false 18 12 136 (by decide +kernel)
theorem c94 : Clause (A P) 0 24576 :=
  forbidPair leftWord rightWord 13 14 h.sym h.rule false false 12 33 48 (by decide +kernel)
theorem c95 : Clause (A P) 0 40960 :=
  forbidPair leftWord rightWord 13 15 h.sym h.rule false false 12 33 65 (by decide +kernel)
theorem c96 : Clause (A P) 0 139264 :=
  forbidPair leftWord rightWord 13 17 h.sym h.rule false false 12 33 129 (by decide +kernel)
theorem c97 : Clause (A P) 0 1056768 :=
  forbidPair leftWord rightWord 13 20 h.sym h.rule false false 12 33 160 (by decide +kernel)
theorem c98 : Clause (A P) 0 8589942784 :=
  forbidPair leftWord rightWord 13 33 h.sym h.rule true true 33 12 20 (by decide +kernel)
theorem c99 : Clause (A P) 0 4398046519296 :=
  forbidPair leftWord rightWord 13 42 h.sym h.rule true false 33 12 68 (by decide +kernel)
theorem c100 : Clause (A P) 0 8796093030400 :=
  forbidPair leftWord rightWord 13 43 h.sym h.rule true false 33 12 72 (by decide +kernel)
theorem c101 : Clause (A P) 0 70368744185856 :=
  forbidPair leftWord rightWord 13 46 h.sym h.rule true false 33 12 132 (by decide +kernel)
theorem c102 : Clause (A P) 0 140737488363520 :=
  forbidPair leftWord rightWord 13 47 h.sym h.rule true false 33 12 136 (by decide +kernel)
theorem c103 : Clause (A P) 0 81920 :=
  forbidPair leftWord rightWord 14 16 h.sym h.rule false false 12 48 80 (by decide +kernel)
theorem c104 : Clause (A P) 0 540672 :=
  forbidPair leftWord rightWord 14 19 h.sym h.rule false false 12 48 144 (by decide +kernel)
theorem c105 : Clause (A P) 0 1064960 :=
  forbidPair leftWord rightWord 14 20 h.sym h.rule false false 12 48 160 (by decide +kernel)
theorem c106 : Clause (A P) 0 147573952589676429312 :=
  forbidPair leftWord rightWord 14 67 h.sym h.rule true false 48 12 68 (by decide +kernel)
theorem c107 : Clause (A P) 0 295147905179352842240 :=
  forbidPair leftWord rightWord 14 68 h.sym h.rule true false 48 12 72 (by decide +kernel)
theorem c108 : Clause (A P) 0 2361183241434822623232 :=
  forbidPair leftWord rightWord 14 71 h.sym h.rule true false 48 12 132 (by decide +kernel)
theorem c109 : Clause (A P) 0 4722366482869645230080 :=
  forbidPair leftWord rightWord 14 72 h.sym h.rule true false 48 12 136 (by decide +kernel)
theorem c110 : Clause (A P) 0 98304 :=
  forbidPair leftWord rightWord 15 16 h.sym h.rule false false 12 65 80 (by decide +kernel)
theorem c111 : Clause (A P) 0 163840 :=
  forbidPair leftWord rightWord 15 17 h.sym h.rule false false 12 65 129 (by decide +kernel)
theorem c112 : Clause (A P) 0 2129920 :=
  forbidPair leftWord rightWord 15 21 h.sym h.rule false false 12 65 192 (by decide +kernel)
theorem c113 : Clause (A P) 0 34359771136 :=
  forbidPair leftWord rightWord 15 35 h.sym h.rule true true 65 12 20 (by decide +kernel)
theorem c114 : Clause (A P) 0 1125899906875392 :=
  forbidPair leftWord rightWord 15 50 h.sym h.rule true true 65 12 36 (by decide +kernel)
theorem c115 : Clause (A P) 0 288230376151744512 :=
  forbidPair leftWord rightWord 15 58 h.sym h.rule true true 65 12 40 (by decide +kernel)
theorem c116 : Clause (A P) 0 37778931862957161742336 :=
  forbidPair leftWord rightWord 15 75 h.sym h.rule true false 65 12 132 (by decide +kernel)
theorem c117 : Clause (A P) 0 75557863725914323451904 :=
  forbidPair leftWord rightWord 15 76 h.sym h.rule true false 65 12 136 (by decide +kernel)
theorem c118 : Clause (A P) 0 589824 :=
  forbidPair leftWord rightWord 16 19 h.sym h.rule false false 12 80 144 (by decide +kernel)
theorem c119 : Clause (A P) 0 2162688 :=
  forbidPair leftWord rightWord 16 21 h.sym h.rule false false 12 80 192 (by decide +kernel)
theorem c120 : Clause (A P) 0 4503599627436032 :=
  forbidPair leftWord rightWord 16 52 h.sym h.rule true true 80 12 36 (by decide +kernel)
theorem c121 : Clause (A P) 0 1152921504606912512 :=
  forbidPair leftWord rightWord 16 60 h.sym h.rule true true 80 12 40 (by decide +kernel)
theorem c122 : Clause (A P) 0 2475880078570760549798313984 :=
  forbidPair leftWord rightWord 16 91 h.sym h.rule true false 80 12 132 (by decide +kernel)
theorem c123 : Clause (A P) 0 4951760157141521099596562432 :=
  forbidPair leftWord rightWord 16 92 h.sym h.rule true false 80 12 136 (by decide +kernel)
theorem c124 : Clause (A P) 0 393216 :=
  forbidPair leftWord rightWord 17 18 h.sym h.rule false false 12 129 130 (by decide +kernel)
theorem c125 : Clause (A P) 0 655360 :=
  forbidPair leftWord rightWord 17 19 h.sym h.rule false false 12 129 144 (by decide +kernel)
theorem c126 : Clause (A P) 0 1179648 :=
  forbidPair leftWord rightWord 17 20 h.sym h.rule false false 12 129 160 (by decide +kernel)
theorem c127 : Clause (A P) 0 2228224 :=
  forbidPair leftWord rightWord 17 21 h.sym h.rule false false 12 129 192 (by decide +kernel)
theorem c128 : Clause (A P) 0 137439084544 :=
  forbidPair leftWord rightWord 17 37 h.sym h.rule true true 129 12 20 (by decide +kernel)
theorem c129 : Clause (A P) 0 9007199254872064 :=
  forbidPair leftWord rightWord 17 53 h.sym h.rule true true 129 12 36 (by decide +kernel)
theorem c130 : Clause (A P) 0 2305843009213825024 :=
  forbidPair leftWord rightWord 17 61 h.sym h.rule true true 129 12 40 (by decide +kernel)
theorem c131 : Clause (A P) 0 604462909807314587484160 :=
  forbidPair leftWord rightWord 17 79 h.sym h.rule true true 129 12 68 (by decide +kernel)
theorem c132 : Clause (A P) 0 19342813113834066795429888 :=
  forbidPair leftWord rightWord 17 84 h.sym h.rule true true 129 12 72 (by decide +kernel)
theorem c133 : Clause (A P) 0 786432 :=
  forbidPair leftWord rightWord 18 19 h.sym h.rule false false 12 130 144 (by decide +kernel)
theorem c134 : Clause (A P) 0 1310720 :=
  forbidPair leftWord rightWord 18 20 h.sym h.rule false false 12 130 160 (by decide +kernel)
theorem c135 : Clause (A P) 0 2359296 :=
  forbidPair leftWord rightWord 18 21 h.sym h.rule false false 12 130 192 (by decide +kernel)
theorem c136 : Clause (A P) 0 274878169088 :=
  forbidPair leftWord rightWord 18 38 h.sym h.rule true true 130 12 20 (by decide +kernel)
theorem c137 : Clause (A P) 0 18014398509744128 :=
  forbidPair leftWord rightWord 18 54 h.sym h.rule true true 130 12 36 (by decide +kernel)
theorem c138 : Clause (A P) 0 4611686018427650048 :=
  forbidPair leftWord rightWord 18 62 h.sym h.rule true true 130 12 40 (by decide +kernel)
theorem c139 : Clause (A P) 0 1208925819614629174968320 :=
  forbidPair leftWord rightWord 18 80 h.sym h.rule true true 130 12 68 (by decide +kernel)
theorem c140 : Clause (A P) 0 38685626227668133590859776 :=
  forbidPair leftWord rightWord 18 85 h.sym h.rule true true 130 12 72 (by decide +kernel)
theorem c141 : Clause (A P) 0 1572864 :=
  forbidPair leftWord rightWord 19 20 h.sym h.rule false false 12 144 160 (by decide +kernel)
theorem c142 : Clause (A P) 0 2621440 :=
  forbidPair leftWord rightWord 19 21 h.sym h.rule false false 12 144 192 (by decide +kernel)
theorem c143 : Clause (A P) 0 72057594038452224 :=
  forbidPair leftWord rightWord 19 56 h.sym h.rule true true 144 12 36 (by decide +kernel)
theorem c144 : Clause (A P) 0 18446744073710075904 :=
  forbidPair leftWord rightWord 19 64 h.sym h.rule true true 144 12 40 (by decide +kernel)
theorem c145 : Clause (A P) 0 4835703278458516699348992 :=
  forbidPair leftWord rightWord 19 82 h.sym h.rule true true 144 12 68 (by decide +kernel)
theorem c146 : Clause (A P) 0 154742504910672534362914816 :=
  forbidPair leftWord rightWord 19 87 h.sym h.rule true true 144 12 72 (by decide +kernel)
theorem c147 : Clause (A P) 0 3145728 :=
  forbidPair leftWord rightWord 20 21 h.sym h.rule false false 12 160 192 (by decide +kernel)
theorem c148 : Clause (A P) 0 1099512676352 :=
  forbidPair leftWord rightWord 20 40 h.sym h.rule true true 160 12 20 (by decide +kernel)
theorem c149 : Clause (A P) 0 9671406556917033398697984 :=
  forbidPair leftWord rightWord 20 83 h.sym h.rule true true 160 12 68 (by decide +kernel)
theorem c150 : Clause (A P) 0 309485009821345068725829632 :=
  forbidPair leftWord rightWord 20 88 h.sym h.rule true true 160 12 72 (by decide +kernel)
end EFL13M33Three.Vacancy.R63
