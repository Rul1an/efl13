module
public import EFL13.M33Three.FiveRes62Start

@[expose] public section
namespace EFL13M33Three.Vacancy.R62
open EFLOuter8 Res
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
variable {P : Block → Block → Prop} (h : Instance P)
include h
theorem c1 : Clause (A P) 0 3 :=
  forbidPair leftWord rightWord 0 1 h.sym h.rule false false 10 20 36 (by decide +kernel)
theorem c2 : Clause (A P) 0 5 :=
  forbidPair leftWord rightWord 0 2 h.sym h.rule false false 10 20 48 (by decide +kernel)
theorem c3 : Clause (A P) 0 9 :=
  forbidPair leftWord rightWord 0 3 h.sym h.rule false false 10 20 68 (by decide +kernel)
theorem c4 : Clause (A P) 0 17 :=
  forbidPair leftWord rightWord 0 4 h.sym h.rule false false 10 20 80 (by decide +kernel)
theorem c5 : Clause (A P) 0 65 :=
  forbidPair leftWord rightWord 0 6 h.sym h.rule false false 10 20 132 (by decide +kernel)
theorem c6 : Clause (A P) 0 129 :=
  forbidPair leftWord rightWord 0 7 h.sym h.rule false false 10 20 144 (by decide +kernel)
theorem c7 : Clause (A P) 0 536870913 :=
  forbidPair leftWord rightWord 0 29 h.sym h.rule true false 20 10 34 (by decide +kernel)
theorem c8 : Clause (A P) 0 1073741825 :=
  forbidPair leftWord rightWord 0 30 h.sym h.rule true false 20 10 40 (by decide +kernel)
theorem c9 : Clause (A P) 0 2147483649 :=
  forbidPair leftWord rightWord 0 31 h.sym h.rule true false 20 10 66 (by decide +kernel)
theorem c10 : Clause (A P) 0 4294967297 :=
  forbidPair leftWord rightWord 0 32 h.sym h.rule true false 20 10 72 (by decide +kernel)
theorem c11 : Clause (A P) 0 17179869185 :=
  forbidPair leftWord rightWord 0 34 h.sym h.rule true false 20 10 130 (by decide +kernel)
theorem c12 : Clause (A P) 0 34359738369 :=
  forbidPair leftWord rightWord 0 35 h.sym h.rule true false 20 10 136 (by decide +kernel)
theorem c13 : Clause (A P) 0 6 :=
  forbidPair leftWord rightWord 1 2 h.sym h.rule false false 10 36 48 (by decide +kernel)
theorem c14 : Clause (A P) 0 10 :=
  forbidPair leftWord rightWord 1 3 h.sym h.rule false false 10 36 68 (by decide +kernel)
theorem c15 : Clause (A P) 0 66 :=
  forbidPair leftWord rightWord 1 6 h.sym h.rule false false 10 36 132 (by decide +kernel)
theorem c16 : Clause (A P) 0 258 :=
  forbidPair leftWord rightWord 1 8 h.sym h.rule false false 10 36 160 (by decide +kernel)
theorem c17 : Clause (A P) 0 1048578 :=
  forbidPair leftWord rightWord 1 20 h.sym h.rule true true 36 10 18 (by decide +kernel)
theorem c18 : Clause (A P) 0 70368744177666 :=
  forbidPair leftWord rightWord 1 46 h.sym h.rule true false 36 10 66 (by decide +kernel)
theorem c19 : Clause (A P) 0 140737488355330 :=
  forbidPair leftWord rightWord 1 47 h.sym h.rule true false 36 10 72 (by decide +kernel)
theorem c20 : Clause (A P) 0 1125899906842626 :=
  forbidPair leftWord rightWord 1 50 h.sym h.rule true false 36 10 130 (by decide +kernel)
theorem c21 : Clause (A P) 0 2251799813685250 :=
  forbidPair leftWord rightWord 1 51 h.sym h.rule true false 36 10 136 (by decide +kernel)
theorem c22 : Clause (A P) 0 20 :=
  forbidPair leftWord rightWord 2 4 h.sym h.rule false false 10 48 80 (by decide +kernel)
theorem c23 : Clause (A P) 0 132 :=
  forbidPair leftWord rightWord 2 7 h.sym h.rule false false 10 48 144 (by decide +kernel)
theorem c24 : Clause (A P) 0 260 :=
  forbidPair leftWord rightWord 2 8 h.sym h.rule false false 10 48 160 (by decide +kernel)
theorem c25 : Clause (A P) 0 4100 :=
  forbidPair leftWord rightWord 2 12 h.sym h.rule true true 48 10 12 (by decide +kernel)
theorem c26 : Clause (A P) 0 4611686018427387908 :=
  forbidPair leftWord rightWord 2 62 h.sym h.rule true false 48 10 66 (by decide +kernel)
theorem c27 : Clause (A P) 0 18446744073709551620 :=
  forbidPair leftWord rightWord 2 64 h.sym h.rule true false 48 10 72 (by decide +kernel)
theorem c28 : Clause (A P) 0 73786976294838206468 :=
  forbidPair leftWord rightWord 2 66 h.sym h.rule true false 48 10 130 (by decide +kernel)
theorem c29 : Clause (A P) 0 295147905179352825860 :=
  forbidPair leftWord rightWord 2 68 h.sym h.rule true false 48 10 136 (by decide +kernel)
theorem c30 : Clause (A P) 0 24 :=
  forbidPair leftWord rightWord 3 4 h.sym h.rule false false 10 68 80 (by decide +kernel)
theorem c31 : Clause (A P) 0 72 :=
  forbidPair leftWord rightWord 3 6 h.sym h.rule false false 10 68 132 (by decide +kernel)
theorem c32 : Clause (A P) 0 520 :=
  forbidPair leftWord rightWord 3 9 h.sym h.rule false false 10 68 192 (by decide +kernel)
theorem c33 : Clause (A P) 0 4194312 :=
  forbidPair leftWord rightWord 3 22 h.sym h.rule true true 68 10 18 (by decide +kernel)
theorem c34 : Clause (A P) 0 274877906952 :=
  forbidPair leftWord rightWord 3 38 h.sym h.rule true true 68 10 34 (by decide +kernel)
theorem c35 : Clause (A P) 0 36028797018963976 :=
  forbidPair leftWord rightWord 3 55 h.sym h.rule true true 68 10 40 (by decide +kernel)
theorem c36 : Clause (A P) 0 75557863725914323419144 :=
  forbidPair leftWord rightWord 3 76 h.sym h.rule true false 68 10 130 (by decide +kernel)
theorem c37 : Clause (A P) 0 151115727451828646838280 :=
  forbidPair leftWord rightWord 3 77 h.sym h.rule true false 68 10 136 (by decide +kernel)
theorem c38 : Clause (A P) 0 144 :=
  forbidPair leftWord rightWord 4 7 h.sym h.rule false false 10 80 144 (by decide +kernel)
theorem c39 : Clause (A P) 0 528 :=
  forbidPair leftWord rightWord 4 9 h.sym h.rule false false 10 80 192 (by decide +kernel)
theorem c40 : Clause (A P) 0 16400 :=
  forbidPair leftWord rightWord 4 14 h.sym h.rule true true 80 10 12 (by decide +kernel)
theorem c41 : Clause (A P) 0 1099511627792 :=
  forbidPair leftWord rightWord 4 40 h.sym h.rule true true 80 10 34 (by decide +kernel)
theorem c42 : Clause (A P) 0 72057594037927952 :=
  forbidPair leftWord rightWord 4 56 h.sym h.rule true true 80 10 40 (by decide +kernel)
theorem c43 : Clause (A P) 0 77371252455336267181195280 :=
  forbidPair leftWord rightWord 4 86 h.sym h.rule true false 80 10 130 (by decide +kernel)
theorem c44 : Clause (A P) 0 309485009821345068724781072 :=
  forbidPair leftWord rightWord 4 88 h.sym h.rule true false 80 10 136 (by decide +kernel)
theorem c45 : Clause (A P) 0 96 :=
  forbidPair leftWord rightWord 5 6 h.sym h.rule false false 10 129 132 (by decide +kernel)
theorem c46 : Clause (A P) 0 160 :=
  forbidPair leftWord rightWord 5 7 h.sym h.rule false false 10 129 144 (by decide +kernel)
theorem c47 : Clause (A P) 0 288 :=
  forbidPair leftWord rightWord 5 8 h.sym h.rule false false 10 129 160 (by decide +kernel)
theorem c48 : Clause (A P) 0 544 :=
  forbidPair leftWord rightWord 5 9 h.sym h.rule false false 10 129 192 (by decide +kernel)
theorem c49 : Clause (A P) 0 32800 :=
  forbidPair leftWord rightWord 5 15 h.sym h.rule true true 129 10 12 (by decide +kernel)
theorem c50 : Clause (A P) 0 16777248 :=
  forbidPair leftWord rightWord 5 24 h.sym h.rule true true 129 10 18 (by decide +kernel)
theorem c51 : Clause (A P) 0 2199023255584 :=
  forbidPair leftWord rightWord 5 41 h.sym h.rule true true 129 10 34 (by decide +kernel)
theorem c52 : Clause (A P) 0 144115188075855904 :=
  forbidPair leftWord rightWord 5 57 h.sym h.rule true true 129 10 40 (by decide +kernel)
theorem c53 : Clause (A P) 0 1180591620717411303456 :=
  forbidPair leftWord rightWord 5 70 h.sym h.rule true true 129 10 66 (by decide +kernel)
theorem c54 : Clause (A P) 0 1208925819614629174706208 :=
  forbidPair leftWord rightWord 5 80 h.sym h.rule true true 129 10 72 (by decide +kernel)
theorem c55 : Clause (A P) 0 192 :=
  forbidPair leftWord rightWord 6 7 h.sym h.rule false false 10 132 144 (by decide +kernel)
theorem c56 : Clause (A P) 0 320 :=
  forbidPair leftWord rightWord 6 8 h.sym h.rule false false 10 132 160 (by decide +kernel)
theorem c57 : Clause (A P) 0 576 :=
  forbidPair leftWord rightWord 6 9 h.sym h.rule false false 10 132 192 (by decide +kernel)
theorem c58 : Clause (A P) 0 33554496 :=
  forbidPair leftWord rightWord 6 25 h.sym h.rule true true 132 10 18 (by decide +kernel)
theorem c59 : Clause (A P) 0 4398046511168 :=
  forbidPair leftWord rightWord 6 42 h.sym h.rule true true 132 10 34 (by decide +kernel)
theorem c60 : Clause (A P) 0 576460752303423552 :=
  forbidPair leftWord rightWord 6 59 h.sym h.rule true true 132 10 40 (by decide +kernel)
theorem c61 : Clause (A P) 0 2361183241434822606912 :=
  forbidPair leftWord rightWord 6 71 h.sym h.rule true true 132 10 66 (by decide +kernel)
theorem c62 : Clause (A P) 0 4835703278458516698824768 :=
  forbidPair leftWord rightWord 6 82 h.sym h.rule true true 132 10 72 (by decide +kernel)
theorem c63 : Clause (A P) 0 384 :=
  forbidPair leftWord rightWord 7 8 h.sym h.rule false false 10 144 160 (by decide +kernel)
theorem c64 : Clause (A P) 0 640 :=
  forbidPair leftWord rightWord 7 9 h.sym h.rule false false 10 144 192 (by decide +kernel)
theorem c65 : Clause (A P) 0 131200 :=
  forbidPair leftWord rightWord 7 17 h.sym h.rule true true 144 10 12 (by decide +kernel)
theorem c66 : Clause (A P) 0 17592186044544 :=
  forbidPair leftWord rightWord 7 44 h.sym h.rule true true 144 10 34 (by decide +kernel)
theorem c67 : Clause (A P) 0 1152921504606847104 :=
  forbidPair leftWord rightWord 7 60 h.sym h.rule true true 144 10 40 (by decide +kernel)
theorem c68 : Clause (A P) 0 9444732965739290427520 :=
  forbidPair leftWord rightWord 7 73 h.sym h.rule true true 144 10 66 (by decide +kernel)
theorem c69 : Clause (A P) 0 9671406556917033397649536 :=
  forbidPair leftWord rightWord 7 83 h.sym h.rule true true 144 10 72 (by decide +kernel)
theorem c70 : Clause (A P) 0 768 :=
  forbidPair leftWord rightWord 8 9 h.sym h.rule false false 10 160 192 (by decide +kernel)
theorem c71 : Clause (A P) 0 262400 :=
  forbidPair leftWord rightWord 8 18 h.sym h.rule true true 160 10 12 (by decide +kernel)
theorem c72 : Clause (A P) 0 134217984 :=
  forbidPair leftWord rightWord 8 27 h.sym h.rule true true 160 10 18 (by decide +kernel)
theorem c73 : Clause (A P) 0 18889465931478580855040 :=
  forbidPair leftWord rightWord 8 74 h.sym h.rule true true 160 10 66 (by decide +kernel)
theorem c74 : Clause (A P) 0 19342813113834066795299072 :=
  forbidPair leftWord rightWord 8 84 h.sym h.rule true true 160 10 72 (by decide +kernel)
theorem c75 : Clause (A P) 0 524800 :=
  forbidPair leftWord rightWord 9 19 h.sym h.rule true true 192 10 12 (by decide +kernel)
theorem c76 : Clause (A P) 0 268435968 :=
  forbidPair leftWord rightWord 9 28 h.sym h.rule true true 192 10 18 (by decide +kernel)
theorem c77 : Clause (A P) 0 35184372089344 :=
  forbidPair leftWord rightWord 9 45 h.sym h.rule true true 192 10 34 (by decide +kernel)
theorem c78 : Clause (A P) 0 2305843009213694464 :=
  forbidPair leftWord rightWord 9 61 h.sym h.rule true true 192 10 40 (by decide +kernel)
theorem c79 : Clause (A P) 0 3072 :=
  forbidPair leftWord rightWord 10 11 h.sym h.rule false false 12 18 34 (by decide +kernel)
theorem c80 : Clause (A P) 0 5120 :=
  forbidPair leftWord rightWord 10 12 h.sym h.rule false false 12 18 48 (by decide +kernel)
theorem c81 : Clause (A P) 0 9216 :=
  forbidPair leftWord rightWord 10 13 h.sym h.rule false false 12 18 66 (by decide +kernel)
theorem c82 : Clause (A P) 0 17408 :=
  forbidPair leftWord rightWord 10 14 h.sym h.rule false false 12 18 80 (by decide +kernel)
theorem c83 : Clause (A P) 0 66560 :=
  forbidPair leftWord rightWord 10 16 h.sym h.rule false false 12 18 130 (by decide +kernel)
theorem c84 : Clause (A P) 0 132096 :=
  forbidPair leftWord rightWord 10 17 h.sym h.rule false false 12 18 144 (by decide +kernel)
theorem c85 : Clause (A P) 0 1049600 :=
  forbidPair leftWord rightWord 10 20 h.sym h.rule true false 18 12 36 (by decide +kernel)
theorem c86 : Clause (A P) 0 2098176 :=
  forbidPair leftWord rightWord 10 21 h.sym h.rule true false 18 12 40 (by decide +kernel)
theorem c87 : Clause (A P) 0 4195328 :=
  forbidPair leftWord rightWord 10 22 h.sym h.rule true false 18 12 68 (by decide +kernel)
theorem c88 : Clause (A P) 0 8389632 :=
  forbidPair leftWord rightWord 10 23 h.sym h.rule true false 18 12 72 (by decide +kernel)
theorem c89 : Clause (A P) 0 33555456 :=
  forbidPair leftWord rightWord 10 25 h.sym h.rule true false 18 12 132 (by decide +kernel)
theorem c90 : Clause (A P) 0 67109888 :=
  forbidPair leftWord rightWord 10 26 h.sym h.rule true false 18 12 136 (by decide +kernel)
theorem c91 : Clause (A P) 0 6144 :=
  forbidPair leftWord rightWord 11 12 h.sym h.rule false false 12 34 48 (by decide +kernel)
theorem c92 : Clause (A P) 0 10240 :=
  forbidPair leftWord rightWord 11 13 h.sym h.rule false false 12 34 66 (by decide +kernel)
theorem c93 : Clause (A P) 0 67584 :=
  forbidPair leftWord rightWord 11 16 h.sym h.rule false false 12 34 130 (by decide +kernel)
theorem c94 : Clause (A P) 0 264192 :=
  forbidPair leftWord rightWord 11 18 h.sym h.rule false false 12 34 160 (by decide +kernel)
theorem c95 : Clause (A P) 0 536872960 :=
  forbidPair leftWord rightWord 11 29 h.sym h.rule true true 34 12 20 (by decide +kernel)
theorem c96 : Clause (A P) 0 274877908992 :=
  forbidPair leftWord rightWord 11 38 h.sym h.rule true false 34 12 68 (by decide +kernel)
theorem c97 : Clause (A P) 0 549755815936 :=
  forbidPair leftWord rightWord 11 39 h.sym h.rule true false 34 12 72 (by decide +kernel)
theorem c98 : Clause (A P) 0 4398046513152 :=
  forbidPair leftWord rightWord 11 42 h.sym h.rule true false 34 12 132 (by decide +kernel)
theorem c99 : Clause (A P) 0 8796093024256 :=
  forbidPair leftWord rightWord 11 43 h.sym h.rule true false 34 12 136 (by decide +kernel)
theorem c100 : Clause (A P) 0 20480 :=
  forbidPair leftWord rightWord 12 14 h.sym h.rule false false 12 48 80 (by decide +kernel)
theorem c101 : Clause (A P) 0 135168 :=
  forbidPair leftWord rightWord 12 17 h.sym h.rule false false 12 48 144 (by decide +kernel)
theorem c102 : Clause (A P) 0 266240 :=
  forbidPair leftWord rightWord 12 18 h.sym h.rule false false 12 48 160 (by decide +kernel)
theorem c103 : Clause (A P) 0 9223372036854779904 :=
  forbidPair leftWord rightWord 12 63 h.sym h.rule true false 48 12 68 (by decide +kernel)
theorem c104 : Clause (A P) 0 18446744073709555712 :=
  forbidPair leftWord rightWord 12 64 h.sym h.rule true false 48 12 72 (by decide +kernel)
theorem c105 : Clause (A P) 0 147573952589676417024 :=
  forbidPair leftWord rightWord 12 67 h.sym h.rule true false 48 12 132 (by decide +kernel)
theorem c106 : Clause (A P) 0 295147905179352829952 :=
  forbidPair leftWord rightWord 12 68 h.sym h.rule true false 48 12 136 (by decide +kernel)
theorem c107 : Clause (A P) 0 24576 :=
  forbidPair leftWord rightWord 13 14 h.sym h.rule false false 12 66 80 (by decide +kernel)
theorem c108 : Clause (A P) 0 73728 :=
  forbidPair leftWord rightWord 13 16 h.sym h.rule false false 12 66 130 (by decide +kernel)
theorem c109 : Clause (A P) 0 532480 :=
  forbidPair leftWord rightWord 13 19 h.sym h.rule false false 12 66 192 (by decide +kernel)
theorem c110 : Clause (A P) 0 2147491840 :=
  forbidPair leftWord rightWord 13 31 h.sym h.rule true true 66 12 20 (by decide +kernel)
theorem c111 : Clause (A P) 0 70368744185856 :=
  forbidPair leftWord rightWord 13 46 h.sym h.rule true true 66 12 36 (by decide +kernel)
theorem c112 : Clause (A P) 0 18014398509490176 :=
  forbidPair leftWord rightWord 13 54 h.sym h.rule true true 66 12 40 (by decide +kernel)
theorem c113 : Clause (A P) 0 2361183241434822615040 :=
  forbidPair leftWord rightWord 13 71 h.sym h.rule true false 66 12 132 (by decide +kernel)
theorem c114 : Clause (A P) 0 4722366482869645221888 :=
  forbidPair leftWord rightWord 13 72 h.sym h.rule true false 66 12 136 (by decide +kernel)
theorem c115 : Clause (A P) 0 147456 :=
  forbidPair leftWord rightWord 14 17 h.sym h.rule false false 12 80 144 (by decide +kernel)
theorem c116 : Clause (A P) 0 540672 :=
  forbidPair leftWord rightWord 14 19 h.sym h.rule false false 12 80 192 (by decide +kernel)
theorem c117 : Clause (A P) 0 281474976727040 :=
  forbidPair leftWord rightWord 14 48 h.sym h.rule true true 80 12 36 (by decide +kernel)
theorem c118 : Clause (A P) 0 72057594037944320 :=
  forbidPair leftWord rightWord 14 56 h.sym h.rule true true 80 12 40 (by decide +kernel)
theorem c119 : Clause (A P) 0 154742504910672534362406912 :=
  forbidPair leftWord rightWord 14 87 h.sym h.rule true false 80 12 132 (by decide +kernel)
theorem c120 : Clause (A P) 0 309485009821345068724797440 :=
  forbidPair leftWord rightWord 14 88 h.sym h.rule true false 80 12 136 (by decide +kernel)
theorem c121 : Clause (A P) 0 98304 :=
  forbidPair leftWord rightWord 15 16 h.sym h.rule false false 12 129 130 (by decide +kernel)
theorem c122 : Clause (A P) 0 163840 :=
  forbidPair leftWord rightWord 15 17 h.sym h.rule false false 12 129 144 (by decide +kernel)
theorem c123 : Clause (A P) 0 294912 :=
  forbidPair leftWord rightWord 15 18 h.sym h.rule false false 12 129 160 (by decide +kernel)
theorem c124 : Clause (A P) 0 557056 :=
  forbidPair leftWord rightWord 15 19 h.sym h.rule false false 12 129 192 (by decide +kernel)
theorem c125 : Clause (A P) 0 8589967360 :=
  forbidPair leftWord rightWord 15 33 h.sym h.rule true true 129 12 20 (by decide +kernel)
theorem c126 : Clause (A P) 0 562949953454080 :=
  forbidPair leftWord rightWord 15 49 h.sym h.rule true true 129 12 36 (by decide +kernel)
theorem c127 : Clause (A P) 0 144115188075888640 :=
  forbidPair leftWord rightWord 15 57 h.sym h.rule true true 129 12 40 (by decide +kernel)
theorem c128 : Clause (A P) 0 37778931862957161742336 :=
  forbidPair leftWord rightWord 15 75 h.sym h.rule true true 129 12 68 (by decide +kernel)
theorem c129 : Clause (A P) 0 1208925819614629174738944 :=
  forbidPair leftWord rightWord 15 80 h.sym h.rule true true 129 12 72 (by decide +kernel)
theorem c130 : Clause (A P) 0 196608 :=
  forbidPair leftWord rightWord 16 17 h.sym h.rule false false 12 130 144 (by decide +kernel)
theorem c131 : Clause (A P) 0 327680 :=
  forbidPair leftWord rightWord 16 18 h.sym h.rule false false 12 130 160 (by decide +kernel)
theorem c132 : Clause (A P) 0 589824 :=
  forbidPair leftWord rightWord 16 19 h.sym h.rule false false 12 130 192 (by decide +kernel)
theorem c133 : Clause (A P) 0 17179934720 :=
  forbidPair leftWord rightWord 16 34 h.sym h.rule true true 130 12 20 (by decide +kernel)
theorem c134 : Clause (A P) 0 1125899906908160 :=
  forbidPair leftWord rightWord 16 50 h.sym h.rule true true 130 12 36 (by decide +kernel)
theorem c135 : Clause (A P) 0 288230376151777280 :=
  forbidPair leftWord rightWord 16 58 h.sym h.rule true true 130 12 40 (by decide +kernel)
theorem c136 : Clause (A P) 0 75557863725914323484672 :=
  forbidPair leftWord rightWord 16 76 h.sym h.rule true true 130 12 68 (by decide +kernel)
theorem c137 : Clause (A P) 0 2417851639229258349477888 :=
  forbidPair leftWord rightWord 16 81 h.sym h.rule true true 130 12 72 (by decide +kernel)
theorem c138 : Clause (A P) 0 393216 :=
  forbidPair leftWord rightWord 17 18 h.sym h.rule false false 12 144 160 (by decide +kernel)
theorem c139 : Clause (A P) 0 655360 :=
  forbidPair leftWord rightWord 17 19 h.sym h.rule false false 12 144 192 (by decide +kernel)
theorem c140 : Clause (A P) 0 4503599627501568 :=
  forbidPair leftWord rightWord 17 52 h.sym h.rule true true 144 12 36 (by decide +kernel)
theorem c141 : Clause (A P) 0 1152921504606978048 :=
  forbidPair leftWord rightWord 17 60 h.sym h.rule true true 144 12 40 (by decide +kernel)
theorem c142 : Clause (A P) 0 302231454903657293807616 :=
  forbidPair leftWord rightWord 17 78 h.sym h.rule true true 144 12 68 (by decide +kernel)
theorem c143 : Clause (A P) 0 9671406556917033397780480 :=
  forbidPair leftWord rightWord 17 83 h.sym h.rule true true 144 12 72 (by decide +kernel)
theorem c144 : Clause (A P) 0 786432 :=
  forbidPair leftWord rightWord 18 19 h.sym h.rule false false 12 160 192 (by decide +kernel)
theorem c145 : Clause (A P) 0 68719738880 :=
  forbidPair leftWord rightWord 18 36 h.sym h.rule true true 160 12 20 (by decide +kernel)
theorem c146 : Clause (A P) 0 604462909807314587615232 :=
  forbidPair leftWord rightWord 18 79 h.sym h.rule true true 160 12 68 (by decide +kernel)
theorem c147 : Clause (A P) 0 19342813113834066795560960 :=
  forbidPair leftWord rightWord 18 84 h.sym h.rule true true 160 12 72 (by decide +kernel)
theorem c148 : Clause (A P) 0 137439477760 :=
  forbidPair leftWord rightWord 19 37 h.sym h.rule true true 192 12 20 (by decide +kernel)
theorem c149 : Clause (A P) 0 9007199255265280 :=
  forbidPair leftWord rightWord 19 53 h.sym h.rule true true 192 12 36 (by decide +kernel)
theorem c150 : Clause (A P) 0 2305843009214218240 :=
  forbidPair leftWord rightWord 19 61 h.sym h.rule true true 192 12 40 (by decide +kernel)
end EFL13M33Three.Vacancy.R62
