module
public import EFL13.M33Three.FiveRes61Start

@[expose] public section
namespace EFL13M33Three.Vacancy.R61
open EFLOuter8 Res
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
variable {P : Block → Block → Prop} (h : Instance P)
include h
theorem c1 : Clause (A P) 0 5 :=
  forbidPair leftWord rightWord 0 2 h.sym h.rule false false 12 18 48 (by decide +kernel)
theorem c2 : Clause (A P) 0 17 :=
  forbidPair leftWord rightWord 0 4 h.sym h.rule false false 12 18 66 (by decide +kernel)
theorem c3 : Clause (A P) 0 33 :=
  forbidPair leftWord rightWord 0 5 h.sym h.rule false false 12 18 80 (by decide +kernel)
theorem c4 : Clause (A P) 0 257 :=
  forbidPair leftWord rightWord 0 8 h.sym h.rule false false 12 18 130 (by decide +kernel)
theorem c5 : Clause (A P) 0 513 :=
  forbidPair leftWord rightWord 0 9 h.sym h.rule false false 12 18 144 (by decide +kernel)
theorem c6 : Clause (A P) 0 8193 :=
  forbidPair leftWord rightWord 0 13 h.sym h.rule true false 18 12 36 (by decide +kernel)
theorem c7 : Clause (A P) 0 32769 :=
  forbidPair leftWord rightWord 0 15 h.sym h.rule true false 18 12 68 (by decide +kernel)
theorem c8 : Clause (A P) 0 65537 :=
  forbidPair leftWord rightWord 0 16 h.sym h.rule true false 18 12 72 (by decide +kernel)
theorem c9 : Clause (A P) 0 524289 :=
  forbidPair leftWord rightWord 0 19 h.sym h.rule true false 18 12 132 (by decide +kernel)
theorem c10 : Clause (A P) 0 1048577 :=
  forbidPair leftWord rightWord 0 20 h.sym h.rule true false 18 12 136 (by decide +kernel)
theorem c11 : Clause (A P) 0 6 :=
  forbidPair leftWord rightWord 1 2 h.sym h.rule false false 12 33 48 (by decide +kernel)
theorem c12 : Clause (A P) 0 10 :=
  forbidPair leftWord rightWord 1 3 h.sym h.rule false false 12 33 65 (by decide +kernel)
theorem c13 : Clause (A P) 0 66 :=
  forbidPair leftWord rightWord 1 6 h.sym h.rule false false 12 33 96 (by decide +kernel)
theorem c14 : Clause (A P) 0 130 :=
  forbidPair leftWord rightWord 1 7 h.sym h.rule false false 12 33 129 (by decide +kernel)
theorem c15 : Clause (A P) 0 1026 :=
  forbidPair leftWord rightWord 1 10 h.sym h.rule false false 12 33 160 (by decide +kernel)
theorem c16 : Clause (A P) 0 8388610 :=
  forbidPair leftWord rightWord 1 23 h.sym h.rule true true 33 12 20 (by decide +kernel)
theorem c17 : Clause (A P) 0 17179869186 :=
  forbidPair leftWord rightWord 1 34 h.sym h.rule true false 33 12 68 (by decide +kernel)
theorem c18 : Clause (A P) 0 34359738370 :=
  forbidPair leftWord rightWord 1 35 h.sym h.rule true false 33 12 72 (by decide +kernel)
theorem c19 : Clause (A P) 0 274877906946 :=
  forbidPair leftWord rightWord 1 38 h.sym h.rule true false 33 12 132 (by decide +kernel)
theorem c20 : Clause (A P) 0 549755813890 :=
  forbidPair leftWord rightWord 1 39 h.sym h.rule true false 33 12 136 (by decide +kernel)
theorem c21 : Clause (A P) 0 36 :=
  forbidPair leftWord rightWord 2 5 h.sym h.rule false false 12 48 80 (by decide +kernel)
theorem c22 : Clause (A P) 0 68 :=
  forbidPair leftWord rightWord 2 6 h.sym h.rule false false 12 48 96 (by decide +kernel)
theorem c23 : Clause (A P) 0 516 :=
  forbidPair leftWord rightWord 2 9 h.sym h.rule false false 12 48 144 (by decide +kernel)
theorem c24 : Clause (A P) 0 1028 :=
  forbidPair leftWord rightWord 2 10 h.sym h.rule false false 12 48 160 (by decide +kernel)
theorem c25 : Clause (A P) 0 9007199254740996 :=
  forbidPair leftWord rightWord 2 53 h.sym h.rule true false 48 12 68 (by decide +kernel)
theorem c26 : Clause (A P) 0 18014398509481988 :=
  forbidPair leftWord rightWord 2 54 h.sym h.rule true false 48 12 72 (by decide +kernel)
theorem c27 : Clause (A P) 0 144115188075855876 :=
  forbidPair leftWord rightWord 2 57 h.sym h.rule true false 48 12 132 (by decide +kernel)
theorem c28 : Clause (A P) 0 288230376151711748 :=
  forbidPair leftWord rightWord 2 58 h.sym h.rule true false 48 12 136 (by decide +kernel)
theorem c29 : Clause (A P) 0 24 :=
  forbidPair leftWord rightWord 3 4 h.sym h.rule false false 12 65 66 (by decide +kernel)
theorem c30 : Clause (A P) 0 40 :=
  forbidPair leftWord rightWord 3 5 h.sym h.rule false false 12 65 80 (by decide +kernel)
theorem c31 : Clause (A P) 0 72 :=
  forbidPair leftWord rightWord 3 6 h.sym h.rule false false 12 65 96 (by decide +kernel)
theorem c32 : Clause (A P) 0 136 :=
  forbidPair leftWord rightWord 3 7 h.sym h.rule false false 12 65 129 (by decide +kernel)
theorem c33 : Clause (A P) 0 2056 :=
  forbidPair leftWord rightWord 3 11 h.sym h.rule false false 12 65 192 (by decide +kernel)
theorem c34 : Clause (A P) 0 16777224 :=
  forbidPair leftWord rightWord 3 24 h.sym h.rule true true 65 12 20 (by decide +kernel)
theorem c35 : Clause (A P) 0 4398046511112 :=
  forbidPair leftWord rightWord 3 42 h.sym h.rule true true 65 12 36 (by decide +kernel)
theorem c36 : Clause (A P) 0 2305843009213693960 :=
  forbidPair leftWord rightWord 3 61 h.sym h.rule true false 65 12 132 (by decide +kernel)
theorem c37 : Clause (A P) 0 4611686018427387912 :=
  forbidPair leftWord rightWord 3 62 h.sym h.rule true false 65 12 136 (by decide +kernel)
theorem c38 : Clause (A P) 0 48 :=
  forbidPair leftWord rightWord 4 5 h.sym h.rule false false 12 66 80 (by decide +kernel)
theorem c39 : Clause (A P) 0 80 :=
  forbidPair leftWord rightWord 4 6 h.sym h.rule false false 12 66 96 (by decide +kernel)
theorem c40 : Clause (A P) 0 272 :=
  forbidPair leftWord rightWord 4 8 h.sym h.rule false false 12 66 130 (by decide +kernel)
theorem c41 : Clause (A P) 0 2064 :=
  forbidPair leftWord rightWord 4 11 h.sym h.rule false false 12 66 192 (by decide +kernel)
theorem c42 : Clause (A P) 0 33554448 :=
  forbidPair leftWord rightWord 4 25 h.sym h.rule true true 66 12 20 (by decide +kernel)
theorem c43 : Clause (A P) 0 8796093022224 :=
  forbidPair leftWord rightWord 4 43 h.sym h.rule true true 66 12 36 (by decide +kernel)
theorem c44 : Clause (A P) 0 73786976294838206480 :=
  forbidPair leftWord rightWord 4 66 h.sym h.rule true false 66 12 132 (by decide +kernel)
theorem c45 : Clause (A P) 0 147573952589676412944 :=
  forbidPair leftWord rightWord 4 67 h.sym h.rule true false 66 12 136 (by decide +kernel)
theorem c46 : Clause (A P) 0 96 :=
  forbidPair leftWord rightWord 5 6 h.sym h.rule false false 12 80 96 (by decide +kernel)
theorem c47 : Clause (A P) 0 544 :=
  forbidPair leftWord rightWord 5 9 h.sym h.rule false false 12 80 144 (by decide +kernel)
theorem c48 : Clause (A P) 0 2080 :=
  forbidPair leftWord rightWord 5 11 h.sym h.rule false false 12 80 192 (by decide +kernel)
theorem c49 : Clause (A P) 0 35184372088864 :=
  forbidPair leftWord rightWord 5 45 h.sym h.rule true true 80 12 36 (by decide +kernel)
theorem c50 : Clause (A P) 0 4835703278458516698824736 :=
  forbidPair leftWord rightWord 5 82 h.sym h.rule true false 80 12 132 (by decide +kernel)
theorem c51 : Clause (A P) 0 9671406556917033397649440 :=
  forbidPair leftWord rightWord 5 83 h.sym h.rule true false 80 12 136 (by decide +kernel)
theorem c52 : Clause (A P) 0 1088 :=
  forbidPair leftWord rightWord 6 10 h.sym h.rule false false 12 96 160 (by decide +kernel)
theorem c53 : Clause (A P) 0 2112 :=
  forbidPair leftWord rightWord 6 11 h.sym h.rule false false 12 96 192 (by decide +kernel)
theorem c54 : Clause (A P) 0 134217792 :=
  forbidPair leftWord rightWord 6 27 h.sym h.rule true true 96 12 20 (by decide +kernel)
theorem c55 : Clause (A P) 0 154742504910672534362390592 :=
  forbidPair leftWord rightWord 6 87 h.sym h.rule true false 96 12 132 (by decide +kernel)
theorem c56 : Clause (A P) 0 309485009821345068724781120 :=
  forbidPair leftWord rightWord 6 88 h.sym h.rule true false 96 12 136 (by decide +kernel)
theorem c57 : Clause (A P) 0 384 :=
  forbidPair leftWord rightWord 7 8 h.sym h.rule false false 12 129 130 (by decide +kernel)
theorem c58 : Clause (A P) 0 640 :=
  forbidPair leftWord rightWord 7 9 h.sym h.rule false false 12 129 144 (by decide +kernel)
theorem c59 : Clause (A P) 0 1152 :=
  forbidPair leftWord rightWord 7 10 h.sym h.rule false false 12 129 160 (by decide +kernel)
theorem c60 : Clause (A P) 0 2176 :=
  forbidPair leftWord rightWord 7 11 h.sym h.rule false false 12 129 192 (by decide +kernel)
theorem c61 : Clause (A P) 0 268435584 :=
  forbidPair leftWord rightWord 7 28 h.sym h.rule true true 129 12 20 (by decide +kernel)
theorem c62 : Clause (A P) 0 70368744177792 :=
  forbidPair leftWord rightWord 7 46 h.sym h.rule true true 129 12 36 (by decide +kernel)
theorem c63 : Clause (A P) 0 1180591620717411303552 :=
  forbidPair leftWord rightWord 7 70 h.sym h.rule true true 129 12 68 (by decide +kernel)
theorem c64 : Clause (A P) 0 37778931862957161709696 :=
  forbidPair leftWord rightWord 7 75 h.sym h.rule true true 129 12 72 (by decide +kernel)
theorem c65 : Clause (A P) 0 768 :=
  forbidPair leftWord rightWord 8 9 h.sym h.rule false false 12 130 144 (by decide +kernel)
theorem c66 : Clause (A P) 0 1280 :=
  forbidPair leftWord rightWord 8 10 h.sym h.rule false false 12 130 160 (by decide +kernel)
theorem c67 : Clause (A P) 0 2304 :=
  forbidPair leftWord rightWord 8 11 h.sym h.rule false false 12 130 192 (by decide +kernel)
theorem c68 : Clause (A P) 0 536871168 :=
  forbidPair leftWord rightWord 8 29 h.sym h.rule true true 130 12 20 (by decide +kernel)
theorem c69 : Clause (A P) 0 140737488355584 :=
  forbidPair leftWord rightWord 8 47 h.sym h.rule true true 130 12 36 (by decide +kernel)
theorem c70 : Clause (A P) 0 2361183241434822607104 :=
  forbidPair leftWord rightWord 8 71 h.sym h.rule true true 130 12 68 (by decide +kernel)
theorem c71 : Clause (A P) 0 75557863725914323419392 :=
  forbidPair leftWord rightWord 8 76 h.sym h.rule true true 130 12 72 (by decide +kernel)
theorem c72 : Clause (A P) 0 1536 :=
  forbidPair leftWord rightWord 9 10 h.sym h.rule false false 12 144 160 (by decide +kernel)
theorem c73 : Clause (A P) 0 2560 :=
  forbidPair leftWord rightWord 9 11 h.sym h.rule false false 12 144 192 (by decide +kernel)
theorem c74 : Clause (A P) 0 562949953421824 :=
  forbidPair leftWord rightWord 9 49 h.sym h.rule true true 144 12 36 (by decide +kernel)
theorem c75 : Clause (A P) 0 9444732965739290427904 :=
  forbidPair leftWord rightWord 9 73 h.sym h.rule true true 144 12 68 (by decide +kernel)
theorem c76 : Clause (A P) 0 302231454903657293677056 :=
  forbidPair leftWord rightWord 9 78 h.sym h.rule true true 144 12 72 (by decide +kernel)
theorem c77 : Clause (A P) 0 3072 :=
  forbidPair leftWord rightWord 10 11 h.sym h.rule false false 12 160 192 (by decide +kernel)
theorem c78 : Clause (A P) 0 2147484672 :=
  forbidPair leftWord rightWord 10 31 h.sym h.rule true true 160 12 20 (by decide +kernel)
theorem c79 : Clause (A P) 0 18889465931478580855808 :=
  forbidPair leftWord rightWord 10 74 h.sym h.rule true true 160 12 68 (by decide +kernel)
theorem c80 : Clause (A P) 0 604462909807314587354112 :=
  forbidPair leftWord rightWord 10 79 h.sym h.rule true true 160 12 72 (by decide +kernel)
theorem c81 : Clause (A P) 0 4294969344 :=
  forbidPair leftWord rightWord 11 32 h.sym h.rule true true 192 12 20 (by decide +kernel)
theorem c82 : Clause (A P) 0 1125899906844672 :=
  forbidPair leftWord rightWord 11 50 h.sym h.rule true true 192 12 36 (by decide +kernel)
theorem c83 : Clause (A P) 0 12288 :=
  forbidPair leftWord rightWord 12 13 h.sym h.rule false false 18 33 36 (by decide +kernel)
theorem c84 : Clause (A P) 0 20480 :=
  forbidPair leftWord rightWord 12 14 h.sym h.rule false false 18 33 65 (by decide +kernel)
theorem c85 : Clause (A P) 0 135168 :=
  forbidPair leftWord rightWord 12 17 h.sym h.rule false false 18 33 96 (by decide +kernel)
theorem c86 : Clause (A P) 0 266240 :=
  forbidPair leftWord rightWord 12 18 h.sym h.rule false false 18 33 129 (by decide +kernel)
theorem c87 : Clause (A P) 0 2101248 :=
  forbidPair leftWord rightWord 12 21 h.sym h.rule false false 18 33 160 (by decide +kernel)
theorem c88 : Clause (A P) 0 8392704 :=
  forbidPair leftWord rightWord 12 23 h.sym h.rule true true 33 18 20 (by decide +kernel)
theorem c89 : Clause (A P) 0 8589938688 :=
  forbidPair leftWord rightWord 12 33 h.sym h.rule true false 33 18 66 (by decide +kernel)
theorem c90 : Clause (A P) 0 68719480832 :=
  forbidPair leftWord rightWord 12 36 h.sym h.rule true false 33 18 80 (by decide +kernel)
theorem c91 : Clause (A P) 0 137438957568 :=
  forbidPair leftWord rightWord 12 37 h.sym h.rule true false 33 18 130 (by decide +kernel)
theorem c92 : Clause (A P) 0 1099511631872 :=
  forbidPair leftWord rightWord 12 40 h.sym h.rule true false 33 18 144 (by decide +kernel)
theorem c93 : Clause (A P) 0 40960 :=
  forbidPair leftWord rightWord 13 15 h.sym h.rule false false 18 36 68 (by decide +kernel)
theorem c94 : Clause (A P) 0 139264 :=
  forbidPair leftWord rightWord 13 17 h.sym h.rule false false 18 36 96 (by decide +kernel)
theorem c95 : Clause (A P) 0 532480 :=
  forbidPair leftWord rightWord 13 19 h.sym h.rule false false 18 36 132 (by decide +kernel)
theorem c96 : Clause (A P) 0 2105344 :=
  forbidPair leftWord rightWord 13 21 h.sym h.rule false false 18 36 160 (by decide +kernel)
theorem c97 : Clause (A P) 0 8796093030400 :=
  forbidPair leftWord rightWord 13 43 h.sym h.rule true false 36 18 66 (by decide +kernel)
theorem c98 : Clause (A P) 0 35184372097024 :=
  forbidPair leftWord rightWord 13 45 h.sym h.rule true false 36 18 80 (by decide +kernel)
theorem c99 : Clause (A P) 0 140737488363520 :=
  forbidPair leftWord rightWord 13 47 h.sym h.rule true false 36 18 130 (by decide +kernel)
theorem c100 : Clause (A P) 0 562949953429504 :=
  forbidPair leftWord rightWord 13 49 h.sym h.rule true false 36 18 144 (by decide +kernel)
theorem c101 : Clause (A P) 0 49152 :=
  forbidPair leftWord rightWord 14 15 h.sym h.rule false false 18 65 68 (by decide +kernel)
theorem c102 : Clause (A P) 0 81920 :=
  forbidPair leftWord rightWord 14 16 h.sym h.rule false false 18 65 72 (by decide +kernel)
theorem c103 : Clause (A P) 0 147456 :=
  forbidPair leftWord rightWord 14 17 h.sym h.rule false false 18 65 96 (by decide +kernel)
theorem c104 : Clause (A P) 0 278528 :=
  forbidPair leftWord rightWord 14 18 h.sym h.rule false false 18 65 129 (by decide +kernel)
theorem c105 : Clause (A P) 0 4210688 :=
  forbidPair leftWord rightWord 14 22 h.sym h.rule false false 18 65 192 (by decide +kernel)
theorem c106 : Clause (A P) 0 16793600 :=
  forbidPair leftWord rightWord 14 24 h.sym h.rule true true 65 18 20 (by decide +kernel)
theorem c107 : Clause (A P) 0 2251799813701632 :=
  forbidPair leftWord rightWord 14 51 h.sym h.rule true true 65 18 48 (by decide +kernel)
theorem c108 : Clause (A P) 0 1152921504606863360 :=
  forbidPair leftWord rightWord 14 60 h.sym h.rule true false 65 18 130 (by decide +kernel)
theorem c109 : Clause (A P) 0 9223372036854792192 :=
  forbidPair leftWord rightWord 14 63 h.sym h.rule true false 65 18 144 (by decide +kernel)
theorem c110 : Clause (A P) 0 98304 :=
  forbidPair leftWord rightWord 15 16 h.sym h.rule false false 18 68 72 (by decide +kernel)
theorem c111 : Clause (A P) 0 163840 :=
  forbidPair leftWord rightWord 15 17 h.sym h.rule false false 18 68 96 (by decide +kernel)
theorem c112 : Clause (A P) 0 557056 :=
  forbidPair leftWord rightWord 15 19 h.sym h.rule false false 18 68 132 (by decide +kernel)
theorem c113 : Clause (A P) 0 4227072 :=
  forbidPair leftWord rightWord 15 22 h.sym h.rule false false 18 68 192 (by decide +kernel)
theorem c114 : Clause (A P) 0 9007199254773760 :=
  forbidPair leftWord rightWord 15 53 h.sym h.rule true true 68 18 48 (by decide +kernel)
theorem c115 : Clause (A P) 0 2361183241434822639616 :=
  forbidPair leftWord rightWord 15 71 h.sym h.rule true false 68 18 130 (by decide +kernel)
theorem c116 : Clause (A P) 0 9444732965739290460160 :=
  forbidPair leftWord rightWord 15 73 h.sym h.rule true false 68 18 144 (by decide +kernel)
theorem c117 : Clause (A P) 0 196608 :=
  forbidPair leftWord rightWord 16 17 h.sym h.rule false false 18 72 96 (by decide +kernel)
theorem c118 : Clause (A P) 0 1114112 :=
  forbidPair leftWord rightWord 16 20 h.sym h.rule false false 18 72 136 (by decide +kernel)
theorem c119 : Clause (A P) 0 4259840 :=
  forbidPair leftWord rightWord 16 22 h.sym h.rule false false 18 72 192 (by decide +kernel)
theorem c120 : Clause (A P) 0 67174400 :=
  forbidPair leftWord rightWord 16 26 h.sym h.rule true true 72 18 20 (by decide +kernel)
theorem c121 : Clause (A P) 0 18014398509547520 :=
  forbidPair leftWord rightWord 16 54 h.sym h.rule true true 72 18 48 (by decide +kernel)
theorem c122 : Clause (A P) 0 75557863725914323484672 :=
  forbidPair leftWord rightWord 16 76 h.sym h.rule true false 72 18 130 (by decide +kernel)
theorem c123 : Clause (A P) 0 302231454903657293742080 :=
  forbidPair leftWord rightWord 16 78 h.sym h.rule true false 72 18 144 (by decide +kernel)
theorem c124 : Clause (A P) 0 2228224 :=
  forbidPair leftWord rightWord 17 21 h.sym h.rule false false 18 96 160 (by decide +kernel)
theorem c125 : Clause (A P) 0 4325376 :=
  forbidPair leftWord rightWord 17 22 h.sym h.rule false false 18 96 192 (by decide +kernel)
theorem c126 : Clause (A P) 0 134348800 :=
  forbidPair leftWord rightWord 17 27 h.sym h.rule true true 96 18 20 (by decide +kernel)
theorem c127 : Clause (A P) 0 77371252455336267181326336 :=
  forbidPair leftWord rightWord 17 86 h.sym h.rule true false 96 18 130 (by decide +kernel)
theorem c128 : Clause (A P) 0 618970019642690137449693184 :=
  forbidPair leftWord rightWord 17 89 h.sym h.rule true false 96 18 144 (by decide +kernel)
theorem c129 : Clause (A P) 0 786432 :=
  forbidPair leftWord rightWord 18 19 h.sym h.rule false false 18 129 132 (by decide +kernel)
theorem c130 : Clause (A P) 0 1310720 :=
  forbidPair leftWord rightWord 18 20 h.sym h.rule false false 18 129 136 (by decide +kernel)
theorem c131 : Clause (A P) 0 2359296 :=
  forbidPair leftWord rightWord 18 21 h.sym h.rule false false 18 129 160 (by decide +kernel)
theorem c132 : Clause (A P) 0 4456448 :=
  forbidPair leftWord rightWord 18 22 h.sym h.rule false false 18 129 192 (by decide +kernel)
theorem c133 : Clause (A P) 0 268697600 :=
  forbidPair leftWord rightWord 18 28 h.sym h.rule true true 129 18 20 (by decide +kernel)
theorem c134 : Clause (A P) 0 36028797019226112 :=
  forbidPair leftWord rightWord 18 55 h.sym h.rule true true 129 18 48 (by decide +kernel)
theorem c135 : Clause (A P) 0 36893488147419365376 :=
  forbidPair leftWord rightWord 18 65 h.sym h.rule true true 129 18 66 (by decide +kernel)
theorem c136 : Clause (A P) 0 1208925819614629174968320 :=
  forbidPair leftWord rightWord 18 80 h.sym h.rule true true 129 18 80 (by decide +kernel)
theorem c137 : Clause (A P) 0 1572864 :=
  forbidPair leftWord rightWord 19 20 h.sym h.rule false false 18 132 136 (by decide +kernel)
theorem c138 : Clause (A P) 0 2621440 :=
  forbidPair leftWord rightWord 19 21 h.sym h.rule false false 18 132 160 (by decide +kernel)
theorem c139 : Clause (A P) 0 4718592 :=
  forbidPair leftWord rightWord 19 22 h.sym h.rule false false 18 132 192 (by decide +kernel)
theorem c140 : Clause (A P) 0 144115188076380160 :=
  forbidPair leftWord rightWord 19 57 h.sym h.rule true true 132 18 48 (by decide +kernel)
theorem c141 : Clause (A P) 0 73786976294838730752 :=
  forbidPair leftWord rightWord 19 66 h.sym h.rule true true 132 18 66 (by decide +kernel)
theorem c142 : Clause (A P) 0 4835703278458516699348992 :=
  forbidPair leftWord rightWord 19 82 h.sym h.rule true true 132 18 80 (by decide +kernel)
theorem c143 : Clause (A P) 0 3145728 :=
  forbidPair leftWord rightWord 20 21 h.sym h.rule false false 18 136 160 (by decide +kernel)
theorem c144 : Clause (A P) 0 5242880 :=
  forbidPair leftWord rightWord 20 22 h.sym h.rule false false 18 136 192 (by decide +kernel)
theorem c145 : Clause (A P) 0 1074790400 :=
  forbidPair leftWord rightWord 20 30 h.sym h.rule true true 136 18 20 (by decide +kernel)
theorem c146 : Clause (A P) 0 288230376152760320 :=
  forbidPair leftWord rightWord 20 58 h.sym h.rule true true 136 18 48 (by decide +kernel)
theorem c147 : Clause (A P) 0 147573952589677461504 :=
  forbidPair leftWord rightWord 20 67 h.sym h.rule true true 136 18 66 (by decide +kernel)
theorem c148 : Clause (A P) 0 9671406556917033398697984 :=
  forbidPair leftWord rightWord 20 83 h.sym h.rule true true 136 18 80 (by decide +kernel)
theorem c149 : Clause (A P) 0 6291456 :=
  forbidPair leftWord rightWord 21 22 h.sym h.rule false false 18 160 192 (by decide +kernel)
theorem c150 : Clause (A P) 0 2149580800 :=
  forbidPair leftWord rightWord 21 31 h.sym h.rule true true 160 18 20 (by decide +kernel)
end EFL13M33Three.Vacancy.R61
