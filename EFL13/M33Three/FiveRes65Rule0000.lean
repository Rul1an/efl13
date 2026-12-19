module
public import EFL13.M33Three.FiveRes65Leader0005

@[expose] public section
namespace EFL13M33Three.Vacancy.R65
open EFLOuter8 Res
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
variable {R : Rows} (h : Case R)
include h
theorem c1 : Clause (A R) 274877906944 3 :=
  Res.transitive h.toBad leftWord rightWord 274877906944 3 0 1 38 10 20 33 (by unfold endsAt; decide +kernel)
theorem c2 : Clause (A R) 0 5 :=
  forbidPair leftWord rightWord 0 2 h.toBad.sym h.toBad.rule false false 10 20 36 (by decide +kernel)
theorem c3 : Clause (A R) 0 9 :=
  forbidPair leftWord rightWord 0 3 h.toBad.sym h.toBad.rule false false 10 20 48 (by decide +kernel)
theorem c4 : Clause (A R) 2199023255552 17 :=
  Res.transitive h.toBad leftWord rightWord 2199023255552 17 0 4 41 10 20 65 (by unfold endsAt; decide +kernel)
theorem c5 : Clause (A R) 0 33 :=
  forbidPair leftWord rightWord 0 5 h.toBad.sym h.toBad.rule false false 10 20 68 (by decide +kernel)
theorem c6 : Clause (A R) 0 65 :=
  forbidPair leftWord rightWord 0 6 h.toBad.sym h.toBad.rule false false 10 20 80 (by decide +kernel)
theorem c7 : Clause (A R) 17592186044416 129 :=
  Res.transitive h.toBad leftWord rightWord 17592186044416 129 0 7 44 10 20 96 (by unfold endsAt; decide +kernel)
theorem c8 : Clause (A R) 35184372088832 257 :=
  Res.transitive h.toBad leftWord rightWord 35184372088832 257 0 8 45 10 20 129 (by unfold endsAt; decide +kernel)
theorem c9 : Clause (A R) 0 513 :=
  forbidPair leftWord rightWord 0 9 h.toBad.sym h.toBad.rule false false 10 20 132 (by decide +kernel)
theorem c10 : Clause (A R) 0 1025 :=
  forbidPair leftWord rightWord 0 10 h.toBad.sym h.toBad.rule false false 10 20 144 (by decide +kernel)
theorem c11 : Clause (A R) 281474976710656 2049 :=
  Res.transitive h.toBad leftWord rightWord 281474976710656 2049 0 11 48 10 20 160 (by unfold endsAt; decide +kernel)
theorem c12 : Clause (A R) 562949953421312 4097 :=
  Res.transitive h.toBad leftWord rightWord 562949953421312 4097 0 12 49 10 20 192 (by unfold endsAt; decide +kernel)
theorem c13 : Clause (A R) 2 274877906945 :=
  Res.transitive h.toBad leftWord rightWord 2 274877906945 0 38 1 20 10 33 (by unfold endsAt; decide +kernel)
theorem c14 : Clause (A R) 0 549755813889 :=
  forbidPair leftWord rightWord 0 39 h.toBad.sym h.toBad.rule true false 20 10 34 (by decide +kernel)
theorem c15 : Clause (A R) 0 1099511627777 :=
  forbidPair leftWord rightWord 0 40 h.toBad.sym h.toBad.rule true false 20 10 40 (by decide +kernel)
theorem c16 : Clause (A R) 16 2199023255553 :=
  Res.transitive h.toBad leftWord rightWord 16 2199023255553 0 41 4 20 10 65 (by unfold endsAt; decide +kernel)
theorem c17 : Clause (A R) 0 4398046511105 :=
  forbidPair leftWord rightWord 0 42 h.toBad.sym h.toBad.rule true false 20 10 66 (by decide +kernel)
theorem c18 : Clause (A R) 0 8796093022209 :=
  forbidPair leftWord rightWord 0 43 h.toBad.sym h.toBad.rule true false 20 10 72 (by decide +kernel)
theorem c19 : Clause (A R) 128 17592186044417 :=
  Res.transitive h.toBad leftWord rightWord 128 17592186044417 0 44 7 20 10 96 (by unfold endsAt; decide +kernel)
theorem c20 : Clause (A R) 256 35184372088833 :=
  Res.transitive h.toBad leftWord rightWord 256 35184372088833 0 45 8 20 10 129 (by unfold endsAt; decide +kernel)
theorem c21 : Clause (A R) 0 70368744177665 :=
  forbidPair leftWord rightWord 0 46 h.toBad.sym h.toBad.rule true false 20 10 130 (by decide +kernel)
theorem c22 : Clause (A R) 0 140737488355329 :=
  forbidPair leftWord rightWord 0 47 h.toBad.sym h.toBad.rule true false 20 10 136 (by decide +kernel)
theorem c23 : Clause (A R) 2048 281474976710657 :=
  Res.transitive h.toBad leftWord rightWord 2048 281474976710657 0 48 11 20 10 160 (by unfold endsAt; decide +kernel)
theorem c24 : Clause (A R) 4096 562949953421313 :=
  Res.transitive h.toBad leftWord rightWord 4096 562949953421313 0 49 12 20 10 192 (by unfold endsAt; decide +kernel)
theorem c25 : Clause (A R) 0 6 :=
  forbidPair leftWord rightWord 1 2 h.toBad.sym h.toBad.rule false false 10 33 36 (by decide +kernel)
theorem c27 : Clause (A R) 0 18 :=
  forbidPair leftWord rightWord 1 4 h.toBad.sym h.toBad.rule false false 10 33 65 (by decide +kernel)
theorem c29 : Clause (A R) 9007199254740992 66 :=
  Res.transitive h.toBad leftWord rightWord 9007199254740992 66 1 6 53 10 33 80 (by unfold endsAt; decide +kernel)
theorem c30 : Clause (A R) 0 130 :=
  forbidPair leftWord rightWord 1 7 h.toBad.sym h.toBad.rule false false 10 33 96 (by decide +kernel)
theorem c31 : Clause (A R) 0 258 :=
  forbidPair leftWord rightWord 1 8 h.toBad.sym h.toBad.rule false false 10 33 129 (by decide +kernel)
theorem c33 : Clause (A R) 144115188075855872 1026 :=
  Res.transitive h.toBad leftWord rightWord 144115188075855872 1026 1 10 57 10 33 144 (by unfold endsAt; decide +kernel)
theorem c34 : Clause (A R) 0 2050 :=
  forbidPair leftWord rightWord 1 11 h.toBad.sym h.toBad.rule false false 10 33 160 (by decide +kernel)
theorem c35 : Clause (A R) 288230376151711744 4098 :=
  Res.transitive h.toBad leftWord rightWord 288230376151711744 4098 1 12 58 10 33 192 (by unfold endsAt; decide +kernel)
theorem c36 : Clause (A R) 0 16386 :=
  forbidPair leftWord rightWord 1 14 h.toBad.sym h.toBad.rule true true 33 10 12 (by decide +kernel)
theorem c37 : Clause (A R) 0 67108866 :=
  forbidPair leftWord rightWord 1 26 h.toBad.sym h.toBad.rule true true 33 10 18 (by decide +kernel)
theorem c38 : Clause (A R) 1 274877906946 :=
  Res.transitive h.toBad leftWord rightWord 1 274877906946 1 38 0 33 10 20 (by unfold endsAt; decide +kernel)
theorem c39 : Clause (A R) 0 1125899906842626 :=
  forbidPair leftWord rightWord 1 50 h.toBad.sym h.toBad.rule true false 33 10 66 (by decide +kernel)
theorem c40 : Clause (A R) 32 2251799813685250 :=
  Res.transitive h.toBad leftWord rightWord 32 2251799813685250 1 51 5 33 10 68 (by unfold endsAt; decide +kernel)
theorem c41 : Clause (A R) 0 4503599627370498 :=
  forbidPair leftWord rightWord 1 52 h.toBad.sym h.toBad.rule true false 33 10 72 (by decide +kernel)
theorem c42 : Clause (A R) 64 9007199254740994 :=
  Res.transitive h.toBad leftWord rightWord 64 9007199254740994 1 53 6 33 10 80 (by unfold endsAt; decide +kernel)
theorem c43 : Clause (A R) 0 18014398509481986 :=
  forbidPair leftWord rightWord 1 54 h.toBad.sym h.toBad.rule true false 33 10 130 (by decide +kernel)
theorem c44 : Clause (A R) 512 36028797018963970 :=
  Res.transitive h.toBad leftWord rightWord 512 36028797018963970 1 55 9 33 10 132 (by unfold endsAt; decide +kernel)
theorem c45 : Clause (A R) 0 72057594037927938 :=
  forbidPair leftWord rightWord 1 56 h.toBad.sym h.toBad.rule true false 33 10 136 (by decide +kernel)
theorem c46 : Clause (A R) 1024 144115188075855874 :=
  Res.transitive h.toBad leftWord rightWord 1024 144115188075855874 1 57 10 33 10 144 (by unfold endsAt; decide +kernel)
theorem c47 : Clause (A R) 4096 288230376151711746 :=
  Res.transitive h.toBad leftWord rightWord 4096 288230376151711746 1 58 12 33 10 192 (by unfold endsAt; decide +kernel)
theorem c48 : Clause (A R) 0 12 :=
  forbidPair leftWord rightWord 2 3 h.toBad.sym h.toBad.rule false false 10 36 48 (by decide +kernel)
theorem c49 : Clause (A R) 295147905179352825856 20 :=
  Res.transitive h.toBad leftWord rightWord 295147905179352825856 20 2 4 68 10 36 65 (by unfold endsAt; decide +kernel)
theorem c50 : Clause (A R) 0 36 :=
  forbidPair leftWord rightWord 2 5 h.toBad.sym h.toBad.rule false false 10 36 68 (by decide +kernel)
theorem c51 : Clause (A R) 2361183241434822606848 68 :=
  Res.transitive h.toBad leftWord rightWord 2361183241434822606848 68 2 6 71 10 36 80 (by unfold endsAt; decide +kernel)
theorem c52 : Clause (A R) 0 132 :=
  forbidPair leftWord rightWord 2 7 h.toBad.sym h.toBad.rule false false 10 36 96 (by decide +kernel)
theorem c53 : Clause (A R) 4722366482869645213696 260 :=
  Res.transitive h.toBad leftWord rightWord 4722366482869645213696 260 2 8 72 10 36 129 (by unfold endsAt; decide +kernel)
theorem c54 : Clause (A R) 0 516 :=
  forbidPair leftWord rightWord 2 9 h.toBad.sym h.toBad.rule false false 10 36 132 (by decide +kernel)
theorem c55 : Clause (A R) 37778931862957161709568 1028 :=
  Res.transitive h.toBad leftWord rightWord 37778931862957161709568 1028 2 10 75 10 36 144 (by unfold endsAt; decide +kernel)
theorem c56 : Clause (A R) 0 2052 :=
  forbidPair leftWord rightWord 2 11 h.toBad.sym h.toBad.rule false false 10 36 160 (by decide +kernel)
theorem c57 : Clause (A R) 75557863725914323419136 4100 :=
  Res.transitive h.toBad leftWord rightWord 75557863725914323419136 4100 2 12 76 10 36 192 (by unfold endsAt; decide +kernel)
theorem c58 : Clause (A R) 0 134217732 :=
  forbidPair leftWord rightWord 2 27 h.toBad.sym h.toBad.rule true true 36 10 18 (by decide +kernel)
theorem c59 : Clause (A R) 16 295147905179352825860 :=
  Res.transitive h.toBad leftWord rightWord 16 295147905179352825860 2 68 4 36 10 65 (by unfold endsAt; decide +kernel)
theorem c60 : Clause (A R) 0 590295810358705651716 :=
  forbidPair leftWord rightWord 2 69 h.toBad.sym h.toBad.rule true false 36 10 66 (by decide +kernel)
theorem c61 : Clause (A R) 0 1180591620717411303428 :=
  forbidPair leftWord rightWord 2 70 h.toBad.sym h.toBad.rule true false 36 10 72 (by decide +kernel)
theorem c62 : Clause (A R) 64 2361183241434822606852 :=
  Res.transitive h.toBad leftWord rightWord 64 2361183241434822606852 2 71 6 36 10 80 (by unfold endsAt; decide +kernel)
theorem c63 : Clause (A R) 256 4722366482869645213700 :=
  Res.transitive h.toBad leftWord rightWord 256 4722366482869645213700 2 72 8 36 10 129 (by unfold endsAt; decide +kernel)
theorem c64 : Clause (A R) 0 9444732965739290427396 :=
  forbidPair leftWord rightWord 2 73 h.toBad.sym h.toBad.rule true false 36 10 130 (by decide +kernel)
theorem c65 : Clause (A R) 0 18889465931478580854788 :=
  forbidPair leftWord rightWord 2 74 h.toBad.sym h.toBad.rule true false 36 10 136 (by decide +kernel)
theorem c66 : Clause (A R) 1024 37778931862957161709572 :=
  Res.transitive h.toBad leftWord rightWord 1024 37778931862957161709572 2 75 10 36 10 144 (by unfold endsAt; decide +kernel)
theorem c67 : Clause (A R) 4096 75557863725914323419140 :=
  Res.transitive h.toBad leftWord rightWord 4096 75557863725914323419140 2 76 12 36 10 192 (by unfold endsAt; decide +kernel)
theorem c88 : Clause (A R) 0 80 :=
  forbidPair leftWord rightWord 4 6 h.toBad.sym h.toBad.rule false false 10 65 80 (by decide +kernel)
theorem c89 : Clause (A R) 0 144 :=
  forbidPair leftWord rightWord 4 7 h.toBad.sym h.toBad.rule false false 10 65 96 (by decide +kernel)
theorem c90 : Clause (A R) 0 272 :=
  forbidPair leftWord rightWord 4 8 h.toBad.sym h.toBad.rule false false 10 65 129 (by decide +kernel)
theorem c92 : Clause (A R) 316912650057057350374175801344 1040 :=
  Res.transitive h.toBad leftWord rightWord 316912650057057350374175801344 1040 4 10 98 10 65 144 (by unfold endsAt; decide +kernel)
theorem c93 : Clause (A R) 633825300114114700748351602688 2064 :=
  Res.transitive h.toBad leftWord rightWord 633825300114114700748351602688 2064 4 11 99 10 65 160 (by unfold endsAt; decide +kernel)
theorem c94 : Clause (A R) 0 4112 :=
  forbidPair leftWord rightWord 4 12 h.toBad.sym h.toBad.rule false false 10 65 192 (by decide +kernel)
theorem c95 : Clause (A R) 0 131088 :=
  forbidPair leftWord rightWord 4 17 h.toBad.sym h.toBad.rule true true 65 10 12 (by decide +kernel)
theorem c96 : Clause (A R) 0 536870928 :=
  forbidPair leftWord rightWord 4 29 h.toBad.sym h.toBad.rule true true 65 10 18 (by decide +kernel)
theorem c97 : Clause (A R) 1 2199023255568 :=
  Res.transitive h.toBad leftWord rightWord 1 2199023255568 4 41 0 65 10 20 (by unfold endsAt; decide +kernel)
theorem c98 : Clause (A R) 0 576460752303423504 :=
  forbidPair leftWord rightWord 4 59 h.toBad.sym h.toBad.rule true true 65 10 34 (by decide +kernel)
theorem c99 : Clause (A R) 4 295147905179352825872 :=
  Res.transitive h.toBad leftWord rightWord 4 295147905179352825872 4 68 2 65 10 36 (by unfold endsAt; decide +kernel)
theorem c100 : Clause (A R) 0 151115727451828646838288 :=
  forbidPair leftWord rightWord 4 77 h.toBad.sym h.toBad.rule true true 65 10 40 (by decide +kernel)
theorem c101 : Clause (A R) 8 77371252455336267181195280 :=
  Res.transitive h.toBad leftWord rightWord 8 77371252455336267181195280 4 86 3 65 10 48 (by unfold endsAt; decide +kernel)
theorem c102 : Clause (A R) 0 39614081257132168796771975184 :=
  forbidPair leftWord rightWord 4 95 h.toBad.sym h.toBad.rule true false 65 10 130 (by decide +kernel)
theorem c103 : Clause (A R) 512 79228162514264337593543950352 :=
  Res.transitive h.toBad leftWord rightWord 512 79228162514264337593543950352 4 96 9 65 10 132 (by unfold endsAt; decide +kernel)
theorem c104 : Clause (A R) 0 158456325028528675187087900688 :=
  forbidPair leftWord rightWord 4 97 h.toBad.sym h.toBad.rule true false 65 10 136 (by decide +kernel)
theorem c105 : Clause (A R) 1024 316912650057057350374175801360 :=
  Res.transitive h.toBad leftWord rightWord 1024 316912650057057350374175801360 4 98 10 65 10 144 (by unfold endsAt; decide +kernel)
theorem c106 : Clause (A R) 2048 633825300114114700748351602704 :=
  Res.transitive h.toBad leftWord rightWord 2048 633825300114114700748351602704 4 99 11 65 10 160 (by unfold endsAt; decide +kernel)
theorem c114 : Clause (A R) 0 1073741856 :=
  forbidPair leftWord rightWord 5 30 h.toBad.sym h.toBad.rule true true 68 10 18 (by decide +kernel)
theorem c123 : Clause (A R) 2048 649037107316853453566312041152544 :=
  Res.transitive h.toBad leftWord rightWord 2048 649037107316853453566312041152544 5 109 11 68 10 160 (by unfold endsAt; decide +kernel)
theorem c124 : Clause (A R) 0 192 :=
  forbidPair leftWord rightWord 6 7 h.toBad.sym h.toBad.rule false false 10 80 96 (by decide +kernel)
theorem c125 : Clause (A R) 41538374868278621028243970633760768 320 :=
  Res.transitive h.toBad leftWord rightWord 41538374868278621028243970633760768 320 6 8 115 10 80 129 (by unfold endsAt; decide +kernel)
theorem c127 : Clause (A R) 0 1088 :=
  forbidPair leftWord rightWord 6 10 h.toBad.sym h.toBad.rule false false 10 80 144 (by decide +kernel)
theorem c128 : Clause (A R) 664613997892457936451903530140172288 2112 :=
  Res.transitive h.toBad leftWord rightWord 664613997892457936451903530140172288 2112 6 11 119 10 80 160 (by unfold endsAt; decide +kernel)
theorem c129 : Clause (A R) 0 4160 :=
  forbidPair leftWord rightWord 6 12 h.toBad.sym h.toBad.rule false false 10 80 192 (by decide +kernel)
theorem c130 : Clause (A R) 0 524352 :=
  forbidPair leftWord rightWord 6 19 h.toBad.sym h.toBad.rule true true 80 10 12 (by decide +kernel)
theorem c131 : Clause (A R) 2 9007199254741056 :=
  Res.transitive h.toBad leftWord rightWord 2 9007199254741056 6 53 1 80 10 33 (by unfold endsAt; decide +kernel)
theorem c132 : Clause (A R) 0 4611686018427387968 :=
  forbidPair leftWord rightWord 6 62 h.toBad.sym h.toBad.rule true true 80 10 34 (by decide +kernel)
theorem c134 : Clause (A R) 0 1208925819614629174706240 :=
  forbidPair leftWord rightWord 6 80 h.toBad.sym h.toBad.rule true true 80 10 40 (by decide +kernel)
theorem c135 : Clause (A R) 256 41538374868278621028243970633760832 :=
  Res.transitive h.toBad leftWord rightWord 256 41538374868278621028243970633760832 6 115 8 80 10 129 (by unfold endsAt; decide +kernel)
theorem c136 : Clause (A R) 0 83076749736557242056487941267521600 :=
  forbidPair leftWord rightWord 6 116 h.toBad.sym h.toBad.rule true false 80 10 130 (by decide +kernel)
theorem c137 : Clause (A R) 512 166153499473114484112975882535043136 :=
  Res.transitive h.toBad leftWord rightWord 512 166153499473114484112975882535043136 6 117 9 80 10 132 (by unfold endsAt; decide +kernel)
theorem c138 : Clause (A R) 0 332306998946228968225951765070086208 :=
  forbidPair leftWord rightWord 6 118 h.toBad.sym h.toBad.rule true false 80 10 136 (by decide +kernel)
theorem c139 : Clause (A R) 2048 664613997892457936451903530140172352 :=
  Res.transitive h.toBad leftWord rightWord 2048 664613997892457936451903530140172352 6 119 11 80 10 160 (by unfold endsAt; decide +kernel)
theorem c140 : Clause (A R) 1329227995784915872903807060280344576 384 :=
  Res.transitive h.toBad leftWord rightWord 1329227995784915872903807060280344576 384 7 8 120 10 96 129 (by unfold endsAt; decide +kernel)
theorem c142 : Clause (A R) 21267647932558653966460912964485513216 1152 :=
  Res.transitive h.toBad leftWord rightWord 21267647932558653966460912964485513216 1152 7 10 124 10 96 144 (by unfold endsAt; decide +kernel)
theorem c143 : Clause (A R) 0 2176 :=
  forbidPair leftWord rightWord 7 11 h.toBad.sym h.toBad.rule false false 10 96 160 (by decide +kernel)
theorem c144 : Clause (A R) 0 4224 :=
  forbidPair leftWord rightWord 7 12 h.toBad.sym h.toBad.rule false false 10 96 192 (by decide +kernel)
theorem c145 : Clause (A R) 0 1048704 :=
  forbidPair leftWord rightWord 7 20 h.toBad.sym h.toBad.rule true true 96 10 12 (by decide +kernel)
theorem c146 : Clause (A R) 0 4294967424 :=
  forbidPair leftWord rightWord 7 32 h.toBad.sym h.toBad.rule true true 96 10 18 (by decide +kernel)
theorem c147 : Clause (A R) 1 17592186044544 :=
  Res.transitive h.toBad leftWord rightWord 1 17592186044544 7 44 0 96 10 20 (by unfold endsAt; decide +kernel)
theorem c148 : Clause (A R) 256 1329227995784915872903807060280344704 :=
  Res.transitive h.toBad leftWord rightWord 256 1329227995784915872903807060280344704 7 120 8 96 10 129 (by unfold endsAt; decide +kernel)
theorem c149 : Clause (A R) 0 2658455991569831745807614120560689280 :=
  forbidPair leftWord rightWord 7 121 h.toBad.sym h.toBad.rule true false 96 10 130 (by decide +kernel)
theorem c150 : Clause (A R) 512 5316911983139663491615228241121378432 :=
  Res.transitive h.toBad leftWord rightWord 512 5316911983139663491615228241121378432 7 122 9 96 10 132 (by unfold endsAt; decide +kernel)
theorem c151 : Clause (A R) 0 10633823966279326983230456482242756736 :=
  forbidPair leftWord rightWord 7 123 h.toBad.sym h.toBad.rule true false 96 10 136 (by decide +kernel)
theorem c152 : Clause (A R) 1024 21267647932558653966460912964485513344 :=
  Res.transitive h.toBad leftWord rightWord 1024 21267647932558653966460912964485513344 7 124 10 96 10 144 (by unfold endsAt; decide +kernel)
theorem c154 : Clause (A R) 0 1280 :=
  forbidPair leftWord rightWord 8 10 h.toBad.sym h.toBad.rule false false 10 129 144 (by decide +kernel)
theorem c155 : Clause (A R) 0 2304 :=
  forbidPair leftWord rightWord 8 11 h.toBad.sym h.toBad.rule false false 10 129 160 (by decide +kernel)
theorem c156 : Clause (A R) 0 4352 :=
  forbidPair leftWord rightWord 8 12 h.toBad.sym h.toBad.rule false false 10 129 192 (by decide +kernel)
theorem c157 : Clause (A R) 0 2097408 :=
  forbidPair leftWord rightWord 8 21 h.toBad.sym h.toBad.rule true true 129 10 12 (by decide +kernel)
theorem c158 : Clause (A R) 0 8589934848 :=
  forbidPair leftWord rightWord 8 33 h.toBad.sym h.toBad.rule true true 129 10 18 (by decide +kernel)
theorem c159 : Clause (A R) 1 35184372089088 :=
  Res.transitive h.toBad leftWord rightWord 1 35184372089088 8 45 0 129 10 20 (by unfold endsAt; decide +kernel)
theorem c160 : Clause (A R) 0 9223372036854776064 :=
  forbidPair leftWord rightWord 8 63 h.toBad.sym h.toBad.rule true true 129 10 34 (by decide +kernel)
theorem c161 : Clause (A R) 4 4722366482869645213952 :=
  Res.transitive h.toBad leftWord rightWord 4 4722366482869645213952 8 72 2 129 10 36 (by unfold endsAt; decide +kernel)
theorem c162 : Clause (A R) 0 2417851639229258349412608 :=
  forbidPair leftWord rightWord 8 81 h.toBad.sym h.toBad.rule true true 129 10 40 (by decide +kernel)
theorem c163 : Clause (A R) 8 1237940039285380274899124480 :=
  Res.transitive h.toBad leftWord rightWord 8 1237940039285380274899124480 8 90 3 129 10 48 (by unfold endsAt; decide +kernel)
theorem c164 : Clause (A R) 0 1267650600228229401496703205632 :=
  forbidPair leftWord rightWord 8 100 h.toBad.sym h.toBad.rule true true 129 10 66 (by decide +kernel)
theorem c165 : Clause (A R) 32 40564819207303340847894502572288 :=
  Res.transitive h.toBad leftWord rightWord 32 40564819207303340847894502572288 8 105 5 129 10 68 (by unfold endsAt; decide +kernel)
theorem c166 : Clause (A R) 0 1298074214633706907132624082305280 :=
  forbidPair leftWord rightWord 8 110 h.toBad.sym h.toBad.rule true true 129 10 72 (by decide +kernel)
theorem c167 : Clause (A R) 64 41538374868278621028243970633761024 :=
  Res.transitive h.toBad leftWord rightWord 64 41538374868278621028243970633761024 8 115 6 129 10 80 (by unfold endsAt; decide +kernel)
theorem c168 : Clause (A R) 128 1329227995784915872903807060280344832 :=
  Res.transitive h.toBad leftWord rightWord 128 1329227995784915872903807060280344832 8 120 7 129 10 96 (by unfold endsAt; decide +kernel)
theorem c171 : Clause (A R) 0 4608 :=
  forbidPair leftWord rightWord 9 12 h.toBad.sym h.toBad.rule false false 10 132 192 (by decide +kernel)
theorem c172 : Clause (A R) 0 17179869696 :=
  forbidPair leftWord rightWord 9 34 h.toBad.sym h.toBad.rule true true 132 10 18 (by decide +kernel)
theorem c175 : Clause (A R) 0 9671406556917033397649920 :=
  forbidPair leftWord rightWord 9 83 h.toBad.sym h.toBad.rule true true 132 10 40 (by decide +kernel)
theorem c182 : Clause (A R) 0 3072 :=
  forbidPair leftWord rightWord 10 11 h.toBad.sym h.toBad.rule false false 10 144 160 (by decide +kernel)
theorem c183 : Clause (A R) 0 5120 :=
  forbidPair leftWord rightWord 10 12 h.toBad.sym h.toBad.rule false false 10 144 192 (by decide +kernel)
theorem c184 : Clause (A R) 0 8389632 :=
  forbidPair leftWord rightWord 10 23 h.toBad.sym h.toBad.rule true true 144 10 12 (by decide +kernel)
theorem c185 : Clause (A R) 2 144115188075856896 :=
  Res.transitive h.toBad leftWord rightWord 2 144115188075856896 10 57 1 144 10 33 (by unfold endsAt; decide +kernel)
theorem c186 : Clause (A R) 0 73786976294838207488 :=
  forbidPair leftWord rightWord 10 66 h.toBad.sym h.toBad.rule true true 144 10 34 (by decide +kernel)
theorem c188 : Clause (A R) 0 19342813113834066795299840 :=
  forbidPair leftWord rightWord 10 84 h.toBad.sym h.toBad.rule true true 144 10 40 (by decide +kernel)
theorem c189 : Clause (A R) 16 316912650057057350374175802368 :=
  Res.transitive h.toBad leftWord rightWord 16 316912650057057350374175802368 10 98 4 144 10 65 (by unfold endsAt; decide +kernel)
theorem c190 : Clause (A R) 0 10141204801825835211973625644032 :=
  forbidPair leftWord rightWord 10 103 h.toBad.sym h.toBad.rule true true 144 10 66 (by decide +kernel)
theorem c191 : Clause (A R) 32 324518553658426726783156020577280 :=
  Res.transitive h.toBad leftWord rightWord 32 324518553658426726783156020577280 10 108 5 144 10 68 (by unfold endsAt; decide +kernel)
theorem c192 : Clause (A R) 0 10384593717069655257060992658441216 :=
  forbidPair leftWord rightWord 10 113 h.toBad.sym h.toBad.rule true true 144 10 72 (by decide +kernel)
theorem c193 : Clause (A R) 128 21267647932558653966460912964485514240 :=
  Res.transitive h.toBad leftWord rightWord 128 21267647932558653966460912964485514240 10 124 7 144 10 96 (by unfold endsAt; decide +kernel)
theorem c194 : Clause (A R) 0 6144 :=
  forbidPair leftWord rightWord 11 12 h.toBad.sym h.toBad.rule false false 10 160 192 (by decide +kernel)
theorem c195 : Clause (A R) 0 16779264 :=
  forbidPair leftWord rightWord 11 24 h.toBad.sym h.toBad.rule true true 160 10 12 (by decide +kernel)
theorem c196 : Clause (A R) 0 68719478784 :=
  forbidPair leftWord rightWord 11 36 h.toBad.sym h.toBad.rule true true 160 10 18 (by decide +kernel)
theorem c197 : Clause (A R) 1 281474976712704 :=
  Res.transitive h.toBad leftWord rightWord 1 281474976712704 11 48 0 160 10 20 (by unfold endsAt; decide +kernel)
theorem c198 : Clause (A R) 16 633825300114114700748351604736 :=
  Res.transitive h.toBad leftWord rightWord 16 633825300114114700748351604736 11 99 4 160 10 65 (by unfold endsAt; decide +kernel)
theorem c199 : Clause (A R) 0 20282409603651670423947251288064 :=
  forbidPair leftWord rightWord 11 104 h.toBad.sym h.toBad.rule true true 160 10 66 (by decide +kernel)
theorem c200 : Clause (A R) 32 649037107316853453566312041154560 :=
  Res.transitive h.toBad leftWord rightWord 32 649037107316853453566312041154560 11 109 5 160 10 68 (by unfold endsAt; decide +kernel)
theorem c201 : Clause (A R) 0 20769187434139310514121985316882432 :=
  forbidPair leftWord rightWord 11 114 h.toBad.sym h.toBad.rule true true 160 10 72 (by decide +kernel)
theorem c202 : Clause (A R) 64 664613997892457936451903530140174336 :=
  Res.transitive h.toBad leftWord rightWord 64 664613997892457936451903530140174336 11 119 6 160 10 80 (by unfold endsAt; decide +kernel)
theorem c203 : Clause (A R) 0 33558528 :=
  forbidPair leftWord rightWord 12 25 h.toBad.sym h.toBad.rule true true 192 10 12 (by decide +kernel)
theorem c204 : Clause (A R) 0 137438957568 :=
  forbidPair leftWord rightWord 12 37 h.toBad.sym h.toBad.rule true true 192 10 18 (by decide +kernel)
theorem c205 : Clause (A R) 1 562949953425408 :=
  Res.transitive h.toBad leftWord rightWord 1 562949953425408 12 49 0 192 10 20 (by unfold endsAt; decide +kernel)
theorem c206 : Clause (A R) 2 288230376151715840 :=
  Res.transitive h.toBad leftWord rightWord 2 288230376151715840 12 58 1 192 10 33 (by unfold endsAt; decide +kernel)
theorem c207 : Clause (A R) 0 147573952589676417024 :=
  forbidPair leftWord rightWord 12 67 h.toBad.sym h.toBad.rule true true 192 10 34 (by decide +kernel)
theorem c208 : Clause (A R) 4 75557863725914323423232 :=
  Res.transitive h.toBad leftWord rightWord 4 75557863725914323423232 12 76 2 192 10 36 (by unfold endsAt; decide +kernel)
theorem c209 : Clause (A R) 0 38685626227668133590601728 :=
  forbidPair leftWord rightWord 12 85 h.toBad.sym h.toBad.rule true true 192 10 40 (by decide +kernel)
theorem c210 : Clause (A R) 8 19807040628566084398385991680 :=
  Res.transitive h.toBad leftWord rightWord 8 19807040628566084398385991680 12 94 3 192 10 48 (by unfold endsAt; decide +kernel)
theorem c211 : Clause (A R) 67108864 24576 :=
  Res.transitive h.toBad leftWord rightWord 67108864 24576 13 14 26 12 18 33 (by unfold endsAt; decide +kernel)
theorem c212 : Clause (A R) 0 40960 :=
  forbidPair leftWord rightWord 13 15 h.toBad.sym h.toBad.rule false false 12 18 34 (by decide +kernel)
theorem c213 : Clause (A R) 0 73728 :=
  forbidPair leftWord rightWord 13 16 h.toBad.sym h.toBad.rule false false 12 18 48 (by decide +kernel)
theorem c214 : Clause (A R) 536870912 139264 :=
  Res.transitive h.toBad leftWord rightWord 536870912 139264 13 17 29 12 18 65 (by unfold endsAt; decide +kernel)
end EFL13M33Three.Vacancy.R65
