module
public import EFL13.M33Three.FiveRup

@[expose] public section
namespace EFL13M33Three.FiveRup.P35
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def leaves : List Clause := [(0,3),(0,5),(0,9),(0,6),(0,10),(0,12),(0,48),(0,80),(0,144),(0,96),(0,160),(0,192),(0,1792),(0,2816),(0,3328),(0,3584),(0,28672),(0,45056),(0,53248),(0,57344),(0,17),(0,34),(0,68),(0,136),(0,257),(0,514),(0,1028),(0,2056),(0,4097),(0,8194),(0,16388),(0,32776),(0,272),(0,544),(0,1088),(0,2176),(0,4112),(0,8224),(0,16448),(0,32896),(0,4352),(0,8704),(0,17408),(0,34816),(38523,0),(15483,0),(13293,0),(51575,0),(15485,0),(50619,0),(42459,0),(27099,0),(23259,0),(39399,0),(50139,0),(38379,0),(39639,0),(23019,0),(50109,0),(38589,0),(41949,0),(43479,0),(27069,0),(15549,0),(51639,0),(37869,0),(40119,0),(14829,0),(41943,0),(14043,0),(37758,0),(15591,0),(50046,0),(38526,0),(14046,0),(42475,0),(38635,0),(39655,0),(50155,0),(15595,0),(38590,0),(15550,0),(15070,0),(23230,0),(14830,0),(22205,0),(21950,0),(14061,0),(40167,0),(38637,0),(27837,0),(27117,0),(23277,0),(15597,0),(23742,0),(38382,0),(15582,0),(51579,0),(39549,0),(43389,0),(39294,0),(37854,0),(40059,0),(14814,0),(38334,0),(23787,0)]
theorem impossible (v : Model) (h : ∀ c ∈ leaves, holds v c) : False := by
  have h0 := h (0,3) (by decide +kernel)
  have h1 := h (0,5) (by decide +kernel)
  have h2 := h (0,9) (by decide +kernel)
  have h3 := h (0,6) (by decide +kernel)
  have h4 := h (0,10) (by decide +kernel)
  have h5 := h (0,12) (by decide +kernel)
  have h6 := h (0,48) (by decide +kernel)
  have h7 := h (0,80) (by decide +kernel)
  have h8 := h (0,144) (by decide +kernel)
  have h9 := h (0,96) (by decide +kernel)
  have h10 := h (0,160) (by decide +kernel)
  have h11 := h (0,192) (by decide +kernel)
  have h12 := h (0,1792) (by decide +kernel)
  have h13 := h (0,2816) (by decide +kernel)
  have h14 := h (0,3328) (by decide +kernel)
  have h15 := h (0,3584) (by decide +kernel)
  have h16 := h (0,28672) (by decide +kernel)
  have h17 := h (0,45056) (by decide +kernel)
  have h18 := h (0,53248) (by decide +kernel)
  have h19 := h (0,57344) (by decide +kernel)
  have h20 := h (0,17) (by decide +kernel)
  have h21 := h (0,34) (by decide +kernel)
  have h22 := h (0,68) (by decide +kernel)
  have h23 := h (0,136) (by decide +kernel)
  have h24 := h (0,257) (by decide +kernel)
  have h25 := h (0,514) (by decide +kernel)
  have h26 := h (0,1028) (by decide +kernel)
  have h27 := h (0,2056) (by decide +kernel)
  have h28 := h (0,4097) (by decide +kernel)
  have h29 := h (0,8194) (by decide +kernel)
  have h30 := h (0,16388) (by decide +kernel)
  have h31 := h (0,32776) (by decide +kernel)
  have h32 := h (0,272) (by decide +kernel)
  have h33 := h (0,544) (by decide +kernel)
  have h34 := h (0,1088) (by decide +kernel)
  have h35 := h (0,2176) (by decide +kernel)
  have h36 := h (0,4112) (by decide +kernel)
  have h37 := h (0,8224) (by decide +kernel)
  have h38 := h (0,16448) (by decide +kernel)
  have h39 := h (0,32896) (by decide +kernel)
  have h40 := h (0,4352) (by decide +kernel)
  have h41 := h (0,8704) (by decide +kernel)
  have h42 := h (0,17408) (by decide +kernel)
  have h43 := h (0,34816) (by decide +kernel)
  have h44 := h (38523,0) (by decide +kernel)
  have h45 := h (15483,0) (by decide +kernel)
  have h46 := h (13293,0) (by decide +kernel)
  have h47 := h (51575,0) (by decide +kernel)
  have h48 := h (15485,0) (by decide +kernel)
  have h49 := h (50619,0) (by decide +kernel)
  have h50 := h (42459,0) (by decide +kernel)
  have h51 := h (27099,0) (by decide +kernel)
  have h52 := h (23259,0) (by decide +kernel)
  have h53 := h (39399,0) (by decide +kernel)
  have h54 := h (50139,0) (by decide +kernel)
  have h55 := h (38379,0) (by decide +kernel)
  have h56 := h (39639,0) (by decide +kernel)
  have h57 := h (23019,0) (by decide +kernel)
  have h58 := h (50109,0) (by decide +kernel)
  have h59 := h (38589,0) (by decide +kernel)
  have h60 := h (41949,0) (by decide +kernel)
  have h61 := h (43479,0) (by decide +kernel)
  have h62 := h (27069,0) (by decide +kernel)
  have h63 := h (15549,0) (by decide +kernel)
  have h64 := h (51639,0) (by decide +kernel)
  have h65 := h (37869,0) (by decide +kernel)
  have h66 := h (40119,0) (by decide +kernel)
  have h67 := h (14829,0) (by decide +kernel)
  have h68 := h (41943,0) (by decide +kernel)
  have h69 := h (14043,0) (by decide +kernel)
  have h70 := h (37758,0) (by decide +kernel)
  have h71 := h (15591,0) (by decide +kernel)
  have h72 := h (50046,0) (by decide +kernel)
  have h73 := h (38526,0) (by decide +kernel)
  have h74 := h (14046,0) (by decide +kernel)
  have h75 := h (42475,0) (by decide +kernel)
  have h76 := h (38635,0) (by decide +kernel)
  have h77 := h (39655,0) (by decide +kernel)
  have h78 := h (50155,0) (by decide +kernel)
  have h79 := h (15595,0) (by decide +kernel)
  have h80 := h (38590,0) (by decide +kernel)
  have h81 := h (15550,0) (by decide +kernel)
  have h82 := h (15070,0) (by decide +kernel)
  have h83 := h (23230,0) (by decide +kernel)
  have h84 := h (14830,0) (by decide +kernel)
  have h85 := h (22205,0) (by decide +kernel)
  have h86 := h (21950,0) (by decide +kernel)
  have h87 := h (14061,0) (by decide +kernel)
  have h88 := h (40167,0) (by decide +kernel)
  have h89 := h (38637,0) (by decide +kernel)
  have h90 := h (27837,0) (by decide +kernel)
  have h91 := h (27117,0) (by decide +kernel)
  have h92 := h (23277,0) (by decide +kernel)
  have h93 := h (15597,0) (by decide +kernel)
  have h94 := h (23742,0) (by decide +kernel)
  have h95 := h (38382,0) (by decide +kernel)
  have h96 := h (15582,0) (by decide +kernel)
  have h97 := h (51579,0) (by decide +kernel)
  have h98 := h (39549,0) (by decide +kernel)
  have h99 := h (43389,0) (by decide +kernel)
  have h100 := h (39294,0) (by decide +kernel)
  have h101 := h (37854,0) (by decide +kernel)
  have h102 := h (40059,0) (by decide +kernel)
  have h103 := h (14814,0) (by decide +kernel)
  have h104 := h (38334,0) (by decide +kernel)
  have h105 := h (23787,0) (by decide +kernel)
  have h106 : holds v (0,49664) :=
    @unit v (0,49664) (0,17408) 10 false rfl h42 <|
    @unit v (1024,49664) (0,16448) 6 false rfl h38 <|
    @unit v (1088,49664) (0,16388) 2 false rfl h30 <|
    @unit v (1092,49664) (0,57344) 13 false rfl h19 <|
    @unit v (9284,49664) (0,53248) 12 false rfl h18 <|
    @unit v (13380,49664) (0,34816) 11 false rfl h43 <|
    @unit v (15428,49664) (0,32896) 7 false rfl h39 <|
    @unit v (15556,49664) (0,32776) 3 false rfl h31 <|
    @unit v (15564,49664) (0,514) 1 false rfl h25 <|
    @unit v (15566,49664) (0,544) 5 false rfl h33 <|
    @unit v (15598,49664) (15550,0) 4 true rfl h81 <|
    @unit v (15598,49680) (15591,0) 0 true rfl h71 <|
    @done v (15598,49681) (0,17) rfl h20
  have h107 : holds v (32,49152) :=
    @unit v (32,49152) (0,49664) 9 false rfl h106 <|
    @unit v (544,49152) (0,17408) 10 false rfl h42 <|
    @unit v (1568,49152) (0,16448) 6 false rfl h38 <|
    @unit v (1632,49152) (0,16388) 2 false rfl h30 <|
    @unit v (1636,49152) (0,57344) 13 false rfl h19 <|
    @unit v (9828,49152) (0,53248) 12 false rfl h18 <|
    @unit v (13924,49152) (0,34816) 11 false rfl h43 <|
    @unit v (15972,49152) (0,32896) 7 false rfl h39 <|
    @unit v (16100,49152) (0,32776) 3 false rfl h31 <|
    @unit v (16108,49152) (14061,0) 0 true rfl h87 <|
    @unit v (16108,49153) (0,3) 1 false rfl h0 <|
    @unit v (16110,49153) (0,17) 4 false rfl h20 <|
    @done v (16126,49153) (15550,0) rfl h81
  have h108 : holds v (0,49152) :=
    @unit v (0,49152) (0,34816) 11 false rfl h43 <|
    @unit v (2048,49152) (0,32896) 7 false rfl h39 <|
    @unit v (2176,49152) (0,32776) 3 false rfl h31 <|
    @unit v (2184,49152) (0,53248) 12 false rfl h18 <|
    @unit v (6280,49152) (0,57344) 13 false rfl h19 <|
    @unit v (14472,49152) (0,16388) 2 false rfl h30 <|
    @unit v (14476,49152) (0,16448) 6 false rfl h38 <|
    @unit v (14540,49152) (0,17408) 10 false rfl h42 <|
    @unit v (15564,49152) (32,49152) 5 true rfl h107 <|
    @unit v (15564,49184) (0,48) 4 false rfl h6 <|
    @unit v (15580,49184) (0,34) 1 false rfl h21 <|
    @done v (15582,49184) (15582,0) rfl h96
  have h109 : holds v (13376,32800) :=
    @unit v (13376,32800) (0,34816) 11 false rfl h43 <|
    @unit v (15424,32800) (0,32896) 7 false rfl h39 <|
    @unit v (15552,32800) (0,32776) 3 false rfl h31 <|
    @unit v (15560,32800) (0,48) 4 false rfl h6 <|
    @unit v (15576,32800) (0,34) 1 false rfl h21 <|
    @unit v (15578,32800) (0,544) 9 false rfl h33 <|
    @unit v (16090,32800) (14043,0) 0 true rfl h69 <|
    @unit v (16090,32801) (15582,0) 2 true rfl h96 <|
    @done v (16090,32805) (0,5) rfl h1
  have h110 : holds v (13392,32772) :=
    @unit v (13392,32772) (13376,32800) 5 false rfl h109 <|
    @unit v (13424,32772) (0,34816) 11 false rfl h43 <|
    @unit v (15472,32772) (0,32776) 3 false rfl h31 <|
    @unit v (15480,32772) (0,5) 0 false rfl h1 <|
    @unit v (15481,32772) (0,6) 1 false rfl h3 <|
    @done v (15483,32772) (15483,0) rfl h45
  have h111 : holds v (13392,32768) :=
    @unit v (13392,32768) (13376,32800) 5 false rfl h109 <|
    @unit v (13424,32768) (0,49152) 14 false rfl h108 <|
    @unit v (29808,32768) (0,34816) 11 false rfl h43 <|
    @unit v (31856,32768) (0,32896) 7 false rfl h39 <|
    @unit v (31984,32768) (0,32776) 3 false rfl h31 <|
    @unit v (31992,32768) (13392,32772) 2 false rfl h110 <|
    @unit v (31996,32768) (27837,0) 0 true rfl h90 <|
    @unit v (31996,32769) (15582,0) 1 true rfl h96 <|
    @done v (31996,32771) (0,3) rfl h0
  have h112 : holds v (15593,0) :=
    @unit v (15593,0) (15595,0) 1 true rfl h79 <|
    @unit v (15593,2) (15597,0) 2 true rfl h93 <|
    @done v (15593,6) (0,6) rfl h3
  have h113 : holds v (13376,32768) :=
    @unit v (13376,32768) (0,34816) 11 false rfl h43 <|
    @unit v (15424,32768) (0,32896) 7 false rfl h39 <|
    @unit v (15552,32768) (0,32776) 3 false rfl h31 <|
    @unit v (15560,32768) (13376,32800) 5 false rfl h109 <|
    @unit v (15592,32768) (13392,32768) 4 true rfl h111 <|
    @unit v (15592,32784) (0,17) 0 false rfl h20 <|
    @done v (15593,32784) (15593,0) rfl h112
  have h114 : holds v (13312,32768) :=
    @unit v (13312,32768) (0,49152) 14 false rfl h108 <|
    @unit v (29696,32768) (0,34816) 11 false rfl h43 <|
    @unit v (31744,32768) (0,32896) 7 false rfl h39 <|
    @unit v (31872,32768) (0,32776) 3 false rfl h31 <|
    @unit v (31880,32768) (13376,32768) 6 true rfl h113 <|
    @unit v (31880,32832) (0,80) 4 false rfl h7 <|
    @unit v (31896,32832) (0,96) 5 false rfl h9 <|
    @unit v (31928,32832) (0,68) 2 false rfl h22 <|
    @unit v (31932,32832) (27837,0) 0 true rfl h90 <|
    @unit v (31932,32833) (23742,0) 1 true rfl h94 <|
    @done v (31932,32835) (0,3) rfl h0
  have h115 : holds v (12320,32769) :=
    @unit v (12320,32769) (13312,32768) 10 true rfl h114 <|
    @unit v (12320,33793) (0,1088) 6 false rfl h34 <|
    @unit v (12384,33793) (0,1028) 2 false rfl h26 <|
    @unit v (12388,33793) (0,34816) 11 false rfl h43 <|
    @unit v (14436,33793) (0,32896) 7 false rfl h39 <|
    @unit v (14564,33793) (0,32776) 3 false rfl h31 <|
    @unit v (14572,33793) (0,3) 1 false rfl h0 <|
    @unit v (14574,33793) (0,257) 8 false rfl h24 <|
    @done v (14830,33793) (14830,0) rfl h84
  have h116 : holds v (12320,32768) :=
    @unit v (12320,32768) (13312,32768) 10 true rfl h114 <|
    @unit v (12320,33792) (0,1088) 6 false rfl h34 <|
    @unit v (12384,33792) (0,1028) 2 false rfl h26 <|
    @unit v (12388,33792) (0,49152) 14 false rfl h108 <|
    @unit v (28772,33792) (0,34816) 11 false rfl h43 <|
    @unit v (30820,33792) (0,32896) 7 false rfl h39 <|
    @unit v (30948,33792) (0,32776) 3 false rfl h31 <|
    @unit v (30956,33792) (12320,32769) 0 false rfl h115 <|
    @unit v (30957,33792) (27117,0) 8 true rfl h91 <|
    @unit v (30957,34048) (23277,0) 9 true rfl h92 <|
    @done v (30957,34560) (0,1792) rfl h12
  have h117 : holds v (12288,32768) :=
    @unit v (12288,32768) (0,34816) 11 false rfl h43 <|
    @unit v (14336,32768) (0,32896) 7 false rfl h39 <|
    @unit v (14464,32768) (0,32776) 3 false rfl h31 <|
    @unit v (14472,32768) (13312,32768) 10 true rfl h114 <|
    @unit v (14472,33792) (0,1028) 2 false rfl h26 <|
    @unit v (14476,33792) (0,1088) 6 false rfl h34 <|
    @unit v (14540,33792) (12320,32768) 5 true rfl h116 <|
    @unit v (14540,33824) (0,48) 4 false rfl h6 <|
    @unit v (14556,33824) (0,34) 1 false rfl h21 <|
    @unit v (14558,33824) (0,544) 9 false rfl h33 <|
    @done v (15070,33824) (15070,0) rfl h82
  have h118 : holds v (27097,0) :=
    @unit v (27097,0) (27099,0) 1 true rfl h51 <|
    @unit v (27097,2) (0,6) 2 false rfl h3 <|
    @unit v (27101,2) (0,34) 5 false rfl h21 <|
    @done v (27133,2) (27117,0) rfl h91
  have h119 : holds v (27033,0) :=
    @unit v (27033,0) (27097,0) 6 true rfl h118 <|
    @unit v (27033,64) (0,96) 5 false rfl h9 <|
    @unit v (27065,64) (0,68) 2 false rfl h22 <|
    @done v (27069,64) (27069,0) rfl h62
  have h120 : holds v (8192,32768) :=
    @unit v (8192,32768) (0,49152) 14 false rfl h108 <|
    @unit v (24576,32768) (0,34816) 11 false rfl h43 <|
    @unit v (26624,32768) (0,32896) 7 false rfl h39 <|
    @unit v (26752,32768) (0,32776) 3 false rfl h31 <|
    @unit v (26760,32768) (12288,32768) 12 true rfl h117 <|
    @unit v (26760,36864) (0,4097) 0 false rfl h28 <|
    @unit v (26761,36864) (0,4112) 4 false rfl h36 <|
    @unit v (26777,36864) (0,4352) 8 false rfl h40 <|
    @done v (27033,36864) (27033,0) rfl h119
  have h121 : holds v (23226,0) :=
    @unit v (23226,0) (23230,0) 2 true rfl h83 <|
    @unit v (23226,4) (0,5) 0 false rfl h1 <|
    @unit v (23227,4) (0,68) 6 false rfl h22 <|
    @done v (23291,4) (23259,0) rfl h52
  have h122 : holds v (23210,0) :=
    @unit v (23210,0) (23226,0) 4 true rfl h121 <|
    @unit v (23210,16) (0,80) 6 false rfl h7 <|
    @unit v (23274,16) (0,17) 0 false rfl h20 <|
    @unit v (23275,16) (0,272) 8 false rfl h32 <|
    @done v (23531,16) (23019,0) rfl h57
  have h123 : holds v (0,32768) :=
    @unit v (0,32768) (0,32776) 3 false rfl h31 <|
    @unit v (8,32768) (0,32896) 7 false rfl h39 <|
    @unit v (136,32768) (0,34816) 11 false rfl h43 <|
    @unit v (2184,32768) (0,49152) 14 false rfl h108 <|
    @unit v (18568,32768) (8192,32768) 13 true rfl h120 <|
    @unit v (18568,40960) (0,45056) 12 false rfl h17 <|
    @unit v (22664,40960) (0,8194) 1 false rfl h29 <|
    @unit v (22666,40960) (0,8224) 5 false rfl h37 <|
    @unit v (22698,40960) (0,8704) 9 false rfl h41 <|
    @done v (23210,40960) (23210,0) rfl h122
  have h124 : holds v (23017,0) :=
    @unit v (23017,0) (23019,0) 1 true rfl h57 <|
    @unit v (23017,2) (0,6) 2 false rfl h3 <|
    @unit v (23021,2) (0,8194) 13 false rfl h29 <|
    @done v (31213,2) (27117,0) rfl h91
  have h125 : holds v (6637,0) :=
    @unit v (6637,0) (0,32768) 15 false rfl h123 <|
    @unit v (39405,0) (14829,0) 13 true rfl h67 <|
    @unit v (39405,8192) (37869,0) 9 true rfl h65 <|
    @done v (39405,8704) (0,8704) rfl h41
  have h126 : holds v (6633,0) :=
    @unit v (6633,0) (23017,0) 14 true rfl h124 <|
    @unit v (6633,16384) (0,16388) 2 false rfl h30 <|
    @done v (6637,16384) (6637,0) rfl h125
  have h127 : holds v (2184,16) :=
    @unit v (2184,16) (0,48) 5 false rfl h6 <|
    @unit v (2216,16) (0,80) 6 false rfl h7 <|
    @unit v (2280,16) (0,17) 0 false rfl h20 <|
    @unit v (2281,16) (0,272) 8 false rfl h32 <|
    @unit v (2537,16) (0,4112) 12 false rfl h36 <|
    @done v (6633,16) (6633,0) rfl h126
  have h128 : holds v (6269,256) :=
    @unit v (6269,256) (0,32768) 15 false rfl h123 <|
    @unit v (39037,256) (39549,0) 9 true rfl h98 <|
    @unit v (39037,768) (0,1792) 10 false rfl h12 <|
    @unit v (40061,768) (0,8704) 13 false rfl h41 <|
    @done v (48253,768) (15485,0) rfl h48
  have h129 : holds v (6377,0) :=
    @unit v (6377,0) (2184,16) 4 false rfl h127 <|
    @unit v (6393,0) (6633,0) 8 true rfl h126 <|
    @unit v (6393,256) (6269,256) 2 true rfl h128 <|
    @unit v (6393,260) (0,6) 1 false rfl h3 <|
    @unit v (6395,260) (0,1028) 10 false rfl h26 <|
    @unit v (7419,260) (0,16388) 14 false rfl h30 <|
    @done v (23803,260) (23787,0) rfl h105
  have h130 : holds v (6345,0) :=
    @unit v (6345,0) (0,32768) 15 false rfl h123 <|
    @unit v (39113,0) (2184,16) 4 false rfl h127 <|
    @unit v (39129,0) (6377,0) 5 true rfl h129 <|
    @unit v (39129,32) (0,34) 1 false rfl h21 <|
    @unit v (39131,32) (0,544) 9 false rfl h33 <|
    @unit v (39643,32) (39639,0) 2 true rfl h56 <|
    @unit v (39643,36) (23259,0) 14 true rfl h52 <|
    @done v (39643,16420) (0,16388) rfl h30
  have h131 : holds v (6281,0) :=
    @unit v (6281,0) (2184,16) 4 false rfl h127 <|
    @unit v (6297,0) (6345,0) 6 true rfl h130 <|
    @unit v (6297,64) (0,96) 5 false rfl h9 <|
    @unit v (6329,64) (0,68) 2 false rfl h22 <|
    @unit v (6333,64) (0,1088) 10 false rfl h34 <|
    @unit v (7357,64) (0,16448) 14 false rfl h38 <|
    @unit v (23741,64) (15549,0) 13 true rfl h63 <|
    @unit v (23741,8256) (22205,0) 9 true rfl h85 <|
    @done v (23741,8768) (0,8704) rfl h41
  have h132 : holds v (409,64) :=
    @unit v (409,64) (0,32768) 15 false rfl h123 <|
    @unit v (33177,64) (0,96) 5 false rfl h9 <|
    @unit v (33209,64) (0,68) 2 false rfl h22 <|
    @unit v (33213,64) (0,1088) 10 false rfl h34 <|
    @unit v (34237,64) (0,16448) 14 false rfl h38 <|
    @unit v (50621,64) (50109,0) 9 true rfl h58 <|
    @unit v (50621,576) (50619,0) 1 true rfl h49 <|
    @done v (50621,578) (0,514) rfl h25
  have h133 : holds v (2173,4096) :=
    @unit v (2173,4096) (0,32768) 15 false rfl h123 <|
    @unit v (34941,4096) (0,4352) 8 false rfl h40 <|
    @unit v (35197,4096) (43389,0) 13 true rfl h99 <|
    @unit v (35197,12288) (0,28672) 14 false rfl h16 <|
    @unit v (51581,12288) (0,8194) 1 false rfl h29 <|
    @unit v (51583,12288) (0,8704) 9 false rfl h41 <|
    @done v (52095,12288) (50046,0) rfl h72
  have h134 : holds v (2169,4096) :=
    @unit v (2169,4096) (0,32768) 15 false rfl h123 <|
    @unit v (34937,4096) (0,4352) 8 false rfl h40 <|
    @unit v (35193,4096) (2173,4096) 2 true rfl h133 <|
    @unit v (35193,4100) (0,6) 1 false rfl h3 <|
    @unit v (35195,4100) (0,16388) 14 false rfl h30 <|
    @done v (51579,4100) (51579,0) rfl h97
  have h135 : holds v (2185,0) :=
    @unit v (2185,0) (0,32768) 15 false rfl h123 <|
    @unit v (34953,0) (2184,16) 4 false rfl h127 <|
    @unit v (34969,0) (6281,0) 12 true rfl h131 <|
    @unit v (34969,4096) (0,4352) 8 false rfl h40 <|
    @unit v (35225,4096) (409,64) 6 false rfl h132 <|
    @unit v (35289,4096) (2169,4096) 5 true rfl h134 <|
    @unit v (35289,4128) (0,34) 1 false rfl h21 <|
    @unit v (35291,4128) (0,544) 9 false rfl h33 <|
    @unit v (35803,4128) (0,8224) 13 false rfl h37 <|
    @unit v (43995,4128) (50139,0) 14 true rfl h54 <|
    @unit v (43995,20512) (42459,0) 10 true rfl h50 <|
    @done v (43995,21536) (0,17408) rfl h42
  have h136 : holds v (2248,0) :=
    @unit v (2248,0) (0,32768) 15 false rfl h123 <|
    @unit v (35016,0) (2185,0) 0 true rfl h135 <|
    @unit v (35016,1) (0,4097) 12 false rfl h28 <|
    @unit v (39112,1) (0,257) 8 false rfl h24 <|
    @unit v (39368,1) (0,5) 2 false rfl h1 <|
    @unit v (39372,1) (0,3) 1 false rfl h0 <|
    @unit v (39374,1) (2184,16) 4 false rfl h127 <|
    @unit v (39390,1) (39294,0) 5 true rfl h100 <|
    @unit v (39390,33) (14814,0) 13 true rfl h103 <|
    @done v (39390,8225) (0,8224) rfl h37
  have h137 : holds v (2184,0) :=
    @unit v (2184,0) (0,32768) 15 false rfl h123 <|
    @unit v (34952,0) (2184,16) 4 false rfl h127 <|
    @unit v (34968,0) (2185,0) 0 true rfl h135 <|
    @unit v (34968,1) (0,3) 1 false rfl h0 <|
    @unit v (34970,1) (0,5) 2 false rfl h1 <|
    @unit v (34974,1) (0,257) 8 false rfl h24 <|
    @unit v (35230,1) (0,4097) 12 false rfl h28 <|
    @unit v (39326,1) (2248,0) 6 true rfl h136 <|
    @unit v (39326,65) (0,96) 5 false rfl h9 <|
    @unit v (39358,65) (0,1088) 10 false rfl h34 <|
    @done v (40382,65) (38334,0) rfl h104
  have h138 : holds v (6154,4) :=
    @unit v (6154,4) (0,32768) 15 false rfl h123 <|
    @unit v (38922,4) (2184,0) 7 true rfl h137 <|
    @unit v (38922,132) (0,192) 6 false rfl h11 <|
    @unit v (38986,132) (0,160) 5 false rfl h10 <|
    @unit v (39018,132) (0,144) 4 false rfl h8 <|
    @unit v (39034,132) (0,5) 0 false rfl h1 <|
    @unit v (39035,132) (0,1028) 10 false rfl h26 <|
    @done v (40059,132) (40059,0) rfl h102
  have h139 : holds v (6270,0) :=
    @unit v (6270,0) (0,32768) 15 false rfl h123 <|
    @unit v (39038,0) (39294,0) 8 true rfl h100 <|
    @unit v (39038,256) (0,257) 0 false rfl h24 <|
    @done v (39039,256) (6269,256) rfl h128
  have h140 : holds v (6154,0) :=
    @unit v (6154,0) (2184,0) 7 true rfl h137 <|
    @unit v (6154,128) (0,192) 6 false rfl h11 <|
    @unit v (6218,128) (0,160) 5 false rfl h10 <|
    @unit v (6250,128) (0,144) 4 false rfl h8 <|
    @unit v (6266,128) (6154,4) 2 false rfl h138 <|
    @done v (6270,128) (6270,0) rfl h139
  have h141 : holds v (6152,0) :=
    @unit v (6152,0) (0,32768) 15 false rfl h123 <|
    @unit v (38920,0) (2184,0) 7 true rfl h137 <|
    @unit v (38920,128) (0,192) 6 false rfl h11 <|
    @unit v (38984,128) (0,160) 5 false rfl h10 <|
    @unit v (39016,128) (0,144) 4 false rfl h8 <|
    @unit v (39032,128) (6154,0) 1 true rfl h140 <|
    @unit v (39032,130) (0,3) 0 false rfl h0 <|
    @unit v (39033,130) (0,6) 2 false rfl h3 <|
    @unit v (39037,130) (0,514) 9 false rfl h25 <|
    @done v (39549,130) (39549,0) rfl h98
  have h142 : holds v (2056,0) :=
    @unit v (2056,0) (2184,0) 7 true rfl h137 <|
    @unit v (2056,128) (0,144) 4 false rfl h8 <|
    @unit v (2072,128) (0,160) 5 false rfl h10 <|
    @unit v (2104,128) (0,192) 6 false rfl h11 <|
    @unit v (2168,128) (6152,0) 12 true rfl h141 <|
    @unit v (2168,4224) (0,4097) 0 false rfl h28 <|
    @done v (2169,4224) (2169,4096) rfl h134
  have h143 : holds v (2112,4096) :=
    @unit v (2112,4096) (0,32768) 15 false rfl h123 <|
    @unit v (34880,4096) (0,4352) 8 false rfl h40 <|
    @unit v (35136,4096) (0,4112) 4 false rfl h36 <|
    @unit v (35152,4096) (2056,0) 3 true rfl h142 <|
    @unit v (35152,4104) (0,136) 7 false rfl h23 <|
    @unit v (35280,4104) (0,12) 2 false rfl h5 <|
    @unit v (35284,4104) (0,10) 1 false rfl h4 <|
    @unit v (35286,4104) (0,9) 0 false rfl h2 <|
    @unit v (35287,4104) (43479,0) 13 true rfl h61 <|
    @unit v (35287,12296) (0,28672) 14 false rfl h16 <|
    @unit v (51671,12296) (0,8224) 5 false rfl h37 <|
    @done v (51703,12296) (51575,0) rfl h47
  have h144 : holds v (2048,4096) :=
    @unit v (2048,4096) (0,32768) 15 false rfl h123 <|
    @unit v (34816,4096) (2056,0) 3 true rfl h142 <|
    @unit v (34816,4104) (0,136) 7 false rfl h23 <|
    @unit v (34944,4104) (0,12) 2 false rfl h5 <|
    @unit v (34948,4104) (0,10) 1 false rfl h4 <|
    @unit v (34950,4104) (0,9) 0 false rfl h2 <|
    @unit v (34951,4104) (0,4112) 4 false rfl h36 <|
    @unit v (34967,4104) (0,4352) 8 false rfl h40 <|
    @unit v (35223,4104) (2112,4096) 6 true rfl h143 <|
    @unit v (35223,4168) (0,96) 5 false rfl h9 <|
    @unit v (35255,4168) (0,16448) 14 false rfl h38 <|
    @done v (51639,4168) (51639,0) rfl h64
  have h145 : holds v (2048,64) :=
    @unit v (2048,64) (0,32768) 15 false rfl h123 <|
    @unit v (34816,64) (2048,4096) 12 false rfl h144 <|
    @unit v (38912,64) (2056,0) 3 true rfl h142 <|
    @unit v (38912,72) (0,136) 7 false rfl h23 <|
    @unit v (39040,72) (0,12) 2 false rfl h5 <|
    @unit v (39044,72) (0,10) 1 false rfl h4 <|
    @unit v (39046,72) (0,9) 0 false rfl h2 <|
    @unit v (39047,72) (0,80) 4 false rfl h7 <|
    @unit v (39063,72) (0,96) 5 false rfl h9 <|
    @unit v (39095,72) (0,1088) 10 false rfl h34 <|
    @done v (40119,72) (40119,0) rfl h66
  have h146 : holds v (6375,0) :=
    @unit v (6375,0) (0,32768) 15 false rfl h123 <|
    @unit v (39143,0) (40167,0) 10 true rfl h88 <|
    @unit v (39143,1024) (39655,0) 9 true rfl h77 <|
    @unit v (39143,1536) (39399,0) 8 true rfl h53 <|
    @done v (39143,1792) (0,1792) rfl h12
  have h147 : holds v (6343,0) :=
    @unit v (6343,0) (0,32768) 15 false rfl h123 <|
    @unit v (39111,0) (6375,0) 5 true rfl h146 <|
    @unit v (39111,32) (0,48) 4 false rfl h6 <|
    @unit v (39127,32) (0,544) 9 false rfl h33 <|
    @done v (39639,32) (39639,0) rfl h56
  have h148 : holds v (2048,0) :=
    @unit v (2048,0) (2056,0) 3 true rfl h142 <|
    @unit v (2048,8) (0,9) 0 false rfl h2 <|
    @unit v (2049,8) (0,10) 1 false rfl h4 <|
    @unit v (2051,8) (0,12) 2 false rfl h5 <|
    @unit v (2055,8) (0,136) 7 false rfl h23 <|
    @unit v (2183,8) (2048,4096) 12 false rfl h144 <|
    @unit v (6279,8) (2048,64) 6 false rfl h145 <|
    @done v (6343,8) (6343,0) rfl h147
  have h149 : holds v (0,8) :=
    @unit v (0,8) (2048,0) 11 true rfl h148 <|
    @done v (0,2056) (0,2056) rfl h27
  have h150 : holds v (0,128) :=
    @unit v (0,128) (2048,0) 11 true rfl h148 <|
    @done v (0,2176) (0,2176) rfl h35
  have h151 : holds v (4160,1056) :=
    @unit v (4160,1056) (2048,0) 11 true rfl h148 <|
    @unit v (4160,3104) (0,128) 7 false rfl h150 <|
    @unit v (4288,3104) (0,32768) 15 false rfl h123 <|
    @unit v (37056,3104) (0,8) 3 false rfl h149 <|
    @unit v (37064,3104) (0,544) 9 false rfl h33 <|
    @unit v (37576,3104) (0,34) 1 false rfl h21 <|
    @unit v (37578,3104) (0,48) 4 false rfl h6 <|
    @unit v (37594,3104) (0,3328) 8 false rfl h14 <|
    @unit v (37850,3104) (0,1028) 2 false rfl h26 <|
    @done v (37854,3104) (37854,0) rfl h101
  have h152 : holds v (13906,0) :=
    @unit v (13906,0) (0,8) 3 false rfl h149 <|
    @unit v (13914,0) (0,128) 7 false rfl h150 <|
    @unit v (14042,0) (14046,0) 2 true rfl h74 <|
    @unit v (14042,4) (14043,0) 0 true rfl h69 <|
    @done v (14042,5) (0,5) rfl h1
  have h153 : holds v (4160,32) :=
    @unit v (4160,32) (0,48) 4 false rfl h6 <|
    @unit v (4176,32) (0,34) 1 false rfl h21 <|
    @unit v (4178,32) (0,544) 9 false rfl h33 <|
    @unit v (4690,32) (0,8224) 13 false rfl h37 <|
    @unit v (12882,32) (4160,1056) 10 false rfl h151 <|
    @done v (13906,32) (13906,0) rfl h152
  have h154 : holds v (5746,0) :=
    @unit v (5746,0) (0,8) 3 false rfl h149 <|
    @unit v (5754,0) (0,32768) 15 false rfl h123 <|
    @unit v (38522,0) (38526,0) 2 true rfl h73 <|
    @unit v (38522,4) (38523,0) 0 true rfl h44 <|
    @done v (38522,5) (0,5) rfl h1
  have h155 : holds v (4722,0) :=
    @unit v (4722,0) (0,8) 3 false rfl h149 <|
    @unit v (4730,0) (0,32768) 15 false rfl h123 <|
    @unit v (37498,0) (2048,0) 11 true rfl h148 <|
    @unit v (37498,2048) (5746,0) 10 true rfl h154 <|
    @unit v (37498,3072) (0,3328) 8 false rfl h14 <|
    @unit v (37754,3072) (0,1028) 2 false rfl h26 <|
    @done v (37758,3072) (37758,0) rfl h70
  have h156 : holds v (4706,0) :=
    @unit v (4706,0) (0,8) 3 false rfl h149 <|
    @unit v (4714,0) (0,128) 7 false rfl h150 <|
    @unit v (4842,0) (0,32768) 15 false rfl h123 <|
    @unit v (37610,0) (4722,0) 4 true rfl h155 <|
    @unit v (37610,16) (0,17) 0 false rfl h20 <|
    @unit v (37611,16) (0,272) 8 false rfl h32 <|
    @unit v (37867,16) (38635,0) 10 true rfl h76 <|
    @unit v (37867,1040) (50155,0) 14 true rfl h78 <|
    @done v (37867,17424) (0,17408) rfl h42
  have h157 : holds v (5474,0) :=
    @unit v (5474,0) (0,8) 3 false rfl h149 <|
    @unit v (5482,0) (0,128) 7 false rfl h150 <|
    @unit v (5610,0) (0,32768) 15 false rfl h123 <|
    @unit v (38378,0) (38382,0) 2 true rfl h95 <|
    @unit v (38378,4) (38379,0) 0 true rfl h55 <|
    @done v (38378,5) (0,5) rfl h1
  have h158 : holds v (4194,0) :=
    @unit v (4194,0) (2048,0) 11 true rfl h148 <|
    @unit v (4194,2048) (4706,0) 9 true rfl h156 <|
    @unit v (4194,2560) (0,2816) 8 false rfl h13 <|
    @unit v (4450,2560) (0,3584) 10 false rfl h15 <|
    @done v (5474,2560) (5474,0) rfl h157
  have h159 : holds v (12901,0) :=
    @unit v (12901,0) (2048,0) 11 true rfl h148 <|
    @unit v (12901,2048) (0,8) 3 false rfl h149 <|
    @unit v (12909,2048) (0,128) 7 false rfl h150 <|
    @unit v (13037,2048) (0,32768) 15 false rfl h123 <|
    @unit v (45805,2048) (13293,0) 8 true rfl h46 <|
    @unit v (45805,2304) (38637,0) 10 true rfl h89 <|
    @done v (45805,3328) (0,3328) rfl h14
  have h160 : holds v (4192,0) :=
    @unit v (4192,0) (4194,0) 1 true rfl h158 <|
    @unit v (4192,2) (0,3) 0 false rfl h0 <|
    @unit v (4193,2) (0,6) 2 false rfl h3 <|
    @unit v (4197,2) (0,514) 9 false rfl h25 <|
    @unit v (4709,2) (0,8194) 13 false rfl h29 <|
    @done v (12901,2) (12901,0) rfl h159
  have h161 : holds v (4160,0) :=
    @unit v (4160,0) (4160,32) 5 false rfl h153 <|
    @done v (4192,0) (4192,0) rfl h160
  have h162 : holds v (5684,0) :=
    @unit v (5684,0) (0,8) 3 false rfl h149 <|
    @unit v (5692,0) (0,128) 7 false rfl h150 <|
    @unit v (5820,0) (0,32768) 15 false rfl h123 <|
    @unit v (38588,0) (38589,0) 0 true rfl h59 <|
    @unit v (38588,1) (38590,0) 1 true rfl h80 <|
    @done v (38588,3) (0,3) rfl h0
  have h163 : holds v (4096,0) :=
    @unit v (4096,0) (2048,0) 11 true rfl h148 <|
    @unit v (4096,2048) (0,128) 7 false rfl h150 <|
    @unit v (4224,2048) (0,8) 3 false rfl h149 <|
    @unit v (4232,2048) (4160,0) 6 true rfl h161 <|
    @unit v (4232,2112) (0,80) 4 false rfl h7 <|
    @unit v (4248,2112) (0,96) 5 false rfl h9 <|
    @unit v (4280,2112) (0,68) 2 false rfl h22 <|
    @unit v (4284,2112) (0,1088) 10 false rfl h34 <|
    @unit v (5308,2112) (0,16448) 14 false rfl h38 <|
    @unit v (21692,2112) (5684,0) 9 true rfl h162 <|
    @unit v (21692,2624) (0,2816) 8 false rfl h13 <|
    @unit v (21948,2624) (0,514) 1 false rfl h25 <|
    @done v (21950,2624) (21950,0) rfl h86
  have h164 : holds v (0,1) :=
    @unit v (0,1) (4096,0) 12 true rfl h163 <|
    @done v (0,4097) (0,4097) rfl h28
  have h165 : holds v (0,16) :=
    @unit v (0,16) (4096,0) 12 true rfl h163 <|
    @done v (0,4112) (0,4112) rfl h36
  have h166 : holds v (0,256) :=
    @unit v (0,256) (4096,0) 12 true rfl h163 <|
    @done v (0,4352) (0,4352) rfl h40
  have h167 : holds v (0,64) :=
    @unit v (0,64) (0,256) 8 false rfl h166 <|
    @unit v (256,64) (0,1) 0 false rfl h164 <|
    @unit v (257,64) (0,16) 4 false rfl h165 <|
    @unit v (273,64) (0,128) 7 false rfl h150 <|
    @unit v (401,64) (0,8) 3 false rfl h149 <|
    @done v (409,64) (409,64) rfl h132
  have h168 : holds v (32,512) :=
    @unit v (32,512) (2048,0) 11 true rfl h148 <|
    @unit v (32,2560) (0,32768) 15 false rfl h123 <|
    @unit v (32800,2560) (0,256) 8 false rfl h166 <|
    @unit v (33056,2560) (0,128) 7 false rfl h150 <|
    @unit v (33184,2560) (0,64) 6 false rfl h167 <|
    @unit v (33248,2560) (0,8) 3 false rfl h149 <|
    @unit v (33256,2560) (0,1) 0 false rfl h164 <|
    @unit v (33257,2560) (0,514) 1 false rfl h25 <|
    @unit v (33259,2560) (0,8704) 13 false rfl h41 <|
    @unit v (41451,2560) (0,3584) 10 false rfl h15 <|
    @done v (42475,2560) (42475,0) rfl h75
  have h169 : holds v (546,0) :=
    @unit v (546,0) (0,1) 0 false rfl h164 <|
    @unit v (547,0) (0,256) 8 false rfl h166 <|
    @unit v (803,0) (0,16) 4 false rfl h165 <|
    @unit v (819,0) (0,64) 6 false rfl h167 <|
    @unit v (883,0) (0,128) 7 false rfl h150 <|
    @unit v (1011,0) (0,32768) 15 false rfl h123 <|
    @unit v (33779,0) (4096,0) 12 true rfl h163 <|
    @unit v (33779,4096) (0,8) 3 false rfl h149 <|
    @unit v (33787,4096) (50155,0) 14 true rfl h78 <|
    @unit v (33787,20480) (0,16388) 2 false rfl h30 <|
    @unit v (33791,20480) (0,28672) 13 false rfl h16 <|
    @done v (41983,20480) (41943,0) rfl h68
  have h170 : holds v (544,0) :=
    @unit v (544,0) (0,1) 0 false rfl h164 <|
    @unit v (545,0) (0,256) 8 false rfl h166 <|
    @unit v (801,0) (0,8) 3 false rfl h149 <|
    @unit v (809,0) (0,16) 4 false rfl h165 <|
    @unit v (825,0) (0,64) 6 false rfl h167 <|
    @unit v (889,0) (0,128) 7 false rfl h150 <|
    @unit v (1017,0) (0,32768) 15 false rfl h123 <|
    @unit v (33785,0) (546,0) 1 true rfl h169 <|
    @unit v (33785,2) (0,6) 2 false rfl h3 <|
    @unit v (33789,2) (0,8194) 13 false rfl h29 <|
    @done v (41981,2) (41949,0) rfl h60
  have h171 : holds v (32,0) :=
    @unit v (32,0) (32,512) 9 false rfl h168 <|
    @done v (544,0) (544,0) rfl h170
  have h172 : holds v (0,2) :=
    @unit v (0,2) (32,0) 5 true rfl h171 <|
    @done v (0,34) (0,34) rfl h21
  have h173 : holds v (0,512) :=
    @unit v (0,512) (32,0) 5 true rfl h171 <|
    @done v (0,544) (0,544) rfl h33
  have h174 : holds v (0,8192) :=
    @unit v (0,8192) (32,0) 5 true rfl h171 <|
    @done v (0,8224) (0,8224) rfl h37
  have h175 : holds v (16384,0) :=
    @unit v (16384,0) (0,2) 1 false rfl h172 <|
    @unit v (16386,0) (0,1) 0 false rfl h164 <|
    @unit v (16387,0) (0,512) 9 false rfl h173 <|
    @unit v (16899,0) (0,8) 3 false rfl h149 <|
    @unit v (16907,0) (0,16) 4 false rfl h165 <|
    @unit v (16923,0) (0,64) 6 false rfl h167 <|
    @unit v (16987,0) (0,128) 7 false rfl h150 <|
    @unit v (17115,0) (0,256) 8 false rfl h166 <|
    @unit v (17371,0) (0,32768) 15 false rfl h123 <|
    @done v (50139,0) (50139,0) rfl h54
  have h176 : holds v (1024,0) :=
    @unit v (1024,0) (0,8192) 13 false rfl h174 <|
    @unit v (9216,0) (0,64) 6 false rfl h167 <|
    @unit v (9280,0) (0,2) 1 false rfl h172 <|
    @unit v (9282,0) (0,8) 3 false rfl h149 <|
    @unit v (9290,0) (0,16) 4 false rfl h165 <|
    @unit v (9306,0) (0,1) 0 false rfl h164 <|
    @unit v (9307,0) (0,128) 7 false rfl h150 <|
    @unit v (9435,0) (0,256) 8 false rfl h166 <|
    @unit v (9691,0) (0,32768) 15 false rfl h123 <|
    @done v (42459,0) (42459,0) rfl h50
  have h177 : holds v (0,0) :=
    @unit v (0,0) (1024,0) 10 true rfl h176 <|
    @unit v (0,1024) (16384,0) 14 true rfl h175 <|
    @done v (0,17408) (0,17408) rfl h42
  exact empty h177
end EFL13M33Three.FiveRup.P35
