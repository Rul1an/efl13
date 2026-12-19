module
public import EFL13.M29Three.Parity
public import EFL13.M30Two.Fast
@[expose] public section
namespace EFLM29Three.Geometry
open Finset EFL13Geometry EFLThreeFivesM25 EFLMixedPairs EFLM30Two EFLRestColours EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 32000
def allFour : List Nat := [15, 23, 27, 29, 30, 39, 43, 45, 46, 51, 53, 54, 57, 58, 60, 71, 75, 77, 78, 83, 85, 86, 89, 90, 92, 99, 101, 102, 105, 106, 108, 113, 114, 116, 120, 135, 139, 141, 142, 147, 149, 150, 153, 154, 156, 163, 165, 166, 169, 170, 172, 177, 178, 180, 184, 195, 197, 198, 201, 202, 204, 209, 210, 212, 216, 225, 226, 228, 232, 240, 263, 267, 269, 270, 275, 277, 278, 281, 282, 284, 291, 293, 294, 297, 298, 300, 305, 306, 308, 312, 323, 325, 326, 329, 330, 332, 337, 338, 340, 344, 353, 354, 356, 360, 368, 387, 389, 390, 393, 394, 396, 401, 402, 404, 408, 417, 418, 420, 424, 432, 449, 450, 452, 456, 464, 480, 519, 523, 525, 526, 531, 533, 534, 537, 538, 540, 547, 549, 550, 553, 554, 556, 561, 562, 564, 568, 579, 581, 582, 585, 586, 588, 593, 594, 596, 600, 609, 610, 612, 616, 624, 643, 645, 646, 649, 650, 652, 657, 658, 660, 664, 673, 674, 676, 680, 688, 705, 706, 708, 712, 720, 736, 771, 773, 774, 777, 778, 780, 785, 786, 788, 792, 801, 802, 804, 808, 816, 833, 834, 836, 840, 848, 864, 897, 898, 900, 904, 912, 928, 960, 1031, 1035, 1037, 1038, 1043, 1045, 1046, 1049, 1050, 1052, 1059, 1061, 1062, 1065, 1066, 1068, 1073, 1074, 1076, 1080, 1091, 1093, 1094, 1097, 1098, 1100, 1105, 1106, 1108, 1112, 1121, 1122, 1124, 1128, 1136, 1155, 1157, 1158, 1161, 1162, 1164, 1169, 1170, 1172, 1176, 1185, 1186, 1188, 1192, 1200, 1217, 1218, 1220, 1224, 1232, 1248, 1283, 1285, 1286, 1289, 1290, 1292, 1297, 1298, 1300, 1304, 1313, 1314, 1316, 1320, 1328, 1345, 1346, 1348, 1352, 1360, 1376, 1409, 1410, 1412, 1416, 1424, 1440, 1472, 1539, 1541, 1542, 1545, 1546, 1548, 1553, 1554, 1556, 1560, 1569, 1570, 1572, 1576, 1584, 1601, 1602, 1604, 1608, 1616, 1632, 1665, 1666, 1668, 1672, 1680, 1696, 1728, 1793, 1794, 1796, 1800, 1808, 1824, 1856, 1920, 2055, 2059, 2061, 2062, 2067, 2069, 2070, 2073, 2074, 2076, 2083, 2085, 2086, 2089, 2090, 2092, 2097, 2098, 2100, 2104, 2115, 2117, 2118, 2121, 2122, 2124, 2129, 2130, 2132, 2136, 2145, 2146, 2148, 2152, 2160, 2179, 2181, 2182, 2185, 2186, 2188, 2193, 2194, 2196, 2200, 2209, 2210, 2212, 2216, 2224, 2241, 2242, 2244, 2248, 2256, 2272, 2307, 2309, 2310, 2313, 2314, 2316, 2321, 2322, 2324, 2328, 2337, 2338, 2340, 2344, 2352, 2369, 2370, 2372, 2376, 2384, 2400, 2433, 2434, 2436, 2440, 2448, 2464, 2496, 2563, 2565, 2566, 2569, 2570, 2572, 2577, 2578, 2580, 2584, 2593, 2594, 2596, 2600, 2608, 2625, 2626, 2628, 2632, 2640, 2656, 2689, 2690, 2692, 2696, 2704, 2720, 2752, 2817, 2818, 2820, 2824, 2832, 2848, 2880, 2944, 3075, 3077, 3078, 3081, 3082, 3084, 3089, 3090, 3092, 3096, 3105, 3106, 3108, 3112, 3120, 3137, 3138, 3140, 3144, 3152, 3168, 3201, 3202, 3204, 3208, 3216, 3232, 3264, 3329, 3330, 3332, 3336, 3344, 3360, 3392, 3456, 3585, 3586, 3588, 3592, 3600, 3616, 3648, 3712, 3840, 4103, 4107, 4109, 4110, 4115, 4117, 4118, 4121, 4122, 4124, 4131, 4133, 4134, 4137, 4138, 4140, 4145, 4146, 4148, 4152, 4163, 4165, 4166, 4169, 4170, 4172, 4177, 4178, 4180, 4184, 4193, 4194, 4196, 4200, 4208, 4227, 4229, 4230, 4233, 4234, 4236, 4241, 4242, 4244, 4248, 4257, 4258, 4260, 4264, 4272, 4289, 4290, 4292, 4296, 4304, 4320, 4355, 4357, 4358, 4361, 4362, 4364, 4369, 4370, 4372, 4376, 4385, 4386, 4388, 4392, 4400, 4417, 4418, 4420, 4424, 4432, 4448, 4481, 4482, 4484, 4488, 4496, 4512, 4544, 4611, 4613, 4614, 4617, 4618, 4620, 4625, 4626, 4628, 4632, 4641, 4642, 4644, 4648, 4656, 4673, 4674, 4676, 4680, 4688, 4704, 4737, 4738, 4740, 4744, 4752, 4768, 4800, 4865, 4866, 4868, 4872, 4880, 4896, 4928, 4992, 5123, 5125, 5126, 5129, 5130, 5132, 5137, 5138, 5140, 5144, 5153, 5154, 5156, 5160, 5168, 5185, 5186, 5188, 5192, 5200, 5216, 5249, 5250, 5252, 5256, 5264, 5280, 5312, 5377, 5378, 5380, 5384, 5392, 5408, 5440, 5504, 5633, 5634, 5636, 5640, 5648, 5664, 5696, 5760, 5888, 6147, 6149, 6150, 6153, 6154, 6156, 6161, 6162, 6164, 6168, 6177, 6178, 6180, 6184, 6192, 6209, 6210, 6212, 6216, 6224, 6240, 6273, 6274, 6276, 6280, 6288, 6304, 6336, 6401, 6402, 6404, 6408, 6416, 6432, 6464, 6528, 6657, 6658, 6660, 6664, 6672, 6688, 6720, 6784, 6912, 7169, 7170, 7172, 7176, 7184, 7200, 7232, 7296, 7424, 7680]
private theorem list_exact : (List.range 8192).filter (fun x => x.bitIndices.length == 4) = allFour := by decide +kernel
theorem four_mem {L : Line} (sz : L.card=4) : mask L ∈ allFour := by
  have eq : (mask L).bitIndices.toFinset = L.map Fin.valEmbedding := by
    simpa [mask] using (Finset.toFinset_bitIndices_sum_two_pow (L.map Fin.valEmbedding))
  have card := congrArg Finset.card eq
  rw [List.toFinset_card_of_nodup Nat.bitIndices_nodup,card_map,sz] at card
  rw [← list_exact]
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (mask_lt L),beq_iff_eq.mpr card⟩
theorem xor_decode (a b : Nat) : decode 13 (a ^^^ b) = xors (decode 13 a) (decode 13 b) := by
  ext i
  simp [decode,xors,Nat.testBit_xor]
  cases a.testBit i.val <;> cases b.testBit i.val <;> decide
theorem xor_encode (A B : Line) : mask (xors A B) = mask A ^^^ mask B := by
  have eq := xor_decode (mask A) (mask B)
  rw [decode_mask,decode_mask] at eq
  rw [← eq,mask_decode (Nat.xor_lt_two_pow (mask_lt A) (mask_lt B))]
def cleanMask (es : List Nat) (u : Nat) := es.all (fun e => e &&& u != e)
def quads (es : List Nat) := allFour.filter (cleanMask es)
def ends (O a b : Nat) := (O ^^^ a) ^^^ b
def small (a b : Nat) := EFLM30Two.Pivot.few (EFLM30Two.Pivot.common a b)
def admissible (flags O a b : Nat) : Bool :=
  let c := ends O a b
  decide (a < b) && decide (b < c) && flags.testBit c && small a b && small a c && small b c
def bits (ls : List Nat) := EFLM22Eleven.flags (ls.map EFLM22Eleven.bit)
theorem flag (ls : List Nat) (x : Nat) : (bits ls).testBit x = true ↔ x ∈ ls := by
  simp [bits,EFLM22Eleven.flags_test,List.mem_map,EFLM22Eleven.bit_test]
def placements (os flags : Nat) (qs : List Nat) := qs.flatMap (fun a =>
  ((qs.filter (admissible flags os a)).map (fun b => (a,b,ends os a b))))
def triple (t : Nat × Nat × Nat) := [t.1,t.2.1,t.2.2]
private theorem sort3 (s : Finset Nat) (sz : s.card = 3) :
    ∃ a b c, a < b ∧ b < c ∧ s = {a,b,c} := by
  let xs := s.sort
  have len : xs.length=3 := by simpa [xs] using sz
  have three (ls : List Nat) (h : ls.length=3) : ∃ a b c, ls=[a,b,c] := by
    cases ls with
    | nil => simp at h
    | cons a t =>
      cases t with
      | nil => simp at h
      | cons b t =>
        cases t with
        | nil => simp at h
        | cons c t =>
          cases t with
          | nil => exact ⟨a,b,c,rfl⟩
          | cons d t => simp at h
  obtain ⟨a,b,c,e⟩ := three xs len
  have h := s.sortedLT_sort.pairwise
  change xs.Pairwise (· < ·) at h
  rw [e] at h
  have ab := (List.pairwise_cons.mp h).1 b (by simp)
  have bc := (List.pairwise_cons.mp (List.pairwise_cons.mp h).2).1 c (by simp)
  refine ⟨a,b,c,ab,bc,?_⟩
  have eq : xs.toFinset = s := Finset.sort_toFinset s (· ≤ ·)
  rw [← eq,e];simp

theorem covers {Q : Family} (g : EFLLeeg15.Lineair Q) (cap : ∀ L ∈ Q, L.card ≤ 4) (q3 : count Q 4 = 3)
    {es : List Nat} (_bound : ∀ m ∈ es, m < 8192) (de : pairs Q = rawFamily es) :
    ∃ t ∈ placements (mask (oddSites (rawFamily es))) (bits (quads es)) (quads es),
      Q.filter (fun L => L.card ≠ 3) = rawFamily (es ++ triple t) := by
  let D := cuts Q
  have num : (D.image mask).card = 3 := (card_image_of_injective _ mask_injective).trans q3
  obtain ⟨a,b,c,ab,bc,eq⟩ := sort3 _ num
  have mem (n) (hn : n ∈ ({a,b,c} : Finset Nat)) :
      decode 13 n ∈ D ∧ mask (decode 13 n) = n := by
    obtain ⟨L,l,rfl⟩ := mem_image.mp (eq.symm ▸ hn)
    simp [l]
  obtain ⟨ua,ma⟩ := mem a (by simp)
  obtain ⟨ub,mb⟩ := mem b (by simp)
  obtain ⟨uc,mc⟩ := mem c (by simp)
  let A := decode 13 a
  let B := decode 13 b
  let C := decode 13 c
  have neq {x y : Nat} (hx : mask (decode 13 x) = x) (hy : mask (decode 13 y) = y) (lt : x < y) : decode 13 x ≠ decode 13 y := by
    intro e;exact lt.ne (hx.symm.trans ((congrArg mask e).trans hy))
  have nab : A≠B := neq ma mb ab
  have nac : A≠C := neq ma mc (ab.trans bc)
  have nbc : B≠C := neq mb mc bc
  have qs : D = {A,B,C} := by
    apply eq_of_superset_of_card_ge
    · simpa [insert_subset_iff] using (show A∈D ∧ B∈D ∧ C∈D from ⟨ua,ub,uc⟩)
    · change count Q 4 ≤ _;rw [q3];simp [nab,nac,nbc]
  have symm := symmetric3 g cap nab nac nbc qs
  have other : ends (mask (oddSites (rawFamily es))) a b = c := by
    rw [← de,symm,xor_encode,xor_encode,ma,mb,mc]
    unfold ends
    calc _ = ((a ^^^ a) ^^^ (b ^^^ b)) ^^^ c := by ac_rfl
         _ = c := by simp
  have valid (x : Nat) (inQ : decode 13 x ∈ D) (hx : mask (decode 13 x)=x) : x ∈ quads es := by
    have four : (decode 13 x).card=4 := (mem_filter.mp inQ).2
    apply List.mem_filter.mpr
    refine ⟨hx ▸ four_mem four,List.all_eq_true.mpr ?_⟩
    intro e he
    have ev := EFLM30Two.mem_raw.mpr (show ∃ m ∈ es, decode 13 m = decode 13 e from ⟨e,he,rfl⟩)
    rw [← de] at ev
    obtain ⟨el,two⟩ := mem_filter.mp ev
    apply bne_iff_ne.mpr
    intro clash
    have sub : decode 13 e ⊆ decode 13 x := by
      intro i hi
      have hh := congrArg (fun m : Nat => m.testBit i.val) clash
      have hit := (mem_filter.mp hi).2
      have : x.testBit i.val = true := by simpa [Nat.testBit_and,hit] using hh
      exact mem_filter.mpr ⟨mem_univ _,this⟩
    have notEq : decode 13 e ≠ decode 13 x := by intro eg;rw [eg] at two;omega
    have deg := g.linear _ el _ (mem_filter.mp inQ).1 notEq
    rw [inter_eq_left.mpr sub,two] at deg;omega
  have meets (x y) (u : decode 13 x ∈ D) (v : decode 13 y ∈ D) (n : decode 13 x ≠ decode 13 y) :
      small x y = true := by
    rw [small,EFLM30Two.Pivot.fast_valid,decide_eq_true_iff]
    exact g.linear _ (mem_filter.mp u).1 _ (mem_filter.mp v).1 n
  refine ⟨(a,b,c),List.mem_flatMap.mpr ⟨a,valid a ua ma,List.mem_map.mpr ⟨b,List.mem_filter.mpr ⟨valid b ub mb,?_⟩,by rw [other]⟩⟩,?_⟩
  · simp [admissible,other,ab,bc,(flag _ _).mpr (valid c uc mc),meets a b ua ub nab,meets a c ua uc nac,meets b c ub uc nbc]
  · have eq2 : Q.filter (fun L => L.card ≠ 3) = pairs Q ∪ D := by
      ext l;simp only [D,pairs,cuts,mem_filter,mem_union]
      constructor
      · rintro ⟨h,n⟩;have := g.size l h;have := cap l h
        rcases (by omega : l.card=2 ∨ l.card=4) with t|t
        · exact .inl ⟨h,t⟩
        · exact .inr ⟨h,t⟩
      · rintro (⟨h,t⟩|⟨h,t⟩) <;> exact ⟨h,by omega⟩
    rw [eq2,de,qs];simp [rawFamily,triple,A,B,C]
end EFLM29Three.Geometry
