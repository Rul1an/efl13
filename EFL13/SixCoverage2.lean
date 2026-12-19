module
public import EFL13.SixModelData
public import EFL13.FiveTable
@[expose] public section

namespace EFL66

private def prefix_18 : List (Point × Mask) := [
  (0,20), (1,8), (2,0), (3,0), (4,0), (5,9), (6,0), (7,16), (8,3), (9,14), (10,18), (11,5), (12,0)
]

private theorem prefix_eq_18 : baseCells EFL68.base[18].lines = prefix_18 := by decide +kernel

private def choices_18 : List Choice := [
  (73,30), (173,612), (75,0), (179,120), (196,36), (67,0), (68,0), (154,68), (73,36), (154,61),
  (104,340), (104,334), (173,642), (65,0), (140,120), (69,0), (155,140), (96,0), (75,6), (155,199),
  (91,244), (179,126), (107,250), (97,0), (107,244), (196,30),
]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem checked_18 : extensionsFrom EFL68.base[18].lines prefix_18 = choices_18.map codeChoice := by
  decide +kernel

theorem covered_18 (T : Line) (size : T.card = 3)
    (ok : ∀ j, (T ∩ (EFL68.base[18] : EFL68.Model).lines j).card ≤ 1) :
    ∃ r : Choice, observed (append (EFL68.base[18] : EFL68.Model).lines T) = observed (choose r) := by
  have h := observed_mem_extensions size ok
  rw [extensions,prefix_eq_18,checked_18] at h
  obtain ⟨r,_,e⟩ := List.mem_map.mp h
  exact ⟨r,e.symm.trans (codeChoice_eq r)⟩


private def prefix_19 : List (Point × Mask) := [
  (0,20), (1,24), (2,0), (3,3), (4,0), (5,14), (6,0), (7,18), (8,0), (9,5), (10,9), (11,0), (12,0)
]

private theorem prefix_eq_19 : baseCells EFL68.base[19].lines = prefix_19 := by decide +kernel

private def choices_19 : List Choice := [
  (156,195), (70,30), (156,181), (156,68), (70,0), (156,61), (70,40), (85,0), (66,0), (70,36),
  (70,34), (70,4), (156,75), (156,188),
]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem checked_19 : extensionsFrom EFL68.base[19].lines prefix_19 = choices_19.map codeChoice := by
  decide +kernel

theorem covered_19 (T : Line) (size : T.card = 3)
    (ok : ∀ j, (T ∩ (EFL68.base[19] : EFL68.Model).lines j).card ≤ 1) :
    ∃ r : Choice, observed (append (EFL68.base[19] : EFL68.Model).lines T) = observed (choose r) := by
  have h := observed_mem_extensions size ok
  rw [extensions,prefix_eq_19,checked_19] at h
  obtain ⟨r,_,e⟩ := List.mem_map.mp h
  exact ⟨r,e.symm.trans (codeChoice_eq r)⟩


private def prefix_20 : List (Point × Mask) := [
  (0,4), (1,4), (2,8), (3,0), (4,0), (5,9), (6,3), (7,5), (8,8), (9,18), (10,16), (11,16), (12,2)
]

private theorem prefix_eq_20 : baseCells EFL68.base[20].lines = prefix_20 := by decide +kernel

private def choices_20 : List Choice := [
  (92,396), (139,458), (99,396), (93,396), (80,360), (111,0), (164,246), (180,458), (122,366), (112,0),
  (86,360), (177,698), (146,338), (89,571), (152,311), (20,325), (111,30), (180,705), (164,282), (122,402),
  (112,30), (86,390), (152,677), (177,465), (146,105), (89,211), (20,685), (187,120), (209,36), (187,150),
  (131,0), (121,0), (109,0), (215,600), (166,319), (114,571), (192,574), (215,630), (166,679), (114,211),
  (36,589), (39,325), (39,685),
]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem checked_20 : extensionsFrom EFL68.base[20].lines prefix_20 = choices_20.map codeChoice := by
  decide +kernel

theorem covered_20 (T : Line) (size : T.card = 3)
    (ok : ∀ j, (T ∩ (EFL68.base[20] : EFL68.Model).lines j).card ≤ 1) :
    ∃ r : Choice, observed (append (EFL68.base[20] : EFL68.Model).lines T) = observed (choose r) := by
  have h := observed_mem_extensions size ok
  rw [extensions,prefix_eq_20,checked_20] at h
  obtain ⟨r,_,e⟩ := List.mem_map.mp h
  exact ⟨r,e.symm.trans (codeChoice_eq r)⟩


private def prefix_21 : List (Point × Mask) := [
  (0,2), (1,4), (2,20), (3,8), (4,8), (5,0), (6,16), (7,0), (8,5), (9,3), (10,9), (11,18), (12,0)
]

private theorem prefix_eq_21 : baseCells EFL68.base[21].lines = prefix_21 := by decide +kernel

private def choices_21 : List Choice := [
  (81,360), (80,301), (5,358), (84,571), (88,211), (101,301), (106,571), (87,0), (18,589), (90,211),
  (20,589), (86,0), (102,319), (94,301), (25,589), (23,589), (87,6), (18,350), (90,218), (88,218),
  (20,350), (86,6), (102,260), (94,308), (101,308), (25,350), (23,350), (106,578), (113,30), (178,705),
  (122,0), (210,36), (186,480), (93,0), (92,0), (163,510), (163,516), (113,36), (105,334), (105,340),
  (178,465), (98,0), (108,244), (108,250), (99,244), (166,199), (166,140), (143,120), (122,6), (78,0),
  (210,30), (186,486),
]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem checked_21 : extensionsFrom EFL68.base[21].lines prefix_21 = choices_21.map codeChoice := by
  decide +kernel

theorem covered_21 (T : Line) (size : T.card = 3)
    (ok : ∀ j, (T ∩ (EFL68.base[21] : EFL68.Model).lines j).card ≤ 1) :
    ∃ r : Choice, observed (append (EFL68.base[21] : EFL68.Model).lines T) = observed (choose r) := by
  have h := observed_mem_extensions size ok
  rw [extensions,prefix_eq_21,checked_21] at h
  obtain ⟨r,_,e⟩ := List.mem_map.mp h
  exact ⟨r,e.symm.trans (codeChoice_eq r)⟩


private def prefix_22 : List (Point × Mask) := [
  (0,24), (1,2), (2,3), (3,0), (4,20), (5,4), (6,9), (7,0), (8,18), (9,0), (10,0), (11,5), (12,8)
]

private theorem prefix_eq_22 : baseCells EFL68.base[22].lines = prefix_22 := by decide +kernel

private def choices_22 : List Choice := [
  (88,301), (83,301), (103,661), (167,68), (103,668), (88,308), (99,0), (167,61), (88,661), (81,0),
  (88,319), (80,0), (88,679), (81,30), (103,301), (83,661), (83,319), (82,0), (83,679), (167,195),
  (88,620), (99,40), (88,651), (103,315), (83,620), (167,181), (99,30), (88,675), (88,260), (80,6),
  (88,668), (81,36), (99,4), (167,188), (99,36), (79,0), (99,34), (80,42), (167,75), (88,315),
  (88,291), (103,308), (83,668), (103,675),
]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem checked_22 : extensionsFrom EFL68.base[22].lines prefix_22 = choices_22.map codeChoice := by
  decide +kernel

theorem covered_22 (T : Line) (size : T.card = 3)
    (ok : ∀ j, (T ∩ (EFL68.base[22] : EFL68.Model).lines j).card ≤ 1) :
    ∃ r : Choice, observed (append (EFL68.base[22] : EFL68.Model).lines T) = observed (choose r) := by
  have h := observed_mem_extensions size ok
  rw [extensions,prefix_eq_22,checked_22] at h
  obtain ⟨r,_,e⟩ := List.mem_map.mp h
  exact ⟨r,e.symm.trans (codeChoice_eq r)⟩


private def prefix_23 : List (Point × Mask) := [
  (0,2), (1,4), (2,0), (3,3), (4,16), (5,0), (6,28), (7,0), (8,18), (9,9), (10,5), (11,0), (12,8)
]

private theorem prefix_eq_23 : baseCells EFL68.base[23].lines = prefix_23 := by decide +kernel

private def choices_23 : List Choice := [
  (88,360), (22,325), (91,571), (83,360), (38,589), (101,0), (110,0), (116,571), (116,211), (88,390),
  (41,325), (41,685), (22,685), (91,211), (176,276), (105,0), (102,0), (116,396), (165,246), (90,396),
  (150,146), (138,276), (147,506), (68,521), (179,698), (91,396), (193,156), (198,156), (211,36), (176,252),
  (108,0), (167,541), (167,421), (105,30), (123,0), (100,0), (128,36), (186,120), (186,150), (102,30),
  (216,600), (216,630), (116,372), (165,282), (150,177), (147,537), (179,465),
]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem checked_23 : extensionsFrom EFL68.base[23].lines prefix_23 = choices_23.map codeChoice := by
  decide +kernel

theorem covered_23 (T : Line) (size : T.card = 3)
    (ok : ∀ j, (T ∩ (EFL68.base[23] : EFL68.Model).lines j).card ≤ 1) :
    ∃ r : Choice, observed (append (EFL68.base[23] : EFL68.Model).lines T) = observed (choose r) := by
  have h := observed_mem_extensions size ok
  rw [extensions,prefix_eq_23,checked_23] at h
  obtain ⟨r,_,e⟩ := List.mem_map.mp h
  exact ⟨r,e.symm.trans (codeChoice_eq r)⟩


private def prefix_24 : List (Point × Mask) := [
  (0,4), (1,8), (2,0), (3,16), (4,0), (5,5), (6,9), (7,0), (8,2), (9,16), (10,22), (11,8), (12,3)
]

private theorem prefix_eq_24 : baseCells EFL68.base[24].lines = prefix_24 := by decide +kernel

private def choices_24 : List Choice := [
  (94,396), (95,396), (84,360), (140,458), (115,366), (114,366), (175,246), (89,360), (181,458), (149,338),
  (69,485), (158,146), (137,240), (118,402), (117,402), (182,465), (94,390), (123,402), (182,705), (159,105),
  (95,390), (159,345), (140,451), (127,0), (210,270), (198,480), (115,360), (210,276), (215,390), (204,120),
  (124,0), (114,360), (132,0), (215,396), (181,451), (175,240), (217,600), (158,235), (149,331),
]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem checked_24 : extensionsFrom EFL68.base[24].lines prefix_24 = choices_24.map codeChoice := by
  decide +kernel

theorem covered_24 (T : Line) (size : T.card = 3)
    (ok : ∀ j, (T ∩ (EFL68.base[24] : EFL68.Model).lines j).card ≤ 1) :
    ∃ r : Choice, observed (append (EFL68.base[24] : EFL68.Model).lines T) = observed (choose r) := by
  have h := observed_mem_extensions size ok
  rw [extensions,prefix_eq_24,checked_24] at h
  obtain ⟨r,_,e⟩ := List.mem_map.mp h
  exact ⟨r,e.symm.trans (codeChoice_eq r)⟩


private def prefix_25 : List (Point × Mask) := [
  (0,4), (1,8), (2,16), (3,0), (4,0), (5,9), (6,0), (7,0), (8,3), (9,30), (10,2), (11,5), (12,16)
]

private theorem prefix_eq_25 : baseCells EFL68.base[25].lines = prefix_25 := by decide +kernel

private def choices_25 : List Choice := [
  (97,396), (96,396), (141,458), (85,360), (120,366), (160,338), (160,98), (97,360), (119,366), (183,698),
  (183,458), (96,360), (141,691), (120,402), (160,345), (97,390), (160,105), (119,402), (183,705), (96,390),
  (183,465), (141,451), (130,0), (211,240), (211,276), (120,360), (211,270), (160,331), (160,91), (217,360),
  (129,0), (217,396), (133,0), (119,360), (217,390), (183,691), (183,451),
]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem checked_25 : extensionsFrom EFL68.base[25].lines prefix_25 = choices_25.map codeChoice := by
  decide +kernel

theorem covered_25 (T : Line) (size : T.card = 3)
    (ok : ∀ j, (T ∩ (EFL68.base[25] : EFL68.Model).lines j).card ≤ 1) :
    ∃ r : Choice, observed (append (EFL68.base[25] : EFL68.Model).lines T) = observed (choose r) := by
  have h := observed_mem_extensions size ok
  rw [extensions,prefix_eq_25,checked_25] at h
  obtain ⟨r,_,e⟩ := List.mem_map.mp h
  exact ⟨r,e.symm.trans (codeChoice_eq r)⟩


private def prefix_26 : List (Point × Mask) := [
  (0,2), (1,4), (2,4), (3,8), (4,16), (5,16), (6,1), (7,3), (8,5), (9,8), (10,10), (11,16), (12,0)
]

private theorem prefix_eq_26 : baseCells EFL68.base[26].lines = prefix_26 := by decide +kernel

private def choices_26 : List Choice := [
  (16,655), (86,475), (3,714), (78,451), (29,295), (3,475), (44,655), (35,463), (27,690), (114,115),
  (111,451), (15,690), (124,451), (112,521), (16,624), (148,641), (145,360), (29,264), (180,506), (166,338),
  (161,606), (44,624), (35,696), (191,698), (184,606), (86,714), (180,237), (166,93), (161,643), (78,690),
  (191,453), (184,643), (114,354), (111,690), (233,366), (229,570), (212,271), (212,240), (124,690), (237,690),
]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem checked_26 : extensionsFrom EFL68.base[26].lines prefix_26 = choices_26.map codeChoice := by
  decide +kernel

theorem covered_26 (T : Line) (size : T.card = 3)
    (ok : ∀ j, (T ∩ (EFL68.base[26] : EFL68.Model).lines j).card ≤ 1) :
    ∃ r : Choice, observed (append (EFL68.base[26] : EFL68.Model).lines T) = observed (choose r) := by
  have h := observed_mem_extensions size ok
  rw [extensions,prefix_eq_26,checked_26] at h
  obtain ⟨r,_,e⟩ := List.mem_map.mp h
  exact ⟨r,e.symm.trans (codeChoice_eq r)⟩


end EFL66
