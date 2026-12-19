module
public import EFL13.SixModelData
public import EFL13.FiveTable
@[expose] public section

namespace EFL66

private def prefix_36 : List (Point × Mask) := [
  (0,2), (1,4), (2,16), (3,0), (4,14), (5,8), (6,16), (7,1), (8,3), (9,5), (10,16), (11,8), (12,0)
]

private theorem prefix_eq_36 : baseCells EFL68.base[36].lines = prefix_36 := by decide +kernel

private def choices_36 : List Choice := [
  (89,485), (134,600), (65,365), (10,714), (164,331), (115,515), (32,354), (181,595), (148,691), (44,690),
  (200,691), (170,600), (24,714), (171,475), (164,338), (115,521), (32,264), (181,506), (148,698), (44,696),
  (200,698), (170,606), (24,624), (171,386), (214,240), (197,360), (117,354), (234,576), (234,570), (203,0),
  (119,354), (101,714), (210,317), (210,677), (129,600), (219,360), (100,714), (223,456), (223,450), (191,360),
  (124,600), (237,606), (237,600),
]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem checked_36 : extensionsFrom EFL68.base[36].lines prefix_36 = choices_36.map codeChoice := by
  decide +kernel

theorem covered_36 (T : Line) (size : T.card = 3)
    (ok : ∀ j, (T ∩ (EFL68.base[36] : EFL68.Model).lines j).card ≤ 1) :
    ∃ r : Choice, observed (append (EFL68.base[36] : EFL68.Model).lines T) = observed (choose r) := by
  have h := observed_mem_extensions size ok
  rw [extensions,prefix_eq_36,checked_36] at h
  obtain ⟨r,_,e⟩ := List.mem_map.mp h
  exact ⟨r,e.symm.trans (codeChoice_eq r)⟩


private def prefix_37 : List (Point × Mask) := [
  (0,2), (1,4), (2,0), (3,24), (4,16), (5,16), (6,5), (7,0), (8,8), (9,3), (10,0), (11,14), (12,1)
]

private theorem prefix_eq_37 : baseCells EFL68.base[37].lines = prefix_37 := by decide +kernel

private def choices_37 : List Choice := [
  (139,600), (140,605), (90,485), (67,365), (11,714), (182,600), (163,595), (201,691), (180,600), (152,475),
  (47,690), (202,715), (48,690), (165,665), (40,437), (31,599), (158,275), (25,479), (182,606), (163,506),
  (180,606), (152,386), (201,698), (47,696), (202,626), (48,696), (40,557), (165,671), (31,509), (158,281),
  (25,389), (240,600), (206,0), (240,606), (128,600), (213,106), (197,0), (55,111), (213,346), (208,120),
  (118,354), (234,151), (210,687), (192,0), (234,158), (191,0), (214,0), (127,600), (210,207), (108,714),
  (130,600), (57,687), (57,207), (38,677), (120,354),
]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem checked_37 : extensionsFrom EFL68.base[37].lines prefix_37 = choices_37.map codeChoice := by
  decide +kernel

theorem covered_37 (T : Line) (size : T.card = 3)
    (ok : ∀ j, (T ∩ (EFL68.base[37] : EFL68.Model).lines j).card ≤ 1) :
    ∃ r : Choice, observed (append (EFL68.base[37] : EFL68.Model).lines T) = observed (choose r) := by
  have h := observed_mem_extensions size ok
  rw [extensions,prefix_eq_37,checked_37] at h
  obtain ⟨r,_,e⟩ := List.mem_map.mp h
  exact ⟨r,e.symm.trans (codeChoice_eq r)⟩


private def prefix_38 : List (Point × Mask) := [
  (0,4), (1,8), (2,0), (3,0), (4,0), (5,25), (6,16), (7,0), (8,3), (9,14), (10,2), (11,5), (12,16)
]

private theorem prefix_eq_38 : baseCells EFL68.base[38].lines = prefix_38 := by decide +kernel

private def choices_38 : List Choice := [
  (155,386), (107,521), (172,386), (70,365), (181,606), (183,606), (165,338), (202,698), (140,600), (141,600),
  (179,506), (91,485), (195,360), (194,677), (224,638), (155,475), (224,631), (196,317), (107,515), (196,677),
  (172,475), (200,0), (207,0), (201,0), (238,368), (217,0), (181,600), (238,361), (183,600), (230,208),
  (211,480), (165,331), (230,688), (202,691), (179,595),
]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem checked_38 : extensionsFrom EFL68.base[38].lines prefix_38 = choices_38.map codeChoice := by
  decide +kernel

theorem covered_38 (T : Line) (size : T.card = 3)
    (ok : ∀ j, (T ∩ (EFL68.base[38] : EFL68.Model).lines j).card ≤ 1) :
    ∃ r : Choice, observed (append (EFL68.base[38] : EFL68.Model).lines T) = observed (choose r) := by
  have h := observed_mem_extensions size ok
  rw [extensions,prefix_eq_38,checked_38] at h
  obtain ⟨r,_,e⟩ := List.mem_map.mp h
  exact ⟨r,e.symm.trans (codeChoice_eq r)⟩


private def prefix_39 : List (Point × Mask) := [
  (0,2), (1,2), (2,4), (3,0), (4,5), (5,8), (6,4), (7,1), (8,24), (9,16), (10,16), (11,8), (12,3)
]

private theorem prefix_eq_39 : baseCells EFL68.base[39].lines = prefix_39 := by decide +kernel

private def choices_39 : List Choice := [
  (142,600), (92,365), (12,714), (143,605), (92,485), (203,691), (161,475), (49,690), (188,691), (161,595),
  (164,275), (205,715), (164,665), (29,479), (42,437), (50,714), (29,599), (161,386), (49,696), (188,698),
  (161,506), (203,698), (29,389), (42,557), (164,281), (50,624), (29,509), (205,626), (164,671), (212,447),
  (243,690), (212,538), (121,714), (53,111), (212,87), (131,714), (121,354), (243,696), (212,178), (56,677),
  (36,677), (56,317),
]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem checked_39 : extensionsFrom EFL68.base[39].lines prefix_39 = choices_39.map codeChoice := by
  decide +kernel

theorem covered_39 (T : Line) (size : T.card = 3)
    (ok : ∀ j, (T ∩ (EFL68.base[39] : EFL68.Model).lines j).card ≤ 1) :
    ∃ r : Choice, observed (append (EFL68.base[39] : EFL68.Model).lines T) = observed (choose r) := by
  have h := observed_mem_extensions size ok
  rw [extensions,prefix_eq_39,checked_39] at h
  obtain ⟨r,_,e⟩ := List.mem_map.mp h
  exact ⟨r,e.symm.trans (codeChoice_eq r)⟩


private def prefix_40 : List (Point × Mask) := [
  (0,2), (1,4), (2,4), (3,2), (4,25), (5,16), (6,3), (7,0), (8,5), (9,8), (10,0), (11,16), (12,8)
]

private theorem prefix_eq_40 : baseCells EFL68.base[40].lines = prefix_40 := by decide +kernel

private def choices_40 : List Choice := [
  (144,691), (99,485), (143,600), (99,365), (189,691), (166,595), (177,595), (108,515), (205,691), (166,475),
  (187,600), (177,475), (189,698), (177,506), (166,506), (108,521), (205,698), (177,386), (166,386), (187,606),
  (220,0), (229,208), (195,317), (229,688), (192,677), (209,480), (195,677), (229,57), (241,606), (229,297),
  (241,600), (209,360),
]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem checked_40 : extensionsFrom EFL68.base[40].lines prefix_40 = choices_40.map codeChoice := by
  decide +kernel

theorem covered_40 (T : Line) (size : T.card = 3)
    (ok : ∀ j, (T ∩ (EFL68.base[40] : EFL68.Model).lines j).card ≤ 1) :
    ∃ r : Choice, observed (append (EFL68.base[40] : EFL68.Model).lines T) = observed (choose r) := by
  have h := observed_mem_extensions size ok
  rw [extensions,prefix_eq_40,checked_40] at h
  obtain ⟨r,_,e⟩ := List.mem_map.mp h
  exact ⟨r,e.symm.trans (codeChoice_eq r)⟩


private def prefix_41 : List (Point × Mask) := [
  (0,2), (1,4), (2,4), (3,8), (4,0), (5,16), (6,0), (7,8), (8,5), (9,3), (10,1), (11,26), (12,16)
]

private theorem prefix_eq_41 : baseCells EFL68.base[41].lines = prefix_41 := by decide +kernel

private def choices_41 : List Choice := [
  (94,365), (143,691), (94,485), (13,714), (164,475), (74,515), (175,475), (32,479), (164,595), (187,691),
  (204,691), (50,690), (175,595), (32,599), (168,698), (118,521), (182,386), (33,624), (168,338), (188,606),
  (206,698), (51,696), (190,606), (182,506), (33,264), (52,624), (197,437), (212,360), (231,450), (234,707),
  (122,714), (198,437), (201,437), (101,539), (212,480), (231,570), (234,353), (122,354), (242,600), (243,606),
  (131,600), (221,0), (244,690), (132,690),
]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem checked_41 : extensionsFrom EFL68.base[41].lines prefix_41 = choices_41.map codeChoice := by
  decide +kernel

theorem covered_41 (T : Line) (size : T.card = 3)
    (ok : ∀ j, (T ∩ (EFL68.base[41] : EFL68.Model).lines j).card ≤ 1) :
    ∃ r : Choice, observed (append (EFL68.base[41] : EFL68.Model).lines T) = observed (choose r) := by
  have h := observed_mem_extensions size ok
  rw [extensions,prefix_eq_41,checked_41] at h
  obtain ⟨r,_,e⟩ := List.mem_map.mp h
  exact ⟨r,e.symm.trans (codeChoice_eq r)⟩


private def prefix_42 : List (Point × Mask) := [
  (0,2), (1,4), (2,1), (3,0), (4,16), (5,0), (6,0), (7,3), (8,8), (9,8), (10,30), (11,16), (12,5)
]

private theorem prefix_eq_42 : baseCells EFL68.base[42].lines = prefix_42 := by decide +kernel

private def choices_42 : List Choice := [
  (14,714), (144,600), (96,485), (96,365), (52,690), (34,354), (34,714), (169,331), (189,600), (169,691),
  (207,691), (120,515), (183,595), (183,475), (52,696), (34,264), (34,624), (169,338), (189,606), (207,698),
  (169,698), (183,506), (120,521), (183,386), (123,354), (132,600), (123,714), (133,600), (110,714), (214,480),
  (235,576), (208,600), (235,570), (219,0), (244,606), (214,360), (222,0), (244,600), (235,456), (235,450),
  (211,317), (211,677),
]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem checked_42 : extensionsFrom EFL68.base[42].lines prefix_42 = choices_42.map codeChoice := by
  decide +kernel

theorem covered_42 (T : Line) (size : T.card = 3)
    (ok : ∀ j, (T ∩ (EFL68.base[42] : EFL68.Model).lines j).card ≤ 1) :
    ∃ r : Choice, observed (append (EFL68.base[42] : EFL68.Model).lines T) = observed (choose r) := by
  have h := observed_mem_extensions size ok
  rw [extensions,prefix_eq_42,checked_42] at h
  obtain ⟨r,_,e⟩ := List.mem_map.mp h
  exact ⟨r,e.symm.trans (codeChoice_eq r)⟩


private def prefix_43 : List (Point × Mask) := [
  (0,1), (1,2), (2,4), (3,2), (4,8), (5,8), (6,12), (7,16), (8,16), (9,16), (10,4), (11,1), (12,3)
]

private theorem prefix_eq_43 : baseCells EFL68.base[43].lines = prefix_43 := by decide +kernel

private def choices_43 : List Choice := [
  (35,719), (35,479), (58,719), (49,599), (35,641), (111,509), (111,539), (187,329), (35,401), (111,485),
  (111,515), (187,305), (49,521), (58,641), (187,431), (187,557), (241,593),
]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem checked_43 : extensionsFrom EFL68.base[43].lines prefix_43 = choices_43.map codeChoice := by
  decide +kernel

theorem covered_43 (T : Line) (size : T.card = 3)
    (ok : ∀ j, (T ∩ (EFL68.base[43] : EFL68.Model).lines j).card ≤ 1) :
    ∃ r : Choice, observed (append (EFL68.base[43] : EFL68.Model).lines T) = observed (choose r) := by
  have h := observed_mem_extensions size ok
  rw [extensions,prefix_eq_43,checked_43] at h
  obtain ⟨r,_,e⟩ := List.mem_map.mp h
  exact ⟨r,e.symm.trans (codeChoice_eq r)⟩


private def prefix_44 : List (Point × Mask) := [
  (0,2), (1,2), (2,21), (3,8), (4,8), (5,12), (6,0), (7,16), (8,4), (9,1), (10,16), (11,0), (12,3)
]

private theorem prefix_eq_44 : baseCells EFL68.base[44].lines = prefix_44 := by decide +kernel

private def choices_44 : List Choice := [
  (169,635), (214,691), (168,635), (113,515), (43,401), (43,479), (218,331), (186,305), (59,354), (185,595),
  (166,605), (56,690), (212,691), (102,485), (47,599), (39,719), (214,459), (236,0), (185,147), (56,704),
  (166,707), (212,459), (218,99), (47,521), (102,587), (186,557), (39,641), (59,56), (234,328), (215,354),
  (243,120), (246,306), (181,329), (238,568), (180,431), (180,329), (233,0), (234,28), (157,629), (209,704),
  (215,56), (209,690), (243,134), (71,509), (181,431),
]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem checked_44 : extensionsFrom EFL68.base[44].lines prefix_44 = choices_44.map codeChoice := by
  decide +kernel

theorem covered_44 (T : Line) (size : T.card = 3)
    (ok : ∀ j, (T ∩ (EFL68.base[44] : EFL68.Model).lines j).card ≤ 1) :
    ∃ r : Choice, observed (append (EFL68.base[44] : EFL68.Model).lines T) = observed (choose r) := by
  have h := observed_mem_extensions size ok
  rw [extensions,prefix_eq_44,checked_44] at h
  obtain ⟨r,_,e⟩ := List.mem_map.mp h
  exact ⟨r,e.symm.trans (codeChoice_eq r)⟩


end EFL66
