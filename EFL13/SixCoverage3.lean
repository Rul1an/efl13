module
public import EFL13.SixModelData
public import EFL13.FiveTable
@[expose] public section

namespace EFL66

private def prefix_27 : List (Point × Mask) := [
  (0,1), (1,2), (2,4), (3,5), (4,12), (5,0), (6,16), (7,0), (8,3), (9,16), (10,8), (11,10), (12,16)
]

private theorem prefix_eq_27 : baseCells EFL68.base[27].lines = prefix_27 := by decide +kernel

private def choices_27 : List Choice := [
  (4,714), (24,690), (16,690), (17,690), (4,475), (16,696), (17,696), (4,386), (24,696), (100,600),
  (102,690), (92,600), (78,600), (79,600), (100,606), (80,714), (102,696), (79,631), (80,475), (4,717),
  (100,643), (102,463), (24,463), (100,631), (102,451), (92,631), (78,631), (16,463), (17,463), (92,638),
  (78,638), (100,614), (16,704), (100,638), (102,704), (17,704), (102,458), (24,704), (185,403), (184,403),
  (100,603), (223,360), (102,693), (228,360), (185,360), (184,360), (223,366), (228,366), (142,0), (185,374),
  (92,603), (185,366), (184,374), (78,603), (184,366), (100,609), (102,699),
]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem checked_27 : extensionsFrom EFL68.base[27].lines prefix_27 = choices_27.map codeChoice := by
  decide +kernel

theorem covered_27 (T : Line) (size : T.card = 3)
    (ok : ∀ j, (T ∩ (EFL68.base[27] : EFL68.Model).lines j).card ≤ 1) :
    ∃ r : Choice, observed (append (EFL68.base[27] : EFL68.Model).lines T) = observed (choose r) := by
  have h := observed_mem_extensions size ok
  rw [extensions,prefix_eq_27,checked_27] at h
  obtain ⟨r,_,e⟩ := List.mem_map.mp h
  exact ⟨r,e.symm.trans (codeChoice_eq r)⟩


private def prefix_28 : List (Point × Mask) := [
  (0,1), (1,8), (2,3), (3,22), (4,5), (5,12), (6,0), (7,16), (8,0), (9,10), (10,0), (11,0), (12,16)
]

private theorem prefix_eq_28 : baseCells EFL68.base[28].lines = prefix_28 := by decide +kernel

private def choices_28 : List Choice := [
  (85,600), (84,600), (83,714), (96,600), (106,600), (103,690), (90,600), (89,600), (106,606), (103,696),
  (106,609), (103,699), (96,603), (106,603), (103,693), (90,603), (89,603), (224,366), (227,366), (178,9),
  (177,9), (144,0), (178,3), (177,3), (224,360), (227,360), (178,0), (177,0), (139,0), (178,6),
  (177,6), (134,0),
]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem checked_28 : extensionsFrom EFL68.base[28].lines prefix_28 = choices_28.map codeChoice := by
  decide +kernel

theorem covered_28 (T : Line) (size : T.card = 3)
    (ok : ∀ j, (T ∩ (EFL68.base[28] : EFL68.Model).lines j).card ≤ 1) :
    ∃ r : Choice, observed (append (EFL68.base[28] : EFL68.Model).lines T) = observed (choose r) := by
  have h := observed_mem_extensions size ok
  rw [extensions,prefix_eq_28,checked_28] at h
  obtain ⟨r,_,e⟩ := List.mem_map.mp h
  exact ⟨r,e.symm.trans (codeChoice_eq r)⟩


private def prefix_29 : List (Point × Mask) := [
  (0,25), (1,16), (2,22), (3,0), (4,10), (5,0), (6,3), (7,0), (8,0), (9,12), (10,0), (11,0), (12,5)
]

private theorem prefix_eq_29 : baseCells EFL68.base[29].lines = prefix_29 := by decide +kernel

private def choices_29 : List Choice := [
  (141,0), (173,6), (136,0), (173,14), (173,0), (173,43), (226,360), (226,366), (141,31), (172,6),
  (225,360), (172,14), (135,0), (172,0), (172,43), (225,366),
]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem checked_29 : extensionsFrom EFL68.base[29].lines prefix_29 = choices_29.map codeChoice := by
  decide +kernel

theorem covered_29 (T : Line) (size : T.card = 3)
    (ok : ∀ j, (T ∩ (EFL68.base[29] : EFL68.Model).lines j).card ≤ 1) :
    ∃ r : Choice, observed (append (EFL68.base[29] : EFL68.Model).lines T) = observed (choose r) := by
  have h := observed_mem_extensions size ok
  rw [extensions,prefix_eq_29,checked_29] at h
  obtain ⟨r,_,e⟩ := List.mem_map.mp h
  exact ⟨r,e.symm.trans (codeChoice_eq r)⟩


private def prefix_30 : List (Point × Mask) := [
  (0,2), (1,4), (2,16), (3,16), (4,1), (5,5), (6,0), (7,0), (8,8), (9,20), (10,8), (11,3), (12,10)
]

private theorem prefix_eq_30 : baseCells EFL68.base[30].lines = prefix_30 := by decide +kernel

private def choices_30 : List Choice := [
  (20,551), (6,714), (98,451), (20,395), (17,354), (115,115), (112,451), (30,295), (29,690), (8,475),
  (32,690), (127,451), (47,655), (121,631), (42,463), (122,451), (43,655), (8,506), (42,350), (30,206),
  (47,566), (43,566), (29,336), (17,624), (32,336), (121,308), (112,578), (127,578), (122,578), (115,146),
  (92,336), (87,714), (94,264), (197,580), (163,77), (199,508), (161,126), (162,0), (185,260), (168,548),
  (163,53), (111,600), (92,690), (117,600), (117,246), (94,714), (125,714), (212,31), (185,643), (234,480),
  (161,0), (188,0), (212,188), (188,126), (168,391), (197,453), (234,366), (218,600), (199,477),
]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem checked_30 : extensionsFrom EFL68.base[30].lines prefix_30 = choices_30.map codeChoice := by
  decide +kernel

theorem covered_30 (T : Line) (size : T.card = 3)
    (ok : ∀ j, (T ∩ (EFL68.base[30] : EFL68.Model).lines j).card ≤ 1) :
    ∃ r : Choice, observed (append (EFL68.base[30] : EFL68.Model).lines T) = observed (choose r) := by
  have h := observed_mem_extensions size ok
  rw [extensions,prefix_eq_30,checked_30] at h
  obtain ⟨r,_,e⟩ := List.mem_map.mp h
  exact ⟨r,e.symm.trans (codeChoice_eq r)⟩


private def prefix_31 : List (Point × Mask) := [
  (0,1), (1,2), (2,0), (3,10), (4,0), (5,3), (6,16), (7,0), (8,8), (9,20), (10,5), (11,4), (12,24)
]

private theorem prefix_eq_31 : baseCells EFL68.base[31].lines = prefix_31 := by decide +kernel

private def choices_31 : List Choice := [
  (30,690), (18,599), (7,475), (31,451), (7,714), (31,690), (118,246), (112,600), (93,336), (93,690),
  (118,600), (30,336), (113,600), (95,264), (126,714), (31,578), (18,677), (7,506), (95,714), (18,389),
  (31,336), (112,631), (93,103), (30,103), (113,631), (118,283), (93,451), (118,631), (7,237), (95,295),
  (18,551), (31,103), (31,213), (18,395), (126,475), (95,475), (168,188), (118,280), (213,0), (213,160),
  (113,308), (168,160), (112,280), (145,0), (112,663), (168,31), (168,63), (112,308), (168,0), (113,280),
  (118,321), (213,63), (118,620), (213,188), (30,591), (118,616), (30,710), (118,663), (113,663), (93,710),
  (213,31), (118,308), (126,28), (31,710), (31,706), (31,100), (126,237), (95,206), (126,506), (31,591),
  (7,28),
]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem checked_31 : extensionsFrom EFL68.base[31].lines prefix_31 = choices_31.map codeChoice := by
  decide +kernel

theorem covered_31 (T : Line) (size : T.card = 3)
    (ok : ∀ j, (T ∩ (EFL68.base[31] : EFL68.Model).lines j).card ≤ 1) :
    ∃ r : Choice, observed (append (EFL68.base[31] : EFL68.Model).lines T) = observed (choose r) := by
  have h := observed_mem_extensions size ok
  rw [extensions,prefix_eq_31,checked_31] at h
  obtain ⟨r,_,e⟩ := List.mem_map.mp h
  exact ⟨r,e.symm.trans (codeChoice_eq r)⟩


private def prefix_32 : List (Point × Mask) := [
  (0,2), (1,4), (2,8), (3,0), (4,16), (5,3), (6,0), (7,0), (8,20), (9,10), (10,0), (11,5), (12,25)
]

private theorem prefix_eq_32 : baseCells EFL68.base[32].lines = prefix_32 := by decide +kernel

private def choices_32 : List Choice := [
  (22,395), (95,451), (22,551), (97,451), (40,463), (26,295), (41,463), (46,103), (105,115), (115,631),
  (116,631), (126,271), (120,631), (107,115), (105,146), (26,206), (107,146), (40,350), (126,668), (115,308),
  (116,308), (120,308), (46,710), (41,350), (153,0), (194,68), (152,0), (159,391), (178,283), (154,28),
  (154,237), (196,477), (178,620), (152,126), (159,548), (194,151), (199,68), (230,403), (148,0), (182,31),
  (182,188), (199,151), (169,0), (216,0), (230,500), (196,508),
]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem checked_32 : extensionsFrom EFL68.base[32].lines prefix_32 = choices_32.map codeChoice := by
  decide +kernel

theorem covered_32 (T : Line) (size : T.card = 3)
    (ok : ∀ j, (T ∩ (EFL68.base[32] : EFL68.Model).lines j).card ≤ 1) :
    ∃ r : Choice, observed (append (EFL68.base[32] : EFL68.Model).lines T) = observed (choose r) := by
  have h := observed_mem_extensions size ok
  rw [extensions,prefix_eq_32,checked_32] at h
  obtain ⟨r,_,e⟩ := List.mem_map.mp h
  exact ⟨r,e.symm.trans (codeChoice_eq r)⟩


private def prefix_33 : List (Point × Mask) := [
  (0,4), (1,8), (2,1), (3,0), (4,16), (5,16), (6,8), (7,3), (8,0), (9,10), (10,0), (11,22), (12,5)
]

private theorem prefix_eq_33 : baseCells EFL68.base[33].lines = prefix_33 := by decide +kernel

private def choices_33 : List Choice := [
  (23,624), (146,360), (105,137), (155,377), (39,696), (25,264), (45,336), (152,338), (195,698), (157,360),
  (177,246), (174,506), (155,338), (94,690), (88,714), (96,690), (163,643), (199,453), (164,391), (169,391),
  (186,643), (178,237), (167,93), (102,354), (114,600), (125,240), (119,600), (106,354), (228,576), (180,0),
  (199,480), (210,511), (229,366), (205,120), (170,0), (189,0), (215,31), (238,240), (224,570),
]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem checked_33 : extensionsFrom EFL68.base[33].lines prefix_33 = choices_33.map codeChoice := by
  decide +kernel

theorem covered_33 (T : Line) (size : T.card = 3)
    (ok : ∀ j, (T ∩ (EFL68.base[33] : EFL68.Model).lines j).card ≤ 1) :
    ∃ r : Choice, observed (append (EFL68.base[33] : EFL68.Model).lines T) = observed (choose r) := by
  have h := observed_mem_extensions size ok
  rw [extensions,prefix_eq_33,checked_33] at h
  obtain ⟨r,_,e⟩ := List.mem_map.mp h
  exact ⟨r,e.symm.trans (codeChoice_eq r)⟩


private def prefix_34 : List (Point × Mask) := [
  (0,4), (1,8), (2,0), (3,25), (4,0), (5,10), (6,5), (7,0), (8,16), (9,0), (10,0), (11,3), (12,22)
]

private theorem prefix_eq_34 : baseCells EFL68.base[34].lines = prefix_34 := by decide +kernel

private def choices_34 : List Choice := [
  (147,360), (104,521), (156,641), (160,360), (158,360), (179,246), (154,338), (196,698), (156,338), (173,506),
  (158,391), (179,283), (154,93), (196,453), (160,391), (156,93), (173,237), (183,0), (202,120), (202,151),
  (171,0), (174,0), (224,8), (183,31), (239,240), (196,480), (196,511), (227,8), (225,660),
]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem checked_34 : extensionsFrom EFL68.base[34].lines prefix_34 = choices_34.map codeChoice := by
  decide +kernel

theorem covered_34 (T : Line) (size : T.card = 3)
    (ok : ∀ j, (T ∩ (EFL68.base[34] : EFL68.Model).lines j).card ≤ 1) :
    ∃ r : Choice, observed (append (EFL68.base[34] : EFL68.Model).lines T) = observed (choose r) := by
  have h := observed_mem_extensions size ok
  rw [extensions,prefix_eq_34,checked_34] at h
  obtain ⟨r,_,e⟩ := List.mem_map.mp h
  exact ⟨r,e.symm.trans (codeChoice_eq r)⟩


private def prefix_35 : List (Point × Mask) := [
  (0,2), (1,4), (2,0), (3,0), (4,28), (5,1), (6,0), (7,3), (8,16), (9,5), (10,10), (11,8), (12,16)
]

private theorem prefix_eq_35 : baseCells EFL68.base[35].lines = prefix_35 := by decide +kernel

private def choices_35 : List Choice := [
  (99,451), (9,714), (88,485), (23,395), (122,631), (123,631), (33,690), (113,451), (128,451), (43,463),
  (34,690), (28,690), (9,475), (116,115), (31,295), (48,655), (166,360), (43,696), (198,698), (163,338),
  (186,698), (146,641), (31,264), (48,624), (23,389), (176,506), (149,641), (165,506), (72,521), (190,0),
  (122,600), (184,0), (231,366), (185,0), (218,391), (218,360), (166,391), (123,600), (235,366), (113,690),
  (128,690), (99,690), (232,366), (198,453), (213,271), (213,240), (163,93), (240,690), (186,453), (116,354),
  (88,539), (176,237), (230,570), (165,237),
]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem checked_35 : extensionsFrom EFL68.base[35].lines prefix_35 = choices_35.map codeChoice := by
  decide +kernel

theorem covered_35 (T : Line) (size : T.card = 3)
    (ok : ∀ j, (T ∩ (EFL68.base[35] : EFL68.Model).lines j).card ≤ 1) :
    ∃ r : Choice, observed (append (EFL68.base[35] : EFL68.Model).lines T) = observed (choose r) := by
  have h := observed_mem_extensions size ok
  rw [extensions,prefix_eq_35,checked_35] at h
  obtain ⟨r,_,e⟩ := List.mem_map.mp h
  exact ⟨r,e.symm.trans (codeChoice_eq r)⟩


end EFL66
