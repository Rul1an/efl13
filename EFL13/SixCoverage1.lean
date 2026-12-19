module
public import EFL13.SixModelData
public import EFL13.FiveTable
@[expose] public section

namespace EFL66

private def prefix_9 : List (Point × Mask) := [
  (0,24), (1,4), (2,3), (3,18), (4,0), (5,5), (6,16), (7,0), (8,0), (9,6), (10,0), (11,8), (12,9)
]

private theorem prefix_eq_9 : baseCells EFL68.base[9].lines = prefix_9 := by decide +kernel

private def choices_9 : List Choice := [
  (73,608), (28,0), (159,8), (116,121), (33,0), (116,0), (72,608), (68,332), (68,698), (31,366),
  (22,366), (46,608), (18,121), (17,0), (18,0), (31,487), (19,0), (22,487), (105,286), (146,8),
  (105,291), (26,111), (165,30), (43,0), (38,0), (57,0), (107,225), (88,199), (94,181), (95,181),
  (20,121), (95,30), (21,0), (38,121), (16,0), (94,30), (20,0), (43,121), (88,42), (165,181),
  (22,106), (22,111), (107,94),
]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem checked_9 : extensionsFrom EFL68.base[9].lines prefix_9 = choices_9.map codeChoice := by
  decide +kernel

theorem covered_9 (T : Line) (size : T.card = 3)
    (ok : ∀ j, (T ∩ (EFL68.base[9] : EFL68.Model).lines j).card ≤ 1) :
    ∃ r : Choice, observed (append (EFL68.base[9] : EFL68.Model).lines T) = observed (choose r) := by
  have h := observed_mem_extensions size ok
  rw [extensions,prefix_eq_9,checked_9] at h
  obtain ⟨r,_,e⟩ := List.mem_map.mp h
  exact ⟨r,e.symm.trans (codeChoice_eq r)⟩


private def prefix_10 : List (Point × Mask) := [
  (0,28), (1,8), (2,18), (3,0), (4,16), (5,6), (6,0), (7,9), (8,3), (9,5), (10,0), (11,0), (12,0)
]

private theorem prefix_eq_10 : baseCells EFL68.base[10].lines = prefix_10 := by decide +kernel

private def choices_10 : List Choice := [
  (34,0), (160,8), (41,366), (156,390), (26,0), (103,30), (25,0), (150,396), (107,121), (104,30),
  (151,396), (104,181), (48,6), (60,600), (179,361), (107,0), (25,121), (41,487), (150,547), (103,181),
  (106,0), (179,480), (48,127), (149,8), (106,121), (24,0), (156,541),
]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem checked_10 : extensionsFrom EFL68.base[10].lines prefix_10 = choices_10.map codeChoice := by
  decide +kernel

theorem covered_10 (T : Line) (size : T.card = 3)
    (ok : ∀ j, (T ∩ (EFL68.base[10] : EFL68.Model).lines j).card ≤ 1) :
    ∃ r : Choice, observed (append (EFL68.base[10] : EFL68.Model).lines T) = observed (choose r) := by
  have h := observed_mem_extensions size ok
  rw [extensions,prefix_eq_10,checked_10] at h
  obtain ⟨r,_,e⟩ := List.mem_map.mp h
  exact ⟨r,e.symm.trans (codeChoice_eq r)⟩


private def prefix_11 : List (Point × Mask) := [
  (0,2), (1,4), (2,5), (3,6), (4,16), (5,16), (6,3), (7,0), (8,0), (9,8), (10,9), (11,24), (12,0)
]

private theorem prefix_eq_11 : baseCells EFL68.base[11].lines = prefix_11 := by decide +kernel

private def choices_11 : List Choice := [
  (7,607), (8,607), (5,607), (11,607), (9,607), (72,691), (74,601), (69,691), (75,691), (30,360),
  (21,360), (40,241), (29,360), (20,360), (47,601), (33,360), (72,698), (30,366), (21,366), (40,248),
  (74,608), (69,698), (75,698), (29,366), (20,366), (47,608), (33,366), (163,162), (40,447), (164,30),
  (115,225), (182,361), (118,42), (38,447), (194,538), (117,42), (101,402), (201,600), (128,360), (163,132),
  (40,87), (42,0), (37,0), (55,120), (164,36), (115,585), (182,368), (36,0), (56,0), (51,0),
  (35,0),
]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem checked_11 : extensionsFrom EFL68.base[11].lines prefix_11 = choices_11.map codeChoice := by
  decide +kernel

theorem covered_11 (T : Line) (size : T.card = 3)
    (ok : ∀ j, (T ∩ (EFL68.base[11] : EFL68.Model).lines j).card ≤ 1) :
    ∃ r : Choice, observed (append (EFL68.base[11] : EFL68.Model).lines T) = observed (choose r) := by
  have h := observed_mem_extensions size ok
  rw [extensions,prefix_eq_11,checked_11] at h
  obtain ⟨r,_,e⟩ := List.mem_map.mp h
  exact ⟨r,e.symm.trans (codeChoice_eq r)⟩


private def prefix_12 : List (Point × Mask) := [
  (0,4), (1,8), (2,0), (3,0), (4,5), (5,3), (6,9), (7,0), (8,6), (9,0), (10,16), (11,26), (12,16)
]

private theorem prefix_eq_12 : baseCells EFL68.base[12].lines = prefix_12 := by decide +kernel

private def choices_12 : List Choice := [
  (23,366), (70,698), (22,608), (32,366), (75,608), (48,608), (31,608), (34,366), (73,698), (41,248),
  (39,360), (149,390), (155,396), (106,402), (40,360), (150,642), (154,612), (107,402), (175,30), (177,368),
  (59,360), (44,0), (125,360), (47,0), (52,0), (176,30), (183,361), (178,368), (202,600), (57,240),
  (126,360), (196,240),
]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem checked_12 : extensionsFrom EFL68.base[12].lines prefix_12 = choices_12.map codeChoice := by
  decide +kernel

theorem covered_12 (T : Line) (size : T.card = 3)
    (ok : ∀ j, (T ∩ (EFL68.base[12] : EFL68.Model).lines j).card ≤ 1) :
    ∃ r : Choice, observed (append (EFL68.base[12] : EFL68.Model).lines T) = observed (choose r) := by
  have h := observed_mem_extensions size ok
  rw [extensions,prefix_eq_12,checked_12] at h
  obtain ⟨r,_,e⟩ := List.mem_map.mp h
  exact ⟨r,e.symm.trans (codeChoice_eq r)⟩


private def prefix_13 : List (Point × Mask) := [
  (0,1), (1,2), (2,8), (3,6), (4,4), (5,3), (6,0), (7,24), (8,0), (9,16), (10,5), (11,16), (12,8)
]

private theorem prefix_eq_13 : baseCells EFL68.base[13].lines = prefix_13 := by decide +kernel

private def choices_13 : List Choice := [
  (8,690), (2,600), (12,600), (13,690), (8,330), (74,714), (8,696), (42,600), (37,600), (76,600),
  (77,714), (74,354), (12,606), (13,696), (8,336), (51,600), (49,600), (42,240), (8,697), (42,601),
  (37,601), (74,715), (12,607), (13,697), (8,337), (51,601), (49,601), (42,241), (76,601), (77,715),
  (74,355), (197,600), (55,677), (74,626), (42,608), (37,608), (197,608), (55,557), (53,0), (54,0),
  (197,601), (55,437), (206,600), (203,600), (197,240), (76,608), (77,626), (74,266), (51,608), (49,608),
  (42,248), (206,608), (203,608), (197,248), (61,0), (206,601), (53,120), (203,601), (197,241),
]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem checked_13 : extensionsFrom EFL68.base[13].lines prefix_13 = choices_13.map codeChoice := by
  decide +kernel

theorem covered_13 (T : Line) (size : T.card = 3)
    (ok : ∀ j, (T ∩ (EFL68.base[13] : EFL68.Model).lines j).card ≤ 1) :
    ∃ r : Choice, observed (append (EFL68.base[13] : EFL68.Model).lines T) = observed (choose r) := by
  have h := observed_mem_extensions size ok
  rw [extensions,prefix_eq_13,checked_13] at h
  obtain ⟨r,_,e⟩ := List.mem_map.mp h
  exact ⟨r,e.symm.trans (codeChoice_eq r)⟩


private def prefix_14 : List (Point × Mask) := [
  (0,2), (1,4), (2,25), (3,0), (4,0), (5,16), (6,8), (7,3), (8,16), (9,0), (10,6), (11,8), (12,5)
]

private theorem prefix_eq_14 : baseCells EFL68.base[14].lines = prefix_14 := by decide +kernel

private def choices_14 : List Choice := [
  (14,607), (13,607), (9,337), (9,697), (52,601), (50,601), (43,241), (43,601), (77,601), (38,601),
  (75,355), (75,715), (52,608), (50,608), (43,248), (43,608), (77,608), (38,608), (75,266), (75,626),
  (62,0), (207,600), (56,480), (56,360), (205,608), (58,0), (204,600), (205,601), (55,600), (199,248),
  (198,240), (199,241), (199,608), (198,600), (199,601), (194,608), (193,600), (194,601),
]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem checked_14 : extensionsFrom EFL68.base[14].lines prefix_14 = choices_14.map codeChoice := by
  decide +kernel

theorem covered_14 (T : Line) (size : T.card = 3)
    (ok : ∀ j, (T ∩ (EFL68.base[14] : EFL68.Model).lines j).card ≤ 1) :
    ∃ r : Choice, observed (append (EFL68.base[14] : EFL68.Model).lines T) = observed (choose r) := by
  have h := observed_mem_extensions size ok
  rw [extensions,prefix_eq_14,checked_14] at h
  obtain ⟨r,_,e⟩ := List.mem_map.mp h
  exact ⟨r,e.symm.trans (codeChoice_eq r)⟩


private def prefix_15 : List (Point × Mask) := [
  (0,2), (1,4), (2,4), (3,8), (4,8), (5,16), (6,16), (7,0), (8,5), (9,3), (10,9), (11,2), (12,16)
]

private theorem prefix_eq_15 : baseCells EFL68.base[15].lines = prefix_15 := by decide +kernel

private def choices_15 : List Choice := [
  (79,360), (98,360), (78,360), (134,691), (98,390), (78,390), (134,451), (121,360), (157,91), (157,331),
  (170,451), (170,691), (98,396), (78,396), (134,458), (121,366), (157,98), (157,338), (170,458), (170,698),
  (121,402), (157,105), (157,345), (170,465), (170,705), (209,270), (209,276), (209,240),
]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem checked_15 : extensionsFrom EFL68.base[15].lines prefix_15 = choices_15.map codeChoice := by
  decide +kernel

theorem covered_15 (T : Line) (size : T.card = 3)
    (ok : ∀ j, (T ∩ (EFL68.base[15] : EFL68.Model).lines j).card ≤ 1) :
    ∃ r : Choice, observed (append (EFL68.base[15] : EFL68.Model).lines T) = observed (choose r) := by
  have h := observed_mem_extensions size ok
  rw [extensions,prefix_eq_15,checked_15] at h
  obtain ⟨r,_,e⟩ := List.mem_map.mp h
  exact ⟨r,e.symm.trans (codeChoice_eq r)⟩


private def prefix_16 : List (Point × Mask) := [
  (0,2), (1,4), (2,5), (3,14), (4,8), (5,16), (6,3), (7,16), (8,0), (9,16), (10,9), (11,0), (12,0)
]

private theorem prefix_eq_16 : baseCells EFL68.base[16].lines = prefix_16 := by decide +kernel

private def choices_16 : List Choice := [
  (66,360), (69,360), (65,360), (135,600), (135,630), (158,91), (171,630), (69,390), (65,390), (74,360),
  (158,331), (171,600), (64,360), (69,396), (135,636), (65,396), (158,98), (74,366), (158,338), (171,636),
  (171,606), (64,366), (158,105), (171,642), (201,390), (200,390), (130,360), (129,360), (158,345), (74,402),
  (171,612), (64,402), (201,396), (201,360), (76,0), (200,396), (200,360), (63,0),
]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem checked_16 : extensionsFrom EFL68.base[16].lines prefix_16 = choices_16.map codeChoice := by
  decide +kernel

theorem covered_16 (T : Line) (size : T.card = 3)
    (ok : ∀ j, (T ∩ (EFL68.base[16] : EFL68.Model).lines j).card ≤ 1) :
    ∃ r : Choice, observed (append (EFL68.base[16] : EFL68.Model).lines T) = observed (choose r) := by
  have h := observed_mem_extensions size ok
  rw [extensions,prefix_eq_16,checked_16] at h
  obtain ⟨r,_,e⟩ := List.mem_map.mp h
  exact ⟨r,e.symm.trans (codeChoice_eq r)⟩


private def prefix_17 : List (Point × Mask) := [
  (0,4), (1,8), (2,0), (3,9), (4,18), (5,14), (6,3), (7,0), (8,0), (9,5), (10,16), (11,16), (12,0)
]

private theorem prefix_eq_17 : baseCells EFL68.base[17].lines = prefix_17 := by decide +kernel

private def choices_17 : List Choice := [
  (67,396), (70,396), (136,636), (68,396), (158,246), (75,366), (174,636), (71,0), (72,0), (172,606),
  (147,246), (154,311), (75,402), (174,612), (71,30), (158,282), (72,30), (172,642), (154,677), (147,282),
  (202,360), (181,120), (165,541), (77,0), (202,390), (119,0), (120,0), (195,36), (194,574), (64,0),
  (181,150), (74,0), (165,421),
]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem checked_17 : extensionsFrom EFL68.base[17].lines prefix_17 = choices_17.map codeChoice := by
  decide +kernel

theorem covered_17 (T : Line) (size : T.card = 3)
    (ok : ∀ j, (T ∩ (EFL68.base[17] : EFL68.Model).lines j).card ≤ 1) :
    ∃ r : Choice, observed (append (EFL68.base[17] : EFL68.Model).lines T) = observed (choose r) := by
  have h := observed_mem_extensions size ok
  rw [extensions,prefix_eq_17,checked_17] at h
  obtain ⟨r,_,e⟩ := List.mem_map.mp h
  exact ⟨r,e.symm.trans (codeChoice_eq r)⟩


end EFL66
