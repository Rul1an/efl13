module
public import EFL13.SixModelData
public import EFL13.FiveTable
@[expose] public section

namespace EFL66

private def prefix_0 : List (Point × Mask) := [
  (0,2), (1,2), (2,4), (3,5), (4,4), (5,8), (6,8), (7,8), (8,1), (9,16), (10,16), (11,16), (12,3)
]

private theorem prefix_eq_0 : baseCells EFL68.base[0].lines = prefix_0 := by decide +kernel

namespace EflAux0365
def choices_0 : List Choice := [
  (78,365), (0,714), (78,485), (170,475), (170,595), (15,714), (121,515), (15,354), (15,624), (121,521),
  (170,386), (15,264), (170,506), (209,677), (109,714), (209,317),
]

end EflAux0365
open EflAux0365 (choices_0)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem checked_0 : extensionsFrom EFL68.base[0].lines prefix_0 = choices_0.map codeChoice := by
  decide +kernel

theorem covered_0 (T : Line) (size : T.card = 3)
    (ok : ∀ j, (T ∩ (EFL68.base[0] : EFL68.Model).lines j).card ≤ 1) :
    ∃ r : Choice, observed (append (EFL68.base[0] : EFL68.Model).lines T) = observed (choose r) := by
  have h := observed_mem_extensions size ok
  rw [extensions,prefix_eq_0,checked_0] at h
  obtain ⟨r,_,e⟩ := List.mem_map.mp h
  exact ⟨r,e.symm.trans (codeChoice_eq r)⟩


private def prefix_1 : List (Point × Mask) := [
  (0,1), (1,2), (2,4), (3,8), (4,16), (5,16), (6,8), (7,5), (8,0), (9,8), (10,3), (11,16), (12,6)
]

private theorem prefix_eq_1 : baseCells EFL68.base[1].lines = prefix_1 := by decide +kernel

private def choices_1 : List Choice := [
  (1,600), (3,690), (3,330), (0,600), (3,696), (3,336), (0,606), (36,600), (35,600), (64,714),
  (35,240), (64,354), (63,600), (3,697), (3,337), (0,607), (36,601), (64,715), (35,601), (64,355),
  (35,241), (63,601), (36,608), (35,608), (64,626), (35,248), (64,266), (63,608), (192,601), (53,600),
  (192,608), (192,600), (191,601), (191,608), (191,600), (191,241), (191,248), (191,240),
]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem checked_1 : extensionsFrom EFL68.base[1].lines prefix_1 = choices_1.map codeChoice := by
  decide +kernel

theorem covered_1 (T : Line) (size : T.card = 3)
    (ok : ∀ j, (T ∩ (EFL68.base[1] : EFL68.Model).lines j).card ≤ 1) :
    ∃ r : Choice, observed (append (EFL68.base[1] : EFL68.Model).lines T) = observed (choose r) := by
  have h := observed_mem_extensions size ok
  rw [extensions,prefix_eq_1,checked_1] at h
  obtain ⟨r,_,e⟩ := List.mem_map.mp h
  exact ⟨r,e.symm.trans (codeChoice_eq r)⟩


private def prefix_2 : List (Point × Mask) := [
  (0,2), (1,4), (2,8), (3,5), (4,9), (5,6), (6,8), (7,16), (8,16), (9,16), (10,3), (11,0), (12,0)
]

private theorem prefix_eq_2 : baseCells EFL68.base[2].lines = prefix_2 := by decide +kernel

private def choices_2 : List Choice := [
  (4,607), (10,607), (6,607), (3,607), (65,691), (20,601), (16,360), (71,691), (64,601), (39,241),
  (44,601), (29,601), (15,360), (20,608), (65,698), (16,366), (39,248), (44,608), (71,698), (29,608),
  (64,608), (15,366), (152,642), (148,390), (108,402), (100,402), (152,612), (42,360), (148,396), (35,360),
  (180,361), (170,361), (195,240), (200,600), (56,240), (58,360), (127,360), (124,360), (180,368), (49,0),
  (170,368),
]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem checked_2 : extensionsFrom EFL68.base[2].lines prefix_2 = choices_2.map codeChoice := by
  decide +kernel

theorem covered_2 (T : Line) (size : T.card = 3)
    (ok : ∀ j, (T ∩ (EFL68.base[2] : EFL68.Model).lines j).card ≤ 1) :
    ∃ r : Choice, observed (append (EFL68.base[2] : EFL68.Model).lines T) = observed (choose r) := by
  have h := observed_mem_extensions size ok
  rw [extensions,prefix_eq_2,checked_2] at h
  obtain ⟨r,_,e⟩ := List.mem_map.mp h
  exact ⟨r,e.symm.trans (codeChoice_eq r)⟩


private def prefix_3 : List (Point × Mask) := [
  (0,10), (1,4), (2,9), (3,16), (4,8), (5,0), (6,16), (7,3), (8,0), (9,0), (10,6), (11,16), (12,5)
]

private theorem prefix_eq_3 : baseCells EFL68.base[3].lines = prefix_3 := by decide +kernel

private def choices_3 : List Choice := [
  (25,608), (24,366), (47,360), (174,390), (44,360), (171,390), (25,602), (24,367), (5,360), (8,360),
  (67,608), (4,360), (66,608), (65,608), (3,360), (47,361), (174,360), (44,361), (171,360), (8,390),
  (67,645), (25,645), (25,633), (139,368), (12,0), (47,390), (47,391), (65,645), (3,390), (24,402),
  (24,403), (134,368), (0,0), (44,390), (44,391),
]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem checked_3 : extensionsFrom EFL68.base[3].lines prefix_3 = choices_3.map codeChoice := by
  decide +kernel

theorem covered_3 (T : Line) (size : T.card = 3)
    (ok : ∀ j, (T ∩ (EFL68.base[3] : EFL68.Model).lines j).card ≤ 1) :
    ∃ r : Choice, observed (append (EFL68.base[3] : EFL68.Model).lines T) = observed (choose r) := by
  have h := observed_mem_extensions size ok
  rw [extensions,prefix_eq_3,checked_3] at h
  obtain ⟨r,_,e⟩ := List.mem_map.mp h
  exact ⟨r,e.symm.trans (codeChoice_eq r)⟩


private def prefix_4 : List (Point × Mask) := [
  (0,10), (1,12), (2,0), (3,16), (4,6), (5,0), (6,16), (7,9), (8,3), (9,5), (10,0), (11,16), (12,0)
]

private theorem prefix_eq_4 : baseCells EFL68.base[4].lines = prefix_4 := by decide +kernel

private def choices_4 : List Choice := [
  (11,366), (10,366), (135,390), (136,390), (11,360), (10,360), (135,396), (136,396), (11,402), (2,0),
  (11,367), (11,374), (11,403), (10,402), (135,360), (10,367), (10,374), (10,403), (1,0), (136,360),
]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem checked_4 : extensionsFrom EFL68.base[4].lines prefix_4 = choices_4.map codeChoice := by
  decide +kernel

theorem covered_4 (T : Line) (size : T.card = 3)
    (ok : ∀ j, (T ∩ (EFL68.base[4] : EFL68.Model).lines j).card ≤ 1) :
    ∃ r : Choice, observed (append (EFL68.base[4] : EFL68.Model).lines T) = observed (choose r) := by
  have h := observed_mem_extensions size ok
  rw [extensions,prefix_eq_4,checked_4] at h
  obtain ⟨r,_,e⟩ := List.mem_map.mp h
  exact ⟨r,e.symm.trans (codeChoice_eq r)⟩


private def prefix_5 : List (Point × Mask) := [
  (0,10), (1,8), (2,5), (3,0), (4,16), (5,20), (6,16), (7,9), (8,0), (9,0), (10,0), (11,3), (12,6)
]

private theorem prefix_eq_5 : baseCells EFL68.base[5].lines = prefix_5 := by decide +kernel

private def choices_5 : List Choice := [
  (158,1), (154,542), (31,128), (48,360), (32,6), (25,403), (26,403), (7,0), (9,390), (6,0),
  (69,645), (25,402), (68,645), (26,402), (70,645), (40,31), (39,31), (31,122), (8,0), (90,128),
  (40,30), (48,361), (13,0), (140,368), (32,7), (158,0), (3,0), (89,128), (39,30), (154,548),
]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem checked_5 : extensionsFrom EFL68.base[5].lines prefix_5 = choices_5.map codeChoice := by
  decide +kernel

theorem covered_5 (T : Line) (size : T.card = 3)
    (ok : ∀ j, (T ∩ (EFL68.base[5] : EFL68.Model).lines j).card ≤ 1) :
    ∃ r : Choice, observed (append (EFL68.base[5] : EFL68.Model).lines T) = observed (choose r) := by
  have h := observed_mem_extensions size ok
  rw [extensions,prefix_eq_5,checked_5] at h
  obtain ⟨r,_,e⟩ := List.mem_map.mp h
  exact ⟨r,e.symm.trans (codeChoice_eq r)⟩


private def prefix_6 : List (Point × Mask) := [
  (0,10), (1,24), (2,5), (3,0), (4,0), (5,20), (6,0), (7,9), (8,0), (9,16), (10,0), (11,3), (12,6)
]

private theorem prefix_eq_6 : baseCells EFL68.base[6].lines = prefix_6 := by decide +kernel

private def choices_6 : List Choice := [
  (147,30), (104,640), (23,6), (41,0), (22,128), (41,31), (9,0), (91,128), (41,30), (23,43),
  (22,153), (9,30), (4,0), (23,7), (5,0), (84,128), (23,42), (41,1), (91,165), (22,122),
  (147,0), (83,140), (22,165), (104,280),
]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem checked_6 : extensionsFrom EFL68.base[6].lines prefix_6 = choices_6.map codeChoice := by
  decide +kernel

theorem covered_6 (T : Line) (size : T.card = 3)
    (ok : ∀ j, (T ∩ (EFL68.base[6] : EFL68.Model).lines j).card ≤ 1) :
    ∃ r : Choice, observed (append (EFL68.base[6] : EFL68.Model).lines T) = observed (choose r) := by
  have h := observed_mem_extensions size ok
  rw [extensions,prefix_eq_6,checked_6] at h
  obtain ⟨r,_,e⟩ := List.mem_map.mp h
  exact ⟨r,e.symm.trans (codeChoice_eq r)⟩


private def prefix_7 : List (Point × Mask) := [
  (0,10), (1,16), (2,16), (3,0), (4,9), (5,0), (6,6), (7,5), (8,28), (9,0), (10,0), (11,0), (12,3)
]

private theorem prefix_eq_7 : baseCells EFL68.base[7].lines = prefix_7 := by decide +kernel

private def choices_7 : List Choice := [
  (46,360), (173,390), (45,360), (172,390), (46,361), (11,0), (46,390), (46,391), (138,36), (173,360),
  (45,361), (172,360), (45,390), (45,391), (14,0), (10,0), (137,36), (141,368),
]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem checked_7 : extensionsFrom EFL68.base[7].lines prefix_7 = choices_7.map codeChoice := by
  decide +kernel

theorem covered_7 (T : Line) (size : T.card = 3)
    (ok : ∀ j, (T ∩ (EFL68.base[7] : EFL68.Model).lines j).card ≤ 1) :
    ∃ r : Choice, observed (append (EFL68.base[7] : EFL68.Model).lines T) = observed (choose r) := by
  have h := observed_mem_extensions size ok
  rw [extensions,prefix_eq_7,checked_7] at h
  obtain ⟨r,_,e⟩ := List.mem_map.mp h
  exact ⟨r,e.symm.trans (codeChoice_eq r)⟩


private def prefix_8 : List (Point × Mask) := [
  (0,4), (1,8), (2,5), (3,16), (4,6), (5,9), (6,16), (7,0), (8,0), (9,8), (10,3), (11,18), (12,0)
]

private theorem prefix_eq_8 : baseCells EFL68.base[8].lines = prefix_8 := by decide +kernel

private def choices_8 : List Choice := [
  (18,608), (17,366), (67,698), (23,608), (23,242), (17,487), (67,332), (32,242), (45,608), (27,0),
  (71,608), (32,608), (105,559), (115,121), (155,642), (105,402), (30,0), (153,396), (102,402), (29,0),
  (152,396), (43,360), (102,559), (114,121), (181,361), (155,319), (115,0), (43,481), (29,121), (152,547),
  (181,480), (114,0), (50,121), (59,600), (157,8), (50,0), (15,0),
]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem checked_8 : extensionsFrom EFL68.base[8].lines prefix_8 = choices_8.map codeChoice := by
  decide +kernel

theorem covered_8 (T : Line) (size : T.card = 3)
    (ok : ∀ j, (T ∩ (EFL68.base[8] : EFL68.Model).lines j).card ≤ 1) :
    ∃ r : Choice, observed (append (EFL68.base[8] : EFL68.Model).lines T) = observed (choose r) := by
  have h := observed_mem_extensions size ok
  rw [extensions,prefix_eq_8,checked_8] at h
  obtain ⟨r,_,e⟩ := List.mem_map.mp h
  exact ⟨r,e.symm.trans (codeChoice_eq r)⟩


def firstChoices := choices_0

end EFL66
