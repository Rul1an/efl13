module
public import EFL13.SixModelData
public import EFL13.FiveTable
@[expose] public section

namespace EFL66

private def prefix_45 : List (Point × Mask) := [
  (0,2), (1,4), (2,0), (3,26), (4,12), (5,1), (6,3), (7,21), (8,0), (9,0), (10,8), (11,16), (12,0)
]

private theorem prefix_eq_45 : baseCells EFL68.base[45].lines = prefix_45 := by decide +kernel

private def choices_45 : List Choice := [
  (167,605), (41,719), (41,377), (103,485), (216,211), (57,690), (211,451), (210,451), (159,635), (178,665),
  (60,570), (179,665), (41,455), (46,599), (160,635), (73,515), (211,704), (159,629), (216,584), (210,704),
  (57,704), (178,431), (160,629), (41,641), (73,509), (60,584), (179,431), (46,521), (211,690), (235,0),
  (216,570), (247,570), (240,180), (230,300), (210,690), (167,659), (178,329), (240,194), (216,579), (230,314),
  (235,31), (211,699), (223,0), (210,699), (228,0), (178,197), (179,329), (239,568), (103,539), (179,197),
]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem checked_45 : extensionsFrom EFL68.base[45].lines prefix_45 = choices_45.map codeChoice := by
  decide +kernel

theorem covered_45 (T : Line) (size : T.card = 3)
    (ok : ∀ j, (T ∩ (EFL68.base[45] : EFL68.Model).lines j).card ≤ 1) :
    ∃ r : Choice, observed (append (EFL68.base[45] : EFL68.Model).lines T) = observed (choose r) := by
  have h := observed_mem_extensions size ok
  rw [extensions,prefix_eq_45,checked_45] at h
  obtain ⟨r,_,e⟩ := List.mem_map.mp h
  exact ⟨r,e.symm.trans (codeChoice_eq r)⟩


private def prefix_46 : List (Point × Mask) := [
  (0,2), (1,2), (2,16), (3,13), (4,16), (5,8), (6,16), (7,8), (8,1), (9,4), (10,4), (11,0), (12,3)
]

private theorem prefix_eq_46 : baseCells EFL68.base[46].lines = prefix_46 := by decide +kernel

private def choices_46 : List Choice := [
  (189,595), (122,515), (50,599), (122,485), (188,595), (219,691), (44,479), (100,365), (184,475), (44,719),
  (58,690), (184,715), (236,570), (114,539), (127,521), (212,677), (215,677), (114,509), (187,594), (212,311),
  (215,311), (243,593), (64,389), (170,659), (191,641), (200,641), (237,417), (170,629), (237,386),
]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem checked_46 : extensionsFrom EFL68.base[46].lines prefix_46 = choices_46.map codeChoice := by
  decide +kernel

theorem covered_46 (T : Line) (size : T.card = 3)
    (ok : ∀ j, (T ∩ (EFL68.base[46] : EFL68.Model).lines j).card ≤ 1) :
    ∃ r : Choice, observed (append (EFL68.base[46] : EFL68.Model).lines T) = observed (choose r) := by
  have h := observed_mem_extensions size ok
  rw [extensions,prefix_eq_46,checked_46] at h
  obtain ⟨r,_,e⟩ := List.mem_map.mp h
  exact ⟨r,e.symm.trans (codeChoice_eq r)⟩


private def prefix_47 : List (Point × Mask) := [
  (0,2), (1,8), (2,0), (3,0), (4,22), (5,13), (6,4), (7,16), (8,3), (9,0), (10,8), (11,1), (12,16)
]

private theorem prefix_eq_47 : baseCells EFL68.base[47].lines = prefix_47 := by decide +kernel

private def choices_47 : List Choice := [
  (186,475), (106,365), (116,425), (48,479), (215,331), (217,331), (177,245), (182,305), (59,690), (183,305),
  (75,485), (45,719), (48,575), (234,630), (235,630), (199,641), (213,677), (240,417), (182,659), (183,659),
  (126,521), (202,641), (75,389), (216,677), (116,539), (244,0), (244,121), (229,600), (234,301), (246,690),
  (237,0), (215,690), (217,690), (235,301), (199,551), (238,701), (177,629), (240,358), (186,594), (202,551),
  (106,509),
]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem checked_47 : extensionsFrom EFL68.base[47].lines prefix_47 = choices_47.map codeChoice := by
  decide +kernel

theorem covered_47 (T : Line) (size : T.card = 3)
    (ok : ∀ j, (T ∩ (EFL68.base[47] : EFL68.Model).lines j).card ≤ 1) :
    ∃ r : Choice, observed (append (EFL68.base[47] : EFL68.Model).lines T) = observed (choose r) := by
  have h := observed_mem_extensions size ok
  rw [extensions,prefix_eq_47,checked_47] at h
  obtain ⟨r,_,e⟩ := List.mem_map.mp h
  exact ⟨r,e.symm.trans (codeChoice_eq r)⟩


private def prefix_48 : List (Point × Mask) := [
  (0,1), (1,2), (2,4), (3,2), (4,8), (5,8), (6,28), (7,16), (8,16), (9,0), (10,4), (11,1), (12,3)
]

private theorem prefix_eq_48 : baseCells EFL68.base[48].lines = prefix_48 := by decide +kernel

private def choices_48 : List Choice := [
  (51,719), (51,479), (62,719), (51,599), (61,690), (117,389), (117,509), (188,629), (117,539), (188,659),
  (221,714), (188,329), (117,365), (117,485), (188,605), (117,515), (188,635), (221,715), (188,305), (76,521),
  (203,521), (204,521), (203,431), (204,431), (242,176), (203,557), (204,557), (242,147), (248,719), (242,28),
]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem checked_48 : extensionsFrom EFL68.base[48].lines prefix_48 = choices_48.map codeChoice := by
  decide +kernel

theorem covered_48 (T : Line) (size : T.card = 3)
    (ok : ∀ j, (T ∩ (EFL68.base[48] : EFL68.Model).lines j).card ≤ 1) :
    ∃ r : Choice, observed (append (EFL68.base[48] : EFL68.Model).lines T) = observed (choose r) := by
  have h := observed_mem_extensions size ok
  rw [extensions,prefix_eq_48,checked_48] at h
  obtain ⟨r,_,e⟩ := List.mem_map.mp h
  exact ⟨r,e.symm.trans (codeChoice_eq r)⟩


private def prefix_49 : List (Point × Mask) := [
  (0,2), (1,2), (2,16), (3,16), (4,29), (5,8), (6,8), (7,1), (8,0), (9,0), (10,4), (11,4), (12,3)
]

private theorem prefix_eq_49 : baseCells EFL68.base[49].lines = prefix_49 := by decide +kernel

private def choices_49 : List Choice := [
  (123,515), (52,599), (190,595), (123,485), (222,691), (52,479), (190,475), (123,365), (62,690), (52,719),
  (221,691), (190,715), (119,539), (214,677), (130,521), (217,677), (189,329), (119,509), (236,300), (214,311),
  (244,593), (217,311), (245,0), (189,659), (119,389), (236,630), (214,641), (244,467), (217,641), (220,690),
  (189,629), (236,600), (248,690), (244,701),
]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem checked_49 : extensionsFrom EFL68.base[49].lines prefix_49 = choices_49.map codeChoice := by
  decide +kernel

theorem covered_49 (T : Line) (size : T.card = 3)
    (ok : ∀ j, (T ∩ (EFL68.base[49] : EFL68.Model).lines j).card ≤ 1) :
    ∃ r : Choice, observed (append (EFL68.base[49] : EFL68.Model).lines T) = observed (choose r) := by
  have h := observed_mem_extensions size ok
  rw [extensions,prefix_eq_49,checked_49] at h
  obtain ⟨r,_,e⟩ := List.mem_map.mp h
  exact ⟨r,e.symm.trans (codeChoice_eq r)⟩


private def prefix_50 : List (Point × Mask) := [
  (0,1), (1,2), (2,4), (3,1), (4,8), (5,16), (6,16), (7,8), (8,7), (9,4), (10,8), (11,2), (12,16)
]

private theorem prefix_eq_50 : baseCells EFL68.base[50].lines = prefix_50 := by decide +kernel

private def choices_50 : List Choice := [
  (63,719), (124,479), (124,599), (124,389), (124,509), (131,539), (124,365), (124,485), (131,515), (131,521),
  (220,677),
]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem checked_50 : extensionsFrom EFL68.base[50].lines prefix_50 = choices_50.map codeChoice := by
  decide +kernel

theorem covered_50 (T : Line) (size : T.card = 3)
    (ok : ∀ j, (T ∩ (EFL68.base[50] : EFL68.Model).lines j).card ≤ 1) :
    ∃ r : Choice, observed (append (EFL68.base[50] : EFL68.Model).lines T) = observed (choose r) := by
  have h := observed_mem_extensions size ok
  rw [extensions,prefix_eq_50,checked_50] at h
  obtain ⟨r,_,e⟩ := List.mem_map.mp h
  exact ⟨r,e.symm.trans (codeChoice_eq r)⟩


private def prefix_51 : List (Point × Mask) := [
  (0,2), (1,4), (2,16), (3,4), (4,1), (5,8), (6,2), (7,25), (8,0), (9,8), (10,16), (11,0), (12,7)
]

private theorem prefix_eq_51 : baseCells EFL68.base[51].lines = prefix_51 := by decide +kernel

private def choices_51 : List Choice := [
  (128,485), (77,719), (128,365), (207,605), (206,605), (125,599), (128,437), (218,305), (125,479), (205,719),
  (218,635), (244,715), (243,715), (125,509), (128,557), (218,311), (125,389), (205,629), (218,641), (244,626),
  (243,626), (77,539), (205,449), (206,677), (207,677), (243,448), (244,448), (205,539), (241,714), (243,537),
  (244,537), (248,0), (248,72),
]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem checked_51 : extensionsFrom EFL68.base[51].lines prefix_51 = choices_51.map codeChoice := by
  decide +kernel

theorem covered_51 (T : Line) (size : T.card = 3)
    (ok : ∀ j, (T ∩ (EFL68.base[51] : EFL68.Model).lines j).card ≤ 1) :
    ∃ r : Choice, observed (append (EFL68.base[51] : EFL68.Model).lines T) = observed (choose r) := by
  have h := observed_mem_extensions size ok
  rw [extensions,prefix_eq_51,checked_51] at h
  obtain ⟨r,_,e⟩ := List.mem_map.mp h
  exact ⟨r,e.symm.trans (codeChoice_eq r)⟩


private def prefix_52 : List (Point × Mask) := [
  (0,1), (1,2), (2,4), (3,8), (4,16), (5,16), (6,4), (7,1), (8,0), (9,8), (10,15), (11,16), (12,2)
]

private theorem prefix_eq_52 : baseCells EFL68.base[52].lines = prefix_52 := by decide +kernel

private def choices_52 : List Choice := [
  (129,719), (129,479), (132,599), (219,719), (129,389), (132,509), (219,629), (132,539), (219,659), (221,329),
  (129,365), (132,485), (219,605), (132,515), (219,635), (221,305), (132,521), (219,641), (221,311), (221,677),
  (245,593),
]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem checked_52 : extensionsFrom EFL68.base[52].lines prefix_52 = choices_52.map codeChoice := by
  decide +kernel

theorem covered_52 (T : Line) (size : T.card = 3)
    (ok : ∀ j, (T ∩ (EFL68.base[52] : EFL68.Model).lines j).card ≤ 1) :
    ∃ r : Choice, observed (append (EFL68.base[52] : EFL68.Model).lines T) = observed (choose r) := by
  have h := observed_mem_extensions size ok
  rw [extensions,prefix_eq_52,checked_52] at h
  obtain ⟨r,_,e⟩ := List.mem_map.mp h
  exact ⟨r,e.symm.trans (codeChoice_eq r)⟩


private def prefix_53 : List (Point × Mask) := [
  (0,1), (1,2), (2,16), (3,16), (4,31), (5,8), (6,8), (7,4), (8,1), (9,2), (10,0), (11,0), (12,4)
]

private theorem prefix_eq_53 : baseCells EFL68.base[53].lines = prefix_53 := by decide +kernel

private def choices_53 : List Choice := [
  (133,599), (133,479), (133,719), (222,719), (133,539), (133,509), (222,329), (133,389), (222,659), (222,629),
  (245,714), (133,515), (133,485), (222,305), (133,365), (222,635), (222,605), (245,715), (133,521), (222,677),
  (222,311), (245,328), (249,0), (222,641), (245,657), (245,626),
]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem checked_53 : extensionsFrom EFL68.base[53].lines prefix_53 = choices_53.map codeChoice := by
  decide +kernel

theorem covered_53 (T : Line) (size : T.card = 3)
    (ok : ∀ j, (T ∩ (EFL68.base[53] : EFL68.Model).lines j).card ≤ 1) :
    ∃ r : Choice, observed (append (EFL68.base[53] : EFL68.Model).lines T) = observed (choose r) := by
  have h := observed_mem_extensions size ok
  rw [extensions,prefix_eq_53,checked_53] at h
  obtain ⟨r,_,e⟩ := List.mem_map.mp h
  exact ⟨r,e.symm.trans (codeChoice_eq r)⟩


end EFL66
