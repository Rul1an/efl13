module
public import EFL13.Quick.PlanQuick
public import EFL13.M30Mixed.Plan
@[expose] public section
namespace EFLM30Mixed
open Finset EFL13Geometry EFLThreeFivesM25 EFLRestColours
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def key0 : List Nat := [2049, 2050, 2052, 4097, 4098, 4100, 4104, 4112, 4128, 4160, 6144, 120, 143]
theorem case0 : Sol key0 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4217, [120, 4097]),(143, [143])],[(0,11),(1,11),(2,11),(3,12),(1,12),(2,12),(4,12),(5,12),(6,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key1 : List Nat := [2049, 2050, 2052, 4097, 4098, 4100, 4104, 4112, 4128, 4160, 6144, 120, 395]
theorem case1 : Sol key1 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4217, [120, 4097]),(395, [395])],[(0,11),(1,11),(2,11),(3,12),(1,12),(2,12),(4,12),(5,12),(6,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key2 : List Nat := [2049, 2050, 2052, 4097, 4098, 4100, 4104, 4112, 4128, 4160, 6144, 120, 6016]
theorem case2 : Sol key2 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(6267, [120, 2049, 4098]),(8066, [6016, 2050]),(6149, [2052, 4097])],[(3,12),(2,12),(4,12),(5,12),(6,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key3 : List Nat := [2049, 2050, 2052, 2056, 2064, 4097, 4098, 4100, 4128, 4160, 6144, 120, 5000]
theorem case3 : Sol key3 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(5000, [5000])],[(3,11),(4,11),(0,11),(1,11),(2,11),(0,12),(1,12),(2,12),(5,12),(6,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key4 : List Nat := [2049, 2050, 2052, 2056, 2064, 4097, 4098, 4100, 4128, 4160, 6144, 120, 143]
theorem case4 : Sol key4 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(143, [143])],[(3,11),(0,11),(1,11),(2,11),(4,11),(0,12),(1,12),(2,12),(5,12),(6,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key5 : List Nat := [2049, 2050, 2052, 2056, 2064, 4097, 4098, 4100, 4128, 4160, 6144, 120, 395]
theorem case5 : Sol key5 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(395, [395])],[(3,11),(0,11),(1,11),(2,11),(4,11),(0,12),(1,12),(2,12),(5,12),(6,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key6 : List Nat := [1025, 2050, 2052, 4097, 4098, 4100, 4104, 4112, 4128, 5120, 6144, 2104, 206]
theorem case6 : Sol key6 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(6201, [2104, 4097]),(206, [206])],[(0,10),(1,11),(2,11),(3,12),(1,12),(2,12),(4,12),(5,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key7 : List Nat := [1025, 2050, 2052, 4097, 4098, 4100, 4104, 4112, 4128, 4160, 5120, 120, 143]
theorem case7 : Sol key7 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4217, [120, 4097]),(143, [143])],[(0,10),(1,11),(2,11),(3,12),(1,12),(2,12),(4,12),(5,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key8 : List Nat := [1025, 2050, 2052, 4097, 4098, 4100, 4104, 4112, 4128, 4160, 5120, 120, 395]
theorem case8 : Sol key8 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4217, [120, 4097]),(395, [395])],[(0,10),(1,11),(2,11),(3,12),(1,12),(2,12),(4,12),(5,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key9 : List Nat := [1025, 2050, 2052, 4097, 4098, 4100, 4104, 4112, 4128, 4160, 5120, 120, 398]
theorem case9 : Sol key9 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4217, [120, 4097]),(398, [398])],[(0,10),(1,11),(2,11),(3,12),(1,12),(2,12),(4,12),(5,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10 : List Nat := [1025, 2049, 2050, 2052, 3072, 4098, 4100, 4104, 4112, 4128, 6144, 2104, 79]
theorem case10 : Sol key10 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2104, [2104]),(79, [79])],[(0,10),(0,11),(1,11),(2,11),(10,11),(1,12),(2,12),(3,12),(4,12),(5,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key11 : List Nat := [1025, 2049, 2050, 2052, 3072, 4098, 4100, 4104, 4112, 4128, 6144, 2104, 203]
theorem case11 : Sol key11 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2104, [2104]),(203, [203])],[(0,10),(0,11),(1,11),(2,11),(10,11),(1,12),(2,12),(3,12),(4,12),(5,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key12 : List Nat := [1025, 2049, 2050, 2052, 3072, 4098, 4100, 4104, 4112, 4128, 6144, 2104, 206]
theorem case12 : Sol key12 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2104, [2104]),(206, [206])],[(0,10),(0,11),(1,11),(2,11),(10,11),(1,12),(2,12),(3,12),(4,12),(5,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key13 : List Nat := [1025, 2049, 2050, 2052, 3072, 4097, 4098, 4100, 4104, 4112, 4128, 57, 1102]
theorem case13 : Sol key13 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(57, [57]),(1102, [1102])],[(0,10),(0,11),(1,11),(2,11),(10,11),(0,12),(1,12),(2,12),(3,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key14 : List Nat := [1025, 2049, 2050, 2052, 3072, 4097, 4098, 4100, 4104, 4112, 4128, 57, 199]
theorem case14 : Sol key14 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(57, [57]),(199, [199])],[(0,10),(0,11),(1,11),(2,11),(10,11),(0,12),(1,12),(2,12),(3,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key15 : List Nat := [1025, 2049, 2050, 2052, 3072, 4097, 4098, 4100, 4104, 4112, 4128, 57, 1226]
theorem case15 : Sol key15 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(57, [57]),(1226, [1226])],[(0,10),(0,11),(1,11),(2,11),(10,11),(0,12),(1,12),(2,12),(3,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key16 : List Nat := [1025, 2049, 2050, 2052, 3072, 4097, 4098, 4100, 4104, 4112, 4128, 57, 5568]
theorem case16 : Sol key16 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(57, [57]),(5568, [5568])],[(0,10),(0,11),(1,11),(2,11),(10,11),(0,12),(1,12),(2,12),(3,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key17 : List Nat := [1025, 2049, 2050, 2052, 3072, 4097, 4098, 4100, 4104, 4112, 4128, 57, 451]
theorem case17 : Sol key17 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(57, [57]),(451, [451])],[(0,10),(0,11),(1,11),(2,11),(10,11),(0,12),(1,12),(2,12),(3,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key18 : List Nat := [1025, 2049, 2050, 2052, 3072, 4098, 4100, 4104, 4112, 4128, 4160, 120, 143]
theorem case18 : Sol key18 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(143, [143])],[(0,10),(0,11),(1,11),(2,11),(10,11),(1,12),(2,12),(3,12),(4,12),(5,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key19 : List Nat := [1025, 2049, 2050, 2052, 3072, 4098, 4100, 4104, 4112, 4128, 4160, 120, 395]
theorem case19 : Sol key19 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(395, [395])],[(0,10),(0,11),(1,11),(2,11),(10,11),(1,12),(2,12),(3,12),(4,12),(5,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key20 : List Nat := [1025, 2049, 2050, 2052, 3072, 4098, 4100, 4104, 4112, 4128, 4160, 120, 398]
theorem case20 : Sol key20 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(398, [398])],[(0,10),(0,11),(1,11),(2,11),(10,11),(1,12),(2,12),(3,12),(4,12),(5,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key21 : List Nat := [1025, 2049, 2050, 2052, 3072, 4098, 4100, 4104, 4112, 4128, 4160, 120, 906]
theorem case21 : Sol key21 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(906, [906])],[(0,10),(0,11),(1,11),(2,11),(10,11),(1,12),(2,12),(3,12),(4,12),(5,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key22 : List Nat := [1025, 2050, 2052, 2056, 2064, 4097, 4098, 4100, 4128, 4160, 5120, 120, 398]
theorem case22 : Sol key22 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(398, [398])],[(0,10),(1,11),(2,11),(3,11),(4,11),(1,12),(0,12),(2,12),(5,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key23 : List Nat := [1025, 2050, 2052, 2056, 2064, 4097, 4098, 4100, 4128, 4160, 5120, 120, 422]
theorem case23 : Sol key23 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(422, [422])],[(0,10),(1,11),(2,11),(3,11),(4,11),(1,12),(0,12),(2,12),(5,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key24 : List Nat := [1025, 2050, 2052, 2056, 2064, 4097, 4098, 4100, 4128, 4160, 5120, 120, 5000]
theorem case24 : Sol key24 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(5000, [5000])],[(0,10),(3,11),(1,11),(2,11),(4,11),(0,12),(1,12),(2,12),(5,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key25 : List Nat := [1025, 2050, 2052, 2056, 2064, 4097, 4098, 4100, 4128, 4160, 5120, 120, 930]
theorem case25 : Sol key25 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(930, [930])],[(0,10),(1,11),(2,11),(3,11),(4,11),(1,12),(0,12),(2,12),(5,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key26 : List Nat := [1025, 1026, 2049, 2050, 3072, 4097, 4098, 4100, 4104, 5120, 6144, 15, 1140]
theorem case26 : Sol key26 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(15, [15]),(1140, [1140])],[(0,10),(1,10),(0,11),(1,11),(10,11),(0,12),(1,12),(2,12),(3,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key27 : List Nat := [1025, 1026, 2049, 2050, 3072, 4097, 4100, 4104, 4112, 5120, 6144, 29, 1252]
theorem case27 : Sol key27 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(29, [29]),(1252, [1252])],[(0,10),(1,10),(0,11),(1,11),(10,11),(0,12),(2,12),(3,12),(4,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key28 : List Nat := [1025, 1026, 2049, 2050, 3072, 4100, 4104, 4112, 4128, 5120, 6144, 60, 5056]
theorem case28 : Sol key28 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(60, [60]),(5056, [5056])],[(2,12),(3,12),(4,12),(5,12),(10,12),(0,10),(1,10),(0,11),(1,11),(10,11),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key29 : List Nat := [1025, 1026, 2049, 2050, 2052, 4100, 4104, 4112, 4128, 5120, 6144, 1080, 79]
theorem case29 : Sol key29 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1080, [1080]),(79, [79])],[(0,10),(1,10),(0,11),(1,11),(2,11),(2,12),(3,12),(4,12),(5,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key30 : List Nat := [1025, 1026, 2049, 2050, 2052, 4100, 4104, 4112, 4128, 5120, 6144, 1080, 4291]
theorem case30 : Sol key30 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1080, [1080]),(4291, [4291])],[(0,10),(1,10),(0,11),(1,11),(2,11),(2,12),(3,12),(4,12),(5,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key31 : List Nat := [1025, 1026, 2049, 2050, 2052, 4100, 4104, 4112, 4128, 5120, 6144, 1080, 205]
theorem case31 : Sol key31 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1080, [1080]),(205, [205])],[(0,10),(1,10),(0,11),(1,11),(2,11),(2,12),(3,12),(4,12),(5,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))
def keysR00000N32 := [key0,key1,key2,key3,key4,key5,key6,key7,key8,key9,key10,key11,key12,key13,key14,key15,key16,key17,key18,key19,key20,key21,key22,key23,key24,key25,key26,key27,key28,key29,key30,key31]
theorem checkedR00000N32 : ∀ k ∈ keysR00000N32, Sol k :=
  cons_solved case0 <| cons_solved case1 <| cons_solved case2 <| cons_solved case3 <| cons_solved case4 <| cons_solved case5 <| cons_solved case6 <| cons_solved case7 <| cons_solved case8 <| cons_solved case9 <| cons_solved case10 <| cons_solved case11 <| cons_solved case12 <| cons_solved case13 <| cons_solved case14 <| cons_solved case15 <| cons_solved case16 <| cons_solved case17 <| cons_solved case18 <| cons_solved case19 <| cons_solved case20 <| cons_solved case21 <| cons_solved case22 <| cons_solved case23 <| cons_solved case24 <| cons_solved case25 <| cons_solved case26 <| cons_solved case27 <| cons_solved case28 <| cons_solved case29 <| cons_solved case30 <| cons_solved case31 <| by simp
end EFLM30Mixed
