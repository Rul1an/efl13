module
public import EFL13.M33Three.Cost127Check
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Cost127.EA67
def forward0 (i : Point) : Point := (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] : List Point)[i.val]?).getD 0
def back0 (i : Point) : Point := (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] : List Point)[i.val]?).getD 0
def perm0 : Equiv.Perm Point := ⟨forward0,back0,
  by change ∀ x, back0 (forward0 x) = x; decide +kernel,
  by change ∀ x, forward0 (back0 x) = x; decide +kernel⟩
def base34 : List Nat := [131, 13, 22, 280, 352, 552, 592, 1041, 2058]
def base35 : List Nat := [131, 13, 22, 280, 352, 552, 592, 1041, 2082]
def base36 : List Nat := [131, 13, 22, 280, 352, 552, 592, 1041, 2114]
def forward1 (i : Point) : Point := (([1, 0, 2, 4, 3, 6, 5, 7, 8, 9, 11, 10, 12] : List Point)[i.val]?).getD 0
def back1 (i : Point) : Point := (([1, 0, 2, 4, 3, 6, 5, 7, 8, 9, 11, 10, 12] : List Point)[i.val]?).getD 0
def perm1 : Equiv.Perm Point := ⟨forward1,back1,
  by change ∀ x, back1 (forward1 x) = x; decide +kernel,
  by change ∀ x, forward1 (back1 x) = x; decide +kernel⟩
def base37 : List Nat := [131, 13, 22, 280, 352, 552, 592, 1057, 2082]
def base38 : List Nat := [131, 13, 22, 280, 352, 552, 592, 1057, 2114]
def base39 : List Nat := [131, 13, 22, 280, 352, 552, 592, 1089, 2082]
def forward2 (i : Point) : Point := (([1, 0, 2, 4, 6, 3, 5, 7, 9, 8, 11, 10, 12] : List Point)[i.val]?).getD 0
def back2 (i : Point) : Point := (([1, 0, 2, 5, 3, 6, 4, 7, 9, 8, 11, 10, 12] : List Point)[i.val]?).getD 0
def perm2 : Equiv.Perm Point := ⟨forward2,back2,
  by change ∀ x, back2 (forward2 x) = x; decide +kernel,
  by change ∀ x, forward2 (back2 x) = x; decide +kernel⟩
def forward3 (i : Point) : Point := (([0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11, 12] : List Point)[i.val]?).getD 0
def back3 (i : Point) : Point := (([0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11, 12] : List Point)[i.val]?).getD 0
def perm3 : Equiv.Perm Point := ⟨forward3,back3,
  by change ∀ x, back3 (forward3 x) = x; decide +kernel,
  by change ∀ x, forward3 (back3 x) = x; decide +kernel⟩
def base40 : List Nat := [131, 13, 70, 280, 352, 552, 592, 1041, 2058]
def base41 : List Nat := [131, 13, 70, 280, 352, 552, 592, 1041, 2066]
def base42 : List Nat := [131, 13, 70, 280, 352, 552, 592, 1041, 2082]
def base43 : List Nat := [131, 13, 70, 280, 352, 552, 592, 1089, 2058, 1044]
def forward4 (i : Point) : Point := (([1, 0, 2, 6, 4, 5, 3, 7, 9, 8, 11, 10, 12] : List Point)[i.val]?).getD 0
def back4 (i : Point) : Point := (([1, 0, 2, 6, 4, 5, 3, 7, 9, 8, 11, 10, 12] : List Point)[i.val]?).getD 0
def perm4 : Equiv.Perm Point := ⟨forward4,back4,
  by change ∀ x, back4 (forward4 x) = x; decide +kernel,
  by change ∀ x, forward4 (back4 x) = x; decide +kernel⟩
def base44 : List Nat := [131, 13, 70, 280, 352, 552, 592, 1089, 2058, 4116]
def forward5 (i : Point) : Point := (([1, 0, 2, 6, 5, 4, 3, 7, 8, 9, 11, 10, 12] : List Point)[i.val]?).getD 0
def back5 (i : Point) : Point := (([1, 0, 2, 6, 5, 4, 3, 7, 8, 9, 11, 10, 12] : List Point)[i.val]?).getD 0
def perm5 : Equiv.Perm Point := ⟨forward5,back5,
  by change ∀ x, back5 (forward5 x) = x; decide +kernel,
  by change ∀ x, forward5 (back5 x) = x; decide +kernel⟩
def base45 : List Nat := [131, 13, 70, 280, 352, 552, 592, 1089, 2058, 1156]
def base46 : List Nat := [131, 13, 70, 280, 352, 552, 592, 1089, 2058, 4228]
def forward6 (i : Point) : Point := (([0, 1, 2, 4, 3, 6, 5, 7, 8, 9, 10, 11, 12] : List Point)[i.val]?).getD 0
def back6 (i : Point) : Point := (([0, 1, 2, 4, 3, 6, 5, 7, 8, 9, 10, 11, 12] : List Point)[i.val]?).getD 0
def perm6 : Equiv.Perm Point := ⟨forward6,back6,
  by change ∀ x, back6 (forward6 x) = x; decide +kernel,
  by change ∀ x, forward6 (back6 x) = x; decide +kernel⟩
def forward7 (i : Point) : Point := (([1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10, 12] : List Point)[i.val]?).getD 0
def back7 (i : Point) : Point := (([1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10, 12] : List Point)[i.val]?).getD 0
def perm7 : Equiv.Perm Point := ⟨forward7,back7,
  by change ∀ x, back7 (forward7 x) = x; decide +kernel,
  by change ∀ x, forward7 (back7 x) = x; decide +kernel⟩
def forward8 (i : Point) : Point := (([0, 1, 2, 5, 3, 6, 4, 7, 9, 8, 10, 11, 12] : List Point)[i.val]?).getD 0
def back8 (i : Point) : Point := (([0, 1, 2, 4, 6, 3, 5, 7, 9, 8, 10, 11, 12] : List Point)[i.val]?).getD 0
def perm8 : Equiv.Perm Point := ⟨forward8,back8,
  by change ∀ x, back8 (forward8 x) = x; decide +kernel,
  by change ∀ x, forward8 (back8 x) = x; decide +kernel⟩
def forward9 (i : Point) : Point := (([1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10, 12] : List Point)[i.val]?).getD 0
def back9 (i : Point) : Point := (([1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10, 12] : List Point)[i.val]?).getD 0
def perm9 : Equiv.Perm Point := ⟨forward9,back9,
  by change ∀ x, back9 (forward9 x) = x; decide +kernel,
  by change ∀ x, forward9 (back9 x) = x; decide +kernel⟩
def forward10 (i : Point) : Point := (([0, 1, 2, 4, 6, 3, 5, 7, 9, 8, 10, 11, 12] : List Point)[i.val]?).getD 0
def back10 (i : Point) : Point := (([0, 1, 2, 5, 3, 6, 4, 7, 9, 8, 10, 11, 12] : List Point)[i.val]?).getD 0
def perm10 : Equiv.Perm Point := ⟨forward10,back10,
  by change ∀ x, back10 (forward10 x) = x; decide +kernel,
  by change ∀ x, forward10 (back10 x) = x; decide +kernel⟩
def forward11 (i : Point) : Point := (([1, 0, 2, 3, 5, 4, 6, 7, 9, 8, 11, 10, 12] : List Point)[i.val]?).getD 0
def back11 (i : Point) : Point := (([1, 0, 2, 3, 5, 4, 6, 7, 9, 8, 11, 10, 12] : List Point)[i.val]?).getD 0
def perm11 : Equiv.Perm Point := ⟨forward11,back11,
  by change ∀ x, back11 (forward11 x) = x; decide +kernel,
  by change ∀ x, forward11 (back11 x) = x; decide +kernel⟩
def forward12 (i : Point) : Point := (([0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11, 12] : List Point)[i.val]?).getD 0
def back12 (i : Point) : Point := (([0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11, 12] : List Point)[i.val]?).getD 0
def perm12 : Equiv.Perm Point := ⟨forward12,back12,
  by change ∀ x, back12 (forward12 x) = x; decide +kernel,
  by change ∀ x, forward12 (back12 x) = x; decide +kernel⟩
def forward13 (i : Point) : Point := (([1, 0, 2, 5, 3, 6, 4, 7, 9, 8, 11, 10, 12] : List Point)[i.val]?).getD 0
def back13 (i : Point) : Point := (([1, 0, 2, 4, 6, 3, 5, 7, 9, 8, 11, 10, 12] : List Point)[i.val]?).getD 0
def perm13 : Equiv.Perm Point := ⟨forward13,back13,
  by change ∀ x, back13 (forward13 x) = x; decide +kernel,
  by change ∀ x, forward13 (back13 x) = x; decide +kernel⟩
def forward14 (i : Point) : Point := (([0, 1, 2, 6, 4, 5, 3, 7, 9, 8, 10, 11, 12] : List Point)[i.val]?).getD 0
def back14 (i : Point) : Point := (([0, 1, 2, 6, 4, 5, 3, 7, 9, 8, 10, 11, 12] : List Point)[i.val]?).getD 0
def perm14 : Equiv.Perm Point := ⟨forward14,back14,
  by change ∀ x, back14 (forward14 x) = x; decide +kernel,
  by change ∀ x, forward14 (back14 x) = x; decide +kernel⟩
def forward15 (i : Point) : Point := (([0, 1, 2, 6, 5, 4, 3, 7, 8, 9, 10, 11, 12] : List Point)[i.val]?).getD 0
def back15 (i : Point) : Point := (([0, 1, 2, 6, 5, 4, 3, 7, 8, 9, 10, 11, 12] : List Point)[i.val]?).getD 0
def perm15 : Equiv.Perm Point := ⟨forward15,back15,
  by change ∀ x, back15 (forward15 x) = x; decide +kernel,
  by change ∀ x, forward15 (back15 x) = x; decide +kernel⟩
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 32000 in
def pick (k : Key) : Option Move := (if k.b == 3 then (if k.c == 4 then (if k.i == 4 then (if k.j == 3 then (some ⟨perm0,base34⟩) else if k.j == 5 then (some ⟨perm0,base35⟩) else if k.j == 6 then (some ⟨perm0,base36⟩) else none) else if k.i == 5 then (if k.j == 3 then (some ⟨perm1,base36⟩) else if k.j == 5 then (some ⟨perm0,base37⟩) else if k.j == 6 then (some ⟨perm0,base38⟩) else none) else if k.i == 6 then (if k.j == 3 then (some ⟨perm1,base35⟩) else if k.j == 5 then (some ⟨perm0,base39⟩) else if k.j == 6 then (some ⟨perm1,base37⟩) else none) else none) else if k.c == 5 then (if k.i == 4 then (if k.j == 3 then (some ⟨perm2,base36⟩) else if k.j == 4 then (some ⟨perm3,base37⟩) else if k.j == 6 then (some ⟨perm3,base38⟩) else none) else if k.i == 5 then (if k.j == 3 then (some ⟨perm3,base34⟩) else if k.j == 4 then (some ⟨perm3,base35⟩) else if k.j == 6 then (some ⟨perm3,base36⟩) else none) else if k.i == 6 then (if k.j == 3 then (some ⟨perm2,base35⟩) else if k.j == 4 then (some ⟨perm3,base39⟩) else if k.j == 6 then (some ⟨perm2,base37⟩) else none) else none) else if k.c == 6 then (if k.i == 4 then (if k.j == 3 then (some ⟨perm0,base40⟩) else if k.j == 4 then (some ⟨perm0,base41⟩) else if k.j == 5 then (some ⟨perm0,base42⟩) else none) else if k.i == 5 then (if k.j == 3 then (some ⟨perm3,base40⟩) else if k.j == 4 then (some ⟨perm3,base42⟩) else if k.j == 5 then (some ⟨perm3,base41⟩) else none) else if k.i == 6 then (if k.j == 3 then (if k.h == 0 then none else if k.h == 4 then (if k.l == 10 then (some ⟨perm0,base43⟩) else if k.l == 11 then (some ⟨perm4,base43⟩) else if k.l == 12 then (some ⟨perm0,base44⟩) else none) else if k.h == 5 then (if k.l == 10 then (some ⟨perm3,base43⟩) else if k.l == 11 then (some ⟨perm5,base43⟩) else if k.l == 12 then (some ⟨perm3,base44⟩) else none) else if k.h == 7 then (if k.l == 10 then (some ⟨perm0,base45⟩) else if k.l == 11 then (some ⟨perm4,base45⟩) else if k.l == 12 then (some ⟨perm0,base46⟩) else none) else none) else if k.j == 4 then (some ⟨perm4,base40⟩) else if k.j == 5 then (some ⟨perm5,base40⟩) else none) else none) else none) else if k.b == 4 then (if k.c == 3 then (if k.i == 3 then (if k.j == 4 then (some ⟨perm6,base34⟩) else if k.j == 5 then (some ⟨perm6,base36⟩) else if k.j == 6 then (some ⟨perm6,base35⟩) else none) else if k.i == 5 then (if k.j == 4 then (some ⟨perm7,base35⟩) else if k.j == 5 then (some ⟨perm7,base37⟩) else if k.j == 6 then (some ⟨perm6,base39⟩) else none) else if k.i == 6 then (if k.j == 4 then (some ⟨perm7,base36⟩) else if k.j == 5 then (some ⟨perm6,base38⟩) else if k.j == 6 then (some ⟨perm6,base37⟩) else none) else none) else if k.c == 5 then (if k.i == 3 then (if k.j == 3 then (some ⟨perm6,base41⟩) else if k.j == 4 then (some ⟨perm6,base40⟩) else if k.j == 6 then (some ⟨perm6,base42⟩) else none) else if k.i == 5 then (if k.j == 3 then (some ⟨perm2,base40⟩) else if k.j == 4 then (if k.h == 0 then none else if k.h == 3 then (if k.l == 10 then (some ⟨perm6,base43⟩) else if k.l == 11 then (some ⟨perm2,base43⟩) else if k.l == 12 then (some ⟨perm6,base44⟩) else none) else if k.h == 6 then (if k.l == 10 then (some ⟨perm8,base43⟩) else if k.l == 11 then (some ⟨perm9,base43⟩) else if k.l == 12 then (some ⟨perm8,base44⟩) else none) else if k.h == 7 then (if k.l == 10 then (some ⟨perm6,base45⟩) else if k.l == 11 then (some ⟨perm2,base45⟩) else if k.l == 12 then (some ⟨perm6,base46⟩) else none) else none) else if k.j == 6 then (some ⟨perm9,base40⟩) else none) else if k.i == 6 then (if k.j == 3 then (some ⟨perm8,base42⟩) else if k.j == 4 then (some ⟨perm8,base40⟩) else if k.j == 6 then (some ⟨perm8,base41⟩) else none) else none) else if k.c == 6 then (if k.i == 3 then (if k.j == 3 then (some ⟨perm8,base37⟩) else if k.j == 4 then (some ⟨perm4,base36⟩) else if k.j == 5 then (some ⟨perm8,base38⟩) else none) else if k.i == 5 then (if k.j == 3 then (some ⟨perm8,base39⟩) else if k.j == 4 then (some ⟨perm4,base35⟩) else if k.j == 5 then (some ⟨perm4,base37⟩) else none) else if k.i == 6 then (if k.j == 3 then (some ⟨perm8,base35⟩) else if k.j == 4 then (some ⟨perm8,base34⟩) else if k.j == 5 then (some ⟨perm8,base36⟩) else none) else none) else none) else if k.b == 5 then (if k.c == 3 then (if k.i == 3 then (if k.j == 4 then (some ⟨perm10,base36⟩) else if k.j == 5 then (some ⟨perm10,base34⟩) else if k.j == 6 then (some ⟨perm10,base35⟩) else none) else if k.i == 4 then (if k.j == 4 then (some ⟨perm11,base37⟩) else if k.j == 5 then (some ⟨perm11,base35⟩) else if k.j == 6 then (some ⟨perm10,base39⟩) else none) else if k.i == 6 then (if k.j == 4 then (some ⟨perm10,base38⟩) else if k.j == 5 then (some ⟨perm11,base36⟩) else if k.j == 6 then (some ⟨perm10,base37⟩) else none) else none) else if k.c == 4 then (if k.i == 3 then (if k.j == 3 then (some ⟨perm10,base41⟩) else if k.j == 5 then (some ⟨perm10,base40⟩) else if k.j == 6 then (some ⟨perm10,base42⟩) else none) else if k.i == 4 then (if k.j == 3 then (some ⟨perm1,base40⟩) else if k.j == 5 then (if k.h == 0 then none else if k.h == 3 then (if k.l == 10 then (some ⟨perm10,base43⟩) else if k.l == 11 then (some ⟨perm1,base43⟩) else if k.l == 12 then (some ⟨perm10,base44⟩) else none) else if k.h == 6 then (if k.l == 10 then (some ⟨perm12,base43⟩) else if k.l == 11 then (some ⟨perm13,base43⟩) else if k.l == 12 then (some ⟨perm12,base44⟩) else none) else if k.h == 7 then (if k.l == 10 then (some ⟨perm10,base45⟩) else if k.l == 11 then (some ⟨perm1,base45⟩) else if k.l == 12 then (some ⟨perm10,base46⟩) else none) else none) else if k.j == 6 then (some ⟨perm13,base40⟩) else none) else if k.i == 6 then (if k.j == 3 then (some ⟨perm12,base42⟩) else if k.j == 5 then (some ⟨perm12,base40⟩) else if k.j == 6 then (some ⟨perm12,base41⟩) else none) else none) else if k.c == 6 then (if k.i == 3 then (if k.j == 3 then (some ⟨perm12,base37⟩) else if k.j == 4 then (some ⟨perm12,base38⟩) else if k.j == 5 then (some ⟨perm5,base36⟩) else none) else if k.i == 4 then (if k.j == 3 then (some ⟨perm12,base39⟩) else if k.j == 4 then (some ⟨perm5,base37⟩) else if k.j == 5 then (some ⟨perm5,base35⟩) else none) else if k.i == 6 then (if k.j == 3 then (some ⟨perm12,base35⟩) else if k.j == 4 then (some ⟨perm12,base36⟩) else if k.j == 5 then (some ⟨perm12,base34⟩) else none) else none) else none) else if k.b == 6 then (if k.c == 3 then (if k.i == 3 then (if k.j == 4 then (some ⟨perm7,base40⟩) else if k.j == 5 then (some ⟨perm11,base40⟩) else if k.j == 6 then (if k.h == 0 then none else if k.h == 4 then (if k.l == 10 then (some ⟨perm14,base43⟩) else if k.l == 11 then (some ⟨perm7,base43⟩) else if k.l == 12 then (some ⟨perm14,base44⟩) else none) else if k.h == 5 then (if k.l == 10 then (some ⟨perm15,base43⟩) else if k.l == 11 then (some ⟨perm11,base43⟩) else if k.l == 12 then (some ⟨perm15,base44⟩) else none) else if k.h == 7 then (if k.l == 10 then (some ⟨perm14,base45⟩) else if k.l == 11 then (some ⟨perm7,base45⟩) else if k.l == 12 then (some ⟨perm14,base46⟩) else none) else none) else none) else if k.i == 4 then (if k.j == 4 then (some ⟨perm14,base41⟩) else if k.j == 5 then (some ⟨perm14,base42⟩) else if k.j == 6 then (some ⟨perm14,base40⟩) else none) else if k.i == 5 then (if k.j == 4 then (some ⟨perm15,base42⟩) else if k.j == 5 then (some ⟨perm15,base41⟩) else if k.j == 6 then (some ⟨perm15,base40⟩) else none) else none) else if k.c == 4 then (if k.i == 3 then (if k.j == 3 then (some ⟨perm13,base37⟩) else if k.j == 5 then (some ⟨perm14,base39⟩) else if k.j == 6 then (some ⟨perm13,base35⟩) else none) else if k.i == 4 then (if k.j == 3 then (some ⟨perm14,base36⟩) else if k.j == 5 then (some ⟨perm14,base35⟩) else if k.j == 6 then (some ⟨perm14,base34⟩) else none) else if k.i == 5 then (if k.j == 3 then (some ⟨perm14,base38⟩) else if k.j == 5 then (some ⟨perm14,base37⟩) else if k.j == 6 then (some ⟨perm13,base36⟩) else none) else none) else if k.c == 5 then (if k.i == 3 then (if k.j == 3 then (some ⟨perm9,base37⟩) else if k.j == 4 then (some ⟨perm15,base39⟩) else if k.j == 6 then (some ⟨perm9,base35⟩) else none) else if k.i == 4 then (if k.j == 3 then (some ⟨perm15,base38⟩) else if k.j == 4 then (some ⟨perm15,base37⟩) else if k.j == 6 then (some ⟨perm9,base36⟩) else none) else if k.i == 5 then (if k.j == 3 then (some ⟨perm15,base36⟩) else if k.j == 4 then (some ⟨perm15,base35⟩) else if k.j == 6 then (some ⟨perm15,base34⟩) else none) else none) else none) else none)

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 64000 in
theorem verified : sectionOK pick 6 7 = true := by decide +kernel
end EFL13M33Three.Outside.Regular.Cost127.EA67
