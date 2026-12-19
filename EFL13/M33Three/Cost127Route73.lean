module
public import EFL13.M33Three.Cost127Check
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Cost127.EA73
def forward0 (i : Point) : Point := (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] : List Point)[i.val]?).getD 0
def back0 (i : Point) : Point := (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] : List Point)[i.val]?).getD 0
def perm0 : Equiv.Perm Point := ⟨forward0,back0,
  by change ∀ x, back0 (forward0 x) = x; decide +kernel,
  by change ∀ x, forward0 (back0 x) = x; decide +kernel⟩
def base47 : List Nat := [11, 21, 38, 280, 352, 552, 656, 1057, 2066, 1036]
def forward1 (i : Point) : Point := (([1, 0, 2, 3, 5, 4, 7, 6, 9, 8, 11, 10, 12] : List Point)[i.val]?).getD 0
def back1 (i : Point) : Point := (([1, 0, 2, 3, 5, 4, 7, 6, 9, 8, 11, 10, 12] : List Point)[i.val]?).getD 0
def perm1 : Equiv.Perm Point := ⟨forward1,back1,
  by change ∀ x, back1 (forward1 x) = x; decide +kernel,
  by change ∀ x, forward1 (back1 x) = x; decide +kernel⟩
def base48 : List Nat := [11, 21, 38, 280, 352, 552, 656, 1057, 2066, 4108]
def base49 : List Nat := [11, 21, 38, 280, 352, 552, 656, 1057, 2066, 1092]
def base50 : List Nat := [11, 21, 38, 280, 352, 552, 656, 1057, 2066, 2116]
def base51 : List Nat := [11, 21, 38, 280, 352, 552, 656, 1057, 2066, 4164]
def base52 : List Nat := [11, 21, 38, 280, 352, 552, 656, 1057, 2114]
def base53 : List Nat := [11, 21, 38, 280, 352, 552, 656, 1057, 2178]
def base54 : List Nat := [11, 21, 38, 280, 352, 552, 656, 1089, 2114]
def base55 : List Nat := [11, 21, 38, 280, 352, 552, 656, 1089, 2178]
def base56 : List Nat := [11, 21, 38, 280, 352, 552, 656, 1153, 2114]
def base57 : List Nat := [11, 21, 70, 280, 352, 552, 656, 1057, 2066]
def base58 : List Nat := [11, 21, 70, 280, 352, 552, 656, 1057, 2082]
def base59 : List Nat := [11, 21, 70, 280, 352, 552, 656, 1057, 2178]
def base60 : List Nat := [11, 21, 70, 280, 352, 552, 656, 1089, 2066]
def base61 : List Nat := [11, 21, 70, 280, 352, 552, 656, 1089, 2082]
def base62 : List Nat := [11, 21, 70, 280, 352, 552, 656, 1089, 2178]
def base63 : List Nat := [11, 21, 70, 280, 352, 552, 656, 1153, 2066]
def base64 : List Nat := [11, 21, 70, 280, 352, 552, 656, 1153, 2082]
def base65 : List Nat := [11, 21, 70, 280, 352, 552, 656, 1153, 2178]
def base66 : List Nat := [11, 21, 134, 280, 352, 552, 656, 1057, 2066]
def base67 : List Nat := [11, 21, 134, 280, 352, 552, 656, 1057, 2082]
def base68 : List Nat := [11, 21, 134, 280, 352, 552, 656, 1057, 2114]
def base69 : List Nat := [11, 21, 134, 280, 352, 552, 656, 1089, 2066]
def base70 : List Nat := [11, 21, 134, 280, 352, 552, 656, 1089, 2082]
def base71 : List Nat := [11, 21, 134, 280, 352, 552, 656, 1089, 2114]
def base72 : List Nat := [11, 21, 134, 280, 352, 552, 656, 1153, 2066]
def base73 : List Nat := [11, 21, 134, 280, 352, 552, 656, 1153, 2082]
def base74 : List Nat := [11, 21, 134, 280, 352, 552, 656, 1153, 2114]
def forward2 (i : Point) : Point := (([0, 1, 2, 3, 5, 4, 7, 6, 9, 8, 10, 11, 12] : List Point)[i.val]?).getD 0
def back2 (i : Point) : Point := (([0, 1, 2, 3, 5, 4, 7, 6, 9, 8, 10, 11, 12] : List Point)[i.val]?).getD 0
def perm2 : Equiv.Perm Point := ⟨forward2,back2,
  by change ∀ x, back2 (forward2 x) = x; decide +kernel,
  by change ∀ x, forward2 (back2 x) = x; decide +kernel⟩
def forward3 (i : Point) : Point := (([1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10, 12] : List Point)[i.val]?).getD 0
def back3 (i : Point) : Point := (([1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10, 12] : List Point)[i.val]?).getD 0
def perm3 : Equiv.Perm Point := ⟨forward3,back3,
  by change ∀ x, back3 (forward3 x) = x; decide +kernel,
  by change ∀ x, forward3 (back3 x) = x; decide +kernel⟩
def base75 : List Nat := [11, 69, 134, 280, 352, 552, 656, 1041, 2066]
def base76 : List Nat := [11, 69, 134, 280, 352, 552, 656, 1041, 2082]
def base77 : List Nat := [11, 69, 134, 280, 352, 552, 656, 1041, 2114]
def base78 : List Nat := [11, 69, 134, 280, 352, 552, 656, 1057, 2066]
def base79 : List Nat := [11, 69, 134, 280, 352, 552, 656, 1057, 2114]
def base80 : List Nat := [11, 69, 134, 280, 352, 552, 656, 1153, 2114]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 32000 in
def pick (k : Key) : Option Move := (if k.b == 4 then (if k.c == 5 then (if k.i == 5 then (if k.j == 4 then (if k.h == 0 then none else if k.h == 3 then (if k.l == 10 then (some ⟨perm0,base47⟩) else if k.l == 11 then (some ⟨perm1,base47⟩) else if k.l == 12 then (some ⟨perm0,base48⟩) else none) else if k.h == 6 then (if k.l == 10 then (some ⟨perm0,base49⟩) else if k.l == 11 then (some ⟨perm0,base50⟩) else if k.l == 12 then (some ⟨perm0,base51⟩) else none) else if k.h == 7 then (if k.l == 10 then (some ⟨perm1,base50⟩) else if k.l == 11 then (some ⟨perm1,base49⟩) else if k.l == 12 then (some ⟨perm1,base51⟩) else none) else none) else if k.j == 6 then (some ⟨perm0,base52⟩) else if k.j == 7 then (some ⟨perm0,base53⟩) else none) else if k.i == 6 then (if k.j == 4 then (some ⟨perm1,base53⟩) else if k.j == 6 then (some ⟨perm0,base54⟩) else if k.j == 7 then (some ⟨perm0,base55⟩) else none) else if k.i == 7 then (if k.j == 4 then (some ⟨perm1,base52⟩) else if k.j == 6 then (some ⟨perm0,base56⟩) else if k.j == 7 then (some ⟨perm1,base54⟩) else none) else none) else if k.c == 6 then (if k.i == 5 then (if k.j == 4 then (some ⟨perm0,base57⟩) else if k.j == 5 then (some ⟨perm0,base58⟩) else if k.j == 7 then (some ⟨perm0,base59⟩) else none) else if k.i == 6 then (if k.j == 4 then (some ⟨perm0,base60⟩) else if k.j == 5 then (some ⟨perm0,base61⟩) else if k.j == 7 then (some ⟨perm0,base62⟩) else none) else if k.i == 7 then (if k.j == 4 then (some ⟨perm0,base63⟩) else if k.j == 5 then (some ⟨perm0,base64⟩) else if k.j == 7 then (some ⟨perm0,base65⟩) else none) else none) else if k.c == 7 then (if k.i == 5 then (if k.j == 4 then (some ⟨perm0,base66⟩) else if k.j == 5 then (some ⟨perm0,base67⟩) else if k.j == 6 then (some ⟨perm0,base68⟩) else none) else if k.i == 6 then (if k.j == 4 then (some ⟨perm0,base69⟩) else if k.j == 5 then (some ⟨perm0,base70⟩) else if k.j == 6 then (some ⟨perm0,base71⟩) else none) else if k.i == 7 then (if k.j == 4 then (some ⟨perm0,base72⟩) else if k.j == 5 then (some ⟨perm0,base73⟩) else if k.j == 6 then (some ⟨perm0,base74⟩) else none) else none) else none) else if k.b == 5 then (if k.c == 4 then (if k.i == 4 then (if k.j == 5 then (if k.h == 0 then none else if k.h == 3 then (if k.l == 10 then (some ⟨perm2,base47⟩) else if k.l == 11 then (some ⟨perm3,base47⟩) else if k.l == 12 then (some ⟨perm2,base48⟩) else none) else if k.h == 6 then (if k.l == 10 then (some ⟨perm3,base50⟩) else if k.l == 11 then (some ⟨perm3,base49⟩) else if k.l == 12 then (some ⟨perm3,base51⟩) else none) else if k.h == 7 then (if k.l == 10 then (some ⟨perm2,base49⟩) else if k.l == 11 then (some ⟨perm2,base50⟩) else if k.l == 12 then (some ⟨perm2,base51⟩) else none) else none) else if k.j == 6 then (some ⟨perm2,base53⟩) else if k.j == 7 then (some ⟨perm2,base52⟩) else none) else if k.i == 6 then (if k.j == 5 then (some ⟨perm3,base52⟩) else if k.j == 6 then (some ⟨perm3,base54⟩) else if k.j == 7 then (some ⟨perm2,base56⟩) else none) else if k.i == 7 then (if k.j == 5 then (some ⟨perm3,base53⟩) else if k.j == 6 then (some ⟨perm2,base55⟩) else if k.j == 7 then (some ⟨perm2,base54⟩) else none) else none) else if k.c == 6 then (if k.i == 4 then (if k.j == 4 then (some ⟨perm2,base67⟩) else if k.j == 5 then (some ⟨perm2,base66⟩) else if k.j == 7 then (some ⟨perm2,base68⟩) else none) else if k.i == 6 then (if k.j == 4 then (some ⟨perm2,base73⟩) else if k.j == 5 then (some ⟨perm2,base72⟩) else if k.j == 7 then (some ⟨perm2,base74⟩) else none) else if k.i == 7 then (if k.j == 4 then (some ⟨perm2,base70⟩) else if k.j == 5 then (some ⟨perm2,base69⟩) else if k.j == 7 then (some ⟨perm2,base71⟩) else none) else none) else if k.c == 7 then (if k.i == 4 then (if k.j == 4 then (some ⟨perm2,base58⟩) else if k.j == 5 then (some ⟨perm2,base57⟩) else if k.j == 6 then (some ⟨perm2,base59⟩) else none) else if k.i == 6 then (if k.j == 4 then (some ⟨perm2,base64⟩) else if k.j == 5 then (some ⟨perm2,base63⟩) else if k.j == 6 then (some ⟨perm2,base65⟩) else none) else if k.i == 7 then (if k.j == 4 then (some ⟨perm2,base61⟩) else if k.j == 5 then (some ⟨perm2,base60⟩) else if k.j == 6 then (some ⟨perm2,base62⟩) else none) else none) else none) else if k.b == 6 then (if k.c == 4 then (if k.i == 4 then (if k.j == 5 then (some ⟨perm3,base57⟩) else if k.j == 6 then (some ⟨perm3,base60⟩) else if k.j == 7 then (some ⟨perm3,base63⟩) else none) else if k.i == 5 then (if k.j == 5 then (some ⟨perm3,base58⟩) else if k.j == 6 then (some ⟨perm3,base61⟩) else if k.j == 7 then (some ⟨perm3,base64⟩) else none) else if k.i == 7 then (if k.j == 5 then (some ⟨perm3,base59⟩) else if k.j == 6 then (some ⟨perm3,base62⟩) else if k.j == 7 then (some ⟨perm3,base65⟩) else none) else none) else if k.c == 5 then (if k.i == 4 then (if k.j == 4 then (some ⟨perm1,base67⟩) else if k.j == 6 then (some ⟨perm1,base73⟩) else if k.j == 7 then (some ⟨perm1,base70⟩) else none) else if k.i == 5 then (if k.j == 4 then (some ⟨perm1,base66⟩) else if k.j == 6 then (some ⟨perm1,base72⟩) else if k.j == 7 then (some ⟨perm1,base69⟩) else none) else if k.i == 7 then (if k.j == 4 then (some ⟨perm1,base68⟩) else if k.j == 6 then (some ⟨perm1,base74⟩) else if k.j == 7 then (some ⟨perm1,base71⟩) else none) else none) else if k.c == 7 then (if k.i == 4 then (if k.j == 4 then (some ⟨perm0,base75⟩) else if k.j == 5 then (some ⟨perm0,base76⟩) else if k.j == 6 then (some ⟨perm0,base77⟩) else none) else if k.i == 5 then (if k.j == 4 then (some ⟨perm0,base78⟩) else if k.j == 5 then (some ⟨perm1,base75⟩) else if k.j == 6 then (some ⟨perm0,base79⟩) else none) else if k.i == 7 then (if k.j == 4 then (some ⟨perm1,base79⟩) else if k.j == 5 then (some ⟨perm1,base77⟩) else if k.j == 6 then (some ⟨perm0,base80⟩) else none) else none) else none) else if k.b == 7 then (if k.c == 4 then (if k.i == 4 then (if k.j == 5 then (some ⟨perm3,base66⟩) else if k.j == 6 then (some ⟨perm3,base69⟩) else if k.j == 7 then (some ⟨perm3,base72⟩) else none) else if k.i == 5 then (if k.j == 5 then (some ⟨perm3,base67⟩) else if k.j == 6 then (some ⟨perm3,base70⟩) else if k.j == 7 then (some ⟨perm3,base73⟩) else none) else if k.i == 6 then (if k.j == 5 then (some ⟨perm3,base68⟩) else if k.j == 6 then (some ⟨perm3,base71⟩) else if k.j == 7 then (some ⟨perm3,base74⟩) else none) else none) else if k.c == 5 then (if k.i == 4 then (if k.j == 4 then (some ⟨perm1,base58⟩) else if k.j == 6 then (some ⟨perm1,base64⟩) else if k.j == 7 then (some ⟨perm1,base61⟩) else none) else if k.i == 5 then (if k.j == 4 then (some ⟨perm1,base57⟩) else if k.j == 6 then (some ⟨perm1,base63⟩) else if k.j == 7 then (some ⟨perm1,base60⟩) else none) else if k.i == 6 then (if k.j == 4 then (some ⟨perm1,base59⟩) else if k.j == 6 then (some ⟨perm1,base65⟩) else if k.j == 7 then (some ⟨perm1,base62⟩) else none) else none) else if k.c == 6 then (if k.i == 4 then (if k.j == 4 then (some ⟨perm3,base75⟩) else if k.j == 5 then (some ⟨perm2,base78⟩) else if k.j == 7 then (some ⟨perm2,base79⟩) else none) else if k.i == 5 then (if k.j == 4 then (some ⟨perm2,base76⟩) else if k.j == 5 then (some ⟨perm2,base75⟩) else if k.j == 7 then (some ⟨perm2,base77⟩) else none) else if k.i == 6 then (if k.j == 4 then (some ⟨perm3,base77⟩) else if k.j == 5 then (some ⟨perm3,base79⟩) else if k.j == 7 then (some ⟨perm2,base80⟩) else none) else none) else none) else none)

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 64000 in
theorem verified : sectionOK pick 7 3 = true := by decide +kernel
end EFL13M33Three.Outside.Regular.Cost127.EA73
