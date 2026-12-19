module
public import EFL13.M33Three.Cost127Check
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Cost127.EA75
def forward0 (i : Point) : Point := (([0, 1, 2, 3, 5, 4, 7, 6, 9, 8, 10, 11, 12] : List Point)[i.val]?).getD 0
def back0 (i : Point) : Point := (([0, 1, 2, 3, 5, 4, 7, 6, 9, 8, 10, 11, 12] : List Point)[i.val]?).getD 0
def perm0 : Equiv.Perm Point := ⟨forward0,back0,
  by change ∀ x, back0 (forward0 x) = x; decide +kernel,
  by change ∀ x, forward0 (back0 x) = x; decide +kernel⟩
def base81 : List Nat := [19, 13, 38, 280, 352, 552, 656, 1057, 2058]
def base83 : List Nat := [19, 13, 38, 280, 352, 552, 656, 1057, 2178]
def base82 : List Nat := [19, 13, 38, 280, 352, 552, 656, 1057, 2114]
def base87 : List Nat := [19, 13, 38, 280, 352, 552, 656, 1153, 2058]
def base89 : List Nat := [19, 13, 38, 280, 352, 552, 656, 1153, 2178]
def base88 : List Nat := [19, 13, 38, 280, 352, 552, 656, 1153, 2114]
def base84 : List Nat := [19, 13, 38, 280, 352, 552, 656, 1089, 2058]
def base86 : List Nat := [19, 13, 38, 280, 352, 552, 656, 1089, 2178]
def base85 : List Nat := [19, 13, 38, 280, 352, 552, 656, 1089, 2114]
def base99 : List Nat := [19, 13, 134, 280, 352, 552, 656, 1057, 2058]
def base100 : List Nat := [19, 13, 134, 280, 352, 552, 656, 1057, 2082]
def base101 : List Nat := [19, 13, 134, 280, 352, 552, 656, 1057, 2114]
def base105 : List Nat := [19, 13, 134, 280, 352, 552, 656, 1153, 2058]
def base106 : List Nat := [19, 13, 134, 280, 352, 552, 656, 1153, 2082]
def base107 : List Nat := [19, 13, 134, 280, 352, 552, 656, 1153, 2114]
def base102 : List Nat := [19, 13, 134, 280, 352, 552, 656, 1089, 2058]
def base103 : List Nat := [19, 13, 134, 280, 352, 552, 656, 1089, 2082]
def base104 : List Nat := [19, 13, 134, 280, 352, 552, 656, 1089, 2114]
def base90 : List Nat := [19, 13, 70, 280, 352, 552, 656, 1057, 2058]
def base91 : List Nat := [19, 13, 70, 280, 352, 552, 656, 1057, 2082]
def base92 : List Nat := [19, 13, 70, 280, 352, 552, 656, 1057, 2178]
def base96 : List Nat := [19, 13, 70, 280, 352, 552, 656, 1153, 2058]
def base97 : List Nat := [19, 13, 70, 280, 352, 552, 656, 1153, 2082]
def base98 : List Nat := [19, 13, 70, 280, 352, 552, 656, 1153, 2178]
def base93 : List Nat := [19, 13, 70, 280, 352, 552, 656, 1089, 2058]
def base94 : List Nat := [19, 13, 70, 280, 352, 552, 656, 1089, 2082]
def base95 : List Nat := [19, 13, 70, 280, 352, 552, 656, 1089, 2178]
def forward1 (i : Point) : Point := (([1, 0, 2, 3, 5, 4, 7, 6, 9, 8, 11, 10, 12] : List Point)[i.val]?).getD 0
def back1 (i : Point) : Point := (([1, 0, 2, 3, 5, 4, 7, 6, 9, 8, 11, 10, 12] : List Point)[i.val]?).getD 0
def perm1 : Equiv.Perm Point := ⟨forward1,back1,
  by change ∀ x, back1 (forward1 x) = x; decide +kernel,
  by change ∀ x, forward1 (back1 x) = x; decide +kernel⟩
def base117 : List Nat := [19, 37, 134, 280, 352, 552, 656, 1033, 2058]
def base118 : List Nat := [19, 37, 134, 280, 352, 552, 656, 1033, 2082]
def base119 : List Nat := [19, 37, 134, 280, 352, 552, 656, 1033, 2114]
def base123 : List Nat := [19, 37, 134, 280, 352, 552, 656, 1153, 2058]
def base124 : List Nat := [19, 37, 134, 280, 352, 552, 656, 1153, 2082]
def base125 : List Nat := [19, 37, 134, 280, 352, 552, 656, 1153, 2114]
def base120 : List Nat := [19, 37, 134, 280, 352, 552, 656, 1089, 2058]
def base121 : List Nat := [19, 37, 134, 280, 352, 552, 656, 1089, 2082]
def base122 : List Nat := [19, 37, 134, 280, 352, 552, 656, 1089, 2114]
def base108 : List Nat := [19, 37, 70, 280, 352, 552, 656, 1033, 2058]
def base109 : List Nat := [19, 37, 70, 280, 352, 552, 656, 1033, 2082]
def base110 : List Nat := [19, 37, 70, 280, 352, 552, 656, 1033, 2178]
def base114 : List Nat := [19, 37, 70, 280, 352, 552, 656, 1153, 2058]
def base115 : List Nat := [19, 37, 70, 280, 352, 552, 656, 1153, 2082]
def base116 : List Nat := [19, 37, 70, 280, 352, 552, 656, 1153, 2178]
def base111 : List Nat := [19, 37, 70, 280, 352, 552, 656, 1089, 2058]
def base112 : List Nat := [19, 37, 70, 280, 352, 552, 656, 1089, 2082]
def base113 : List Nat := [19, 37, 70, 280, 352, 552, 656, 1089, 2178]
def base126 : List Nat := [19, 69, 134, 280, 352, 552, 656, 1033, 2058]
def base129 : List Nat := [19, 69, 134, 280, 352, 552, 656, 1057, 2058]
def base132 : List Nat := [19, 69, 134, 280, 352, 552, 656, 1153, 2058]
def base127 : List Nat := [19, 69, 134, 280, 352, 552, 656, 1033, 2082]
def base130 : List Nat := [19, 69, 134, 280, 352, 552, 656, 1057, 2082]
def base133 : List Nat := [19, 69, 134, 280, 352, 552, 656, 1153, 2082]
def base128 : List Nat := [19, 69, 134, 280, 352, 552, 656, 1033, 2114]
def base131 : List Nat := [19, 69, 134, 280, 352, 552, 656, 1057, 2114]
def base134 : List Nat := [19, 69, 134, 280, 352, 552, 656, 1153, 2114]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 32000 in
def pick (k : Key) : Option Move := (if k.b == 3 then (if k.c == 4 then (if k.i == 4 then (if k.j == 3 then (some ⟨perm0,base81⟩) else if k.j == 6 then (some ⟨perm0,base83⟩) else if k.j == 7 then (some ⟨perm0,base82⟩) else none) else if k.i == 6 then (if k.j == 3 then (some ⟨perm0,base87⟩) else if k.j == 6 then (some ⟨perm0,base89⟩) else if k.j == 7 then (some ⟨perm0,base88⟩) else none) else if k.i == 7 then (if k.j == 3 then (some ⟨perm0,base84⟩) else if k.j == 6 then (some ⟨perm0,base86⟩) else if k.j == 7 then (some ⟨perm0,base85⟩) else none) else none) else if k.c == 6 then (if k.i == 4 then (if k.j == 3 then (some ⟨perm0,base99⟩) else if k.j == 4 then (some ⟨perm0,base100⟩) else if k.j == 7 then (some ⟨perm0,base101⟩) else none) else if k.i == 6 then (if k.j == 3 then (some ⟨perm0,base105⟩) else if k.j == 4 then (some ⟨perm0,base106⟩) else if k.j == 7 then (some ⟨perm0,base107⟩) else none) else if k.i == 7 then (if k.j == 3 then (some ⟨perm0,base102⟩) else if k.j == 4 then (some ⟨perm0,base103⟩) else if k.j == 7 then (some ⟨perm0,base104⟩) else none) else none) else if k.c == 7 then (if k.i == 4 then (if k.j == 3 then (some ⟨perm0,base90⟩) else if k.j == 4 then (some ⟨perm0,base91⟩) else if k.j == 6 then (some ⟨perm0,base92⟩) else none) else if k.i == 6 then (if k.j == 3 then (some ⟨perm0,base96⟩) else if k.j == 4 then (some ⟨perm0,base97⟩) else if k.j == 6 then (some ⟨perm0,base98⟩) else none) else if k.i == 7 then (if k.j == 3 then (some ⟨perm0,base93⟩) else if k.j == 4 then (some ⟨perm0,base94⟩) else if k.j == 6 then (some ⟨perm0,base95⟩) else none) else none) else none) else if k.b == 4 then (if k.c == 3 then (if k.i == 3 then (if k.j == 4 then (some ⟨perm1,base81⟩) else if k.j == 6 then (some ⟨perm1,base87⟩) else if k.j == 7 then (some ⟨perm1,base84⟩) else none) else if k.i == 6 then (if k.j == 4 then (some ⟨perm1,base83⟩) else if k.j == 6 then (some ⟨perm1,base89⟩) else if k.j == 7 then (some ⟨perm1,base86⟩) else none) else if k.i == 7 then (if k.j == 4 then (some ⟨perm1,base82⟩) else if k.j == 6 then (some ⟨perm1,base88⟩) else if k.j == 7 then (some ⟨perm1,base85⟩) else none) else none) else if k.c == 6 then (if k.i == 3 then (if k.j == 3 then (some ⟨perm0,base117⟩) else if k.j == 4 then (some ⟨perm0,base118⟩) else if k.j == 7 then (some ⟨perm0,base119⟩) else none) else if k.i == 6 then (if k.j == 3 then (some ⟨perm0,base123⟩) else if k.j == 4 then (some ⟨perm0,base124⟩) else if k.j == 7 then (some ⟨perm0,base125⟩) else none) else if k.i == 7 then (if k.j == 3 then (some ⟨perm0,base120⟩) else if k.j == 4 then (some ⟨perm0,base121⟩) else if k.j == 7 then (some ⟨perm0,base122⟩) else none) else none) else if k.c == 7 then (if k.i == 3 then (if k.j == 3 then (some ⟨perm0,base108⟩) else if k.j == 4 then (some ⟨perm0,base109⟩) else if k.j == 6 then (some ⟨perm0,base110⟩) else none) else if k.i == 6 then (if k.j == 3 then (some ⟨perm0,base114⟩) else if k.j == 4 then (some ⟨perm0,base115⟩) else if k.j == 6 then (some ⟨perm0,base116⟩) else none) else if k.i == 7 then (if k.j == 3 then (some ⟨perm0,base111⟩) else if k.j == 4 then (some ⟨perm0,base112⟩) else if k.j == 6 then (some ⟨perm0,base113⟩) else none) else none) else none) else if k.b == 6 then (if k.c == 3 then (if k.i == 3 then (if k.j == 4 then (some ⟨perm1,base99⟩) else if k.j == 6 then (some ⟨perm1,base105⟩) else if k.j == 7 then (some ⟨perm1,base102⟩) else none) else if k.i == 4 then (if k.j == 4 then (some ⟨perm1,base100⟩) else if k.j == 6 then (some ⟨perm1,base106⟩) else if k.j == 7 then (some ⟨perm1,base103⟩) else none) else if k.i == 7 then (if k.j == 4 then (some ⟨perm1,base101⟩) else if k.j == 6 then (some ⟨perm1,base107⟩) else if k.j == 7 then (some ⟨perm1,base104⟩) else none) else none) else if k.c == 4 then (if k.i == 3 then (if k.j == 3 then (some ⟨perm1,base117⟩) else if k.j == 6 then (some ⟨perm1,base123⟩) else if k.j == 7 then (some ⟨perm1,base120⟩) else none) else if k.i == 4 then (if k.j == 3 then (some ⟨perm1,base118⟩) else if k.j == 6 then (some ⟨perm1,base124⟩) else if k.j == 7 then (some ⟨perm1,base121⟩) else none) else if k.i == 7 then (if k.j == 3 then (some ⟨perm1,base119⟩) else if k.j == 6 then (some ⟨perm1,base125⟩) else if k.j == 7 then (some ⟨perm1,base122⟩) else none) else none) else if k.c == 7 then (if k.i == 3 then (if k.j == 3 then (some ⟨perm1,base126⟩) else if k.j == 4 then (some ⟨perm1,base129⟩) else if k.j == 6 then (some ⟨perm1,base132⟩) else none) else if k.i == 4 then (if k.j == 3 then (some ⟨perm1,base127⟩) else if k.j == 4 then (some ⟨perm1,base130⟩) else if k.j == 6 then (some ⟨perm1,base133⟩) else none) else if k.i == 7 then (if k.j == 3 then (some ⟨perm1,base128⟩) else if k.j == 4 then (some ⟨perm1,base131⟩) else if k.j == 6 then (some ⟨perm1,base134⟩) else none) else none) else none) else if k.b == 7 then (if k.c == 3 then (if k.i == 3 then (if k.j == 4 then (some ⟨perm1,base90⟩) else if k.j == 6 then (some ⟨perm1,base96⟩) else if k.j == 7 then (some ⟨perm1,base93⟩) else none) else if k.i == 4 then (if k.j == 4 then (some ⟨perm1,base91⟩) else if k.j == 6 then (some ⟨perm1,base97⟩) else if k.j == 7 then (some ⟨perm1,base94⟩) else none) else if k.i == 6 then (if k.j == 4 then (some ⟨perm1,base92⟩) else if k.j == 6 then (some ⟨perm1,base98⟩) else if k.j == 7 then (some ⟨perm1,base95⟩) else none) else none) else if k.c == 4 then (if k.i == 3 then (if k.j == 3 then (some ⟨perm1,base108⟩) else if k.j == 6 then (some ⟨perm1,base114⟩) else if k.j == 7 then (some ⟨perm1,base111⟩) else none) else if k.i == 4 then (if k.j == 3 then (some ⟨perm1,base109⟩) else if k.j == 6 then (some ⟨perm1,base115⟩) else if k.j == 7 then (some ⟨perm1,base112⟩) else none) else if k.i == 6 then (if k.j == 3 then (some ⟨perm1,base110⟩) else if k.j == 6 then (some ⟨perm1,base116⟩) else if k.j == 7 then (some ⟨perm1,base113⟩) else none) else none) else if k.c == 6 then (if k.i == 3 then (if k.j == 3 then (some ⟨perm0,base126⟩) else if k.j == 4 then (some ⟨perm0,base127⟩) else if k.j == 7 then (some ⟨perm0,base128⟩) else none) else if k.i == 4 then (if k.j == 3 then (some ⟨perm0,base129⟩) else if k.j == 4 then (some ⟨perm0,base130⟩) else if k.j == 7 then (some ⟨perm0,base131⟩) else none) else if k.i == 6 then (if k.j == 3 then (some ⟨perm0,base132⟩) else if k.j == 4 then (some ⟨perm0,base133⟩) else if k.j == 7 then (some ⟨perm0,base134⟩) else none) else none) else none) else none)

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 64000 in
theorem verified : sectionOK pick 7 5 = true := by decide +kernel
end EFL13M33Three.Outside.Regular.Cost127.EA75
