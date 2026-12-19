module
public import EFL13.M33Three.Cost127Check
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Cost127.EA64
def forward0 (i : Point) : Point := (([0, 1, 2, 4, 3, 6, 5, 7, 8, 9, 10, 11, 12] : List Point)[i.val]?).getD 0
def back0 (i : Point) : Point := (([0, 1, 2, 4, 3, 6, 5, 7, 8, 9, 10, 11, 12] : List Point)[i.val]?).getD 0
def perm0 : Equiv.Perm Point := ⟨forward0,back0,
  by change ∀ x, back0 (forward0 x) = x; decide +kernel,
  by change ∀ x, forward0 (back0 x) = x; decide +kernel⟩
def base14 : List Nat := [11, 21, 70, 280, 352, 552, 592, 1089, 2066]
def base15 : List Nat := [11, 21, 70, 280, 352, 552, 592, 1089, 2082]
def base16 : List Nat := [11, 21, 70, 280, 352, 552, 592, 1089, 2178]
def base11 : List Nat := [11, 21, 70, 280, 352, 552, 592, 1057, 2066]
def base12 : List Nat := [11, 21, 70, 280, 352, 552, 592, 1057, 2082]
def base13 : List Nat := [11, 21, 70, 280, 352, 552, 592, 1057, 2178]
def base17 : List Nat := [11, 21, 70, 280, 352, 552, 592, 1153, 2066]
def base18 : List Nat := [11, 21, 70, 280, 352, 552, 592, 1153, 2082]
def base19 : List Nat := [11, 21, 70, 280, 352, 552, 592, 1153, 2178]
def forward1 (i : Point) : Point := (([1, 0, 2, 5, 3, 6, 4, 7, 9, 8, 11, 10, 12] : List Point)[i.val]?).getD 0
def back1 (i : Point) : Point := (([1, 0, 2, 4, 6, 3, 5, 7, 9, 8, 11, 10, 12] : List Point)[i.val]?).getD 0
def perm1 : Equiv.Perm Point := ⟨forward1,back1,
  by change ∀ x, back1 (forward1 x) = x; decide +kernel,
  by change ∀ x, forward1 (back1 x) = x; decide +kernel⟩
def base6 : List Nat := [11, 21, 38, 280, 352, 552, 592, 1057, 2114]
def base8 : List Nat := [11, 21, 38, 280, 352, 552, 592, 1089, 2114]
def base9 : List Nat := [11, 21, 38, 280, 352, 552, 592, 1089, 2178]
def base0 : List Nat := [11, 21, 38, 280, 352, 552, 592, 1057, 2066, 1036]
def base1 : List Nat := [11, 21, 38, 280, 352, 552, 592, 1057, 2066, 4108]
def base2 : List Nat := [11, 21, 38, 280, 352, 552, 592, 1057, 2066, 1092]
def base3 : List Nat := [11, 21, 38, 280, 352, 552, 592, 1057, 2066, 4164]
def base4 : List Nat := [11, 21, 38, 280, 352, 552, 592, 1057, 2066, 1156]
def base5 : List Nat := [11, 21, 38, 280, 352, 552, 592, 1057, 2066, 4228]
def base7 : List Nat := [11, 21, 38, 280, 352, 552, 592, 1057, 2178]
def base10 : List Nat := [11, 21, 38, 280, 352, 552, 592, 1153, 2178]
def base23 : List Nat := [11, 21, 134, 280, 352, 552, 592, 1089, 2066]
def base25 : List Nat := [11, 21, 134, 280, 352, 552, 592, 1089, 2114]
def base24 : List Nat := [11, 21, 134, 280, 352, 552, 592, 1089, 2082]
def base20 : List Nat := [11, 21, 134, 280, 352, 552, 592, 1057, 2066]
def base22 : List Nat := [11, 21, 134, 280, 352, 552, 592, 1057, 2114]
def base21 : List Nat := [11, 21, 134, 280, 352, 552, 592, 1057, 2082]
def base26 : List Nat := [11, 21, 134, 280, 352, 552, 592, 1153, 2066]
def base28 : List Nat := [11, 21, 134, 280, 352, 552, 592, 1153, 2114]
def base27 : List Nat := [11, 21, 134, 280, 352, 552, 592, 1153, 2082]
def forward2 (i : Point) : Point := (([1, 0, 2, 4, 3, 6, 5, 7, 8, 9, 11, 10, 12] : List Point)[i.val]?).getD 0
def back2 (i : Point) : Point := (([1, 0, 2, 4, 3, 6, 5, 7, 8, 9, 11, 10, 12] : List Point)[i.val]?).getD 0
def perm2 : Equiv.Perm Point := ⟨forward2,back2,
  by change ∀ x, back2 (forward2 x) = x; decide +kernel,
  by change ∀ x, forward2 (back2 x) = x; decide +kernel⟩
def base29 : List Nat := [11, 69, 134, 280, 352, 552, 592, 1041, 2066]
def base31 : List Nat := [11, 69, 134, 280, 352, 552, 592, 1041, 2114]
def base30 : List Nat := [11, 69, 134, 280, 352, 552, 592, 1041, 2082]
def forward3 (i : Point) : Point := (([0, 1, 2, 5, 3, 6, 4, 7, 9, 8, 10, 11, 12] : List Point)[i.val]?).getD 0
def back3 (i : Point) : Point := (([0, 1, 2, 4, 6, 3, 5, 7, 9, 8, 10, 11, 12] : List Point)[i.val]?).getD 0
def perm3 : Equiv.Perm Point := ⟨forward3,back3,
  by change ∀ x, back3 (forward3 x) = x; decide +kernel,
  by change ∀ x, forward3 (back3 x) = x; decide +kernel⟩
def base32 : List Nat := [11, 69, 134, 280, 352, 552, 592, 1153, 2066]
def base33 : List Nat := [11, 69, 134, 280, 352, 552, 592, 1153, 2114]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 32000 in
def pick (k : Key) : Option Move := (if k.b == 3 then (if k.c == 5 then (if k.i == 5 then (if k.j == 3 then (some ⟨perm0,base14⟩) else if k.j == 6 then (some ⟨perm0,base15⟩) else if k.j == 7 then (some ⟨perm0,base16⟩) else none) else if k.i == 6 then (if k.j == 3 then (some ⟨perm0,base11⟩) else if k.j == 6 then (some ⟨perm0,base12⟩) else if k.j == 7 then (some ⟨perm0,base13⟩) else none) else if k.i == 7 then (if k.j == 3 then (some ⟨perm0,base17⟩) else if k.j == 6 then (some ⟨perm0,base18⟩) else if k.j == 7 then (some ⟨perm0,base19⟩) else none) else none) else if k.c == 6 then (if k.i == 5 then (if k.j == 3 then (some ⟨perm1,base6⟩) else if k.j == 5 then (some ⟨perm0,base8⟩) else if k.j == 7 then (some ⟨perm0,base9⟩) else none) else if k.i == 6 then (if k.j == 3 then (if k.h == 0 then none else if k.h == 4 then (if k.l == 10 then (some ⟨perm0,base0⟩) else if k.l == 11 then (some ⟨perm1,base0⟩) else if k.l == 12 then (some ⟨perm0,base1⟩) else none) else if k.h == 5 then (if k.l == 10 then (some ⟨perm0,base2⟩) else if k.l == 11 then (some ⟨perm1,base2⟩) else if k.l == 12 then (some ⟨perm0,base3⟩) else none) else if k.h == 7 then (if k.l == 10 then (some ⟨perm0,base4⟩) else if k.l == 11 then (some ⟨perm1,base4⟩) else if k.l == 12 then (some ⟨perm0,base5⟩) else none) else none) else if k.j == 5 then (some ⟨perm0,base6⟩) else if k.j == 7 then (some ⟨perm0,base7⟩) else none) else if k.i == 7 then (if k.j == 3 then (some ⟨perm1,base7⟩) else if k.j == 5 then (some ⟨perm1,base9⟩) else if k.j == 7 then (some ⟨perm0,base10⟩) else none) else none) else if k.c == 7 then (if k.i == 5 then (if k.j == 3 then (some ⟨perm0,base23⟩) else if k.j == 5 then (some ⟨perm0,base25⟩) else if k.j == 6 then (some ⟨perm0,base24⟩) else none) else if k.i == 6 then (if k.j == 3 then (some ⟨perm0,base20⟩) else if k.j == 5 then (some ⟨perm0,base22⟩) else if k.j == 6 then (some ⟨perm0,base21⟩) else none) else if k.i == 7 then (if k.j == 3 then (some ⟨perm0,base26⟩) else if k.j == 5 then (some ⟨perm0,base28⟩) else if k.j == 6 then (some ⟨perm0,base27⟩) else none) else none) else none) else if k.b == 5 then (if k.c == 3 then (if k.i == 3 then (if k.j == 5 then (some ⟨perm2,base14⟩) else if k.j == 6 then (some ⟨perm2,base11⟩) else if k.j == 7 then (some ⟨perm2,base17⟩) else none) else if k.i == 6 then (if k.j == 5 then (some ⟨perm2,base15⟩) else if k.j == 6 then (some ⟨perm2,base12⟩) else if k.j == 7 then (some ⟨perm2,base18⟩) else none) else if k.i == 7 then (if k.j == 5 then (some ⟨perm2,base16⟩) else if k.j == 6 then (some ⟨perm2,base13⟩) else if k.j == 7 then (some ⟨perm2,base19⟩) else none) else none) else if k.c == 6 then (if k.i == 3 then (if k.j == 3 then (some ⟨perm1,base12⟩) else if k.j == 5 then (some ⟨perm1,base15⟩) else if k.j == 7 then (some ⟨perm1,base18⟩) else none) else if k.i == 6 then (if k.j == 3 then (some ⟨perm1,base11⟩) else if k.j == 5 then (some ⟨perm1,base14⟩) else if k.j == 7 then (some ⟨perm1,base17⟩) else none) else if k.i == 7 then (if k.j == 3 then (some ⟨perm1,base13⟩) else if k.j == 5 then (some ⟨perm1,base16⟩) else if k.j == 7 then (some ⟨perm1,base19⟩) else none) else none) else if k.c == 7 then (if k.i == 3 then (if k.j == 3 then (some ⟨perm0,base29⟩) else if k.j == 5 then (some ⟨perm0,base31⟩) else if k.j == 6 then (some ⟨perm0,base30⟩) else none) else if k.i == 6 then (if k.j == 3 then (some ⟨perm3,base30⟩) else if k.j == 5 then (some ⟨perm3,base31⟩) else if k.j == 6 then (some ⟨perm3,base29⟩) else none) else if k.i == 7 then (if k.j == 3 then (some ⟨perm0,base32⟩) else if k.j == 5 then (some ⟨perm0,base33⟩) else if k.j == 6 then (some ⟨perm3,base32⟩) else none) else none) else none) else if k.b == 6 then (if k.c == 3 then (if k.i == 3 then (if k.j == 5 then (some ⟨perm3,base6⟩) else if k.j == 6 then (if k.h == 0 then none else if k.h == 4 then (if k.l == 10 then (some ⟨perm3,base0⟩) else if k.l == 11 then (some ⟨perm2,base0⟩) else if k.l == 12 then (some ⟨perm3,base1⟩) else none) else if k.h == 5 then (if k.l == 10 then (some ⟨perm3,base2⟩) else if k.l == 11 then (some ⟨perm2,base2⟩) else if k.l == 12 then (some ⟨perm3,base3⟩) else none) else if k.h == 7 then (if k.l == 10 then (some ⟨perm3,base4⟩) else if k.l == 11 then (some ⟨perm2,base4⟩) else if k.l == 12 then (some ⟨perm3,base5⟩) else none) else none) else if k.j == 7 then (some ⟨perm3,base7⟩) else none) else if k.i == 5 then (if k.j == 5 then (some ⟨perm3,base8⟩) else if k.j == 6 then (some ⟨perm2,base6⟩) else if k.j == 7 then (some ⟨perm3,base9⟩) else none) else if k.i == 7 then (if k.j == 5 then (some ⟨perm2,base9⟩) else if k.j == 6 then (some ⟨perm2,base7⟩) else if k.j == 7 then (some ⟨perm3,base10⟩) else none) else none) else if k.c == 5 then (if k.i == 3 then (if k.j == 3 then (some ⟨perm3,base12⟩) else if k.j == 6 then (some ⟨perm3,base11⟩) else if k.j == 7 then (some ⟨perm3,base13⟩) else none) else if k.i == 5 then (if k.j == 3 then (some ⟨perm3,base15⟩) else if k.j == 6 then (some ⟨perm3,base14⟩) else if k.j == 7 then (some ⟨perm3,base16⟩) else none) else if k.i == 7 then (if k.j == 3 then (some ⟨perm3,base18⟩) else if k.j == 6 then (some ⟨perm3,base17⟩) else if k.j == 7 then (some ⟨perm3,base19⟩) else none) else none) else if k.c == 7 then (if k.i == 3 then (if k.j == 3 then (some ⟨perm3,base21⟩) else if k.j == 5 then (some ⟨perm3,base22⟩) else if k.j == 6 then (some ⟨perm3,base20⟩) else none) else if k.i == 5 then (if k.j == 3 then (some ⟨perm3,base24⟩) else if k.j == 5 then (some ⟨perm3,base25⟩) else if k.j == 6 then (some ⟨perm3,base23⟩) else none) else if k.i == 7 then (if k.j == 3 then (some ⟨perm3,base27⟩) else if k.j == 5 then (some ⟨perm3,base28⟩) else if k.j == 6 then (some ⟨perm3,base26⟩) else none) else none) else none) else if k.b == 7 then (if k.c == 3 then (if k.i == 3 then (if k.j == 5 then (some ⟨perm2,base23⟩) else if k.j == 6 then (some ⟨perm2,base20⟩) else if k.j == 7 then (some ⟨perm2,base26⟩) else none) else if k.i == 5 then (if k.j == 5 then (some ⟨perm2,base25⟩) else if k.j == 6 then (some ⟨perm2,base22⟩) else if k.j == 7 then (some ⟨perm2,base28⟩) else none) else if k.i == 6 then (if k.j == 5 then (some ⟨perm2,base24⟩) else if k.j == 6 then (some ⟨perm2,base21⟩) else if k.j == 7 then (some ⟨perm2,base27⟩) else none) else none) else if k.c == 5 then (if k.i == 3 then (if k.j == 3 then (some ⟨perm2,base29⟩) else if k.j == 6 then (some ⟨perm1,base30⟩) else if k.j == 7 then (some ⟨perm2,base32⟩) else none) else if k.i == 5 then (if k.j == 3 then (some ⟨perm2,base31⟩) else if k.j == 6 then (some ⟨perm1,base31⟩) else if k.j == 7 then (some ⟨perm2,base33⟩) else none) else if k.i == 6 then (if k.j == 3 then (some ⟨perm2,base30⟩) else if k.j == 6 then (some ⟨perm1,base29⟩) else if k.j == 7 then (some ⟨perm1,base32⟩) else none) else none) else if k.c == 6 then (if k.i == 3 then (if k.j == 3 then (some ⟨perm1,base21⟩) else if k.j == 5 then (some ⟨perm1,base24⟩) else if k.j == 7 then (some ⟨perm1,base27⟩) else none) else if k.i == 5 then (if k.j == 3 then (some ⟨perm1,base22⟩) else if k.j == 5 then (some ⟨perm1,base25⟩) else if k.j == 7 then (some ⟨perm1,base28⟩) else none) else if k.i == 6 then (if k.j == 3 then (some ⟨perm1,base20⟩) else if k.j == 5 then (some ⟨perm1,base23⟩) else if k.j == 7 then (some ⟨perm1,base26⟩) else none) else none) else none) else none)

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 64000 in
theorem verified : sectionOK pick 6 4 = true := by decide +kernel
end EFL13M33Three.Outside.Regular.Cost127.EA64
