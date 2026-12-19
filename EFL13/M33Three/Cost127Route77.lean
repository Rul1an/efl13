module
public import EFL13.M33Three.Cost127Check
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Cost127.EA77
def forward0 (i : Point) : Point := (([0, 1, 2, 3, 5, 4, 7, 6, 9, 8, 10, 11, 12] : List Point)[i.val]?).getD 0
def back0 (i : Point) : Point := (([0, 1, 2, 3, 5, 4, 7, 6, 9, 8, 10, 11, 12] : List Point)[i.val]?).getD 0
def perm0 : Equiv.Perm Point := ⟨forward0,back0,
  by change ∀ x, back0 (forward0 x) = x; decide +kernel,
  by change ∀ x, forward0 (back0 x) = x; decide +kernel⟩
def base147 : List Nat := [67, 13, 38, 280, 352, 552, 656, 1057, 2058]
def base148 : List Nat := [67, 13, 38, 280, 352, 552, 656, 1057, 2066]
def base149 : List Nat := [67, 13, 38, 280, 352, 552, 656, 1057, 2178]
def base144 : List Nat := [67, 13, 38, 280, 352, 552, 656, 1041, 2058]
def base145 : List Nat := [67, 13, 38, 280, 352, 552, 656, 1041, 2066]
def base146 : List Nat := [67, 13, 38, 280, 352, 552, 656, 1041, 2178]
def base150 : List Nat := [67, 13, 38, 280, 352, 552, 656, 1153, 2058]
def base151 : List Nat := [67, 13, 38, 280, 352, 552, 656, 1153, 2066]
def base152 : List Nat := [67, 13, 38, 280, 352, 552, 656, 1153, 2178]
def base138 : List Nat := [67, 13, 22, 280, 352, 552, 656, 1057, 2058]
def base139 : List Nat := [67, 13, 22, 280, 352, 552, 656, 1057, 2082]
def base140 : List Nat := [67, 13, 22, 280, 352, 552, 656, 1057, 2178]
def base135 : List Nat := [67, 13, 22, 280, 352, 552, 656, 1041, 2058]
def base136 : List Nat := [67, 13, 22, 280, 352, 552, 656, 1041, 2082]
def base137 : List Nat := [67, 13, 22, 280, 352, 552, 656, 1041, 2178]
def base141 : List Nat := [67, 13, 22, 280, 352, 552, 656, 1153, 2058]
def base142 : List Nat := [67, 13, 22, 280, 352, 552, 656, 1153, 2082]
def base143 : List Nat := [67, 13, 22, 280, 352, 552, 656, 1153, 2178]
def base156 : List Nat := [67, 13, 134, 280, 352, 552, 656, 1057, 2058]
def base158 : List Nat := [67, 13, 134, 280, 352, 552, 656, 1057, 2082]
def base157 : List Nat := [67, 13, 134, 280, 352, 552, 656, 1057, 2066]
def base153 : List Nat := [67, 13, 134, 280, 352, 552, 656, 1041, 2058]
def base155 : List Nat := [67, 13, 134, 280, 352, 552, 656, 1041, 2082]
def base154 : List Nat := [67, 13, 134, 280, 352, 552, 656, 1041, 2066]
def base159 : List Nat := [67, 13, 134, 280, 352, 552, 656, 1153, 2058]
def base161 : List Nat := [67, 13, 134, 280, 352, 552, 656, 1153, 2082]
def base160 : List Nat := [67, 13, 134, 280, 352, 552, 656, 1153, 2066]
def forward1 (i : Point) : Point := (([1, 0, 2, 3, 5, 4, 7, 6, 9, 8, 11, 10, 12] : List Point)[i.val]?).getD 0
def back1 (i : Point) : Point := (([1, 0, 2, 3, 5, 4, 7, 6, 9, 8, 11, 10, 12] : List Point)[i.val]?).getD 0
def perm1 : Equiv.Perm Point := ⟨forward1,back1,
  by change ∀ x, back1 (forward1 x) = x; decide +kernel,
  by change ∀ x, forward1 (back1 x) = x; decide +kernel⟩
def base162 : List Nat := [67, 21, 38, 280, 352, 552, 656, 1033, 2058]
def base165 : List Nat := [67, 21, 38, 280, 352, 552, 656, 1057, 2058]
def base176 : List Nat := [67, 21, 38, 280, 352, 552, 656, 1153, 2058]
def base163 : List Nat := [67, 21, 38, 280, 352, 552, 656, 1033, 2066]
def base167 : List Nat := [67, 21, 38, 280, 352, 552, 656, 1057, 2066, 2060]
def base166 : List Nat := [67, 21, 38, 280, 352, 552, 656, 1057, 2066, 1036]
def base168 : List Nat := [67, 21, 38, 280, 352, 552, 656, 1057, 2066, 4108]
def base173 : List Nat := [67, 21, 38, 280, 352, 552, 656, 1057, 2066, 2180]
def base172 : List Nat := [67, 21, 38, 280, 352, 552, 656, 1057, 2066, 1156]
def base174 : List Nat := [67, 21, 38, 280, 352, 552, 656, 1057, 2066, 4228]
def base170 : List Nat := [67, 21, 38, 280, 352, 552, 656, 1057, 2066, 2116]
def base169 : List Nat := [67, 21, 38, 280, 352, 552, 656, 1057, 2066, 1092]
def base171 : List Nat := [67, 21, 38, 280, 352, 552, 656, 1057, 2066, 4164]
def base177 : List Nat := [67, 21, 38, 280, 352, 552, 656, 1153, 2066]
def base164 : List Nat := [67, 21, 38, 280, 352, 552, 656, 1033, 2178]
def base175 : List Nat := [67, 21, 38, 280, 352, 552, 656, 1057, 2178]
def base178 : List Nat := [67, 21, 38, 280, 352, 552, 656, 1153, 2178]
def base188 : List Nat := [67, 37, 134, 280, 352, 552, 656, 1033, 2058]
def base190 : List Nat := [67, 37, 134, 280, 352, 552, 656, 1033, 2082]
def base189 : List Nat := [67, 37, 134, 280, 352, 552, 656, 1033, 2066]
def base191 : List Nat := [67, 37, 134, 280, 352, 552, 656, 1041, 2058]
def base193 : List Nat := [67, 37, 134, 280, 352, 552, 656, 1041, 2082]
def base192 : List Nat := [67, 37, 134, 280, 352, 552, 656, 1041, 2066]
def base194 : List Nat := [67, 37, 134, 280, 352, 552, 656, 1153, 2058]
def base196 : List Nat := [67, 37, 134, 280, 352, 552, 656, 1153, 2082]
def base195 : List Nat := [67, 37, 134, 280, 352, 552, 656, 1153, 2066]
def base179 : List Nat := [67, 21, 134, 280, 352, 552, 656, 1033, 2058]
def base181 : List Nat := [67, 21, 134, 280, 352, 552, 656, 1033, 2082]
def base180 : List Nat := [67, 21, 134, 280, 352, 552, 656, 1033, 2066]
def base182 : List Nat := [67, 21, 134, 280, 352, 552, 656, 1057, 2058]
def base184 : List Nat := [67, 21, 134, 280, 352, 552, 656, 1057, 2082]
def base183 : List Nat := [67, 21, 134, 280, 352, 552, 656, 1057, 2066]
def base185 : List Nat := [67, 21, 134, 280, 352, 552, 656, 1153, 2058]
def base187 : List Nat := [67, 21, 134, 280, 352, 552, 656, 1153, 2082]
def base186 : List Nat := [67, 21, 134, 280, 352, 552, 656, 1153, 2066]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 32000 in
def pick (k : Key) : Option Move := (if k.b == 3 then (if k.c == 4 then (if k.i == 4 then (if k.j == 3 then (some ⟨perm0,base147⟩) else if k.j == 5 then (some ⟨perm0,base148⟩) else if k.j == 6 then (some ⟨perm0,base149⟩) else none) else if k.i == 5 then (if k.j == 3 then (some ⟨perm0,base144⟩) else if k.j == 5 then (some ⟨perm0,base145⟩) else if k.j == 6 then (some ⟨perm0,base146⟩) else none) else if k.i == 6 then (if k.j == 3 then (some ⟨perm0,base150⟩) else if k.j == 5 then (some ⟨perm0,base151⟩) else if k.j == 6 then (some ⟨perm0,base152⟩) else none) else none) else if k.c == 5 then (if k.i == 4 then (if k.j == 3 then (some ⟨perm0,base138⟩) else if k.j == 4 then (some ⟨perm0,base139⟩) else if k.j == 6 then (some ⟨perm0,base140⟩) else none) else if k.i == 5 then (if k.j == 3 then (some ⟨perm0,base135⟩) else if k.j == 4 then (some ⟨perm0,base136⟩) else if k.j == 6 then (some ⟨perm0,base137⟩) else none) else if k.i == 6 then (if k.j == 3 then (some ⟨perm0,base141⟩) else if k.j == 4 then (some ⟨perm0,base142⟩) else if k.j == 6 then (some ⟨perm0,base143⟩) else none) else none) else if k.c == 6 then (if k.i == 4 then (if k.j == 3 then (some ⟨perm0,base156⟩) else if k.j == 4 then (some ⟨perm0,base158⟩) else if k.j == 5 then (some ⟨perm0,base157⟩) else none) else if k.i == 5 then (if k.j == 3 then (some ⟨perm0,base153⟩) else if k.j == 4 then (some ⟨perm0,base155⟩) else if k.j == 5 then (some ⟨perm0,base154⟩) else none) else if k.i == 6 then (if k.j == 3 then (some ⟨perm0,base159⟩) else if k.j == 4 then (some ⟨perm0,base161⟩) else if k.j == 5 then (some ⟨perm0,base160⟩) else none) else none) else none) else if k.b == 4 then (if k.c == 3 then (if k.i == 3 then (if k.j == 4 then (some ⟨perm1,base147⟩) else if k.j == 5 then (some ⟨perm1,base144⟩) else if k.j == 6 then (some ⟨perm1,base150⟩) else none) else if k.i == 5 then (if k.j == 4 then (some ⟨perm1,base148⟩) else if k.j == 5 then (some ⟨perm1,base145⟩) else if k.j == 6 then (some ⟨perm1,base151⟩) else none) else if k.i == 6 then (if k.j == 4 then (some ⟨perm1,base149⟩) else if k.j == 5 then (some ⟨perm1,base146⟩) else if k.j == 6 then (some ⟨perm1,base152⟩) else none) else none) else if k.c == 5 then (if k.i == 3 then (if k.j == 3 then (some ⟨perm1,base162⟩) else if k.j == 4 then (some ⟨perm1,base165⟩) else if k.j == 6 then (some ⟨perm1,base176⟩) else none) else if k.i == 5 then (if k.j == 3 then (some ⟨perm1,base163⟩) else if k.j == 4 then (if k.h == 0 then none else if k.h == 3 then (if k.l == 10 then (some ⟨perm1,base167⟩) else if k.l == 11 then (some ⟨perm1,base166⟩) else if k.l == 12 then (some ⟨perm1,base168⟩) else none) else if k.h == 6 then (if k.l == 10 then (some ⟨perm1,base173⟩) else if k.l == 11 then (some ⟨perm1,base172⟩) else if k.l == 12 then (some ⟨perm1,base174⟩) else none) else if k.h == 7 then (if k.l == 10 then (some ⟨perm1,base170⟩) else if k.l == 11 then (some ⟨perm1,base169⟩) else if k.l == 12 then (some ⟨perm1,base171⟩) else none) else none) else if k.j == 6 then (some ⟨perm1,base177⟩) else none) else if k.i == 6 then (if k.j == 3 then (some ⟨perm1,base164⟩) else if k.j == 4 then (some ⟨perm1,base175⟩) else if k.j == 6 then (some ⟨perm1,base178⟩) else none) else none) else if k.c == 6 then (if k.i == 3 then (if k.j == 3 then (some ⟨perm0,base188⟩) else if k.j == 4 then (some ⟨perm0,base190⟩) else if k.j == 5 then (some ⟨perm0,base189⟩) else none) else if k.i == 5 then (if k.j == 3 then (some ⟨perm0,base191⟩) else if k.j == 4 then (some ⟨perm0,base193⟩) else if k.j == 5 then (some ⟨perm0,base192⟩) else none) else if k.i == 6 then (if k.j == 3 then (some ⟨perm0,base194⟩) else if k.j == 4 then (some ⟨perm0,base196⟩) else if k.j == 5 then (some ⟨perm0,base195⟩) else none) else none) else none) else if k.b == 5 then (if k.c == 3 then (if k.i == 3 then (if k.j == 4 then (some ⟨perm1,base138⟩) else if k.j == 5 then (some ⟨perm1,base135⟩) else if k.j == 6 then (some ⟨perm1,base141⟩) else none) else if k.i == 4 then (if k.j == 4 then (some ⟨perm1,base139⟩) else if k.j == 5 then (some ⟨perm1,base136⟩) else if k.j == 6 then (some ⟨perm1,base142⟩) else none) else if k.i == 6 then (if k.j == 4 then (some ⟨perm1,base140⟩) else if k.j == 5 then (some ⟨perm1,base137⟩) else if k.j == 6 then (some ⟨perm1,base143⟩) else none) else none) else if k.c == 4 then (if k.i == 3 then (if k.j == 3 then (some ⟨perm0,base162⟩) else if k.j == 5 then (some ⟨perm0,base163⟩) else if k.j == 6 then (some ⟨perm0,base164⟩) else none) else if k.i == 4 then (if k.j == 3 then (some ⟨perm0,base165⟩) else if k.j == 5 then (if k.h == 0 then none else if k.h == 3 then (if k.l == 10 then (some ⟨perm0,base166⟩) else if k.l == 11 then (some ⟨perm0,base167⟩) else if k.l == 12 then (some ⟨perm0,base168⟩) else none) else if k.h == 6 then (if k.l == 10 then (some ⟨perm0,base172⟩) else if k.l == 11 then (some ⟨perm0,base173⟩) else if k.l == 12 then (some ⟨perm0,base174⟩) else none) else if k.h == 7 then (if k.l == 10 then (some ⟨perm0,base169⟩) else if k.l == 11 then (some ⟨perm0,base170⟩) else if k.l == 12 then (some ⟨perm0,base171⟩) else none) else none) else if k.j == 6 then (some ⟨perm0,base175⟩) else none) else if k.i == 6 then (if k.j == 3 then (some ⟨perm0,base176⟩) else if k.j == 5 then (some ⟨perm0,base177⟩) else if k.j == 6 then (some ⟨perm0,base178⟩) else none) else none) else if k.c == 6 then (if k.i == 3 then (if k.j == 3 then (some ⟨perm0,base179⟩) else if k.j == 4 then (some ⟨perm0,base181⟩) else if k.j == 5 then (some ⟨perm0,base180⟩) else none) else if k.i == 4 then (if k.j == 3 then (some ⟨perm0,base182⟩) else if k.j == 4 then (some ⟨perm0,base184⟩) else if k.j == 5 then (some ⟨perm0,base183⟩) else none) else if k.i == 6 then (if k.j == 3 then (some ⟨perm0,base185⟩) else if k.j == 4 then (some ⟨perm0,base187⟩) else if k.j == 5 then (some ⟨perm0,base186⟩) else none) else none) else none) else if k.b == 6 then (if k.c == 3 then (if k.i == 3 then (if k.j == 4 then (some ⟨perm1,base156⟩) else if k.j == 5 then (some ⟨perm1,base153⟩) else if k.j == 6 then (some ⟨perm1,base159⟩) else none) else if k.i == 4 then (if k.j == 4 then (some ⟨perm1,base158⟩) else if k.j == 5 then (some ⟨perm1,base155⟩) else if k.j == 6 then (some ⟨perm1,base161⟩) else none) else if k.i == 5 then (if k.j == 4 then (some ⟨perm1,base157⟩) else if k.j == 5 then (some ⟨perm1,base154⟩) else if k.j == 6 then (some ⟨perm1,base160⟩) else none) else none) else if k.c == 4 then (if k.i == 3 then (if k.j == 3 then (some ⟨perm1,base188⟩) else if k.j == 5 then (some ⟨perm1,base191⟩) else if k.j == 6 then (some ⟨perm1,base194⟩) else none) else if k.i == 4 then (if k.j == 3 then (some ⟨perm1,base190⟩) else if k.j == 5 then (some ⟨perm1,base193⟩) else if k.j == 6 then (some ⟨perm1,base196⟩) else none) else if k.i == 5 then (if k.j == 3 then (some ⟨perm1,base189⟩) else if k.j == 5 then (some ⟨perm1,base192⟩) else if k.j == 6 then (some ⟨perm1,base195⟩) else none) else none) else if k.c == 5 then (if k.i == 3 then (if k.j == 3 then (some ⟨perm1,base179⟩) else if k.j == 4 then (some ⟨perm1,base182⟩) else if k.j == 6 then (some ⟨perm1,base185⟩) else none) else if k.i == 4 then (if k.j == 3 then (some ⟨perm1,base181⟩) else if k.j == 4 then (some ⟨perm1,base184⟩) else if k.j == 6 then (some ⟨perm1,base187⟩) else none) else if k.i == 5 then (if k.j == 3 then (some ⟨perm1,base180⟩) else if k.j == 4 then (some ⟨perm1,base183⟩) else if k.j == 6 then (some ⟨perm1,base186⟩) else none) else none) else none) else none)

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 64000 in
theorem verified : sectionOK pick 7 7 = true := by decide +kernel
end EFL13M33Three.Outside.Regular.Cost127.EA77
