module
public import EFL13.M33Three.QuadNineBridge8
public import EFL13.M33Three.QuadNineCuts8
public import EFL13.M33Three.QuadNineStrips
public import EFL13.M33Three.QuadNineRowBook
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Z734
open Finset LL Route8
set_option maxHeartbeats 8200000
set_option maxRecDepth 16384
def roots : Rep := [100, 176, 200, 259, 296, 336, 388]
def T : Finset Line := {{2,5,6},{4,5,7},{3,6,7},{0,1,8},{3,5,8},{4,6,8},{2,7,8}}
def ink (m : ℕ) : ℕ :=
  if m == 100 then 0x0 else
  if m == 176 then 0x0 else
  if m == 200 then 0x0 else
  if m == 259 then 0x0 else
  if m == 296 then 0x0 else
  if m == 336 then 0x0 else
  if m == 388 then 0x0 else
  if m == 5 then 0x0 else
  if m == 6 then 0x0 else
  if m == 9 then 0x0 else
  if m == 10 then 0x0 else
  if m == 12 then 0x0 else
  if m == 17 then 0x0 else
  if m == 18 then 0x0 else
  if m == 20 then 0x0 else
  if m == 24 then 0x0 else
  if m == 33 then 0x0 else
  if m == 34 then 0x0 else
  if m == 65 then 0x0 else
  if m == 66 then 0x0 else
  if m == 129 then 0x0 else
  if m == 130 then 0x0 else
  if m == 1 then 0x0 else
  if m == 2 then 0x0 else
  if m == 4 then 0x0 else
  if m == 8 then 0x0 else
  if m == 16 then 0x0 else
  if m == 32 then 0x0 else
  if m == 64 then 0x0 else
  if m == 128 then 0x0 else
  if m == 256 then 0x0 else
  0
def D : Board := ⟨0,ink⟩
theorem ls : Listed T roots := by unfold Listed; decide +kernel
theorem tr : ∀ M ∈ T, M.card = 3 := by
  intro M h
  simp only [T,mem_insert,mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem ok : check roots D = true := by decide +kernel
theorem free : seals roots D = true := by decide +kernel
def rs0 : List Ticket := [
  (0x0,0,0x0)]
theorem exact0 : bunch roots D 0 = rs0 := by
  apply eq_of_beq
  decide +kernel
def rs1 : List Ticket := [
  (0x400000000000000000000000000000000,1,0x0),
  (0x200000000000000000000000000000000,1,0x0),
  (0x40000000000000000,1,0x0),
  (0x20000000000000000,1,0x0),
  (0x400000000,1,0x0),
  (0x200000000,1,0x0),
  (0x1000000,1,0x0),
  (0x100000,1,0x0),
  (0x40000,1,0x0),
  (0x20000,1,0x0),
  (0x1000,1,0x0),
  (0x400,1,0x0),
  (0x200,1,0x0),
  (0x40,1,0x0),
  (0x20,1,0x0)]
theorem exact1 : bunch roots D 1 = rs1 := Book.bunch_book Book.fit1 (by decide +kernel)
def rs2 : List Ticket := [
  (0x200000000000000040000000000000000,2,0x0),
  (0x400000000000000020000000000000000,2,0x0),
  (0x200000000000000000000000400000000,2,0x0),
  (0x400000000000000000000000200000000,2,0x0),
  (0x400000000000000000000000001000000,2,0x0),
  (0x200000000000000000000000001000000,2,0x0),
  (0x400000000000000000000000000100000,2,0x0),
  (0x200000000000000000000000000100000,2,0x0),
  (0x200000000000000000000000000040000,2,0x0),
  (0x400000000000000000000000000020000,2,0x0),
  (0x400000000000000000000000000001000,2,0x0),
  (0x200000000000000000000000000001000,2,0x0),
  (0x200000000000000000000000000000400,2,0x0),
  (0x400000000000000000000000000000200,2,0x0),
  (0x200000000000000000000000000000040,2,0x0),
  (0x400000000000000000000000000000020,2,0x0),
  (0x20000000400000000,2,0x0),
  (0x40000000200000000,2,0x0),
  (0x40000000001000000,2,0x0),
  (0x20000000001000000,2,0x0),
  (0x40000000000100000,2,0x0),
  (0x20000000000100000,2,0x0),
  (0x20000000000040000,2,0x0),
  (0x40000000000020000,2,0x0),
  (0x40000000000001000,2,0x0),
  (0x20000000000001000,2,0x0),
  (0x20000000000000400,2,0x0),
  (0x40000000000000200,2,0x0),
  (0x20000000000000040,2,0x0),
  (0x40000000000000020,2,0x0),
  (0x401000000,2,0x0),
  (0x201000000,2,0x0),
  (0x400100000,2,0x0),
  (0x200100000,2,0x0),
  (0x200040000,2,0x0),
  (0x400020000,2,0x0),
  (0x400001000,2,0x0),
  (0x200001000,2,0x0),
  (0x200000400,2,0x0),
  (0x400000200,2,0x0),
  (0x200000040,2,0x0),
  (0x400000020,2,0x0),
  (0x41000,2,0x0),
  (0x100400,2,0x0),
  (0x1000040,2,0x0),
  (0x21000,2,0x0),
  (0x100200,2,0x0),
  (0x1000020,2,0x0),
  (0x20400,2,0x0),
  (0x40200,2,0x0),
  (0x20040,2,0x0),
  (0x40020,2,0x0),
  (0x240,2,0x0),
  (0x420,2,0x0)]
theorem exact2 : bunch roots D 2 = rs2 := Book.bunch_book Book.fit2 (by decide +kernel)
def rs3 : List Ticket := [
  (0x200000000000000040000000001000000,3,0x0),
  (0x400000000000000020000000001000000,3,0x0),
  (0x200000000000000040000000000100000,3,0x0),
  (0x400000000000000020000000000100000,3,0x0),
  (0x200000000000000040000000000001000,3,0x0),
  (0x400000000000000020000000000001000,3,0x0),
  (0x200000000000000000000000401000000,3,0x0),
  (0x400000000000000000000000201000000,3,0x0),
  (0x200000000000000000000000400100000,3,0x0),
  (0x400000000000000000000000200100000,3,0x0),
  (0x200000000000000000000000400001000,3,0x0),
  (0x400000000000000000000000200001000,3,0x0),
  (0x200000000000000000000000000041000,3,0x0),
  (0x200000000000000000000000000100400,3,0x0),
  (0x200000000000000000000000001000040,3,0x0),
  (0x400000000000000000000000000021000,3,0x0),
  (0x400000000000000000000000000100200,3,0x0),
  (0x400000000000000000000000001000020,3,0x0),
  (0x20000000401000000,3,0x0),
  (0x40000000201000000,3,0x0),
  (0x20000000400100000,3,0x0),
  (0x40000000200100000,3,0x0),
  (0x20000000400001000,3,0x0),
  (0x40000000200001000,3,0x0),
  (0x20000000000041000,3,0x0),
  (0x20000000000100400,3,0x0),
  (0x20000000001000040,3,0x0),
  (0x40000000000021000,3,0x0),
  (0x40000000000100200,3,0x0),
  (0x40000000001000020,3,0x0),
  (0x200041000,3,0x0),
  (0x200100400,3,0x0),
  (0x201000040,3,0x0),
  (0x400021000,3,0x0),
  (0x400100200,3,0x0),
  (0x401000020,3,0x0)]
theorem exact3 : bunch roots D 3 = rs3 := Book.bunch_book Book.fit3 (by decide +kernel)
def rs4 : List Ticket := [
]
theorem exact4 : bunch roots D 4 = rs4 := Book.bunch_book Book.fit4 (by decide +kernel)
def B : Piles := fun i => if i = 0 then rs0 else if i = 1 then rs1 else if i = 2 then rs2 else if i = 3 then rs3 else if i = 4 then rs4 else []
theorem table : Table8 7 roots D B := by
  intro i h
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl|rfl|rfl|rfl|rfl
  · exact exact0.symm
  · exact exact1.symm
  · exact exact2.symm
  · exact exact3.symm
  · exact exact4.symm
def available := trim8 7 B
theorem cut3_0 : part8 available 12 (full D) 3 0 36 = true := Strips.even_strips rfl (by decide +kernel)
theorem last3 : later8 available 12 (full D) 3 36 = true := by decide +kernel
theorem all3 : later8 available 12 (full D) 3 0 = true :=
  (through8 0 36 cut3_0 last3)
theorem last4 : later8 available 12 (full D) 4 0 = true := by decide +kernel
theorem all4 : later8 available 12 (full D) 4 0 = true :=
  last4
theorem checked : flow 4 4 12 available (full D) = true := by
  apply done8
  intro j hj
  rw [show maxima 4 4 12 = [3, 4] by decide +kernel] at hj
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl | rfl
  · exact all3
  · exact all4
theorem solved : Bank8 7 roots :=
  certify8 ls ok free table checked (by decide +kernel) tr
end EFL13M33Three.QuadNine.Stripe3.Z734
