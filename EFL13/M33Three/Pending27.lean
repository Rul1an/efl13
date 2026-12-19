module
public import EFL13.M33Three.Row
public import EFL13.M33Three.Roots2930
@[expose] public section
namespace EFL13M33Three
open EFL13Geometry EFL13Completion EFL13M33Stars
namespace EflAux0007
def r0 : List Nat := [2352, 4544, 7680, 257, 258, 260, 264, 768, 1280]
def r1 : List Nat := [2352, 4544, 7680, 268, 257, 258, 768, 1280]
def r2 : List Nat := [2352, 4544, 7680, 1288, 257, 258, 260, 768]
def r3 : List Nat := [2352, 4544, 7680, 268, 259, 768, 1280]
def r4 : List Nat := [2352, 4544, 7680, 268, 1282, 257, 768]
def r5 : List Nat := [2352, 4544, 7680, 1288, 772, 257, 258]
def r6 : List Nat := [2352, 4544, 7680, 268, 1282, 769]
def r7 : List Nat := [4152, 4544, 7680, 4097, 4098, 4100]
def r8 : List Nat := [4152, 4544, 7680, 4102, 4097]
def r9 : List Nat := [2104, 4544, 7680, 2049, 2050, 2052, 2112, 2176, 2304]
def r10 : List Nat := [2104, 4544, 7680, 2054, 2049, 2112, 2176, 2304]
def r11 : List Nat := [2104, 4544, 7680, 2308, 2049, 2050, 2112, 2176]
def r12 : List Nat := [2104, 4544, 7680, 2054, 2305, 2112, 2176]
def r13 : List Nat := [2104, 4544, 7680, 2308, 2178, 2049, 2112]
def r14 : List Nat := [2104, 4544, 7680, 2308, 2178, 2113]
def r15 : List Nat := [60, 4544, 7680, 4097, 4098, 4100, 4104, 4112, 4128]
def r16 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128]
def r17 : List Nat := [60, 4544, 7680, 4130, 4097, 4100, 4104, 4112]
def r18 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104]
def r19 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098]
def r20 : List Nat := [30, 480, 7680, 259, 34, 66, 130, 514, 1026, 2050, 4098]
end EflAux0007
open EflAux0007 (r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20)
private def r21 : List Nat := [30, 480, 7680, 4099, 34, 66, 130, 258, 514, 1026, 2050]
namespace EflAux0007
def r22 : List Nat := [30, 480, 7680, 4354, 3, 34, 66, 130, 514, 1026, 2050]
def r23 : List Nat := [30, 480, 7680, 259, 4226, 34, 66, 514, 1026, 2050]
end EflAux0007
open EflAux0007 (r22 r23)
private def r24 : List Nat := [30, 480, 7680, 4099, 2306, 34, 66, 130, 514, 1026]
namespace EflAux0007
def r25 : List Nat := [30, 480, 7680, 4354, 2178, 3, 34, 66, 514, 1026]
def r26 : List Nat := [30, 480, 7680, 259, 4226, 2114, 34, 514, 1026]
end EflAux0007
open EflAux0007 (r25 r26)
private def r27 : List Nat := [30, 480, 7680, 4099, 2306, 1154, 34, 66, 514]
namespace EflAux0007
def r28 : List Nat := [30, 480, 7680, 4354, 2178, 1090, 3, 34, 514]
end EflAux0007
open EflAux0007 (r28)
private def r29 : List Nat := [30, 480, 7680, 259, 4226, 2114, 1058, 514]
private def r30 : List Nat := [30, 480, 7680, 4099, 2306, 1154, 578, 34]
namespace EflAux0007
def r31 : List Nat := [30, 480, 7680, 4354, 2178, 1090, 546, 3]
end EflAux0007
open EflAux0007 (r31)
def pending27 : List (List Nat) := [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r22, r23, r25, r26, r28, r31]
private theorem geom20 : decoded r20 = Aliases.fixed20 := by decide +kernel
private theorem geom21 : decoded r21 = Aliases.fixed21 := by decide +kernel
private theorem geom23 : decoded r23 = Aliases.fixed23 := by decide +kernel
private theorem geom24 : decoded r24 = Aliases.fixed24 := by decide +kernel
private theorem geom26 : decoded r26 = Aliases.fixed26 := by decide +kernel
private theorem geom27 : decoded r27 = Aliases.fixed27 := by decide +kernel
private theorem geom29 : decoded r29 = Aliases.fixed29 := by decide +kernel
private theorem geom30 : decoded r30 = Aliases.fixed30 := by decide +kernel

private theorem partition (i : Fin 5) : (roots i).all (fun t =>
    pending27.contains t || t == r21 || t == r24 || t == r27 || t == r29 || t == r30) = true := by
  revert i
  decide +kernel

theorem after_two_roots (h : ∀ T ∈ pending27, CoreSol (decoded T))
    (Q : Family) (lin : Linear Q) (cover : Covers Q)
    (size : ∀ L ∈ Q, 2 ≤ L.card ∧ L.card ≤ 4) (q : count Q 4 = 3) : Colorable Q := by
  apply rank_four_three_quads _ Q lin cover size q
  intro i T ht
  have split := List.all_eq_true.mp (partition i) T ht
  simp only [Bool.or_eq_true,List.contains_iff_mem,beq_iff_eq] at split
  rcases split with (((((inside|rfl)|rfl)|rfl)|rfl)|rfl)
  · exact h _ inside
  · rw [geom21]
    apply Aliases.root21
    rw [← geom20]
    exact h _ (by decide +kernel : r20 ∈ pending27)
  · rw [geom24]
    apply Aliases.root24
    rw [← geom23]
    exact h _ (by decide +kernel : r23 ∈ pending27)
  · rw [geom27]
    apply Aliases.root27
    rw [← geom26]
    exact h _ (by decide +kernel : r26 ∈ pending27)
  · rw [geom29]
    exact closed29
  · rw [geom30]
    exact closed30

theorem pending27_count : pending27.length = 27 ∧ pending27.Nodup := by decide +kernel
end EFL13M33Three
