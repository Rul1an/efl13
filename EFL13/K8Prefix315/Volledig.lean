module
public import EFL13.Rank5Local.K8Matchings
public import EFL13.K8Prefix315.K8P00
public import EFL13.K8Prefix315.K8P01
public import EFL13.K8Prefix315.K8P02
public import EFL13.K8Prefix315.K8P03
public import EFL13.K8Prefix315.K8P04
public import EFL13.K8Prefix315.K8P05
public import EFL13.K8Prefix315.K8P06
public import EFL13.K8Prefix315.K8P07
public import EFL13.K8Prefix315.K8P08
public import EFL13.K8Prefix315.K8P09
public import EFL13.K8Prefix315.K8P10
public import EFL13.K8Prefix315.K8P11
public import EFL13.K8Prefix315.K8P12
public import EFL13.K8Prefix315.K8P13
public import EFL13.K8Prefix315.K8P14
public import EFL13.K8Prefix315.K8P15
public import EFL13.K8Prefix315.K8P16
public import EFL13.K8Prefix315.K8P17
public import EFL13.K8Prefix315.K8P18
public import EFL13.K8Prefix315.K8P19
public import EFL13.K8Prefix315.K8P20
public import EFL13.K8Prefix315.K8P21
public import EFL13.K8Prefix315.K8P22
public import EFL13.K8Prefix315.K8P23
public import EFL13.K8Prefix315.K8P24
public import EFL13.K8Prefix315.K8P25
public import EFL13.K8Prefix315.K8P26
public import EFL13.K8Prefix315.K8P27
public import EFL13.K8Prefix315.K8P28
public import EFL13.K8Prefix315.K8P29
public import EFL13.K8Prefix315.K8P30
public import EFL13.K8Prefix315.K8P31
@[expose] public section
namespace EFLK8Prefix315
open Finset EFLK8Packing EFLK8Rows EFLK8Rows.Matchings EFLMask
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000
def present : List Nat := K8P00.table.map Prod.fst ++ (K8P01.table.map Prod.fst ++ (K8P02.table.map Prod.fst ++ (K8P03.table.map Prod.fst ++ (K8P04.table.map Prod.fst ++ (K8P05.table.map Prod.fst ++ (K8P06.table.map Prod.fst ++ (K8P07.table.map Prod.fst ++ (K8P08.table.map Prod.fst ++ (K8P09.table.map Prod.fst ++ (K8P10.table.map Prod.fst ++ (K8P11.table.map Prod.fst ++ (K8P12.table.map Prod.fst ++ (K8P13.table.map Prod.fst ++ (K8P14.table.map Prod.fst ++ (K8P15.table.map Prod.fst ++ (K8P16.table.map Prod.fst ++ (K8P17.table.map Prod.fst ++ (K8P18.table.map Prod.fst ++ (K8P19.table.map Prod.fst ++ (K8P20.table.map Prod.fst ++ (K8P21.table.map Prod.fst ++ (K8P22.table.map Prod.fst ++ (K8P23.table.map Prod.fst ++ (K8P24.table.map Prod.fst ++ (K8P25.table.map Prod.fst ++ (K8P26.table.map Prod.fst ++ (K8P27.table.map Prod.fst ++ (K8P28.table.map Prod.fst ++ (K8P29.table.map Prod.fst ++ (K8P30.table.map Prod.fst ++ (K8P31.table.map Prod.fst)))))))))))))))))))))))))))))))
def gate (B : Matching) : Bool := decide (2 ≤ B.card ∧ Disjoint B (decode 28 132) ∧
  Disjoint B (decode 28 258) ∧ Disjoint B (decode 28 8193))
theorem filter_ok : catalogue.all (fun B => !gate B || present.contains (mask B)) = true := by decide +kernel
theorem all_coloured (n : Nat) (ok : Admissible [132,258,8193,n]) : EFL13Completion.Colorable (family [132,258,8193,n]) := by
  let ms := [132,258,8193,n]
  let B := bits ms 3
  have last : B = decode 28 n := rfl
  have wide : 2 ≤ B.card := by
    have sz : (bits ms 2).card = 2 := by change (decode 28 8193).card = 2; decide +kernel
    exact sz ▸ ok.sorted (show (2 : Fin 4) ≤ 3 by decide)
  have legal : gate B = true := by
    apply decide_eq_true
    exact ⟨wide,ok.separate 3 0 (by decide),ok.separate 3 1 (by decide),ok.separate 3 2 (by decide)⟩
  have h := List.all_eq_true.mp filter_ok B (covers ms ok 3)
  have less : n < 2^28 := ok.bounded 3
  rw [legal] at h
  have member : n ∈ present := by simpa [last,mask_decode less] using h
  simp only [present,List.mem_append] at member
  rcases member with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact K8P00.colourable n h
  · exact K8P01.colourable n h
  · exact K8P02.colourable n h
  · exact K8P03.colourable n h
  · exact K8P04.colourable n h
  · exact K8P05.colourable n h
  · exact K8P06.colourable n h
  · exact K8P07.colourable n h
  · exact K8P08.colourable n h
  · exact K8P09.colourable n h
  · exact K8P10.colourable n h
  · exact K8P11.colourable n h
  · exact K8P12.colourable n h
  · exact K8P13.colourable n h
  · exact K8P14.colourable n h
  · exact K8P15.colourable n h
  · exact K8P16.colourable n h
  · exact K8P17.colourable n h
  · exact K8P18.colourable n h
  · exact K8P19.colourable n h
  · exact K8P20.colourable n h
  · exact K8P21.colourable n h
  · exact K8P22.colourable n h
  · exact K8P23.colourable n h
  · exact K8P24.colourable n h
  · exact K8P25.colourable n h
  · exact K8P26.colourable n h
  · exact K8P27.colourable n h
  · exact K8P28.colourable n h
  · exact K8P29.colourable n h
  · exact K8P30.colourable n h
  · exact K8P31.colourable n h
end EFLK8Prefix315
