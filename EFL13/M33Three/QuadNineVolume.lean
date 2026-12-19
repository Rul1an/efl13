module
public import EFL13.M33Three.PairAbsorption
public import EFL13.M33Three.FiveExtend13
@[expose] public section
namespace EFLFan.Volume
open Finset
set_option maxHeartbeats 4800000
variable {V : Type} [DecidableEq V] [Fintype V] {H F : Edges V}
def Linear (A : Edges V) := ∀ M ∈ A, ∀ N ∈ A, M ≠ N → (M ∩ N).card ≤ 1
def load (H : Edges V) (x : V) := ∑ M ∈ atPt H x, (M.card - 1)

theorem load_lt (lin : Linear H) (x : V) : load H x < Fintype.card V := by
  let f := fun M : Finset V => M.erase x
  have sep : (↑(atPt H x) : Set (Finset V)).PairwiseDisjoint f := by
    intro M hm N hn ne
    obtain ⟨m,xm⟩ := mem_filter.mp hm
    obtain ⟨n,xn⟩ := mem_filter.mp hn
    refine disjoint_left.mpr ?_
    intro z zm zn
    exact (mem_erase.mp zm).1 (card_le_one.mp (lin M m N n ne) z
      (mem_inter.mpr ⟨(mem_erase.mp zm).2,(mem_erase.mp zn).2⟩) x (mem_inter.mpr ⟨xm,xn⟩))
  have sub : (atPt H x).biUnion f ⊆ univ.erase x := by
    intro y h
    obtain ⟨M,_,m⟩ := mem_biUnion.mp h
    exact mem_erase.mpr ⟨(mem_erase.mp m).1,mem_univ _⟩
  have le := card_le_card sub
  rw [card_biUnion sep,card_erase_of_mem (mem_univ x),card_univ] at le
  have eq : load H x = ∑ M ∈ atPt H x, (f M).card := by
    apply sum_congr rfl
    intro M m
    exact (card_erase_of_mem (mem_filter.mp m).2).symm
  have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
  omega

omit [Fintype V] in
theorem twice (big : ∀ M ∈ H, 3 ≤ M.card) (x : V) :
    2 * (atPt H x).card ≤ load H x := by
  have h : (∑ _M ∈ atPt H x, 2) ≤ load H x := by
    apply sum_le_sum
    intro M m
    have := big M (mem_filter.mp m).1
    omega
  simpa [sum_const,smul_eq_mul,Nat.mul_comm] using h

theorem budget (lin : Linear (H ∪ F)) (big : ∀ M ∈ H, 3 ≤ M.card) (sz : Pairs F)
    (x : V) : load H x + (atPt F x).card < Fintype.card V := by
  have dis : Disjoint (atPt H x) (atPt F x) := by
    refine disjoint_left.mpr ?_
    intro M m n
    have := big M (mem_filter.mp m).1
    have := sz M (mem_filter.mp n).1
    omega
  have p := load_lt lin x
  have eq : load F x = ∑ _M ∈ atPt F x, 1 := by
    apply sum_congr rfl
    intro M m
    rw [sz M (mem_filter.mp m).1]
  have join : atPt (H ∪ F) x = atPt H x ∪ atPt F x := filter_union _ _ _
  rw [load,join,sum_union dis] at p
  change load H x + load F x < _ at p
  simpa [eq] using p

end EFLFan.Volume
