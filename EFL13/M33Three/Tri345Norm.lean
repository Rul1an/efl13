module
public import EFL13.M33Three.FourRepairCore
public import EFL13.M33Three.Tri345Deck
@[expose] public section
namespace EFL13M33Three.NineSplit
open EFL13Geometry EFL13Completion Finset BKW
open EFL13RankSixCatalogue EFL13M33Stars Outside Seven

theorem norm345 {layer : Layer} (nf : NF 3 4 layer) {Q : Family} (lin : Linear Q)
    (t : count Q 3 = 13) {a b c : Fin 13} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    {T : Line} (eq : T = {a,b,c}) (ht : T ∈ tri Q)
    (da : degree Q a = 5) (db : degree Q b = 4) (dc : degree Q c = 3) :
    AtLayer a b c (fixed9 Q T a) layer := by
  have ha : a ∈ T := by simp [eq]
  have hb : b ∈ T := by simp [eq]
  have hc : c ∈ T := by simp [eq]
  have size := hits_exact lin ht
  have sum : ∑ p ∈ T, degree Q p = 12 := by simp [eq,ab,ac,bc,da,db,dc]
  have inc : fixed9 Q T a ⊆ Q := by
    intro L h
    rcases mem_union.mp h with out|star
    · exact (mem_filter.mp (mem_filter.mp out).1).1
    exact (mem_filter.mp (mem_filter.mp (mem_erase.mp star).2).1).1
  apply nf a b c (pin3 ab ac bc) (away Q T) ((fan Q a).erase T)
  · omega
  · change (fan Q a).card = 5 at da
    rw [card_erase_of_mem (mem_filter.mpr ⟨ht,ha⟩),da]
  · intro L hl
    obtain ⟨l,dis⟩ := mem_filter.mp hl
    have avoid (x) (xt : x ∈ T) : x ∉ L := by
      intro xl
      have := card_pos.mpr (show (T ∩ L).Nonempty from ⟨x,mem_inter.mpr ⟨xt,xl⟩⟩)
      omega
    exact ⟨(mem_filter.mp l).2,avoid _ hb,avoid _ hc,by simp [avoid _ ha]⟩
  · intro L hl
    obtain ⟨ne,l⟩ := mem_erase.mp hl
    obtain ⟨x,al⟩ := mem_filter.mp l
    have dis := punctured_disjoint lin a (mem_filter.mp ht).1 (mem_filter.mp x).1 ha al ne.symm
    exact ⟨(mem_filter.mp x).2,
      fun bl => disjoint_left.mp dis (mem_erase.mpr ⟨ab.symm,hb⟩) (mem_erase.mpr ⟨ab.symm,bl⟩),
      fun cl => disjoint_left.mp dis (mem_erase.mpr ⟨ac.symm,hc⟩) (mem_erase.mpr ⟨ac.symm,cl⟩),
      by simp [al]⟩
  exact fun L hl M hm => lin L (inc hl) M (inc hm)
end EFL13M33Three.NineSplit

namespace EFL13M33Three.Tri345
open NineSplit EFL13Geometry EFL13Completion Finset BKW
open EFL13RankSixCatalogue EFL13M33Stars Outside Seven

def Catalogue7 (s : List Nat) :=
  ∃ (n : Nat) (d : Deck), (d.take 7).map Prod.fst = s ∧ fillOK s (d.drop 1) = true ∧
    ((d.drop 6).take 1).all (fun r => r.1.testBit 10) = true ∧ Both n d

end EFL13M33Three.Tri345
