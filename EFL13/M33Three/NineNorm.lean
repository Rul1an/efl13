module
public import EFL13.M33Three.NineRise
public import EFL13.M33Three.NineFrame
@[expose] public section
namespace EFL13M33Three.NineSplit
open EFL13Geometry EFL13Completion Finset BKW
open EFL13RankSixCatalogue EFL13M33Stars Outside Seven

theorem pin3 {a b c : Fin 13} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ∃ σ, Fix σ a b c := by
  let f := Equiv.swap a (10 : Fin 13)
  let g := f.trans (Equiv.swap (f b) 11)
  let h := g.trans (Equiv.swap (g c) 12)
  have fa : f a = 10 := Equiv.swap_apply_left _ _
  have ga : g a = 10 := by
    change Equiv.swap (f b) 11 (f a) = 10
    rw [Equiv.swap_apply_of_ne_of_ne (f.injective.ne ab) (by rw [fa];decide),fa]
  have gb : g b = 11 := Equiv.swap_apply_left _ _
  refine ⟨h,?_,?_,Equiv.swap_apply_left _ _⟩
  · change Equiv.swap (g c) 12 (g a) = 10
    rw [Equiv.swap_apply_of_ne_of_ne (g.injective.ne ac) (by rw [ga];decide),ga]
  change Equiv.swap (g c) 12 (g b) = 11
  rw [Equiv.swap_apply_of_ne_of_ne (g.injective.ne bc) (by rw [gb];decide),gb]

def fixed9 (Q : Family) (T : Line) (a : Fin 13) := away Q T ∪ (fan Q a).erase T

theorem norm {layer : Layer} (nf : NF 2 4 layer) {Q : Family} (lin : Linear Q)
    (t : count Q 3 = 13) {a b c : Fin 13} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    {T : Line} (eq : T = {a,b,c}) (ht : T ∈ tri Q)
    (da : degree Q a = 5) (db : degree Q b = 4) (dc : degree Q c = 4) :
    AtLayer a b c (fixed9 Q T a) layer := by
  have ha : a ∈ T := by simp [eq]
  have hb : b ∈ T := by simp [eq]
  have hc : c ∈ T := by simp [eq]
  have size := hits_exact lin ht
  have sum : ∑ p ∈ T, degree Q p = 13 := by simp [eq,ab,ac,bc,da,db,dc]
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
