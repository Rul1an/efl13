module
public import EFL13.M33Three.TenLinkedGrowth.D5N0
public import EFL13.M33Three.TenLinkedGrowth.D5N1
public import EFL13.M33Three.TenLinkedGrowth.D5N2
public import EFL13.M33Three.TenLinkedGrowth.D5N3
public import EFL13.M33Three.DoubleSixFrame
public import EFL13.M33Three.AnyTripleSplit
@[expose] public section
namespace EFL13M33Three.DoubleSix
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars Outside TenTwo Finset
open TenLinkedGrowth
open LinkedStar (Located)
private theorem fillBoth {Q : Family} {a b : Fin 13} {T : Line}
    (ht : T ∈ fan Q a) {s : State} (pos : Located Q a b T ((fan Q b).erase T).card s) : Frame Q a b s := by
  obtain ⟨σ,sa,sb,red,B,sub,num,blue⟩ := pos
  have eq : B=(fan Q b).erase T := eq_of_subset_of_card_le sub num.ge
  subst B
  have unionEq : fan Q a ∪ fan Q b = fan Q a ∪ (fan Q b).erase T := by
    ext L
    by_cases v : L=T
    · subst L
      simp [ht]
    · simp [v]
  refine ⟨σ,sa,sb,?_⟩
  rw [unionEq,TenSlots.append_decode,← red,← blue]
  exact image_union _ _
private theorem redBoth : red (n:=4) (by decide) = decoded s5_0_0.1 := by decide +kernel
theorem normAnyBoth {Q : Family} (lin : Linear Q)
    {a b : Fin 13} (h : OrderedHubs Q a b) (da : degree Q a=5) (db : degree Q b=5) :
    ∃ s ∈ layer5_4, Frame Q a b s := by
  obtain ⟨T,ht,c,ac,bc,form,_⟩ := linked_split_any lin h
  have atT : a ∈ T := form ▸ mem_insert_self _ _
  have btT : b ∈ T := form ▸ mem_insert_of_mem (mem_insert_self _ _)
  have sizeB : ((fan Q b).erase T).card=4 := by
    rw [card_erase_of_mem (mem_filter.mpr ⟨ht,btT⟩ : T ∈ fan Q b)]
    change degree Q b - 1 = _
    rw [db]
  obtain ⟨σ,sa,sb,_,red⟩ := first lin h.1 ac bc (form ▸ ht) (n:=4) da (by decide)
  have p0 : Located Q a b T 0 s5_0_0 := ⟨σ,sa,sb,red.trans redBoth,∅,empty_subset _,rfl,by simp [permFamily,decoded,s5_0_0]⟩
  have h0 : s5_0_0 ∈ layer5_0 := by simp [layer5_0]
  obtain ⟨z1,h1,p1⟩ := LinkedStar.advance lin h.1 ht atT btT (n:=0) (by omega) p0 (stepD5N0 _ h0)
  obtain ⟨z2,h2,p2⟩ := LinkedStar.advance lin h.1 ht atT btT (n:=1) (by omega) p1 (stepD5N1 _ h1)
  obtain ⟨z3,h3,p3⟩ := LinkedStar.advance lin h.1 ht atT btT (n:=2) (by omega) p2 (stepD5N2 _ h2)
  obtain ⟨z4,h4,p4⟩ := LinkedStar.advance lin h.1 ht atT btT (n:=3) (by omega) p3 (stepD5N3 _ h3)
  exact ⟨_,h4,fillBoth (mem_filter.mpr ⟨ht,atT⟩) (by rw [sizeB]; exact p4)⟩
end EFL13M33Three.DoubleSix
