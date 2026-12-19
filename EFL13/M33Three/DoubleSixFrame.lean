module
public import EFL13.M33Three.TenLinkedAdvance
public import EFL13.M33Three.DoubleSixFirst
public import EFL13.M33Three.DoubleSixSplit
public import EFL13.M33Three.DoubleSix.D6N0
public import EFL13.M33Three.DoubleSix.D6N1
public import EFL13.M33Three.DoubleSix.D6N2
public import EFL13.M33Three.DoubleSix.D6N3
public import EFL13.M33Three.DoubleSix.D6N4
@[expose] public section

namespace EFL13M33Three.DoubleSix
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars Outside TenTwo Finset
open LinkedStar (Located)
def Frame (Q : Family) (a b : Fin 13) (s : State) : Prop :=
  ∃ σ : Equiv.Perm (Fin 13), σ a=0 ∧ σ b=1 ∧
  permFamily σ (fan Q a ∪ fan Q b) = decoded (s.1++s.2)

private theorem full {Q : Family} {a b : Fin 13} {T : Line}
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
private theorem red6 : red (n:=5) (by decide) = decoded s6_0_0.1 := by decide +kernel
theorem norm {Q : Family} (lin : Linear Q) (t : count Q 3 = 13)
    {a b : Fin 13} (h : OrderedHubs Q a b) (da : degree Q a=6) (db : degree Q b=6) :
    ∃ s ∈ layer6_5, Frame Q a b s := by
  obtain ⟨T,ht,c,ac,bc,form,_⟩ := linked_split13 lin t h
  have atT : a ∈ T := form ▸ mem_insert_self _ _
  have btT : b ∈ T := form ▸ mem_insert_of_mem (mem_insert_self _ _)
  have sizeB : ((fan Q b).erase T).card=5 := by
    rw [card_erase_of_mem (mem_filter.mpr ⟨ht,btT⟩ : T ∈ fan Q b)]
    change degree Q b - 1 = _
    rw [db]
  obtain ⟨σ,sa,sb,_,red⟩ := first lin h.1 ac bc (form ▸ ht) (n:=5) da (by decide)
  have p0 : Located Q a b T 0 s6_0_0 := ⟨σ,sa,sb,red.trans red6,∅,empty_subset _,rfl,by simp [permFamily,decoded,s6_0_0]⟩
  have h0 : s6_0_0 ∈ layer6_0 := by simp [layer6_0]
  obtain ⟨z1,h1,p1⟩ := LinkedStar.advance lin h.1 ht atT btT (n:=0) (by omega) p0 (stepD6N0 _ h0)
  obtain ⟨z2,h2,p2⟩ := LinkedStar.advance lin h.1 ht atT btT (n:=1) (by omega) p1 (stepD6N1 _ h1)
  obtain ⟨z3,h3,p3⟩ := LinkedStar.advance lin h.1 ht atT btT (n:=2) (by omega) p2 (stepD6N2 _ h2)
  obtain ⟨z4,h4,p4⟩ := LinkedStar.advance lin h.1 ht atT btT (n:=3) (by omega) p3 (stepD6N3 _ h3)
  obtain ⟨z5,h5,p5⟩ := LinkedStar.advance lin h.1 ht atT btT (n:=4) (by omega) p4 (stepD6N4 _ h4)
  exact ⟨_,h5,full (mem_filter.mpr ⟨ht,atT⟩) (by rw [sizeB]; exact p5)⟩
end EFL13M33Three.DoubleSix
