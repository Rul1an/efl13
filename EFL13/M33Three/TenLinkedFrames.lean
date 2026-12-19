module
public import EFL13.M33Three.TenLinkedAdvance
public import EFL13.M33Three.TenLinkedGrowth.D3N0
public import EFL13.M33Three.TenLinkedGrowth.D3N1
public import EFL13.M33Three.TenLinkedGrowth.D4N0
public import EFL13.M33Three.TenLinkedGrowth.D4N1
public import EFL13.M33Three.TenLinkedGrowth.D4N2
public import EFL13.M33Three.TenLinkedGrowth.D5N0
public import EFL13.M33Three.TenLinkedGrowth.D5N1
public import EFL13.M33Three.TenLinkedGrowth.D5N2
public import EFL13.M33Three.TenLinkedGrowth.D5N3

@[expose] public section

namespace EFL13M33Three.TenLinkedGrowth
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars Outside TenTwo Finset
open LinkedStar (Located)
def roots : Nat → Nat → List State
  | 3,3 => layer3_2
  | 4,3 => layer4_2
  | 4,4 => layer4_3
  | 5,3 => layer5_2
  | 5,4 => layer5_3
  | 5,5 => layer5_4
  | _,_ => []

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
private theorem red3 : LinkedStar.red (n:=2) (by decide) = decoded s3_0_0.1 := by decide +kernel
private theorem red4 : LinkedStar.red (n:=3) (by decide) = decoded s4_0_0.1 := by decide +kernel
private theorem red5 : LinkedStar.red (n:=4) (by decide) = decoded s5_0_0.1 := by decide +kernel
private theorem frame33 {Q : Family} (lin : Linear Q) (t : count Q 3 = 10)
    {a b : Fin 13} (h : OrderedHubs Q a b) (da : degree Q a=3) (db : degree Q b=3) :
    ∃ s ∈ roots 3 3, Frame Q a b s := by
  obtain ⟨T,ht,c,ac,bc,form,_⟩ := linked_split lin t h
  have atT : a ∈ T := form ▸ mem_insert_self _ _
  have btT : b ∈ T := form ▸ mem_insert_of_mem (mem_insert_self _ _)
  have sizeB : ((fan Q b).erase T).card=2 := by
    rw [card_erase_of_mem (mem_filter.mpr ⟨ht,btT⟩ : T ∈ fan Q b)]
    change degree Q b - 1 = _
    rw [db]
  obtain ⟨σ,sa,sb,_,red⟩ := LinkedStar.first lin h.1 ac bc (form ▸ ht) (n:=2) da (by decide)
  have p0 : Located Q a b T 0 s3_0_0 := ⟨σ,sa,sb,red.trans red3,∅,empty_subset _,rfl,by simp [permFamily,decoded,s3_0_0]⟩
  have h0 : s3_0_0 ∈ layer3_0 := by simp [layer3_0]
  obtain ⟨z1,h1,p1⟩ := LinkedStar.advance lin h.1 ht atT btT (n:=0) (by omega) p0 (stepD3N0 _ h0)
  obtain ⟨z2,h2,p2⟩ := LinkedStar.advance lin h.1 ht atT btT (n:=1) (by omega) p1 (stepD3N1 _ h1)
  exact ⟨_,h2,full (mem_filter.mpr ⟨ht,atT⟩) (by rw [sizeB]; exact p2)⟩
private theorem frame43 {Q : Family} (lin : Linear Q) (t : count Q 3 = 10)
    {a b : Fin 13} (h : OrderedHubs Q a b) (da : degree Q a=4) (db : degree Q b=3) :
    ∃ s ∈ roots 4 3, Frame Q a b s := by
  obtain ⟨T,ht,c,ac,bc,form,_⟩ := linked_split lin t h
  have atT : a ∈ T := form ▸ mem_insert_self _ _
  have btT : b ∈ T := form ▸ mem_insert_of_mem (mem_insert_self _ _)
  have sizeB : ((fan Q b).erase T).card=2 := by
    rw [card_erase_of_mem (mem_filter.mpr ⟨ht,btT⟩ : T ∈ fan Q b)]
    change degree Q b - 1 = _
    rw [db]
  obtain ⟨σ,sa,sb,_,red⟩ := LinkedStar.first lin h.1 ac bc (form ▸ ht) (n:=3) da (by decide)
  have p0 : Located Q a b T 0 s4_0_0 := ⟨σ,sa,sb,red.trans red4,∅,empty_subset _,rfl,by simp [permFamily,decoded,s4_0_0]⟩
  have h0 : s4_0_0 ∈ layer4_0 := by simp [layer4_0]
  obtain ⟨z1,h1,p1⟩ := LinkedStar.advance lin h.1 ht atT btT (n:=0) (by omega) p0 (stepD4N0 _ h0)
  obtain ⟨z2,h2,p2⟩ := LinkedStar.advance lin h.1 ht atT btT (n:=1) (by omega) p1 (stepD4N1 _ h1)
  exact ⟨_,h2,full (mem_filter.mpr ⟨ht,atT⟩) (by rw [sizeB]; exact p2)⟩
private theorem frame44 {Q : Family} (lin : Linear Q) (t : count Q 3 = 10)
    {a b : Fin 13} (h : OrderedHubs Q a b) (da : degree Q a=4) (db : degree Q b=4) :
    ∃ s ∈ roots 4 4, Frame Q a b s := by
  obtain ⟨T,ht,c,ac,bc,form,_⟩ := linked_split lin t h
  have atT : a ∈ T := form ▸ mem_insert_self _ _
  have btT : b ∈ T := form ▸ mem_insert_of_mem (mem_insert_self _ _)
  have sizeB : ((fan Q b).erase T).card=3 := by
    rw [card_erase_of_mem (mem_filter.mpr ⟨ht,btT⟩ : T ∈ fan Q b)]
    change degree Q b - 1 = _
    rw [db]
  obtain ⟨σ,sa,sb,_,red⟩ := LinkedStar.first lin h.1 ac bc (form ▸ ht) (n:=3) da (by decide)
  have p0 : Located Q a b T 0 s4_0_0 := ⟨σ,sa,sb,red.trans red4,∅,empty_subset _,rfl,by simp [permFamily,decoded,s4_0_0]⟩
  have h0 : s4_0_0 ∈ layer4_0 := by simp [layer4_0]
  obtain ⟨z1,h1,p1⟩ := LinkedStar.advance lin h.1 ht atT btT (n:=0) (by omega) p0 (stepD4N0 _ h0)
  obtain ⟨z2,h2,p2⟩ := LinkedStar.advance lin h.1 ht atT btT (n:=1) (by omega) p1 (stepD4N1 _ h1)
  obtain ⟨z3,h3,p3⟩ := LinkedStar.advance lin h.1 ht atT btT (n:=2) (by omega) p2 (stepD4N2 _ h2)
  exact ⟨_,h3,full (mem_filter.mpr ⟨ht,atT⟩) (by rw [sizeB]; exact p3)⟩
private theorem frame53 {Q : Family} (lin : Linear Q) (t : count Q 3 = 10)
    {a b : Fin 13} (h : OrderedHubs Q a b) (da : degree Q a=5) (db : degree Q b=3) :
    ∃ s ∈ roots 5 3, Frame Q a b s := by
  obtain ⟨T,ht,c,ac,bc,form,_⟩ := linked_split lin t h
  have atT : a ∈ T := form ▸ mem_insert_self _ _
  have btT : b ∈ T := form ▸ mem_insert_of_mem (mem_insert_self _ _)
  have sizeB : ((fan Q b).erase T).card=2 := by
    rw [card_erase_of_mem (mem_filter.mpr ⟨ht,btT⟩ : T ∈ fan Q b)]
    change degree Q b - 1 = _
    rw [db]
  obtain ⟨σ,sa,sb,_,red⟩ := LinkedStar.first lin h.1 ac bc (form ▸ ht) (n:=4) da (by decide)
  have p0 : Located Q a b T 0 s5_0_0 := ⟨σ,sa,sb,red.trans red5,∅,empty_subset _,rfl,by simp [permFamily,decoded,s5_0_0]⟩
  have h0 : s5_0_0 ∈ layer5_0 := by simp [layer5_0]
  obtain ⟨z1,h1,p1⟩ := LinkedStar.advance lin h.1 ht atT btT (n:=0) (by omega) p0 (stepD5N0 _ h0)
  obtain ⟨z2,h2,p2⟩ := LinkedStar.advance lin h.1 ht atT btT (n:=1) (by omega) p1 (stepD5N1 _ h1)
  exact ⟨_,h2,full (mem_filter.mpr ⟨ht,atT⟩) (by rw [sizeB]; exact p2)⟩
private theorem frame54 {Q : Family} (lin : Linear Q) (t : count Q 3 = 10)
    {a b : Fin 13} (h : OrderedHubs Q a b) (da : degree Q a=5) (db : degree Q b=4) :
    ∃ s ∈ roots 5 4, Frame Q a b s := by
  obtain ⟨T,ht,c,ac,bc,form,_⟩ := linked_split lin t h
  have atT : a ∈ T := form ▸ mem_insert_self _ _
  have btT : b ∈ T := form ▸ mem_insert_of_mem (mem_insert_self _ _)
  have sizeB : ((fan Q b).erase T).card=3 := by
    rw [card_erase_of_mem (mem_filter.mpr ⟨ht,btT⟩ : T ∈ fan Q b)]
    change degree Q b - 1 = _
    rw [db]
  obtain ⟨σ,sa,sb,_,red⟩ := LinkedStar.first lin h.1 ac bc (form ▸ ht) (n:=4) da (by decide)
  have p0 : Located Q a b T 0 s5_0_0 := ⟨σ,sa,sb,red.trans red5,∅,empty_subset _,rfl,by simp [permFamily,decoded,s5_0_0]⟩
  have h0 : s5_0_0 ∈ layer5_0 := by simp [layer5_0]
  obtain ⟨z1,h1,p1⟩ := LinkedStar.advance lin h.1 ht atT btT (n:=0) (by omega) p0 (stepD5N0 _ h0)
  obtain ⟨z2,h2,p2⟩ := LinkedStar.advance lin h.1 ht atT btT (n:=1) (by omega) p1 (stepD5N1 _ h1)
  obtain ⟨z3,h3,p3⟩ := LinkedStar.advance lin h.1 ht atT btT (n:=2) (by omega) p2 (stepD5N2 _ h2)
  exact ⟨_,h3,full (mem_filter.mpr ⟨ht,atT⟩) (by rw [sizeB]; exact p3)⟩
private theorem frame55 {Q : Family} (lin : Linear Q) (t : count Q 3 = 10)
    {a b : Fin 13} (h : OrderedHubs Q a b) (da : degree Q a=5) (db : degree Q b=5) :
    ∃ s ∈ roots 5 5, Frame Q a b s := by
  obtain ⟨T,ht,c,ac,bc,form,_⟩ := linked_split lin t h
  have atT : a ∈ T := form ▸ mem_insert_self _ _
  have btT : b ∈ T := form ▸ mem_insert_of_mem (mem_insert_self _ _)
  have sizeB : ((fan Q b).erase T).card=4 := by
    rw [card_erase_of_mem (mem_filter.mpr ⟨ht,btT⟩ : T ∈ fan Q b)]
    change degree Q b - 1 = _
    rw [db]
  obtain ⟨σ,sa,sb,_,red⟩ := LinkedStar.first lin h.1 ac bc (form ▸ ht) (n:=4) da (by decide)
  have p0 : Located Q a b T 0 s5_0_0 := ⟨σ,sa,sb,red.trans red5,∅,empty_subset _,rfl,by simp [permFamily,decoded,s5_0_0]⟩
  have h0 : s5_0_0 ∈ layer5_0 := by simp [layer5_0]
  obtain ⟨z1,h1,p1⟩ := LinkedStar.advance lin h.1 ht atT btT (n:=0) (by omega) p0 (stepD5N0 _ h0)
  obtain ⟨z2,h2,p2⟩ := LinkedStar.advance lin h.1 ht atT btT (n:=1) (by omega) p1 (stepD5N1 _ h1)
  obtain ⟨z3,h3,p3⟩ := LinkedStar.advance lin h.1 ht atT btT (n:=2) (by omega) p2 (stepD5N2 _ h2)
  obtain ⟨z4,h4,p4⟩ := LinkedStar.advance lin h.1 ht atT btT (n:=3) (by omega) p3 (stepD5N3 _ h3)
  exact ⟨_,h4,full (mem_filter.mpr ⟨ht,atT⟩) (by rw [sizeB]; exact p4)⟩

theorem normalized {Q : Family} (lin : Linear Q) (t : count Q 3 = 10)
    {a b : Fin 13} (h : OrderedHubs Q a b) (member : (degree Q a,degree Q b) ∈ linkedDegrees) :
    ∃ s ∈ roots (degree Q a) (degree Q b), Frame Q a b s := by
  simp only [linkedDegrees,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at member
  rcases member with h'|h'|h'|h'|h'|h'
  · rw [h'.1,h'.2]; exact frame55 lin t h h'.1 h'.2
  · rw [h'.1,h'.2]; exact frame54 lin t h h'.1 h'.2
  · rw [h'.1,h'.2]; exact frame53 lin t h h'.1 h'.2
  · rw [h'.1,h'.2]; exact frame44 lin t h h'.1 h'.2
  · rw [h'.1,h'.2]; exact frame43 lin t h h'.1 h'.2
  · rw [h'.1,h'.2]; exact frame33 lin t h h'.1 h'.2

theorem count_roots : (linkedDegrees.flatMap (fun p => roots p.1 p.2)).length = 68 := by decide +kernel

theorem ten_from_frames {Q : Family} (lin : Linear Q) (t : count Q 3 = 10)
    (sz : ∀ L ∈ Q, 2≤L.card) (cap : ∀ L ∈ Q, L.card≤3)
    (remaining : ∀ a b, OrderedHubs Q a b → ∀ s ∈ roots (degree Q a) (degree Q b),
        Frame Q a b s → Colorable Q) : Colorable Q := by
  apply ten_from_linked_degrees lin t sz cap
  intro a b h mem _
  obtain ⟨s,hs,frame⟩ := normalized lin t h mem
  exact remaining a b h s hs frame
end EFL13M33Three.TenLinkedGrowth
