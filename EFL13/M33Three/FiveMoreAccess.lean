module
public import EFL13.M33Three.FiveMoreCheck
public import EFL13.M33Three.FiveMoreIndex

@[expose] public section
namespace EFL13M33Three.Vacancy.Flex.More
open EFLOuter8 EFLMask Finset
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
abbrev Full := ∀ k, (∃ i ∈ tags, i.2.testBit k) → Equipped (sys F67.input) tags gates k

def Supply (B : Blocks) (Rs : List Blocks) :=
  ∃ D u f, Stock B D u f ∧ (∃ T : Fin 3 → Finset Entry, Slots B u f T ∧ Bonus B f T) ∧
    ∀ R ∈ Rs, Allowed D f R

def TwoRows (B : Blocks) := ∀ R Q W, ValidRow B R → ValidRow B Q → ValidRow B W →
    W.card ≤ 1 → Supply B [R,Q,W]

def OneRow (B : Blocks) := ∀ R W X Y, ValidRow B R → ValidRow B W → ValidRow B X → ValidRow B Y →
    W.card ≤ 1 → X.card ≤ 1 → Y.card ≤ 1 → Supply B [R,W,X,Y]

private theorem index {R : Blocks} (ok : ValidRow (sys F67.input) R) :
    ∃ a ∈ tags, accepts a R :=
  indexed (by decide +kernel) (by decide +kernel) ok checked

private theorem gate {R : Blocks} (ok : ValidRow (sys F67.input) R) (le : R.card ≤ 1) :
    ∃ a ∈ gates, accepts a R := by
  rcases R.eq_empty_or_nonempty with z|⟨b,hb⟩
  · have ex : ∃ a, a ∈ gates := ⟨gates.head (by decide),List.head_mem _⟩
    obtain ⟨a,ma⟩ := ex
    exact ⟨a,ma,by simp [accepts,z]⟩
  obtain ⟨s,t⟩ := ok.1 _ hb
  obtain ⟨x,hx,rfl⟩ := inSystem s
  obtain ⟨a,ma,m⟩ := covered x hx t
  have bound : ∀ x ∈ F67.input, x < 256 := by decide +kernel
  refine ⟨a,ma,?_⟩
  intro b h
  rw [card_le_one.mp le _ h _ hb,mask_decode (n:=8) (bound x hx)]
  exact m

private theorem live {x : Nat} (h : x ≠ 0) : ∃ k, x.testBit k = true := by
  by_contra! e
  exact h (Nat.eq_of_testBit_eq (fun k => by simpa using e k))

theorem pairSupply (full : Full) : TwoRows (sys F67.input) := by
  intro R Q W r q w le
  obtain ⟨i,hi,ri⟩ := index r
  obtain ⟨j,hj,qj⟩ := index q
  obtain ⟨a,ha,wa⟩ := gate w le
  obtain ⟨k,hk⟩ := live (double a ha i hi j hj)
  simp only [Nat.testBit_and,Bool.and_eq_true] at hk
  obtain ⟨⟨u,v⟩,z⟩ := hk
  obtain ⟨D,e,f,K,T,p,g⟩ := full k ⟨i,hi,u⟩
  refine ⟨D,e,f,K,T,?_⟩
  intro A h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact p i hi u _ r ri
  · exact p j hj v _ q qj
  · exact g a ha z _ w wa le

theorem singleSupply (full : Full) : OneRow (sys F67.input) := by
  intro R W X Y r w x y lw lx ly
  obtain ⟨i,hi,ri⟩ := index r
  obtain ⟨a,ha,wa⟩ := gate w lw
  obtain ⟨b,hb,xb⟩ := gate x lx
  obtain ⟨c,hc,yc⟩ := gate y ly
  obtain ⟨k,hk⟩ := live (single a ha b hb c hc i hi)
  simp only [Nat.testBit_and,Bool.and_eq_true] at hk
  obtain ⟨⟨⟨u,v⟩,t⟩,z⟩ := hk
  obtain ⟨D,e,f,K,T,p,g⟩ := full k ⟨i,hi,u⟩
  refine ⟨D,e,f,K,T,?_⟩
  intro A h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact p i hi u _ r ri
  · exact g a ha v _ w wa lw
  · exact g b hb t _ x xb lx
  · exact g c hc z _ y yc ly

end EFL13M33Three.Vacancy.Flex.More
