module
public import EFL13.M33Three.LeafCrossLink
@[expose] public section
namespace EFL13M33Three.Cross.Grid.Frame
open Finset EFL13Geometry EFL13Completion EFLMask
variable {Q : Family} {L M : Line} {p q : Pt} {h : Bool} {g : Frame} {a b base edges : List Nat}

def limbs (g : Frame) (Q : Family) (h : Bool) :=
  Q.filter (fun L => L ≠ g.pivot ∧ L.card = 3 ∧ g.hub h ∈ L)

theorem limbMem : L ∈ g.limbs Q h ↔ L ∈ Q ∧ g.limb L h := mem_filter

def HasEdges (g : Frame) (Q : Family) (edges : List Nat) :=
  ∀ h L, L ∈ g.limbs Q h → g.code L ∈ edges

theorem Space.disjoint (s : Space g Q) (m : L ∈ g.limbs Q h) (n : M ∈ g.limbs Q h)
    (ne : g.code L ≠ g.code M) : g.code L &&& g.code M = 0 := by
  obtain ⟨l,_,_,hp⟩ := limbMem.mp m
  obtain ⟨r,_,_,hq⟩ := limbMem.mp n
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.zero_testBit]
  by_contra bad
  have t := Bool.and_eq_true_iff.mp (Bool.eq_true_of_not_eq_false bad)
  obtain ⟨u,hu,rfl⟩ := g.findBit t.1
  have hv := g.bit.mp t.2
  exact ne (congrArg g.code (same s.lin l r (notHub hu h) (g.outside.mp hu).1 hp
    (g.outside.mp hv).1 hq))

theorem Space.fits (s : Space g Q) (distinct : edges.Nodup) (valid : HasEdges g Q edges)
    (count : (g.limbs Q h).card = 3) :
    ∃ es, Fits edges es ∧ ∀ e, e ∈ es ↔ ∃ L ∈ Q, g.limb L h ∧ g.code L = e := by
  let tags := (g.limbs Q h).image g.code
  let es := edges.filter (fun e => decide (e ∈ tags))
  have mem (e) : e ∈ es ↔ ∃ L ∈ g.limbs Q h, g.code L = e := by
    rw [← mem_image]
    change e ∈ es ↔ e ∈ tags
    simp only [es,List.mem_filter,decide_eq_true_eq,and_iff_right_iff_imp]
    intro he
    obtain ⟨L,l,rfl⟩ := mem_image.mp he
    exact valid h L l
  have sub : es.Sublist edges := List.filter_sublist
  have uni : es.Nodup := distinct.sublist sub
  have eq : es.toFinset = tags := by
    ext e
    rw [List.mem_toFinset,mem,← mem_image]
  have size : es.length = 3 := by
    rw [← List.toFinset_card_of_nodup uni,eq]
    refine (card_image_of_injOn ?_).trans count
    intro L m M n e
    obtain ⟨l,ne,t,i⟩ := limbMem.mp m
    have d := s.deleteOne l ne i
    exact g.bigEq s.lin l (limbMem.mp n).1 (by omega) e
  refine ⟨es,⟨sub,size,?_⟩,?_⟩
  · apply (List.nodup_iff_pairwise_ne.mp uni).imp_of_mem
    intro a b ha hb ne
    obtain ⟨L,l,rfl⟩ := (mem a).mp ha
    obtain ⟨M,m,rfl⟩ := (mem b).mp hb
    exact s.disjoint l m ne
  · intro e
    simp only [mem,limbMem,and_assoc]

theorem Space.byBase (s : Space g Q) (v : Valid base edges) (distinct : edges.Nodup)
    (valid : HasEdges g Q edges) (bas : HasBase g Q base)
    (cnt : ∀ h, (g.limbs Q h).card = 3) : Colorable Q := by
  obtain ⟨l,ml,al⟩ := s.fits distinct valid (cnt false)
  obtain ⟨r,mr,ar⟩ := s.fits distinct valid (cnt true)
  apply s.colour v bas ml mr
  intro h
  cases h
  · exact al
  · exact ar

end EFL13M33Three.Cross.Grid.Frame
