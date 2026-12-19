module
public import EFL13.M33Three.TriFivePack
@[expose] public section
namespace EFL13M33Three.TriFive
open EFL13Geometry EFL13Completion Finset BKW NineSplit Tri345
open EFL13RankSixCatalogue EFL13M33Stars Outside Seven
variable {H : Family} {X : Line → Line} {d : Deck}

def DistinctOn (H : Family) (X : Line → Line) (d : Deck) (i : Nat) :=
  ∀ L ∈ H, ∀ M ∈ H, L ≠ M → shade d i (X L) ≠ shade d i (X M)

theorem triple8 (p : Pack H X d) (tail : InTail H X d) (sz : H.card = 3) :
    ∃ r t u, Three (d.drop 8) r t u ∧ ∀ i, Geometry d i → Rainbow i r t u →
      DistinctOn H X d i := by
  let f := fun L => pickCol d (X L)
  obtain ⟨a,b,c,ab,ac,bc,e,v,w⟩ := ordered H (fun L => (f L).1) sz
  have ha : a ∈ H := by simp [e]
  have hb : b ∈ H := by simp [e]
  have hc : c ∈ H := by simp [e]
  refine ⟨f a,f b,f c,⟨(tail a ha),later p a ha b hb ab v _ (tail b hb),
    later p b hb c hc bc w _ (later p a ha c hc ac (le_trans v w) _ (tail c hc))⟩,?_⟩
  intro i geo rain L l M m ne same
  have z := congrArg Fin.val same
  rw [read_row p geo L l,read_row p geo M m] at z
  change atRow (f L).2 i = atRow (f M).2 i at z
  simp only [e,mem_insert,mem_singleton] at l m
  unfold Rainbow at rain
  grind

theorem doubleRow8 (p : Pack H X d) (tail : InTail H X d) (sz : H.card = 2) :
    ∃ x ∈ d.drop 8, ∃ y ∈ following x (d.drop 8), ∀ i, Geometry d i →
      atRow x.2 i ≠ atRow y.2 i → DistinctOn H X d i := by
  let f := fun L => pickCol d (X L)
  obtain ⟨a,b,ab,e,v⟩ : ∃ a b, a ≠ b ∧ H = {a,b} ∧ (f a).1 ≤ (f b).1 := by
    obtain ⟨a,b,ab,e⟩ := card_eq_two.mp sz
    rcases le_total (f a).1 (f b).1 with h|h
    · exact ⟨a,b,ab,e,h⟩
    exact ⟨b,a,ab.symm,e.trans (pair_comm _ _),h⟩
  have ha : a ∈ H := by simp [e]
  have hb : b ∈ H := by simp [e]
  refine ⟨f a,(tail a ha),f b,later p a ha b hb ab v _ (tail b hb),?_⟩
  intro i geo rain L l M m ne same
  have z := congrArg Fin.val same
  rw [read_row p geo L l,read_row p geo M m] at z
  change atRow (f L).2 i = atRow (f M).2 i at z
  simp only [e,mem_insert,mem_singleton] at l m
  grind


theorem select8 {G : Family} {n : Nat}
    (p : Pack H X d) (tp : InTail H X d) (q : Pack G X d) (tq : InTail G X d)
    (both : Joint8 n d) (count : H.card + G.card = 4) (hb : 2 ≤ H.card) (gc : 1 ≤ G.card) :
    ∃ i, Geometry d i ∧ DistinctOn H X d i ∧ DistinctOn G X d i := by
  by_cases size : H.card = 3
  · obtain ⟨r,t,u,h,work⟩ := triple8 p tp size
    obtain ⟨i,_,geo,rain⟩ := both.1 r t u h
    refine ⟨i,geo,work i geo rain,?_⟩
    intro L l M m ne
    exact False.elim (ne (card_le_one.mp (show G.card ≤ 1 by omega) L l M m))
  obtain ⟨a,ha,b,hb',left⟩ := doubleRow8 p tp (by omega)
  obtain ⟨x,hx,y,hy,right⟩ := doubleRow8 q tq (by omega)
  obtain ⟨i,_,geo,l,r⟩ := both.2 a b x y ha hb' hx hy
  exact ⟨i,geo,left i geo l,right i geo r⟩
end EFL13M33Three.TriFive
