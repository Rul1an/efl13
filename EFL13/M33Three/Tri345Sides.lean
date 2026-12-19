module
public import EFL13.M33Three.Tri345Pack
@[expose] public section
namespace EFL13M33Three.Tri345
open EFL13Geometry EFL13Completion Finset BKW NineSplit
open EFL13RankSixCatalogue EFL13M33Stars Outside Seven
variable {H : Family} {X : Line → Line} {d : Deck}

def ClearRow (H : Family) (X : Line → Line) (d : Deck) (i : Nat) (k : Fin 13) :=
  (∀ L ∈ H, shade d i (X L) ≠ k) ∧
  ∀ L ∈ H, ∀ M ∈ H, L ≠ M → shade d i (X L) ≠ shade d i (X M)

theorem later (p : Pack H X d) (L) (l : L ∈ H) (M) (m : M ∈ H) (ne : L ≠ M)
    (le : (pickCol d (X L)).1 ≤ (pickCol d (X M)).1) (xs : Deck)
    (mem : pickCol d (X M) ∈ xs) :
    pickCol d (X M) ∈ following (pickCol d (X L)) xs := by
  have a := (p.cov L l).2.1
  have b := (p.cov M m).2.1
  have g := p.dis L l M m ne
  have diff : (pickCol d (X L)).1 ≠ (pickCol d (X M)).1 := by
    intro e
    have same := a.symm.trans ((congrArg line e).trans b)
    obtain ⟨x,hx⟩ := (p.cov L l).2.2.2
    exact disjoint_left.mp g hx (same ▸ hx)
  rw [← a,← b] at g
  exact List.mem_filter.mpr ⟨mem,Bool.and_eq_true_iff.mpr
    ⟨decide_eq_true (lt_of_le_of_ne le diff),beq_iff_eq.mpr (apart (p.cov L l).2.2.1 g)⟩⟩

theorem read_row (p : Pack H X d) {i : Nat} (geo : Geometry d i) (L) (l : L ∈ H) :
    (shade d i (X L)).val = atRow (pickCol d (X L)).2 i :=
  shade_val geo ⟨_,List.mem_of_mem_drop (p.cov L l).1,(p.cov L l).2.1⟩

theorem triple (p : Pack H X d) (sz : H.card = 3) :
    ∃ r t u, Three (d.drop 7) r t u ∧ ∀ i, Geometry d i → Rainbow i r t u →
      ∀ k : Fin 13, k.val ≠ atRow r.2 i → k.val ≠ atRow t.2 i →
        k.val ≠ atRow u.2 i → ClearRow H X d i k := by
  let f := fun L => pickCol d (X L)
  obtain ⟨a,b,c,ab,ac,bc,e,v,w⟩ := ordered H (fun L => (f L).1) sz
  have ha : a ∈ H := by simp [e]
  have hb : b ∈ H := by simp [e]
  have hc : c ∈ H := by simp [e]
  refine ⟨f a,f b,f c,⟨(p.cov a ha).1,later p a ha b hb ab v _ (p.cov b hb).1,
    later p b hb c hc bc w _ (later p a ha c hc ac (le_trans v w) _ (p.cov c hc).1)⟩,?_⟩
  intro i geo rain k ka kb kc
  constructor
  · intro L l same
    have z := congrArg Fin.val same.symm
    rw [read_row p geo L l] at z
    change k.val = atRow (f L).2 i at z
    simp only [e,mem_insert,mem_singleton] at l
    grind
  intro L l M m ne same
  have z := congrArg Fin.val same
  rw [read_row p geo L l,read_row p geo M m] at z
  change atRow (f L).2 i = atRow (f M).2 i at z
  simp only [e,mem_insert,mem_singleton] at l m
  unfold Rainbow at rain
  grind

theorem doubleRow (p : Pack H X d) (sz : H.card = 2) :
    ∃ x ∈ d.drop 7, ∃ y ∈ following x (d.drop 7), ∀ i, Geometry d i →
      atRow x.2 i ≠ atRow y.2 i → ∀ k : Fin 13, k.val ≠ atRow x.2 i →
      k.val ≠ atRow y.2 i → ClearRow H X d i k := by
  let f := fun L => pickCol d (X L)
  obtain ⟨a,b,ab,e,v⟩ : ∃ a b, a ≠ b ∧ H = {a,b} ∧ (f a).1 ≤ (f b).1 := by
    obtain ⟨a,b,ab,e⟩ := card_eq_two.mp sz
    rcases le_total (f a).1 (f b).1 with h|h
    · exact ⟨a,b,ab,e,h⟩
    exact ⟨b,a,ab.symm,e.trans (pair_comm _ _),h⟩
  have ha : a ∈ H := by simp [e]
  have hb : b ∈ H := by simp [e]
  refine ⟨f a,(p.cov a ha).1,f b,later p a ha b hb ab v _ (p.cov b hb).1,?_⟩
  intro i geo rain k ka kb
  constructor
  · intro L l same
    have z := congrArg Fin.val same.symm
    rw [read_row p geo L l] at z
    change k.val = atRow (f L).2 i at z
    simp only [e,mem_insert,mem_singleton] at l
    grind
  intro L l M m ne same
  have z := congrArg Fin.val same
  rw [read_row p geo L l,read_row p geo M m] at z
  change atRow (f L).2 i = atRow (f M).2 i at z
  simp only [e,mem_insert,mem_singleton] at l m
  grind
end EFL13M33Three.Tri345
