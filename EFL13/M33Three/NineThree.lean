module
public import EFL13.M33Three.NineDecode
@[expose] public section
namespace EFL13M33Three.NineSplit
open EFL13Geometry EFL13Completion Finset BKW
open EFL13RankSixCatalogue EFL13M33Stars Outside Seven

theorem ordered (H : Family) (f : Line → ℕ) (size : H.card = 3) :
    ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ H = {a,b,c} ∧ f a ≤ f b ∧ f b ≤ f c := by
  obtain ⟨a,atT,best⟩ := exists_min_image H f (card_pos.mp (by omega))
  obtain ⟨b,c,bc,eq⟩ := card_eq_two.mp (show (H.erase a).card = 2 by
    rw [card_erase_of_mem atT,size])
  obtain ⟨ba,bt⟩ := mem_erase.mp (show b ∈ H.erase a by rw [eq];simp)
  obtain ⟨ca,ct⟩ := mem_erase.mp (show c ∈ H.erase a by rw [eq];simp)
  have e : H = {a,b,c} := by rw [← eq,insert_erase atT]
  rcases le_total (f b) (f c) with h|h
  · exact ⟨a,b,c,ba.symm,ca.symm,bc,e,best b bt,h⟩
  exact ⟨a,c,b,ca.symm,ba.symm,bc.symm,by rw [e,pair_comm b c],best c ct,h⟩

theorem three_lines (H : Family) (X : Line → Line) (d : Deck)
    (size : H.card = 3) (cov : ∀ L ∈ H, Tail d (X L) ∧ (X L).Nonempty)
    (dis : ∀ L ∈ H, ∀ M ∈ H, L ≠ M → Disjoint (X L) (X M)) :
    ∃ r t u, Three (d.drop 6) r t u ∧ ∀ i, Geometry d i → Rainbow i r t u →
      ∀ L ∈ H, ∀ M ∈ H, L ≠ M → shade d i (X L) ≠ shade d i (X M) := by
  let f := fun L => pickCol d (X L)
  have info (L) (l : L ∈ H) : f L ∈ d.drop 6 ∧ line (f L).1 = X L ∧ (f L).1 < 8192 :=
    tail_spec (cov L l).1
  have follow (L) (l : L ∈ H) (M) (m : M ∈ H) (ne : L ≠ M) (le : (f L).1 ≤ (f M).1)
      (xs : Deck) (mem : f M ∈ xs) : f M ∈ following (f L) xs := by
    have a := (info L l).2.1
    have b := (info M m).2.1
    have g := dis L l M m ne
    have diff : (f L).1 ≠ (f M).1 := by
      intro e
      have same := a.symm.trans ((congrArg line e).trans b)
      obtain ⟨x,hx⟩ := (cov L l).2
      exact disjoint_left.mp g hx (same ▸ hx)
    rw [← a,← b] at g
    exact List.mem_filter.mpr ⟨mem,Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true (lt_of_le_of_ne le diff),beq_iff_eq.mpr (apart (info L l).2.2 g)⟩⟩
  obtain ⟨a,b,c,ab,ac,bc,e,p,q⟩ := ordered H (fun L => (f L).1) size
  have ha : a ∈ H := by simp [e]
  have hb : b ∈ H := by simp [e]
  have hc : c ∈ H := by simp [e]
  refine ⟨f a,f b,f c,⟨(info a ha).1,follow a ha b hb ab p _ (info b hb).1,
    follow b hb c hc bc q _ (follow a ha c hc ac (le_trans p q) _ (info c hc).1)⟩,?_⟩
  intro i geo rain L l M m ne same
  have rep (K) (k : K ∈ H) : Rep d (X K) :=
    ⟨f K,List.mem_of_mem_drop (info K k).1,(info K k).2.1⟩
  have z := congrArg Fin.val same
  rw [shade_val geo (rep L l),shade_val geo (rep M m)] at z
  change atRow (f L).2 i = atRow (f M).2 i at z
  simp only [e,mem_insert,mem_singleton] at l m
  unfold Rainbow at rain
  grind
end EFL13M33Three.NineSplit
