module
public import EFL13.M33Three.ReciprocalTwoBatchThreeLast
@[expose] public section
namespace EFL13M33Three.NineSplit
open EFL13Geometry EFL13Completion Finset
set_option maxHeartbeats 6000000
variable {Q A B C : Family} {a b c : Fin 13}

private theorem choose312 (H : Line) (size : H.card = 3)
    (s : C.card ≤ 2) (R S : Line → Fin 13 → Prop)
    (r : ∀ M ∈ C, ∀ i j, R M i → R M j → i = j)
    (one : ∀ M ∈ C, ∀ N ∈ C, ∀ i j, S M i → S N j → i = j)
    (rare : ∀ M ∈ C, ∀ N ∈ C, ∀ i j, R M i → S M j → R N i → S N j → M = N) :
    ∃ f : Line → Fin 13, Set.InjOn f (↑C : Set Line) ∧
      ∀ M ∈ C, f M ∈ H ∧ ¬ R M (f M) ∧ ¬ S M (f M) := by
  classical
  let ok (M : Line) (i : Fin 13) := i ∈ H ∧ ¬ R M i ∧ ¬ S M i
  have oneFree (M) (m : M ∈ C) : ∃ i, ok M i := by
    have rr : (H.filter (R M)).card ≤ 1 := card_le_one.mpr
      fun i hi j hj => r M m i j (mem_filter.mp hi).2 (mem_filter.mp hj).2
    have ss : (H.filter (S M)).card ≤ 1 := card_le_one.mpr
      fun i hi j hj => one M m M m i j (mem_filter.mp hi).2 (mem_filter.mp hj).2
    obtain ⟨i,hi,miss⟩ := exists_mem_notMem_of_card_lt_card
      (show (H.filter (R M) ∪ H.filter (S M)).card < H.card from
        lt_of_le_of_lt (card_union_le _ _) (by omega))
    exact ⟨i,hi,fun e => miss (mem_union_left _ (mem_filter.mpr ⟨hi,e⟩)),
      fun e => miss (mem_union_right _ (mem_filter.mpr ⟨hi,e⟩))⟩
  have pair (M) (m : M ∈ C) (N) (n : N ∈ C) (ne : M ≠ N) :
      ∃ i j, ok M i ∧ ok N j ∧ i ≠ j := by
    obtain ⟨k,km⟩ := oneFree M m
    obtain ⟨l,ln⟩ := oneFree N n
    by_contra! same
    have kl : k = l := same _ _ km ln
    subst l
    obtain ⟨i,hi,j,hj,diff⟩ := one_lt_card.mp
      (show 1 < (H.erase k).card by rw [card_erase_of_mem km.1,size]; decide)
    have blocks (u) (hu : u ∈ H.erase k) (L) (hL : L ∈ C)
        (uniq : ok L u → u = k) : R L u ∨ S L u := by
      have _ := hL
      by_contra! none
      exact (mem_erase.mp hu).1 (uniq ⟨(mem_erase.mp hu).2,none⟩)
    have mi := blocks i hi M m (fun u => same _ _ u ln)
    have mj := blocks j hj M m (fun u => same _ _ u ln)
    have ni := blocks i hi N n (fun u => (same _ _ km u).symm)
    have nj := blocks j hj N n (fun u => (same _ _ km u).symm)
    rcases mi with ri|si
    · have sj := mj.resolve_left (fun rj => diff (r M m _ _ ri rj))
      have ri' := ni.resolve_right (fun si' => diff (one N n M m _ _ si' sj))
      have sj' := nj.resolve_left (fun rj => diff (r N n _ _ ri' rj))
      exact ne (rare M m N n i j ri sj ri' sj')
    have rj := mj.resolve_right (fun sj => diff (one M m M m _ _ si sj))
    have rj' := nj.resolve_right (fun sj => diff (one M m N n _ _ si sj))
    have si' := ni.resolve_left (fun ri => diff (r N n _ _ ri rj'))
    exact ne (rare M m N n j i rj si rj' si')
  by_cases two : C.card = 2
  · obtain ⟨M,N,ne,eq⟩ := card_eq_two.mp two
    obtain ⟨i,j,hi,hj,d⟩ := pair M (by simp [eq]) N (by simp [eq]) ne
    refine ⟨fun L => if L = M then i else j,?_,?_⟩
    · intro L l K k e
      change L ∈ C at l
      change K ∈ C at k
      simp only [eq,mem_insert,mem_singleton] at l k
      rcases l with rfl|rfl <;> rcases k with rfl|rfl <;> simp [ne.symm,d,d.symm] at e ⊢
    intro L l
    simp only [eq,mem_insert,mem_singleton] at l
    rcases l with rfl|rfl
    · simpa [ok] using hi
    simpa [ok,ne.symm] using hj
  choose! f hf using oneFree
  exact ⟨f,fun L l N n _ => card_le_one.mp (show C.card ≤ 1 by omega) L l N n,hf⟩

theorem joinHigh312 (lin : Linear Q)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (aq : A ⊆ Q) (bq : B ⊆ Q) (cq : C ⊆ Q)
    (ha : ∀ L ∈ A, a ∈ L ∧ b ∉ L ∧ c ∉ L ∧ L.card ≤ 3)
    (hb : ∀ L ∈ B, b ∈ L ∧ a ∉ L ∧ c ∉ L ∧ L.card ≤ 3)
    (hc : ∀ L ∈ C, c ∈ L ∧ a ∉ L ∧ b ∉ L ∧ L.card = 2)
    (sa : A.card ≤ 3) (sb : B.card ≤ 1) (sc : C.card ≤ 2) :
    ∃ f : Line → Fin 13, Proper (A ∪ B ∪ C) f ∧ ∀ L ∈ A ∪ B ∪ C, 10 ≤ (f L).val := by
  classical
  have _ := bc
  obtain ⟨u,pu,hi⟩ := joinThreeLast lin ab aq bq
    (fun L l => ⟨(ha L l).1,(ha L l).2.1,(ha L l).2.2.2⟩)
    (fun L l => ⟨(hb L l).1,(hb L l).2.1,(hb L l).2.2.2⟩) sa sb
  have ia : Set.InjOn u (↑A : Set Line) := by
    intro L l K k e
    by_contra ne
    exact pu L (mem_union_left _ l) K (mem_union_left _ k) ne
      ⟨a,mem_inter.mpr ⟨(ha L l).1,(ha K k).1⟩⟩ e
  have r := (rowObstruction lin ac aq cq
    (fun L l => ⟨(ha L l).1,(ha L l).2.2⟩)
    (fun L l => ⟨(hc L l).1,(hc L l).2.1,(hc L l).2.2.2⟩) u ia).1
  have one (M) (_ : M ∈ C) (N) (_ : N ∈ C) (i j) :
      Blocks B u M i → Blocks B u N j → i = j := by
    rintro ⟨L,l,_,rfl⟩ ⟨K,k,_,rfl⟩
    exact congrArg u (card_le_one.mp sb L l K k)
  have rare (M) (m : M ∈ C) (N) (n : N ∈ C) (i j) :
      Blocks A u M i → Blocks B u M j → Blocks A u N i → Blocks B u N j → M = N := by
    rintro ⟨L,l,lm,rfl⟩ ⟨K,k,km,rfl⟩ ⟨L',l',ln,e⟩ ⟨K',k',kn,_⟩
    have el : L' = L := ia l' l e
    have ek := card_le_one.mp sb K' k' K k
    subst L' K'
    have lk : L ≠ K := fun e => (hb K k).2.1 (e ▸ (ha L l).1)
    have common (P) (p : P ∈ C) (lp : (L ∩ P).Nonempty) (kp : (K ∩ P).Nonempty) :
        ∃ x ∈ L ∩ K, x ∈ P.erase c := by
      obtain ⟨x,hx⟩ := lp
      obtain ⟨y,hy⟩ := kp
      have xp := mem_erase.mpr ⟨show x ≠ c from fun e => (ha L l).2.2.1
        (e ▸ (mem_inter.mp hx).1),(mem_inter.mp hx).2⟩
      have yp := mem_erase.mpr ⟨show y ≠ c from fun e => (hb K k).2.2.1
        (e ▸ (mem_inter.mp hy).1),(mem_inter.mp hy).2⟩
      have few : (P.erase c).card ≤ 1 := by
        rw [card_erase_of_mem (hc P p).1,(hc P p).2.2.2]
      have same := card_le_one.mp few x xp y yp
      subst y
      exact ⟨x,mem_inter.mpr ⟨(mem_inter.mp hx).1,(mem_inter.mp hy).1⟩,xp⟩
    obtain ⟨x,hx,xm⟩ := common M m lm km
    obtain ⟨y,hy,yn⟩ := common N n ln kn
    have same := card_le_one.mp (lin L (aq l) K (bq k) lk) x hx y hy
    subst y
    by_contra ne
    exact disjoint_left.mp (punctured_disjoint lin c (cq m) (cq n)
      (hc M m).1 (hc N n).1 ne) xm yn
  let H : Line := univ.filter (fun i => 10 ≤ i.val)
  obtain ⟨v,iv,free⟩ := choose312 H (by decide +kernel) sc (Blocks A u) (Blocks B u) r one rare
  refine ⟨_,layOK pu (injOK iv) ?_,?_⟩
  · rintro M m ⟨L,l,hit,e⟩
    rcases mem_union.mp l with h|h
    · exact (free M m).2.1 ⟨L,h,hit,e⟩
    exact (free M m).2.2 ⟨L,h,hit,e⟩
  intro L l
  unfold lay
  split
  · next h => exact hi L h
  next h => exact (mem_filter.mp (free L ((mem_union.mp l).resolve_left h)).1).2

end EFL13M33Three.NineSplit
