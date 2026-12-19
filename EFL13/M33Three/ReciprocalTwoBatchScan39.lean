module
public import EFL13.M33Three.ReciprocalTwoBatchForce39
@[expose] public section

namespace EFL13M33Three.QuadNine.Mono39
open Finset LL Stripe3
open EFL13Geometry (Family)
open EFLOuter (mask mask_injective)
set_option maxHeartbeats 4800000

def pairTest (z : ℕ) : List ℕ → Bool
  | [] => true
  | x::xs => ((x::xs).all fun y => (z &&& x &&& y) != 0) && pairTest z xs

def tripleTest (z : ℕ) : List ℕ → Bool
  | [] => true
  | x::xs => pairTest (z &&& x) (x::xs) && tripleTest z xs

private theorem pairTestOK {z a b : ℕ} {l : List ℕ}
    (pass : pairTest z l = true) (ha : a ∈ l) (hb : b ∈ l) :
    ∃ k, z.testBit k = true ∧ a.testBit k = true ∧ b.testBit k = true := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    rw [pairTest,Bool.and_eq_true] at pass
    have front (y) (hy : y ∈ x::xs) :
        ∃ k, z.testBit k = true ∧ x.testBit k = true ∧ y.testBit k = true := by
      have ne := bne_iff_ne.mp (List.all_eq_true.mp pass.1 y hy)
      by_contra! no
      apply ne
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.zero_testBit,Bool.eq_false_iff,Nat.testBit_and,Nat.testBit_and]
      intro eq
      rw [Bool.and_eq_true,Bool.and_eq_true] at eq
      exact no i eq.1.1 eq.1.2 eq.2
    rcases List.mem_cons.mp ha with rfl|u
    · exact front _ hb
    rcases List.mem_cons.mp hb with rfl|v
    · obtain ⟨k,s,t,p⟩ := front _ ha
      exact ⟨k,s,p,t⟩
    exact ih pass.2 u v

private theorem tripleTestOK {z a b c : ℕ} {l : List ℕ}
    (pass : tripleTest z l = true) (ha : a ∈ l) (hb : b ∈ l) (hc : c ∈ l) :
    ∃ k, z.testBit k = true ∧ a.testBit k = true ∧ b.testBit k = true ∧ c.testBit k = true := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    rw [tripleTest,Bool.and_eq_true] at pass
    have front {y d : ℕ} (hy : y ∈ x::xs) (hd : d ∈ x::xs) :
        ∃ k, z.testBit k = true ∧ x.testBit k = true ∧ y.testBit k = true ∧ d.testBit k = true := by
      obtain ⟨k,v,f,g⟩ := pairTestOK pass.1 hy hd
      rw [Nat.testBit_and,Bool.and_eq_true] at v
      exact ⟨k,v.1,v.2,f,g⟩
    rcases List.mem_cons.mp ha with rfl|s
    · exact front hb hc
    rcases List.mem_cons.mp hb with rfl|t
    · obtain ⟨k,v,f,g,i⟩ := front ha hc
      exact ⟨k,v,g,f,i⟩
    rcases List.mem_cons.mp hc with rfl|w
    · obtain ⟨k,v,f,g,i⟩ := front ha hb
      exact ⟨k,v,g,i,f⟩
    exact ih pass.2 s t w

abbrev Tag39 := Stripe3.Ticket × Flags
def tag39 (Z : List Star) (x : Stripe3.Ticket) : Tag39 := (x,flags x.1 Z)
def hit39 (x y : Tag39) := (x.1.1 &&& y.1.1 == 0) && (conflict x.2 y.2 == 0)
def reject39 (X Y : List Tag39) := X.all (fun x => Y.all (fun y => !(hit39 x y)))
def check39 (X Y : List Tag39) :=
  X.all (fun x => tripleTest x.1.2.2 ((Y.filter (hit39 x)).map (fun y => y.1.2.2)))

def Entry39 (t : Rep) :=
  ∀ T, Listed T t → (∀ M ∈ T, M.card = 3) → ∀ R : Rows4, ValidRows T R →
    Antitone (fun i => (R i).card) → mass R = 11 → MaximalRows T R → Ink T R

variable {t : Rep} {D : Stripe3.Board} {U : Family} {B : Piles}
theorem certify39 (ls : Listed U t) (ok : check t D = true)
    (se : seals t D = true) (idx : Table8 7 t D B)
    (Z : List Star) (good : ∀ z ∈ Z, StarOK (Pairs39 U) z)
    (S : ℕ → List Tag39) (mapS : ∀ i : Fin 4, S i.val = (B i.val).map (tag39 Z))
    (small : reject39 (S 0 ++ S 1) (S 2 ++ S 3) = true)
    (twos : reject39 (S 2) (S 2) = true)
    (pass : check39 (S 2) (S 3) = true) : Entry39 t := by
  intro T lab tr R h ord mass11 blocked
  have eq : T = U := image_injective mask_injective
    ((show T.image mask = _ from lab).trans (show U.image mask = _ from ls).symm)
  subst T
  have bd (i) : (R i).card ≤ 4 := by
    have sub : support (R i) ⊆ firstNine := by
      intro x m
      obtain ⟨e,me,hx⟩ := mem_biUnion.mp m
      exact (h.rows i).inside e me hx
    have := card_le_card sub
    rw [(h.rows i).card,firstNine,card_map,card_univ,Fintype.card_fin] at this
    omega
  have tags (i) := match8 D ls tr (h.rows i) (bd i) (by omega : 7 ≤ 7 + (R i).card) (h.sub i) idx
  choose v mem mv using tags
  let f (i) := tag39 Z (tag8 (R i).card (v i))
  have fits (i j) (ne : i ≠ j) : hit39 (f i) (f j) = true := by
    rw [hit39,Bool.and_eq_true]
    have d := (mv i).apart (mv j) (h.apart i j ne)
    have c := conflictFree h blocked ne (mv i) (mv j) Z good
    exact ⟨beq_iff_eq.mpr d,beq_iff_eq.mpr c⟩
  have atS (i) (p : (R i).card ≤ 3) : f i ∈ S (R i).card := by
    have e : S (R i).card = (B (R i).card).map (tag39 Z) := mapS ⟨(R i).card,Nat.lt_succ_of_le p⟩
    rw [e]
    have m := mem i
    rw [trim8,ite_eq_left (show (R i).card ≤ 4 ∧ 7 ≤ 7 + (R i).card from ⟨bd i,by omega⟩)] at m
    exact List.mem_map.mpr ⟨_,m,rfl⟩
  simp only [mass,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,← Nat.add_assoc] at mass11
  change (R 0).card + (R 1).card + (R 2).card + (R 3).card = 11 at mass11
  have a : (R 1).card ≤ (R 0).card := ord (by decide : (0 : Fin 4) ≤ 1)
  have b : (R 2).card ≤ (R 1).card := ord (by decide : (1 : Fin 4) ≤ 2)
  have d : (R 3).card ≤ (R 2).card := ord (by decide : (2 : Fin 4) ≤ 3)
  have u := bd 0
  have x := atS 3 (by omega)
  have y := atS 2 (by omega)
  have f32 := fits 3 2 (by decide)
  have low : (R 3).card = 2 := by
    by_contra ne
    have p : f 3 ∈ S 0 ++ S 1 := by
      rcases (show (R 3).card = 0 ∨ (R 3).card = 1 by omega) with e|e <;> rw [e] at x
      · exact List.mem_append_left _ x
      exact List.mem_append_right _ x
    have q : f 2 ∈ S 2 ++ S 3 := by
      rcases (show (R 2).card = 2 ∨ (R 2).card = 3 by omega) with e|e <;> rw [e] at y
      · exact List.mem_append_left _ y
      exact List.mem_append_right _ y
    have bad := List.all_eq_true.mp (List.all_eq_true.mp small _ p) _ q
    simp [f32] at bad
  rw [low] at x
  have mid : (R 2).card = 3 := by
    by_contra ne
    rw [show (R 2).card = 2 by omega] at y
    have bad := List.all_eq_true.mp (List.all_eq_true.mp twos _ x) _ y
    simp [f32] at bad
  have rest (i : Fin 4) (e : i ≠ 3) :
      (v i).2.2 ∈ ((S 3).filter (hit39 (f 3))).map (fun z => z.1.2.2) := by
    have sz : (R i).card = 3 := by
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> omega
    have m := atS i sz.le
    rw [sz] at m
    exact List.mem_map.mpr ⟨f i,List.mem_filter.mpr ⟨m,fits 3 i (Ne.symm e)⟩,rfl⟩
  obtain ⟨k,t3,t0,t1,t2⟩ := tripleTestOK (List.all_eq_true.mp pass _ x)
    (rest 0 (by decide)) (rest 1 (by decide)) (rest 2 (by decide))
  have used (i : Fin 4) : (v i).2.2.testBit k = true := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl
    · exact t0
    · exact t1
    · exact t2
    exact t3
  have live := (mv 0).live _ t0
  obtain ⟨c,w,pick⟩ := colors ls ok live
  obtain ⟨p,vac⟩ := badgeVacant ls se live pick
  exact ⟨c,w,fun i => (mv i).valid _ c (used i) (fun M m => pick M (h.sub i m)),Or.inl ⟨p,vac⟩⟩

end EFL13M33Three.QuadNine.Mono39
