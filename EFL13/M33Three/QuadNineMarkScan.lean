module
public import EFL13.M33Three.QuadNineBridge8
public import EFL13.M33Three.QuadNineCuts8
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.FourPair
open Finset LL Route8
set_option maxHeartbeats 3200000
def checkTwo (B : Piles) (z : ℕ) (x y : Ticket) :=
  let v := z &&& x.2.2 &&& y.2.2
  let twos := neighbors y (neighbors x (B 2))
  (neighbors y (neighbors x (B 3))).all fun t =>
    let w := v &&& t.2.2
    (neighbors t twos).all fun u => (w &&& u.2.2) != 0
def takeOne (B : Piles) (z : ℕ) (x : Ticket) (tail : List Ticket) :=
  (neighbors x tail).all (checkTwo B z x)
def chunk (B : Piles) (z start n : ℕ) :=
  part (takeOne B z) n ((B 4).drop start)
def later (B : Piles) (z start : ℕ) :=
  visit (takeOne B z) ((B 4).drop start)

variable {B : Piles} {z : ℕ} {a b c d : Ticket}
theorem through (start n : ℕ)
    (h : chunk B z start n = true) (next : later B z (start+n) = true) :
    later B z start = true := by
  apply joinPart (takeOne B z) n _ h
  rw [List.drop_drop]
  exact next

theorem near {l : List Ticket} (p : b ∈ l) (dis : a.1 &&& b.1 = 0) : b ∈ neighbors a l :=
  List.mem_filter.mpr ⟨p,beq_iff_eq.mpr dis⟩

theorem result (ok : checkTwo B z a b = true)
    (mc : c ∈ B 3) (md : d ∈ B 2)
    (ac : a.1 &&& c.1 = 0) (ad : a.1 &&& d.1 = 0)
    (bc : b.1 &&& c.1 = 0) (bd : b.1 &&& d.1 = 0) (cd : c.1 &&& d.1 = 0) :
    ∃ k, z.testBit k = true ∧ a.2.2.testBit k = true ∧ b.2.2.testBit k = true ∧
      c.2.2.testBit k = true ∧ d.2.2.testBit k = true := by
  unfold checkTwo at ok
  have v := List.all_eq_true.mp ok c (near (near mc ac) bc)
  have w := List.all_eq_true.mp v d (near (near (near md ad) bd) cd)
  have neq := bne_iff_ne.mp w
  let u := z &&& a.2.2 &&& b.2.2 &&& c.2.2 &&& d.2.2
  have pos : ∃ k, u.testBit k = true := by
    by_contra! e
    exact neq (Nat.eq_of_testBit_eq (fun k => by change u.testBit k = _; simp [e k]))
  obtain ⟨k,g⟩ := pos
  simp only [u,Nat.testBit_and,Bool.and_eq_true] at g
  exact ⟨k,g.1.1.1.1,g.1.1.1.2,g.1.1.2,g.1.2,g.2⟩

theorem scan (ok : later B z 0 = true)
    (ma : a ∈ B 4) (mb : b ∈ B 4) (mc : c ∈ B 3) (md : d ∈ B 2)
    (ne : a ≠ b) (ab : a.1 &&& b.1 = 0) (ba : b.1 &&& a.1 = 0)
    (ac : a.1 &&& c.1 = 0) (ad : a.1 &&& d.1 = 0)
    (bc : b.1 &&& c.1 = 0) (bd : b.1 &&& d.1 = 0) (cd : c.1 &&& d.1 = 0) :
    ∃ k, z.testBit k = true ∧ a.2.2.testBit k = true ∧ b.2.2.testBit k = true ∧
      c.2.2.testBit k = true ∧ d.2.2.testBit k = true := by
  have vs : visit (takeOne B z) (B 4) = true := ok
  obtain ⟨x,p,t,h,l⟩ := firstVisit (S := {a,b}) vs ⟨a,by simp,ma⟩
  rcases mem_insert.mp p with rfl|e
  · have u := l b (by simp [Ne.symm ne]) mb
    exact result (List.all_eq_true.mp h b (near u ab)) mc md ac ad bc bd cd
  obtain rfl := mem_singleton.mp e
  have u := l a (by simp [ne]) ma
  obtain ⟨k,q,r,s,g,f⟩ := result (List.all_eq_true.mp h a (near u ba)) mc md bc bd ac ad cd
  exact ⟨k,q,s,r,g,f⟩

end EFL13M33Three.QuadNine.Stripe3.FourPair
