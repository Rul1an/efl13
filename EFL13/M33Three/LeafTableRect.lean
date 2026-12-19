module
public import EFL13.M33Three.LeafTableGridEnd
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Table
open EFLF3 EFL13M33Three.Outside.ShortPure Five
variable {ι : Type} [Fintype ι] {v : ι → P}
variable {B : ι → ι → Option C} {W F : ι → Finset C} {T : Finset C}
variable {G : ι → ι → Prop} {p q : P} {U V : Line} {a b : ι}

theorem dark (S : Finset C) (h : S.card ≤ 1) : ∃ t : C, t ∉ pale ∧ t ∉ S := by
  obtain ⟨t,m,n⟩ := exists_mem_notMem_of_card_lt_card
    (show S.card < paleᶜ.card by rw [card_compl,Fintype.card_fin,show pale.card = 4 by decide]; omega)
  exact ⟨t,mem_compl.mp m,n⟩

theorem spare (U V : Finset C) (u : U.card ≤ 4) (v : V.card ≤ 4) :
    ∃ a : C, ∃ b : C, a ∉ U ∧ b ∉ V ∧ a ≠ b := by
  obtain ⟨a,_,m⟩ := exists_mem_notMem_of_card_lt_card
    (show U.card < (univ : Finset C).card by rw [card_univ,Fintype.card_fin]; omega)
  obtain ⟨b,_,n⟩ := exists_mem_notMem_of_card_lt_card
    (show (insert a V).card < (univ : Finset C).card by
      have := card_insert_le a V
      rw [card_univ,Fintype.card_fin]; omega)
  simp only [mem_insert,not_or] at n
  exact ⟨a,b,m,n.2,Ne.symm n.1⟩

def rect (t a b e f : C) : I4 → I4 → Option C :=
  quad (quad none (some t) (some a) (some e))
       (quad (some t) none (some b) (some f))
       (quad (some a) (some b) none none)
       (quad (some e) (some f) none none)

structure Rectangle (F : I4 → Finset C) (B : I4 → I4 → Option C) : Prop where
  mask : ∀ p q, B p q ≠ none ↔ must p q
  symm : ∀ p q, B p q = B q p
  free : ∀ p q i, B p q = some i → i ∉ F p
  proper : ∀ p q r i, B p q = some i → B p r = some i → q = r
  dark : ∀ p, (p = 0 ∨ p = 1) → ∃ q, must p q ∧ ∃ i ∉ pale, B p q = some i

theorem rectProper (t a b e f : C) (ab : a ≠ b) (ef : e ≠ f) (ae : a ≠ e)
    (bf : b ≠ f) (at' : a ≠ t) (bt : b ≠ t) (et : e ≠ t) (ft : f ≠ t)
    (x y z : I4) (i : C) (m : rect t a b e f x y = some i) (n : rect t a b e f x z = some i) :
    y = z := by
  rcases index4 x with rfl|rfl|rfl|rfl <;> rcases index4 y with rfl|rfl|rfl|rfl <;>
    rcases index4 z with rfl|rfl|rfl|rfl <;> first | rfl | simp [rect,quad] at m n
  all_goals grind

theorem chooseRect (F : I4 → Finset C) (x : F 0 = ∅) (y : (F 1).card ≤ 1)
    (u : (F 2).card ≤ 2) (w : (F 3).card ≤ 2) : ∃ B, Rectangle F B := by
  obtain ⟨t,td,ty⟩ := dark (F 1) y
  have sm (p : I4) (s : (F p).card ≤ 2) : (insert t (F 1 ∪ F p)).card ≤ 4 := by
    have := card_insert_le t (F 1 ∪ F p)
    have := card_union_le (F 1) (F p)
    omega
  obtain ⟨b,f,m,n,bf⟩ := spare _ _ (sm 2 u) (sm 3 w)
  have st (p : I4) (g : C) (s : (F p).card ≤ 2) : (insert t (insert g (F p))).card ≤ 4 := by
    have := card_insert_le t (insert g (F p))
    have := card_insert_le g (F p)
    omega
  obtain ⟨a,e,j,k,ae⟩ := spare _ _ (st 2 b u) (st 3 f w)
  simp only [mem_insert,mem_union,not_or] at m n j k
  refine ⟨rect t a b e f,?_,?_,?_,rectProper _ _ _ _ _ j.2.1 k.2.1 ae bf j.1 m.1 k.1 n.1,?_⟩
  · intro p q
    rcases index4 p with rfl|rfl|rfl|rfl <;> rcases index4 q with rfl|rfl|rfl|rfl <;>
      simp [rect,quad,must]
  · intro p q
    rcases index4 p with rfl|rfl|rfl|rfl <;> rcases index4 q with rfl|rfl|rfl|rfl <;> rfl
  · intro p q i l
    rcases index4 p with rfl|rfl|rfl|rfl <;> rcases index4 q with rfl|rfl|rfl|rfl <;>
      simp [rect,quad] at l
    all_goals subst i
    all_goals simp [x,ty,m,n,j,k]
  · rintro p (rfl|rfl)
    · exact ⟨1,by decide,t,td,rfl⟩
    · exact ⟨0,by decide,t,td,rfl⟩

end Table
end EFL13M33Three.Outside.Regular.Leaf
