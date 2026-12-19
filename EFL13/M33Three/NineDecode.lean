module
public import EFL13.M33Three.NineAtlas
@[expose] public section
namespace EFL13M33Three.NineSplit
open EFL13Geometry EFL13Completion Finset BKW
open EFL13RankSixCatalogue EFL13M33Stars Outside Seven

def Rep (d : Deck) (X : Line) := ∃ r ∈ d, line r.1 = X
def Tail (d : Deck) (X : Line) := ∃ r ∈ d.drop 6, line r.1 = X ∧ r.1 < 8192

noncomputable def pickCol (d : Deck) (X : Line) : Col := by
  classical
  exact if h : Tail d X then h.choose else if k : Rep d X then k.choose else (0,0)

theorem tail_spec {d : Deck} {X : Line} (h : Tail d X) :
    pickCol d X ∈ d.drop 6 ∧ line (pickCol d X).1 = X ∧ (pickCol d X).1 < 8192 := by
  rw [pickCol,dite_eq_left h]
  exact h.choose_spec

theorem pick_spec {d : Deck} {X : Line} (h : Rep d X) :
    pickCol d X ∈ d ∧ line (pickCol d X).1 = X := by
  by_cases k : Tail d X
  · have a := tail_spec k
    exact ⟨List.mem_of_mem_drop a.1,a.2.1⟩
  rw [pickCol,dite_eq_right k,dite_eq_left h]
  exact h.choose_spec

noncomputable def shade (d : Deck) (i : Nat) (X : Line) : Fin 13 :=
  ⟨atRow (pickCol d X).2 i % 13, Nat.mod_lt _ (by decide)⟩

theorem shade_val {d : Deck} {i : Nat} (geo : Geometry d i) {X : Line} (h : Rep d X) :
    (shade d i X).val = atRow (pickCol d X).2 i := by
  exact Nat.mod_eq_of_lt (lt_trans (geo.1 _ (pick_spec h).1) (by decide : 9 < 13))

theorem apart {m n : Nat} (small : m < 8192) (dis : Disjoint (line m) (line n)) :
    m &&& n = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases h : m.testBit i = true
  · have lt : i < 13 := by
      by_contra! hi
      have bound : m < 2^i := lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide : 0 < 2) hi)
      rw [Nat.testBit_lt_two_pow bound] at h
      contradiction
    have no : n.testBit i ≠ true := fun bit => disjoint_left.mp dis
      (show (⟨i,lt⟩ : Fin 13) ∈ line m from mem_line.mpr h) (mem_line.mpr bit)
    simp [Bool.eq_false_iff.mpr no]
  simp [Bool.eq_false_iff.mpr h]

theorem shade_ne {d : Deck} {i : Nat} (geo : Geometry d i) {X Y : Line}
    (hx : Rep d X) (hy : Rep d Y) (ne : X ≠ Y) (hit : (X ∩ Y).Nonempty) :
    shade d i X ≠ shade d i Y := by
  obtain ⟨r,er⟩ := pick_spec hx
  obtain ⟨s,es⟩ := pick_spec hy
  intro e
  have v := congrArg Fin.val e
  rw [shade_val geo hx,shade_val geo hy] at v
  apply geo.2.2 _ r _ s (fun h => ne (er.symm.trans ((congrArg line h).trans es))) _ v
  rw [← er,← es] at hit
  obtain ⟨x,xx⟩ := hit
  obtain ⟨a,b⟩ := mem_inter.mp xx
  intro eq
  have bit := congrArg (fun w : Nat => w.testBit x.val) eq
  simp [Nat.testBit_and,mem_line.mp a,mem_line.mp b] at bit
end EFL13M33Three.NineSplit
