module
public import EFL13.M33Three.QuadNineShelf
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 3600000
variable {F : Finset Line} {L M N : Line} {p : Lab} {u : Shade}
namespace Cells
abbrev Tag := Bool × Bool × Bool × Bool
def tag (Y A B C : Line) (x : Point) : Tag :=
  (decide (x ∈ Y), decide (x ∈ A), decide (x ∈ B), decide (x ∈ C))
def cut (Y A : Line) (b : Bool) := if b then Y ∩ A else Y \ A
variable {Y Z A B C D E G : Line}

theorem splitSize (b : Bool) (h : Y.card = Z.card) (k : (Y ∩ A).card = (Z ∩ B).card) :
    (cut Y A b).card = (cut Z B b).card := by
  cases b
  · have := card_sdiff_add_card_inter Y A
    have := card_sdiff_add_card_inter Z B
    change (Y \ A).card = (Z \ B).card
    omega
  · exact k

theorem swapCut (Y A B : Line) (b : Bool) :
    cut Y A b ∩ B = cut (Y ∩ B) A b := by
  ext x
  cases b <;> simp [cut,and_assoc,and_left_comm,and_comm]

theorem cells (Y A B C : Line) (a b c d : Bool) :
    univ.filter (fun x => tag Y A B C x = (a,b,c,d)) =
      cut (cut (cut (cut univ Y a) A b) B c) C d := by
  ext x
  have law (U V : Line) (v : Bool) : x ∈ cut U V v ↔ x ∈ U ∧ decide (x ∈ V) = v := by
    cases v <;> simp [cut]
  simp only [law,tag,mem_filter,mem_univ,true_and,Prod.mk.injEq,and_assoc]

theorem sameCells (ya : A ⊆ Y) (yb : B ⊆ Y) (yc : C ⊆ Y)
    (zd : D ⊆ Z) (ze : E ⊆ Z) (zg : G ⊆ Z)
    (h : Y.card = Z.card) (ha : A.card = D.card) (hb : B.card = E.card)
    (hc : C.card = G.card) (ab : (A ∩ B).card = (D ∩ E).card)
    (ac : (A ∩ C).card = (D ∩ G).card) (bc : (B ∩ C).card = (E ∩ G).card)
    (abc : (A ∩ B ∩ C).card = (D ∩ E ∩ G).card) (t : Tag) :
    (univ.filter (fun x => tag Y A B C x = t)).card =
    (univ.filter (fun x => tag Z D E G x = t)).card := by
  obtain ⟨a,b,c,d⟩ := t
  rw [cells,cells]
  have sub {U V : Line} (u : U ⊆ Y) (v : V ⊆ Z) (size : U.card = V.card) :
      (cut U Y a).card = (cut V Z a).card := by
    apply splitSize a size
    rw [inter_eq_left.mpr u,inter_eq_left.mpr v,size]
  have rev {U V W H : Line} (eq : (U ∩ V).card = (W ∩ H).card) :
      (V ∩ U).card = (H ∩ W).card := by rw [inter_comm,eq,inter_comm]
  apply splitSize
  all_goals
    try simp only [swapCut]
    apply splitSize
  all_goals
    try simp only [swapCut]
    apply splitSize
  all_goals try simp only [swapCut,univ_inter]
  · apply splitSize a rfl
    simpa only [univ_inter] using h
  · exact sub ya zd ha
  · exact sub yb ze hb
  · exact sub (inter_subset_left.trans yb) (inter_subset_left.trans ze) (rev ab)
  · exact sub yc zg hc
  · exact sub (inter_subset_left.trans yc) (inter_subset_left.trans zg) (rev ac)
  · exact sub (inter_subset_left.trans yc) (inter_subset_left.trans zg) (rev bc)
  · apply sub (inter_subset_right.trans ya) (inter_subset_right.trans zd)
    simpa only [inter_assoc,inter_comm,inter_left_comm] using abc
end Cells
end EFL13M33Three.QuadNine
