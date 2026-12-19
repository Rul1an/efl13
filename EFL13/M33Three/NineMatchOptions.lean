module
public import EFL13.M33Three.NineMatchFinish
public import EFL13.M33Three.QuadSixABLabels
@[expose] public section

namespace EFL13M33Three.NineMatch
open EFL13M33Stars EFL13Geometry EFL13RankSixCatalogue Finset
attribute [local instance 2500] Finset.decidableDforallFinset

def exterior : Line := (line 15 ∪ line 120)ᶜ
def innerPt (k : Fin 7) : Fin 13 := ⟨k.val,by omega⟩
def mixedLine (x y : Fin 6) (k : Fin 7) : Line := {SixAB.outsidePt x,SixAB.outsidePt y,innerPt k}
def mixedMask (x y : Fin 6) (k : Fin 7) : Nat := mask (7+x.val) ||| mask (7+y.val) ||| mask k.val

private theorem fixed : ∀ (x y : Fin 6) (k : Fin 7),
    line (mixedMask x y k) = mixedLine x y k := by decide +kernel
private theorem outer_bit : ∀ p : Fin 13, p ∈ exterior ↔ 7 ≤ p.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem table : ∀ j ∈ SixAB.reps, ∀ (x y : Fin 6) (k : Fin 7), x ≠ y →
    (mixedLine x y k ∉ decoded (SixAB.anchors j)) ∧
    ((∀ L ∈ decoded (SixAB.anchors j), (L ∩ mixedLine x y k).card ≤ 1) →
      mixedMask x y k ∈ options j (x.val,y.val)) := by decide +kernel

/-- Two specified exterior endpoints of a physical triple determine an admissible
mixed-line mask. Linearity supplies all three pair-availability tests in options. -/
theorem option_of_line {Q : Family} (lin : Linear Q) {j : Nat} (rep : j ∈ SixAB.reps)
    (base : decoded (SixAB.anchors j) ⊆ Q) {T : Line} (hT : T ∈ Q) (three : T.card = 3)
    {x y : Fin 6} (ne : x ≠ y) (endpoints : exterior ∩ T = {SixAB.outsidePt x,SixAB.outsidePt y}) :
    ∃ n ∈ options j (x.val,y.val), line n = T := by
  have diff : SixAB.outsidePt x ≠ SixAB.outsidePt y := by
    intro eq
    apply ne
    apply Fin.ext
    have e := congrArg Fin.val eq
    simpa [SixAB.outsidePt] using e
  have size := card_sdiff_add_card_inter T exterior
  rw [inter_comm, endpoints,card_pair diff,three] at size
  obtain ⟨z,eq⟩ := card_eq_one.mp (show (T \ exterior).card = 1 by omega)
  have hz : z ∈ T \ exterior := eq ▸ mem_singleton_self z
  have notOut := (mem_sdiff.mp hz).2
  have lt : z.val < 7 := by
    rw [outer_bit] at notOut
    omega
  let k : Fin 7 := ⟨z.val,lt⟩
  have core : mixedLine x y k = T := by
    have union : (exterior ∩ T) ∪ (T \ exterior) = T := by ext a; simp; tauto
    rw [endpoints,eq] at union
    simpa [mixedLine,innerPt,k] using union
  obtain ⟨different,possible⟩ := table j rep x y k ne
  refine ⟨mixedMask x y k,possible (fun L hL => ?_),(fixed x y k).trans core⟩
  rw [core] at different ⊢
  exact lin L (base hL) T hT (fun eq => different (eq ▸ hL))

end EFL13M33Three.NineMatch
