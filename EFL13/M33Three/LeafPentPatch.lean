module
public import EFL13.M33Three.LeafPentGap
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Pent
open EFLF3 EFL13M33Three.Outside.ShortPure Sharp DoubleStar
namespace Round
variable {a b : P → P} {O : Line} {t i j : ℕ} {u : ℕ → P}
variable {x y p q z : P} {U V : Line} {d : P → ℕ} {M N : Finset ℕ}

variable {f : Line → ℕ} {R : Line} {c : ℕ}

structure Patch (Q : Family) (x y : P) (a b : P → P) (d : P → ℕ) (f : Line → ℕ)
    (R : Line) (c : ℕ) : Prop where
  cover : Handles (field x y) x y a b R
  cap : c < 13
  outside : ∀ U ∈ extra Q x y, f U = c → Disjoint R U
  original : ∀ U ∈ Q, U ∉ extra Q x y → Old x y a b d U c → Disjoint R U

theorem patch (lin : Linear Q) (h : Numbered (field x y) a b d M N)
    (one : (still (field x y) a).card = 1)
    (nb : (extra Q x y).card = 2 → (still (field x y) b).card = 3)
    (few : (extra Q x y).card ≤ 2) (paint : ExtraPaint (extra Q x y) f) :
    ∃ R c, Patch Q x y a b d f R c := by
  by_cases common : ∃ z ∈ field x y, a z = z ∧ b z = z
  case neg =>
    exact ⟨∅,11,fun p m r s => (common ⟨p,m,r,s⟩).elim,by decide,by simp,by simp⟩
  obtain ⟨z,m,az,bz⟩ := common
  have same (p) (pm : p ∈ field x y) (ap : a p = p) : p = z :=
    card_le_one.mp one.le _ (memStill.mpr ⟨pm,ap⟩) _ (memStill.mpr ⟨m,az⟩)
  have left : Handles (field x y) x y a b {x,z} := by
    intro p pm ap _
    rw [same p pm ap]; exact .inl rfl
  have right : Handles (field x y) x y a b {y,z} := by
    intro p pm ap _
    rw [same p pm ap]; exact .inr rfl
  rcases spare (extra Q x y) f z with ⟨k,high,ok⟩|⟨U,u,V,v,diff,zu,zv⟩
  · refine ⟨{x,z},k,left,by omega,?_,?_⟩
    · intro T t e
      apply disjoint_left.mpr
      intro p i j
      rcases mem_insert.mp i with rfl|e'
      · exact (memExtra.mp t).2.1 j
      exact ok T t e (mem_singleton.mp e' ▸ j)
    intro T _ _ old
    have := old.low
    omega
  have two : (extra Q x y).card = 2 := by
    by_contra v'
    exact diff (card_le_one.mp (show (extra Q x y).card ≤ 1 by omega) _ u _ v)
  obtain ⟨p,pm,ne,w,hole⟩ := gap lin h m az bz (nb two) u v diff zu zv
  have skip (T) (t : T ∈ extra Q x y) : f T ≠ ink d z p := by
    have := inkLt d z p
    have := paint.high T t
    omega
  rcases hole with hole|hole
  · refine ⟨{x,z},ink d z p,left,(inkLt _ _ _).trans (by decide),fun T t e => (skip T t e).elim,?_⟩
    intro T t out old
    apply disjoint_left.mpr
    intro q r s
    rcases mem_insert.mp r with rfl|r
    · exact hole (RowUse.inPalette h.first (old.atX s))
    exact vacated lin h m pm ne w t out old (mem_singleton.mp r ▸ s)
  refine ⟨{y,z},ink d z p,right,(inkLt _ _ _).trans (by decide),fun T t e => (skip T t e).elim,?_⟩
  intro T t out old
  apply disjoint_left.mpr
  intro q r s
  rcases mem_insert.mp r with rfl|r
  · exact hole (RowUse.inPalette h.secondRow (old.atY s))
  exact vacated lin h m pm ne w t out old (mem_singleton.mp r ▸ s)

end Round
end Pent
end EFL13M33Three.Outside.Regular.Leaf
