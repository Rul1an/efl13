module
public import EFL13.M33Three.FiveHighClosed
public import EFL13.M33Three.Tri344Cover

@[expose] public section
namespace EFL13M33Three.TriFive
open Tri345 FourRepair EFL13Geometry EFL13Completion Finset BKW NineSplit
open Outside Outside.Regular FiveBoard
variable {Q H : Family} {T A B C : Line} {a b c k x y z : Fin 13} {g : Line → Fin 13}

def root (a b c : Point) (r : Nat) := if r = 0 then a else if r = 1 then b else c

def Band (H : Family) (d : Line → Nat) (A B C : Line) (F : Nat → Point → Nat)
    (a b c : Point) (i : Nat) (L : Line) : Prop :=
  (L ∈ H ∧ d L = i) ∨ ∃ r x, Entry A B C r x ∧ F r x = i ∧ L = {root a b c r,x}

theorem bandsFive (eq : T = {a,b,c}) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (out : ∀ r x, Entry A B C r x → x ∉ T) (avoid : ∀ L ∈ H, Disjoint L T)
    {d : Line → Nat} (small : ∀ L ∈ H, d L < 4) (inj : Set.InjOn d ↑H)
    (rows : PaintRows A B C (used H d)) :
    ∃ R : Fin 4 → Family, (∀ i, SeparateLines (R i)) ∧ (∀ L ∈ H, ∃ i, L ∈ R i) ∧
      ∀ r x, Entry A B C r x → ∃ i, ({root a b c r,x} : Line) ∈ R i := by
  classical
  obtain ⟨F,ok,row,col⟩ := rows
  let R (i : Fin 4) := (univ : Family).filter (Band H d A B C F a b c i.val)
  have mem {L i} : L ∈ R i ↔ Band H d A B C F a b c i.val L := by simp [R]
  have rt (r) : root a b c r ∈ T := by
    unfold root
    split_ifs <;> simp [eq]
  have diff {r s x y} (rx : Entry A B C r x) (sy : Entry A B C s y) (ne : r ≠ s) :
      root a b c r ≠ root a b c s := by
    rcases rx with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;>
      rcases sy with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;>
      simp [root] <;> grind
  have apart {L r x} (l : L ∈ H) (rx : Entry A B C r x) (e : d L = F r x) :
      Disjoint L ({root a b c r,x} : Line) := by
    apply disjoint_left.mpr
    intro w wl wm
    rcases mem_insert.mp wm with h|h
    · exact disjoint_left.mp (avoid L l) wl (h.symm ▸ rt r)
    rw [mem_singleton.mp h] at wl
    exact (ok r x rx).2 (mem_image.mpr ⟨L,mem_filter.mpr ⟨l,wl⟩,e⟩)
  refine ⟨R,?_,fun L l => ⟨⟨d L,small L l⟩,mem.mpr (.inl ⟨l,rfl⟩)⟩,
    fun r x h => ⟨⟨F r x,(ok r x h).1⟩,mem.mpr (.inr ⟨r,x,h,rfl,rfl⟩)⟩⟩
  intro i L l M m ne
  rcases mem.mp l with ⟨hl,el⟩|⟨r,x,rx,el,rfl⟩ <;>
    rcases mem.mp m with ⟨hm,em⟩|⟨s,y,sy,em,rfl⟩
  · exact (ne (inj hl hm (el.trans em.symm))).elim
  · exact apart hl sy (el.trans em.symm)
  · exact (apart hm rx (em.trans el.symm)).symm
  have e := el.trans em.symm
  have rs : r ≠ s := by
    rintro rfl
    by_cases h : x = y
    · exact ne (by rw [h])
    exact row _ _ _ rx sy h e
  have xy : x ≠ y := by
    rintro rfl
    exact col _ _ _ rx sy rs e
  have ry : root a b c r ≠ y := fun h => out _ _ sy (h ▸ rt r)
  have xs : x ≠ root a b c s := fun h => out _ _ rx (h.symm ▸ rt s)
  simp [xy.symm,ry.symm,xs.symm,(diff rx sy rs).symm]
end EFL13M33Three.TriFive
