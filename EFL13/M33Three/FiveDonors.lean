module
public import EFL13.M33Three.FivePaint

@[expose] public section
namespace EFL13M33Three.FiveBoard
open EFL13Geometry EFL13Completion Finset BKW FiveRup

def used (H : Family) (c : Line → Nat) (x : Point) :=
  (H.filter (fun L => x ∈ L)).image c

theorem assign (H : Family) (size : H.card ≤ 4) :
    ∃ c : Line → Nat, (∀ L ∈ H, c L < 4) ∧ Set.InjOn c ↑H := by
  let f := Fintype.equivFin (↥H)
  let c (L : Line) := if h : L ∈ H then (f ⟨L,h⟩).val else 0
  have ec (L : Line) (h : L ∈ H) : c L = (f ⟨L,h⟩).val := by simp [c,h]
  refine ⟨c,?_,?_⟩
  · intro L hl
    rw [ec L hl]
    exact lt_of_lt_of_le (f ⟨L,hl⟩).isLt (by simpa using size)
  · intro L hl M hm he
    rw [ec L hl,ec M hm] at he
    exact congrArg Subtype.val (f.injective (Fin.ext he))

theorem fromPairs {A B C : Line} {H : Family} {c : Line → Nat}
    (inj : Set.InjOn c ↑H) (two : ∀ L ∈ H, L.card = 2)
    (start : ∀ L ∈ H, ∃ x ∈ L, x ∉ B ∩ C)
    (cap : ∀ x, count (flags A B C x) + (H.filter (fun L => x ∈ L)).card ≤ 4) :
    Rules A B C (used H c) := by
  have both {x y : Point} {i} (hx : i ∈ used H c x) (hy : i ∈ used H c y) :
      ∃ L ∈ H, x ∈ L ∧ y ∈ L ∧ c L = i := by
    obtain ⟨L,hL,rfl⟩ := mem_image.mp hx
    obtain ⟨M,hM,he⟩ := mem_image.mp hy
    obtain ⟨l,a⟩ := mem_filter.mp hL
    obtain ⟨m,b⟩ := mem_filter.mp hM
    have := inj m l he
    subst M
    exact ⟨L,l,a,b,rfl⟩
  have unique {L : Line} (l : L ∈ H) {x y} (a : x ∈ L) (b : y ∈ L) (ne : x ≠ y) :
      L = {x,y} := by
    symm
    apply eq_of_subset_of_card_le
    · exact insert_subset a (singleton_subset_iff.mpr b)
    rw [two L l]
    simp [ne]
  constructor
  · intro x
    exact le_trans (Nat.add_le_add_left card_image_le _) (cap x)
  · intro x y z i xy xz yz hx hy hz
    obtain ⟨L,l,a,b,he⟩ := both hx hy
    obtain ⟨M,m,d,e,eq⟩ := both hx hz
    have id := inj l m (he.trans eq.symm)
    rw [← id,unique l a b xy] at e
    simp [xz.symm,yz.symm] at e
  · intro x y i j xy ij hx ax hy ay
    obtain ⟨L,l,a,b,he⟩ := both hx hy
    obtain ⟨M,m,d,e,eq⟩ := both ax ay
    rw [unique l a b xy] at he
    rw [unique m d e xy] at eq
    exact ij (he.symm.trans eq)
  · intro x bx y by' xy i hx hy
    obtain ⟨L,l,a,b,_⟩ := both hx hy
    obtain ⟨z,hz,nz⟩ := start _ l
    rw [unique l a b xy] at hz
    exact nz ((show ({x,y} : Line) ⊆ B ∩ C from insert_subset bx (singleton_subset_iff.mpr by')) hz)
theorem highPairs (allFrames : ∀ p ∈ frames, Solved p)
    {A B C : Line} (ha : A.card = 2) (hb : B.card = 4) (hc : C.card = 4)
    {H : Family} (size : H.card ≤ 4) (two : ∀ L ∈ H, L.card = 2)
    (start : ∀ L ∈ H, ∃ x ∈ L, x ∉ B ∩ C)
    (cap : ∀ x, count (flags A B C x) + (H.filter (fun L => x ∈ L)).card ≤ 4) :
    ∃ c : Line → Nat, (∀ L ∈ H, c L < 4) ∧ Set.InjOn c ↑H ∧ PaintRows A B C (used H c) := by
  obtain ⟨c,small,inj⟩ := assign H size
  exact ⟨c,small,inj,complete allFrames ha hb hc (fromPairs inj two start cap)⟩
end EFL13M33Three.FiveBoard
