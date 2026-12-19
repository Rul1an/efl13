module
public import EFL13.M33Three.QuadNinePack
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset EFLOuter
open EFL13Geometry (Family)
set_option maxHeartbeats 2600000
def backOK (s b : ℕ) :=
  (List.range 9).all fun x => digit b (digit s x % 9) == x
def exclude (s b : ℕ) (r : List ℕ) : ℕ :=
  r.foldr (fun m z => (m ||| (1 <<< digit b (tone s m))) ||| z) 0
def holes (s b u : ℕ) (r : List ℕ) :=
  511 ^^^ (exclude s b r ||| (1 <<< digit b u))
def nbits (m : ℕ) := ((List.range 9).filter (fun j => m.testBit j)).length
variable {s b u m : ℕ} {r : List ℕ} {R : Family}

theorem bit0 {x y : ℕ} (h : x = y) : (1 <<< x : ℕ).testBit y = true := by
  subst y
  simp [Nat.testBit_shiftLeft]

theorem exclude_member {e : ℕ} (he : e ∈ r) {i : ℕ}
    (hit : e.testBit i = true ∨ digit b (tone s e) = i) :
    (exclude s b r).testBit i = true := by
  induction r with
  | nil => contradiction
  | cons a r ih =>
    rw [show exclude s b (a::r) = (a ||| 1 <<< digit b (tone s a)) ||| exclude s b r from rfl,
      Nat.testBit_or,Bool.or_eq_true]
    rcases List.mem_cons.mp he with rfl|t
    · left
      rw [Nat.testBit_or,Bool.or_eq_true]
      exact hit.imp_right bit0
    · exact .inr (ih t)

theorem hole_free {v : Shade} (inv : backOK s b = true)
    (row : Row firstNine R) (shape : R.image mask = r.toFinset)
    {x : Point} (hx : x ∈ firstNine) (bit : (holes s b v.val r).testBit x.val = true) :
    x ∈ free firstNine (label s) v R := by
  have xt : x.val < 9 := by
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact i.isLt
  have back : digit b (label s x).val = x.val :=
    beq_iff_eq.mp (List.all_eq_true.mp inv x.val (List.mem_range.mpr xt))
  have inR {e : Line} (me : e ∈ R) : mask e ∈ r := by
    rw [← List.mem_toFinset,← shape]
    exact mem_image_of_mem _ me
  have nine := (bit_mask firstNine x).mpr hx
  rw [firstMask] at nine
  rw [holes,Nat.testBit_xor,nine,Nat.testBit_or] at bit
  have off : (exclude s b r).testBit x.val ≠ true := fun d => by simp [d] at bit
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hx,?_⟩,?_⟩
  · intro h
    obtain ⟨e,he,t⟩ := mem_biUnion.mp h
    exact off (exclude_member (inR he) (.inl ((bit_mask _ _).mpr t)))
  · intro h
    rcases mem_insert.mp h with eq|hit
    · rw [eq] at back
      simp [bit0 back] at bit
    · obtain ⟨e,he,d⟩ := mem_image.mp hit
      apply off
      apply exclude_member (inR he)
      right
      rw [tone_eq s (row.inside _ he),d,back]

theorem nbits_le {S : Line}
    (h : ∀ x ∈ firstNine, m.testBit x.val = true → x ∈ S) : nbits m ≤ S.card := by
  let a := (List.range 9).filter (fun j => m.testBit j)
  have nodup : a.Nodup := (List.nodup_range).filter _
  have sub : a.toFinset ⊆ S.map Fin.valEmbedding := by
    intro x hx
    obtain ⟨u,v⟩ := List.mem_filter.mp (List.mem_toFinset.mp hx)
    let i : Fin 9 := ⟨x,List.mem_range.mp u⟩
    exact mem_map.mpr ⟨nineEmb i,h _ (mem_map.mpr ⟨i,mem_univ _,rfl⟩) v,rfl⟩
  have le := card_le_card sub
  rw [List.toFinset_card_of_nodup nodup,card_map] at le
  exact le
end EFL13M33Three.QuadNine
