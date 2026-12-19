module
public import EFL13.M33Three.QuadNineVacant
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset EFLOuter
open EFL13Geometry (Family)
set_option maxHeartbeats 2600000
abbrev Choice := ℕ × ℕ
def active (k m s b u : ℕ) : List Choice :=
  (((allRows k).zipIdx).filter (fun z => m.testBit z.2)).map (fun z => (z.2,holes s b u z.1))
def room (n : ℕ) := firstNine.filter (fun x => n.testBit x.val)
variable {C D : Family} {k i j m s b : ℕ} {u : Shade}

theorem point_room (a : ℕ) : nbits a ≤ (room a).card :=
  nbits_le fun _ h v => mem_filter.mpr ⟨h,v⟩

theorem near_room (a d : ℕ) : nbits (a ||| d) ≤ (room a ∪ room d).card := by
  apply nbits_le
  intro x hx h
  rw [Nat.testBit_or,Bool.or_eq_true] at h
  exact mem_union.mpr (h.imp (fun g => mem_filter.mpr ⟨hx,g⟩) (fun g => mem_filter.mpr ⟨hx,g⟩))

theorem same_room {a d : ℕ} (h : room a = room d) :
    a &&& 511 = d &&& 511 := by
  apply Nat.eq_of_testBit_eq
  intro x
  rw [Nat.testBit_and,Nat.testBit_and]
  by_cases v : (511 : ℕ).testBit x = true
  · have g := v
    rw [← firstMask,testBit_mask] at g
    obtain ⟨y,hy,rfl⟩ := mem_map.mp g
    rw [v,Bool.and_true,Bool.and_true]
    apply Bool.eq_iff_iff.mpr
    change a.testBit y.val = true ↔ d.testBit y.val = true
    have e : y ∈ room a ↔ y ∈ room d := by rw [h]
    simpa [room,hy] using e
  · simp [Bool.eq_false_iff.mpr v]

theorem room_four {a d : ℕ} (low : 3 ≤ nbits a) (other : 3 ≤ nbits d)
    (diff : nbits a = 3 → nbits d = 3 → a &&& 511 ≠ d &&& 511) :
    4 ≤ (room a ∪ room d).card := by
  by_contra! h
  have x := point_room a
  have y := point_room d
  have l : room a ⊆ room a ∪ room d := subset_union_left
  have r : room d ⊆ room a ∪ room d := subset_union_right
  have := card_le_card l
  have := card_le_card r
  exact diff (by omega) (by omega) (same_room
    ((eq_of_subset_of_card_le l (by omega)).trans (eq_of_subset_of_card_le r (by omega)).symm))

theorem active_row (inv : backOK s b = true) (h : Row firstNine C) (atC : atRow k C i)
    (bit : m.testBit i = true) :
    ∃ a, (i,a) ∈ active k m s b u.val ∧ room a ⊆ free firstNine (label s) u C := by
  obtain ⟨r,rr,d⟩ := atC
  refine ⟨holes s b u.val r,?_,?_⟩
  · exact List.mem_map.mpr ⟨(r,i),List.mem_filter.mpr
      ⟨List.mk_mem_zipIdx_iff_getElem?.mpr rr,bit⟩,rfl⟩
  · intro x hx
    exact hole_free inv h d (mem_filter.mp hx).1 (mem_filter.mp hx).2

theorem distinct_row (off : Disjoint C D) (pos : 0 < C.card)
    (x : atRow k C i) (y : atRow k D j) : i ≠ j := by
  rintro rfl
  obtain ⟨r,h,e⟩ := x
  obtain ⟨v,g,d⟩ := y
  have eq := Option.some.inj (h.symm.trans g)
  subst v
  obtain ⟨z,hz⟩ := card_pos.mp pos
  have hit : mask z ∈ D.image mask := by rw [d,← e];exact mem_image_of_mem _ hz
  obtain ⟨w,hw,t⟩ := mem_image.mp hit
  exact disjoint_left.mp off hz (mask_injective t ▸ hw)
end EFL13M33Three.QuadNine
