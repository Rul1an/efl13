module
public import EFL13.M34.TwoOverlaps
@[expose] public section

namespace EFLM34Overlap
open Finset EFL13Geometry LL

abbrev Edge := Fin 13 × Fin 13
def line (e : Edge) : EFL13Geometry.Line := {e.1,e.2}
def family (xs : List Edge) : Family := (xs.map line).toFinset
def touching (F : Family) (L : EFL13Geometry.Line) := F.filter (fun N => (L ∩ N).Nonempty)
def atColors (T : Family) (c : EFL13Geometry.Line → Nat) (x : Fin 13) := (thru T x).image c

theorem used_bound (T : Family) (c : EFL13Geometry.Line → Nat) (x y : Fin 13) (b : Bool)
    (shared : b = true → Shared T c x y) :
    (atColors T c x ∪ atColors T c y).card + b.toNat ≤ (thru T x).card + (thru T y).card := by
  let X := atColors T c x
  let Y := atColors T c y
  have hx : X.card ≤ (thru T x).card := card_image_le
  have hy : Y.card ≤ (thru T y).card := card_image_le
  have eq := card_union_add_card_inter X Y
  change (X ∪ Y).card + b.toNat ≤ _
  cases b with
  | false => change _ + 0 ≤ _; omega
  | true =>
    obtain ⟨M,m,N,n,xm,yn,eqc⟩ := shared rfl
    have pos : 0 < (X ∩ Y).card := card_pos.mpr ⟨c M,mem_inter.mpr
      ⟨mem_image.mpr ⟨M,mem_thru.mpr ⟨m,xm⟩,rfl⟩,mem_image.mpr ⟨N,mem_thru.mpr ⟨n,yn⟩,eqc.symm⟩⟩⟩
    change _ + 1 ≤ _
    omega

private theorem insert_color {H : Family} {L : EFL13Geometry.Line} {c : EFL13Geometry.Line → Nat}
    (valid : Valid H c) (new : L ∉ H) {k : Nat} (small : k < 13)
    (unused : k ∉ (touching H L).image c) :
    ∃ d, Valid (insert L H) d ∧ ∀ M ∈ H, d M = c M := by
  let d (M : EFL13Geometry.Line) := if M = L then k else c M
  have agree (M) (m : M ∈ H) : d M = c M := by
    have ne : M ≠ L := by rintro rfl; exact new m
    simp [d,ne]
  have dl : d L = k := by simp [d]
  have free (M) (m : M ∈ H) (meet : (L ∩ M).Nonempty) : c M ≠ k := fun eq =>
    unused (mem_image.mpr ⟨M,mem_filter.mpr ⟨m,meet⟩,eq⟩)
  refine ⟨d,⟨?_,?_⟩,agree⟩
  · intro M m
    rcases mem_insert.mp m with rfl | m
    · simpa only [dl] using small
    · exact (agree M m) ▸ valid.1 M m
  · intro M m N n ne meet
    by_cases ml : M = L
    · subst M
      have nh : N ∈ H := (mem_insert.mp n).resolve_left ne.symm
      rw [dl,agree _ nh]
      exact Ne.symm (free _ nh meet)
    have mh := (mem_insert.mp m).resolve_left ml
    by_cases nl : N = L
    · subst N
      rw [agree _ mh,dl]
      exact free _ mh (by simpa only [inter_comm] using meet)
    have nh := (mem_insert.mp n).resolve_left nl
    rw [agree _ mh,agree _ nh]
    exact valid.2 _ mh _ nh ne meet

def accepts (t : Fin 13 → Nat) (extra : Edge → Bool) : List Edge → Bool
  | [] => true
  | e :: es => accepts t extra es && decide
      ((touching (family es) (line e)).card + t e.1 + t e.2 < 13 + (extra e).toNat)

theorem extend_spokes {T : Family} {c₀ : EFL13Geometry.Line → Nat} (valid : Valid T c₀)
    {t : Fin 13 → Nat} (degree : ∀ x, (thru T x).card ≤ t x) {extra : Edge → Bool}
    (shared : ∀ e, extra e = true → Shared T c₀ e.1 e.2) (es : List Edge)
    (ok : accepts t extra es = true) :
    ∃ c, Valid (T ∪ family es) c ∧ ∀ L ∈ T, c L = c₀ L := by
  induction es with
  | nil => simpa [family] using (show ∃ c, Valid T c ∧ ∀ L ∈ T, c L = c₀ L from ⟨c₀,valid,fun _ _ => rfl⟩)
  | cons e es ih =>
    obtain ⟨past,room⟩ := Bool.and_eq_true_iff.mp ok
    have num := of_decide_eq_true room
    obtain ⟨c,v,agree⟩ := ih past
    have shape : T ∪ family (e::es) = insert (line e) (T ∪ family es) := by
      simp [family,union_insert]
    rw [shape]
    by_cases old : line e ∈ T ∪ family es
    · rw [insert_eq_of_mem old]; exact ⟨c,v,agree⟩
    let used := atColors T c e.1 ∪ atColors T c e.2
    let near := (touching (family es) (line e)).image c
    have sh (bb : extra e = true) : Shared T c e.1 e.2 := by
      obtain ⟨M,m,N,n,x,y,h⟩ := shared e bb
      exact ⟨M,m,N,n,x,y,(agree M m).trans (h.trans (agree N n).symm)⟩
    have bound : used.card + (extra e).toNat ≤ (thru T e.1).card + (thru T e.2).card :=
      used_bound _ _ _ _ _ sh
    have nears : near.card ≤ (touching (family es) (line e)).card := card_image_le
    have size := card_union_le used near
    have few : (used ∪ near).card < (range 13).card := by
      rw [card_range]
      have := degree e.1
      have := degree e.2
      omega
    obtain ⟨k,inside,free⟩ := exists_mem_notMem_of_card_lt_card few
    have fresh : k ∉ (touching (T ∪ family es) (line e)).image c := by
      rintro bad
      obtain ⟨M,m,rfl⟩ := mem_image.mp bad
      obtain ⟨m,meet⟩ := mem_filter.mp m
      apply free
      rcases mem_union.mp m with m | m
      · obtain ⟨z,zl,zm⟩ := meet.imp (fun _ hz => mem_inter.mp hz)
        rcases mem_insert.mp zl with rfl | z₂
        · exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨_,mem_thru.mpr ⟨m,zm⟩,rfl⟩))
        · obtain rfl := mem_singleton.mp z₂
          exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨_,mem_thru.mpr ⟨m,zm⟩,rfl⟩))
      · exact mem_union_right _ (mem_image.mpr ⟨M,mem_filter.mpr ⟨m,meet⟩,rfl⟩)
    obtain ⟨d,dv,dc⟩ := insert_color v old (mem_range.mp inside) fresh
    exact ⟨d,dv,fun M m => (dc M (mem_union_left _ m)).trans (agree M m)⟩

end EFLM34Overlap
