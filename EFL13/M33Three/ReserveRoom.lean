module
public import EFL13.M33Three.ReserveApply
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Reserve
open EFL13Geometry EFL13Completion EFLFan Finset Single
variable {Q A S R M : Family} {T L : Line} {x y z : Fin 13}

def normal (Q : Family) : Line := univ.filter (fun p => degree Q p = 3)
def helpers (Q : Family) (p : Fin 13) := normal Q \ support Q p

theorem seven (b : Balanced Q) : (normal Q).card = 7 := by
  have point (p : Fin 13) (_ : p ∈ univ) :
      (if degree Q p = 2 then 1 else 0) + (if degree Q p = 3 then 1 else 0) +
      (if 4 ≤ degree Q p then 1 else 0) = 1 := by
    have := b.lower p
    split_ifs <;> omega
  have h := sum_congr rfl point
  simp only [sum_add_distrib,← card_filter,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at h
  change (low Q 2).card + (normal Q).card + (high Q).card = 13 * 1 at h
  rw [b.twos,b.fours] at h
  omega

theorem in_support (ht : T ∈ tri Q) (xt : x ∈ T) : T ⊆ support Q x :=
  fun _ h => mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨ht,xt⟩,h⟩

theorem give (lin : Linear Q) (cov : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 3)
    (ht : T ∈ tri Q) (xt : x ∈ T) (h : y ∈ helpers Q x) :
    degree Q y = 3 ∧ y ∉ T ∧ ({x,y} : Line) ∈ pairs Q := by
  obtain ⟨hy,out⟩ := mem_sdiff.mp h
  have ny : y ∉ T := fun a => out (in_support ht xt a)
  have ne : x ≠ y := fun e => ny (e ▸ xt)
  refine ⟨(mem_filter.mp hy).2,ny,mem_filter.mpr ⟨?_,by simp [ne]⟩⟩
  apply (forced_pair lin cov ne).mpr
  rintro ⟨U,hu,xu,yu,ge⟩
  exact out (in_support (mem_filter.mpr ⟨hu,le_antisymm (cap _ hu) ge⟩) xu yu)

theorem enough (lin : Linear Q) (b : Balanced Q)
    (ht : T ∈ tri Q) (xt : x ∈ T) (dx : degree Q x = 3)
    (hy : y ∈ high Q) (yt : y ∈ T) :
    (helpers Q x).Nonempty ∧ ((helpers Q x).card ≤ 1 →
      ∀ p ∈ support Q x, p ≠ y → p ∈ normal Q) := by
  have n := support_size lin x (by omega)
  rw [dx] at n
  have out : y ∉ normal Q := fun h => by
    have := (mem_filter.mp h).2
    have := (mem_filter.mp hy).2
    omega
  have sub : normal Q ∩ support Q x ⊆ (support Q x).erase y := fun p hp =>
    mem_erase.mpr ⟨fun e => out (e ▸ (mem_inter.mp hp).1),(mem_inter.mp hp).2⟩
  have count := card_sdiff_add_card_inter (normal Q) (support Q x)
  rw [seven b] at count
  have size := card_erase_of_mem (in_support ht xt yt)
  have le := card_le_card sub
  unfold helpers
  refine ⟨card_pos.mp (by omega),?_⟩
  intro small p ps ne
  have eq := eq_of_subset_of_card_le sub (by omega)
  exact (mem_inter.mp (eq.symm ▸ (show p ∈ (support Q x).erase y from mem_erase.mpr ⟨ne,ps⟩))).1

theorem neighbour (lin : Linear Q) (ht : T ∈ tri Q) (xt : x ∈ T)
    (yt : y ∈ T) (xy : x ≠ y) (hu : L ∈ (tri Q).erase T) (xl : x ∈ L) :
    y ∉ L := by
  obtain ⟨ne,lq⟩ := mem_erase.mp hu
  intro yl
  exact xy (card_le_one.mp (lin L (mem_filter.mp lq).1 T (mem_filter.mp ht).1 ne)
    x (mem_inter.mpr ⟨xl,xt⟩) y (mem_inter.mpr ⟨yl,yt⟩))

theorem crowded (lin : Linear Q) (b : Balanced Q)
    (ht : T ∈ tri Q) (xt : x ∈ T) (dx : degree Q x = 3)
    (hy : y ∈ high Q) (yt : y ∈ T)
    (few : (helpers Q x).card ≤ 1) (w) (hw : w ∈ helpers Q x)
    (hu : L ∈ (tri Q).erase T) (xl : x ∈ L) :
    L ⊆ (normal Q).erase w := by
  have sub := in_support (mem_erase.mp hu).2 xl
  have xy : x ≠ y := by
    rintro rfl
    have := (mem_filter.mp hy).2
    omega
  intro p hp
  exact mem_erase.mpr ⟨fun e => (mem_sdiff.mp hw).2 (e ▸ sub hp),
    (enough lin b ht xt dx hy yt).2 few _ (sub hp)
      (fun e => neighbour lin ht xt yt xy hu xl (e ▸ hp))⟩
end EFL13M33Three.Outside.Regular.Reserve
