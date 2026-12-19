module
public import EFL13.M33Three.QuadNineTwoBases
public import EFL13.M33Three.QuadNineFieldClique
@[expose] public section
namespace EFL13M33Three.QuadNine.TwoBases
open Finset EFLOuter LL
open EFL13Geometry (Family)
set_option maxHeartbeats 4200000
def first : PairState := ([3,12,48,192],[5,10,80,288])
def last : PairState := ([3,12,48,192],[5,18,72,288])
def Wide (t : PairState) :=
  ∀ A B C D : Family, A.image mask ⊆ t.1.toFinset → B.image mask ⊆ t.2.toFinset →
    Row firstNine C → Row firstNine D → C.card = 2 → D.card = 2 → Disjoint C D →
    support C ≠ support D →
    ∃ p u, Set.InjOn p (↑firstNine : Set Point) ∧ Rainbow p u A ∧ Rainbow p u B ∧
      Rainbow p u C ∧ Rainbow p u D ∧ 4 ≤ (free firstNine p u C).card ∧
      4 ≤ (free firstNine p u D).card ∧ 6 ≤ (free firstNine p u C ∪ free firstNine p u D).card

variable {F A B C D : Family} {L Y : LL.Line}
theorem wideMove (left : Wide first) (right : Wide last) (nine : Y.card = 9)
    (a : Row Y A) (b : Row Y B) (sa : A.card = 4) (sb : B.card = 2) (off : Disjoint A B)
    (c : Row Y C) (d : Row Y D) (sc : C.card = 2) (sd : D.card = 2)
    (apart : Disjoint C D) (diff : support C ≠ support D) :
    ∃ p u, Set.InjOn p (↑Y : Set Point) ∧ Rainbow p u A ∧ Rainbow p u B ∧
      Rainbow p u C ∧ Rainbow p u D ∧ 4 ≤ (free Y p u C).card ∧
      4 ≤ (free Y p u D).card ∧ 6 ≤ (free Y p u C ∪ free Y p u D).card := by
  obtain ⟨t,mt,σ,base,f,g⟩ := reducePair nine a b sa sb off
  have choose : ∃ v, Wide v ∧ t.1.toFinset ⊆ v.1.toFinset ∧ t.2.toFinset ⊆ v.2.toFinset := by
    simp only [ends,List.mem_cons,List.not_mem_nil,or_false] at mt
    rcases mt with rfl|rfl|rfl|rfl|rfl
    · exact ⟨first,left,by decide,by decide⟩
    all_goals exact ⟨last,right,by decide,by decide⟩
  obtain ⟨v,hv,s1,s2⟩ := choose
  have move {R : Family} {r : Rep} (h : reprOf R σ r) : (send σ R).image mask = r.toFinset := by
    rw [send,image_image];exact h
  have ne : support (send σ C) ≠ support (send σ D) := by
    intro e
    apply diff
    ext x
    rw [← support_send σ C,← support_send σ D,e]
  obtain ⟨p,u,lab,ra,rb,rc,rd,h,k,both⟩ := hv (send σ A) (send σ B) (send σ C) (send σ D)
    (by rw [move f];exact s1) (by rw [move g];exact s2) (base ▸ c.sendTo σ) (base ▸ d.sendTo σ)
    ((send_size σ C).trans sc) ((send_size σ D).trans sd) (send_apart σ apart) ne
  rw [← base] at lab h k both
  rw [free_send,card_map] at h k
  rw [free_send,free_send,← map_union,card_map] at both
  exact ⟨p ∘ σ,u,fun _ i _ j e => σ.injective (lab (mem_map_of_mem σ i) (mem_map_of_mem σ j) e),
    ra.pull,rb.pull,rc.pull,rd.pull,h,k,both⟩

theorem sortAgain (T : Order4 F L) (S : Quad F L)
    (form : T.form = (4,2,2,2))
    (different : support (T.R 1) ≠ support (T.R 2) ∨ support (T.R 1) ≠ support (T.R 3)) :
    ∃ P : Order4 F L, P.form = (4,2,2,2) ∧ support (P.R 2) ≠ support (P.R 3) := by
  by_cases ne : support (T.R 2) ≠ support (T.R 3)
  · exact ⟨T,form,ne⟩
  have d : support (T.R 1) ≠ support (T.R 3) :=
    different.elim (fun h eq => h (eq.trans (not_not.mp ne).symm)) id
  simp only [Order4.form,Prod.mk.injEq] at form
  let e := Equiv.swap (1 : Fin 4) 2
  have same (i : Fin 4) : (T.R (e i)).card = (T.R i).card := by
    rcases (by decide : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) i with rfl|rfl|rfl|rfl
    · rfl
    · exact form.2.2.1.trans form.2.1.symm
    · exact form.2.1.trans form.2.2.1.symm
    · rfl
  have sorted : Antitone (fun i => r F L ((e.trans T.anchor) i).val) := by
    intro i j h
    change r F L (T.anchor (e j)).val ≤ r F L (T.anchor (e i)).val
    rw [← T.size S,← T.size S,same,same,T.size S,T.size S]
    exact T.sorted h
  let P : Order4 F L := ⟨e.trans T.anchor,sorted⟩
  refine ⟨P,?_,d⟩
  simp only [Order4.form,Prod.mk.injEq]
  exact ⟨form.1,form.2.2.1,form.2.1,form.2.2.2⟩
end EFL13M33Three.QuadNine.TwoBases
