module
public import EFL13.M33Three.QuadNineForkCollision
@[expose] public section
namespace EFL13M33Three.QuadNine.Fork
open Finset
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

variable {R : Fin 3 → Matching}

theorem Full.free (h : Full R) {a b c d : Shade}
    (na : a ≠ 0) (nb : b ≠ 0) (nc : c ≠ 0) (nd : d ≠ 0)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (first : ∀ i, ({a,b} : Edge) ∉ R i) (second : ∀ i, ({c,d} : Edge) ∉ R i)
    (u : Shade) :
    ∃ i, ∃ z ∈ ({a,b,c,d,0} : Finset Shade), z ≠ u ∧ z ∉ inks (R i) := by
  let A : Finset Shade := {a,b,c,d,0}
  have size : A.card = 5 := by simp [A,ab,ac,ad,bc,bd,cd,na,nb,nc,nd]
  by_contra! no
  have eq (i) : A = insert u (inks (R i)) := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro z m
      by_cases e : z = u
      · exact mem_insert.mpr (.inl e)
      · exact mem_insert_of_mem (no i z m e)
    · rw [size]
      have := card_insert_le u (inks (R i))
      rw [h.size i] at this
      exact this
  have free (i) : u ∉ inks (R i) := by
    intro m
    have e := eq i
    rw [insert_eq_of_mem m] at e
    have f := h.size i
    rw [← e,size] at f
    contradiction
  have same (i) : inks (R i) = A.erase u := by rw [eq i,erase_insert (free i)]
  have sum : a+b+c+d = u := by
    have s : ∑ x ∈ A, x = a+b+c+d := by
      simp [A,ab,ac,ad,bc,bd,cd,na,nb,nc,nd,add_assoc]
    rw [← s,eq 0,sum_insert (free 0),h.balance 0,add_zero]
  have hu : u ∈ A := by rw [eq 0];exact mem_insert_self _ _
  have mem : u = 0 ∨ listed a b c d u := by
    simp only [A,mem_insert,mem_singleton] at hu
    unfold listed
    tauto
  have nz {z} (e : listed a b c d z) : z ≠ 0 := by
    rcases e with rfl|rfl|rfl|rfl <;> assumption
  have inSet {z} (e : listed a b c d z) (ne : z ≠ u) : z ∈ A.erase u := by
    apply mem_erase.mpr
    refine ⟨ne,?_⟩
    rcases e with rfl|rfl|rfl|rfl <;> simp [A]
  apply fork na nb nc nd ab ac ad bc bd cd mem sum
  · intro z m ne m' ne'
    exact h.collision same z (nz m) (inSet m ne) (inSet m' ne')
  · intro m ne
    exact fourBlocked R h.apart h.two _ (nz m) (fun i => (same i).symm ▸ inSet m ne)
      h.off {a,b} (by simp [ab]) (by simp [na.symm,nb.symm]) first (pairInk ab)
  · intro m ne
    exact fourBlocked R h.apart h.two _ (nz m) (fun i => (same i).symm ▸ inSet m ne)
      h.off {c,d} (by simp [cd]) (by simp [nc.symm,nd.symm]) second (pairInk cd)
end EFL13M33Three.QuadNine.Fork
