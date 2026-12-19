module
public import EFL13.M33Three.LeafPentRound
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Pent
open EFLF3 EFL13M33Three.Outside.ShortPure Sharp DoubleStar
variable {x y z p : P} {U V W T D F : Line} {B S : Family} {f : Line → Line}

namespace Round

theorem escape {M N D : Finset ℕ} {u : ℕ} (both : (M ∩ N).card ≤ 4)
    (a : u ∈ M) (b : u ∈ N) (four : D.card = 4) (out : u ∉ D) :
    ∃ c ∈ D, c ∉ M ∨ c ∉ N := by
  by_contra! h
  have sub : insert u D ⊆ M ∩ N := by
    intro i m
    rcases mem_insert.mp m with rfl|v
    · exact mem_inter.mpr ⟨a,b⟩
    exact mem_inter.mpr (h i v)
  have := card_le_card sub
  rw [card_insert_of_notMem out, four] at this
  omega

theorem shift (z i j : ℕ) (hi : i < 11) (hj : j < 11)
    (eq : (z+i)%11 = (z+j)%11) : i = j := by omega

def colours (w : List ℕ) (e : Edges) : Finset ℕ := (palette w e).toFinset

theorem changeSpoke {D : Finset ℕ} {z : ℕ} {M N : Finset ℕ} (both : (M ∩ N).card ≤ 4)
    (a : (z+z)%11 ∈ M) (b : (z+z)%11 ∈ N) (four : D.card = 4) (out : z ∉ D)
    (small : ∀ i ∈ D, i < 11) (hz : z < 11) :
    ∃ i ∈ D, (z+i)%11 ∉ M ∨ (z+i)%11 ∉ N := by
  let f (i : ℕ) := (z+i)%11
  have inj : Set.InjOn f ↑D := fun i m j n => shift z i j (small _ m) (small _ n)
  have size : (D.image f).card = 4 := (card_image_of_injOn inj).trans four
  have free : (z+z)%11 ∉ D.image f := by
    intro m
    obtain ⟨i,u,v⟩ := mem_image.mp m
    exact out ((shift z i z (small i u) hz v) ▸ u)
  obtain ⟨c,m,h⟩ := escape both a b size free
  obtain ⟨i,u,rfl⟩ := mem_image.mp m
  exact ⟨i,u,h⟩

theorem bound {A B : List ℕ} (h : (A.filter fun c => B.contains c).length ≤ 4) :
    (A.toFinset ∩ B.toFinset).card ≤ 4 := by
  have e : A.toFinset ∩ B.toFinset = (A.filter fun c => B.contains c).toFinset := by
    ext x; simp
  rw [e]
  exact (List.toFinset_card_le _).trans h

theorem rows (r s k l : ℕ) (h : Shape r s k l) :
    ∃ w : List ℕ, w.length = 11 ∧ w.toFinset = range 11 ∧ w.Nodup ∧
      (palette w (rowA r s k l)).Nodup ∧ (palette w (rowB r s k l)).Nodup ∧
      (r = 0 → s ≠ 0 → (colours w (rowA r s k l) ∩ colours w (rowB r s k l)).card ≤ 4) := by
  obtain ⟨w,ok⟩ := labels r s k l h
  simp [valid] at ok
  obtain ⟨⟨⟨⟨⟨len,small⟩,nd⟩,a⟩,b⟩,both⟩ := ok
  have all : w.toFinset = range 11 := by
    apply eq_of_subset_of_card_le
    · intro i m
      exact mem_range.mpr (small i (List.mem_toFinset.mp m))
    rw [card_range,List.toFinset_card_of_nodup nd,len]
  refine ⟨w,len,all,nd,a,b,?_⟩
  intro u v
  apply bound
  simpa [u,v] using both

end Round
end Pent
end EFL13M33Three.Outside.Regular.Leaf
