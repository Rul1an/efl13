module
public import EFL13.M33Three.ReciprocalSixSpec
@[expose] public section
namespace EFL13M33Three.Outside.SmallBook.Six
open EFL13Geometry EFL13Completion EFLMask Finset
variable {Q : Family}
set_option maxHeartbeats 6400000

open EFLFastCheck
def Through (R : Finset ℕ) (i : Low) := R.filter (fun v => v.testBit (6+i.val))
structure Ready (R : Finset ℕ) (b : List ℕ) : Prop where
  fixed : ∀ x ∈ b, x ∈ R
  lin : ∀ x ∈ R, ∀ y ∈ R, fkeep x y = true
  count : ∀ i, (Through R i).card = 3
  listed : ∀ i, ∀ x ∈ Through R i, x ∈ candidates b i

theorem ordered (s : Finset ℕ) (n : s.card = 3) :
    ∃ x y z, x < y ∧ y < z ∧ s = {x,y,z} := by
  have pos : s.Nonempty := card_pos.mp (by omega)
  let x := s.min' pos
  have hx : x ∈ s := min'_mem s pos
  obtain ⟨a,b,ne,eq⟩ := card_eq_two.mp (show (s.erase x).card = 2 by rw [card_erase_of_mem hx,n])
  have lower (v) (m : v ∈ ({a,b} : Finset ℕ)) : x < v := by
    rw [← eq] at m
    exact lt_of_le_of_ne (min'_le _ _ (mem_erase.mp m).2) (mem_erase.mp m).1.symm
  have same : s = {x,a,b} := by rw [← eq,insert_erase hx]
  rcases lt_or_gt_of_ne ne with l|l
  · exact ⟨x,a,b,lower a (by simp),l,same⟩
  exact ⟨x,b,a,lower b (by simp),l,by rw [pair_comm b a];exact same⟩

theorem chooseTicket {R : Finset ℕ} {b : List ℕ} (h : Ready R b) (i : Low) :
    ∃ t ∈ rows b i, t.1 = flags t.2 ∧ ∀ x ∈ t.2, x ∈ R ∧ x ∈ doubles i := by
  obtain ⟨x,y,z,xy,yz,eq⟩ := ordered _ (h.count i)
  have f (v) (m : v ∈ [x,y,z]) : v ∈ R ∧ v ∈ candidates b i := by
    have th : v ∈ Through R i := by rw [eq];simpa using m
    exact ⟨(mem_filter.mp th).1,h.listed i v th⟩
  have fx := f x (by simp)
  have fy := f y (by simp)
  have fz := f z (by simp)
  have req : (must b i).all (fun u => [x,y,z].contains u) = true := by
    apply List.all_eq_true.mpr
    intro u m
    obtain ⟨mb,bit⟩ := List.mem_filter.mp m
    have th : u ∈ Through R i := mem_filter.mpr ⟨h.fixed u mb,bit⟩
    rw [eq] at th
    simpa using th
  refine ⟨ticket b [x,y,z],?_,rfl,?_⟩
  · exact List.mem_flatMap.mpr ⟨x,fx.2,List.mem_flatMap.mpr ⟨y,List.mem_filter.mpr
      ⟨fy.2,by simp [xy,h.lin x fx.1 y fy.1]⟩,List.mem_map.mpr ⟨z,List.mem_filter.mpr
      ⟨fz.2,by simp only [Bool.and_eq_true,decide_eq_true_eq,yz,h.lin x fx.1 z fz.1,
        h.lin y fy.1 z fz.1,req,and_self]⟩,rfl⟩⟩⟩
  intro v m
  obtain ⟨l,no⟩ := List.mem_filter.mp m
  refine ⟨(f v l).1,(List.mem_append.mp (f v l).2).resolve_left ?_⟩
  intro hit
  have k := (List.mem_filter.mp hit).1
  simp [k] at no
end EFL13M33Three.Outside.SmallBook.Six
