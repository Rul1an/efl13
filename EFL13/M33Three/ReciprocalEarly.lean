module
public import EFL13.M33Three.ReciprocalPool
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.Pool
open Finset EFLOuter
open EFL13Geometry (Family)
open Stripe3 (Listed marks_bit)
set_option maxHeartbeats 3200000
def pool (roots : Rep) (D : Stripe3.Board) (x : ℕ) :=
  (grow roots (10-x) x 1023).map (record D)
variable {T R : Family} {roots : Rep} {D : Stripe3.Board}
theorem match_ticket {x : ℕ} (D : Stripe3.Board) (ls : Listed T roots) (tr : ∀ M ∈ T, M.card = 3) (h : Row firstTen R)
    (size : R.card = x) (sub : R ⊆ net firstTen T) :
    ∃ v ∈ pool roots D x, Matches D R v := by
  have small : x ≤ 10 := by
    have le := card_le_card h.subset
    rw [h.card,size,firstTen,card_map,card_univ,Fintype.card_fin] at le
    omega
  obtain ⟨r,m,eq⟩ := cover ls tr (10-x) x firstTen Subset.rfl
    (by rw [firstTen,card_map,card_univ,Fintype.card_fin];omega) R h size sub
  rw [firstMask] at m
  refine ⟨record D r,List.mem_map.mpr ⟨r,m,rfl⟩,?_⟩
  constructor
  · intro i
    rw [record,eq,List.mem_toFinset]
    exact marks_bit r i
  · exact fun _ _ z valid => rowOK eq z valid
  · exact fun _ z => (good (D := D) (r := r) z).1

theorem via {a b c : ℕ} (ok : check roots D = true)
    (test : Cover (pool roots D a) (pool roots D b) (pool roots D c)) : Entry roots a b c := by
  intro T A B C ls tr ra rb rc sa sb sc ab ac bc x y z
  obtain ⟨i,m,h⟩ := match_ticket D ls tr ra x sa
  obtain ⟨j,n,d⟩ := match_ticket D ls tr rb y sb
  obtain ⟨l,p,e⟩ := match_ticket D ls tr rc z sc
  have hit := test i m j n l p (h.apart d ab) (h.apart e ac) (d.apart e bc)
  have ex : ∃ k, (i.2 &&& j.2 &&& l.2).testBit k = true := by
    by_contra! empty
    exact hit (Nat.eq_of_testBit_eq (fun k => by simp [empty k]))
  obtain ⟨k,hk⟩ := ex
  simp only [Nat.testBit_and,Bool.and_eq_true] at hk
  obtain ⟨g,w,f⟩ := colors ls ok (h.live k hk.1.1)
  exact ⟨g,w,h.valid k g hk.1.1 (fun _ q => f _ (sa q)),d.valid k g hk.1.2 (fun _ q => f _ (sb q)),
    e.valid k g hk.2 (fun _ q => f _ (sc q))⟩
end EFL13M33Three.QuadNine.Walk10.Pool
