module
public import EFL13.M33Three.LeafFiveRelabel
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Five
variable {p : P} {J : Line} {A : Adj} {F : P → Finset C}

theorem internalPalette (ext : p ∉ J) (size : J.card = 4)
    (one : (F p).card ≤ 1) (small : ∀ i ∈ J, (F i).card ≤ 2)
    (symm : ∀ i j, A i j → A j i) (irr : ∀ i, ¬ A i i)
    (two : ∃ i ∈ J, ∃ j ∈ J, i ≠ j ∧ A p i ∧ A p j)
    (tail : ∃ i ∈ J, ∃ j ∈ J, A i j) :
    ∃ B, Internal p (insert p J) A F B := by
  obtain ⟨U,sub,sz⟩ := exists_superset_card_eq one (by decide)
  obtain ⟨z,rfl⟩ := card_eq_one.mp sz
  obtain ⟨a,b,d,e,σ,x,y,u,v,q,inj,rfl,aa,bb,dd,ee,ok⟩ := palette z J F size small
  let f := tab p a b d e
  have lab : Labels p J f := labels ext size q
  let G := fun i j => A (f i) (f j)
  have reach (i : P) (h : i ∈ J) : ∃ k, f k = i ∧ k ≠ 0 := by
    obtain ⟨k,rfl⟩ := (lab.reach i).mp (mem_insert_of_mem h)
    exact ⟨k,rfl,fun k0 => ext ((k0 ▸ h : f 0 ∈ J) |> fun m => lab.leaf ▸ m)⟩
  have twice : Twice G 0 := by
    obtain ⟨i,hi,j,hj,diff,m,n⟩ := two
    obtain ⟨l,rfl,_⟩ := reach i hi
    obtain ⟨r,rfl,_⟩ := reach j hj
    exact ⟨l,r,ne_of_apply_ne f diff,by unfold G; rwa [lab.leaf],by unfold G; rwa [lab.leaf]⟩
  have other : ∃ i j, i ≠ 0 ∧ j ≠ 0 ∧ G i j := by
    obtain ⟨i,hi,j,hj,m⟩ := tail
    obtain ⟨l,rfl,ll⟩ := reach i hi
    obtain ⟨r,rfl,rr⟩ := reach j hj
    exact ⟨l,r,ll,rr,m⟩
  obtain ⟨t,h⟩ := chooseMatrix ok (G:=G) (fun _ _ => symm _ _) (fun _ => irr _) twice other
  exact putBack lab inj (bans ok sub aa bb dd ee) h
end Five
end EFL13M33Three.Outside.Regular.Leaf
