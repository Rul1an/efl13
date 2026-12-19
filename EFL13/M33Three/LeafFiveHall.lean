module
public import EFL13.M33Three.LeafFiveActive
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Five
variable {T : Finset C}

def active (L : Line) (R : Family) := L.filter (fun x => 8 ≤ d R x)

theorem assign (few : A.card ≤ 2) (all : ∀ x ∈ A, neighbours R x = Lᶜ)
    (request : ∀ x ∈ A, ∃ i ∈ T, i ∉ used H c x)
    (many : ∀ i ∈ T, 2 ≤ (Lᶜ.filter fun y => i ∉ used H c y).card) :
    ∃ f : P → P, Set.InjOn f ↑A ∧ ∀ x ∈ A,
      f x ∉ L ∧ ({x,f x} : Line) ∈ R ∧ ∃ i, i ∉ used H c x ∧ i ∉ used H c (f x) := by
  choose! g tg miss using request
  let D := fun x : A => Lᶜ.filter fun y => g x ∉ used H c y
  have hall : ∀ Z : Finset A, Z.card ≤ (Z.biUnion D).card := by
    intro Z
    by_cases zero : Z.card = 0
    · omega
    obtain ⟨a,ma⟩ := card_pos.mp (by omega : 0 < Z.card)
    have le : Z.card ≤ 2 := (card_le_univ Z).trans (by rw [Fintype.card_coe]; exact few)
    exact le.trans ((many (g a) (tg a a.property)).trans (card_le_card
      (show D a ⊆ Z.biUnion D from fun _ h => mem_biUnion.mpr ⟨a,ma,h⟩)))
  obtain ⟨b,inj,ok⟩ := (all_card_le_biUnion_card_iff_existsInjective' D).mp hall
  let f := fun x => if h : x ∈ A then b ⟨x,h⟩ else x
  have atA (x) (hx : x ∈ A) : f x = b ⟨x,hx⟩ := dite_eq_left hx
  refine ⟨f,?_,?_⟩
  · intro x hx y hy e
    rw [atA x hx,atA y hy] at e
    exact congrArg Subtype.val (inj e)
  intro x hx
  rw [atA x hx]
  obtain ⟨out,h⟩ := mem_filter.mp (ok ⟨x,hx⟩)
  exact ⟨mem_compl.mp out,near.mp ((all x hx).symm ▸ out),g x,miss x hx,h⟩

theorem finishActive (size : L.card = 5) (ok : Valid H c) (pair : Pairs R) (dis : Disjoint H R)
    (outside : ∀ x ∉ L, d R x ≤ 6)
    (inside : ∀ x ∈ L, ∀ y ∈ L, ∀ z ∈ L, ({x,y} : Line) ∈ R → ({x,z} : Line) ∈ R → y = z)
    (few : (active L R).card ≤ 2) (cross : ∀ x ∈ active L R, neighbours R x ⊆ Lᶜ)
    (request : ∀ x ∈ active L R, ∃ i ∈ T, i ∉ used H c x)
    (many : ∀ i ∈ T, 2 ≤ (Lᶜ.filter fun y => i ∉ used H c y).card) :
    ∃ f : Line → Fin 13, Valid (H ∪ R) f := by
  let W := active L R
  have sub : W ⊆ L := filter_subset _ _
  have n : Lᶜ.card = 8 := by rw [card_compl,Fintype.card_fin,size]
  have all (x) (h : x ∈ W) : neighbours R x = Lᶜ :=
    eq_of_subset_of_card_le (cross x h) (by rw [n]; exact (mem_filter.mp h).2.trans (reach pair x))
  obtain ⟨f,inj,hf⟩ := assign few all request many
  have out (x) (h : x ∈ W) := (hf x h).1
  have edge (x) (h : x ∈ W) := (hf x h).2.1
  let M := band W f
  have inc : M ⊆ R := by
    intro U u
    obtain ⟨x,hx,rfl⟩ := mem_image.mp u
    exact edge x hx
  obtain ⟨b,hb,_⟩ := multiband ok sub inj out (fun x h => (hf x h).2.2) (Disjoint.mono_right inc dis)
  have tail (x) (hx : x ∉ L) : d (R \ M) x ≤ 6 :=
    (card_le_card (filter_subset_filter _ sdiff_subset)).trans (outside x hx)
  have small (x) : d (R \ M) x ≤ 7 := by
    by_cases low : x ∈ L
    · have eq := rowDrop out edge x low
      change d (R \ M) x + _ = d R x at eq
      by_cases a : x ∈ W
      · have le := reach pair x
        rw [all _ a,n] at le
        rw [ite_eq_left a] at eq
        omega
      have m : ¬ 8 ≤ d R x := fun hi => a (mem_filter.mpr ⟨low,hi⟩)
      omega
    exact (tail x low).trans (by decide)
  have thin : Thin (R \ M) := by
    have low (x) (n : d (R \ M) x = 7) : x ∈ L := by
      by_contra no
      have := tail x no
      omega
    exact fun x y z a b d m l => inside x (low x a) y (low y b) z (low z d) (sdiff_subset m) (sdiff_subset l)
  obtain ⟨g,hg,_⟩ := last (fun U h => pair U (sdiff_subset h)) small thin b hb
  rw [union_assoc,union_sdiff_of_subset inc] at hg
  exact ⟨g,hg⟩
end Five
end EFL13M33Three.Outside.Regular.Leaf
