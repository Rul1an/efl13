module
public import EFL13.M33Three.LeafReach
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Reserve
variable {x y p : P} {W : P → Finset C}

def load (H : Family) (L : Line) (c : Line → C) (W : P → Finset C) (i : C) :=
  univ.filter (fun p => i ∈ if p ∈ L then W p else used H c p)

structure Ready (H R : Family) (L : Line) (c : Line → C) (W : P → Finset C) : Prop where
  ok : Valid H c
  dis : Disjoint H R
  pair : Pairs R
  small : ∀ p, d R p ≤ 7 + (W p).card
  outer : ∀ p ∉ L, d R p ≤ 6
  inside : ∀ p ∈ L, ∀ q ∈ L, ∀ r ∈ L, ({p,q} : Line) ∈ R → ({p,r} : Line) ∈ R → q = r
  localReq : ∀ p i, i ∈ W p → p ∈ L ∧ neighbours R p ⊆ Lᶜ ∧ i ∉ used H c p
  cap : ∀ p i, i ∈ W p → (load H L c W i).card ≤ 8

theorem pick (h : Ready H R L c W) (high : 8 ≤ d R x) :
    ∃ i ∈ W x, ∃ y ∉ L, ({x,y} : Line) ∈ R ∧ i ∉ used H c y := by
  obtain ⟨i,m⟩ := card_pos.mp (by have := h.small x; omega : 0 < (W x).card)
  obtain ⟨xl,sub,_⟩ := h.localReq x i m
  have a : x ∈ load H L c W i := by simp [load,xl,m]
  have lt : ((load H L c W i).erase x).card < (neighbours R x).card := by
    rw [card_erase_of_mem a]
    have := h.cap x i m
    have := reach h.pair x
    omega
  obtain ⟨y,hy,no⟩ := exists_mem_notMem_of_card_lt_card lt
  have yl := mem_compl.mp (sub hy)
  refine ⟨i,m,y,yl,near.mp hy,fun mem => no (mem_erase.mpr ⟨?_,?_⟩)⟩
  · exact fun eq => yl (eq.symm ▸ xl)
  · simp [load,yl,mem]

def take (W : P → Finset C) (x : P) (i : C) (p : P) := if p = x then (W p).erase i else W p
def give (c : Line → C) (x y : P) (i : C) (T : Line) := if T = {x,y} then i else c T

theorem old {j : C} (m : j ∈ used (insert {x,y} H) (give c x y i) p) :
    ((p = x ∨ p = y) ∧ i = j) ∨ j ∈ used H c p := by
  obtain ⟨U,u,rfl⟩ := mem_image.mp m
  obtain ⟨r,s⟩ := mem_filter.mp u
  by_cases eq : U = {x,y}
  · subst U
    exact .inl ⟨by simpa using s, by simp [give]⟩
  · exact .inr (mem_image.mpr ⟨U,mem_filter.mpr ⟨(mem_insert.mp r).resolve_left eq,s⟩,by simp [give,eq]⟩)

end Reserve
end EFL13M33Three.Outside.Regular.Leaf
