module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.EquivFin
@[expose] public section

namespace SixCycle
open Finset

abbrev Vert := Fin 7
abbrev Graph := Finset (Finset Vert)

def star {α : Type*} [DecidableEq α] (G : Finset (Finset α)) (x : α) := G.filter (fun E => x ∈ E)

def relabel {α β : Type*} [DecidableEq β] (f : α → β) (G : Finset (Finset α)) :
    Finset (Finset β) := G.image (Finset.image f)

theorem relabel_comp {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (f : α → β) (g : β → γ) (G : Finset (Finset α)) :
    relabel g (relabel f G) = relabel (g ∘ f) G := by
  simp only [relabel,image_image]
  apply image_congr
  intro L _
  change (L.image f).image g = L.image (g ∘ f)
  exact image_image

theorem relabel_congr {α β : Type*} [DecidableEq α] [DecidableEq β]
    {X : Finset α} {G : Finset (Finset α)} {f g : α → β}
    (inside : ∀ L ∈ G, L ⊆ X) (eq : ∀ x ∈ X, f x = g x) :
    relabel f G = relabel g G := by
  apply image_congr
  intro L hL
  exact image_congr (fun _ hx => eq _ (inside _ hL hx))

theorem relabel_inverse {α β : Type*} [DecidableEq α] [DecidableEq β]
    {X : Finset α} {G : Finset (Finset α)} (f : α → β) (g : β → α)
    (inside : ∀ L ∈ G, L ⊆ X) (inverse : ∀ x ∈ X, g (f x) = x) :
    relabel g (relabel f G) = G := by
  rw [relabel_comp,relabel_congr (f := g ∘ f) (g := id) inside inverse]
  have h : (Finset.image (id : α → α)) = id := funext (fun _ => image_id)
  unfold relabel
  rw [h,image_id]

theorem card_relabel {α β : Type*} [DecidableEq α] [DecidableEq β]
    {X : Finset α} {G : Finset (Finset α)} {f : α → β}
    (inj : Set.InjOn f (X : Set α)) (inside : ∀ L ∈ G, L ⊆ X) :
    (relabel f G).card = G.card := by
  apply card_image_of_injOn
  intro L hL M hM eq
  have preserve {A B : Finset α} (asub : A ⊆ X) (bsub : B ⊆ X)
      (same : A.image f = B.image f) : A ⊆ B := by
    intro x hx
    obtain ⟨y,hy,fy⟩ := mem_image.mp (same ▸ mem_image.mpr ⟨x,hx,rfl⟩)
    rw [← inj (bsub hy) (asub hx) fy]
    exact hy
  exact Subset.antisymm (preserve (inside _ hL) (inside _ hM) eq)
    (preserve (inside _ hM) (inside _ hL) eq.symm)

theorem star_relabel {α β : Type*} [DecidableEq α] [DecidableEq β]
    {X : Finset α} {G : Finset (Finset α)} {f : α → β}
    (inj : Set.InjOn f (X : Set α)) (inside : ∀ L ∈ G, L ⊆ X)
    {x : α} (hx : x ∈ X) :
    star (relabel f G) (f x) = relabel f (star G x) := by
  ext L
  constructor
  · intro h
    obtain ⟨hL,hxL⟩ := mem_filter.mp h
    obtain ⟨E,hE,rfl⟩ := mem_image.mp hL
    obtain ⟨y,hy,same⟩ := mem_image.mp hxL
    have eq := inj (inside E hE hy) hx same
    exact mem_image.mpr ⟨E,mem_filter.mpr ⟨hE,eq ▸ hy⟩,rfl⟩
  · intro h
    obtain ⟨E,hE,rfl⟩ := mem_image.mp h
    obtain ⟨hE,hxE⟩ := mem_filter.mp hE
    exact mem_filter.mpr ⟨mem_image.mpr ⟨E,hE,rfl⟩,mem_image.mpr ⟨x,hxE,rfl⟩⟩

theorem incidence {α : Type*} [DecidableEq α] (X : Finset α) (G : Finset (Finset α))
    (inside : ∀ L ∈ G, L ⊆ X) : ∑ x ∈ X, (star G x).card = ∑ L ∈ G, L.card := by
  simp only [star,card_eq_sum_ones,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro L hL
  rw [← sum_filter]
  have eq : X.filter (fun x => x ∈ L) = L := by
    ext x
    exact ⟨fun h => (mem_filter.mp h).2,fun hx => mem_filter.mpr ⟨inside L hL hx,hx⟩⟩
  simp [eq]

def Regular (G : Graph) : Prop := ∀ v : Vert, (star G v).card = 2

instance (G : Graph) : Decidable (Regular G) := by unfold Regular; infer_instance

def PairOnly (G : Graph) : Prop := ∀ E ∈ G, E.card = 2

def roots : Graph := {{0,1},{0,2}}
def c7 : Graph := {{0,1},{1,2},{2,3},{3,4},{4,5},{5,6},{6,0}}
def c34 : Graph := {{0,1},{1,2},{2,0},{3,4},{4,5},{5,6},{6,3}}

def candidates : Finset Graph := (((univ : Finset Vert).erase 0).powersetCard 2).powersetCard 5

def accepted : Finset Graph :=
  (candidates.filter (fun R => Regular (R ∪ roots))).image (fun R => R ∪ roots)

/-- Select the five edges outside vertex zero once its two neighbours are fixed. -/
theorem mem_accepted {G : Graph} (reg : Regular G) (pairs : PairOnly G)
    (root : star G 0 = roots) : G ∈ accepted := by
  let R := G \ roots
  have card : G.card = 7 := by
    have degrees := incidence univ G (fun _ _ => subset_univ _)
    have left : ∑ v ∈ (univ : Finset Vert), (star G v).card = 14 := by
      calc
        _ = ∑ _v ∈ (univ : Finset Vert), (2 : ℕ) := sum_congr rfl (fun v _ => reg v)
        _ = 14 := by simp
    have right : ∑ E ∈ G, E.card = G.card * 2 := by
      calc
        _ = ∑ _E ∈ G, (2 : ℕ) := sum_congr rfl pairs
        _ = _ := by simp
    rw [left,right] at degrees
    omega
  have rootsSub : roots ⊆ G := by rw [← root]; exact filter_subset _ _
  have split := card_sdiff_add_card_eq_card rootsSub
  have rootSize : roots.card = 2 := by decide +kernel
  have rCard : R.card = 5 := by change R.card + roots.card = G.card at split; omega
  have sub : R ⊆ ((univ : Finset Vert).erase 0).powersetCard 2 := by
    intro L hL
    obtain ⟨hG,absent⟩ := mem_sdiff.mp hL
    refine mem_powersetCard.mpr ⟨?_,pairs L hG⟩
    intro p hp
    apply mem_erase.mpr
    refine ⟨?_,mem_univ _⟩
    intro eq
    exact absent (root ▸ mem_filter.mpr ⟨hG,eq ▸ hp⟩)
  have glue : R ∪ roots = G := sdiff_union_of_subset rootsSub
  exact mem_image.mpr ⟨R,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sub,rCard⟩,glue.symm ▸ reg⟩,glue⟩

private theorem pair_at {L : Finset Vert} (size : L.card = 2) (zero : 0 ∈ L) :
    ∃ a : Vert, a ≠ 0 ∧ L = {0,a} := by
  have one : (L.erase 0).card = 1 := by rw [card_erase_of_mem zero,size]
  obtain ⟨a,eq⟩ := card_eq_one.mp one
  have ha : a ∈ L.erase 0 := by rw [eq]; simp
  exact ⟨a,(mem_erase.mp ha).1,by rw [← insert_erase zero,eq]⟩

private theorem fix_root {a b : Vert} (az : a ≠ 0) (bz : b ≠ 0) (ab : a ≠ b) :
    ∃ e : Equiv.Perm Vert, e 0 = 0 ∧ e a = 1 ∧ e b = 2 := by
  let s := Equiv.swap a (1 : Vert)
  have s0 : s 0 = 0 := Equiv.swap_apply_of_ne_of_ne az.symm (by decide)
  have sa : s a = 1 := Equiv.swap_apply_left a 1
  have sb0 : s b ≠ 0 := fun eq => bz (s.injective (eq.trans s0.symm))
  have sb1 : s b ≠ 1 := fun eq => ab (s.injective (sa.trans eq.symm))
  let t := Equiv.swap (s b) (2 : Vert)
  have t0 : t 0 = 0 := Equiv.swap_apply_of_ne_of_ne sb0.symm (by decide)
  have t1 : t 1 = 1 := Equiv.swap_apply_of_ne_of_ne sb1.symm (by decide)
  have tb : t (s b) = 2 := Equiv.swap_apply_left _ _
  refine ⟨s.trans t,?_,?_,tb⟩
  · change t (s 0) = 0
    rw [s0,t0]
  · change t (s a) = 1
    rw [sa,t1]

/-- Every two-regular simple graph may be sent to a graph accepted by the finite test. -/
theorem normalize (G : Graph) (reg : Regular G) (pairs : PairOnly G) :
    ∃ e : Equiv.Perm Vert, relabel e G ∈ accepted := by
  obtain ⟨A,B,ne,eq⟩ := card_eq_two.mp (reg 0)
  have hA : A ∈ star G 0 := by rw [eq]; simp
  have hB : B ∈ star G 0 := by rw [eq]; simp
  obtain ⟨a,az,aEq⟩ := pair_at (pairs A (mem_filter.mp hA).1) (mem_filter.mp hA).2
  obtain ⟨b,bz,bEq⟩ := pair_at (pairs B (mem_filter.mp hB).1) (mem_filter.mp hB).2
  have ab : a ≠ b := by
    intro he
    exact ne (aEq.trans ((show ({0,a} : Finset Vert) = {0,b} by rw [he]).trans bEq.symm))
  obtain ⟨e,e0,ea,eb⟩ := fix_root az bz ab
  have inj := e.injective.injOn (s := (univ : Finset Vert))
  have sub (L) (_ : L ∈ G) : L ⊆ univ := subset_univ _
  refine ⟨e,mem_accepted ?_ ?_ ?_⟩
  · intro v
    obtain ⟨x,rfl⟩ := e.surjective v
    rw [star_relabel inj sub (mem_univ _),
      card_relabel inj (fun L _ => subset_univ L)]
    exact reg x
  · intro L hL
    obtain ⟨E,hE,rfl⟩ := mem_image.mp hL
    rw [card_image_of_injective E e.injective]
    exact pairs E hE
  · rw [← e0,star_relabel inj sub (mem_univ 0),eq,aEq,bEq]
    simp [relabel,roots,e0,ea,eb]

/-- A concrete permutation of one of the two cycle types. -/
structure Model where
  split : Bool
  order : Vert → Vert

def Model.lines (m : Model) : Graph := relabel m.order (if m.split then c34 else c7)

def IsCycleType {α : Type*} [DecidableEq α] (G : Finset (Finset α)) : Prop :=
  ∃ (f : Vert → α), Function.Injective f ∧ (G = relabel f c7 ∨ G = relabel f c34)

theorem model_type (m : Model) (inj : Function.Injective m.order) : IsCycleType m.lines := by
  refine ⟨m.order,inj,?_⟩
  cases h : m.split
  · exact Or.inl (by simp [Model.lines,h])
  · exact Or.inr (by simp [Model.lines,h])

theorem isCycleType_relabel {α β : Type*} [DecidableEq α] [DecidableEq β]
    {G : Finset (Finset α)} {f : α → β} (inj : Function.Injective f)
    (h : IsCycleType G) : IsCycleType (relabel f G) := by
  obtain ⟨g,injective,eq⟩ := h
  refine ⟨f ∘ g,inj.comp injective,?_⟩
  rcases eq with rfl | rfl
  · exact Or.inl (relabel_comp _ _ _)
  · exact Or.inr (relabel_comp _ _ _)

end SixCycle
