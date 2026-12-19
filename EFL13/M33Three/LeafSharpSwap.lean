module
public import EFL13.M33Three.LeafSharpCut
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Sharp
open EFLF3 EFL13M33Three.Outside.ShortPure
variable {S : Family} {p q : P} {U : Line}
variable {X Y : Line} {x z : P}
def Goes (X Y : Line) (p x z u v : P) :=
    v ∈ Y ∧ ((u ∈ X ∧ (u = x → v ≠ z)) ∨ (u = p ∧ v = z))

/-- A six by six Latin rectangle with xz reassigned to pz. -/
theorem latin (six : X.card = 6) (six' : Y.card = 6) (dis : Disjoint X Y)
    (hx : x ∈ X) (px : p ∉ X) (py : p ∉ Y)
    (shape : ∀ L ∈ S, ∃ u v, Goes X Y p x z u v ∧ L = {u,v}) :
    ∃ c : Line → Fin 6, Valid S c := by
  let a := equivFinOfCardEq six
  let b := equivFinOfCardEq six'
  let r := fun u => if u = p then x else u
  let lab (u : P) := if h : r u ∈ X then (a ⟨r u,h⟩).val
    else if k : u ∈ Y then (b ⟨u,k⟩).val else 0
  let c (L : Line) := (⟨(∑ u ∈ L, lab u) % 6,Nat.mod_lt _ (by decide)⟩ : Fin 6)
  have no (u) (h : u ∈ Y) : r u ∉ X := by
    have ne : u ≠ p := by rintro rfl; exact py h
    simpa [r,ne] using (show u ∉ X from fun t => disjoint_left.mp dis t h)
  have yes (u v) (g : Goes X Y p x z u v) : r u ∈ X := by
    rcases g.2 with m|m
    · have ne : u ≠ p := by rintro rfl; exact px m.1
      simpa [r,ne] using m.1
    simp [r,m.1,hx]
  have out (u v) (g : Goes X Y p x z u v) : u ∉ Y := fun h => no _ h (yes u v g)
  have val (u v) (g : Goes X Y p x z u v) :
      (c {u,v}).val = ((a ⟨r u,yes u v g⟩).val + (b ⟨v,g.1⟩).val) % 6 := by
    have ne : u ≠ v := by rintro rfl; exact out _ _ g g.1
    simp [c,lab,ne,yes u v g,no v g.1,g.1]
  refine ⟨c,?_⟩
  intro i T ht U hu eq
  obtain ⟨t,pt⟩ := mem_filter.mp ht
  obtain ⟨j,pu⟩ := mem_filter.mp hu
  obtain ⟨l,m,gl,rfl⟩ := shape T t
  obtain ⟨o,w,go',rfl⟩ := shape U j
  have e := congrArg Fin.val eq
  rw [val l m gl,val o w go'] at e
  have lw : l ≠ w := fun f => out _ _ gl (f.symm ▸ go'.1)
  have mo : m ≠ o := fun f => out _ _ go' (f ▸ gl.1)
  simp only [mem_insert,mem_singleton] at pt pu
  rcases pt with hl|hm
  · subst i
    have lo := pu.resolve_right lw
    subst o
    have mw : m = w := congrArg Subtype.val (b.injective (show b ⟨m,gl.1⟩ = b ⟨w,go'.1⟩ from Fin.ext (by omega)))
    rw [mw]
  subst i
  have mw := pu.resolve_left mo
  subst w
  have sameR : r l = r o := congrArg Subtype.val
    (a.injective (show a ⟨r l,yes l m gl⟩ = a ⟨r o,yes o m go'⟩ from Fin.ext (by omega)))
  have same : l = o := by
    have ul := gl.2
    have uo := go'.2
    unfold r at sameR
    grind
  rw [same]
end Sharp
end EFL13M33Three.Outside.Regular.Leaf
