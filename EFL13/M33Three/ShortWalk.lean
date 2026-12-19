module
public import EFL13.M33Three.TwoLow
public import EFL13.M33Three.FanForest
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Walk
open EFL13Geometry EFL13Completion EFLFan Finset
abbrev P := Fin 13
def d (F : Family) (x : P) := (atPt F x).card
def ready (H : Family) := univ.filter (fun p : P => d H p = 3)
def exposed (R : Family) (p : P) := d R p = 7 ∧ ∃ x, d R x = 8 ∧ ({x,p} : Line) ∈ R
def Thin (R : Family) :=
  ∀ p q r : P, d R p = 7 → d R q = 7 → d R r = 7 →
    ({p,q} : Line) ∈ R → ({p,r} : Line) ∈ R → q = r
def Frontier (R : Family) :=
  ∃ a b : P, ∀ p, exposed R p → p = a ∨ p = b

variable {H R : Family} {x y : P}
theorem hit (pair : Pairs R) (hx : d R x = 8) (small : d H x = 2)
    (many : 5 ≤ (ready H).card) : ∃ y, ({x,y} : Line) ∈ R ∧ d H y = 3 := by
  by_contra! no
  let B := atPt R x
  have other (i : B) : ∃ y : P, y ≠ x ∧ i.val = {x,y} := by
    obtain ⟨hF,xt⟩ := mem_filter.mp i.property
    have one : (i.val.erase x).card = 1 := by rw [card_erase_of_mem xt,pair _ hF]
    obtain ⟨z,hz⟩ := card_eq_one.mp one
    have zz : z ∈ i.val.erase x := hz.symm ▸ mem_singleton_self _
    exact ⟨z,(mem_erase.mp zz).1,by rw [← hz,insert_erase xt]⟩
  choose v hv using other
  have inj : Function.Injective v := fun i j h => Subtype.ext (by rw [(hv i).2,(hv j).2,h])
  have incl : univ.image v ⊆ (insert x (ready H))ᶜ := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    have edge : ({x,v i} : Line) ∈ R := (hv i).2 ▸ (mem_filter.mp i.property).1
    exact mem_compl.mpr (fun h => no _ edge (mem_filter.mp ((mem_insert.mp h).resolve_left (hv i).1)).2)
  have nx : x ∉ ready H := fun h => by have := (mem_filter.mp h).2; omega
  have le := card_le_card incl
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe,card_compl,Fintype.card_fin,
    card_insert_of_notMem nx] at le
  change B.card = 8 at hx
  omega

theorem inc (fresh : ({x,y} : Line) ∉ H) (p : P) :
    d (insert {x,y} H) p = d H p + if p = x ∨ p = y then 1 else 0 := by
  unfold d atPt
  rw [filter_insert]
  simp only [mem_insert,mem_singleton]
  split
  · exact card_insert_of_notMem (fun h => fresh (mem_filter.mp h).1)
  simp

theorem dec (edge : ({x,y} : Line) ∈ R) (p : P) :
    d (R.erase {x,y}) p + (if p = x ∨ p = y then 1 else 0) = d R p := by
  have := inc (H:=R.erase {x,y}) (x:=x) (y:=y) (notMem_erase _ _) p
  rw [insert_erase edge] at this
  exact this.symm

theorem ready_inc (fresh : ({x,y} : Line) ∉ H) (small : d H x = 2) :
    (ready H).card ≤ (ready (insert {x,y} H)).card := by
  have nx : x ∉ ready H := fun h => by have := (mem_filter.mp h).2; omega
  have incl : insert x ((ready H).erase y) ⊆ ready (insert {x,y} H) := by
    intro p hp
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rw [inc fresh]
    rcases mem_insert.mp hp with rfl|e
    · simp [small]
    obtain ⟨ne,m⟩ := mem_erase.mp e
    rw [ite_eq_right (not_or.mpr ⟨fun h : p = x => nx (h ▸ m),ne⟩),Nat.add_zero]
    exact (mem_filter.mp m).2
  have h := card_le_card incl
  rw [card_insert_of_notMem (fun m => nx (mem_erase.mp m).2),card_erase_eq_ite] at h
  split at h <;> omega
end EFL13M33Three.Outside.Regular.Walk
