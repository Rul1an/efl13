module
public import EFL13.M33Three.QuadNineForkLists
@[expose] public section
namespace EFL13M33Three.QuadNine.Fork
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {F : Finset Line} {L : Line} {x y : Point} {i j : Fin 4} {e f M : Line}

theorem matchOn {A : Type} [DecidableEq A] (T : Finset A) (f : A → Finset (Fin 13))
    (ok : ∀ U ⊆ T, U.card ≤ (U.biUnion f).card) :
    ∃ g : A → Fin 13, Set.InjOn g (↑T : Set A) ∧ ∀ x ∈ T, g x ∈ f x := by
  let a := fun x : ↥T => f x.val
  have hall (V : Finset ↥T) : V.card ≤ (V.biUnion a).card := by
    have d := ok (V.image Subtype.val) (by intro x m; obtain ⟨y,_,rfl⟩ := mem_image.mp m; exact y.property)
    rw [card_image_of_injective _ Subtype.val_injective] at d
    refine d.trans (card_le_card ?_)
    intro c h
    obtain ⟨x,m,n⟩ := mem_biUnion.mp h
    obtain ⟨y,v,rfl⟩ := mem_image.mp m
    exact mem_biUnion.mpr ⟨y,v,n⟩
  obtain ⟨g,inj,hg⟩ := (all_card_le_biUnion_card_iff_existsInjective' a).mp hall
  refine ⟨fun x => if h : x ∈ T then g ⟨x,h⟩ else 0,?_,?_⟩
  · intro x hx y hy eq
    simp only [dite_eq_left (show x ∈ T from hx),dite_eq_left (show y ∈ T from hy)] at eq
    exact congrArg Subtype.val (inj eq)
  intro x hx
  simp only [dite_eq_left hx]
  exact hg ⟨x,hx⟩

theorem grow {A C : Finset (Fin 13)} (sub : A ⊆ C) (highs : A ⊆ Setup.palette)
    {z : Fin 13} (m : z ∈ C) (lowZ : z ∉ Setup.palette) : A.card < C.card :=
  card_lt_card ⟨sub,fun p => lowZ (highs (p m))⟩
namespace Setup
variable (B : Setup F L)

def rows (x : Point) := univ.filter (fun i => x ∈ B.gap i)
def longRows (x : Point) := (B.rows x).erase 3
def valid (x : Point) (f : Fin 4 → Fin 13) :=
  Set.InjOn f (↑(B.rows x) : Set (Fin 4)) ∧ ∀ i ∈ B.rows x, f i ∈ B.opts x i

theorem inPalette (x : Point) : B.highs x ⊆ palette :=
  image_subset_image (subset_univ _)

theorem longHall (hx : x ∈ outside L) {U : Finset (Fin 4)}
    (sub : U ⊆ B.rows x) (q : 3 ∉ U) :
    U.card ≤ (U.biUnion (B.opts x)).card := by
  rcases U.eq_empty_or_nonempty with rfl|⟨i,m⟩
  · simp
  have l (j) (n : j ∈ U) : B.opts x j ⊆ U.biUnion (B.opts x) :=
    fun _ h => mem_biUnion.mpr ⟨j,n,h⟩
  have hi := (B.highList x i).trans (l i m)
  have size := B.highsSize x
  have bd := card_le_card hi
  have count := B.listSize hx i
  have le := card_le_card (l i m)
  have ub : U ⊆ univ.erase 3 :=
    fun j n => mem_erase.mpr ⟨fun e => q (e ▸ n),mem_univ _⟩
  have three : ((univ : Finset (Fin 4)).erase 3).card = 3 := by decide
  have cap := card_le_card ub
  by_contra fail
  have eq := eq_of_subset_of_card_le ub (by omega)
  have allj (j : Fin 3) : j.castSucc ∈ U := by
    rw [eq]
    exact mem_erase.mpr ⟨(by decide : ∀ i : Fin 3, i.castSucc ≠ 3) j,mem_univ _⟩
  obtain ⟨j,c,h⟩ := B.lowThree (x := x)
    (fun j => (mem_filter.mp (sub (allj j))).2) (by omega)
  have extra := grow hi (B.inPalette x) (l _ (allj j) h) (lowOff c)
  omega

end Setup
end EFL13M33Three.QuadNine.Fork
