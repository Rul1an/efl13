module
public import EFL13.M33Three.QuadNineSwitch7
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 3600000
variable {F : Finset Line} {L M N : Line} {p : Lab} {u : Shade}
namespace Fork7
open EFL13Geometry (Family)
open EFLOuter (mask mask_injective bit_mask)
open Stripe3 (Listed edges listed_edges)
def OK (roots : Rep) (B : OptionSet) (c : ℕ → Shade) (W : Fin 4 → Board) : Prop :=
  (∀ a ∈ edges roots, ∀ b ∈ edges roots,
    a ≠ b → c a = c b → (a &&& b) = 0) ∧
  (∀ a ∈ edges roots, a ∉ roots → c a ≠ 8 ∧
    ∀ b ∈ edges roots, b ∉ roots → a ≠ b → c a = c b → (a,b) ∈ B ∨ (b,a) ∈ B) ∧
  (∀ i, ∀ z ∈ W i, z.1 ∈ firstNine ∧ z.2 ≠ 8 ∧
    ∀ m ∈ edges roots, m.testBit z.1.val = true → c m ≠ z.2) ∧
  (∀ i, ∀ v ∈ W i, ∀ w ∈ W i, v.1 = w.1 ∨ v.2 = w.2 → v = w) ∧
  (∀ i j, ∀ v ∈ W i, v ∈ W j → i = j) ∧
  (∀ i, 7 ≤ (W i).card)

def AllWords (roots : Rep) (gs : List Fork) :=
  ∀ B ∈ paths gs, ∃ c W, OK roots B c W
def Universal (roots : Rep) :=
  ∀ T, Listed T roots → (∀ M ∈ T, M.card = 3) → ∀ R : Fin 4 → Family,
    (∀ i, Row firstNine (R i)) → (∀ i, R i ⊆ net firstNine T) →
    (∀ i j, i ≠ j → Disjoint (R i) (R j)) →
    ∃ (c : Line → Shade) (W : Fin 4 → Board), Works firstNine T c ∧
       (∀ i, Fits c 8 (R i)) ∧ Pools firstNine T c W

theorem universal {roots : Rep} {gs : List Fork}
    (forks : gs.all goodFork = true) (cert : AllWords roots gs) : Universal roots := by
  intro T ls tr R rows sub apart
  obtain ⟨B,h,none⟩ := pickPath rows apart forks
  obtain ⟨c,W,nice,allowed,unused,inj,unique,seven⟩ := cert B h
  have pair (i : Fin 4) (M : Line) (m : M ∈ R i) : mask M ∉ roots := by
    intro g
    have d := List.mem_toFinset.mpr g
    rw [← show T.image mask = _ from ls] at d
    obtain ⟨N,n,e⟩ := mem_image.mp d
    have eq := mask_injective e
    subst N
    have := tr M n
    have := (rows i).size M m
    omega
  refine ⟨fun M => c (mask M),W,?_,?_,?_⟩
  · intro M m N n ne hit e
    have apart0 := nice _ (listed_edges ls m) _ (listed_edges ls n)
      (fun q => ne (mask_injective q)) e
    obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp hit
    exact Stripe3.clash apart0 ((bit_mask M x).mpr hx) ((bit_mask N x).mpr hy)
  · intro i
    constructor
    · intro M m N n eq
      by_contra ne
      have g := (allowed _ (listed_edges ls (sub i m)) (pair i M m)).2 _
        (listed_edges ls (sub i n)) (pair i N n) (fun u => ne (mask_injective u)) eq
      rcases g with g|g
      · exact none _ g ⟨i,mem_image_of_mem _ m,mem_image_of_mem _ n⟩
      · exact none _ g ⟨i,mem_image_of_mem _ n,mem_image_of_mem _ m⟩
    · exact fun M m => (allowed _ (listed_edges ls (sub i m)) (pair i M m)).1
  · refine ⟨?_,fun i _ h1 _ h2 same => inj i _ h1 _ h2 (.inl same),
        fun i _ h1 _ h2 same => inj i _ h1 _ h2 (.inr same),unique,seven⟩
    intro i z hz
    obtain ⟨x,d,g⟩ := unused i z hz
    exact ⟨x,d,fun M m y => g _ (listed_edges ls m) ((bit_mask _ _).mpr y)⟩
end Fork7
end EFL13M33Three.QuadNine
