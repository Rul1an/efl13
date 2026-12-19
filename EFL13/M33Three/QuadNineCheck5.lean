module
public import EFL13.M33Three.QuadNineBack5
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 3600000
variable {F : Finset Line} {L M N : Line} {p : Lab} {u : Shade}
namespace Pack5
open Pack6
open Fork7
open EFL13Geometry (Family)
open EFLOuter (mask mask_injective bit_mask)
open Stripe3 (Listed edges listed_edges)
def OK (roots : Rep) (B : OptionSet) (c : ℕ → Shade) (W : Fin 4 → Board) : Prop :=
  (∀ a ∈ edges roots, ∀ b ∈ edges roots,
    a ≠ b → c a = c b → (a &&& b) = 0) ∧
  (∀ a ∈ edges roots, a ∉ roots → c a ≠ 8 ∧
    ∀ b ∈ edges roots, b ∉ roots → a ≠ b → a &&& b = 0 →
      (a,b) ∈ B ∨ (b,a) ∈ B ∨ (c a ≠ c b ∧ ∀ i, ∃ z ∈ W i,
        a.testBit z.1.val ≠ true ∧ b.testBit z.1.val ≠ true ∧ z.2 ≠ c a ∧ z.2 ≠ c b)) ∧
  (∀ i, ∀ z ∈ W i, z.1 ∈ firstNine ∧ z.2 ≠ 8 ∧
    ∀ m ∈ edges roots, m.testBit z.1.val = true → c m ≠ z.2) ∧
  (∀ i, ∀ v ∈ W i, ∀ w ∈ W i, v.1 = w.1 ∨ v.2 = w.2 → v = w) ∧
  (∀ i j, ∀ v ∈ W i, v ∈ W j → i = j) ∧
  (∀ i, 5 ≤ (W i).card) ∧
  (∀ a ∈ edges roots, a ∉ roots → ∀ i, ∀ x ∈ W i, ∀ y ∈ W i,
     a.testBit x.1.val = true → a.testBit y.1.val = true → x = y)

def Covers (bs : List OptionSet) :=
  ∀ R : Fin 4 → Family, (∀ i, Row firstNine (R i)) →
    (∀ i j, i ≠ j → Disjoint (R i) (R j)) →
    ∃ B ∈ bs, ∀ e ∈ B, ¬ sameRow R e

theorem universal {roots : Rep} {bs : List OptionSet}
    (cov : Covers bs) (cert : ∀ B ∈ bs, ∃ c W, OK roots B c W) : UniversalFlex roots := by
  intro T ls tr R rows sub apart
  obtain ⟨B,h,none⟩ := cov R rows apart
  obtain ⟨c,W,nice,allowed,unused,inj,unique,six,one⟩ := cert B h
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
  have secure (i : Fin 4) (M : Line) (m : M ∈ R i) (N : Line) (n : N ∈ R i) (ne : M ≠ N) :
      c (mask M) ≠ c (mask N) ∧ LastCell (fun e => c (mask e)) W M N := by
    have g := (allowed _ (listed_edges ls (sub i m)) (pair i M m)).2 _
      (listed_edges ls (sub i n)) (pair i N n) (fun u => ne (mask_injective u))
      (mask_disjoint ((rows i).apart M m N n ne))
    rcases g with g|g|⟨d,k⟩
    · exact False.elim (none _ g ⟨i,mem_image_of_mem _ m,mem_image_of_mem _ n⟩)
    · exact False.elim (none _ g ⟨i,mem_image_of_mem _ n,mem_image_of_mem _ m⟩)
    refine ⟨d,fun j => ?_⟩
    obtain ⟨z,t,a,b,x,y⟩ := k j
    exact ⟨_,t,fun m => a ((bit_mask _ _).mpr m),fun n => b ((bit_mask _ _).mpr n),x,y⟩
  refine ⟨fun M => c (mask M),W,?_,?_,?_,?_⟩
  · intro M m N n ne hit e
    have apart0 := nice _ (listed_edges ls m) _ (listed_edges ls n)
      (fun q => ne (mask_injective q)) e
    obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp hit
    exact Stripe3.clash apart0 ((bit_mask M x).mpr hx) ((bit_mask N x).mpr hy)
  · intro i
    constructor
    · intro M m N n eq
      by_contra ne
      exact (secure i M m N n ne).1 eq
    · exact fun M m => (allowed _ (listed_edges ls (sub i m)) (pair i M m)).1
  · refine ⟨?_,fun i _ h1 _ h2 same => inj i _ h1 _ h2 (.inl same),
        fun i _ h1 _ h2 same => inj i _ h1 _ h2 (.inr same),unique,six⟩
    intro i z hz
    obtain ⟨x,d,g⟩ := unused i z hz
    exact ⟨x,d,fun M m y => g _ (listed_edges ls m) ((bit_mask _ _).mpr y)⟩
  · intro j
    refine ⟨fun M m N n ne => (secure j M m N n ne).2,?_⟩
    intro M m i
    right
    intro x h y k hx hy
    exact one _ (listed_edges ls (sub j m)) (pair j M m) i x h y k
       ((bit_mask _ _).mpr hx) ((bit_mask _ _).mpr hy)
end Pack5
end EFL13M33Three.QuadNine
