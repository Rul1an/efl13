module
public import EFL13.M33Three.LeafMatchTypes
public import EFL13.M33Three.LeafReserveEnd
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Table
open EFLF3 EFL13M33Three.Outside.ShortPure Five
variable {ι : Type} [Fintype ι] {v : ι → P}
variable {B : ι → ι → Option C} {W F : ι → Finset C} {T : Finset C}
variable {G : ι → ι → Prop} {p q : P} {U V : Line} {a b : ι}

structure Local (G : ι → ι → Prop) (F : ι → Finset C) : Prop where
  rev : ∀ a b, G a b → G b a
  irr : ∀ a, ¬ G a a
  share : ∀ a b, a ≠ b → ¬ G a b → ∃ i ∈ F a, i ∈ F b
  few : ∀ a, (F a).card = 1 → ∀ J : Finset ι, a ∉ J → (∀ b ∈ J, ¬ G a b) → J.card ≤ 2
  close : ∀ a b d, (F a).card = 1 → a ≠ b → a ≠ d → ¬ G a b → ¬ G a d → ¬ G b d
  equal : ∀ a b d, (F a).card = 1 → F a = F b → a ≠ d → b ≠ d → ¬ G a d → ¬ G b d → ¬ G a b

def assigned (B : ι → ι → Option C) (a : ι) := univ.filter (fun b => B a b ≠ none)

structure Plan (G : ι → ι → Prop) (F : ι → Finset C) (T : Finset C)
    (B : ι → ι → Option C) (W : ι → Finset C) : Prop where
  symm : ∀ a b, B a b = B b a
  edge : ∀ a b, B a b ≠ none → G a b
  free : ∀ a b i, B a b = some i → i ∉ F a ∧ i ∉ W a
  proper : ∀ a b d i, B a b = some i → B a d = some i → b = d
  pay : ∀ a, 5 ≤ 2 * (F a).card + (assigned B a).card + (W a).card
  gap : ∀ a b d, G a b → G a d → B a b = none → B a d = none → b = d
  cross : ∀ a b, G a b → B a b = none → W a = ∅
  openC : ∀ a i, i ∈ W a → i ∈ T ∧ i ∉ F a
  twice : ∀ i, (univ.filter fun a => i ∈ W a).card ≤ 2

def Works (G : ι → ι → Prop) (F : ι → Finset C) (T : Finset C) :=
  ∃ B W, Plan G F T B W

def links (Q : Family) (v : ι → P) (a b : ι) := link Q (v a) (v b)
def bans (Q : Family) (c : Line → C) (v : ι → P) (a : ι) := used (tri Q) c (v a)
def lows (v : ι → P) := univ.image v
def tags (v : ι → P) (B : ι → ι → Option C) (U : Line) (i : C) :=
  ∃ a b, U = {v a,v b} ∧ B a b = some i

def edges (v : ι → P) (B : ι → ι → Option C) : Family :=
  (univ.biUnion fun a => (assigned B a).image (fun b => ({v a,v b} : Line)))

def req (v : ι → P) (W : ι → Finset C) (p : P) :=
  univ.filter (fun i => ∃ a, v a = p ∧ i ∈ W a)

theorem memEdges : U ∈ edges v B ↔ ∃ i, tags v B U i := by
  constructor
  · intro h
    obtain ⟨a,_,m⟩ := mem_biUnion.mp h
    obtain ⟨b,hb,rfl⟩ := mem_image.mp m
    obtain ⟨i,e⟩ := Option.ne_none_iff_exists'.mp (mem_filter.mp hb).2
    exact ⟨i,a,b,rfl,e⟩
  rintro ⟨i,a,b,rfl,e⟩
  exact mem_biUnion.mpr ⟨a,mem_univ _,mem_image.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,by simp [e]⟩,rfl⟩⟩

theorem onReq (inj : Function.Injective v) (a : ι) : req v W (v a) = W a := by
  ext i
  simp [req,inj.eq_iff]

theorem outsideReq (p : P) (i : C) (m : i ∈ req v W p) : ∃ a, v a = p ∧ i ∈ W a :=
  (mem_filter.mp m).2

end Table
end EFL13M33Three.Outside.Regular.Leaf
