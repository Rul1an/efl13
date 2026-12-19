module
public import EFL13.M33Three.LeafTableLoose
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Table
open EFLF3 EFL13M33Three.Outside.ShortPure Five
variable {ι : Type} [Fintype ι] {v : ι → P}
variable {B : ι → ι → Option C} {W F : ι → Finset C} {T : Finset C}
variable {G : ι → ι → Prop} {p q : P} {U V : Line} {a b : ι}
namespace Job
variable {n k : ℕ} {S : Scheme n k} {D : Fin n → ℕ} {A : Fin n → Finset C} {E : Fin n → Fin n → Prop}

def slimCells (E : Fin n → Fin n → Prop) (D : Fin n → ℕ) (S : Scheme n k) :=
  (∀ a b, S.tag a b = S.tag b a) ∧
  (∀ a b, S.tag a b ≠ none → E a b) ∧
  (∀ a b j, S.tag a b = some j → j ∈ S.row a ∧ j ∉ S.ask a) ∧
  (∀ a b d, S.tag a b ≠ none → S.tag a b = S.tag a d → b = d) ∧
  (∀ a, 5 ≤ 2 * D a + (univ.filter fun b => S.tag a b ≠ none).card + (S.ask a).card) ∧
  (∀ a b d, E a b → E a d → S.tag a b = none → S.tag a d = none →
    2 * D a + (univ.filter fun y => S.tag a y ≠ none).card ≤ 5 →
    2 * D b + (univ.filter fun y => S.tag b y ≠ none).card ≤ 5 →
    2 * D d + (univ.filter fun y => S.tag d y ≠ none).card ≤ 5 →
    b = d) ∧
  (∀ a b, E a b → S.tag a b = none → S.ask a = ∅) ∧
  (∀ a, S.ask a ⊆ S.row a ∧ S.ask a ⊆ S.bright) ∧
  (∀ j, (univ.filter fun a => j ∈ S.ask a).card ≤ 2)

def slim (E : Fin n → Fin n → Prop) (D : Fin n → ℕ) (S : Scheme n k) :=
  enough E D S ∧ slimCells E D S



set_option synthInstance.maxSize 512 in
instance [DecidableRel E] : Decidable (slim E D S) := by
  letI : ∀ a b, Decidable (E a b) := inferInstanceAs (DecidableRel E)
  letI : Decidable (enough E D S) := by
    unfold enough
    infer_instance
  letI : Decidable (slimCells E D S) := by
    unfold slimCells
    infer_instance
  unfold slim
  infer_instance

theorem slimSound (g : Local E A) (d : ∀ a, (A a).card = D a) (ok : slim E D S) :
    Fits E A pale := by
  obtain ⟨f,h⟩ := greedy g d ok.1
  obtain ⟨symm,edge,row,proper,pay,gap,cross,sub,twice⟩ := ok.2
  let B := fun a b => (S.tag a b).map f
  let W := fun a => (S.ask a).image f
  have none (a b) : B a b = none ↔ S.tag a b = none := by simp [B]
  have first (a) : S.ask a ⊆ S.row a := (sub a).1
  have mem (a i) (m : i ∈ W a) : ∃ j ∈ S.ask a, f j = i := mem_image.mp m
  refine ⟨B,W,?_,fun a b n => edge a b (mt (none a b).mpr n),?_,?_,?_,?_,?_,?_,?_⟩
  · intro a b
    simp only [B,symm a b]
  · intro a b i e
    obtain ⟨j,t,rfl⟩ := Option.map_eq_some_iff.mp e
    obtain ⟨u,v⟩ := row a b j t
    refine ⟨h.free a j u,?_⟩
    intro w
    obtain ⟨l,m,e⟩ := mem a _ w
    exact v (h.same a (first a m) u e ▸ m)
  · intro a b l i e w
    obtain ⟨j,t,rfl⟩ := Option.map_eq_some_iff.mp e
    obtain ⟨r,p,q⟩ := Option.map_eq_some_iff.mp w
    have := h.same a (row a l r p).1 (row a b j t).1 q
    subst r
    exact proper a b l (by simp [t]) (t.trans p.symm)
  · intro a
    have eq : (W a).card = (S.ask a).card :=
      card_image_of_injOn (fun _ m _ u => h.same a (first a m) (first a u))
    rw [d,eq]
    simpa only [assigned,ne_eq,none] using pay a
  · intro a b l x y t u i j r
    apply gap _ _ _ x y ((none _ _).mp t) ((none _ _).mp u)
    · simpa only [assigned,ne_eq,none,d] using i
    · simpa only [assigned,ne_eq,none,d] using j
    · simpa only [assigned,ne_eq,none,d] using r
  · intro a b m u
    simp [W,cross a b m ((none a b).mp u)]
  · intro a i w
    obtain ⟨j,u,rfl⟩ := mem a _ w
    exact ⟨h.pale _ ((sub a).2 u),h.free _ _ (first a u)⟩
  intro i
  let R := univ.filter fun a => i ∈ W a
  by_cases r : R.Nonempty
  · obtain ⟨a,u⟩ := r
    obtain ⟨j,m,e⟩ := mem a _ (mem_filter.mp u).2
    have inc : R ⊆ univ.filter fun b => j ∈ S.ask b := by
      intro b t
      obtain ⟨l,q,w⟩ := mem b _ (mem_filter.mp t).2
      have eq := h.lit ((sub b).2 q) ((sub a).2 m) (w.trans e.symm)
      exact mem_filter.mpr ⟨mem_univ _,eq ▸ q⟩
    exact (card_le_card inc).trans (twice j)
  change R.card ≤ 2
  rw [not_nonempty_iff_eq_empty.mp r,card_empty]
  decide

end Job
end Table
end EFL13M33Three.Outside.Regular.Leaf
