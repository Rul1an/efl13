module
public import EFL13.M33Three.LeafTableJobRow5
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

instance decCells [DecidableRel E] : Decidable (cells E D S) := by
  letI : ∀ a b, Decidable (E a b) := inferInstanceAs (DecidableRel E)
  unfold cells
  infer_instance

def clean (F : Finset C) (f : Fin k → C) (r : Finset (Fin k)) :=
  (∀ i ∈ r, f i ∉ F) ∧ Set.InjOn f ↑r

theorem single {F : Finset C} {f : Fin k → C} {i} (m : f i ∉ F) :
    clean F f {i} := ⟨by simpa,by simp⟩

theorem add {F : Finset C} {f : Fin k → C} {i} {r : Finset (Fin k)}
    (m : f i ∉ F) (ne : ∀ j ∈ r, f i ≠ f j) (h : clean F f r) :
    clean F f (insert i r) := by
  refine ⟨by simp only [forall_mem_insert]; exact ⟨m,h.1⟩,?_⟩
  intro u hu v hv e
  rcases mem_insert.mp hu with rfl|a <;> rcases mem_insert.mp hv with rfl|b
  · rfl
  · exact (ne v b e).elim
  · exact (ne u a e.symm).elim
  exact h.2 a b e

theorem realize {f : Fin k → C} (d : ∀ a, (A a).card = D a) (ok : cells E D S)
    (rows : ∀ a, clean (A a) f (S.row a))
    (lit : ∀ j ∈ S.bright, f j ∈ Table.pale)
    (quota : ∀ i, (univ.filter fun a => i ∈ (S.ask a).image f).card ≤ 2) :
    Works E A pale := by
  obtain ⟨symm,edge,row,proper,pay,gap,cross,sub,_⟩ := ok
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
    refine ⟨(rows a).1 j u,?_⟩
    intro w
    obtain ⟨l,m,e⟩ := mem a _ w
    exact v ((rows a).2 (first a m) u e ▸ m)
  · intro a b l i e w
    obtain ⟨j,t,rfl⟩ := Option.map_eq_some_iff.mp e
    obtain ⟨r,p,q⟩ := Option.map_eq_some_iff.mp w
    have := (rows a).2 (row a l r p).1 (row a b j t).1 q
    subst r
    exact proper a b l (by simp [t]) (t.trans p.symm)
  · intro a
    have eq : (W a).card = (S.ask a).card :=
      card_image_of_injOn (fun _ m _ u => (rows a).2 (first a m) (first a u))
    rw [d,eq]
    simpa only [assigned,ne_eq,none] using pay a
  · exact fun a b l x y t u => gap _ _ _ x y ((none _ _).mp t) ((none _ _).mp u)
  · intro a b m u
    simp [W,cross a b m ((none a b).mp u)]
  · intro a i w
    obtain ⟨j,u,rfl⟩ := mem a _ w
    exact ⟨lit _ ((sub a).2 u),(rows a).1 _ (first a u)⟩
  exact quota

end Job
end Table
end EFL13M33Three.Outside.Regular.Leaf
