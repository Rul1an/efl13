module
public import EFL13.M33Three.LeafFiveIndex
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Five
abbrev Adj := P → P → Prop
abbrev PairMap := P → P → Option C

structure Internal (p : P) (L : Line) (A : Adj) (F : P → Finset C) (B : PairMap) : Prop where
  symm : ∀ i j, B i j = B j i
  free : ∀ i ∈ L, ∀ j k, B i j = some k → k ∉ F i
  proper : ∀ i, ∀ j ∈ L, ∀ k ∈ L, B i j = B i k → B i j ≠ none → j = k
  gaps : ∀ i ∈ L, ∀ j ∈ L, ∀ k ∈ L, A i j → A i k → B i j = none → B i k = none → j = k
  full : ∀ j ∈ L, A p j → B p j = none → ∀ k ∈ L, k ≠ p → A p k
  extra : ∀ i ∈ L, i ≠ p → ∀ j ∈ L, A i j → B i j = none → ∃ k ∈ L, k ≠ j ∧ A i k

variable {p : P} {J : Line} {A : Adj} {F : P → Finset C} {σ : C → C} {x y u v : Duo}
  {f : I → P} {t : Matrix5}

theorem putBack (s : Labels p J f) (inj : Function.Injective σ) (ban : banned F f σ x y u v)
    (h : Choice (fun i j => A (f i) (f j)) x y u v t) :
    ∃ B, Internal p (insert p J) A F B := by
  let g := Function.invFun f
  have gf : Function.LeftInverse g f := Function.leftInverse_invFun s.inj
  have fg (i) (m : i ∈ insert p J) : f (g i) = i := by
    obtain ⟨j,rfl⟩ := (s.reach i).mp m
    rw [gf j]
  have back (i j) (m : i ∈ insert p J) (n : j ∈ insert p J) (e : g i = g j) : i = j :=
    (fg i m).symm.trans ((congrArg f e).trans (fg j n))
  have gp : g p = 0 := by rw [← s.leaf,gf 0]
  have nil (w : Option C) : w.map σ = none ↔ w = none := by cases w <;> simp
  refine ⟨fun i j => (t (g i) (g j)).map σ,?_,?_,?_,?_,?_,?_⟩
  · intro i j
    rw [h.symm]
  · intro i hi j k e m
    obtain ⟨r,b,rfl⟩ := Option.map_eq_some_iff.mp e
    have z := ban (g i) (by rwa [fg i hi] : σ r ∈ F (f (g i)))
    simp only [mem_insert,mem_singleton,inj.eq_iff] at z
    rcases z with z|z
    · exact (h.row (g i) (g j)).1 (b.trans (congrArg some z))
    exact (h.row (g i) (g j)).2.1 (b.trans (congrArg some z))
  · intro i j hj k hk e ne
    have q : t (g i) (g j) ≠ none := mt (nil _).mpr ne
    have r : t (g i) (g j) = t (g i) (g k) := by
      cases a : t (g i) (g j) <;> cases b : t (g i) (g k) <;> simp_all only [Option.map_none,Option.map_some,Option.some.injEq,inj.eq_iff,reduceCtorEq]
    exact back j k hj hk ((h.row (g i) (g j)).2.2 (g k) r q)
  · intro i hi j hj k hk a b m n
    apply back j k hj hk
    exact h.matching (g i) (g j) (g k) (by rwa [fg i hi,fg j hj]) (by rwa [fg i hi,fg k hk])
      ((nil _).mp m) ((nil _).mp n)
  · intro j hj a b k hk ne
    rw [gp] at b
    have c := h.safe 0 (g j) (by rwa [s.leaf,fg j hj]) ((nil _).mp b)
    rw [Spare,ite_eq_left rfl] at c
    have e := c (g k) (fun u => ne ((fg k hk).symm.trans ((congrArg f u).trans s.leaf)))
    rwa [s.leaf,fg k hk] at e
  intro i hi ne j hj a b
  have diff : g i ≠ 0 := fun u => ne ((fg i hi).symm.trans ((congrArg f u).trans s.leaf))
  have c := h.safe (g i) (g j) (by rwa [fg i hi,fg j hj]) ((nil _).mp b)
  rw [Spare,ite_eq_right diff] at c
  obtain ⟨l,r,lr,q,w⟩ := c
  rw [fg i hi] at q w
  by_cases eq : f l = j
  · exact ⟨f r,(s.reach _).mpr ⟨r,rfl⟩,fun e => lr (s.inj (eq.trans e.symm)),w⟩
  exact ⟨f l,(s.reach _).mpr ⟨l,rfl⟩,eq,q⟩
end Five
end EFL13M33Three.Outside.Regular.Leaf
