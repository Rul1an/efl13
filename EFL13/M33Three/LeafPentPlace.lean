module
public import EFL13.M33Three.LeafPentPaths
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Pent
open EFLF3 EFL13M33Three.Outside.ShortPure Sharp DoubleStar
variable {x y z p : P} {U V W T D F : Line} {B S : Family} {f : Line → Line}
namespace Round
variable {a b : P → P} {O : Line} {t i j : ℕ} {u : ℕ → P}

def edge (E : Edges) (i j : ℕ) := (i,j) ∈ E ∨ (j,i) ∈ E

theorem edge.grow {E F : Edges} (m : edge E i j) (sub : ∀ e ∈ E, e ∈ F) : edge F i j :=
  m.imp (sub _) (sub _)

def Placed (O : Line) (a b : P → P) (o n : ℕ) (E F : Edges) :=
  ∃ d : P → ℕ, Set.InjOn d ↑O ∧
    ∀ p ∈ O, o ≤ d p ∧ d p < o+n ∧ edge E (d p) (d (a p)) ∧ edge F (d p) (d (b p))

def Runs (t : ℕ) (u : ℕ → P) (a : P → P) (o : ℕ) (E : Edges) :=
  ∀ i ≤ t, ∃ j ≤ t, a (u i) = u j ∧ edge E (o+i) (o+j)

theorem Trail.place {o : ℕ} {E F : Edges} (h : Trail O a b t u)
    (A : Runs t u a o E) (B : Runs t u b o F) : Placed (track u t) a b o (t+1) E F := by
  classical
  have inv (p : P) : ∃ k, ∀ i ≤ t, u i = p → k = i := by
    by_cases m : p ∈ track u t
    · obtain ⟨k,r,e⟩ := memTrack.mp m
      exact ⟨k,fun i l f => h.uniq k i r l (e.trans f.symm)⟩
    exact ⟨0,fun i l f => (m (memTrack.mpr ⟨i,l,f⟩)).elim⟩
  choose v hv using inv
  let d := fun p => o + v p
  have eq (i) (m : i ≤ t) : d (u i) = o+i := congrArg (o+·) (hv _ i m rfl)
  refine ⟨d,?_,?_⟩
  · intro p m q n e
    obtain ⟨i,r,rfl⟩ := memTrack.mp m
    obtain ⟨j,l,rfl⟩ := memTrack.mp n
    rw [eq i r,eq j l] at e
    exact congrArg u (Nat.add_left_cancel e)
  intro p m
  obtain ⟨i,r,rfl⟩ := memTrack.mp m
  obtain ⟨j,l,e,f⟩ := A i r
  obtain ⟨k,s,v',w⟩ := B i r
  rw [eq i r,e,v',eq j l,eq k s]
  exact ⟨by omega,by omega,f,w⟩

theorem Placed.join {S T : Line} {o n m : ℕ} {E F G H : Edges}
    (l : Placed S a b o n E F) (r : Placed T a b (o+n) m G H)
    (g : Board S a b) (h : Board T a b) (dis : Disjoint S T) :
    Placed (S ∪ T) a b o (n+m) (E ++ G) (F ++ H) := by
  obtain ⟨f,fi,fl⟩ := l
  obtain ⟨d,di,dl⟩ := r
  let z (p : P) := if p ∈ S then f p else d p
  have L (p) (m : p ∈ S) : z p = f p := ite_eq_left m
  have R (p) (m : p ∈ T) : z p = d p := ite_eq_right (fun s => disjoint_left.mp dis s m)
  have diff (p) (x : p ∈ S) (q) (y : q ∈ T) : z p ≠ z q := by
    rw [L p x,R q y]
    exact (lt_of_lt_of_le (fl p x).2.1 (dl q y).1).ne
  refine ⟨z,?_,?_⟩
  · intro p x q y e
    rcases mem_union.mp x with i|i <;> rcases mem_union.mp y with j|j
    · rw [L p i,L q j] at e; exact fi i j e
    · exact (diff p i q j e).elim
    · exact (diff q j p i e.symm).elim
    rw [R p i,R q j] at e; exact di i j e
  intro p u
  rcases mem_union.mp u with i|i
  · rw [L p i,L _ (g.ac p i),L _ (g.bc p i)]
    obtain ⟨x,y,c,d'⟩ := fl _ i
    exact ⟨x,by omega,c.grow (fun _ q => List.mem_append_left _ q),
      d'.grow (fun _ q => List.mem_append_left _ q)⟩
  rw [R p i,R _ (h.ac p i),R _ (h.bc p i)]
  obtain ⟨x,y,c,d'⟩ := dl _ i
  exact ⟨by omega,by omega,c.grow (fun _ q => List.mem_append_right _ q),
    d'.grow (fun _ q => List.mem_append_right _ q)⟩

theorem placeZero (a b : P → P) (o : ℕ) :
    Placed ∅ a b o 0 [] [] := by
  refine ⟨fun _ => 0,?_,?_⟩
  · intro p m; exact (notMem_empty p m).elim
  intro p m; exact (notMem_empty p m).elim

end Round
end Pent
end EFL13M33Three.Outside.Regular.Leaf
