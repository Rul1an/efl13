module
public import EFL13.M33Three.ReciprocalTwoBatchLongNeededPair
public import EFL13.M33Three.ReciprocalTwoBatchLongPairMove
public import EFL13.M33Three.ReciprocalTwoBatchLongPairClosure
@[expose] public section
namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint
open Finset LL Mono39 Walk8 Fork7 EFL13Completion
open EFL13Geometry (Family)
set_option maxHeartbeats 2400000
set_option autoImplicit false
variable {T A B : Family} {R : Rows4}

def NeededBank (T : Family) : Prop :=
  ∀ A, Need T 4 A → ∀ B, Need T 4 B → NeededPair T A B → PairWins T A B

theorem keepBank (h : PairBank T) : NeededBank T :=
  fun A a B b _ => h A a B b

theorem neededOff (h : Disjoint A B) : NeededPair T A B :=
  fun _ x y => (disjoint_left.mp h x y).elim

theorem solveFullNeeded (h : NeededBank T) (valid : ValidRows T R)
    (a : (R 0).card = 4) (b : (R 1).card = 4) (c : (R 2).card = 4)
    (d : R 3 = ∅) : Win T R :=
  h _ ⟨valid.rows 0,valid.sub 0,Or.inl a⟩ _ ⟨valid.rows 1,valid.sub 1,Or.inl b⟩
    (neededOff (valid.apart 0 1 (by decide))) R rfl rfl
    (Or.inr ⟨⟨valid.rows 2,valid.sub 2,c⟩,d⟩)

theorem solveNeeded (tri : ∀ M ∈ T, M.card = 3) (few : T.card ≤ 5)
    (lin : EFL13Geometry.Linear T) (valid : ValidRows T R)
    (ord : Antitone (fun i => (R i).card)) (lo : 8 ≤ mass R)
    (short : (R 2).card ≤ 3) (tab : NeededBank T) :
    Nonempty (OddTwo.Plan firstNine T R) := by
  obtain ⟨X,Y,i,j,x,y,pair⟩ := reachNeeded tri few lin (valid.rows 0) (valid.sub 0)
    (valid.rows 1) (valid.sub 1) (valid.apart 0 1 (by decide))
  obtain ⟨C,k,c,cs,cd⟩ := reachFive tri few lin (valid.rows 2) (valid.sub 2)
    (show 3 ≤ 4 by decide) short
  obtain ⟨D,l,d,ds,dd⟩ := reachFive tri few lin (valid.rows 3) (valid.sub 3)
    (show 3 ≤ 4 by decide) ((ord (show (2 : Fin 4) ≤ 3 by decide)).trans short)
  let W : Rows4 := ![X,Y,C,D]
  have sub : ∀ u, R u ⊆ W u := by
    intro u
    have cases4 : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by omega
    rcases cases4 with rfl|rfl|rfl|rfl
    · exact i
    · exact j
    · exact k
    · exact l
  obtain ⟨σ,f,v,p,sy,st,works,cert,fits⟩ :=
    tab X x Y y pair W rfl rfl (Or.inl ⟨⟨c,cs,cd⟩,⟨d,ds,dd⟩⟩)
  have moved : mass (fun u => send σ (R u)) = mass R := by simp only [mass,send_size]
  have ret : Nonempty (OddTwo.Plan (firstNine.map σ) (send σ T) (fun u => send σ (R u))) := by
    rw [sy,st]
    exact longPlan (moveValid valid sy st) (by rw [moved]; exact lo) works
      (fun u => pushFits ((fits u).restrictRows (sub u))) cert.robust
  obtain ⟨plan⟩ := ret
  exact plan.pull

end EFL13M33Three.QuadNine.OddThree.LongRows.Joint
namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint.PairClosure
open Finset LL NineRows Bundles
open EFL13Geometry (Family)
set_option maxHeartbeats 3200000
set_option autoImplicit false
variable {T : Family} {wide : Layer} {grid : ℕ → ℕ} {xs : List ℕ}

/-- A bitset groups rows sharing a specified replaceable edge. -/
def Omitted (T : Family) (wide : Layer) (x : ℕ) : Prop :=
  ∃ e : Line, ∀ i : ℕ, ∀ hi : i < wide.length, x.testBit i = true →
    e ∈ base wide[i] ∧ ¬ForcedIn T (base wide[i]) e

theorem excluded (cert : ∀ x ∈ xs, Omitted T wide x)
    {i j : ℕ} (hi : i < wide.length) (hj : j < wide.length)
    (needed : NeededPair T (base wide[i]) (base wide[j])) :
    (initial xs i).testBit j = false := by
  by_contra hit
  have yes : (initial xs i).testBit j = true := by simpa using hit
  obtain ⟨x,hx,p⟩ := useBit (f := Squares.strip i) (l := xs) yes
  by_cases h : x.testBit i = true
  · obtain ⟨e,good⟩ := cert x hx
    obtain ⟨a,u⟩ := good i hi h
    obtain ⟨b,v⟩ := good j hj (by simpa [Squares.strip,h] using p)
    exact (needed e a b).elim u v
  simp [Squares.strip,h] at p

def coversNeeded (n : ℕ) (rows : ℕ → ℕ) (omits : List ℕ) : Bool :=
  (List.range n).all fun i => (rows i ||| initial omits i) == full n i

theorem finishNeeded (cover : ∀ A, Need T 4 A → A ∈ wide.map base)
    (done : Good T wide grid) (cert : ∀ x ∈ xs, Omitted T wide x)
    (closed : coversNeeded wide.length grid xs = true) :
    ∀ A, Need T 4 A → ∀ B, Need T 4 B → NeededPair T A B → PairWins T A B := by
  intro A a B b needed
  obtain ⟨t,mt,rfl⟩ := List.mem_map.mp (cover A a)
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mt
  obtain ⟨u,mu,rfl⟩ := List.mem_map.mp (cover B b)
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp mu
  apply done i j hi hj
  have line : grid i ||| initial xs i = full wide.length i :=
    eq_of_beq (List.all_eq_true.mp closed _ (List.mem_range.mpr hi))
  have bit := congrArg (fun n : ℕ => n.testBit j) line
  simp only [Nat.testBit_or,excluded cert hi hj needed,Bool.or_false,full,
    Nat.testBit_two_pow_sub_one,decide_eq_true hj] at bit
  exact bit

end EFL13M33Three.QuadNine.OddThree.LongRows.Joint.PairClosure
