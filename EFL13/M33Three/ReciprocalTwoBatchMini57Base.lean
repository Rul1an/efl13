module
public import EFL13.M33Three.ReciprocalTwoBatchMini57Tails
import all Mathlib.Data.List.Sort
public import EFL13.M33Three.QuadNineNextRoute
@[expose] public section
namespace EFL13M33Three.QuadNine.OddTwo.Small
open Finset LL
open EFLOuter (mask)
open Stripe3 (Listed allowed avoids)
open Stripe3.Two (act liftRows liftRows_mem)
open Stripe3.Two.Next (Stable firstLink permutes_ok)
open EFL13Geometry (Family)
open Tri (Rows)
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
def matching (n : ℕ) := (allRows n).filter (fun r => r.all (allowed roots))

theorem located {R : Family} (row : Row firstNine R) (sub : R ⊆ net firstNine root)
    {n : ℕ} (size : R.card = n) : ∃ r ∈ matching n, Listed R r ∧ r.length = n := by
  obtain ⟨r,h,eq,l⟩ := allRows_cover _ R row size
  refine ⟨r,List.mem_filter.mpr ⟨h,List.all_eq_true.mpr ?_⟩,eq,l⟩
  intro i hi
  have x := List.mem_toFinset.mpr hi
  rw [← eq] at x
  obtain ⟨e,m,rfl⟩ := mem_image.mp x
  rcases mem_union.mp (sub m) with g|g
  · have three : e.card = 3 := by
      simp only [root,Cells.model,mem_insert,mem_singleton] at g
      rcases g with rfl|rfl|rfl <;> decide +kernel
    have := row.size _ m
    omega
  exact avoids listed (mem_filter.mp g).2

def Reduces (n : ℕ) (heads : List (List ℕ)) :=
  ∀ R : Family, Row firstNine R → R ⊆ net firstNine root → R.card = n →
    ∃ σ : Point ↪ Point, Stable root σ ∧ ∃ x ∈ heads, Listed (send σ R) x

theorem reduceOK {n : ℕ} {heads : List (List ℕ)} {moves : List ℕ}
    (ok : liftRows (firstLink roots heads) (matching n) moves = true) : Reduces n heads := by
  intro R row sub size
  obtain ⟨r,h,eq,_⟩ := located row sub size
  obtain ⟨s,m⟩ := liftRows_mem ok h
  simp only [firstLink,Bool.and_eq_true,List.contains_iff_mem] at m
  obtain ⟨σ,good,move⟩ := permutes_ok listed m.1
  exact ⟨σ,good,_,m.2,move eq⟩
def heads2 : List (List ℕ) := [[10, 33], [33, 66], [33, 192], [10, 20], [10, 36], [10, 96], [34, 68], [34, 72], [34, 192], [96, 384]]
def moves2 : List ℕ := [3582863703552528, 3582863703491088, 3582863703552528, 3582863703552288, 3582863703552528, 3582863703552288, 3582863703491088, 3582863703490848, 3582863703491088, 3582863703490848, 3582863703413808, 3582863703352368, 3582863703413568, 3582863703352128, 3582863687823888, 3582863687823648, 3582863687823888, 3582863687823648, 3582863687762448, 3582863687762208, 3582863687762448, 3582863687762208, 3582863687685168, 3582863687623728, 3582863687684928, 3582863687623488, 3582863703552528, 3582863687823888, 3582863703552288, 3582863687823648, 3582863703552528, 3582863687823888, 3582863703413808, 3582863687685168, 3582863703552528, 3582863703552528, 3582863687823888, 3582863703552288, 3582863703552288, 3582863687823648, 3582863703352368, 3582863687623728, 3582863703491088, 3582863703491088, 3582863687762448, 3582863703490848, 3582863703490848, 3582863687762208, 3582863703413808, 3582863687685168, 3582863184507408, 3582863184507168, 3582863184507408, 3582863184507168, 3582863184445968, 3582863184445728, 3582863184445968, 3582863184445728, 3582863184368688, 3582863184307248, 3582863184368448, 3582863184307008, 3582863451894288, 3582863184507408, 3582863451894048, 3582863184507168, 3582863451894288, 3582863184507408, 3582863451755568, 3582863184368688, 3582863451894288, 3582863451894288, 3582863184507408, 3582863451894048, 3582863451894048, 3582863184507168, 3582863451694128, 3582863184307248, 3582863451832848, 3582863451832848, 3582863184445968, 3582863451832608, 3582863451832608, 3582863184445728, 3582863451755568, 3582863184368688, 3582863420437008, 3582863168778768, 3582863420436768, 3582863168778528, 3582863420437008, 3582863168778768, 3582863420298288, 3582863168640048, 3582863420437008, 3582863420437008, 3582863168778768, 3582863420436768, 3582863420436768, 3582863168778528, 3582863420236848, 3582863168578608, 3582863420375568, 3582863420375568, 3582863168717328, 3582863420375328, 3582863420375328, 3582863168717088, 3582863420298288, 3582863168640048, 3582863703552528, 3582863687823888, 3582863184507408, 3582863703552528, 3582863687823888, 3582863184507408, 3582863703552288, 3582863687823648, 3582863184507168, 3582863703413808, 3582863687685168, 3582863184368688, 3582863703352368, 3582863687623728, 3582863184307248, 3582851104911888, 3582851104911648, 3582851104911888, 3582851104911648, 3582851104850448, 3582851104850208, 3582851104850448, 3582851104850208, 3582851104773168, 3582851104711728, 3582851104772928, 3582851104711488, 3582855398830608, 3582851104911888, 3582855398830368, 3582851104911648, 3582855398830608, 3582851104911888, 3582855398691888, 3582851104773168, 3582855398830608, 3582855398830608, 3582851104911888, 3582855398830368, 3582855398830368, 3582851104911648, 3582855398630448, 3582851104711728, 3582855398769168, 3582855398769168, 3582851104850448, 3582855398768928, 3582855398768928, 3582851104850208, 3582855398691888, 3582851104773168, 3582855367373328, 3582851089183248, 3582855367373088, 3582851089183008, 3582855367373328, 3582851089183248, 3582855367234608, 3582851089044528, 3582855367373328, 3582855367373328, 3582851089183248, 3582855367373088, 3582855367373088, 3582851089183008, 3582855367173168, 3582851088983088, 3582855367311888, 3582855367311888, 3582851089121808, 3582855367311648, 3582855367311648, 3582851089121568, 3582855367234608, 3582851089044528, 3582859677020688, 3582859661292048, 3582851104911888, 3582859677020688, 3582859661292048, 3582851104911888, 3582859677020448, 3582859661291808, 3582851104911648, 3582859676881968, 3582859661153328, 3582851104773168, 3582859676820528, 3582859661091888, 3582851104711728, 3582854612398608, 3582850585866768, 3582854612398368, 3582850585866528, 3582854612398608, 3582850585866768, 3582854612259888, 3582850585728048, 3582854612398608, 3582854612398608, 3582850585866768, 3582854612398368, 3582854612398368, 3582850585866528, 3582854612198448, 3582850585666608, 3582854612337168, 3582854612337168, 3582850585805328, 3582854612336928, 3582854612336928, 3582850585805088, 3582854612259888, 3582850585728048, 3582859173704208, 3582858906317328, 3582850853253648, 3582859173704208, 3582858906317328, 3582850853253648, 3582859173703968, 3582858906317088, 3582850853253408, 3582859173565488, 3582858906178608, 3582850853114928, 3582859173504048, 3582858906117168, 3582850853053488, 3582859126518288, 3582858874860048, 3582850821796368, 3582859126518288, 3582858874860048, 3582850821796368, 3582859126518048, 3582858874859808, 3582850821796128, 3582859126379568, 3582858874721328, 3582850821657648, 3582859126318128, 3582858874659888, 3582850821596208, 3582863703552528, 3582863451894288, 3582855398830608]
theorem base2 : Reduces 2 heads2 := reduceOK (moves:=moves2) (by decide +kernel)
end EFL13M33Three.QuadNine.OddTwo.Small
namespace EFL13M33Three.QuadNine.OddTwo.Small
open Finset LL
open EFLOuter (mask mask_injective bit_mask)
open Stripe3 (Listed)
open Stripe3.Two (act)
open Stripe3.Two.Next (Stable permutes permutes_ok)
open EFL13Geometry (Family)
open Tri (Rows)
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
abbrev Vote := Bool × ℕ
abbrev Deck := List Vote
def permit (w : ℕ) (pool : CellList) (r : List ℕ) (n : ℕ) : Bool :=
  (r.all fun a => col w a != 0 && r.all fun b => a == b || col w a != col w b) &&
    (n != 2 || decide (4 ≤ (pool.filter (fun z => r.all fun a =>
      !a.testBit z.1.val && col w a != z.2)).length))
def vote (v : Vote) (r : List ℕ) (n : ℕ) : Bool :=
  if v.1 then permit w4 cells4 (act v.2 r) n else permit w3 cells3 (act v.2 r) n

theorem permitOK {R : Family} {w : ℕ} {pool : CellList} (pass : safe w pool = true)
    (nd : pool.Nodup) {r : List ℕ} (rep : Listed R r)
    (good : permit w pool r R.card = true) : (make w pool pass).accepts 4 R := by
  simp only [permit,Bool.and_eq_true,List.all_eq_true,bne_iff_ne,Bool.or_eq_true,
    beq_iff_eq,decide_eq_true_eq] at good
  have inside {e : Line} (m : e ∈ R) : mask e ∈ r := by
    apply List.mem_toFinset.mp
    unfold Listed at rep
    rw [← rep]
    exact mem_image_of_mem _ m
  refine ⟨⟨?_,fun _ m => (good.1 _ (inside m)).1⟩,?_⟩
  · intro e m f n eq
    exact mask_injective (((good.1 _ (inside m)).2 _ (inside n)).resolve_right
      (not_not.mpr eq))
  intro sz
  let useful (z : Cell) := r.all fun a => !a.testBit z.1.val && col w a != z.2
  have count : 4 ≤ (pool.filter useful).length := good.2.resolve_left (not_not.mpr sz)
  rw [← List.toFinset_card_of_nodup (nd.filter useful)] at count
  apply count.trans
  apply card_le_card
  intro z hz
  obtain ⟨m,hit⟩ := List.mem_filter.mp (List.mem_toFinset.mp hz)
  simp only [useful,List.all_eq_true,Bool.and_eq_true,Bool.not_eq_true',bne_iff_ne] at hit
  refine mem_filter.mpr ⟨List.mem_toFinset.mpr m,?_,?_⟩
  · intro x
    obtain ⟨e,n,a⟩ := mem_biUnion.mp x
    exact Bool.false_ne_true ((hit _ (inside n)).1.symm.trans ((bit_mask e z.1).mpr a))
  intro x
  obtain ⟨e,n,a⟩ := mem_image.mp x
  exact (hit _ (inside n)).2 a

def Named (A : Rows) (r : Fin 4 → List ℕ) := ∀ j, Listed (A j) (r j)

theorem restore {A : Rows} {σ : Point ↪ Point} (m : Stable root σ)
    (goal : Nonempty (Plan firstNine root (fun j => send σ (A j)))) :
    Nonempty (Plan firstNine root A) := by
  have h : Nonempty (Plan (firstNine.map σ) (send σ root) (fun j => send σ (A j))) := by
    rw [m.nine,m.triples]
    exact goal
  exact h.elim Plan.pull

theorem applyVote {A : Rows} (s : Standard 6 A) {r : Fin 4 → List ℕ} (names : Named A r)
    {v : Vote} (valid : permutes roots v.2 = true)
    (hits : ∀ i, vote v (r i) (A i).card = true) : Nonempty (Plan firstNine root A) := by
  obtain ⟨σ,move,transport⟩ := permutes_ok listed valid
  apply restore move
  let G := fun j => send σ (A j)
  let H := if v.1 then H4 else H3
  have robust : Robust 6 4 H := by
    apply robust_of_tail
    unfold H
    split
    · exact tail4
    exact tail3
  have fits (j) : H.accepts 4 (G j) := by
    have name := transport (names j)
    have h := hits j
    rw [← send_size σ (A j),vote] at h
    unfold H
    split
    · next hv =>
        rw [ite_eq_left hv] at h
        exact permitOK safe4 (by decide +kernel) name h
    next hv =>
      rw [ite_eq_right hv] at h
      exact permitOK safe3 (by decide +kernel) name h
  obtain ⟨W,a⟩ := robust G (s.move move.nine move.triples) fits
  refine ⟨⟨H.ink,H.u,W,H.works,fun j => (fits j).1,?_,a.points,a.shades,a.separate,a.quota⟩⟩
  intro i z m
  obtain ⟨slot,spare,avoid⟩ := mem_filter.mp (a.sub i m)
  obtain ⟨inY,res,off⟩ := H.free z slot
  exact ⟨inY,res,spare,fun e em eq => avoid (mem_image.mpr ⟨e,em,eq⟩),off⟩
end EFL13M33Three.QuadNine.OddTwo.Small
