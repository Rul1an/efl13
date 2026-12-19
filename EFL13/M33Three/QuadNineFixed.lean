module
public import EFL13.M33Three.QuadNineScan
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset EFLOuter
open EFL13Geometry (Family)
set_option maxHeartbeats 2600000
def rootCheck (s u : ℕ) (r : List ℕ) :=
  r.all (fun e => e &&& 511 == e) && scan s u 1 (r.map (fun x => (x,1))) 0

theorem rootRain {A : Family} {s : ℕ} {u : Shade} {r : List ℕ}
    (shape : A.image mask = r.toFinset) (ok : rootCheck s u.val r = true) :
    Rainbow (label s) u A := by
  simp only [rootCheck,Bool.and_eq_true] at ok
  have inside {e : Line} (me : e ∈ A) : mask e ∈ r := by
    rw [← List.mem_toFinset,← shape]
    exact mem_image_of_mem _ me
  have sub {e : Line} (me : e ∈ A) : e ⊆ firstNine := by
    have d := beq_iff_eq.mp (List.all_eq_true.mp ok.1 _ (inside me))
    intro x hx
    rw [← bit_mask,firstMask]
    have b := (bit_mask e x).mpr hx
    have eq := congrArg (fun w : ℕ => w.testBit x.val) d
    simpa [Nat.testBit_and,b] using eq
  have entry {e : Line} (me : e ∈ A) : (mask e,1) ∈ r.map (fun x => (x,1)) :=
    List.mem_map.mpr ⟨_,inside me,rfl⟩
  have one : (1 : ℕ).testBit 0 = true := by decide
  constructor
  · intro e he f hf eq
    have h : tone s (mask e) = tone s (mask f) := by
      rw [tone_eq s (sub he),tone_eq s (sub hf),eq]
    exact mask_injective (congrArg Prod.fst (scan_inj ok.2 (entry he) (entry hf) one one one h))
  · intro e he eq
    have no := (clearBit ok.2 (entry he) one one).1
    apply no
    change tone s (mask e) = _
    rw [tone_eq s (sub he),eq]

def paintOK (t : PairState) (T : Columns) (s u m : ℕ) :=
  packedOK s && rootCheck s u t.1 && rootCheck s u t.2 && scan s u m T 0

theorem checkSquare {t : PairState} {T : Columns} {s k m : ℕ} {u : Shade}
    (table : columnsOK k T = true) (check : paintOK t T s u.val m = true)
    (extra : ∀ C D : Family, Row firstNine C → Row firstNine D → C.card = k → D.card = k →
      Disjoint C D → ∀ i j, atRow k C i → atRow k D j →
      m.testBit i = true → m.testBit j = true → Extra firstNine (label s) u C D) :
    Square t k m := by
  simp only [paintOK,Bool.and_eq_true] at check
  obtain ⟨⟨⟨lab,a⟩,b⟩,c⟩ := check
  intro C D mc md sc sd off i j x y l r A B ha hb
  exact ⟨label s,u,label_ok lab,rootRain ha a,rootRain hb b,
    scan_rain table c mc x l,scan_rain table c md y r,extra C D mc md sc sd off i j x y l r⟩

theorem fullSquare {t : PairState} {T : Columns} {s m : ℕ} {u : Shade}
    (table : columnsOK 4 T = true) (check : paintOK t T s u.val m = true) :
    Square t 4 m := by
  apply checkSquare table check
  intro C D _ _ sc sd _ _ _ _ _ _ _
  constructor <;> intro i j <;> omega
end EFL13M33Three.QuadNine
