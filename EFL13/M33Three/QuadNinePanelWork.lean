module
public import EFL13.M33Three.QuadNinePanel
public import EFL13.M33Three.QuadNineWideMove
@[expose] public section
namespace EFL13M33Three.QuadNine.Panel
open Finset EFLOuter TwoBases
open EFL13Geometry (Family)
set_option maxHeartbeats 5600000

def Works (t : PairState) (m : ℕ) :=
  ∀ (i j : ℕ), j < 378 → m.testBit (378*i+j) = true →
    ∀ A B C D : Family, A.image mask ⊆ t.1.toFinset → B.image mask ⊆ t.2.toFinset →
    Row firstNine C → Row firstNine D → atRow 2 C i → atRow 2 D j →
    ∃ p u, Set.InjOn p (↑firstNine : Set Point) ∧ Rainbow p u A ∧ Rainbow p u B ∧
      Rainbow p u C ∧ Rainbow p u D ∧ 4 ≤ (free firstNine p u C).card ∧
      4 ≤ (free firstNine p u D).card ∧ 6 ≤ (free firstNine p u C ∪ free firstNine p u D).card

variable {t : PairState} {m n i v : ℕ} {a : Paint}
theorem smallRain {R : Family} {s : ℕ} {u : Shade} {r : List ℕ}
    (h : R.image mask ⊆ r.toFinset) (k : rootCheck s u.val r = true) :
    Rainbow (label s) u R := by
  simp only [rootCheck,Bool.and_eq_true] at k
  have inside {e : Line} (me : e ∈ R) : mask e ∈ r := by
    exact List.mem_toFinset.mp (h (mem_image_of_mem _ me))
  have sub {e : Line} (me : e ∈ R) : e ⊆ firstNine := by
    have d := beq_iff_eq.mp (List.all_eq_true.mp k.1 _ (inside me))
    intro x hx
    rw [← bit_mask,firstMask]
    have b := (bit_mask e x).mpr hx
    have eq := congrArg (fun w : ℕ => w.testBit x.val) d
    simpa [Nat.testBit_and,b] using eq
  have entry {e : Line} (me : e ∈ R) : (mask e,1) ∈ r.map (fun x => (x,1)) :=
    List.mem_map.mpr ⟨_,inside me,rfl⟩
  have one : (1 : ℕ).testBit 0 = true := by decide
  constructor
  · intro e he f hf eq
    have h : tone s (mask e) = tone s (mask f) := by
      rw [tone_eq s (sub he),tone_eq s (sub hf),eq]
    exact mask_injective (congrArg Prod.fst (scan_inj k.2 (entry he) (entry hf) one one one h))
  · intro e he eq
    have no := (clearBit k.2 (entry he) one one).1
    apply no
    change tone s (mask e) = _
    rw [tone_eq s (sub he),eq]



theorem point {R : Family} (ok : test t a = true) (h : Row firstNine R)
    (r : atRow 2 R i) (mem : (i,v) ∈ live a) :
    Rainbow (label a.2.1) (jobShade a.2) R ∧
    room v ⊆ free firstNine (label a.2.1) (jobShade a.2) R ∧ 4 ≤ (room v).card := by
  simp only [test,Bool.and_eq_true] at ok
  have good : paintOK t colsK2 a.2.1 (jobShade a.2).val (jobMask a.2) = true := ok.1.1
  simp only [paintOK,Bool.and_eq_true] at good
  have cap := of_decide_eq_true (List.all_eq_true.mp ok.2 _ mem)
  obtain ⟨⟨q,j⟩,m,e⟩ := List.mem_map.mp mem
  obtain ⟨z,b⟩ := List.mem_filter.mp m
  have ij : j = i := congrArg Prod.fst e
  subst j
  refine ⟨scan_rain colsK2_ok good.2 h r b,?_,cap.trans (point_room v)⟩
  obtain ⟨u,loc,shape⟩ := r
  have eq := List.mk_mem_zipIdx_iff_getElem?.mp z
  have : q = u := Option.some.inj (eq.symm.trans loc)
  subst q
  have ev : holes a.2.1 a.1 (jobShade a.2).val u = v := congrArg Prod.snd e
  rw [← ev]
  exact fun _ hx => hole_free ok.1.2 h shape (mem_filter.mp hx).1 (mem_filter.mp hx).2

theorem single (ok : test t a = true) : Works t (paint a) := by
  intro i j hj bit A B C D h k c d x y
  obtain ⟨p,q,u,v,e⟩ := hitPanel hj bit
  obtain ⟨rc,sc,lc⟩ := point ok c x u
  obtain ⟨rd,sd,ld⟩ := point ok d y v
  have good : paintOK t colsK2 a.2.1 (jobShade a.2).val (jobMask a.2) = true :=
    ((Bool.and_eq_true _ _ |>.mp ((Bool.and_eq_true _ _ |>.mp ok).1)).1)
  simp only [paintOK,Bool.and_eq_true] at good
  exact ⟨label a.2.1,jobShade a.2,label_ok good.1.1.1,smallRain h good.1.1.2,
    smallRain k good.1.2,rc,rd,lc.trans (card_le_card sc),ld.trans (card_le_card sd),
    e.trans ((near_room _ _).trans (card_le_card (union_subset_union sc sd)))⟩
theorem join (l : Works t m) (r : Works t n) : Works t (m ||| n) := by
  intro i j hj b
  rw [Nat.testBit_or,Bool.or_eq_true] at b
  exact b.elim (l i j hj) (r i j hj)
theorem block {ps : List Paint} (ok : ps.all (test t) = true)
    (read : (total ps == m) = true) : Works t m := by
  rw [← beq_iff_eq.mp read]
  clear read
  induction ps with
  | nil => intro i j hj h; simp [total] at h
  | cons p ps ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    exact join (single ok.1) (ih ok.2)
end EFL13M33Three.QuadNine.Panel
