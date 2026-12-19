module
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeDuoSearch
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.SlimCells
open Finset LL NineRows
open EFL13Geometry (Family)
open EFLOuter (mask bit_mask mask_injective)
open OddTwo.Small (col colour)
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

open X3.Duo (Flags valid allGood solveOne)

def basic (R : Rep) (w : ℕ) (p : List Cell) : Bool :=
  (p.all fun z => decide (z.1 ∈ firstNine) &&
    (Stripe3.edges R).all fun m => !m.testBit z.1.val || col w m != z.2) &&
  ((rows R 2).all fun t => (t.all fun m => decide (m < 8192)) &&
    decide (4 ≤ (p.filter (fun z => t.all fun m =>
      !m.testBit z.1.val && col w m != z.2)).length))

def domain (R : Rep) (w : ℕ) (u : Shade) (E : List ℕ) : Bool :=
  (Stripe3.edges R).all fun m =>
    R.contains m || col w m == u || E.contains m

theorem domain_ok {R : Rep} (lab : Stripe3.Listed (base R) R)
    (tr : ∀ M ∈ base R, M.card = 3) {w : ℕ} {u : Shade} {E : List ℕ} (h : domain R w u E = true)
    (e) (m : e ∈ singles (base R) (colour w) u) : mask e ∈ E := by
  obtain ⟨sub,sz,neq⟩ := mem_filter.mp m
  have r := List.all_eq_true.mp h _ (Stripe3.listed_edges lab sub)
  simp only [Bool.or_eq_true,List.contains_iff_mem,beq_iff_eq] at r
  rcases r with (a|a)|a
  · have s := List.mem_toFinset.mpr a
    rw [← lab] at s
    obtain ⟨f,hf,eq⟩ := mem_image.mp s
    obtain rfl := mask_injective eq
    have := tr f hf
    omega
  · exact absurd a neq
  exact a

def Success (w : ℕ) (p : List Cell) (E : List ℕ) (d q z : ℕ) : Prop :=
  ∀ S : Family, (∀ e ∈ S, mask e ∈ E) → S.card = q → ∀ Z : Finset (Fin 4), Z.card = z →
    CellTree.Tree (Assignment p.toFinset (colour w) S Z) d ∅

theorem byBank {w : ℕ} {p : List Cell} {E : List ℕ}
    {d q z live : ℕ} {F : Flags} (room : d ≤ p.toFinset.card)
    (val : valid F live p q z = true)
    (h : allGood w p E F d q z live = true) : Success w p E d q z := by
  intro S s sq Z sz
  exact solveOne val h s sq sz room

theorem extend {w : ℕ} {p p' : List Cell} {E : List ℕ} {d q z : ℕ}
    (inc : p.toFinset ⊆ p'.toFinset) (small : Success w p E d q z) :
    Success w p' E d q z := by
  intro S s sq Z sz
  apply (CellTree.exactTree _ _ _).mpr
  intro U lim
  obtain ⟨W,⟨V,h,j⟩,disj⟩ := (CellTree.exactTree _ _ _).mp (small S s sq Z sz) U lim
  refine ⟨W,⟨V,?_,j⟩,disj⟩
  intro a ha
  obtain ⟨good,sub⟩ := h a ha
  refine ⟨⟨?_,good.points,good.shades,good.quota⟩,sub⟩
  intro x hx
  obtain ⟨m,free⟩ := mem_filter.mp (good.sub hx)
  exact mem_filter.mpr ⟨inc m,free⟩

def Last (w : ℕ) (p : List Cell) (E : List ℕ) :=
  ∀ d q z, Peak d q z → Success w p E d q z

theorem gather {w : ℕ} {p : List Cell} {E : List ℕ}
    (a : Success w p E 0 1 2) (b : Success w p E 0 2 1)
    (c : Success w p E 1 0 2) (f : Success w p E 1 3 0)
    (g : Success w p E 2 1 1) (h : Success w p E 2 2 0)
    (i : Success w p E 3 0 1) (j : Success w p E 3 1 0) : Last w p E := by
  intro d q z t
  simp only [Peak,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at t
  rcases t with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact a
  · exact b
  · exact c
  · exact f
  · exact g
  · exact h
  · exact i
  · exact j
  intro S _ hs Z hz
  rw [card_eq_zero] at hs hz
  subst S Z
  apply (CellTree.exactTree _ _ _).mpr
  intro _ _
  have none (a : Request) : ¬ active ∅ ∅ a := by cases a <;> simp [active]
  exact ⟨∅,⟨fun _ => ∅,fun x hx => False.elim (none x hx),
    fun x _ hx => False.elim (none x hx)⟩,by simp⟩

theorem finish {R : Rep} (listed : Stripe3.Listed (base R) R)
    (tr : ∀ M ∈ base R, M.card = 3) {E : List ℕ} {w : ℕ} {u : Shade} {p : List Cell}
    (dom : domain R w u E = true) (avoid : p.all (fun z => z.2 != u) = true)
    (b : basic R w p = true) (nd : p.Nodup) (sz : 4 ≤ p.length)
    (many : 3 ≤ (singles (base R) (colour w) u).card) (tail : Last w p E) :
    ready (base R) (colour w) u := by
  obtain ⟨fr,db⟩ := Bool.and_eq_true_iff.mp b
  refine ⟨p.toFinset,?_,by rw [List.toFinset_card_of_nodup nd]; exact sz,many,?_,
    fun d q z key S sub => tail d q z key S (fun e he => domain_ok listed tr dom _ (sub he))⟩
  · intro z m
    have h := List.all_eq_true.mp fr _ (List.mem_toFinset.mp m)
    simp only [Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,List.all_eq_true,
      Bool.or_eq_true,Bool.not_eq_true'] at h
    refine ⟨h.1,bne_iff_ne.mp (List.all_eq_true.mp avoid _ (List.mem_toFinset.mp m)),?_⟩
    intro e n x
    exact (h.2 _ (Stripe3.listed_edges listed n)).resolve_left
      (by rw [(bit_mask e z.1).mpr x];decide)
  intro A r s _ two
  obtain ⟨t,mt,rfl⟩ := cover tr r s two
  obtain ⟨small,count⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp db _ mt)
  let useful (z : Cell) := t.all fun m => !m.testBit z.1.val && col w m != z.2
  have n : 4 ≤ (p.filter useful).length := of_decide_eq_true count
  rw [← List.toFinset_card_of_nodup (nd.filter useful)] at n
  apply n.trans
  apply card_le_card
  intro z hz
  obtain ⟨m,hit⟩ := List.mem_filter.mp (List.mem_toFinset.mp hz)
  simp only [useful,List.all_eq_true,Bool.and_eq_true,Bool.not_eq_true',bne_iff_ne] at hit
  have inside {e : Line} (me : e ∈ base t) : mask e ∈ t := by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp me)
    have low : mask (EFLMask.decode 13 j) = j :=
      EFLMask.mask_decode (n:=13) (of_decide_eq_true (List.all_eq_true.mp small _ hj))
    rwa [low]
  refine mem_filter.mpr ⟨List.mem_toFinset.mpr m,?_,?_⟩
  · intro x
    obtain ⟨e,he,a⟩ := mem_biUnion.mp x
    exact Bool.false_ne_true ((hit _ (inside he)).1.symm.trans ((bit_mask e z.1).mpr a))
  intro x
  obtain ⟨e,he,a⟩ := mem_image.mp x
  exact (hit _ (inside he)).2 a

end EFL13M33Three.QuadNine.OddThree.OrbitRows.SlimCells
