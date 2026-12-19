module
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPalette
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Cells
open Finset LL NineRows OddThree.OrbitRows
open EFL13Geometry (Family)
open EFLOuter (mask bit_mask)
open OddTwo.Small (col colour)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

/-- Each tray has its own short list of permitted misses. -/
structure Data where
  tray : Fin 4 → List Cell
  bad : Fin 4 → Layer

def board (D : Data) : Layout := fun j => (D.tray j).toFinset

def cut (D : Data) (J : Finset (Fin 4)) (j : Fin 4) : Finset Rep :=
  (D.bad j).toFinset.filter (fun t => ∀ k ∈ J, t ∈ D.bad k)

def aligned (p : List Cell) : Bool :=
  p.all fun x => p.all fun y => decide (x.1 = y.1 ∨ x.2 = y.2 → x = y)

def away (D : Data) (j : Fin 4) : Bool :=
  decide (∀ k : Fin 4, (D.tray j).all (fun x => decide (x ∈ D.tray k → j = k)) = true)

def limit (D : Data) (j : Fin 4) : Bool :=
  decide (∀ J ∈ (univ : Finset (Fin 4)).powerset, j ∈ J → (cut D J j).card + J.card ≤ 4)

def shell (D : Data) : Bool :=
  decide (∀ j : Fin 4, (D.tray j).Nodup ∧ (j ≠ 3 → 5 ≤ (D.tray j).length) ∧
    aligned (D.tray j) = true ∧ away D j = true ∧ (5 ≤ (D.tray j).length → limit D j = true))

def free (r : Rep) (w : ℕ) (u : Shade) (D : Data) : Bool :=
  decide (∀ j : Fin 4, (D.tray j).all (fun z => decide (z.1 ∈ firstNine) && z.2 != u &&
    (Stripe3.edges r).all fun m => !m.testBit z.1.val || col w m != z.2) = true)

def blocked (w : ℕ) (u : Shade) (t : Rep) : Bool :=
  t.any fun m => col w m == u || t.any fun n => m != n && col w m == col w n

def usable (w : ℕ) (t : Rep) (z : Cell) : Bool :=
  t.all fun m => !m.testBit z.1.val && col w m != z.2

def pass (w n : ℕ) (t : Rep) (p : List Cell) : Bool :=
  decide (5 ≤ 2*n + (p.filter (usable w t)).length)

def scan (r : Rep) (w : ℕ) (u : Shade) (D : Data) (n : ℕ) : Bool :=
  (rows r n).all fun t => (t.all fun m => decide (m < 8192)) &&
    (blocked w u t || decide (∀ j : Fin 4, pass w n t (D.tray j) = true ∨ t ∈ D.bad j))

def check (r : Rep) (w : ℕ) (u : Shade) (D : Data) : Bool :=
  shell D && free r w u D && scan r w u D 1 && scan r w u D 2

def rescue (D : Data) (ds : List Data) : Finset Rep :=
  (D.bad 3).toFinset.filter fun t => ∀ V ∈ D::ds, (V.tray 3).length < 5 ∧ t ∈ V.bad 3

def certify (r : Rep) (w : ℕ) (u : Shade) (D : Data) (ds : List Data) : Bool :=
  (D::ds).all (check r w u) && decide ((∑ t ∈ rescue D ds, t.length) ≤ 3)

variable {r t : Rep} {w n : ℕ} {u : Shade} {D : Data} {ds : List Data}

private theorem clear (low : ∀ m ∈ t, m < 8192) (fit : Fits (colour w) u (base t)) :
    ¬ blocked w u t = true := by
  intro h
  have inside (m : ℕ) (hm : m ∈ t) : EFLMask.decode 13 m ∈ base t :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨m,hm,rfl⟩)
  have eq (m : ℕ) (hm : m ∈ t) : mask (EFLMask.decode 13 m) = m :=
    EFLMask.mask_decode (n:=13) (low m hm)
  obtain ⟨m,hm,h⟩ := List.any_eq_true.mp h
  rcases Bool.or_eq_true_iff.mp h with h|h
  · apply fit.2 _ (inside _ hm)
    rw [colour,eq m hm]
    exact beq_iff_eq.mp h
  obtain ⟨k,hk,h⟩ := List.any_eq_true.mp h
  obtain ⟨ne,same⟩ := Bool.and_eq_true_iff.mp h
  have e := fit.1 (inside _ hm) (inside _ hk) (by
    simp only [colour,eq m hm,eq k hk]
    exact beq_iff_eq.mp same)
  exact bne_iff_ne.mp ne ((eq m hm).symm.trans ((congrArg mask e).trans (eq k hk)))

private theorem takes {p : List Cell} (nd : p.Nodup) (low : ∀ m ∈ t, m < 8192)
    (size : (base t).card = n) (ok : pass w n t p = true) :
    Takes (colour w) (base t) p.toFinset := by
  have count : 5 ≤ 2*n + (p.filter (usable w t)).length := of_decide_eq_true ok
  rw [← List.toFinset_card_of_nodup (nd.filter _),← size] at count
  apply count.trans
  apply Nat.add_le_add_left
  apply card_le_card
  intro z hz
  obtain ⟨m,hit⟩ := List.mem_filter.mp (List.mem_toFinset.mp hz)
  simp only [usable,List.all_eq_true,Bool.and_eq_true,Bool.not_eq_true',bne_iff_ne] at hit
  have inside {e : Line} (me : e ∈ base t) : mask e ∈ t := by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp me)
    have e : mask (EFLMask.decode 13 j) = j := EFLMask.mask_decode (n:=13) (low _ hj)
    rwa [e]
  refine mem_filter.mpr ⟨List.mem_toFinset.mpr m,?_,?_⟩
  · intro x
    obtain ⟨e,he,a⟩ := mem_biUnion.mp x
    exact Bool.false_ne_true ((hit _ (inside he)).1.symm.trans ((bit_mask e z.1).mpr a))
  intro x
  obtain ⟨e,he,a⟩ := mem_image.mp x
  exact (hit _ (inside he)).2 a

private theorem misses (ok : check r w u D = true)
    (short : Short (base r) (colour w) u (base t)) (mt : t ∈ rows r (base t).card)
    (j : Fin 4) (fail : ¬ Takes (colour w) (base t) (board D j)) : t ∈ D.bad j := by
  simp only [check,shell,free,Bool.and_eq_true] at ok
  have pos := card_pos.mpr short.2.2.2.1
  have lim := short.2.2.2.2
  have h : scan r w u D (base t).card = true := by
    rcases (show (base t).card = 1 ∨ (base t).card = 2 by omega) with a|a
    · rw [a]; exact ok.1.2
    rw [a]; exact ok.2
  obtain ⟨s,b⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h _ mt)
  have low : ∀ m ∈ t, m < 8192 := fun _ hm => of_decide_eq_true (List.all_eq_true.mp s _ hm)
  have q := of_decide_eq_true ((Bool.or_eq_true_iff.mp b).resolve_left (clear low short.2.2.1))
  have nd := (of_decide_eq_true ok.1.1.1 j).1
  exact (q j).resolve_left (fun ht => fail (takes nd low rfl ht))

theorem sound (lab : Stripe3.Listed (base r) r) (tr : ∀ M ∈ base r, M.card = 3)
    (ok : check r w u D = true) : Sound (base r) (colour w) u (board D) := by
  have h := ok
  simp only [check,shell,free,Bool.and_eq_true] at h
  have sh := of_decide_eq_true h.1.1.1
  have size (j) : (board D j).card = (D.tray j).length :=
    List.toFinset_card_of_nodup (sh j).1
  have tight (j : Fin 4) (x : Cell) (m : x ∈ D.tray j) (y : Cell) (n : y ∈ D.tray j) :
      x.1 = y.1 ∨ x.2 = y.2 → x = y :=
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (sh j).2.2.1 _ m) _ n)
  refine ⟨?_,?_,?_,?_,fun j ne => by rw [size]; exact (sh j).2.1 ne,?_⟩
  · intro j z m
    have hz := List.all_eq_true.mp (of_decide_eq_true h.1.1.2 j) _ (List.mem_toFinset.mp m)
    simp only [Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,List.all_eq_true,
      Bool.or_eq_true,Bool.not_eq_true'] at hz
    refine ⟨hz.1.1,hz.1.2,?_⟩
    intro e he x
    exact (hz.2 _ (Stripe3.listed_edges lab he)).resolve_left
      (by rw [(bit_mask e z.1).mpr x];decide)
  · intro j x m y n eq
    exact tight j x (List.mem_toFinset.mp m) y (List.mem_toFinset.mp n) (Or.inl eq)
  · intro j x m y n eq
    exact tight j x (List.mem_toFinset.mp m) y (List.mem_toFinset.mp n) (Or.inr eq)
  · intro i j z m n
    have d := (sh i).2.2.2.1
    unfold away at d
    have e := List.all_eq_true.mp (of_decide_eq_true d j) z (List.mem_toFinset.mp m)
    exact of_decide_eq_true e (List.mem_toFinset.mp n)
  intro J hj
  obtain ⟨j,m,big⟩ := hj
  rw [size] at big
  have hlim := (sh j).2.2.2.2 big
  unfold limit at hlim
  have lim := of_decide_eq_true hlim J (mem_powerset.mpr (subset_univ _)) m
  have top : ((cut D J j).image base).card ≤ (cut D J j).card := card_image_le
  refine ⟨(cut D J j).image base,by omega,?_⟩
  intro A ha fail
  obtain ⟨t,mt,eq⟩ := cover tr ha.1 ha.2.1 (rfl : A.card = A.card)
  subst A
  have bad (k) (mk : k ∈ J) := misses ok ha mt k (fail k mk)
  exact mem_image.mpr ⟨t,mem_filter.mpr ⟨List.mem_toFinset.mpr (bad j m),bad⟩,rfl⟩

theorem word (lab : Stripe3.Listed (base r) r) (tr : ∀ M ∈ base r, M.card = 3)
    (ok : certify r w u D ds = true) : ready (base r) (colour w) u := by
  obtain ⟨pass,limit⟩ := Bool.and_eq_true_iff.mp ok
  have each := List.all_eq_true.mp pass
  refine ⟨(D::ds).map board,by simp,?_,(rescue D ds).image base,?_,?_⟩
  · intro V m
    obtain ⟨U,hu,rfl⟩ := List.mem_map.mp m
    exact sound lab tr (each U hu)
  · have cap : (∑ A ∈ (rescue D ds).image base, A.card) ≤
        ∑ t ∈ rescue D ds, (base t).card :=
      sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
    apply cap.trans
    apply le_trans _ (of_decide_eq_true limit)
    apply sum_le_sum
    intro t _
    exact (List.toFinset_card_le _).trans_eq (List.length_map _)
  intro A ha fail
  obtain ⟨t,mt,eq⟩ := cover tr ha.1 ha.2.1 (rfl : A.card = A.card)
  subst A
  have bad (V) (hv : V ∈ D::ds) : (V.tray 3).length < 5 ∧ t ∈ V.bad 3 := by
    obtain ⟨small,no⟩ := fail (board V) (List.mem_map.mpr ⟨V,hv,rfl⟩)
    have h := each V hv
    refine ⟨?_,misses h ha mt 3 no⟩
    simp only [check,shell,free,Bool.and_eq_true] at h
    have nd := (of_decide_eq_true h.1.1.1 3).1
    rwa [← List.toFinset_card_of_nodup nd]
  exact mem_image.mpr ⟨t,mem_filter.mpr
    ⟨List.mem_toFinset.mpr (bad D List.mem_cons_self).2,bad⟩,rfl⟩

abbrev Palette := List (ℕ × Shade)

def All (R : Rep) (L : Palette) : Prop :=
  ∀ z ∈ L, ready (base R) (colour z.1) z.2

theorem append {a b : Palette} (ha : All r a) (hb : All r b) : All r (a ++ b) := by
  intro z hz
  exact (List.mem_append.mp hz).elim (ha z) (hb z)

theorem cellsOK {K : Slim.Kit r} {L : Palette} (eq : K.palette = L)
    (h : All r L) : OddFour.CellsOK K := by
  intro z hz
  exact h z (eq ▸ hz)

end EFL13M33Three.QuadNine.OddFour.Cells
