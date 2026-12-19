module
public import EFL13.M33Three.Quad99MaskBridge
public import ClaudeM36.RootDefs
@[expose] public section

/-!
# Eerste conjunct van `EFLTwoQuadTypes.Actual.rootEqualities`

Voor de 38 + 61 opgeslagen wortels:
`(starOf (decoded r) p).val.map (typ (colOf (line a) (line b) p)) = mkM (signature a b p.val r)`.

Opbouw (eenmaal bewezen reflectie):
* `decode_ends` (fysiek) herschrijft de ster als `decoded (ends p r)`;
* `stars0/stars1` (randen van grootte 2) en `decoded_apart` maken `line` injectief op `ends p r`,
  dus de multiset is de lijst `(ends p r).map (typ ∘ line)`;
* elk randtype wordt compact uit het masker berekend (`edge`, met bitkleur `colN`);
* `mkM c` is de lijst met vijf tellers `rep c`; één Booleaanse permutatietoets per wortel.
-/

namespace EFLTwoQuadTypes.StarSignature
open EFL13Geometry EFL13M33Stars EFL13RankSixCatalogue ClaudeM36 StarIso Finset
open EFLTwoQuadTypes.MaskStars

/-- Bitkleur van een punt; valt samen met `colOf (line a) (line b) p`. -/
def colN (a b : Nat) (p x : Fin 13) : Fin 5 :=
  if x = p then 4 else if a.testBit x.val then (if b.testBit x.val then 3 else 1)
  else (if b.testBit x.val then 2 else 0)

theorem col_eq (a b : Nat) (p : Fin 13) : colOf (line a) (line b) p = colN a b p := by
  funext x
  simp only [colOf, colN, mem_line]

/-- Compacte rand: de kleuren van de punten van een masker. -/
def edge (a b : Nat) (p : Fin 13) (n : Nat) : List (Fin 5) :=
  ((List.finRange 13).filter (fun x => n.testBit x.val)).map (colN a b p)

theorem typ_line (a b : Nat) (p : Fin 13) (n : Nat) :
    typ (colOf (line a) (line b) p) (line n) = (edge a b p n : Multiset (Fin 5)) := by
  rw [col_eq]
  simp [typ, line, edge, Fin.univ_def, Multiset.filter_coe]

/-- Sortering van een tweetal (andere lijsten blijven staan). -/
def norm : List (Fin 5) → List (Fin 5)
  | [u, v] => if u ≤ v then [u, v] else [v, u]
  | l => l

theorem norm_perm (l : List (Fin 5)) : (norm l).Perm l := by
  match l with
  | [u, v] =>
    show (if u ≤ v then [u, v] else [v, u]).Perm [u, v]
    split_ifs
    · exact List.Perm.refl _
    · exact List.Perm.swap _ _ _
  | [] => exact List.Perm.refl _
  | [_] => exact List.Perm.refl _
  | _ :: _ :: _ :: _ => exact List.Perm.refl _

/-- De vijf tellers als lijst van randtypen. -/
def rep (c : Counts) : List (List (Fin 5)) :=
  List.replicate c.oo [0,0] ++ List.replicate c.oa [0,1] ++ List.replicate c.ob [0,2] ++
    List.replicate c.oi [0,3] ++ List.replicate c.ab [1,2]

theorem mkM_rep (c : Counts) :
    mkM c = Multiset.ofList ((rep c).map Multiset.ofList) := by
  unfold mkM rep
  rw [List.map_append, List.map_append, List.map_append, List.map_append]
  simp only [List.map_replicate, ← Multiset.coe_add, Multiset.coe_replicate,
    Multiset.nsmul_singleton]
  rfl

/-- De ene Booleaanse toets per wortel. -/
def check (a b : Nat) (p : Fin 13) (r : List Nat) : Bool :=
  decide (((ends p.val r).map (fun n => norm (edge a b p n))).Perm (rep (signature a b p.val r)))

private theorem apart_of_mem {xs : List Nat}
    (pw : xs.Pairwise (fun a b => Disjoint (line a) (line b))) {x y : Nat}
    (hx : x ∈ xs) (hy : y ∈ xs) (ne : x ≠ y) : Disjoint (line x) (line y) := by
  induction xs with
  | nil => simp at hx
  | cons m xs ih =>
    obtain ⟨first, tail⟩ := List.pairwise_cons.mp pw
    rcases List.mem_cons.mp hx with rfl | hx'
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact (ne rfl).elim
      · exact first _ hy'
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact (first _ hx').symm
      · exact ih tail hx' hy'

/-- **Brug (eenmaal bewezen).** -/
theorem bridge {a b : Nat} {p : Fin 13} {r : List Nat}
    (star : StarIso.Star (starOf (decoded r) p)) (ok : apart (ends p.val r) = true)
    (h : check a b p r = true) :
    (starOf (decoded r) p).val.map (typ (colOf (line a) (line b) p)) =
      mkM (signature a b p.val r) := by
  unfold check at h
  have hp := of_decide_eq_true h
  have pw := decoded_apart ok
  have two : ∀ n ∈ ends p.val r, (line n).card = 2 := by
    intro n hn
    apply star.two
    rw [← decode_ends]
    exact mem_image.mpr ⟨n, List.mem_toFinset.mpr hn, rfl⟩
  have empty : ∀ n ∈ ends p.val r, Disjoint (line n) (line n) → False := by
    intro n hn hd
    obtain ⟨x, hx⟩ := card_pos.mp (by rw [two n hn]; omega : 0 < (line n).card)
    exact Finset.disjoint_left.mp hd hx hx
  have nd : (ends p.val r).Nodup :=
    pw.imp_of_mem (fun {x y} hx _ hd e => empty x hx (by subst e; exact hd))
  have inj : Set.InjOn line ((ends p.val r).toFinset : Set Nat) := by
    intro x hx y hy e
    rw [Finset.mem_coe, List.mem_toFinset] at hx hy
    by_contra ne
    have d := apart_of_mem pw hx hy ne
    rw [e] at d
    exact empty y hy d
  rw [← decode_ends, decoded, image_val_of_injOn inj, Multiset.map_map, List.toFinset_val,
    List.dedup_eq_self.mpr nd, Multiset.map_coe, mkM_rep]
  have eq : (ends p.val r).map (typ (colOf (line a) (line b) p) ∘ line) =
      ((ends p.val r).map (fun n => norm (edge a b p n))).map Multiset.ofList := by
    rw [List.map_map]
    apply List.map_congr_left
    intro n _
    exact (typ_line a b p n).trans (Multiset.coe_eq_coe.mpr (norm_perm _).symm)
  rw [eq]
  exact Multiset.coe_eq_coe.mpr (hp.map _)

theorem checks0 : roots0.all (check 15 240 8) = true := by decide +kernel
theorem checks1 : roots1.all (check 15 120 7) = true := by decide +kernel

theorem first0 (r : List Nat) (hr : r ∈ roots0) :
    (starOf (decoded r) (8 : Fin 13)).val.map (typ (colOf (line 15) (line 240) 8)) =
      mkM (signature 15 240 (8 : Fin 13).val r) :=
  bridge (stars0 r hr) (List.all_eq_true.mp all0 r hr) (List.all_eq_true.mp checks0 r hr)

theorem first1 (r : List Nat) (hr : r ∈ roots1) :
    (starOf (decoded r) (7 : Fin 13)).val.map (typ (colOf (line 15) (line 120) 7)) =
      mkM (signature 15 120 (7 : Fin 13).val r) :=
  bridge (stars1 r hr) (List.all_eq_true.mp all1 r hr) (List.all_eq_true.mp checks1 r hr)

/-- Precies de vorm van de eerste conjunct in `EFLTwoQuadTypes.Actual.rootEqualities`. -/
example (r : List Nat) (hr : r ∈ roots0) :
    let E := starOf (decoded r) (8 : Fin 13)
    E.val.map (typ (colOf (line 15) (line 240) 8)) = mkM (signature 15 240 (8 : Fin 13).val r) :=
  first0 r hr
example (r : List Nat) (hr : r ∈ roots1) :
    let E := starOf (decoded r) (7 : Fin 13)
    E.val.map (typ (colOf (line 15) (line 120) 7)) = mkM (signature 15 120 (7 : Fin 13).val r) :=
  first1 r hr

/-! Negatieve controles: een specifieke onjuiste telvector wordt verworpen. -/

/-- Wortel `roots1[0]` heeft telvector ⟨2,1,0,0,1⟩; de vector ⟨2,0,1,0,1⟩ (A en B verwisseld) faalt. -/
example : signature 15 120 7 roots1[0] = ⟨2,1,0,0,1⟩ := by decide +kernel
example : decide (((ends 7 roots1[0]).map (fun n => norm (edge 15 120 7 n))).Perm
    (rep ⟨2,0,1,0,1⟩)) = false := by decide +kernel

/-- Wortel `roots0[0]` heeft telvector ⟨2,0,0,0,2⟩; de vector ⟨1,1,0,0,2⟩ (zelfde graad) faalt. -/
example : decide (((ends 8 roots0[0]).map (fun n => norm (edge 15 240 8 n))).Perm
    (rep ⟨1,1,0,0,2⟩)) = false := by decide +kernel

theorem wrong0 :
    (starOf (decoded roots0[0]) (8 : Fin 13)).val.map (typ (colOf (line 15) (line 240) 8)) ≠
      mkM ⟨1,1,0,0,2⟩ := by
  rw [first0 _ (List.getElem_mem (by decide)),
    show signature 15 240 (8 : Fin 13).val roots0[0] = ⟨2,0,0,0,2⟩ by decide +kernel]
  intro h
  have := congrArg (Multiset.count t00) h
  revert this
  decide

end EFLTwoQuadTypes.StarSignature
