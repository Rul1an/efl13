module
public import EFL13.Outer.OuterCore
public import EFL13.M33Three.QuadNineCheck
@[expose] public section
namespace EFL13M33Three.QuadNine
open EFLOuter Finset EFL13Geometry EFL13Completion
abbrev P := Fin 13
abbrev Rep := List Nat
abbrev Layer := List Rep

def reprOf (D : Family) (τ : P ↪ P) (r : Rep) :=
  D.image (fun M => mask (M.map τ)) = r.toFinset

/-- Only triples meeting the requested anchor are added. -/
def choices (r : Rep) (x : P) := (gen r 13 3 8191).filter (fun m => m.testBit x.val)

theorem choices_complete {Q D : Family} {τ : P ↪ P} {rep : Rep}
    (linear : Linear Q) (sub : D ⊆ Q) (himg : reprOf D τ rep)
    {L : EFL13Geometry.Line} (hL : L ∈ Q) (notD : L ∉ D) (hcard : L.card = 3)
    {p : P} (meet : p ∈ L) :
    mask (L.map τ) ∈ choices rep (τ p) := by
  unfold reprOf at himg
  have rep_mem {r : ℕ} (hr : r ∈ rep) : ∃ M ∈ D, mask (M.map τ) = r := by
    have : r ∈ rep.toFinset := List.mem_toFinset.mpr hr
    rw [← himg] at this
    exact mem_image.mp this
  have generated : mask (L.map τ) ∈ gen rep 13 3 8191 := by
    have h := gen_complete rep 13 3 8191 ((L.map τ).map Fin.valEmbedding) le_rfl
      (fun x hx => by obtain ⟨y, _, rfl⟩ := mem_map.mp hx; exact y.isLt)
      (by rw [card_map, card_map, hcard])
      (fun x hx => by obtain ⟨y, _, rfl⟩ := mem_map.mp hx; exact testBit_full y.isLt)
      (by
        intro x hx y hy ne
        obtain ⟨x', hx', rfl⟩ := mem_map.mp hx
        obtain ⟨y', hy', rfl⟩ := mem_map.mp hy
        obtain ⟨a, ha, rfl⟩ := mem_map.mp hx'
        obtain ⟨b, hb, rfl⟩ := mem_map.mp hy'
        apply Bool.eq_false_iff.mpr
        intro hbit
        obtain ⟨r, hr, bx, b_y⟩ := (testBit_adj rep _ _).mp hbit
        obtain ⟨M, hM, rfl⟩ := rep_mem hr
        have aM : a ∈ M := (mem_map' τ).mp ((bit_mask _ _).mp bx)
        have bM : b ∈ M := (mem_map' τ).mp ((bit_mask _ _).mp b_y)
        have ab : a ≠ b := fun e => ne (by rw [e])
        have two : ({a, b} : EFL13Geometry.Line).card = 2 := card_pair ab
        have inside : ({a, b} : EFL13Geometry.Line) ⊆ L ∩ M := by
          intro z hz
          rcases mem_insert.mp hz with rfl | hz
          · exact mem_inter.mpr ⟨ha, aM⟩
          · rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨hb, bM⟩
        have := linear L hL M (sub hM) (fun e => notD (e ▸ hM))
        have := card_le_card inside
        omega)
    simpa [mask, sum_map] using h
  exact List.mem_filter.mpr ⟨generated,(bit_mask _ _).mpr (mem_map_of_mem τ meet)⟩

def testLink (next : Layer) (r : Rep) (x sig : Nat) : Bool :=
  img sig 8191 == 8191 && digit sig 9 == 9 && digit sig 10 == 10 &&
    (next.contains (sortL ((x :: r).map (img sig))))

def checkRow (r : Rep) (p : P) (next : Layer) (links : List Nat) :=
  zipOK (testLink next r) (choices r p) links

theorem extendRepr {Q D : Family} {τ : P ↪ P} {r : Rep} {p q : P}
    (linear : Linear Q) (sub : D ⊆ Q) (himg : reprOf D τ r)
    (pa : τ p = 9) (qb : τ q = 10)
    {M : EFL13Geometry.Line} (hM : M ∈ Q) (out : M ∉ D) (three : M.card = 3)
    {x : P} (meet : x ∈ M) {next : Layer} {links : List Nat}
    (ok : checkRow r (τ x) next links = true) :
    ∃ r' ∈ next, ∃ σ : P ↪ P, σ p = 9 ∧ σ q = 10 ∧ reprOf (insert M D) σ r' := by
  obtain ⟨s,h⟩ := zipOK_mem ok (choices_complete linear sub himg hM out three meet)
  simp only [testLink,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at h
  obtain ⟨⟨⟨surj,a⟩,b⟩,child⟩ := h
  let e := emb s surj
  refine ⟨_,child,τ.trans e,?_,?_,?_⟩
  · change e (τ p) = 9
    rw [pa]
    exact Fin.ext a
  · change e (τ q) = 10
    rw [qb]
    exact Fin.ext b
  unfold reprOf at himg ⊢
  rw [sortL,List.toFinset_eq_of_perm _ _ (List.perm_insertionSort _ _)]
  have each (L : EFL13Geometry.Line) : mask (L.map (τ.trans e)) = img s (mask (L.map τ)) := by
    rw [img_mask s e (fun _ => rfl),map_map]
  simp only [each]
  have comp : (fun L : EFL13Geometry.Line => img s (mask (L.map τ))) =
      img s ∘ fun L => mask (L.map τ) := rfl
  rw [comp,← image_image,image_insert,himg]
  ext z
  simp

end EFL13M33Three.QuadNine
