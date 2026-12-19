module
public import EFL13.M33Three.ReciprocalTwoBatchThreeEven
@[expose] public section

/-!
# Canonical-Table Transport for Short Rows 332 and 322 (NEON-KORT-4650)

Transports canonical table entries on `firstTen` for short-row shapes `332` and `322`
to the physical `ShortPanel` obligations of `TwelvePanels` in
`EFL13.M33Three.ReciprocalTwoBatchThreeEven`.

- `Entry332` / `Panel332`: canonical entry on `firstTen` with row sizes `(3, 3, 2)` and
  conclusion `Ready332 firstTen T A B C`.
- `Entry322` / `Panel322`: canonical entry on `firstTen` with row sizes `(3, 2, 2)` and
  conclusion `Ready322 firstTen T A B C`.
- `pullSlimAt`, `pullReady332`, `pullReady322`: point-relabeling pullbacks along `σ : P ↪ P`
  preserving free color `k`, distinctness of pulled-back points, and all four cell
  inequalities `(x,i) ≠ (u,r)`, `(y,j) ≠ (u,r)`, `(x,i) ≠ (v,s)`, `(y,j) ≠ (v,s)`.
- `shortPanel332` / `shortPanel322`: transport from `Stage s source` and `Panel332 source` /
  `Panel322 source` to `ShortPanel 3 s Ready332` / `ShortPanel 2 s Ready322`.
- `twelvePanelsOfTables` & `threeEvenOfTables`: explicit coupling of the five `Panel333`
  hypotheses and seven short-table panels (`332` on `lev3..lev6`, `322` on `lev4..lev6`)
  into `TwelvePanels` and `threeEven`.
-/

namespace EFL13M33Three.QuadNine.Walk10
open EFL13Geometry EFL13Completion Finset Outside NineSplit

/-! ### Canonical entry definitions on `firstTen` -/

/-- Canonical 332 table entry on `firstTen`, analogous to `Entry333`, with row lengths
`(3, 3, 2)` and conclusion `Ready332 firstTen T A B C`. -/
def Entry332 (r : Rep) : Prop :=
  ∀ (T A B C : Family), Stripe3.Listed T r → (∀ M ∈ T, M.card = 3) →
    Row firstTen A → Row firstTen B → Row firstTen C →
    A ⊆ net firstTen T → B ⊆ net firstTen T → C ⊆ net firstTen T →
    A.card = 3 → B.card = 3 → C.card = 2 →
    Ready332 firstTen T A B C

/-- A full 332 canonical panel covering every representative in `source`. -/
def Panel332 (source : Layer) : Prop := ∀ r ∈ source, Entry332 r

/-- Canonical 322 table entry on `firstTen`, analogous to `Entry333`, with row lengths
`(3, 2, 2)` and conclusion `Ready322 firstTen T A B C`. -/
def Entry322 (r : Rep) : Prop :=
  ∀ (T A B C : Family), Stripe3.Listed T r → (∀ M ∈ T, M.card = 3) →
    Row firstTen A → Row firstTen B → Row firstTen C →
    A ⊆ net firstTen T → B ⊆ net firstTen T → C ⊆ net firstTen T →
    A.card = 3 → B.card = 2 → C.card = 2 →
    Ready322 firstTen T A B C

/-- A full 322 canonical panel covering every representative in `source`. -/
def Panel322 (source : Layer) : Prop := ∀ r ∈ source, Entry322 r

/-! ### Pullback helpers along an embedding `σ : P ↪ P` -/

private theorem image_send_eq (σ : P ↪ P) (X : Family) (g : Line → Shade) :
    (send σ X).image g = X.image (fun M => g (M.map σ)) := by
  unfold send
  rw [image_image]
  rfl

private theorem pullCellNe {σ : P ↪ P} {a b : P} {c d : Shade}
    (h : (σ a, c) ≠ (σ b, d)) : (a, c) ≠ (b, d) := by
  intro e
  obtain ⟨hab, hcd⟩ := Prod.mk.inj e
  exact h (Prod.ext (congrArg σ hab) hcd)

/-- Pull back a single `SlimAt` cell along `σ : P ↪ P`, recovering the preimage point `x ∈ Y`
with `σ x = x'`. -/
theorem pullSlimAt {Y : Line} {D R : Family} {σ : P ↪ P} {g : Line → Shade}
    {k i : Shade} {x' : Fin 13}
    (w : SlimAt (Y.map σ) (send σ D) (send σ R) g k x' i) :
    ∃ x : Fin 13, σ x = x' ∧ SlimAt Y D R (fun M => g (M.map σ)) k x i := by
  obtain ⟨hx', hfree, hik, hmiss, hnet⟩ := w
  obtain ⟨x, hxY, rfl⟩ := mem_map.mp hx'
  refine ⟨x, rfl, hxY, ?_, hik, ?_, ?_⟩
  · intro M hm hxM
    exact hfree _ (mem_image_of_mem (fun L : Line => L.map σ) hm) (mem_map_of_mem σ hxM)
  · rw [← image_send_eq σ R g]
    exact hmiss
  · intro M hm hxM
    exact hnet _ (inNet_send σ hm) (mem_map_of_mem σ hxM)

/-! ### Part 1: Transport for 332 -/

/-- Pull back a `Ready332` witness from `(Y.map σ, send σ D, send σ A, send σ B, send σ C)`
to `(Y, D, A, B, C)` along `σ : P ↪ P`. -/
theorem pullReady332 {Y : Line} {D A B C : Family} {σ : P ↪ P}
    (h : Ready332 (Y.map σ) (send σ D) (send σ A) (send σ B) (send σ C)) :
    Ready332 Y D A B C := by
  obtain ⟨g, gw, gra, grb, grc, k, hka, hkb, hkc, x', y', i, j, hxy', hij, hx', hy'⟩ := h
  obtain ⟨x, rfl, hx⟩ := pullSlimAt hx'
  obtain ⟨y, rfl, hy⟩ := pullSlimAt hy'
  refine ⟨fun M => g (M.map σ), pullWorks gw, pullRain gra, pullRain grb, pullRain grc,
    k, ?_, ?_, ?_, x, y, i, j, fun e => hxy' (congrArg σ e), hij, hx, hy⟩
  · rw [← image_send_eq σ A g]; exact hka
  · rw [← image_send_eq σ B g]; exact hkb
  · rw [← image_send_eq σ C g]; exact hkc

/-- Transport a canonical `Panel332 source` plus `Stage s source` to `ShortPanel 3 s Ready332`. -/
theorem shortPanel332 {source : Layer} {s : ℕ}
    (st : Stage s source) (p : Panel332 source) :
    ShortPanel 3 s Ready332 := by
  intro Y D ten lin tri hs A B C ra rb rc sa sb sc ha hb hc
  obtain ⟨r, m, σ, hy, rep⟩ := st Y D ten lin tri hs
  have ls : Stripe3.Listed (send σ D) r := by
    unfold Stripe3.Listed send
    rw [image_image]
    exact rep
  have triples (M : Line) (hM : M ∈ send σ D) : M.card = 3 := by
    obtain ⟨N, hN, rfl⟩ := mem_image.mp hM
    rw [card_map, (tri _ hN).2]
  have sub {X : Family} (v : X ⊆ net Y D) : send σ X ⊆ net (Y.map σ) (send σ D) := by
    intro N hN
    obtain ⟨M, hM, rfl⟩ := mem_image.mp hN
    exact inNet_send σ (v hM)
  have hr := p r m
  unfold Entry332 at hr
  rw [← hy] at hr
  exact pullReady332 (hr _ _ _ _ ls triples (ra.sendTo σ) (rb.sendTo σ) (rc.sendTo σ)
    (sub sa) (sub sb) (sub sc)
    ((send_size σ A).trans ha) ((send_size σ B).trans hb) ((send_size σ C).trans hc))

/-! ### Part 2: Transport for 322 -/

/-- Pull back a `Ready322` witness from `(Y.map σ, send σ D, send σ A, send σ B, send σ C)`
to `(Y, D, A, B, C)` along `σ : P ↪ P`, preserving distinctness of pulled-back points and
all four cell inequalities `(x,i) ≠ (u,r)`, `(y,j) ≠ (u,r)`, `(x,i) ≠ (v,s)`, `(y,j) ≠ (v,s)`. -/
theorem pullReady322 {Y : Line} {D A B C : Family} {σ : P ↪ P}
    (h : Ready322 (Y.map σ) (send σ D) (send σ A) (send σ B) (send σ C)) :
    Ready322 Y D A B C := by
  obtain ⟨g, gw, gra, grb, grc, k, hka, hkb, hkc,
    x', y', i, j, u', v', r, s, hxy', hij, hx', hy', huv', hrs, hu', hv',
    hxu', hyu', hxv', hyv'⟩ := h
  obtain ⟨x, rfl, hx⟩ := pullSlimAt hx'
  obtain ⟨y, rfl, hy⟩ := pullSlimAt hy'
  obtain ⟨u, rfl, hu⟩ := pullSlimAt hu'
  obtain ⟨v, rfl, hv⟩ := pullSlimAt hv'
  refine ⟨fun M => g (M.map σ), pullWorks gw, pullRain gra, pullRain grb, pullRain grc,
    k, ?_, ?_, ?_, x, y, i, j, u, v, r, s,
    fun e => hxy' (congrArg σ e), hij, hx, hy,
    fun e => huv' (congrArg σ e), hrs, hu, hv,
    pullCellNe hxu', pullCellNe hyu', pullCellNe hxv', pullCellNe hyv'⟩
  · rw [← image_send_eq σ A g]; exact hka
  · rw [← image_send_eq σ B g]; exact hkb
  · rw [← image_send_eq σ C g]; exact hkc

/-- Transport a canonical `Panel322 source` plus `Stage s source` to `ShortPanel 2 s Ready322`. -/
theorem shortPanel322 {source : Layer} {s : ℕ}
    (st : Stage s source) (p : Panel322 source) :
    ShortPanel 2 s Ready322 := by
  intro Y D ten lin tri hs A B C ra rb rc sa sb sc ha hb hc
  obtain ⟨r, m, σ, hy, rep⟩ := st Y D ten lin tri hs
  have ls : Stripe3.Listed (send σ D) r := by
    unfold Stripe3.Listed send
    rw [image_image]
    exact rep
  have triples (M : Line) (hM : M ∈ send σ D) : M.card = 3 := by
    obtain ⟨N, hN, rfl⟩ := mem_image.mp hM
    rw [card_map, (tri _ hN).2]
  have sub {X : Family} (v : X ⊆ net Y D) : send σ X ⊆ net (Y.map σ) (send σ D) := by
    intro N hN
    obtain ⟨M, hM, rfl⟩ := mem_image.mp hN
    exact inNet_send σ (v hM)
  have hr := p r m
  unfold Entry322 at hr
  rw [← hy] at hr
  exact pullReady322 (hr _ _ _ _ ls triples (ra.sendTo σ) (rb.sendTo σ) (rc.sendTo σ)
    (sub sa) (sub sb) (sub sc)
    ((send_size σ A).trans ha) ((send_size σ B).trans hb) ((send_size σ C).trans hc))

/-! ### Part 3: Explicit coupling to `TwelvePanels` and `threeEven` -/

/-- Explicit assembly of `TwelvePanels` from the five canonical `Panel333` hypotheses
(`lev2..lev6`) and the seven canonical short-row panels (`Panel332` on `lev3..lev6` and
`Panel322` on `lev4..lev6`). -/
theorem twelvePanelsOfTables
    (p333_2 : Panel333 lev2)
    (p333_3 : Panel333 lev3)
    (p333_4 : Panel333 lev4)
    (p333_5 : Panel333 lev5)
    (p333_6 : Panel333 lev6)
    (p332_3 : Panel332 lev3)
    (p332_4 : Panel332 lev4)
    (p332_5 : Panel332 lev5)
    (p332_6 : Panel332 lev6)
    (p322_4 : Panel322 lev4)
    (p322_5 : Panel322 lev5)
    (p322_6 : Panel322 lev6) : TwelvePanels where
  square2 := p333_2
  square3 := p333_3
  square4 := p333_4
  square5 := p333_5
  square6 := p333_6
  mixed3 := shortPanel332 stage3 p332_3
  mixed4 := shortPanel332 stage4 p332_4
  mixed5 := shortPanel332 stage5 p332_5
  mixed6 := shortPanel332 stage6 p332_6
  short4 := shortPanel322 stage4 p322_4
  short5 := shortPanel322 stage5 p322_5
  short6 := shortPanel322 stage6 p322_6

/-- Direct corollary feeding the twelve canonical panels into `threeEven`. -/
theorem threeEvenOfTables {Q : Family}
    (p333_2 : Panel333 lev2)
    (p333_3 : Panel333 lev3)
    (p333_4 : Panel333 lev4)
    (p333_5 : Panel333 lev5)
    (p333_6 : Panel333 lev6)
    (p332_3 : Panel332 lev3)
    (p332_4 : Panel332 lev4)
    (p332_5 : Panel332 lev5)
    (p332_6 : Panel332 lev6)
    (p322_4 : Panel322 lev4)
    (p322_5 : Panel322 lev5)
    (p322_6 : Panel322 lev6)
    (lin : Linear Q) (sz : ∀ M ∈ Q, 2 ≤ M.card)
    (cap : ∀ M ∈ Q, M.card ≤ 3) (lo : 14 ≤ count Q 3) (hi : count Q 3 ≤ 16) :
    Colorable Q :=
  threeEven
    (twelvePanelsOfTables p333_2 p333_3 p333_4 p333_5 p333_6
      p332_3 p332_4 p332_5 p332_6 p322_4 p322_5 p322_6)
    lin sz cap lo hi

end EFL13M33Three.QuadNine.Walk10
