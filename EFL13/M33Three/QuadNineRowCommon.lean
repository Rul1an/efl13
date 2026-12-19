module
public import EFL13.M33Three.QuadNineNineBank
public import EFL13.M33Three.QuadNinePack
public import EFL13.M33Three.QuadNineVacant
@[expose] public section

namespace EFL13M33Three.QuadNine.NineRows
open Finset EFLOuter
open EFL13Geometry (Family)
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace EflAux0009
def endsMask (r : List ℕ) := r.foldr (· ||| ·) 0
def cost (r : List ℕ) := 6 - 2 * r.toFinset.card
def hallOK (a b c x y z : ℕ) : Bool :=
  decide (a ≤ nbits x) && decide (b ≤ nbits y) && decide (c ≤ nbits z) &&
  decide (a+b ≤ nbits (x ||| y)) && decide (a+c ≤ nbits (x ||| z)) &&
  decide (b+c ≤ nbits (y ||| z)) && decide (a+(b+c) ≤ nbits (x ||| (y ||| z)))

end EflAux0009
open EflAux0009 (endsMask cost hallOK)
def commonOK (b c d : List ℕ) (j : Job) : Bool :=
  let u := (jobShade j).val
  let f := holes j.1 j.2.2 u
  backOK j.1 j.2.2 && rootCheck j.1 u b && rootCheck j.1 u c && rootCheck j.1 u d &&
  hallOK (cost b) (cost c) (cost d) (f b) (f c) (f d) &&
  (endsMask b ||| endsMask c ||| endsMask d ||| f b ||| f c ||| f d == 511)

private theorem end_mem {r : List ℕ} {x : Point}
    (h : (endsMask r).testBit x.val = true) : x ∈ support (base r) := by
  have hit : ∃ e ∈ r, e.testBit x.val = true := by
    induction r with
    | nil => simp [endsMask] at h
    | cons a r ih =>
      change (a ||| endsMask r).testBit x.val = true at h
      rw [Nat.testBit_or,Bool.or_eq_true] at h
      rcases h with ha|hr
      · exact ⟨a,List.mem_cons_self,ha⟩
      obtain ⟨e,he,bit⟩ := ih hr
      exact ⟨e,List.mem_cons_of_mem _ he,bit⟩
  obtain ⟨e,he,bit⟩ := hit
  exact mem_biUnion.mpr ⟨EFLMask.decode 13 e,
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨e,he,rfl⟩),
    mem_filter.mpr ⟨mem_univ _,bit⟩⟩

private def CoversBits (m : ℕ) (A : Line) :=
  ∀ x ∈ firstNine, m.testBit x.val = true → x ∈ A

private theorem joinBits {x y : ℕ} {A B : Line} (a : CoversBits x A) (b : CoversBits y B) :
    CoversBits (x ||| y) (A ∪ B) := by
  intro t ht bit
  rw [Nat.testBit_or,Bool.or_eq_true] at bit
  exact mem_union.mpr (bit.imp (a t ht) (b t ht))

private theorem invAt {s b : ℕ} (inv : backOK s b = true) {x : Point} (hx : x ∈ firstNine) :
    digit b (label s x).val = x.val := by
  have xt : x.val < 9 := by
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact i.isLt
  exact beq_iff_eq.mp (List.all_eq_true.mp inv x.val (List.mem_range.mpr xt))

private theorem rowPass {s b : ℕ} {v : Shade} {r : List ℕ}
    (inv : backOK s b = true) (check : rootCheck s v.val r = true) :
    Rainbow (label s) v (base r) ∧ (base r).card = r.toFinset.card ∧
    CoversBits (holes s b v.val r) (free firstNine (label s) v (base r)) := by
  have lim (m) (hm : m ∈ r) : m &&& 511 = m :=
    beq_iff_eq.mp (List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp check).1 m hm)
  have shape : (base r).image mask = r.toFinset := by
    have read (m) (hm : m ∈ r) : mask (EFLMask.decode 13 m) = m := by
      have l : m ≤ 511 := (lim m hm).symm.le.trans Nat.and_le_right
      exact EFLMask.mask_decode (n := 13) (show m < 2^13 by omega)
    ext m
    constructor
    · intro h
      obtain ⟨e,he,rfl⟩ := mem_image.mp h
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
      rw [read k hk]
      exact List.mem_toFinset.mpr hk
    · intro h
      exact mem_image.mpr ⟨_,List.mem_toFinset.mpr (List.mem_map.mpr
        ⟨m,List.mem_toFinset.mp h,rfl⟩),read m (List.mem_toFinset.mp h)⟩
  refine ⟨rootRain shape check,by rw [← shape,card_image_of_injective _ mask_injective],?_⟩
  intro x hx bit
  have back := invAt inv hx
  have inR {e : Line} (me : e ∈ base r) : mask e ∈ r := by
    rw [← List.mem_toFinset,← shape]
    exact mem_image_of_mem _ me
  have sub {e : Line} (me : e ∈ base r) : e ⊆ firstNine := by
    intro y hy
    rw [← bit_mask,firstMask]
    have eq := congrArg (fun w : ℕ => w.testBit y.val) (lim _ (inR me))
    simpa [Nat.testBit_and,(bit_mask e y).mpr hy] using eq
  have nine := (bit_mask firstNine x).mpr hx
  rw [firstMask] at nine
  rw [holes,Nat.testBit_xor,nine,Nat.testBit_or] at bit
  have off : (exclude s b r).testBit x.val ≠ true := fun d => by simp [d] at bit
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hx,?_⟩,?_⟩
  · intro h
    obtain ⟨e,he,t⟩ := mem_biUnion.mp h
    exact off (exclude_member (inR he) (.inl ((bit_mask _ _).mpr t)))
  · intro h
    rcases mem_insert.mp h with eq|hit
    · rw [eq] at back
      simp [bit0 back] at bit
    · obtain ⟨e,he,d⟩ := mem_image.mp hit
      apply off
      apply exclude_member (inR he)
      right
      rw [tone_eq s (sub he),d,back]

private theorem hallPass {x y z : ℕ} {R : Fin 4 → Family} {A : Fin 4 → Line}
    (a : CoversBits x (A 1)) (b : CoversBits y (A 2)) (c : CoversBits z (A 3))
    (h : hallOK (Requests R 1) (Requests R 2) (Requests R 3) x y z = true)
    (U : Finset (Fin 4)) (no : 0 ∉ U) :
    (∑ i ∈ U, Requests R i) ≤ (U.biUnion A).card := by
  simp only [hallOK,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hab⟩,hac⟩,hbc⟩,habc⟩ := h
  have casesU : ∀ W : Finset (Fin 4), 0 ∉ W → W = ∅ ∨ W = {1} ∨ W = {2} ∨ W = {3} ∨
      W = {1,2} ∨ W = {1,3} ∨ W = {2,3} ∨ W = {1,2,3} := by decide +kernel
  rcases casesU U no with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · simp
  · simpa using ha.trans (nbits_le a)
  · simpa using hb.trans (nbits_le b)
  · simpa using hc.trans (nbits_le c)
  · simpa using hab.trans (nbits_le (joinBits a b))
  · simpa using hac.trans (nbits_le (joinBits a c))
  · simpa using hbc.trans (nbits_le (joinBits b c))
  · simpa using habc.trans (nbits_le (joinBits a (joinBits b c)))

theorem commonOK_sound {b c d : List ℕ} {j : Job} (h : commonOK b c d j = true) :
    Common ![∅, base b, base c, base d] (label j.1) (jobShade j) := by
  simp only [commonOK,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨inv,hb⟩,hc⟩,hd⟩,hall⟩,cover⟩ := h
  obtain ⟨rb,cb,fb⟩ := rowPass (v := jobShade j) inv hb
  obtain ⟨rc,cc,fc⟩ := rowPass (v := jobShade j) inv hc
  obtain ⟨rd,cd,fd⟩ := rowPass (v := jobShade j) inv hd
  refine ⟨?_,?_,?_,?_⟩
  · intro x hx y hy eq
    exact Fin.ext ((invAt inv hx).symm.trans ((congrArg (fun t : Shade => digit j.2.2 t.val) eq).trans (invAt inv hy)))
  · intro i ne
    rcases (by decide : ∀ i : Fin 4, i ≠ 0 → i = 1 ∨ i = 2 ∨ i = 3) i ne with rfl|rfl|rfl
    · exact rb
    · exact rc
    exact rd
  · intro U no
    apply hallPass fb fc fd _ U no
    change hallOK (6 - 2 * (base b).card) (6 - 2 * (base c).card) (6 - 2 * (base d).card) _ _ _ = true
    rw [cb,cc,cd]
    exact hall
  · intro x hx miss
    have bit := (bit_mask firstNine x).mpr hx
    rw [firstMask,← cover] at bit
    simp only [Nat.testBit_or,Bool.or_eq_true] at bit
    rcases bit with ((((a|a)|a)|a)|a)|a
    · exact (miss 1 (by decide) (end_mem a)).elim
    · exact (miss 2 (by decide) (end_mem a)).elim
    · exact (miss 3 (by decide) (end_mem a)).elim
    · exact ⟨1,by decide,fb x hx a⟩
    · exact ⟨2,by decide,fc x hx a⟩
    exact ⟨3,by decide,fd x hx a⟩

end EFL13M33Three.QuadNine.NineRows
