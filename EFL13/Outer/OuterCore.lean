module
public import EFL13.Outer.OuterBits
public import EFL13.Geometry
@[expose] public section

/-! The coverage chain. A class at level `i` is a code of sorted line masks. For every
parent the generator lists all admissible new lines of the next length; each must be
matched, in that order, by a link `child * 2^52 + sig` whose point map sends the parent
lines plus the new line onto the child's lines. -/
namespace EFLOuter
open Finset EFL13Geometry

def sortL (l : List ℕ) : List ℕ := l.insertionSort (· ≤ ·)

def linkOK (next : Tab) (rep : List ℕ) (S link : ℕ) : Bool :=
  img (link % 2 ^ 52) 8191 == 8191 &&
    unpack 16 (next.get (link / 2 ^ 52)) == sortL ((S :: rep).map (img (link % 2 ^ 52)))

def zipOK (f : ℕ → ℕ → Bool) : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: as, b :: bs => f a b && zipOK f as bs
  | _, _ => false

theorem zipOK_mem {f : ℕ → ℕ → Bool} : ∀ {as bs : List ℕ}, zipOK f as bs = true →
    ∀ {a}, a ∈ as → ∃ b, f a b = true
  | [], _, _, _, ha => absurd ha (List.not_mem_nil)
  | a :: as, [], h, _, _ => by simp [zipOK] at h
  | a :: as, b :: bs, h, x, hx => by
    simp only [zipOK, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨b, h.1⟩
    · exact zipOK_mem h.2 hx

def parentOK (next : Tab) (len code : ℕ) (links : List ℕ) : Bool :=
  zipOK (linkOK next (unpack 16 code)) (gen (unpack 16 code) 13 len 8191) links

/-- After `i` steps the first `i` long lines, in the order of `lens`, are a copy of a class. -/
def Placed (Q : Family) (lens : List ℕ) (i code : ℕ) : Prop :=
  ∃ (τ : Fin 13 ↪ Fin 13) (D : Family), D ⊆ Q ∧
    D.image (fun L => mask (L.map τ)) = (unpack 16 code).toFinset ∧
    ∀ ℓ, (D.filter fun L => L.card = ℓ).card = (lens.take i).count ℓ

theorem placed_root (Q : Family) (lens : List ℕ) : Placed Q lens 0 0 :=
  ⟨Function.Embedding.refl _, ∅, empty_subset _, by simp [unpack], by simp⟩

private theorem fresh {Q : Family} {lens : List ℕ} {i : ℕ} (hi : i < lens.length)
    (hcount : ∀ ℓ, 3 ≤ ℓ → count Q ℓ = lens.count ℓ) (hlen : ∀ ℓ ∈ lens, 3 ≤ ℓ)
    {D : Family} (counts : ∀ ℓ, (D.filter fun L => L.card = ℓ).card = (lens.take i).count ℓ) :
    ∃ L ∈ Q, L ∉ D ∧ L.card = lens[i] := by
  have pre : (lens.take (i + 1)).count lens[i] ≤ lens.count lens[i] :=
    (List.take_sublist _ _).count_le _
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.count_append,
    List.count_singleton_self] at pre
  have lt : (D.filter fun L => L.card = lens[i]).card < (Q.filter fun L => L.card = lens[i]).card := by
    rw [counts]
    change _ < count Q lens[i]
    rw [hcount _ (hlen _ (List.getElem_mem hi))]
    omega
  obtain ⟨L, hL, out⟩ := exists_mem_notMem_of_card_lt_card lt
  obtain ⟨hq, hc⟩ := mem_filter.mp hL
  exact ⟨L, hq, fun hd => out (mem_filter.mpr ⟨hd, hc⟩), hc⟩

theorem step {Q : Family} {lens : List ℕ} {i code : ℕ} {next : Tab} {links : List ℕ}
    (hi : i < lens.length) (linear : Linear Q)
    (hcount : ∀ ℓ, 3 ≤ ℓ → count Q ℓ = lens.count ℓ) (hlen : ∀ ℓ ∈ lens, 3 ≤ ℓ)
    (ok : parentOK next lens[i] code links = true) (placed : Placed Q lens i code) :
    ∃ c, Tab.Mem c next ∧ Placed Q lens (i + 1) c := by
  obtain ⟨τ, D, sub, himg, counts⟩ := placed
  obtain ⟨L, hL, notD, hcard⟩ := fresh hi hcount hlen counts
  set rep := unpack 16 code
  have rep_mem {r : ℕ} (hr : r ∈ rep) : ∃ M ∈ D, mask (M.map τ) = r := by
    have : r ∈ rep.toFinset := List.mem_toFinset.mpr hr
    rw [← himg] at this
    exact mem_image.mp this
  have generated : mask (L.map τ) ∈ gen rep 13 lens[i] 8191 := by
    have h := gen_complete rep 13 lens[i] 8191 ((L.map τ).map Fin.valEmbedding) le_rfl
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
        have two : ({a, b} : Line).card = 2 := card_pair ab
        have inside : ({a, b} : Line) ⊆ L ∩ M := by
          intro z hz
          rcases mem_insert.mp hz with rfl | hz
          · exact mem_inter.mpr ⟨ha, aM⟩
          · rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨hb, bM⟩
        have := linear L hL M (sub hM) (fun e => notD (e ▸ hM))
        have := card_le_card inside
        omega)
    simpa [mask, sum_map] using h
  obtain ⟨link, hlink⟩ := zipOK_mem ok generated
  simp only [linkOK, Bool.and_eq_true, beq_iff_eq] at hlink
  obtain ⟨surj, child⟩ := hlink
  set sig := link % 2 ^ 52
  let σ := emb sig surj
  refine ⟨next.get (link / 2 ^ 52), Tab.get_mem _ _, τ.trans σ, insert L D,
    insert_subset hL sub, ?_, ?_⟩
  · rw [child, sortL, List.toFinset_eq_of_perm _ _ (List.perm_insertionSort _ _)]
    have each (M : Line) : mask (M.map (τ.trans σ)) = img sig (mask (M.map τ)) := by
      rw [img_mask sig σ (fun _ => rfl), map_map]
    simp only [each]
    have comp : (fun M : Line => img sig (mask (M.map τ))) = img sig ∘ fun M => mask (M.map τ) := rfl
    rw [comp, ← image_image, image_insert, himg]
    ext x
    simp [rep]
  · intro ℓ
    rw [filter_insert, List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
      List.count_append, ← counts ℓ, List.count_singleton]
    by_cases e : L.card = ℓ
    · have notF : L ∉ D.filter fun L => L.card = ℓ := fun h => notD (mem_filter.mp h).1
      rw [ite_eq_left e, card_insert_of_notMem notF, ← hcard, e]
      simp
    · rw [ite_eq_right e]
      have : ¬ (lens[i] = ℓ) := fun h => e (hcard.trans h)
      simp [this]

/-- Every family of the profile reaches a final class of the chain. -/
theorem reach {Q : Family} {lens : List ℕ} (T : ℕ → Tab) (linear : Linear Q)
    (hcount : ∀ ℓ, 3 ≤ ℓ → count Q ℓ = lens.count ℓ) (hlen : ∀ ℓ ∈ lens, 3 ≤ ℓ)
    (root : Tab.Mem 0 (T 0))
    (levels : ∀ i (h : i < lens.length), (T i).all (parentOK (T (i + 1)) lens[i]) = true) :
    ∀ i ≤ lens.length, ∃ c, Tab.Mem c (T i) ∧ Placed Q lens i c := by
  intro i
  induction i with
  | zero => exact fun _ => ⟨0, root, placed_root Q lens⟩
  | succ i ih =>
    intro hi
    obtain ⟨c, mem, placed⟩ := ih (by omega)
    obtain ⟨links, ok⟩ := Tab.all_mem (levels i (by omega)) mem
    exact step (by omega) linear hcount hlen ok placed

/-- At the last level every long line is placed and no placed line is a pair. -/
theorem placed_all {Q : Family} {lens : List ℕ} {c : ℕ}
    (hcount : ∀ ℓ, 3 ≤ ℓ → count Q ℓ = lens.count ℓ) (hlen : ∀ ℓ ∈ lens, 3 ≤ ℓ)
    (placed : Placed Q lens lens.length c) :
    ∃ (τ : Fin 13 ↪ Fin 13) (D : Family), D ⊆ Q ∧
      D.image (fun L => mask (L.map τ)) = (unpack 16 c).toFinset ∧
      (∀ L ∈ Q, 3 ≤ L.card → L ∈ D) ∧ ∀ L ∈ D, 3 ≤ L.card := by
  obtain ⟨τ, D, sub, image, counts⟩ := placed
  rw [List.take_length] at counts
  refine ⟨τ, D, sub, image, ?_, ?_⟩
  · intro L hL big
    have eq : (D.filter fun M => M.card = L.card) = Q.filter fun M => M.card = L.card := by
      apply eq_of_subset_of_card_le (filter_subset_filter _ sub)
      rw [counts]
      exact (hcount _ big).le
    have : L ∈ Q.filter fun M => M.card = L.card := mem_filter.mpr ⟨hL, rfl⟩
    rw [← eq] at this
    exact (mem_filter.mp this).1
  · intro L hL
    by_contra small
    have pos : 0 < (D.filter fun M => M.card = L.card).card :=
      card_pos.mpr ⟨L, mem_filter.mpr ⟨hL, rfl⟩⟩
    rw [counts] at pos
    have := hlen _ (List.count_pos_iff.mp pos)
    omega

end EFLOuter
