module
public import EFL13.M33Three.NineMatchCheck
public import EFL13.M33Three.QuadSixABExact
@[expose] public section

namespace EFL13M33Three.NineMatch
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars Outside Finset
attribute [local instance 2500] Finset.decidableDforallFinset

/-- It suffices to identify the quads and triples. Missing pairs can then be added
before applying the complete normalized colour certificate. -/
private theorem decoded_mem {L : Line} {ls : List Nat} :
    L ∈ decoded ls ↔ ∃ n ∈ ls, line n = L := by simp [decoded]

private theorem bits_subset {m a : Nat} (small : m < 8192) :
    m &&& a = m ↔ line m ⊆ line a := by
  constructor
  · intro eq x hx
    have bit := mem_line.mp hx
    rw [← eq,Nat.testBit_and] at bit
    exact mem_line.mpr (Bool.and_eq_true_iff.mp bit).2
  · intro sub
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    by_cases h : m.testBit i = true
    · have lt : i < 13 := by
        by_contra! hi
        have bound : m < 2^i := lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide : 0 < 2) hi)
        rw [Nat.testBit_lt_two_pow bound] at h
        contradiction
      have ha := mem_line.mp (sub (show (⟨i,lt⟩ : Fin 13) ∈ line m from mem_line.mpr h))
      simp [h,ha]
    · simp [Bool.eq_false_iff.mpr h]

private def shape (j : Nat) :=
  (SixAB.anchors j).all (SixAB.whole j).contains &&
  (SixAB.whole j).all (fun n => decide (n < 8192) && (
     (SixAB.anchors j).contains n || (decide ((line n).card = 2) &&
     (SixAB.anchors j).all (fun k => !decide (line n ⊆ line k)))))
private theorem shapes : SixAB.reps.all shape = true := by decide +kernel

theorem finish_long {j : Nat} (hj : j ∈ SixAB.reps) {added : List Nat}
    (col : CoreSol (decoded (whole j added))) (Q : Family) (lin : Linear Q)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (longMem : decoded (SixAB.anchors j ++ added) ⊆ Q)
    (exhaust : ∀ L ∈ Q, 3 ≤ L.card → L ∈ decoded (SixAB.anchors j ++ added)) :
    Colorable Q := by
  let S := decoded (SixAB.anchors j ++ added)
  let F := completion Q
  have req : S ⊆ F := longMem.trans (subset_completion Q)
  have old {L : Line} (hL : L ∈ F) (h3 : 3 ≤ L.card) : L ∈ S := by
    rcases mem_union.mp hL with h | h
    · exact exhaust L h h3
    · have eq := (mem_missing.mp h).1
      omega
  obtain ⟨inc,info⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp shapes j hj)
  have inBase {n : Nat} (hn : n ∈ SixAB.anchors j) : n ∈ SixAB.whole j :=
    List.contains_iff_mem.mp (List.all_eq_true.mp inc n hn)
  have inWhole {L : Line} (mem : L ∈ S) : L ∈ decoded (whole j added) := by
    obtain ⟨n,hn,rfl⟩ := decoded_mem.mp mem
    rcases List.mem_append.mp hn with base | add
    · by_cases kept : added.all (fun a => n &&& a != n) = true
      · exact decoded_mem.mpr ⟨n,List.mem_append_left _ (List.mem_filter.mpr ⟨inBase base,kept⟩),rfl⟩
      · have someCut : ∃ a ∈ added, n &&& a = n := by
          by_contra! no
          exact kept (List.all_eq_true.mpr (fun a ha => by simpa using no a ha))
        obtain ⟨a,ha,eq⟩ := someCut
        have small := of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp info n (inBase base))).1
        have sub := (bits_subset small).mp eq
        have memA := longMem (decoded_mem.mpr ⟨a,List.mem_append_right _ ha,rfl⟩)
        by_cases equal : line n = line a
        · exact decoded_mem.mpr ⟨a,List.mem_append_right _ ha,equal.symm⟩
        · have hnQ := longMem (decoded_mem.mpr ⟨n,List.mem_append_left _ base,rfl⟩)
          have conflict := lin _ hnQ _ memA equal
          rw [inter_eq_left.mpr sub] at conflict
          have lower := sz _ hnQ
          omega
    · exact decoded_mem.mpr ⟨n,List.mem_append_right _ add,rfl⟩
  apply of_completion
  apply col F (linear_completion lin) (length_completion sz) _ (fun L hL h4 => inWhole (old hL (by omega)))
  intro L hL
  obtain ⟨n,hn,rfl⟩ := decoded_mem.mp hL
  rcases List.mem_append.mp hn with filtered | add
  · obtain ⟨base,kept⟩ := List.mem_filter.mp filtered
    obtain ⟨small,spec⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp info n base)
    rcases Bool.or_eq_true_iff.mp spec with anchor | pair
    · exact req (decoded_mem.mpr ⟨n,List.mem_append_left _ (List.contains_iff_mem.mp anchor),rfl⟩)
    obtain ⟨two,noBase⟩ := Bool.and_eq_true_iff.mp pair
    have eq2 := of_decide_eq_true two
    obtain ⟨x,y,ne,eq⟩ := card_eq_two.mp eq2
    obtain ⟨K,hK,hx,hy⟩ := covers_completion Q x y ne
    have sub : line n ⊆ K := by rw [eq]; exact insert_subset hx (singleton_subset_iff.mpr hy)
    by_cases big : 3 ≤ K.card
    · obtain ⟨k,hk,rfl⟩ := decoded_mem.mp (old hK big)
      rcases List.mem_append.mp hk with b | a
      · exact False.elim (by simpa [sub] using List.all_eq_true.mp noBase k b)
      · have eqmask := (bits_subset (of_decide_eq_true small)).mpr sub
        exact False.elim (by simpa [eqmask] using List.all_eq_true.mp kept k a)
    · exact (eq_of_subset_of_card_le sub (by omega)) ▸ hK
  · exact req (decoded_mem.mpr ⟨n,List.mem_append_right _ add,rfl⟩)
end EFL13M33Three.NineMatch
