module
public import EFL13.M33Three.ReserveUnion
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Reserve
open EFL13Geometry EFL13Completion EFLFan Finset Single
variable {Q A S R M : Family} {T L : Line} {x y z : Fin 13}

variable {u v : Fin 13}
def away (Q : Family) (u v x : Fin 13) := helpers Q x \ {u,v}

theorem distinct_four (b : Balanced Q)
    (du : degree Q u = 3) (dv : degree Q v = 3) (uv : u ≠ v)
    (hx : 5 ≤ (helpers Q x).card) (hy : 5 ≤ (helpers Q y).card)
    (hz : 5 ≤ (helpers Q z).card) (six : 6 ≤ (helpers Q x ∪ helpers Q z).card) :
    ∃ a ∈ away Q u v x ∩ away Q u v z,
    ∃ d ∈ (away Q u v x).erase a, ∃ e ∈ (away Q u v y).erase a,
    ∃ f ∈ (away Q u v z).erase a, d ≠ e ∧ d ≠ f ∧ e ≠ f := by
  let W : Line := {u,v}
  have cw : W.card = 2 := card_pair uv
  have sm (B : Line) : B.card ≤ (B \ W).card + 2 := by
    have := card_sdiff_add_card_inter B W
    have := card_le_card (inter_subset_right (s₁:=B) (s₂:=W))
    omega
  have lower (p) (hp : 5 ≤ (helpers Q p).card) : 3 ≤ (away Q u v p).card := by
    have := sm (helpers Q p)
    change 3 ≤ (helpers Q p \ W).card
    omega
  have wn : W ⊆ normal Q := insert_subset (mem_filter.mpr ⟨mem_univ _,du⟩)
    (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,dv⟩))
  have sub (p) : away Q u v p ⊆ normal Q \ W :=
    fun _ m => mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp m).1).1,(mem_sdiff.mp m).2⟩
  have le := card_le_card (union_subset (sub x) (sub z))
  rw [card_sdiff_of_subset wn,seven b,cw] at le
  have lx := lower x hx
  have lz := lower z hz
  have eq := card_union_add_card_inter (away Q u v x) (away Q u v z)
  obtain ⟨a,ma⟩ := card_pos.mp
    (show 0 < (away Q u v x ∩ away Q u v z).card by omega)
  refine ⟨a,ma,four_outside _ _ _ lx (lower y hy) lz ?_ a⟩
  have inc : (helpers Q x ∪ helpers Q z) \ W ⊆
      away Q u v x ∪ away Q u v y ∪ away Q u v z := by
    intro p hp
    simp only [away,W,mem_sdiff,mem_union] at hp ⊢
    tauto
  have := sm (helpers Q x ∪ helpers Q z)
  have := card_le_card inc
  omega

theorem full_support (lin : Linear Q) (cov : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 3)
    (tight : Tight Q) (hx : x ∈ low Q 2) : low Q 2 ⊆ support Q x := by
  obtain ⟨L,lt,xl,_⟩ := tight.1.2 x hx
  intro p hp
  by_cases xp : x = p
  · subst p; exact in_support lt xl xl
  obtain ⟨B,hb,xb,pb⟩ := bad_pair lin cov cap xp (tight.2 x hx p hp xp)
  exact in_support hb xb pb

theorem five_each (lin : Linear Q) (b : Balanced Q) (hx : x ∈ low Q 2)
    (sub : low Q 2 ⊆ support Q x) : 5 ≤ (helpers Q x).card := by
  have eq : ((low Q 2).erase x).card = 2 := by rw [card_erase_of_mem hx,b.twos]
  obtain ⟨y,z,yz,shape⟩ := card_eq_two.mp eq
  have yy := mem_erase.mp (show y ∈ (low Q 2).erase x by rw [shape]; simp)
  have zz := mem_erase.mp (show z ∈ (low Q 2).erase x by rw [shape]; simp)
  exact helpers_five lin b (mem_filter.mp hx).2 (mem_filter.mp yy.2).2 (mem_filter.mp zz.2).2
    yy.1.symm zz.1.symm yz (sub yy.2) (sub zz.2) (sub hx)
end EFL13M33Three.Outside.Regular.Reserve
