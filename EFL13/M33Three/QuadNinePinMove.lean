module
public import EFL13.M33Three.QuadNinePin
public import EFL13.M33Three.QuadNineMix
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset EFLOuter LL EFL13Completion
open EFL13Geometry (Family)
open EFL13M33Three.Vacancy (outer)
set_option maxHeartbeats 4200000
variable {F A B C D : Family} {L : LL.Line}
theorem pinMove (banks : ∀ t ∈ duo8, PinBank t) (nine : (outside L).card = 9)
    (a : Row (outside L) A) (b : Row (outside L) B) (off : Disjoint A B)
    (c : Row (outside L) C) (sc : C.card = 2) {x : Point} (hx : x ∈ outside L) :
    ∃ p : Lab, Set.InjOn p (↑(outside L) : Set Point) ∧ Rainbow p (p x) A ∧
      Rainbow p (p x) B ∧ Rainbow p (p x) C := by
  obtain ⟨U,V,au,bv,ru,rv,su,sv,apart⟩ := extendPair nine a b off
  obtain ⟨t,mt,σ,base,f,g⟩ := normalPair nine ru rv su sv apart
  have move {R : Family} {r : Rep} (h : reprOf R σ r) : (send σ R).image mask = r.toFinset := by
    rw [send,image_image];exact h
  obtain ⟨p,lab,ra,rb,rc⟩ := banks t mt (send σ U) (send σ V) (send σ C)
    (move f) (move g) (base ▸ c.sendTo σ) ((send_size σ C).trans sc)
    (σ x) (base ▸ mem_map_of_mem σ hx)
  refine ⟨p ∘ σ,?_,ra.pull.shrink au,rb.pull.shrink bv,rc.pull⟩
  rw [← base] at lab
  intro i hi j hj h
  exact σ.injective (lab (mem_map_of_mem σ hi) (mem_map_of_mem σ hj) h)

theorem onePinned (d : Row (outside L) D) (sd : D.card = 1) (nine : (outside L).card = 9)
    {p : Lab} (lab : Set.InjOn p (↑(outside L) : Set Point))
    {x : Point} (hx : x ∈ support D) :
    Rainbow p (p x) D ∧ 6 ≤ (free (outside L) p (p x) D).card := by
  obtain ⟨e,he,xe⟩ := mem_biUnion.mp hx
  have inside := d.inside _ he xe
  have uniq (f) (hf : f ∈ D) : f = e := card_le_one.mp sd.le f hf e he
  constructor
  · exact ⟨fun i hi j hj _ => (uniq i hi).trans (uniq j hj).symm,
      fun i hi => by rw [uniq i hi]; exact mid_off lab (d.inside _ he) (d.size _ he) xe⟩
  let Z := outside L \ support D
  let bad := Z.filter (fun y => p y ∈ taken p (p x) D)
  have cut : bad.card ≤ (D.image (middle p)).card := by
    apply card_le_card_of_injOn p
    · intro y h
      obtain ⟨k,v⟩ := mem_filter.mp h
      rcases mem_insert.mp v with eq|m
      · exact ((mem_sdiff.mp k).2 ((lab (mem_sdiff.mp k).1 inside eq).symm ▸ hx)).elim
      exact m
    · exact lab.mono fun _ m => (mem_sdiff.mp (mem_filter.mp m).1).1
  have bound := cut.trans card_image_le
  have total := card_filter_add_card_filter_not (s:=Z) (fun y => p y ∈ taken p (p x) D)
  have rem : (outside L).card - (support D).card ≤ Z.card := le_card_sdiff _ _
  rw [d.card] at rem
  change bad.card + (free (outside L) p (p x) D).card = Z.card at total
  omega
end EFL13M33Three.QuadNine
