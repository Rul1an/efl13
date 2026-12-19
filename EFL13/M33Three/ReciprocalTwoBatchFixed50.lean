module
public import EFL13.M33Three.ReciprocalTwoBatchClass50
@[expose] public section

namespace EFL13M33Three.Outside.Rest50
open EFL13Geometry Finset
open EFLOuter (mask)
set_option maxHeartbeats 4800000
variable {Q : Family} {H F : Line}

private theorem normalize (p : Profile Q H F) :
    ∃ σ : Fin 13 ↪ Fin 13, H.map σ = fixed6 ∧ F.map σ = fixed4 := by
  let f := (F.equivFinOfCardEq p.top).trans (fixed4.equivFinOfCardEq (by decide : fixed4.card = 4)).symm
  have two : (H \ F).card = 2 := by rw [card_sdiff_of_subset p.sub,p.high,p.top]
  let g := ((H \ F).equivFinOfCardEq two).trans
    ((fixed6 \ fixed4).equivFinOfCardEq (by decide : (fixed6 \ fixed4).card = 2)).symm
  let h := (Hᶜ.equivFinOfCardEq (lowCount p)).trans
    (fixed6ᶜ.equivFinOfCardEq (by decide : fixed6ᶜ.card = 7)).symm
  let u (x : Fin 13) := if m : x ∈ F then (f ⟨x,m⟩).val else
    if n : x ∈ H then (g ⟨x,mem_sdiff.mpr ⟨n,m⟩⟩).val else (h ⟨x,mem_compl.mpr n⟩).val
  have sub : fixed4 ⊆ fixed6 := by decide
  have first (x) : u x ∈ fixed4 ↔ x ∈ F := by
    by_cases m : x ∈ F
    · rw [show u x = _ from dite_eq_left m]
      exact iff_of_true (f ⟨x,m⟩).property m
    refine iff_of_false ?_ m
    by_cases n : x ∈ H
    · simp only [u,dite_eq_right m,dite_eq_left n]
      exact (mem_sdiff.mp (g ⟨x,mem_sdiff.mpr ⟨n,m⟩⟩).property).2
    simp only [u,dite_eq_right m,dite_eq_right n]
    exact fun k => (mem_compl.mp (h ⟨x,mem_compl.mpr n⟩).property) (sub k)
  have both (x) : u x ∈ fixed6 ↔ x ∈ H := by
    by_cases m : x ∈ F
    · exact iff_of_true (sub ((first x).mpr m)) (p.sub m)
    by_cases n : x ∈ H
    · simp only [u,dite_eq_right m,dite_eq_left n]
      exact iff_of_true (mem_sdiff.mp (g ⟨x,mem_sdiff.mpr ⟨n,m⟩⟩).property).1 n
    simp only [u,dite_eq_right m,dite_eq_right n]
    exact iff_of_false (mem_compl.mp (h ⟨x,mem_compl.mpr n⟩).property) n
  have inj : Function.Injective u := by
    intro x y e
    by_cases m : x ∈ F
    · have l := (first y).mp (e ▸ (first x).mpr m)
      simp only [u,dite_eq_left m,dite_eq_left l] at e
      exact congrArg Subtype.val (f.injective (Subtype.ext e))
    have l : y ∉ F := fun l => m ((first x).mp (e.symm ▸ (first y).mpr l))
    by_cases n : x ∈ H
    · have r := (both y).mp (e ▸ (both x).mpr n)
      simp only [u,dite_eq_right m,dite_eq_right l,dite_eq_left n,dite_eq_left r] at e
      exact congrArg Subtype.val (g.injective (Subtype.ext e))
    have r : y ∉ H := fun r => n ((both x).mp (e.symm ▸ (both y).mpr r))
    simp only [u,dite_eq_right m,dite_eq_right l,dite_eq_right n,dite_eq_right r] at e
    exact congrArg Subtype.val (h.injective (Subtype.ext e))
  refine ⟨⟨u,inj⟩,eq_of_subset_of_card_le ?_ ?_,eq_of_subset_of_card_le ?_ ?_⟩
  · intro y m
    obtain ⟨x,i,rfl⟩ := mem_map.mp m
    exact (both _).mpr i
  · rw [card_map,p.high];decide
  · intro y m
    obtain ⟨x,i,rfl⟩ := mem_map.mp m
    exact (first _).mpr i
  rw [card_map,p.top];decide

def parts (Q : Family) (H : Line) := Hᶜ.image (matching Q H)

theorem normalized (p : Profile Q H F) (lin : Linear Q) (no : Missing Q) :
    ∃ r ∈ reps, ∃ σ : Fin 13 ↪ Fin 13, H.map σ = fixed6 ∧ F.map σ = fixed4 ∧
      represent (parts Q H) σ = familyCode r := by
  obtain ⟨σ,s6,s4⟩ := normalize p
  let mapE (E : Line) := E.map σ
  let mapB (B : Family) := B.image mapE
  let P := (parts Q H).image mapB
  have inj : Function.Injective mapE := map_injective σ
  obtain ⟨all,apart⟩ := partition p lin no
  have good : PairsOf P := by
    constructor
    · intro B b
      obtain ⟨L,l,rfl⟩ := mem_image.mp b
      obtain ⟨x,m,rfl⟩ := mem_image.mp l
      rw [show mapB (matching Q H x) = _ from rfl,card_image_of_injective _ inj]
      exact (lowPair p lin no m).1
    · intro B b E e G g ne
      obtain ⟨L,l,rfl⟩ := mem_image.mp b
      obtain ⟨x,m,rfl⟩ := mem_image.mp l
      obtain ⟨I,i,rfl⟩ := mem_image.mp e
      obtain ⟨J,j,rfl⟩ := mem_image.mp g
      apply disjoint_left.mpr
      intro z a b
      obtain ⟨v,u,rfl⟩ := mem_map.mp a
      exact disjoint_left.mp ((lowPair p lin no m).2.1 I i J j (fun e => ne (congrArg mapE e)))
        u ((mem_map' σ).mp b)
    intro B b D d ne
    obtain ⟨L,l,rfl⟩ := mem_image.mp b
    obtain ⟨x,m,rfl⟩ := mem_image.mp l
    obtain ⟨K,k,rfl⟩ := mem_image.mp d
    obtain ⟨y,n,rfl⟩ := mem_image.mp k
    apply disjoint_left.mpr
    intro E e g
    obtain ⟨I,i,rfl⟩ := mem_image.mp e
    obtain ⟨J,j,eq⟩ := mem_image.mp g
    exact disjoint_left.mp (apart x m y n (fun v => ne (by rw [v]))) i (inj eq ▸ j)
  have seven : P.card = 7 := by
    have same : P = Hᶜ.image (fun x => mapB (matching Q H x)) := by
      unfold P parts
      rw [image_image]
      rfl
    rw [same,card_image_of_injOn,lowCount p]
    intro x m y n e
    by_contra v
    obtain ⟨E,i⟩ := card_pos.mp (show 0 < (matching Q H x).card by rw [(lowPair p lin no m).1];decide)
    change mapB (matching Q H x) = mapB (matching Q H y) at e
    have j : mapE E ∈ mapB (matching Q H y) := e ▸ mem_image_of_mem mapE i
    obtain ⟨J,k,l⟩ := mem_image.mp j
    exact disjoint_left.mp (apart x m y n v) i (inj l ▸ k)
  have all' : P.biUnion id = edges fixed6 fixed4 := by
    have eq : P.biUnion id = (Hᶜ.biUnion (matching Q H)).image mapE := by
      ext E
      constructor
      · intro h
        obtain ⟨B,b,e⟩ := mem_biUnion.mp h
        obtain ⟨L,l,rfl⟩ := mem_image.mp b
        obtain ⟨x,m,rfl⟩ := mem_image.mp l
        obtain ⟨I,i,rfl⟩ := mem_image.mp e
        exact mem_image_of_mem _ (mem_biUnion.mpr ⟨x,m,i⟩)
      intro h
      obtain ⟨I,i,rfl⟩ := mem_image.mp h
      obtain ⟨x,m,k⟩ := mem_biUnion.mp i
      exact mem_biUnion.mpr ⟨_,mem_image_of_mem mapB (mem_image_of_mem _ m),mem_image_of_mem mapE k⟩
    rw [eq,all,← s6,← s4]
    unfold edges mapE
    rw [← map_sdiff,powersetCard_map]
    ext E
    simp only [mem_image,mem_erase,mem_map]
    constructor
    · rintro ⟨I,⟨ne,m⟩,rfl⟩
      exact ⟨fun h => ne (inj h),_,m,rfl⟩
    rintro ⟨ne,I,m,rfl⟩
    exact ⟨I,⟨fun h => ne (congrArg mapE h),m⟩,rfl⟩
  obtain ⟨r,m,τ,t6,t4,eq⟩ := classify good all' seven
  refine ⟨r,m,σ.trans τ,by rw [← map_map,s6,t6],by rw [← map_map,s4,t4],?_⟩
  rw [← eq]
  unfold represent P mapB mapE
  simp only [image_image,Function.comp_def,map_map]

end EFL13M33Three.Outside.Rest50
