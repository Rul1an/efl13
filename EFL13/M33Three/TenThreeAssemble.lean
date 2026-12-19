module
public import EFL13.M33Three.TenTriplePalette.Core

@[expose] public section
namespace EFL13M33Three.TenSlots
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Three.Outside
open EFL13M33Three.NineMatch EFL13M33Stars TenTriplePalette Finset

abbrev Align := ∀ {p q : Pairing}, p ∈ pairings xsA → q ∈ pairings xsB →
    ∃ a b : Bool, ∃ τ : Equiv.Perm (Fin 13), τ 2=2 ∧ thirdZone.map τ.toEmbedding=thirdZone ∧
    permFamily τ (decoded (fanMasks 0 p ++ fanMasks 1 q)) =
      decoded (fanMasks 0 (firstA a) ++ fanMasks 1 (firstB b))

abbrev Paint := ∀ a b : Bool, ∀ r ∈ pairings xsC,
    EFLCritical.Colorable (decoded (MaskCompletion.filled (whole (firstA a) (firstB b) r))) 13

theorem physical_colour (align : Align) (paint : Paint) {Q : Family}
    (lin : Linear Q) (t : count Q 3 = 10) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cap : ∀ L ∈ Q, L.card ≤ 3) (apart : ¬ Linked Q 2) (three : (highPoints Q 2).card=3) :
    Colorable Q := by
  obtain ⟨p,hp,q,hq,σ,K,c,sc,cov,fixed,support⟩ := three_frame lin t apart three
  obtain ⟨a,b,τ,cent,zone,aligned⟩ := align hp hq
  let ρ := σ.trans τ
  have third : (fanSupport Q c).map (coord ρ) = xsC.toFinset := by
    change (fanSupport Q c).map ((σ.toEmbedding.trans τ.toEmbedding).trans Fin.valEmbedding) = _
    rw [← map_map,← map_map,support,zone]
    decide +kernel
  obtain ⟨r,hr,last⟩ := fan_word lin c ρ xsC (by decide) third
  have ctr : ρ c = 2 := by change τ (σ c) = 2; rw [sc,cent]
  rw [ctr] at last
  have twice : permFamily ρ K = permFamily τ (permFamily σ K) := by
    simp only [permFamily,image_image]
    apply image_congr
    intro L _
    change L.map (σ.toEmbedding.trans τ.toEmbedding) = (L.map σ.toEmbedding).map τ.toEmbedding
    rw [map_map]
  have norm : permFamily ρ (tri Q) = decoded (whole (firstA a) (firstB b) r) := by
    rw [cov,show permFamily ρ (K ∪ fan Q c)=permFamily ρ K ∪ permFamily ρ (fan Q c) from image_union _ _,
      twice,fixed,aligned,last,whole]
    exact (append_decode _ _).symm
  obtain ⟨w,bound,proper⟩ := MaskCompletion.transfer ρ _ lin sz
    (show tri Q ⊆ Q from filter_subset _ _)
    (fun L l big => mem_filter.mpr ⟨l,Nat.le_antisymm (cap L l) big⟩) norm (paint a b r hr)
  exact ⟨fun L => ⟨w L.val,bound _ L.property⟩,fun L M diff ⟨x,xl,xm⟩ eq =>
    proper _ L.property _ M.property (fun e => diff (Subtype.ext e)) ⟨x,mem_inter.mpr ⟨xl,xm⟩⟩
      (congrArg Fin.val eq)⟩
end EFL13M33Three.TenSlots
