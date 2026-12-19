module
public import EFL13.Rainbow8.Assemble
@[expose] public section
namespace EFLRainbow8
open Finset EFLOuter8 EFL13Completion
theorem two_per_anchor (k : Nat → Fin 6)
    (legal : ∀ m ∈ edges, ∀ n ∈ edges, m ≠ n → k m ≠ 0 → k m = k n → m &&& n = 0)
    (heavy : ∀ i, 2 ≤ (assigned k i).card) : Colorable (keyFamily edges k) := by
  classical
  have good (i) (a) (ha : a ∈ assigned k i) (b) (hb : b ∈ assigned k i) : compatible a b = true := by
    obtain ⟨aa,ka⟩ := mem_filter.mp ha
    obtain ⟨bb,kb⟩ := mem_filter.mp hb
    by_cases eq : a=b
    · simp [eq,compatible]
    · have hzero : k a ≠ 0 := ka ▸ (by decide +kernel : ∀ j, digit j ≠ 0) i
      simp [compatible,incident,legal a (List.mem_toFinset.mp aa) b (List.mem_toFinset.mp bb) eq hzero (ka.trans kb.symm)]
  obtain ⟨f,proper,rain⟩ := five (assigned k) (fun _ _ h => List.mem_toFinset.mp (mem_filter.mp h).1) good
  choose miss absent using miss_exists f
  obtain ⟨choice,free,inj⟩ := repair_points k f proper (uncovered k) (fewer_than_four k heavy) miss (fun x _ => absent x)
  obtain ⟨b,_,bip⟩ := BKW.list_edge_colouring (rest k choice) (fun _ => (univ : Finset (Fin 4)))
    (by simpa using fun e (_ : e ∈ rest k choice) => residual_degree k choice legal heavy e)
  let c (e : Fin 5 × Fin 8) := if repair k choice e then encodeShade (miss e.2) else band (b e)
  have noBase (e) : c e ≠ 12 := by
    unfold c
    split
    · exact (by decide +kernel : ∀ s, encodeShade s ≠ 12) _
    · exact (by decide +kernel : ∀ j, band j ≠ 12) _
  have bands : ∀ s j, encodeShade s ≠ band j := by decide +kernel
  have emb : Function.Injective encodeShade := by decide +kernel
  have embB : Function.Injective band := by decide +kernel
  apply mix k f c (core_ok k f proper rain) (fun e _ => noBase e)
  · intro e _ m hm
    rintro ⟨z,zm,zx⟩
    by_cases rep : repair k choice e
    · simp only [c,ite_eq_left rep]
      apply emb.ne
      intro same
      have coloured : m ∈ classEdges f (miss e.2) := mem_filter.mpr ⟨List.mem_toFinset.mpr hm,same⟩
      rcases mem_insert.mp zx with ea | eb
      · have key : k m = digit e.1 := Fin.ext ((hit_anchor ..).mp (ea ▸ zm))
        exact free _ rep.1 (mem_filter.mpr ⟨mem_univ _,mem_image.mpr ⟨m,coloured,key.trans (congrArg digit rep.2.symm)⟩⟩)
      · have atx : e.2 ∈ vertices m := mem_filter.mpr ⟨mem_univ _,(hit_ext ..).mp ((mem_singleton.mp eb) ▸ zm)⟩
        exact (mem_sdiff.mp (absent e.2)).2 (mem_biUnion.mpr ⟨m,coloured,atx⟩)
    · simpa only [c,ite_eq_right rep] using bands (f m) (b e)
  · intro e he d hd ne touch
    by_cases x : repair k choice e <;> by_cases y : repair k choice d
    · simp only [c,ite_eq_left x,ite_eq_left y]
      apply emb.ne
      intro h
      have eq : e.2=d.2 := touch.elim (fun a => inj e.2 x.1 d.2 y.1 h (x.2.trans (a.trans y.2.symm))) id
      exact ne (Prod.ext (x.2.symm.trans ((congrArg choice eq).trans y.2)) eq)
    · simpa only [c,ite_eq_left x,ite_eq_right y] using bands (miss e.2) (b d)
    · simpa only [c,ite_eq_right x,ite_eq_left y] using (bands (miss d.2) (b e)).symm
    · simp only [c,ite_eq_right x,ite_eq_right y]
      exact embB.ne (bip e (mem_filter.mpr ⟨he,x⟩) d (mem_filter.mpr ⟨hd,y⟩) ne touch)
end EFLRainbow8
