module
import all Mathlib.Data.List.Sort
public import EFL13.M33Three.QuadNineFieldClique
public import EFL13.M33Three.QuadNineNormal
public import EFL13.M33Three.QuadNineSlotEnum
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13Geometry (Family)
open EFLOuter (mask mask_injective gen)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace NineRows

private theorem step0 {last : List PairState} {l : List Bool} (tail : ∀ t ∈ duo1, Reach last l t) : ∀ r ∈ duo0, Reach last (false :: l) r := by
  intro r h
  simp only [duo0,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact reachNext duo1 [3582863703552528, 3582863703552288, 3582863703552258, 3582863703544608, 3582863703544578, 3582863703543858, 3582863703360288, 3582863703360258, 3582863703359538, 3582863703344178, 3582863699428128, 3582863699428098, 3582863699427378, 3582863699412018, 3582863699104818, 3582863620784928, 3582863620784898, 3582863620784178, 3582863620768818, 3582863620461618, 3582863614563378, 3582862110835488, 3582862110835458, 3582862110834738, 3582862110819378, 3582862110512178, 3582862104613938, 3582861994513458, 3582833925112608, 3582833925112578, 3582833925111858, 3582833925096498, 3582833924789298, 3582833918891058, 3582833808790578, 3582831795524658] (by decide +kernel) tail

private theorem step1 {last : List PairState} {l : List Bool} (tail : ∀ t ∈ duo2, Reach last l t) : ∀ r ∈ duo1, Reach last (false :: l) r := by
  intro r h
  simp only [duo1,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact reachNext duo2 [3582863703552528, 3582863703491088, 3582863703483408, 3582863701525008, 3582863701517328, 3582863701333008, 3582863654339088, 3582863654331408, 3582863654147088, 3582863650214928, 3582862647706128, 3582862647698448, 3582862647514128, 3582862643581968, 3582862564938768, 3582842515046928, 3582842515039248, 3582842514854928, 3582842510922768, 3582842432279568, 3582840922330128] (by decide +kernel) tail

private theorem step2 {last : List PairState} {l : List Bool} (tail : ∀ t ∈ duo3, Reach last l t) : ∀ r ∈ duo2, Reach last (false :: l) r := by
  intro r h
  simp only [duo2,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact reachNext duo3 [3582863703552528, 3582863687823888, 3582863685857808, 3582863184507408, 3582863182541328, 3582863135355408, 3582851104911888, 3582851102945808, 3582851055759888, 3582850049126928] (by decide +kernel) tail

private theorem step3 {last : List PairState} {l : List Bool} (tail : ∀ t ∈ duo4, Reach last l t) : ∀ r ∈ duo3, Reach last (false :: l) r := by
  intro r h
  simp only [duo3,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact reachNext duo4 [3582863703552528, 3582859677020688, 3582859173704208] (by decide +kernel) tail

private theorem step4 {last : List PairState} {l : List Bool} (tail : ∀ t ∈ duo5, Reach last l t) : ∀ r ∈ duo4, Reach last (true :: l) r := by
  intro r h
  simp only [duo4,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact reachNext duo5 [3582863703552528, 3582863703552513, 3582863703548688, 3582863703548673, 3582863701333008, 3582863701332993, 3582863701315668, 3582863701311828, 3582863700349968, 3582863700349953, 3582863700332628, 3582863700328788, 3582862564938768, 3582862564938753, 3582862564921428, 3582862564917588, 3582862558262868, 3582862557279828, 3582862313280528, 3582862313280513, 3582862313263188, 3582862313259348, 3582862306604628, 3582862305621588, 3582863703552528, 3582863703552513, 3582863703543858, 3582863703540018, 3582863699104818, 3582863698121778, 3582861994513458, 3582861742855218] (by decide +kernel) tail

private theorem step5 {last : List PairState} {l : List Bool} (tail : ∀ t ∈ duo6, Reach last l t) : ∀ r ∈ duo5, Reach last (true :: l) r := by
  intro r h
  simp only [duo5,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact reachNext duo6 [3582863703552528, 3582863703552528, 3582863703543858, 3582863702569488, 3582863702560818, 3582863135355408, 3582863135346738, 3582863703552528, 3582863702569488, 3582862883697168, 3582862883688498, 3582863451894288, 3582863450911248, 3582863703552528, 3582863703543858, 3582863703552528, 3582863702569488, 3582863135355408, 3582862883697168] (by decide +kernel) tail
  · exact reachNext duo6 [3582863703552513, 3582863703548673, 3582863701332993, 3582863701315668, 3582863701311828, 3582863700349953, 3582863700332628, 3582863700328788, 3582862564938753, 3582862564921428, 3582862564917588, 3582862558262868, 3582862557279828, 3582862313280513, 3582862313263188, 3582862313259348, 3582862306604628, 3582862305621588] (by decide +kernel) tail

private theorem step6 {last : List PairState} {l : List Bool} (tail : ∀ t ∈ duo7, Reach last l t) : ∀ r ∈ duo6, Reach last (true :: l) r := by
  intro r h
  simp only [duo6,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact reachNext duo7 [3582863703552528, 3582863702569488, 3582863451894288, 3582863450911248, 3582863703552528, 3582863702569488, 3582863135355408, 3582862883697168] (by decide +kernel) tail
  · exact reachNext duo7 [3582863703552528, 3582863703552528, 3582863701332993, 3582863451894288, 3582863449674753, 3582863703552528, 3582863701332993, 3582863703552528, 3582863451894288] (by decide +kernel) tail
  · exact reachNext duo7 [3582863703552528, 3582863700349953, 3582863700328788, 3582862313280513, 3582862313259348, 3582862558262868, 3582863703552528, 3582863703543858, 3582862558262868, 3582861990065748] (by decide +kernel) tail
  · exact reachNext duo7 [3582863703543858, 3582863702560818, 3582863135346738, 3582863703552528, 3582863702569488, 3582862883688498, 3582863451894288, 3582863450911248] (by decide +kernel) tail
  · exact reachNext duo7 [3582863703552528, 3582863700349953, 3582863700328788, 3582863135355408, 3582863135346738, 3582862557279828, 3582862883697168, 3582862883688498, 3582862305621588] (by decide +kernel) tail

def threeOne : List PairState := [([3, 12, 48], [5]), ([3, 12, 48], [65]), ([3, 12, 48], [192])]
def threeTwo : List PairState := [([3, 12, 48], [5, 10]), ([3, 12, 48], [5, 18]), ([3, 12, 48], [5, 66]), ([3, 12, 48], [5, 80]), ([3, 12, 48], [5, 192]), ([3, 12, 48], [65, 130]), ([3, 12, 48], [65, 132]), ([3, 12, 48], [65, 384])]
def threeThree : List PairState := [([3, 12, 48], [5, 10, 80]), ([3, 12, 48], [5, 10, 192]), ([3, 12, 48], [5, 18, 40]), ([3, 12, 48], [5, 18, 72]), ([3, 12, 48], [5, 18, 192]), ([3, 12, 48], [5, 66, 136]), ([3, 12, 48], [5, 66, 144]), ([3, 12, 48], [5, 66, 384]), ([3, 12, 48], [5, 80, 160]), ([3, 12, 48], [5, 80, 384]), ([3, 12, 48], [65, 130, 260]), ([3, 12, 48], [65, 132, 272])]
private theorem extra0 {last : List PairState} {l : List Bool}
    (tail : ∀ t ∈ threeOne, Reach last l t) : ∀ r ∈ duo3, Reach last (true :: l) r := by
  intro r h
  simp only [duo3,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact reachNext threeOne [3582863703552528, 3582863703552513, 3582863703548688, 3582863703548673, 3582863701333008, 3582863701332993, 3582863701315668, 3582863701311828, 3582863700349968, 3582863700349953, 3582863700332628, 3582863700328788, 3582863703552528, 3582863703552513, 3582863703543858, 3582863703540018, 3582863699104818, 3582863698121778, 3582863451894288, 3582863451894273, 3582863451885618, 3582863451881778, 3582863447446578, 3582863446463538, 3582863703552528, 3582855398830608, 3582855398830593, 3582855398821938, 3582855398818098, 3582855394382898, 3582855393399858, 3582859677020688, 3582859173704208] (by decide +kernel) tail

private theorem extra1 {last : List PairState} {l : List Bool}
    (tail : ∀ t ∈ threeTwo, Reach last l t) : ∀ r ∈ threeOne, Reach last (true :: l) r := by
  intro r h
  simp only [threeOne,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact reachNext threeTwo [3582863703552528, 3582863703552528, 3582863703543858, 3582863702569488, 3582863702560818, 3582863703552528, 3582863703543858, 3582863703552528, 3582863702569488, 3582863451894288, 3582863451885618, 3582863451894288, 3582863450911248, 3582863703552528, 3582855398830608, 3582855398821938, 3582855398830608, 3582855397847568, 3582859677020688, 3582859173704208] (by decide +kernel) tail
  · exact reachNext threeTwo [3582863703552513, 3582863703548673, 3582863701332993, 3582863701315668, 3582863701311828, 3582863700349953, 3582863700332628, 3582863700328788, 3582863703552528, 3582863703552528, 3582863703548688, 3582863701333008, 3582863700349968, 3582859677020688, 3582859677020688, 3582859677016848, 3582859674801168, 3582859673818128, 3582863703552528] (by decide +kernel) tail
  · exact reachNext threeTwo [3582863703552528, 3582863703552513, 3582863703548688, 3582863703548673, 3582863701333008, 3582863701332993, 3582863701315668, 3582863701311828, 3582863700349968, 3582863700349953, 3582863700332628, 3582863700328788, 3582855398830608, 3582855398830593, 3582855398821938, 3582855398818098, 3582855394382898, 3582855393399858] (by decide +kernel) tail

private theorem extra2 {last : List PairState} {l : List Bool}
    (tail : ∀ t ∈ threeThree, Reach last l t) : ∀ r ∈ threeTwo, Reach last (true :: l) r := by
  intro r h
  simp only [threeTwo,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact reachNext threeThree [3582863703552528, 3582863702569488, 3582863451894288, 3582863450911248, 3582863703552528, 3582855398830608, 3582855397847568, 3582859677020688, 3582859173704208] (by decide +kernel) tail
  · exact reachNext threeThree [3582863703552528, 3582863703552528, 3582863701332993, 3582863451894288, 3582863449674753, 3582863703552528, 3582855398830608, 3582855396611073, 3582859677020688, 3582859173704208] (by decide +kernel) tail
  · exact reachNext threeThree [3582863703543858, 3582863702560818, 3582863703552528, 3582863703552528, 3582863702569488, 3582859677020688, 3582859677020688, 3582859676037648, 3582863703552528] (by decide +kernel) tail
  · exact reachNext threeThree [3582863703552528, 3582863700349953, 3582863700328788, 3582863451894288, 3582863451885618, 3582863703552528, 3582855398830608, 3582855398821938, 3582859677020688, 3582863703552528] (by decide +kernel) tail
  · exact reachNext threeThree [3582863703552528, 3582863703552528, 3582863703543858, 3582863702569488, 3582863702560818, 3582855398830608, 3582855398821938, 3582855398830608, 3582855397847568] (by decide +kernel) tail
  · exact reachNext threeThree [3582863701315668, 3582863701311828, 3582863700332628, 3582863700328788, 3582863703552528, 3582863703548688, 3582863701333008, 3582863700349968] (by decide +kernel) tail
  · exact reachNext threeThree [3582863703548673, 3582863701332993, 3582863449653588, 3582863700349953, 3582863448670548, 3582859677020688, 3582859173695538, 3582863703552528, 3582863702569488] (by decide +kernel) tail
  · exact reachNext threeThree [3582863703552513, 3582863703548673, 3582863701332993, 3582863701315668, 3582863701311828, 3582863700349953, 3582863700332628, 3582863700328788] (by decide +kernel) tail

def bases (a b : ℕ) : List PairState :=
  if a = 4 then (if b = 3 then duo7 else duo6)
  else (if b = 3 then threeThree else threeTwo)

private theorem reach {a b : ℕ} (ok : (a = 4 ∨ a = 3) ∧ (b = 3 ∨ b = 2)) :
    Reach (bases a b) (List.replicate a false ++ List.replicate b true) ([],[]) := by
  rcases ok with ⟨rfl|rfl,rfl|rfl⟩
  · exact step0 (step1 (step2 (step3 (step4 (step5 (step6 (fun _ h => reachEnd h))))))) _ (by decide +kernel)
  · exact step0 (step1 (step2 (step3 (step4 (step5 (fun _ h => reachEnd h)))))) _ (by decide +kernel)
  · exact step0 (step1 (step2 (extra0 (extra1 (extra2 (fun _ h => reachEnd h)))))) _ (by decide +kernel)
  · exact step0 (step1 (step2 (extra0 (extra1 (fun _ h => reachEnd h))))) _ (by decide +kernel)

theorem pair {Y : Line} {A B : Family} {a b : ℕ} (size : Y.card = 9)
    (left : Row Y A) (right : Row Y B) (sa : A.card = a) (sb : B.card = b)
    (off : Disjoint A B) (ok : (a = 4 ∨ a = 3) ∧ (b = 3 ∨ b = 2)) :
    ∃ t ∈ bases a b, ∃ σ : Point ↪ Point,
      Y.map σ = firstNine ∧ reprOf A σ t.1 ∧ reprOf B σ t.2 := by
  obtain ⟨τ,h⟩ := labelNine size
  let R : Duo := fun i => if i then B else A
  have rows : ∀ i, Row Y (R i) := by intro i;cases i;exact left;exact right
  have count : ∀ i, (∅ : Family).card +
      (List.replicate a false ++ List.replicate b true).count i = (R i).card := by
    intro i
    cases i <;> simp [R,List.count_append,List.count_replicate,sa,sb]
  have start : matchRep Y (fun _ => ∅) τ ([],[]) := by
    refine ⟨h,?_⟩
    intro i
    cases i <;> simp [reprOf,view]
  obtain ⟨t,mt,σ,k,r⟩ := reach ok Y R (fun _ => ∅) τ rows off (fun _ => empty_subset _) count start
  exact ⟨t,mt,σ,mask_injective (k.trans firstMask.symm),r false,r true⟩

private theorem appendRepr {A B : Family} {σ : Point ↪ Point} {r s : Rep}
    (a : reprOf A σ r) (b : reprOf B σ s) : reprOf (A ∪ B) σ (r ++ s) := by
  unfold reprOf at *
  rw [image_union,a,b,List.toFinset_append]

private theorem genFree {used : List ℕ} {e : Line} (sub : e ⊆ firstNine) (two : e.card = 2)
    (avoid : ∀ m ∈ used, ∃ f : Line, mask f = m ∧ f.card = 2 ∧ e ≠ f) :
    mask e ∈ gen used 9 2 511 := by
  have avail (x) (hx : x ∈ e.map Fin.valEmbedding) : (511 : ℕ).testBit x = true := by
    rw [← firstMask,EFLOuter.testBit_mask]
    exact map_subset_map.mpr sub hx
  have lim : ∀ i : Fin 13, (511 : ℕ).testBit i.val = true → i.val < 9 := by decide +kernel
  have found := EFLOuter.gen_complete used 9 2 511 (e.map Fin.valEmbedding) (by decide)
    (by
      intro x hx
      obtain ⟨z,hz,rfl⟩ := mem_map.mp hx
      exact lim z (avail _ (mem_map_of_mem _ hz)))
    (by rw [card_map,two]) avail (by
      intro x hx y hy ne
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hy
      apply Bool.eq_false_iff.mpr
      intro hit
      obtain ⟨m,hm,mi,mj⟩ := (EFLOuter.testBit_adj used _ _).mp hit
      obtain ⟨f,rfl,ft,diff⟩ := avoid m hm
      have count : ({i,j} : Line).card = 2 := card_pair (fun eq => ne (by rw [eq]))
      have same : ({i,j} : Line) = e := eq_of_subset_of_card_le
        (insert_subset hi (singleton_subset_iff.mpr hj)) (by rw [count,two])
      apply diff
      rw [← same]
      exact eq_of_subset_of_card_le
        (insert_subset ((EFLOuter.bit_mask _ i).mp mi)
          (singleton_subset_iff.mpr ((EFLOuter.bit_mask _ j).mp mj))) (by rw [count,ft]))
  simpa [mask,sum_map] using found

theorem nextRow {Y : Line} {A D : Family} {k : ℕ} {σ : Point ↪ Point} {used : Rep}
    (lab : Y.map σ = firstNine) (row : Row Y A) (size : A.card = k)
    (usedRep : reprOf D σ used) (allTwo : ∀ e ∈ D, e.card = 2) (off : Disjoint A D) :
    ∃ r ∈ EFLSlots.matches k (gen used 9 2 511), reprOf A σ r := by
  have moved := row.sendTo σ
  have existsMask (e) (he : e ∈ send σ A) : mask e ∈ gen used 9 2 511 := by
    refine genFree (lab ▸ moved.inside e he) (moved.size e he) ?_
    intro m hm
    have mem := List.mem_toFinset.mpr hm
    rw [← usedRep] at mem
    obtain ⟨f,hf,rfl⟩ := mem_image.mp mem
    exact ⟨f.map σ,rfl,by rw [card_map,allTwo f hf],
      fun eq => disjoint_left.mp (send_apart σ off) he
        (eq.symm ▸ (mem_image_of_mem (fun g => g.map σ) hf : f.map σ ∈ send σ D))⟩
  obtain ⟨r,m,cover⟩ := EFLSlots.matchesCover ((send_size σ A).trans size) existsMask moved.apart
  refine ⟨r,m,?_⟩
  have eq : (send σ A).image mask = r.toFinset := by
    ext x
    rw [mem_image,List.mem_toFinset,cover]
  rw [send,image_image] at eq
  exact eq

end NineRows

theorem Order4.normalNineRows {F : Family} {L : Line} {a b c d : ℕ}
    (T : Order4 F L) (S : Quad F L) (form : T.form = (a,b,c,d))
    (ok : (a = 4 ∨ a = 3) ∧ (b = 3 ∨ b = 2)) :
    ∃ t ∈ NineRows.bases a b, ∃ σ : Point ↪ Point, (outside L).map σ = firstNine ∧
      reprOf (T.R 0) σ t.1 ∧ reprOf (T.R 1) σ t.2 ∧
      ∃ r ∈ EFLSlots.matches c (gen (t.1 ++ t.2) 9 2 511), reprOf (T.R 2) σ r ∧
      ∃ s ∈ EFLSlots.matches d (gen (t.1 ++ t.2 ++ r) 9 2 511), reprOf (T.R 3) σ s := by
  simp only [Order4.form,Prod.mk.injEq] at form
  obtain ⟨t,mt,σ,lab,p,q⟩ := NineRows.pair S.nine (T.edge S 0) (T.edge S 1)
    form.1 form.2.1 (T.apart S (by decide)) ok
  have two (e) (he : e ∈ T.R 0 ∪ T.R 1) : e.card = 2 :=
    (mem_union.mp he).elim ((T.edge S 0).size e) ((T.edge S 1).size e)
  have both := NineRows.appendRepr p q
  obtain ⟨r,mr,rr⟩ := NineRows.nextRow lab (T.edge S 2) form.2.2.1 both two
    (disjoint_union_right.mpr ⟨T.apart S (by decide),T.apart S (by decide)⟩)
  refine ⟨t,mt,σ,lab,p,q,r,mr,rr,NineRows.nextRow lab (T.edge S 3) form.2.2.2
    (NineRows.appendRepr both rr) (fun e he => (mem_union.mp he).elim (two e) ((T.edge S 2).size e)) ?_⟩
  exact disjoint_union_right.mpr ⟨disjoint_union_right.mpr
    ⟨T.apart S (by decide),T.apart S (by decide)⟩,T.apart S (by decide)⟩

end EFL13M33Three.QuadNine
