module
public import EFL13.M33Three.QuadWeightedCentre
public import EFL13.M33Three.Quad99Geometry
@[expose] public section

namespace EFL13M33Three.Outside
open EFL13Geometry ClaudeM36 StarIso Finset

private theorem zeros (O A B T : Line) (p : Fin 13) (o : O = (A ∪ B)ᶜ)
    (hp : p ∈ O) (ht : p ∈ T) :
    (typ (colOf A B p) (T.erase p)).count 0 + 1 = (O ∩ T).card := by
  have eq : (T.erase p).filter (fun x => colOf A B p x = 0) = (O ∩ T).erase p := by
    ext x
    simp only [mem_filter,mem_erase,mem_inter,o,mem_compl,mem_union]
    by_cases h : x = p <;> by_cases a : x ∈ A <;> by_cases b : x ∈ B <;>
      simp [h,a,b,colOf]
  have pc := (card_erase_add_one (mem_inter.mpr ⟨hp,ht⟩))
  rw [← eq] at pc
  rw [typ,Multiset.count_map,← Finset.filter_val,Finset.card_val]
  convert pc using 3
  ext x
  simp only [mem_filter]
  tauto

private theorem hits_eq_type {Q : Family} {A B O : Line} (p : Fin 13) (o : O = (A ∪ B)ᶜ)
    (hp : p ∈ O) (j : Nat) (key : Multiset (Fin 5))
    (unique : ∀ t ∈ (starOf Q p).val.map (typ (colOf A B p)), t.count 0 + 1 = j ↔ t = key) :
    hits (layer Q O j) p = ((starOf Q p).val.map (typ (colOf A B p))).count key := by
  rw [← count_typ]
  let S := (layer Q O j).filter (p ∈ ·)
  have eq : S.image (fun T => T.erase p) = (starOf Q p).filter (fun e => typ (colOf A B p) e = key) := by
    ext e
    constructor
    · intro he
      obtain ⟨T,ht,rfl⟩ := mem_image.mp he
      obtain ⟨hj,hpT⟩ := mem_filter.mp ht
      obtain ⟨htri,hj⟩ := mem_filter.mp hj
      have he : T.erase p ∈ starOf Q p := mem_image.mpr ⟨T,mem_filter.mpr ⟨htri,hpT⟩,rfl⟩
      exact mem_filter.mpr ⟨he,(unique _ (Multiset.mem_map.mpr ⟨_,he,rfl⟩)).mp
        ((zeros O A B T p o hp hpT).trans hj)⟩
    · intro he
      obtain ⟨he,hkey⟩ := mem_filter.mp he
      obtain ⟨T,hT,rfl⟩ := mem_image.mp he
      obtain ⟨htri,hpT⟩ := mem_filter.mp hT
      have hj := (unique _ (Multiset.mem_map.mpr ⟨_,he,rfl⟩)).mpr hkey
      rw [zeros O A B T p o hp hpT] at hj
      exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_filter.mpr ⟨htri,hj⟩,hpT⟩,rfl⟩
  rw [← eq,card_image_of_injOn]
  · rfl
  intro T ht V hv he
  change T.erase p = V.erase p at he
  rw [← insert_erase (mem_filter.mp ht).2,← insert_erase (mem_filter.mp hv).2,he]

theorem layer_types {Q : Family} (lin : EFL13Geometry.Linear Q) {A B : Line}
    (ha : A ∈ Q) (hb : B ∈ Q) (a : A.card = 4) (b : B.card = 4)
    (p : Fin 13) (hp : p ∈ (A ∪ B)ᶜ) :
    let s := counts (colOf A B p) (starOf Q p)
    hits (layer Q (A ∪ B)ᶜ 3) p = s.oo ∧ hits (layer Q (A ∪ B)ᶜ 1) p = s.ab := by
  constructor
  · apply hits_eq_type p rfl hp 3 t00
    intro t ht
    rcases five_types lin ha hb a b t ht with h | h | h | h | h <;> rw [h] <;> decide
  · apply hits_eq_type p rfl hp 1 t12
    intro t ht
    rcases five_types lin ha hb a b t ht with h | h | h | h | h <;> rw [h] <;> decide

end EFL13M33Three.Outside
