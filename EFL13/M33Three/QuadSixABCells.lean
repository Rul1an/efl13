module
public import EFL13.M33Three.QuadSixABSplit
@[expose] public section

namespace EFL13M33Three.Outside
open EFL13Geometry Finset

/-- Under the exceptional branch of the degree split, the six outside points embed
in the real three-by-three grid, and the graph of this embedding is exactly the triples. -/
theorem six_ab_cells {Q : Family} (lin : Linear Q) {A B : Line}
    (ha : A ∈ Q) (hb : B ∈ Q) (a : A.card = 4) (b : B.card = 4)
    (layerEq : tri Q = layer Q (A ∪ B)ᶜ 1)
    (degreeOne : ∀ p ∈ (A ∪ B)ᶜ, degree Q p = 1) :
    ∃ f : ↥((A ∪ B)ᶜ) ↪ (↥(A \ B) × ↥(B \ A)), ∀ T : Line,
      T ∈ tri Q ↔ ∃ p, T = {(f p).1.val, (f p).2.val, p.val} := by
  classical
  let O := (A ∪ B)ᶜ
  have dataAt (p : ↥O) :
      ∃ (x : ↥(A \ B)) (y : ↥(B \ A)), {x.val,y.val,p.val} ∈ tri Q := by
    obtain ⟨T,eq⟩ := card_eq_one.mp (degreeOne p p.property)
    have mem : T ∈ (tri Q).filter (p.val ∈ ·) := eq ▸ mem_singleton_self _
    obtain ⟨ht,hp⟩ := mem_filter.mp mem
    have third := (mem_filter.mp ht).2
    have one := (mem_filter.mp (layerEq ▸ ht : T ∈ layer Q O 1)).2
    change (O ∩ T).card = 1 at one
    have inO : p.val ∈ O ∩ T := mem_inter.mpr ⟨p.property,hp⟩
    have only : O ∩ T = {p.val} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr inO) (by rw [card_singleton]; exact one.le)).symm
    have bound (H : Line) (hq : H ∈ Q) (four : H.card = 4) : (H ∩ T).card ≤ 1 :=
      lin H hq T (mem_filter.mp ht).1 (fun eq => by rw [eq,third] at four; contradiction)
    have side (H : Line) (hq : H ∈ Q) (four : H.card = 4) : ∃ v ∈ T.erase p.val, v ∉ H := by
      by_contra! h
      have inc : T.erase p.val ⊆ H ∩ T := fun v hv => mem_inter.mpr ⟨h v hv,mem_of_mem_erase hv⟩
      have le := (card_le_card inc).trans (bound H hq four)
      rw [card_erase_of_mem hp,third] at le
      omega
    have inside {v} (hv : v ∈ T.erase p.val) : v ∈ A ∪ B := by
      by_contra outside
      have inBoth : v ∈ O ∩ T := mem_inter.mpr ⟨mem_compl.mpr outside,mem_of_mem_erase hv⟩
      rw [only,mem_singleton] at inBoth
      exact (mem_erase.mp hv).1 inBoth
    obtain ⟨x,hx,nxb⟩ := side B hb b
    obtain ⟨y,hy,nya⟩ := side A ha a
    have xa := (mem_union.mp (inside hx)).resolve_right nxb
    have yb := (mem_union.mp (inside hy)).resolve_left nya
    have diff : x ≠ y := fun eq => nya (eq ▸ xa)
    have incl : {x,y,p.val} ⊆ T := insert_subset (mem_of_mem_erase hx)
      (insert_subset (mem_of_mem_erase hy) (singleton_subset_iff.mpr hp))
    have full : ({x,y,p.val} : Line) = T := eq_of_subset_of_card_le incl (by
      simp [third,diff,(mem_erase.mp hx).1,(mem_erase.mp hy).1])
    exact ⟨⟨x,mem_sdiff.mpr ⟨xa,nxb⟩⟩,⟨y,mem_sdiff.mpr ⟨yb,nya⟩⟩,full ▸ ht⟩
  choose x y member using dataAt
  let T (p : ↥O) : Line := {(x p).val,(y p).val,p.val}
  have recover (p q : ↥O) (eq : T p = T q) : p = q := by
    have mem : p.val ∈ T q := eq ▸ (by simp [T] : p.val ∈ T p)
    have pa : p.val ∉ A := fun h => (mem_compl.mp p.property) (mem_union_left _ h)
    have pb : p.val ∉ B := fun h => (mem_compl.mp p.property) (mem_union_right _ h)
    simp only [T, mem_insert,mem_singleton] at mem
    rcases mem with e | e | e
    · exact False.elim (pa (e ▸ (mem_sdiff.mp (x q).property).1))
    · exact False.elim (pb (e ▸ (mem_sdiff.mp (y q).property).1))
    · exact Subtype.ext e
  let f (p : ↥O) := (x p,y p)
  have inj : Function.Injective f := by
    intro p q eq
    have xx : x p = x q := congrArg Prod.fst eq
    have yy : y p = y q := congrArg Prod.snd eq
    apply recover
    by_contra different
    have bound := lin _ (mem_filter.mp (member p)).1 _ (mem_filter.mp (member q)).1 different
    have sub : {(x p).val,(y p).val} ⊆ T p ∩ T q := by
      refine insert_subset ?_ (singleton_subset_iff.mpr ?_)
      · exact mem_inter.mpr ⟨by simp [T], by simp [T,xx]⟩
      · exact mem_inter.mpr ⟨by simp [T], by simp [T,yy]⟩
    have diff : (x p).val ≠ (y p).val := fun e => (mem_sdiff.mp (x p).property).2 (e ▸ (mem_sdiff.mp (y p).property).1)
    have le := (card_le_card sub).trans bound
    simp [diff] at le
  refine ⟨⟨f,inj⟩,?_⟩
  intro L
  constructor
  · intro hL
    have one := (mem_filter.mp (layerEq ▸ hL : L ∈ layer Q O 1)).2
    change (O ∩ L).card = 1 at one
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (O ∩ L).card by omega)
    let p : ↥O := ⟨v,(mem_inter.mp hv).1⟩
    obtain ⟨K,eq⟩ := card_eq_one.mp (degreeOne p p.property)
    have ml : L ∈ (tri Q).filter (p.val ∈ ·) := mem_filter.mpr ⟨hL,(mem_inter.mp hv).2⟩
    have mt : T p ∈ (tri Q).filter (p.val ∈ ·) := mem_filter.mpr ⟨member p,by simp [T]⟩
    rw [eq,mem_singleton] at ml mt
    exact ⟨p,ml.trans mt.symm⟩
  · rintro ⟨p,rfl⟩
    exact member p

end EFL13M33Three.Outside
