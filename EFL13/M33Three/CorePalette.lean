module
public import EFL13.M33Three.CoreGrid
@[expose] public section
namespace EFL13M33Three.Outside.Regular
open EFL13Geometry EFL13Completion Finset
variable {S K R : Family} {A B L : Line} {c : Line → Fin 6}

structure Block (S K : Family) : Prop where
  low : ∀ X ∈ K, LowLine S X
  clique : ∀ X ∈ K, ∀ Y ∈ K, X ≠ Y → Y ∈ touch S X

theorem Block.extend (b : Block S K) (a : A ∈ K) (ok : Paint (S \ K) c)
    (sub : R ⊆ S.erase A) :
    ∃ d, Paint R d ∧ ∀ X ∈ S \ K, d X = c X := by
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    by_cases non : ∃ T ∈ R, T ∈ K
    · obtain ⟨T,rt,kt⟩ := non
      obtain ⟨d,w,agree⟩ := ih _ (erase_ssubset rt) ((erase_subset _ _).trans sub)
      have ta := (mem_erase.mp (sub rt)).1
      have at' := b.clique T kt A a ta
      have inc : touch R T ⊆ (touch S T).erase A := by
        intro X hx
        exact mem_erase.mpr ⟨(mem_erase.mp (sub (adjacent_data hx).2)).1,
          touch_mono (sub.trans (erase_subset _ _)) _ hx⟩
      have le := card_le_card inc
      rw [card_erase_of_mem at',(b.low T kt).2] at le
      obtain ⟨z,_,miss⟩ := exists_mem_notMem_of_card_lt_card
        (show ((touch R T).image d).card < (univ : Finset (Fin 6)).card by
          rw [card_univ,Fintype.card_fin]; exact card_image_le.trans_lt (by omega))
      refine ⟨_,put_back w z miss,fun X hx => ?_⟩
      have ne : X ≠ T := fun e => (mem_sdiff.mp hx).2 (e.symm ▸ kt)
      simp [changeAt,ne,agree X hx]
    exact ⟨c,paint_sub (fun X rx => mem_sdiff.mpr ⟨(mem_erase.mp (sub rx)).2,
      fun k => non ⟨X,rx,k⟩⟩) ok,fun _ _ => rfl⟩

def extNbr (S K : Family) (A : Line) := touch S A \ K

theorem Critical.palette (crit : Critical S) (b : Block S K) (ok : Paint (S \ K) c)
    (a : A ∈ K) (kb : B ∈ K) (al : L ∈ extNbr S K A) :
    c L ∈ (extNbr S K B).image c := by
  by_cases eq : A = B
  · subst B; exact mem_image_of_mem _ al
  obtain ⟨d,w,agree⟩ := b.extend a ok (Subset.rfl : S.erase A ⊆ S.erase A)
  obtain ⟨sa,deg⟩ := b.low A a
  obtain ⟨sb,deg'⟩ := b.low B kb
  obtain ⟨hit,out⟩ := mem_sdiff.mp al
  have lab := adjacent_data hit
  have lb : L ≠ B := fun e => out (e.symm ▸ kb)
  have old := agree L (mem_sdiff.mpr ⟨lab.2,out⟩)
  have bad (e : Line → Fin 6) (paint : Paint (S.erase A) e) (same : e L = e B) : False := by
    obtain ⟨_,good⟩ := duplicate paint deg.le hit (b.clique A a B kb eq) lb same
    exact crit.1 ⟨_,good⟩
  have seen : d L ∈ (touch (S.erase A) B).image d := by
    by_contra miss
    apply bad _ (put_back (A:=B) (paint_sub (erase_subset _ _) w) _ miss)
    simp [changeAt,lb]
  obtain ⟨X,hx,xl⟩ := mem_image.mp seen
  have xs := (adjacent_data hx).2
  obtain ⟨xa,sx⟩ := mem_erase.mp xs
  have xout : X ∉ K := by
    intro kx
    have ne : L ≠ X := fun e => out (e.symm ▸ kx)
    obtain ⟨_,good⟩ := duplicate w deg.le hit (b.clique A a X kx xa.symm) ne xl.symm
    exact crit.1 ⟨_,good⟩
  exact mem_image.mpr ⟨X,mem_sdiff.mpr ⟨touch_mono (erase_subset _ _) B hx,xout⟩,
    (agree X (mem_sdiff.mpr ⟨sx,xout⟩)).symm.trans (xl.trans old)⟩

theorem Critical.palette_unique (crit : Critical S) (b : Block S K) (ok : Paint (S \ K) c)
    (a : A ∈ K) : Set.InjOn c ↑(extNbr S K A) := by
  obtain ⟨d,w,agree⟩ := b.extend a ok (Subset.rfl : S.erase A ⊆ S.erase A)
  intro X hx Y hy same
  obtain ⟨ax,nx⟩ := mem_sdiff.mp (show X ∈ touch S A \ K from hx)
  obtain ⟨ay',ny⟩ := mem_sdiff.mp (show Y ∈ touch S A \ K from hy)
  by_contra ne
  have dx := agree X (mem_sdiff.mpr ⟨(adjacent_data ax).2,nx⟩)
  have dy := agree Y (mem_sdiff.mpr ⟨(adjacent_data ay').2,ny⟩)
  obtain ⟨_,good⟩ := duplicate w (b.low A a).2.le ax ay' ne (dx.trans (same.trans dy.symm))
  exact crit.1 ⟨_,good⟩

def Fixed (R : Family) (L : Line) :=
  ∀ c, Paint R c → ∀ z, z ≠ c L → z ∈ (touch R L).image c

theorem Critical.fix (crit : Critical S) (b : Block S K)
    (a : A ∈ K) (kb : B ∈ K) (al : L ∈ extNbr S K A) (miss : L ∉ extNbr S K B) :
    Fixed (S \ K) L := by
  intro col ok z ne
  by_contra fresh
  have ok' := put_back (A:=L) (paint_sub (erase_subset _ _) ok) z fresh
  obtain ⟨X,bx,e⟩ := mem_image.mp (crit.palette b ok a kb al)
  have xl : X ≠ L := fun e => miss (e ▸ bx)
  obtain ⟨Y,ay',f⟩ := mem_image.mp (crit.palette b ok' kb a bx)
  have yl : Y ≠ L := by
    intro h
    subst Y
    simp [changeAt,xl,e,ne] at f
  apply yl
  exact crit.palette_unique b ok a ay' al (by simpa [changeAt,xl,yl,e] using f)

end EFL13M33Three.Outside.Regular
