module
public import EFL13.M33Three.CoreFull
@[expose] public section
namespace EFL13M33Three.Outside.Regular
open EFL13Geometry EFL13Completion Finset
variable {S : Family} {A B C D : Line} {c : Line → Fin 6}

def changeAt (c : Line → Fin 6) (A : Line) (z : Fin 6) := fun L => if L = A then z else c L

theorem put_back (ok : Paint (S.erase A) c) (z : Fin 6) (fresh : z ∉ (touch S A).image c) :
    Paint S (changeAt c A z) := by
  have free (X) (sx : X ∈ S) (xa : X ≠ A) (hit : (A ∩ X).Nonempty) : z ≠ c X :=
    fun e => fresh (mem_image.mpr ⟨X,mem_filter.mpr ⟨mem_erase.mpr ⟨xa,sx⟩,hit⟩,e.symm⟩)
  intro X sx Y sy xy hit
  by_cases a : X = A
  · subst X
    simpa [changeAt,xy.symm] using free Y sy xy.symm hit
  by_cases b : Y = A
  · subst Y
    rw [inter_comm] at hit
    simpa [changeAt,xy] using (free X sx xy hit).symm
  simpa [changeAt,a,b] using ok X (mem_erase.mpr ⟨a,sx⟩) Y (mem_erase.mpr ⟨b,sy⟩) xy hit

theorem paint_sub {R : Family} (sub : R ⊆ S) (ok : Paint S c) : Paint R c :=
  fun _ ha _ hb => ok _ (sub ha) _ (sub hb)

theorem duplicate (ok : Paint (S.erase A) c) (small : (touch S A).card ≤ 6)
    (b : B ∈ touch S A) (d : D ∈ touch S A) (bd : B ≠ D) (same : c B = c D) :
    ∃ z, Paint S (changeAt c A z) := by
  have lt : ((touch S A).image c).card < (touch S A).card := by
    by_contra! h
    exact bd (card_image_iff.mp (Nat.le_antisymm card_image_le h) b d same)
  obtain ⟨z,_,fresh⟩ := exists_mem_notMem_of_card_lt_card
    (show ((touch S A).image c).card < (univ : Finset (Fin 6)).card by
      rw [card_univ,Fintype.card_fin]; omega)
  exact ⟨z,put_back ok z fresh⟩

theorem adjacent_sym (sa : A ∈ S) (b : B ∈ touch S A) : A ∈ touch S B := by
  obtain ⟨ba,h⟩ := mem_filter.mp b
  exact mem_filter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp ba).1.symm,sa⟩,by rwa [inter_comm]⟩

theorem adjacent_data (b : B ∈ touch S A) : B ≠ A ∧ B ∈ S := mem_erase.mp (mem_filter.mp b).1

theorem Critical.forced (crit : Critical S) (ok : Paint (S.erase B) c)
    (sb : B ∈ S) (a : A ∈ touch S B)
    (da : (touch S A).card ≤ 6) (db : (touch S B).card ≤ 6) :
    Set.InjOn c ↑(touch (S.erase B) A) := by
  have b := adjacent_sym sb a
  have five : (touch (S.erase B) A).card < 6 := by
    have le : touch (S.erase B) A ⊆ (touch S A).erase B := by
      intro L hl
      exact mem_erase.mpr ⟨(mem_erase.mp (adjacent_data hl).2).1,touch_mono (erase_subset _ _) A hl⟩
    have h := card_le_card le
    rw [card_erase_of_mem b] at h
    omega
  by_contra fail
  have lt : ((touch (S.erase B) A).image c).card < (touch (S.erase B) A).card := by
    by_contra! h
    exact fail (card_image_iff.mp (Nat.le_antisymm card_image_le h))
  obtain ⟨z,_,fresh⟩ := exists_mem_notMem_of_card_lt_card
    (show (insert (c A) ((touch (S.erase B) A).image c)).card < (univ : Finset (Fin 6)).card by
      rw [card_univ,Fintype.card_fin]
      have := card_insert_le (c A) ((touch (S.erase B) A).image c)
      omega)
  have miss : z ≠ c A := fun e => fresh (mem_insert.mpr (.inl e))
  have ok' := put_back (S:=S.erase B) (A:=A) (paint_sub (erase_subset _ _) ok) z
    (fun h => fresh (mem_insert_of_mem h))
  have old : z ∈ (touch S B).image c := by
    by_contra h
    exact crit.1 ⟨_,put_back ok z h⟩
  obtain ⟨L,hL,hz⟩ := mem_image.mp old
  have la : L ≠ A := fun e => miss (by rw [← hz,e])
  obtain ⟨_,paint⟩ := duplicate ok' db hL a la (by simp [changeAt,la,hz])
  exact crit.1 ⟨_,paint⟩


theorem Critical.square (crit : Critical S) (sb : B ∈ S) (sd : D ∈ S)
    (bd : B ≠ D) (ac : A ≠ C)
    (ba : A ∈ touch S B) (bc : C ∈ touch S B)
    (da : A ∈ touch S D) (dc : C ∈ touch S D)
    (fa : (touch S A).card ≤ 6) (fb : (touch S B).card ≤ 6)
    (fc : (touch S C).card ≤ 6) (fd : (touch S D).card ≤ 6) :
    (A ∩ C).Nonempty := by
  by_contra dis
  obtain ⟨col,ok⟩ := crit.2 B sb
  let R := (S.erase B).erase D
  have rs : R ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
  have miss (L) (bl : L ∈ touch S B) (dl : L ∈ touch S D)
      (fl : (touch S L).card ≤ 6) : col D ∉ (touch R L).image col := by
    intro h
    obtain ⟨X,hx,same⟩ := mem_image.mp h
    have d : D ∈ touch (S.erase B) L := by
      obtain ⟨z,hit⟩ := mem_filter.mp (adjacent_sym sd dl)
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp z).1,mem_erase.mpr ⟨bd.symm,sd⟩⟩,hit⟩
    exact (mem_erase.mp (adjacent_data hx).2).1
      (crit.forced ok sb bl fl fb (touch_mono (erase_subset D (S.erase B)) L hx) d same)
  have w : Paint R col := paint_sub (erase_subset _ _) ok
  have w1 := put_back (S:=R) (A:=A) (paint_sub (erase_subset _ _) w) _ (miss A ba da fa)
  have w2 : Paint R (changeAt (changeAt col A (col D)) C (col D)) := by
    apply put_back (paint_sub (erase_subset _ _) w1)
    intro h
    obtain ⟨X,hx,same⟩ := mem_image.mp h
    have xa : X ≠ A := by
      intro e
      subst X
      exact dis (by rw [inter_comm]; exact (mem_filter.mp hx).2)
    exact miss C bc dc fc (mem_image.mpr ⟨X,hx,by simpa [changeAt,xa] using same⟩)
  have bd' (L) (bl : L ∈ touch S B) (dl : L ∈ touch S D) : L ∈ touch (S.erase B) D := by
    obtain ⟨n,h⟩ := mem_filter.mp dl
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp n).1,mem_erase.mpr (adjacent_data bl)⟩,h⟩
  have cap := (card_le_card (touch_mono (erase_subset B S) D)).trans fd
  obtain ⟨z,w3⟩ := duplicate (S:=S.erase B) (A:=D) w2 cap (bd' A ba da) (bd' C bc dc) ac
    (by simp [changeAt,ac])
  obtain ⟨_,w4⟩ := duplicate w3 fb ba bc ac (by simp [changeAt,(adjacent_data da).1,(adjacent_data dc).1,ac])
  exact crit.1 ⟨_,w4⟩

end EFL13M33Three.Outside.Regular
