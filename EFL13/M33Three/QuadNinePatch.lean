module
public import EFL13.M33Three.FiveVacancySpokes
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
abbrev Point := Fin 13
abbrev Shade := Fin 9
abbrev Cell := Point × Shade
abbrev Board := Finset Cell

variable {F : Finset Line} {L : Line} {c : Line → Fin 13} {R : Point → Board}

def low (b : Shade) : Fin 13 := ⟨b.val,by omega⟩
def high (j : Fin 4) : Fin 13 := ⟨9+j.val,by omega⟩

structure Paint (F : Finset Line) (L : Line) (c : Line → Fin 13) : Prop where
  proper : ∀ M ∈ Hp F L, ∀ N ∈ Hp F L, M ≠ N → ¬ Disjoint M N → c M ≠ c N
  small : ∀ M ∈ Hp F L, (c M).val < 9

structure Patch (F : Finset Line) (L : Line) (c : Line → Fin 13) (R : Point → Board) : Prop where
  valid : ∀ a ∈ L, ∀ z ∈ R a, (a,z.1) ∈ E F L ∧ low z.2 ∉ cols F L c a ∪ cols F L c z.1
  points : ∀ a ∈ L, Set.InjOn Prod.fst (↑(R a) : Set Cell)
  shades : ∀ a ∈ L, Set.InjOn Prod.snd (↑(R a) : Set Cell)
  separate : ∀ a ∈ L, ∀ b ∈ L, ∀ z ∈ R a, z ∈ R b → a = b
  cover : ∀ a ∈ L, 5 ≤ 2*r F L a + (R a).card

def marked (R : Point → Board) (e : Point × Point) : Prop := ∃ b, (e.2,b) ∈ R e.1
instance (R : Point → Board) (e : Point × Point) : Decidable (marked R e) := by
  unfold marked
  infer_instance

def rest (F : Finset Line) (L : Line) (R : Point → Board) := (E F L).filter (fun e => ¬marked R e)

theorem Patch.left (patch : Patch F L c R) (g : Space F) (four : L.card=4)
    (a) (ha : a ∈ L) : BKW.degL (rest F L R) a ≤ 4 := by
  let A := (rest F L R).filter (fun e => e.1=a)
  let f (z : Cell) := (a,z.1)
  have inj : Set.InjOn f (R a) := fun _ h _ k e => patch.points a ha h k (Prod.mk.inj e).2
  have dis : Disjoint A ((R a).image f) := by
    apply disjoint_left.mpr
    intro e h k
    obtain ⟨z,hz,rfl⟩ := mem_image.mp k
    exact (mem_filter.mp (mem_filter.mp h).1).2 ⟨z.2,hz⟩
  have sub : A ∪ (R a).image f ⊆ (E F L).filter (fun e => e.1=a) := by
    intro e h
    rcases mem_union.mp h with left|right
    · exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp left).1).1,(mem_filter.mp left).2⟩
    obtain ⟨z,hz,rfl⟩ := mem_image.mp right
    exact mem_filter.mpr ⟨(patch.valid a ha z hz).1,rfl⟩
  have le := card_le_card sub
  rw [card_union_of_disjoint dis,card_image_of_injOn inj] at le
  change A.card + (R a).card ≤ BKW.degL (E F L) a at le
  have lim := left_budget g ha
  rw [card_sdiff_of_subset (subset_univ L),card_univ,Fintype.card_fin,four] at lim
  have enough := patch.cover a ha
  change A.card ≤ 4
  omega

theorem Patch.complete (patch : Patch F L c R) (g : Space F) (hL : L ∈ F)
    (four : L.card=4) (paint : Paint F L c) : Colorable F := by
  classical
  have bound (e) (h : e ∈ rest F L R) :
      max (BKW.degL (rest F L R) e.1) (BKW.degR (rest F L R) e.2) ≤
        (univ : Finset (Fin 4)).card := by
    have mem : (e.1,e.2) ∈ E F L := (mem_filter.mp h).1
    rw [card_univ,Fintype.card_fin]
    refine max_le (patch.left g four _ (mem_E.mp mem).1) ?_
    have le : BKW.degR (rest F L R) e.2 ≤ BKW.degR (E F L) e.2 :=
      card_le_card (fun _ m => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp m).1).1,
        (mem_filter.mp m).2⟩)
    rw [degR_eq (mem_E.mp mem).2.1] at le
    exact le.trans ((card_le_card (filter_subset _ _)).trans four.le)
  obtain ⟨b,_,bip⟩ := BKW.list_edge_colouring (rest F L R)
    (fun _ => (univ : Finset (Fin 4))) bound
  let col (e : Point × Point) :=
    if h : marked R e then low h.choose else high (b e)
  apply Vacancy.finish g hL c paint.proper col
  · intro e he
    have ha := (mem_E.mp (show (e.1,e.2) ∈ E F L from he)).1
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    unfold col
    split
    · next h => exact (patch.valid _ ha _ h.choose_spec).2
    · have off (x) : high (b e) ∉ cols F L c x := by
        intro hit
        obtain ⟨M,hm,eq⟩ := mem_image.mp hit
        have small := paint.small M (mem_thru.mp hm).1
        rw [eq] at small
        simp [high] at small
      exact fun m => (mem_union.mp m).elim (off _) (off _)
  · intro e he d hd ne touch
    have ha := (mem_E.mp (show (e.1,e.2) ∈ E F L from he)).1
    have hb := (mem_E.mp (show (d.1,d.2) ∈ E F L from hd)).1
    unfold col
    split_ifs with h k k
    · intro eq
      have same : h.choose = k.choose := Fin.ext (congrArg (fun z : Fin 13 => z.val) eq)
      apply ne
      rcases touch with t | t
      · have m : (d.2,k.choose) ∈ R e.1 := by rw [t];exact k.choose_spec
        have p := patch.shades _ ha h.choose_spec m same
        exact Prod.ext t (Prod.mk.inj p).1
      · have m : (e.2,h.choose) ∈ R d.1 := by rw [same,t];exact k.choose_spec
        exact Prod.ext (patch.separate _ ha _ hb _ h.choose_spec m) t
    · exact (by decide +kernel : ∀ i j, low i ≠ high j) _ _
    · exact ((by decide +kernel : ∀ i j, low i ≠ high j) _ _).symm
    · intro eq
      exact bip _ (mem_filter.mpr ⟨he,h⟩) _ (mem_filter.mpr ⟨hd,k⟩) ne touch
        (Fin.ext (Nat.add_left_cancel (show 9+(b e).val = 9+(b d).val from congrArg (fun z : Fin 13 => z.val) eq)))

end EFL13M33Three.QuadNine
