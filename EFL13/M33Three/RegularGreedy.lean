module
public import EFL13.M33Three.RegularGeometry
@[expose] public section
namespace EFL13M33Three.Outside.Regular
open EFL13Geometry Finset
variable {Q S : Family} {X Y : Line}

def Paint (S : Family) (c : Line → Fin 6) :=
  ∀ A ∈ S, ∀ B ∈ S, A ≠ B → (A ∩ B).Nonempty → c A ≠ c B
def touch (S : Family) (A : Line) := (S.erase A).filter fun B => (A ∩ B).Nonempty

theorem peel (lin : Linear Q) (t : count Q 3 = 13) (reg : ∀ p, degree Q p = 3)
    (sub : S ⊆ tri Q) (hx : X ∈ S) (hy : Y ∈ S) (eq : X ≠ Y)
    (join : ∃ Z ∈ tri Q, Z ≠ X ∧ Z ≠ Y ∧ X ∈ near Q Z ∧ Y ∈ near Q Z)
    (third : ∃ T ∈ S, T ≠ X ∧ T ≠ Y) :
    ∃ T ∈ S, T ≠ X ∧ T ≠ Y ∧
      ∀ c : Line → Fin 6, c X = c Y → ((touch S T).image c).card < 6 := by
  have bound (T) (ht : T ∈ S) : (touch S T).card + 1 ≤ 7 := by
    have incl : insert T (touch S T) ⊆ near Q T := by
      intro A ha
      rcases mem_insert.mp ha with rfl|a
      · have size := (mem_filter.mp (sub ht)).2
        apply near_iff.mpr
        exact ⟨sub ht,card_pos.mp (by rw [inter_self,size]; decide)⟩
      obtain ⟨ha,ne⟩ := mem_filter.mp a
      exact near_iff.mpr ⟨sub (mem_erase.mp ha).2,ne⟩
    have h := card_le_card incl
    rw [card_insert_of_notMem (by simp [touch]),(near_card lin t reg (sub ht)).2] at h
    exact h
  by_cases low : ∃ T ∈ S, T ≠ X ∧ T ≠ Y ∧ (touch S T).card < 6
  · obtain ⟨T,st,tx,ty,le⟩ := low
    exact ⟨T,st,tx,ty,fun _ _ => card_image_le.trans_lt le⟩
  have closed (A) (sa : A ∈ S) (ax : A ≠ X) (ay : A ≠ Y) : near Q A ⊆ S := by
    have many : 6 ≤ (touch S A).card := le_of_not_gt (fun h => low ⟨A,sa,ax,ay,h⟩)
    have incl : insert A (touch S A) ⊆ near Q A := by
      intro M hm
      rcases mem_insert.mp hm with rfl|a
      · have size := (mem_filter.mp (sub sa)).2
        exact near_iff.mpr ⟨sub sa,card_pos.mp (by rw [inter_self,size]; decide)⟩
      obtain ⟨ha,ne⟩ := mem_filter.mp a
      exact near_iff.mpr ⟨sub (mem_erase.mp ha).2,ne⟩
    have eq := eq_of_subset_of_card_le incl (by
      rw [card_insert_of_notMem (by simp [touch]),(near_card lin t reg (sub sa)).2]
      omega)
    rw [← eq]
    exact insert_subset sa (fun _ m => (mem_erase.mp (mem_filter.mp m).1).2)
  obtain ⟨T,st,tx,ty⟩ := third
  obtain ⟨Z,hz,zx,zy,xz,yz⟩ := join
  have sz := spread lin reg (sub hx) (sub hy) closed (sub st) st tx ty hz zx zy
  refine ⟨Z,sz,zx,zy,?_⟩
  intro c same
  have xx : X ∈ touch S Z := mem_filter.mpr ⟨mem_erase.mpr ⟨zx.symm,hx⟩,(near_iff.mp xz).2⟩
  have yy : Y ∈ touch S Z := mem_filter.mpr ⟨mem_erase.mpr ⟨zy.symm,hy⟩,(near_iff.mp yz).2⟩
  have strict : ((touch S Z).image c).card < (touch S Z).card := by
    by_contra! h
    have equal := Nat.le_antisymm card_image_le h
    exact eq (card_image_iff.mp equal xx yy same)
  have := bound Z sz
  omega

theorem six (lin : Linear Q) (t : count Q 3 = 13) (reg : ∀ p, degree Q p = 3) :
    ∃ c, Paint (tri Q) c := by
  obtain ⟨X,hx,Y,hy,dis,join⟩ := choose_pair lin t reg
  have ne : X ≠ Y := by
    intro e
    have sz := (mem_filter.mp hy).2
    rw [e,inter_self,sz] at dis
    contradiction
  suffices grow : ∀ S ⊆ tri Q, X ∈ S → Y ∈ S → ∃ c, Paint S c ∧ c X = c Y by
    obtain ⟨c,h,_⟩ := grow _ Subset.rfl hx hy
    exact ⟨c,h⟩
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro sub sx sy
    by_cases more : ∃ T ∈ S, T ≠ X ∧ T ≠ Y
    · obtain ⟨T,st,tx,ty,can⟩ := peel lin t reg sub sx sy ne join more
      obtain ⟨c,ok,same⟩ := ih _ (erase_ssubset st) (erase_subset _ _ |>.trans sub)
        (mem_erase.mpr ⟨tx.symm,sx⟩) (mem_erase.mpr ⟨ty.symm,sy⟩)
      obtain ⟨z,_,fresh⟩ := exists_mem_notMem_of_card_lt_card
        (show ((touch S T).image c).card < (univ : Finset (Fin 6)).card from by
          rw [card_univ,Fintype.card_fin]; exact can c same)
      have free (A) (sa : A ∈ S) (at' : A ≠ T) (hit : (T ∩ A).Nonempty) : z ≠ c A :=
        fun e => fresh (mem_image.mpr ⟨A,mem_filter.mpr ⟨mem_erase.mpr ⟨at',sa⟩,hit⟩,e.symm⟩)
      refine ⟨fun A => if A = T then z else c A,?_,by simpa [tx.symm,ty.symm] using same⟩
      intro A sa B sb ab hit
      by_cases a : A = T
      · subst A
        simpa [ab.symm] using free B sb ab.symm hit
      by_cases b : B = T
      · subst B
        rw [inter_comm] at hit
        simpa [ab] using (free A sa ab hit).symm
      simpa [a,b] using ok A (mem_erase.mpr ⟨a,sa⟩) B (mem_erase.mpr ⟨b,sb⟩) ab hit
    · refine ⟨fun _ => 0,?_,rfl⟩
      intro A sa B sb ab hit
      have aa : A = X ∨ A = Y := by by_contra! h; exact more ⟨A,sa,h⟩
      have bb : B = X ∨ B = Y := by by_contra! h; exact more ⟨B,sb,h⟩
      rcases aa with rfl|rfl <;> rcases bb with rfl|rfl <;> try contradiction
      all_goals
        have h := card_pos.mpr hit
        try rw [inter_comm] at h
        first | omega | rw [inter_comm] at h
        all_goals omega
end EFL13M33Three.Outside.Regular
