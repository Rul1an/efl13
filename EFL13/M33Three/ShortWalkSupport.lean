module
public import EFL13.M33Three.ShortWalkSubcubic
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Walk.Support
open EFL13Geometry Finset
variable {Q S : Family} {T X Y : Line}
def Full (Q : Family) := ∀ T ∈ tri Q, ∀ p ∈ T, degree Q p = 3

theorem near_card (lin : Linear Q) (reg : Full Q)
    (ht : T ∈ tri Q) : (away Q T).card + 7 = (tri Q).card ∧ (near Q T).card = 7 := by
  have eq := hits_exact lin ht
  rw [sum_congr rfl (reg T ht),sum_const,smul_eq_mul,(mem_filter.mp ht).2] at eq
  change _ + _ = (tri Q).card + 2 at eq
  have sub : away Q T ⊆ tri Q := filter_subset _ _
  rw [near,card_sdiff_of_subset sub]

  omega

theorem choose_pair (lin : Linear Q) (t : 8 ≤ count Q 3 ∧ count Q 3 ≤ 13) (reg : Full Q) :
    ∃ X ∈ tri Q, ∃ Y ∈ tri Q, (X ∩ Y).card = 0 ∧
      ∃ Z ∈ tri Q, Z ≠ X ∧ Z ≠ Y ∧ X ∈ near Q Z ∧ Y ∈ near Q Z := by
  have ct : 8 ≤ (tri Q).card ∧ (tri Q).card ≤ 13 := t
  obtain ⟨X,hx⟩ := card_pos.mp (show 0 < (tri Q).card by omega)
  have nx := near_card lin reg hx
  obtain ⟨Y,hy⟩ := card_pos.mp (show 0 < (away Q X).card by omega)
  obtain ⟨yt,dis⟩ := mem_filter.mp hy
  have ny := near_card lin reg yt
  have small := card_union_le (away Q X) (away Q Y)
  obtain ⟨Z,hz,notin⟩ := exists_mem_notMem_of_card_lt_card
    (show (away Q X ∪ away Q Y).card < (tri Q).card by omega)
  have xz := mem_sdiff.mpr ⟨hz,fun hh => notin (mem_union_left (away Q Y) hh)⟩
  have yz := mem_sdiff.mpr ⟨hz,fun hh => notin (mem_union_right (away Q X) hh)⟩
  have za := (near_iff.mp (show Z ∈ near Q X from xz)).2
  have zb := (near_iff.mp (show Z ∈ near Q Y from yz)).2
  refine ⟨X,hx,Y,yt,dis,Z,hz,?_,?_,near_iff.mpr ⟨hx,?_⟩,near_iff.mpr ⟨yt,?_⟩⟩
  · intro eq
    rw [eq,inter_comm] at zb
    have := card_pos.mpr zb
    omega
  · intro eq
    rw [eq] at za
    have := card_pos.mpr za
    omega
  · rwa [inter_comm]
  · rwa [inter_comm]

theorem spread (lin : Linear Q) (reg : Full Q)
    (hx : X ∈ tri Q) (hy : Y ∈ tri Q) {S : Family}
    (closed : ∀ A ∈ S, A ≠ X → A ≠ Y → near Q A ⊆ S)
    (ht : T ∈ tri Q) (st : T ∈ S) (tx : T ≠ X) (ty : T ≠ Y)
    {Z : Line} (hz : Z ∈ tri Q) (zx : Z ≠ X) (zy : Z ≠ Y) : Z ∈ S := by
  have outside (A : Line) (ha : A ∈ tri Q) (ax : A ≠ X) (ay : A ≠ Y) :
      ∃ p ∈ A, p ∉ X ∧ p ∉ Y := by
    have cx := lin A (mem_filter.mp ha).1 X (mem_filter.mp hx).1 ax
    have cy := lin A (mem_filter.mp ha).1 Y (mem_filter.mp hy).1 ay
    have less := card_union_le (A ∩ X) (A ∩ Y)
    have ca := (mem_filter.mp ha).2
    obtain ⟨p,hp,no⟩ := exists_mem_notMem_of_card_lt_card
      (show (A ∩ X ∪ A ∩ Y).card < A.card by omega)
    simp only [mem_union,mem_inter,hp,true_and] at no
    exact ⟨p,hp,not_or.mp no⟩
  obtain ⟨p,pt,px,py⟩ := outside T ht tx ty
  obtain ⟨q,qz,qx,qy⟩ := outside Z hz zx zy
  have cover := card_union_add_card_inter (support Q p) (support Q q)
  have dp := reg T ht p pt
  have dq := reg Z hz q qz
  rw [support_size lin p (by omega),support_size lin q (by omega),dp,dq] at cover
  have top : (support Q p ∪ support Q q).card ≤ 13 := card_le_univ _
  obtain ⟨x,hx'⟩ := card_pos.mp (show 0 < (support Q p ∩ support Q q).card by omega)
  obtain ⟨a,b⟩ := mem_inter.mp hx'
  obtain ⟨A,ha,xa⟩ := mem_biUnion.mp a
  obtain ⟨B,hb,xb⟩ := mem_biUnion.mp b
  obtain ⟨aq,pa⟩ := mem_filter.mp ha
  obtain ⟨bq,qb⟩ := mem_filter.mp hb
  have sa := closed T st tx ty (near_iff.mpr ⟨aq,⟨p,mem_inter.mpr ⟨pt,pa⟩⟩⟩)
  have sb := closed A sa (fun e => px (e ▸ pa)) (fun e => py (e ▸ pa))
    (near_iff.mpr ⟨bq,⟨x,mem_inter.mpr ⟨xa,xb⟩⟩⟩)
  exact closed B sb (fun e => qx (e ▸ qb)) (fun e => qy (e ▸ qb))
    (near_iff.mpr ⟨hz,⟨q,mem_inter.mpr ⟨qb,qz⟩⟩⟩)
theorem peel (lin : Linear Q) (reg : Full Q)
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
    rw [card_insert_of_notMem (by simp [touch]),(near_card lin reg (sub ht)).2] at h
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
      rw [card_insert_of_notMem (by simp [touch]),(near_card lin reg (sub sa)).2]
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

theorem six (lin : Linear Q) (t : 8 ≤ count Q 3 ∧ count Q 3 ≤ 13) (reg : Full Q) :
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
    · obtain ⟨T,st,tx,ty,can⟩ := peel lin reg sub sx sy ne join more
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
end EFL13M33Three.Outside.Regular.Walk.Support
