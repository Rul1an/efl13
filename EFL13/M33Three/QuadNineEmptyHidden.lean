module
public import EFL13.M33Three.QuadNineEmptyTwo
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
open EFL13Geometry (Family count)
set_option maxHeartbeats 4200000
variable {F : Family} {L : Line} {p : Lab} {z x : Point} {u : Shade} {H : Line → Fin 4}

theorem Quad.ghostEdge (S : Quad F L) (lab : Set.InjOn p (↑(outside L) : Set Point))
    (hx : x ∈ hidden F L) {b : Shade} (ne : b ≠ p x) :
    ∃ e : Line, x ∈ e ∧ e ⊆ outside L ∧ e.card = 2 ∧ middle p e = b := by
  let f (y : Point) : Shade := ⟨5 * ((p x).val + (p y).val) % 9, Nat.mod_lt _ (by decide)⟩
  have inj : Set.InjOn f (↑(outside L) : Set Point) := by
    intro i hi j hj eq
    exact lab hi hj (cancel9 (p x) (p i) (p j) (congrArg Fin.val eq))
  have all : (outside L).image f = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_image_of_injOn inj,S.nine,card_univ,Fintype.card_fin]
  obtain ⟨y,hy,eq⟩ := mem_image.mp (show b ∈ (outside L).image f by rw [all];exact mem_univ _)
  have diff : x ≠ y := by
    rintro rfl
    have same : f x = p x := Fin.ext ((by decide +kernel :
      ∀ i : Shade, (5 * (i.val + i.val)) % 9 = i.val) (p x))
    exact ne (eq.symm.trans same)
  refine ⟨{x,y},by simp,?_,by simp [diff],?_⟩
  · intro j h
    rcases mem_insert.mp h with rfl|a
    · exact (mem_filter.mp hx).1
    · exact mem_singleton.mp a ▸ hy
  · apply Fin.ext
    rw [middle_pair p diff]
    exact congrArg Fin.val eq

theorem Quad.ghostOne (S : Quad F L) (lab : Set.InjOn p (↑(outside L) : Set Point))
    (hx : x ∈ hidden F L) {b : Shade} (ne : b ≠ p x) :
    1 ≤ (L \ blocks F L p b).card := by
  obtain ⟨e,he,sub,t,m⟩ := S.ghostEdge lab hx ne
  have h := S.band lab b {x} (fun _ => e)
    (by intro i hi j hj _; exact (mem_singleton.mp hi).trans (mem_singleton.mp hj).symm)
    (by intro i hi; rw [mem_singleton.mp hi];exact ⟨hx,he,sub,t,m⟩)
  rwa [card_singleton] at h

theorem Quad.ghostTwo (S : Quad F L) (lab : Set.InjOn p (↑(outside L) : Set Point))
    (hz : z ∈ hidden F L) (hx : x ∈ hidden F L) (neq : x ≠ z)
    {b : Shade} (nz : b ≠ p z) (nx : b ≠ p x) (edge : b ≠ middle p {z,x}) :
    2 ≤ (L \ blocks F L p b).card := by
  obtain ⟨e,he,se,te,me⟩ := S.ghostEdge lab hz nz
  obtain ⟨d,hd,sd,td,md⟩ := S.ghostEdge lab hx nx
  have diff : e ≠ d := by
    rintro rfl
    have eq : ({z,x} : Line) = e := by
      refine eq_of_subset_of_card_le ?_ (by simp [te,neq.symm])
      intro i hi
      rcases mem_insert.mp hi with rfl|h
      · exact he
      · exact mem_singleton.mp h ▸ hd
    exact edge (eq.symm ▸ me.symm)
  let f (i : Point) := if i=z then e else d
  have inj : Set.InjOn f (↑({z,x} : Line) : Set Point) := by
    intro i hi j hj eq
    simp only [mem_coe,mem_insert,mem_singleton] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> simp_all only [f,↓reduceIte,Ne.symm diff]
  have h := S.band lab b {z,x} f inj (by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl
    · simp only [f,↓reduceIte]; exact ⟨hz,he,se,te,me⟩
    · simp only [f,neq,↓reduceIte]; exact ⟨hx,hd,sd,td,md⟩)
  simpa [neq.symm] using h

def pivotChoices (F : Family) (L : Line) (z : Point) (p : Lab) (u : Shade)
    (H : Line → Fin 4) :=
  univ.filter (fun i : Shade => i ≠ u ∧ low i ∉ cols F L (combined F L p u H) z)

theorem Quad.pivotCount (S : Quad F L) (hz : z ∈ hidden F L)
    (two : deg (outer F L) z = 2) (p : Lab) (u : Shade) (H : Line → Fin 4) :
    4 ≤ (pivotChoices F L z p u H).card := by
  let c := combined F L p u H
  let A := thru (Vacancy.core F L) z
  let B := thru (outer F L) z
  have sub : B ⊆ A := by
    intro M h
    obtain ⟨m,v⟩ := mem_thru.mp h
    exact mem_thru.mpr ⟨mem_union_right _ (mem_filter.mp m).1,v⟩
  have small : (A \ B).card ≤ 4 := by
    rw [card_sdiff_of_subset sub]
    have lim := S.degree z (mem_filter.mp hz).1
    change deg (Vacancy.core F L) z - deg (outer F L) z ≤ 4
    omega
  let D := univ \ pivotChoices F L z p u H
  have incl : D.image low ⊆ insert (low u) ((A \ B).image c) := by
    intro v h
    obtain ⟨i,m,rfl⟩ := mem_image.mp h
    by_cases eq : i = u
    · simp [eq]
    have hit : low i ∈ cols F L c z := by
      by_contra no
      exact (mem_sdiff.mp m).2 (mem_filter.mpr ⟨mem_univ _,eq,no⟩)
    obtain ⟨M,mem,ec⟩ := mem_image.mp hit
    obtain ⟨hp,x⟩ := mem_thru.mp mem
    refine mem_insert_of_mem (mem_image.mpr ⟨M,mem_sdiff.mpr ⟨mem_thru.mpr ⟨?_,x⟩,?_⟩,ec⟩)
    · rcases hp_cases hp with same|anc|out
      · exact ((mem_sdiff.mp (mem_filter.mp hz).1).2 (same ▸ x)).elim
      · exact mem_union_left _ anc
      · exact mem_union_right _ out
    · intro inB
      have ext := (mem_thru.mp inB).1
      unfold c combined at ec
      rw [ite_eq_left ext] at ec
      exact (by decide +kernel : ∀ i j, high i ≠ low j) _ _ ec
  have le := (card_le_card incl).trans (card_insert_le _ _)
  rw [card_image_of_injective _ low_inj] at le
  have lb : ((A \ B).image c).card ≤ 4 := card_image_le.trans small
  have balance := card_sdiff_add_card_eq_card (subset_univ (pivotChoices F L z p u H))
  rw [card_univ,Fintype.card_fin] at balance
  unfold D at le
  omega

theorem Quad.hiddenChoose (S : Quad F L) (lab : Set.InjOn p (↑(outside L) : Set Point))
    (hz : z ∈ hidden F L) (two : deg (outer F L) z = 2)
    (many : ∀ a ∈ L, 3 ≤ r F L a) (other : ∃ x ∈ wants F L, x ≠ z)
    (u : Shade) (H : Line → Fin 4) :
    ∃ b ∈ pivotChoices F L z p u H, ∃ d ∈ pivotChoices F L z p u H, b ≠ d ∧
      (∀ y ∈ (wants F L).erase z, b ≠ middle p {z,y} ∧ d ≠ middle p {z,y}) ∧
      ∃ i ∈ L \ blocks F L p b, ∃ j ∈ L \ blocks F L p d, i ≠ j := by
  let W := (wants F L).erase z
  let f (y : Point) := middle p {z,y}
  let P := pivotChoices F L z p u H \ W.image f
  obtain ⟨x,hx,ne⟩ := other
  have mx : x ∈ W := mem_erase.mpr ⟨ne,hx⟩
  have small : W.card ≤ 2 := by
    have sub : insert z W ⊆ hidden F L := by
      intro y h
      rcases mem_insert.mp h with rfl|a
      · exact hz
      · exact (mem_filter.mp (mem_erase.mp a).2).1
    have q := (card_le_card sub).trans (S.fewHidden many)
    rw [card_insert_of_notMem (show z ∉ W from notMem_erase _ _)] at q
    omega
  have size : 4 ≤ P.card + W.card := by
    have le : (W.image f).card ≤ W.card := card_image_le
    have m := S.pivotCount hz two p u H
    have s := le_card_sdiff (W.image f) (pivotChoices F L z p u H)
    unfold P
    omega
  have strong : ∃ b ∈ P, b ≠ p z ∧ ∃ y ∈ W, b ≠ p y := by
    by_contra! h
    have sub : P ⊆ {p z,p x} := by
      intro i m
      by_cases eq : i = p z
      · simp [eq]
      · simp [h i m eq x mx]
    have bound := card_le_card sub
    have pair : ({p z,p x} : Finset Shade).card ≤ 2 := by
      exact (card_insert_le _ _).trans (by simp)
    obtain ⟨b,hb,d,hd,neq⟩ := one_lt_card.mp (show 1 < P.card by omega)
    have ex : ∃ i ∈ P, i ≠ p z := by
      by_cases eq : b = p z
      · exact ⟨d,hd,fun e => neq (eq.trans e.symm)⟩
      · exact ⟨b,hb,eq⟩
    obtain ⟨i,mi,ni⟩ := ex
    have narrow : W ⊆ {x} := by
      intro y my
      exact mem_singleton.mpr (lab (mem_filter.mp (mem_filter.mp (mem_erase.mp my).2).1).1
        (mem_filter.mp (mem_filter.mp hx).1).1 ((h i mi ni y my).symm.trans (h i mi ni x mx)))
    have lim := card_le_card narrow
    rw [card_singleton] at lim
    omega
  obtain ⟨b,hb,nz,y,my,ny⟩ := strong
  obtain ⟨d,hd,nd⟩ := exists_mem_ne (show 1 < P.card by omega) b
  have safe (v) (m : v ∈ P) (w) (mw : w ∈ W) : v ≠ middle p {z,w} :=
    fun e => (mem_sdiff.mp m).2 (mem_image.mpr ⟨w,mw,e.symm⟩)
  have hy := (mem_filter.mp (mem_erase.mp my).2).1
  have wide := S.ghostTwo lab hz hy (mem_erase.mp my).1 nz ny (safe _ hb y my)
  have avail : 1 ≤ (L \ blocks F L p d).card := by
    by_cases eq : d = p z
    · exact S.ghostOne lab hy (fun k => (mem_erase.mp my).1
        (lab (mem_filter.mp hy).1 (mem_filter.mp hz).1 (k.symm.trans eq)))
    · exact S.ghostOne lab hz eq
  obtain ⟨j,mj⟩ := card_pos.mp avail
  obtain ⟨i,mi,ij⟩ := exists_mem_ne wide j
  exact ⟨b,(mem_sdiff.mp hb).1,d,(mem_sdiff.mp hd).1,nd.symm,
    fun w mw => ⟨safe _ hb w mw,safe _ hd w mw⟩,i,mi,j,mj,ij⟩


theorem Quad.hiddenValid (S : Quad F L) (hx : x ∈ hidden F L)
    {i : Point} {b : Shade} (m : i ∈ L \ blocks F L p b)
    (ok : b ∈ pivotChoices F L x p u H) :
    (i,x) ∈ E F L ∧ low b ∉ cols F L (combined F L p u H) i ∪ cols F L (combined F L p u H) x := by
  obtain ⟨hi,off⟩ := mem_sdiff.mp m
  obtain ⟨_,ne,free⟩ := mem_filter.mp ok
  refine ⟨S.spoke hi (mem_filter.mp hx).1 (hidden_off hx),?_⟩
  intro hit
  obtain ⟨M,mem,eq⟩ := mem_image.mp ((mem_union.mp hit).resolve_right free)
  obtain ⟨hm,im⟩ := mem_thru.mp mem
  unfold combined at eq
  split at eq
  · exact (by decide +kernel : ∀ i j, high i ≠ low j) _ _ eq
  have same := low_inj eq
  by_cases ml : M = L
  · simp only [ml,↓reduceIte] at same
    exact ne same.symm
  · simp only [ml,↓reduceIte] at same
    exact off (mem_filter.mpr ⟨hi,mem_image.mpr ⟨M \ L,hitAnchor hm ml hi im,same⟩⟩)

theorem Quad.leafInk (S : Quad F L) (lab : Set.InjOn p (↑(outside L) : Set Point))
    (protect : ∀ e : Line, e ⊆ hidden F L → e.card = 2 → middle p e ≠ u)
    (hz : z ∈ hidden F L) (two : deg (outer F L) z = 2)
    (n : (outer F L).card = 2) (H : Line → Fin 4) :
    Set.InjOn (fun y => middle p {z,y}) (↑((wants F L).erase z) : Set Point) ∧
    ∀ x ∈ (wants F L).erase z, ∃ a : Point, a ∈ L \ blocks F L p (middle p {z,x}) ∧
      middle p {z,x} ∈ pivotChoices F L x p u H := by
  have sub (x) (m : x ∈ (wants F L).erase z) : ({z,x} : Line) ⊆ hidden F L := by
    intro i hi
    rcases mem_insert.mp hi with rfl|a
    · exact hz
    · exact mem_singleton.mp a ▸ (mem_filter.mp (mem_erase.mp m).2).1
  have inside (x) (m : x ∈ (wants F L).erase z) : ({z,x} : Line) ⊆ outside L :=
    fun _ mi => (mem_filter.mp (sub x m mi)).1
  have size (x) (m : x ∈ (wants F L).erase z) : ({z,x} : Line).card = 2 := by
    simp [(mem_erase.mp m).1.symm]
  constructor
  · intro x mx y my eq
    have same := mid_separate lab (inside x mx) (inside y my) (size x mx) (size y my)
      (show z ∈ ({z,x} : Line) by simp) (by simp) eq
    have w : x ∈ ({z,y} : Line) := same ▸ (show x ∈ ({z,x} : Line) by simp)
    exact mem_singleton.mp ((mem_insert.mp w).resolve_left (mem_erase.mp mx).1)
  intro x mx
  have room := S.ghostOne lab hz (mid_off lab (inside x mx) (size x mx) (by simp))
  obtain ⟨i,mi⟩ := card_pos.mp room
  have all : thru (outer F L) z = outer F L := by
    apply eq_of_subset_of_card_le (fun _ m => (mem_thru.mp m).1)
    change _ ≤ deg _ _
    omega
  obtain ⟨M,mem⟩ := card_pos.mp (mem_filter.mp (mem_erase.mp mx).2).2
  obtain ⟨hm,xm⟩ := mem_thru.mp mem
  have zm := (mem_thru.mp (show M ∈ thru (outer F L) z by rw [all];exact hm)).2
  have incl : ({z,x} : Line) ⊆ M := by
    intro j h
    rcases mem_insert.mp h with rfl|a
    · exact zm
    · exact mem_singleton.mp a ▸ xm
  exact ⟨i,mi,mem_filter.mpr ⟨mem_univ _,protect _ (sub x mx) (size x mx),
    S.missing lab (by simp) (size x mx) hm incl⟩⟩


theorem Quad.hiddenBoard (S : Quad F L) (lab : Set.InjOn p (↑(outside L) : Set Point))
    (protect : ∀ e : Line, e ⊆ hidden F L → e.card = 2 → middle p e ≠ u)
    (hz : z ∈ hidden F L) (two : deg (outer F L) z = 2) (n : (outer F L).card = 2)
    (many : ∀ a ∈ L, 3 ≤ r F L a) (other : ∃ x ∈ wants F L, x ≠ z)
    (H : Line → Fin 4) :
    ∃ R, PartialRows F L (combined F L p u H) R ∧
    (∃ i ∈ L, ∃ j ∈ L, i ≠ j ∧ marked R (i,z) ∧ marked R (j,z)) ∧
    ∀ x ∈ wants F L, x ≠ z → ∃ a, (a,x) ∈ E F L ∧ marked R (a,x) := by
  obtain ⟨b,hb,d,hd,bd,safe,i,hi,j,hj,ij⟩ := S.hiddenChoose lab hz two many other u H
  obtain ⟨inj,leaves⟩ := S.leafInk lab protect hz two n H
  choose! a ha good using leaves
  let W := (wants F L).erase z
  let f (x : Point) := middle p {z,x}
  let R (k : Point) : Board := univ.filter (fun t : Cell =>
    (t.1 ∈ W ∧ t.2 = f t.1 ∧ a t.1 = k) ∨ (t = (z,b) ∧ k = i) ∨ (t = (z,d) ∧ k = j))
  have read {k : Point} {t : Cell} (m : t ∈ R k) :
      (t.1 ∈ W ∧ t.2 = f t.1 ∧ a t.1 = k) ∨ (t = (z,b) ∧ k = i) ∨ (t = (z,d) ∧ k = j) :=
    (mem_filter.mp m).2
  have fresh (x) (m : x ∈ W) : x ≠ z := (mem_erase.mp m).1
  refine ⟨R,⟨?_,?_,?_,?_⟩,?_,?_⟩
  · intro k _ t mt
    rcases read mt with ⟨m,e,ek⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [← ek,e]
      exact S.hiddenValid (mem_filter.mp (mem_erase.mp m).2).1 (ha _ m) (good _ m)
    · exact S.hiddenValid hz hi hb
    · exact S.hiddenValid hz hj hd
  · intro k _ t mt v mv eq
    rcases read mt with ⟨m,e,_⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      rcases read mv with ⟨m',e',_⟩|⟨rfl,h⟩|⟨rfl,h⟩
    · exact Prod.ext eq (e.trans ((congrArg f eq).trans e'.symm))
    · exact (fresh _ m eq).elim
    · exact (fresh _ m eq).elim
    · exact (fresh _ m' eq.symm).elim
    · rfl
    · exact (ij h).elim
    · exact (fresh _ m' eq.symm).elim
    · exact (ij h.symm).elim
    · rfl
  · intro k _ t mt v mv eq
    rcases read mt with ⟨m,e,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;>
      rcases read mv with ⟨m',e',_⟩|⟨rfl,_⟩|⟨rfl,_⟩
    · exact Prod.ext (inj m m' (e.symm.trans (eq.trans e'))) eq
    · exact ((safe _ m).1 (eq.symm.trans e)).elim
    · exact ((safe _ m).2 (eq.symm.trans e)).elim
    · exact ((safe _ m').1 (eq.trans e')).elim
    · rfl
    · exact (bd eq).elim
    · exact ((safe _ m').2 (eq.trans e')).elim
    · exact (bd eq.symm).elim
    · rfl
  · intro k _ l _ t mt mv
    rcases read mt with ⟨m,_,e⟩|⟨rfl,e⟩|⟨rfl,e⟩ <;>
      rcases read mv with ⟨m',_,e'⟩|⟨h,e'⟩|⟨h,e'⟩
    · exact e.symm.trans e'
    · exact (fresh _ m (congrArg Prod.fst h)).elim
    · exact (fresh _ m (congrArg Prod.fst h)).elim
    · exact (fresh _ m' rfl).elim
    · exact e.trans e'.symm
    · exact (bd (Prod.mk.inj h).2).elim
    · exact (fresh _ m' rfl).elim
    · exact (bd (Prod.mk.inj h).2.symm).elim
    · exact e.trans e'.symm
  · exact ⟨i,(mem_sdiff.mp hi).1,j,(mem_sdiff.mp hj).1,ij,
      ⟨b,mem_filter.mpr ⟨mem_univ _,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩⟩,
      ⟨d,mem_filter.mpr ⟨mem_univ _,Or.inr (Or.inr ⟨rfl,rfl⟩)⟩⟩⟩
  · intro x hx ne
    have m : x ∈ W := mem_erase.mpr ⟨ne,hx⟩
    exact ⟨a x,(S.hiddenValid (mem_filter.mp hx).1 (ha x m) (good x m)).1,
      f x,mem_filter.mpr ⟨mem_univ _,Or.inl ⟨m,rfl,rfl⟩⟩⟩

theorem Quad.hiddenPair (S : Quad F L) {z : Point} (hz : z ∈ hidden F L)
    (two : deg (outer F L) z = 2) (n : (outer F L).card = 2)
    (many : ∀ a ∈ L, 3 ≤ r F L a) (other : ∃ x ∈ wants F L, x ≠ z) : Colorable F := by
  obtain ⟨p,u,lab,rb,protect⟩ := S.reserve many
  have low (x) : deg (outer F L) x ≤ 2 := by
    rcases S.doubleOnly n.le two.ge x with h|⟨_,h⟩ <;> omega
  obtain ⟨H,proper⟩ := triples4 (outer F L) (fun _ m => (mem_filter.mp m).2) low
  obtain ⟨R,q,marks,cut⟩ := S.hiddenBoard lab protect hz two n many other H
  refine S.twoWith q n.le two marks
    (fun _ m _ v ne touch => S.combine lab rb proper m v ne touch) ?_ ?_ cut
  · intro M _ i eq
    by_contra no
    change M ∉ outer F L at no
    rw [combined,ite_eq_right no] at eq
    exact away i _ _ _ _ eq.symm
  · intro a ha
    have := many a ha
    omega

end EFL13M33Three.QuadNine
