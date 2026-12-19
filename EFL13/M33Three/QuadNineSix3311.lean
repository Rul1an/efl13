module
public import EFL13.M33Three.QuadNineSix3321
public import EFL13.M33Three.QuadNineTwinLoad
@[expose] public section

namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer)
open EFL13Geometry (Family)
open EFLOuter (mask)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Six3311
open Field
def bank : List Pal := [(3582863101805328, 3582863135155728), (3582863100637488, 3582862615123488), (3582863700476688, 3582863702435088), (3582863420367888, 3582863184380688), (3582863101801488, 3582863135094288), (3582854241158928, 3582840920294928), (3582863687820048, 3582863687820048)]
def large : Sheet := [([3, 12, 48], 51), ([3, 20, 40], 70), ([3, 36, 24], 42), ([5, 10, 48], 13), ([5, 18, 40], 83), ([5, 34, 24], 105), ([9, 6, 48], 90), ([9, 18, 36], 53), ([9, 34, 20], 60), ([17, 6, 40], 53), ([17, 10, 36], 19), ([17, 34, 12], 93), ([33, 6, 24], 35), ([33, 10, 20], 86), ([33, 18, 12], 46)]

def good (p : Pal) (z : ℕ) :=
  rootCheck p.1 0 [3] && rootCheck p.1 0 [z] &&
  decide (8 ≤ nbits (holes p.1 p.2 0 [3] ||| holes p.1 p.2 0 [z]))

theorem checkedBank : bank.all (fun p => sound p && good p 5 && good p 12) = true := by
  decide +kernel
theorem checkedLarge : approved bank 0 large = true := by decide +kernel
theorem allLarge : whole 3 large = true := by decide +kernel
theorem covered : large.all (fun i => large.all (fun j => i.2 &&& j.2 != 0)) = true := by
  decide +kernel

theorem choosePal {a b : List ℕ × ℕ} (ha : a ∈ large) (hb : b ∈ large) :
    ∃ j ∈ bank, allows 0 a.1 j = true ∧ allows 0 b.1 j = true := by
  have ne := List.all_eq_true.mp (List.all_eq_true.mp covered a ha) b hb
  have yes : ∃ i, (a.2 &&& b.2).testBit i = true := by
    by_contra! no
    apply (bne_iff_ne.mp ne)
    apply Nat.eq_of_testBit_eq
    intro i
    simpa using no i
  simp only [Nat.testBit_and,Bool.and_eq_true] at yes
  obtain ⟨i,u,v⟩ := yes
  obtain ⟨p,hp,x⟩ := hit (List.all_eq_true.mp checkedLarge a ha) u
  obtain ⟨q,hq,y⟩ := hit (List.all_eq_true.mp checkedLarge b hb) v
  have := Option.some.inj (hq.symm.trans hp)
  subst q
  exact ⟨p,List.mem_of_getElem? hp,x,y⟩

private def Fit (Y H : Line) (σ : Point ↪ Point) :=
  Y.map σ = firstNine ∧ H.map σ ⊆ room 448 ∧ (Y \ H).map σ ⊆ room 63

variable {Y H : Line} {σ : Point ↪ Point}

private theorem place (ok : Fit Y H σ) {x z : Point} (hx : x ∈ Y \ H) (hz : z ∈ room 63) :
    ∃ τ : Point ↪ Point, Fit Y H τ ∧ τ x = z ∧ ∀ y, x ≠ y → σ y ≠ z → τ y = σ y := by
  let e := (Equiv.swap (σ x) z).toEmbedding
  have inside := ok.2.2 (mem_map_of_mem σ hx)
  have carry (y : Point) :
      (y ∈ firstNine → Equiv.swap (σ x) z y ∈ firstNine) ∧
      (y ∈ room 448 → Equiv.swap (σ x) z y ∈ room 448) ∧
      (y ∈ room 63 → Equiv.swap (σ x) z y ∈ room 63) := by
    have d : Disjoint (room 448) (room 63) := by decide +kernel
    rw [Equiv.swap_apply_def]
    split
    · subst y
      exact ⟨fun _ => (mem_filter.mp hz).1,fun t => (disjoint_left.mp d t inside).elim,fun _ => hz⟩
    split
    · subst y
      exact ⟨fun _ => (mem_filter.mp inside).1,fun t => (disjoint_left.mp d t hz).elim,fun _ => inside⟩
    exact ⟨id,id,id⟩
  refine ⟨σ.trans e,⟨?_,?_,?_⟩,Equiv.swap_apply_left _ _,?_⟩
  · apply eq_of_subset_of_card_le
    · intro w hw
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hw
      exact (carry _).1 (ok.1 ▸ mem_map_of_mem σ hy)
    · rw [← ok.1,card_map,card_map]
  · intro w hw
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hw
    exact (carry _).2.1 (ok.2.1 (mem_map_of_mem σ hy))
  · intro w hw
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hw
    exact (carry _).2.2 (ok.2.2 (mem_map_of_mem σ hy))
  · intro y ne off
    exact Equiv.swap_apply_of_ne_of_ne (fun h => ne (σ.injective h.symm)) off

private theorem triple (sub : H ⊆ Y) (nine : Y.card = 9) (three : H.card = 3)
    {x y z : Point} (hx : x ∈ Y \ H) (hy : y ∈ Y \ H) (hz : z ∈ Y \ H)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    ∃ τ : Point ↪ Point, Fit Y H τ ∧ τ x = 0 ∧ τ y = 1 ∧ τ z = 2 := by
  obtain ⟨f,a,b,c,fx⟩ := Six3321.align sub nine three hx
  obtain ⟨g,fg,gy,keep⟩ := place (σ := f) (z := 1) ⟨a,b,c⟩ hy (by decide +kernel)
  have gx := (keep x xy.symm (by rw [fx];decide)).trans fx
  obtain ⟨t,ft,tz,stay⟩ := place (z := 2) fg hz (by decide +kernel)
  exact ⟨t,ft,(stay x xz.symm (by rw [gx];decide)).trans gx,
    (stay y yz.symm (by rw [gy];decide)).trans gy,tz⟩

private theorem pair_at {C : Line} {x : Point} (two : C.card = 2) (hx : x ∈ C) :
    ∃ y, x ≠ y ∧ C = {x,y} := by
  obtain ⟨a,b,ne,rfl⟩ := card_eq_two.mp two
  rcases mem_insert.mp hx with rfl|e
  · exact ⟨b,ne,rfl⟩
  rw [mem_singleton.mp e]
  exact ⟨a,ne.symm,pair_comm _ _⟩

private theorem align (sub : H ⊆ Y) (nine : Y.card = 9) (three : H.card = 3)
    {C D : Line} (cs : C ⊆ Y \ H) (ds : D ⊆ Y \ H) (ct : C.card = 2) (dt : D.card = 2)
    (ne : C ≠ D) : ∃ τ : Point ↪ Point, Fit Y H τ ∧ C.map τ = {0,1} ∧
      (D.map τ = {0,2} ∨ D.map τ = {2,3}) := by
  by_cases d : Disjoint C D
  · obtain ⟨x,y,xy,rfl⟩ := card_eq_two.mp ct
    obtain ⟨z,w,zw,rfl⟩ := card_eq_two.mp dt
    have off (i) (hi : i ∈ ({x,y} : Line)) (j) (hj : j ∈ ({z,w} : Line)) : i ≠ j :=
      fun e => disjoint_left.mp d hi (e.symm ▸ hj)
    obtain ⟨f,fit,fx,fy,fz⟩ := triple sub nine three (x := x) (y := y) (z := z)
      (cs (by simp)) (cs (by simp)) (ds (by simp)) xy (off _ (by simp) _ (by simp))
      (off _ (by simp) _ (by simp))
    obtain ⟨t,ft,tw,k⟩ := place (x := w) (z := 3) fit (ds (by simp)) (by decide +kernel)
    have tx := (k x (off x (by simp) w (by simp)).symm (by rw [fx];decide)).trans fx
    have ty := (k y (off y (by simp) w (by simp)).symm (by rw [fy];decide)).trans fy
    have tz := (k z zw.symm (by rw [fz];decide)).trans fz
    exact ⟨t,ft,by simp [tx,ty],.inr (by simp [tz,tw])⟩
  obtain ⟨x,xc,xd⟩ := not_disjoint_iff.mp d
  obtain ⟨y,xy,rfl⟩ := pair_at ct xc
  obtain ⟨z,xz,rfl⟩ := pair_at dt xd
  obtain ⟨t,ft,tx,ty,tz⟩ := triple sub nine three (x := x) (y := y) (z := z)
    (cs xc) (cs (by simp)) (ds (by simp)) xy xz (fun e => ne (by rw [e]))
  exact ⟨t,ft,by simp [tx,ty],.inl (by simp [tx,tz])⟩

private theorem twoSlots {C D : Family} (c : Row firstNine C) (d : Row firstNine D)
    {j : Pal} (inv : backOK j.1 j.2 = true)
    (mc : C.image mask = [3].toFinset) {z : ℕ} (md : D.image mask = [z].toFinset)
    (ok : good j z = true) :
    Rainbow (label j.1) 0 C ∧ Rainbow (label j.1) 0 D ∧
    8 ≤ (free firstNine (label j.1) 0 C ∪ free firstNine (label j.1) 0 D).card := by
  simp only [good,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨a,b⟩,le⟩ := ok
  refine ⟨rootRain mc a,rootRain md b,le.trans (nbits_le ?_)⟩
  intro x hx bit
  rw [Nat.testBit_or,Bool.or_eq_true] at bit
  exact mem_union.mpr (bit.imp (hole_free (v := 0) inv c mc hx) (hole_free (v := 0) inv d md hx))

end Six3311

open Six3311
theorem Order4.six3311 {F : Family} {L : Line} (T : Order4 F L) (S : Quad F L)
    (dis : ∀ M ∈ outer F L, ∀ N ∈ outer F L, M ≠ N → Disjoint M N)
    (form : T.form = (3,3,1,1)) (three : (hidden F L).card = 3) : Colorable F := by
  simp only [Order4.form,Prod.mk.injEq] at form
  obtain ⟨a,b,c,d⟩ := form
  obtain ⟨C,c0⟩ := card_eq_one.mp c
  obtain ⟨D,d0⟩ := card_eq_one.mp d
  have cm : C ∈ T.R 2 := by rw [c0];simp
  have dm : D ∈ T.R 3 := by rw [d0];simp
  have active (i : Fin 4) (e : Line) (m : e ∈ T.R i) : e ⊆ outside L \ hidden F L :=
    fun x hx => mem_sdiff.mpr ⟨(T.edge S i).inside e m hx,fun h =>
      hidden_off (a := (T.anchor i).val) h (mem_biUnion.mpr ⟨e,m,hx⟩)⟩
  have ne : C ≠ D := fun e => disjoint_left.mp (T.apart S (by decide : (2 : Fin 4) ≠ 3)) cm
    (e.symm ▸ dm)
  obtain ⟨σ,⟨base,hid,rest⟩,mapC,mapD⟩ := Six3311.align (filter_subset _ _) S.nine three
    (active 2 _ cm) (active 3 _ dm) ((T.edge S 2).size _ cm) ((T.edge S 3).size _ dm) ne
  let R (i : Fin 4) := send σ (T.R i)
  have row (i) : Row firstNine (R i) := base ▸ (T.edge S i).sendTo σ
  have sub (i) : support (R i) ⊆ room 63 := by
    intro u hu
    have mem := (row i).subset hu
    rw [← base] at mem
    obtain ⟨y,hy,rfl⟩ := mem_map.mp mem
    have r := (support_send σ (T.R i) y).mp hu
    exact rest (mem_map_of_mem σ (mem_sdiff.mpr ⟨hy,fun h => hidden_off h r⟩))
  have size (i) : (R i).card = (T.R i).card := send_size σ _
  obtain ⟨v,hv,mv⟩ := Field.locate (row 0) (sub 0) ((size 0).trans a) allLarge
  obtain ⟨w,hw,mw⟩ := Field.locate (row 1) (sub 1) ((size 1).trans b) allLarge
  obtain ⟨j,hj,b0,b1⟩ := choosePal hv hw
  have check := List.all_eq_true.mp checkedBank _ hj
  simp only [Field.sound,Bool.and_eq_true] at check
  obtain ⟨⟨⟨⟨packed,inv⟩,safe⟩,g5⟩,g12⟩ := check
  let p := label j.1
  have lab0 := label_ok packed
  rw [← base] at lab0
  have lab : Set.InjOn (p ∘ σ) (↑(outside L) : Set Point) :=
    fun _ hu _ hv eq => σ.injective (lab0 (mem_map_of_mem σ hu) (mem_map_of_mem σ hv) eq)
  have mc : (R 2).image mask = [3].toFinset := by
    simp only [R,c0,send,image_singleton,mapC]
    decide +kernel
  have slots : Rainbow p 0 (R 2) ∧ Rainbow p 0 (R 3) ∧
      8 ≤ (free firstNine p 0 (R 2) ∪ free firstNine p 0 (R 3)).card := by
    rcases mapD with h|h
    · refine twoSlots (row 2) (row 3) inv mc ?_ g5
      simp only [R,d0,send,image_singleton,h]
      decide +kernel
    · refine twoSlots (row 2) (row 3) inv mc ?_ g12
      simp only [R,d0,send,image_singleton,h]
      decide +kernel
  obtain ⟨r2,r3,both⟩ := slots
  unfold R at both
  rw [← base,free_send,free_send,← map_union,card_map] at both
  have rain (i : Fin 4) : Rainbow (p ∘ σ) 0 (T.R i) := by
    rcases (by decide : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) i with rfl|rfl|rfl|rfl
    · exact (rootRain (u := 0) mv (Bool.and_eq_true _ _ |>.mp b0).1).pull
    · exact (rootRain (u := 0) mw (Bool.and_eq_true _ _ |>.mp b1).1).pull
    · exact r2.pull
    exact r3.pull
  have protect (e : Line) (sub : e ⊆ hidden F L) (two : e.card = 2) : middle (p ∘ σ) e ≠ 0 := by
    intro hit
    have inside : e.map σ ⊆ room 448 := (map_subset_map.mpr sub).trans hid
    have g := genNine (show (e.map σ).card = 2 by rw [card_map,two]) inside
      (show room 448 ⊆ firstNine from filter_subset _ _)
    rw [show mask (room 448) = 448 by decide +kernel] at g
    have diff := bne_iff_ne.mp (List.all_eq_true.mp safe _ g)
    rw [tone_eq j.1 (inside.trans (filter_subset _ _)),middle_send] at diff
    exact diff (congrArg Fin.val hit)
  have rb (i : Point) (hi : i ∈ L) : Rainbow (p ∘ σ) 0 (pairsAt F L i) := by
    have v := rain (T.index i)
    unfold Order4.R at v
    rw [T.back i hi] at v
    exact v
  let H : Line → Fin 4 := fun _ => 0
  have proper : OutsideProper F L H := fun M m N n ne hit => (hit (dis M m N n ne)).elim
  obtain ⟨W,q,enough⟩ := T.twinLoad S a.ge b.ge c d lab both H
  obtain ⟨V,alt,offer⟩ := S.dispatch lab protect H
  obtain ⟨B,done,sizes,covered⟩ := q.superpose alt
  have quotaB : ∀ a ∈ L, 6 ≤ 2*r F L a + (B a).card :=
    fun a ha => (enough a ha).trans (Nat.add_le_add_left (sizes a ha) _)
  have cut : ∀ x ∈ wants F L, ∃ a, (a,x) ∈ E F L ∧ marked B (a,x) := by
    intro x hx
    obtain ⟨a,m,v⟩ := offer x hx
    obtain ⟨i,hi,b,hb⟩ := covered x a (mem_E.mp m).1 v
    exact ⟨i,(done.valid i hi (x,b) hb).1,b,hb⟩
  refine done.complete S.g S.hl (fun _ m _ n ne touch => S.combine lab rb proper m n ne touch)
    (filter_subset _ _) ?_ (S.tight done dis quotaB cut)
  intro M _ i eq
  by_contra no
  change M ∉ outer F L at no
  rw [combined,ite_eq_right no] at eq
  exact away i _ _ _ _ eq.symm

end EFL13M33Three.QuadNine
