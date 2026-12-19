module
public import EFL13.M33Three.QuadNinePin3321
public import EFL13.M33Three.QuadNineFieldUse
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer)
open EFL13Geometry (Family)
open EFLOuter (mask)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
namespace Six3321
open Field
def bank : List Pal := [(3582858516190848, 3582833838212448), (3582858520311168, 3582833887491168), (3582858519263328, 3582838118495328), (3582858517358688, 3582838117454688), (3582858517173888, 3582833838216288), (3582858516379008, 3582833870714208), (3582840803906688, 3582832814491488), (3582858516313728, 3582833839256928), (3582858520372608, 3582833887495008), (3582858250036608, 3582833870599008), (3582858516191328, 3582838116402528), (3582840802670208, 3582832497952608), (3582854507534208, 3582832332265008), (3582858548631168, 3582833838220368), (3582845366982528, 3582832278008928), (3582845362988928, 3582832245503328), (3582854489655168, 3582832332195168), (3582854224357248, 3582832330359648)]
def large : Sheet := [([3, 12, 48], 108061), ([3, 20, 40], 204460), ([3, 36, 24], 152910), ([5, 10, 48], 222387), ([5, 18, 40], 119257), ([5, 34, 24], 170709), ([9, 6, 48], 217838), ([9, 18, 36], 26855), ([9, 34, 20], 167350), ([17, 6, 40], 175477), ([17, 10, 36], 11753), ([17, 34, 12], 120611), ([33, 6, 24], 79259), ([33, 10, 20], 109402), ([33, 18, 12], 19262)]
def small : Sheet := [([3, 12], 126749), ([5, 10], 255923), ([9, 6], 220142), ([3, 20], 237294), ([5, 18], 260571), ([17, 6], 262007), ([3, 24], 261470), ([9, 18], 129783), ([17, 10], 159737), ([5, 24], 178909), ([9, 20], 245246), ([17, 12], 120619), ([6, 24], 262043), ([10, 20], 109402), ([18, 12], 31550), ([3, 36], 163182), ([5, 34], 252661), ([33, 6], 243195), ([3, 40], 229101), ([9, 34], 237495), ([33, 10], 256859), ([5, 40], 122841), ([9, 36], 158951), ([33, 12], 65342), ([6, 40], 196469), ([10, 36], 142825), ([34, 12], 120611), ([3, 48], 112349), ([17, 34], 251875), ([33, 18], 183230), ([5, 48], 222903), ([17, 36], 32237), ([33, 20], 244574), ([6, 48], 258798), ([18, 36], 162023), ([34, 20], 167926), ([9, 48], 258798), ([17, 40], 241013), ([33, 24], 98267), ([10, 48], 255155), ([18, 40], 259033), ([34, 24], 252629), ([12, 48], 128541), ([20, 40], 245420), ([36, 24], 152910)]

theorem checkedBank : bank.all (fun p => sound p && (label p.1 0 == 0)) = true := by decide +kernel
theorem checkedLarge : approved bank 0 large = true := by decide +kernel
theorem checkedSmall : approved bank 0 small = true := by decide +kernel
theorem allLarge : whole 3 large = true := by decide +kernel
theorem allSmall : whole 2 small = true := by decide +kernel
theorem covered : large.all (fun i => large.all (fun j => small.all
    (fun k => i.2 &&& j.2 &&& k.2 != 0))) = true := by decide +kernel

theorem align {Y H : Line} (sub : H ⊆ Y) (nine : Y.card = 9) (three : H.card = 3)
    {x : Point} (hx : x ∈ Y \ H) :
    ∃ σ : Point ↪ Point, Y.map σ = firstNine ∧ H.map σ ⊆ room 448 ∧
       (Y \ H).map σ ⊆ room 63 ∧ σ x = 0 := by
  obtain ⟨τ,b,h,r⟩ := splitNine sub nine three
  let e := (Equiv.swap (τ x) 0).toEmbedding
  have inside := r (mem_map_of_mem τ hx)
  have carry (v : Point) (hv : v ∈ room 63) :
      ∀ y : Point, (y ∈ firstNine → Equiv.swap v 0 y ∈ firstNine) ∧
        (y ∈ room 448 → Equiv.swap v 0 y ∈ room 448) ∧
        (y ∈ room 63 → Equiv.swap v 0 y ∈ room 63) := by
    intro y
    have zv : (0 : Point) ∈ room 63 := by decide +kernel
    have dis : Disjoint (room 448) (room 63) := by decide +kernel
    rw [Equiv.swap_apply_def]
    split
    · subst y
      exact ⟨fun _ => (mem_filter.mp zv).1,fun t => (disjoint_left.mp dis t hv).elim,fun _ => zv⟩
    split
    · subst y
      exact ⟨fun _ => (mem_filter.mp hv).1,fun t => (disjoint_left.mp dis t zv).elim,fun _ => hv⟩
    exact ⟨id,id,id⟩
  refine ⟨τ.trans e,?_,?_,?_,Equiv.swap_apply_left _ _⟩
  · apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hz
      exact (carry _ inside _).1 (b ▸ mem_map_of_mem τ hy)
    · rw [← b,card_map,card_map]
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hz
    exact (carry _ inside _).2.1 (h (mem_map_of_mem τ hy))
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hz
    exact (carry _ inside _).2.2 (r (mem_map_of_mem τ hy))

theorem choosePal {a b c : List ℕ × ℕ} (ha : a ∈ large) (hb : b ∈ large) (hc : c ∈ small) :
    ∃ j ∈ bank, allows 0 a.1 j = true ∧ allows 0 b.1 j = true ∧ allows 0 c.1 j = true := by
  have ne := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp covered a ha) b hb) c hc
  have yes : ∃ i, (a.2 &&& b.2 &&& c.2).testBit i = true := by
    by_contra! no
    apply (bne_iff_ne.mp ne)
    apply Nat.eq_of_testBit_eq
    intro i
    simpa using no i
  simp only [Nat.testBit_and,Bool.and_eq_true] at yes
  obtain ⟨i,⟨u,v⟩,w⟩ := yes
  obtain ⟨p,hp,x⟩ := hit (List.all_eq_true.mp checkedLarge a ha) u
  obtain ⟨q,hq,y⟩ := hit (List.all_eq_true.mp checkedLarge b hb) v
  obtain ⟨s,hs,z⟩ := hit (List.all_eq_true.mp checkedSmall c hc) w
  have := Option.some.inj (hq.symm.trans hp)
  subst q
  have := Option.some.inj (hs.symm.trans hp)
  subst s
  exact ⟨p,List.mem_of_getElem? hp,x,y,z⟩

end Six3321
open Six3321

theorem Order4.six3321 {F : Family} {L : Line} (T : Order4 F L) (S : Quad F L)
    (dis : ∀ M ∈ outer F L, ∀ N ∈ outer F L, M ≠ N → Disjoint M N)
    (form : T.form = (3,3,2,1)) (three : (hidden F L).card = 3) : Colorable F := by
  have shape := form
  simp only [Order4.form,Prod.mk.injEq] at shape
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (support (T.R 3)).card by
    rw [(T.edge S 3).card,shape.2.2.2];decide)
  have active : x ∈ outside L \ hidden F L :=
    mem_sdiff.mpr ⟨(T.edge S 3).subset hx,fun h => hidden_off h hx⟩
  obtain ⟨σ,base,hid,rest,pin⟩ := align (filter_subset _ _) S.nine three active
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
  obtain ⟨v,hv,mv⟩ := Field.locate (row 0) (sub 0) ((size 0).trans shape.1) allLarge
  obtain ⟨w,hw,mw⟩ := Field.locate (row 1) (sub 1) ((size 1).trans shape.2.1) allLarge
  obtain ⟨y,hy,my⟩ := Field.locate (row 2) (sub 2) ((size 2).trans shape.2.2.1) allSmall
  obtain ⟨j,hj,b0,b1,b2⟩ := choosePal hv hw hy
  have check := List.all_eq_true.mp checkedBank _ hj
  simp only [Field.sound,Bool.and_eq_true,beq_iff_eq] at check
  let p := label j.1
  have lab := label_ok check.1.1.1
  rw [← base] at lab
  have inj : Set.InjOn (p ∘ σ) (↑(outside L) : Set Point) :=
    fun _ hu _ hv eq => σ.injective (lab (mem_map_of_mem σ hu) (mem_map_of_mem σ hv) eq)
  have zero : (p ∘ σ) x = 0 := by rw [Function.comp_apply,pin];exact check.2
  apply T.pin3321Finish S dis form hx inj
  · rw [zero]
    exact (rootRain (u := 0) mv (Bool.and_eq_true _ _ |>.mp b0).1).pull
  · rw [zero]
    exact (rootRain (u := 0) mw (Bool.and_eq_true _ _ |>.mp b1).1).pull
  · rw [zero]
    exact (rootRain (u := 0) my (Bool.and_eq_true _ _ |>.mp b2).1).pull
  · intro e sub two hit
    have inside : e.map σ ⊆ room 448 := (map_subset_map.mpr sub).trans hid
    have g := genNine (show (e.map σ).card = 2 by rw [card_map,two]) inside
      (show room 448 ⊆ firstNine from filter_subset _ _)
    rw [show mask (room 448) = 448 by decide +kernel] at g
    have ne := bne_iff_ne.mp (List.all_eq_true.mp check.1.2 _ g)
    rw [tone_eq j.1 (inside.trans (filter_subset _ _)),middle_send] at ne
    exact ne (congrArg Fin.val (hit.trans zero))

end EFL13M33Three.QuadNine
