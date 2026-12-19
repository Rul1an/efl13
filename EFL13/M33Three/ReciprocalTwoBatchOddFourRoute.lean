module
public import EFL13.M33Three.ReciprocalTwoBatchOddGame
@[expose] public section
namespace EFL13M33Three.QuadNine.OddTwo.Small.Range.FourRoute
open Finset LL
open Tri (Rows)
open Stripe3 (Listed)
open Stripe3.Two (act)
open Stripe3.Two.Next (permutes permutes_ok)
open EFL13Geometry (Family)
open EFLOuter (mask mask_injective sortL)
set_option maxHeartbeats 3200000

def Sound (P : Bet → Word → Prop) : Prop :=
  ∀ v r, P v r → ∀ R, Row firstNine R → R ⊆ net firstNine root →
    Listed R (act v.2 r) → R.card = r.length →
    (make v.1.w v.1.pool v.1.pass).accepts 4 R

def rows (a : Word) (ns : List ℕ) :=
  (ns.flatMap matching).filter (fun w => w.all (fun e => !a.contains e))

def holes (a b c d : Word) : Bool :=
  a == [34,68,136,272] && sortL b == [36,66,144,264] && d == [] &&
  (sortL c == [12,96,384] || sortL c == [20,96,384] ||
   sortL c == [10,96,384] || sortL c == [18,96,384])

def Table (P : Bet → Word → Prop) (a : Word) (bs cs ds : List ℕ) : Prop :=
  ∀ b ∈ rows a bs, ∀ c ∈ rows a cs, ∀ d ∈ rows a ds,
    (∃ v : Bet, permutes roots v.2 = true ∧ P v a ∧ P v b ∧ P v c ∧ P v d) ∨
      holes a b c d = true

def Tables (P : Bet → Word → Prop) (a : Word) : Prop :=
  Table P a [1,2,3] [0,1,2] [0,1,2] ∧
  Table P a [3] [3] [0,1] ∧
  Table P a [4] [0,1,2] [0,1] ∧
  Table P a [4] [3] [0]

theorem trialSound : Sound (fun v r => trial v r = true) := by
  intro v r test R _ _ ls size
  exact permitOK v.1.pass v.1.nd ls (by rw [size]; exact test)

theorem rows_mem {A B : Family} {a b : Word} {ns : List ℕ}
    (la : Listed A a) (lb : Listed B b) (dis : Disjoint A B)
    (len : B.card ∈ ns) (m : b ∈ matching B.card) : b ∈ rows a ns := by
  refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨_,len,m⟩,List.all_eq_true.mpr ?_⟩
  intro e h
  simp only [Bool.not_eq_true',Bool.eq_false_iff]
  intro j
  have hm := List.mem_toFinset.mpr h
  have jm := List.mem_toFinset.mpr (List.contains_iff_mem.mp j)
  unfold Listed at la lb
  rw [← lb] at hm
  rw [← la] at jm
  obtain ⟨M,u,eq⟩ := mem_image.mp hm
  obtain ⟨N,v,f⟩ := mem_image.mp jm
  exact disjoint_left.mp dis v (mask_injective (eq.trans f.symm) ▸ u)

theorem sortedListed {A : Family} {x y : Word} (h : Listed A x)
    (eq : sortL x = y) : Listed A y ∧ x.length = y.length := by
  subst y
  unfold Listed at h
  have p := List.perm_insertionSort (· ≤ ·) x
  exact ⟨h.trans (List.toFinset_eq_of_perm _ _ p).symm,p.length_eq.symm⟩

theorem holesOK {A : Rows} {a b c d : Word}
    (size : (A 0).card = 4) (la : Listed (A 0) a)
    (lb : Listed (A 1) b) (lc : Listed (A 2) c)
    (sb : b.length = (A 1).card) (sc : c.length = (A 2).card)
    (sd : d.length = (A 3).card) (hit : holes a b c d = true) : FourHoles A := by
  simp only [holes,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at hit
  obtain ⟨⟨⟨rfl,eq⟩,rfl⟩,q⟩ := hit
  obtain ⟨b',bl⟩ := sortedListed lb eq
  have g : (A 1).card = 4 := sb.symm.trans bl
  have z : (A 3).card = 0 := sd.symm
  rcases q with ((u|u)|u)|u
  · obtain ⟨h,l⟩ := sortedListed lc u
    exact ⟨⟨size,g,sc.symm.trans l,z⟩,la,b',.inl h⟩
  · obtain ⟨h,l⟩ := sortedListed lc u
    exact ⟨⟨size,g,sc.symm.trans l,z⟩,la,b',.inr (.inl h)⟩
  · obtain ⟨h,l⟩ := sortedListed lc u
    exact ⟨⟨size,g,sc.symm.trans l,z⟩,la,b',.inr (.inr (.inl h))⟩
  obtain ⟨h,l⟩ := sortedListed lc u
  exact ⟨⟨size,g,sc.symm.trans l,z⟩,la,b',.inr (.inr (.inr h))⟩

theorem select {P : Bet → Word → Prop} {a : Word} (h : Tables P a) {b c d : ℕ}
    (ab : b ≤ 4) (bc : c ≤ b) (cd : d ≤ c)
    (lo : 7 ≤ 4+b+c+d) (hi : 4+b+c+d ≤ 11) :
    ∃ bs cs ds, Table P a bs cs ds ∧ b ∈ bs ∧ c ∈ cs ∧ d ∈ ds := by
  obtain ⟨low,wide,high,last⟩ := h
  by_cases full : b = 4
  · by_cases mid : c = 3
    · exact ⟨_,_,_,last,by simp [full],by simp [mid],by simp; omega⟩
    refine ⟨_,_,_,high,by simp [full],?_,?_⟩ <;> simp <;> omega
  by_cases mid : c = 3
  · refine ⟨_,_,_,wide,?_,by simp [mid],?_⟩ <;> simp <;> omega
  refine ⟨_,_,_,low,?_,?_,?_⟩ <;> simp <;> omega

theorem singleFour {P : Bet → Word → Prop} (sound : Sound P)
    {a : Word} (len : a.length = 4) (h : Tables P a) : FirstRows 4 [a] := by
  rintro n lo hi A s size name m rep
  rw [List.mem_singleton] at m
  subst name
  have ab : (A 1).card ≤ (A 0).card := s.sorted (by decide : (0 : Fin 4) ≤ 1)
  have bc : (A 2).card ≤ (A 1).card := s.sorted (by decide : (1 : Fin 4) ≤ 2)
  have cd : (A 3).card ≤ (A 2).card := s.sorted (by decide : (2 : Fin 4) ≤ 3)
  have mass := s.mass
  unfold Tri.total at mass
  obtain ⟨_,_,_,test,bn,cn,dn⟩ := select h (show (A 1).card ≤ 4 by omega) bc cd (by omega) (by omega)
  obtain ⟨b,bm,lb,sb⟩ := located (s.matchings 1) (s.across 1) rfl
  obtain ⟨c,cm,lc,sc⟩ := located (s.matchings 2) (s.across 2) rfl
  obtain ⟨d,dm,ld,sd⟩ := located (s.matchings 3) (s.across 3) rfl
  rcases test b (rows_mem rep lb (s.apart 0 1 (by decide)) bn bm)
    c (rows_mem rep lc (s.apart 0 2 (by decide)) cn cm)
    d (rows_mem rep ld (s.apart 0 3 (by decide)) dn dm) with ⟨v,pm,i,j,k,l⟩|u
  · obtain ⟨σ,move,transport⟩ := permutes_ok listed pm
    obtain ⟨p,hp,e,eq⟩ := v.1.backed
    have std := s.move move.nine move.triples
    left
    refine ⟨p,hp,by omega,σ,move.nine,move.triples,?_⟩
    intro w
    rw [eq]
    rcases fourIdx w with rfl|rfl|rfl|rfl
    · exact sound _ _ i _ (std.matchings 0) (std.across 0) (transport rep)
        ((send_size σ (A 0)).trans (size.trans len.symm))
    · exact sound _ _ j _ (std.matchings 1) (std.across 1) (transport lb)
        ((send_size σ (A 1)).trans sb.symm)
    · exact sound _ _ k _ (std.matchings 2) (std.across 2) (transport lc)
        ((send_size σ (A 2)).trans sc.symm)
    exact sound _ _ l _ (std.matchings 3) (std.across 3) (transport ld)
      ((send_size σ (A 3)).trans sd.symm)
  exact .inr (holesOK size rep lb lc sb sc sd u)

theorem allFour {P : Bet → Word → Prop} (sound : Sound P)
    (check : ∀ a ∈ heads4, Tables P a) : FirstRows 4 heads4 := by
  intro n lo hi A s size a m rep
  have h : heads4.all (fun w => w.length == 4) = true := by decide +kernel
  have len : a.length = 4 := beq_iff_eq.mp (List.all_eq_true.mp h a m)
  exact singleFour sound len (check a m) n lo hi A s size a List.mem_cons_self rep

end EFL13M33Three.QuadNine.OddTwo.Small.Range.FourRoute
