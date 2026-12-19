module
public import EFL13.M33Three.Cost127Check
public import EFL13.M33Three.Cost127Keys
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Cost127
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve
variable {Q : Family} {T A B : Line} {x y h : Fin 13}

theorem in_hs (x : Point) (hx : high x) : x ∈ HS := by
  have t : ∀ x : Fin 13, 3 ≤ x.val → x.val ≤ 7 → x ∈ HS := by decide +kernel
  exact t x hx.1 hx.2

theorem certified (k : Key) (valid : k.Valid) (pick : Selector)
    (ok : sectionOK pick k.e k.a = true) : k.Routed := by
  rcases valid with ⟨_,_,b,c,i,j,h,l,ab,ac,bc,ia,ib,ja,jc,hb,hc,li,lj⟩
  have s := List.all_eq_true.mp ok _ (in_hs _ b)
  have t := List.all_eq_true.mp s _ (in_hs _ c)
  have u := List.all_eq_true.mp t _ (in_hs _ i)
  have w : complete pick (common k) = true := List.all_eq_true.mp u _ (in_hs _ j)
  have p : prefixOK (common k) = true := by simp [prefixOK,common,ab,ac,bc,ia,ib,ja,jc]
  rw [complete,p] at w
  simp only [Bool.not_true,Bool.false_eq_true,ite_false] at w
  cases a : pick (common k) with
  | some m => rw [a] at w; exact early (m:=m) w
  | none =>
    rw [a] at w
    have lhs : k.l ∈ LS := by rcases l with e|e|e <;> simp [e,LS]
    have w1 := List.all_eq_true.mp w _ (in_hs _ h)
    have w2 := List.all_eq_true.mp w1 _ lhs
    change (if !suffixOK k then true else
      match pick k with
      | some m => accepted k true m
      | none => false) = true at w2
    have su : suffixOK k = true := by
      simp only [suffixOK,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne]
      exact ⟨⟨⟨hb,hc⟩,or_iff_not_imp_left.mpr (fun z => li (not_not.mp z))⟩,
        or_iff_not_imp_left.mpr (fun z => lj (not_not.mp z))⟩
    rw [su] at w2
    cases r : pick k with
    | none => simp [r] at w2
    | some m =>
      rw [r] at w2
      exact accepted_ok (k:=k) (extra:=true) (m:=m) w2
end EFL13M33Three.Outside.Regular.Cost127
