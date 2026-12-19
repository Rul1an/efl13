module
public import EFL13.M33Three.FlatCutCycle
@[expose] public section
namespace EFL13M33Three.Outside.Regular.FlatCut
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve
variable {Q : Family} {T A B : Line} {x y h : Fin 13}
variable {S : Family} {a b u v : Fin 13}

theorem apart {f : Line → Fin 6} {i j : Fin 6} (opt : Available S f A i)
    (miss : ¬ (A ∩ B).Nonempty) :
    Available (insert B S) (changeAt f B j) A i := by
  intro L hl hit
  have ne : L ≠ B := fun eq => miss (eq ▸ hit)
  simpa [changeAt,ne] using opt L ((mem_insert.mp hl).resolve_left ne) hit

def square (S : Family) (a b u v : Fin 13) : Family :=
  insert {v,a} (insert {u,v} (insert {b,u} (insert {a,b} S)))

theorem square_ok (ok : Six S) (ab : a ≠ b) (au : a ≠ u) (av : a ≠ v)
    (bu : b ≠ u) (bv : b ≠ v) (uv : u ≠ v)
    (da : (atPt S a).card ≤ 2) (db : (atPt S b).card ≤ 2)
    (du : (atPt S u).card ≤ 2) (dv : (atPt S v).card ≤ 2) :
    Six (square S a b u v) := by
  obtain ⟨f,hf⟩ := ok
  let opts (p q : Fin 13) : Palette := ((atPt S p ∪ atPt S q).image f)ᶜ
  have size {p q} (dp : (atPt S p).card ≤ 2) (dq : (atPt S q).card ≤ 2) :
      2 ≤ (opts p q).card := by
    unfold opts
    rw [card_compl,Fintype.card_fin]
    have := (card_image_le (f:=f) (s:=atPt S p ∪ atPt S q)).trans (card_union_le _ _)
    omega
  obtain ⟨i,hi,j,hj,k,hk,l,hl,ij,jk,kl,il⟩ :=
    cycle (size da db) (size db du) (size du dv) (size dv da)
  have allow {p q r} (h : r ∈ opts p q) : Available S f {p,q} r := free_pair (mem_compl.mp h)
  have op {p q r s : Fin 13} (pr : p ≠ r) (ps : p ≠ s) (qr : q ≠ r) (qs : q ≠ s) :
      ¬ (({p,q} : Line) ∩ {r,s}).Nonempty := by
    rintro ⟨w,hw⟩
    simp only [mem_inter,mem_insert,mem_singleton] at hw
    grind
  have f1 := paint_add hf (allow hi)
  have f2 := paint_add f1 ((allow hj).next ij)
  have f3 := paint_add f2 ((apart (allow hk) (op au.symm bu.symm av.symm bv.symm)).next jk)
  exact ⟨_,paint_add f3 ((apart ((allow hl).next il) (op bv.symm uv.symm ab au)).next kl)⟩
end EFL13M33Three.Outside.Regular.FlatCut
