module
public import EFL13.M33Three.QuadNineMarkResidual
public import EFL13.M33Three.QuadNineMarkLink
@[expose] public section
namespace EFL13M33Three.QuadNine
open Cells Finset LL EFL13Completion Walk8
open EFL13Geometry (Family count)
open EFL13M33Three.Vacancy (outer)
set_option maxHeartbeats 3200000
variable {F : Family} {L : Line}
def CoversRemaining := ∀ t ∈ lev5, t ≠ Stripe3.Z512.roots → Stripe3.FourPair.Cover t

theorem Quad.viaPair (S : Quad F L) {t : Rep} {σ : Point ↪ Point}
    (many : 11 ≤ (Anc F L).card) (shape : ∀ P : Order4 F L, Tail4432 P)
    (y : (outside L).map σ = firstNine)
    (ls : Stripe3.Listed (send σ (outer F L)) t) (bank : Stripe3.FourPair.Cover t) :
    Colorable F := by
  obtain ⟨P⟩ := S.order
  let R (i : Fin 4) := send σ (P.R i)
  have rows (i : Fin 4) : Row firstNine (R i) := y ▸ (P.edge S i).sendTo σ
  have sub (i : Fin 4) : R i ⊆ net firstNine (send σ (outer F L)) := by
    intro e h
    obtain ⟨M,m,rfl⟩ := mem_image.mp h
    rw [← y]
    exact inNet_send σ (S.onRows P i m)
  have dis (i j : Fin 4) (ne : i ≠ j) := send_apart σ (P.apart S ne)
  have sz (i : Fin 4) : (R i).card = if i < 2 then 4 else if i = 2 then 3 else 2 := by
    unfold R
    rw [send_size,shape P i]
  obtain ⟨c,p,w,k,v⟩ := bank _ ls R rows sub dis sz
  rw [← y] at w v
  refine S.withEight many (pullWorks w) ?_ (pullVacant v)
  intro a ha
  have f := pullFits (k (P.index a))
  simpa only [Order4.R,P.back a ha] using f

theorem Quad.fiveViaPair (S : Quad F L) (total : count F 3 = 18)
    (n : (outer F L).card = 5) (banks : CoversRemaining) : Colorable F := by
  by_contra fail
  have sh := (S.only4432 total n fail).2
  obtain ⟨t,g,σ,y,lab⟩ := stage5 S _ (Subset.rfl : outer F L ⊆ outer F L) n
  have ls : Stripe3.Listed (send σ (outer F L)) t := by
    simpa only [Stripe3.Listed,reprOf,send,image_image,Function.comp_def] using lab
  have := S.tally
  by_cases e : t = Stripe3.Z512.roots
  · subst t
    exact fail (S.viaMass (by decide : 6 ≤ 8) (by omega) y ls Stripe3.Mark512.solved)
  exact fail (S.viaPair (by omega) sh y ls (banks t g e))

theorem Quad.reduce37 (S : Quad F L) (total : count F 3 = 18)
    (banks : CoversRemaining) (six : (outer F L).card = 6 → Colorable F)
    (seven : (outer F L).card = 7 → Colorable F) : Colorable F := by
  by_contra fail
  rcases (S.window18 total fail).1 with ⟨five,_⟩|s|s
  · exact fail (S.fiveViaPair total five banks)
  · exact fail (six s)
  · exact fail (seven s)
end EFL13M33Three.QuadNine
