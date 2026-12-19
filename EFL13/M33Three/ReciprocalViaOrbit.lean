module
public import EFL13.M33Three.ReciprocalOrbit
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10
open Finset EFLOuter
open EFL13Geometry (Family)
open Stripe3 (Listed marks_bit)
set_option maxHeartbeats 4800000

def orbitCheck (roots : Rep) (reps : List Rep) : List Rep → List ℕ → Bool
  | [], [] => true
  | x::xs, s::ss => orbitStep roots reps x s && orbitCheck roots reps xs ss
  | _, _ => false

theorem orbitMem {roots : Rep} {reps xs : List Rep} {ss : List ℕ} {r : Rep}
    (ok : orbitCheck roots reps xs ss = true) (m : r ∈ xs) :
    ∃ s, orbitStep roots reps r s = true := by
  induction xs generalizing ss with
  | nil => simp at m
  | cons x xs ih =>
    cases ss with
    | nil => simp [orbitCheck] at ok
    | cons s ss =>
      rw [orbitCheck,Bool.and_eq_true] at ok
      rcases List.mem_cons.mp m with rfl|u
      · exact ⟨s,ok.1⟩
      exact ih ok.2 u

theorem viaOrbit {roots : Rep} {reps : List Rep} {D : Stripe3.Board}
    {a b c : ℕ} {ss : List ℕ} (ok : check roots D = true)
    (cert : orbitCheck roots reps (Pool.grow roots (10-a) a 1023) ss = true)
    (test : Cover (reps.map (record D)) (Pool.pool roots D b) (Pool.pool roots D c)) :
    Entry roots a b c := by
  intro T A B C ls tr ra rb rc sa sb sc ab ac bc x y z
  have sm : a ≤ 10 := by
    have le := card_le_card ra.subset
    rw [ra.card,x,firstTen,card_map,card_univ,Fintype.card_fin] at le
    omega
  obtain ⟨r,m,eq⟩ := Pool.cover ls tr (10-a) a firstTen Subset.rfl
    (by rw [firstTen,card_map,card_univ,Fintype.card_fin];omega) A ra x sa
  rw [firstMask] at m
  obtain ⟨s,h⟩ := orbitMem cert m
  obtain ⟨σ,ten,lab,q,mq,matchq⟩ := orbitStepOK ls eq h
  have triples (M) (i : M ∈ send σ T) : M.card = 3 := by
    obtain ⟨N,n,rfl⟩ := mem_image.mp i
    rw [card_map,tr _ n]
  have sub {X : Family} (v : X ⊆ net firstTen T) :
      send σ X ⊆ net firstTen (send σ T) := by
    intro N n
    obtain ⟨M,h,rfl⟩ := mem_image.mp n
    have i := inNet_send σ (v h)
    rwa [ten] at i
  have matchA : Matches D (send σ A) (record D q) := by
    constructor
    · intro i
      rw [record,matchq,List.mem_toFinset]
      exact marks_bit q i
    · exact fun _ _ t valid => rowOK matchq t valid
    · exact fun _ t => (good (D:=D) (r:=q) t).1
  have rb' := rb.sendTo σ
  have rc' := rc.sendTo σ
  rw [ten] at rb' rc'
  obtain ⟨j,n,d⟩ := Pool.match_ticket D lab triples rb' (send_size σ B |>.trans y) (sub sb)
  obtain ⟨l,p,e⟩ := Pool.match_ticket D lab triples rc' (send_size σ C |>.trans z) (sub sc)
  have hit := test _ (List.mem_map.mpr ⟨q,mq,rfl⟩) j n l p
    (matchA.apart d (send_apart σ ab)) (matchA.apart e (send_apart σ ac)) (d.apart e (send_apart σ bc))
  have ex : ∃ k, ((record D q).2 &&& j.2 &&& l.2).testBit k = true := by
    by_contra! empty
    exact hit (Nat.eq_of_testBit_eq (fun k => by simp [empty k]))
  obtain ⟨k,hk⟩ := ex
  simp only [Nat.testBit_and,Bool.and_eq_true] at hk
  obtain ⟨g,w,f⟩ := colors lab ok (matchA.live k hk.1.1)
  have w' : Works (firstTen.map σ) (send σ T) g := by rw [ten]; exact w
  exact ⟨_,pullWorks w',pullRain (matchA.valid k g hk.1.1 (fun _ h => f _ (sub sa h))),
    pullRain (d.valid k g hk.1.2 (fun _ h => f _ (sub sb h))),
    pullRain (e.valid k g hk.2 (fun _ h => f _ (sub sc h)))⟩

end EFL13M33Three.QuadNine.Walk10
