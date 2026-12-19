module
public import EFL13.M33Three.ReciprocalTwoBatchOrFour
@[expose] public section

namespace EFL13M33Three.QuadNine.Walk10.Few.OrFour
open EFL13Geometry Finset Outside Batch
set_option maxHeartbeats 4200000

def part332 (D : Stripe3.Board) (roots : Rep) (R : List Rep) :=
  productCheck D.w (possible D) (possible D) (chosen D roots) R (rowMasks roots 2)

private def covers332 (D : Stripe3.Board) (roots : Rep) (r s : Rep) : Prop :=
  ∀ t ∈ rowMasks roots 2, ∃ k, (chosen D roots t).testBit k = true ∧
    (possible D r).testBit k = true ∧ (possible D s).testBit k = true

private theorem covers332.symm {D : Stripe3.Board} {roots r s : Rep}
    (h : covers332 D roots r s) : covers332 D roots s r := by
  intro t m
  obtain ⟨k,b,i,j⟩ := h t m
  exact ⟨k,b,j,i⟩

private theorem covers332.entry {D : Stripe3.Board} {roots : Rep}
    (ok : check roots D = true)
    (test : ∀ r ∈ rowMasks roots 3, ∀ s ∈ rowMasks roots 3, covers332 D roots r s) :
    Entry332 roots := by
  intro T A B C ls tr ra rb rc sa sb sc x y z
  obtain ⟨r,m,d⟩ := rowList ls tr ra x sa
  obtain ⟨s,n,e⟩ := rowList ls tr rb y sb
  obtain ⟨t,o,f⟩ := rowList ls tr rc z sc
  obtain ⟨k,b,i,j⟩ := test r m s n t o
  obtain ⟨g,w,l,v,u,h⟩ := extractSlim ls ok e f sb sc j b
  exact Ready332.ofSlimFree (by omega) g w (rowOK d i (fun _ q => l _ (sa q))) v u h

private theorem partOK332 {D : Stripe3.Board} {roots : Rep} {R : List Rep}
    (test : part332 D roots R = true) {r s : Rep} (m : r ∈ R) (n : s ∈ R) :
    covers332 D roots r s := by
  unfold part332 at test
  rw [same] at test
  exact fun _ t => Mersenne.productCheckOK test t m n

theorem threeRects332 {D : Stripe3.Board} {roots : Rep} (ok : check roots D = true)
    {A B C : List Rep} (split : rowMasks roots 3 = A ++ (B ++ C))
    (ab : part332 D roots (A ++ B) = true)
    (ac : part332 D roots (A ++ C) = true)
    (bc : part332 D roots (B ++ C) = true) : Entry332 roots := by
  apply covers332.entry ok
  intro r m s n
  simp only [split,List.mem_append] at m n
  rcases m with h|h|h <;> rcases n with k|k|k
  · exact partOK332 ab (by simp [h]) (by simp [k])
  · exact partOK332 ab (by simp [h]) (by simp [k])
  · exact partOK332 ac (by simp [h]) (by simp [k])
  · exact partOK332 ab (by simp [h]) (by simp [k])
  · exact partOK332 ab (by simp [h]) (by simp [k])
  · exact partOK332 bc (by simp [h]) (by simp [k])
  · exact partOK332 ac (by simp [h]) (by simp [k])
  · exact partOK332 bc (by simp [h]) (by simp [k])
  exact partOK332 bc (by simp [h]) (by simp [k])

namespace EflAux0303
/-- Encode two rows in one Rep with an explicit length. For unequal lists the
trailing rows of the longer list are repeated on the opposite axis. -/
def joint332 (r s : Rep) : Rep := r.length :: (r ++ s)
def first332 (u : Rep) := u.tail.take (u.headD 0)
def last332 (u : Rep) := u.tail.drop (u.headD 0)

def together332 : List Rep → List Rep → List Rep
  | [], s => s.map (fun x => joint332 x x)
  | r, [] => r.map (fun x => joint332 x x)
  | x :: r, y :: s => joint332 x y :: together332 r s

end EflAux0303
open EflAux0303 (joint332 first332 last332 together332)
private theorem includes332 (R S : List Rep) :
    (∀ x ∈ R, ∃ y, joint332 x y ∈ together332 R S) ∧
    (∀ y ∈ S, ∃ x, joint332 x y ∈ together332 R S) := by
  induction R generalizing S with
  | nil =>
    refine ⟨by simp,?_⟩
    intro y hy
    exact ⟨y,List.mem_map_of_mem hy⟩
  | cons x R ih =>
    cases S with
    | nil =>
      refine ⟨?_,by simp⟩
      intro y hy
      exact ⟨y,List.mem_map_of_mem hy⟩
    | cons y S =>
      rw [together332]
      constructor
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | m
        · exact ⟨y,List.mem_cons_self⟩
        obtain ⟨b,h⟩ := (ih S).1 a m
        exact ⟨b,List.mem_cons_of_mem _ h⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | m
      · exact ⟨x,List.mem_cons_self⟩
      obtain ⟨a,h⟩ := (ih S).2 b m
      exact ⟨a,List.mem_cons_of_mem _ h⟩

def cross332 (D : Stripe3.Board) (roots : Rep) (R S : List Rep) :=
  productCheck D.w (fun z => possible D (first332 z)) (fun z => possible D (last332 z))
    (chosen D roots) (together332 R S) (rowMasks roots 2)

private theorem crossOK332 {D : Stripe3.Board} {roots : Rep} {R S : List Rep}
    (test : cross332 D roots R S = true) {r s : Rep} (m : r ∈ R) (n : s ∈ S) :
    covers332 D roots r s := by
  unfold cross332 at test
  rw [same] at test
  obtain ⟨y,u⟩ := (includes332 R S).1 r m
  obtain ⟨x,v⟩ := (includes332 R S).2 s n
  intro t ht
  have p := Mersenne.productCheckOK test ht u v
  simpa [first332,last332,joint332] using p

theorem twoParts332 {D : Stripe3.Board} {roots : Rep} (ok : check roots D = true)
    {A B : List Rep} (split : rowMasks roots 3 = A ++ B)
    (aa : part332 D roots A = true) (bb : part332 D roots B = true)
    (ab : cross332 D roots A B = true) : Entry332 roots := by
  apply covers332.entry ok
  intro r m s n
  simp only [split,List.mem_append] at m n
  rcases m with m|m <;> rcases n with n|n
  · exact partOK332 aa m n
  · exact crossOK332 ab m n
  · exact (crossOK332 ab n m).symm
  exact partOK332 bb m n

end EFL13M33Three.QuadNine.Walk10.Few.OrFour
