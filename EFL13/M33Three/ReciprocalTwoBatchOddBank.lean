module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddBatchA
public import EFL13.M33Three.ReciprocalTwoBatchOddBatchB
public import EFL13.M33Three.ReciprocalTwoBatchOddBatchC
@[expose] public section
namespace EFL13M33Three.QuadNine.OddTwo.Small.Range
open Tri (Rows)
def bank : List Palette := [
  ⟨H0,7,robust0⟩,
  ⟨H1,7,robust1⟩,
  ⟨H2,8,robust2⟩,
  ⟨H3,7,robust3⟩,
  ⟨H4,7,robust4⟩,
  ⟨H5,7,robust5⟩,
  ⟨H6,7,robust6⟩,
  ⟨H7,7,robust7⟩,
  ⟨H8,7,robust8⟩,
  ⟨H9,7,robust9⟩,
  ⟨H10,7,robust10⟩,
  ⟨H11,7,robust11⟩]
theorem fromBank (cover : ∀ n : ℕ, 7 ≤ n → n ≤ 11 → ∀ A : Rows, Standard n A →
      (∃ p ∈ bank, Applies A n p) ∨ (LongCase A ∧ Nonempty (Plan firstNine root A))) :
    TwoTail := rangeCover bank cover
def rescueWord : ℕ := (recBits% 11 0x340a8048188708208c10815026033005049092022142484504a0840e608c09412424808910a212420608c014428450093110218420660ca148288500640c01581d)
open Finset LL
/-- The extra word swaps shades 0 and 2 in word 0. Only its last empty
    row needs any reserve. -/
def rescueCells : CellList := [(0,1),(1,5),(3,4),(6,8),(7,7)]
theorem rescueSafe : safe rescueWord rescueCells = true := by decide +kernel
def rescue := make rescueWord rescueCells rescueSafe
def Exception (A : Rows) := LongCase A ∧ ∃ σ : Point ↪ Point,
  firstNine.map σ = firstNine ∧ send σ root = root ∧
  ∀ i, Fits rescue.ink rescue.u (send σ (A i))

theorem Exception.plan {A : Rows} (h : Exception A) : Nonempty (Plan firstNine root A) := by
  obtain ⟨⟨a,b,c,d⟩,σ,sy,st,fits⟩ := h
  have empty : send σ (A 3) = ∅ := card_eq_zero.mp ((send_size σ (A 3)).trans d)
  let W (i : Fin 4) := if i=3 then rescue.pool else ∅
  have short {i : Fin 4} {z : Cell} (mem : z ∈ W i) : i = 3 ∧ z ∈ rescue.pool := by
    unfold W at mem
    split at mem
    · exact ⟨by assumption,mem⟩
    exact (notMem_empty _ mem).elim
  have good : Nonempty (Plan firstNine root (fun i => send σ (A i))) := by
    refine ⟨⟨rescue.ink,rescue.u,W,rescue.works,fits,?_,?_,?_,?_,?_⟩⟩
    · intro i z m
      obtain ⟨rfl,zp⟩ := short m
      obtain ⟨inside,nz,free⟩ := rescue.free z zp
      rw [empty]
      exact ⟨inside,nz,by simp [support],by simp,free⟩
    · have inj : Set.InjOn Prod.fst (↑rescue.pool : Set Cell) :=
        card_image_iff.mp (by decide +kernel)
      exact fun _ _ m _ n eq => inj (short m).2 (short n).2 eq
    · have inj : Set.InjOn Prod.snd (↑rescue.pool : Set Cell) :=
        card_image_iff.mp (by decide +kernel)
      exact fun _ _ m _ n eq => inj (short m).2 (short n).2 eq
    · exact fun _ _ _ m n => (short m).1.trans (short n).1.symm
    intro i
    rw [send_size]
    rcases fourIdx i with rfl|rfl|rfl|rfl
    · omega
    · omega
    · omega
    have cnt : (W 3).card = 5 := by change rescue.pool.card = 5;decide +kernel
    omega
  have lift : Nonempty (Plan (firstNine.map σ) (send σ root)
      (fun i => send σ (A i))) := by rw [sy,st];exact good
  obtain ⟨D⟩ := lift
  exact D.pull

/-- Only common palette selection remains, including the extra 4430 word. -/
def PaletteCover : Prop :=
  ∀ n : ℕ, 7 ≤ n → n ≤ 11 → ∀ A : Rows, Standard n A →
    (∃ p ∈ bank, Applies A n p) ∨ Exception A

theorem finish (h : PaletteCover) : TwoTail := by
  apply fromBank
  intro n lo hi A s
  exact (h n lo hi A s).imp_right (fun k => ⟨k.1,k.plan⟩)
end EFL13M33Three.QuadNine.OddTwo.Small.Range
