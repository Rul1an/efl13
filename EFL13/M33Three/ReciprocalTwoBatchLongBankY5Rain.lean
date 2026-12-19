module
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY5RainPart0
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY5RainPart1
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY5RainPart2
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY5RainPart3
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY5RainPart4
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY5RainPart5
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY5RainPart6
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY5RainPart7
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY5RainPart8
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY5Words
@[expose] public section
namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint.BankY5.Rain
open LL Finset NineRows
open OddTwo.Small (colour)
open EFL13Geometry (Family)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option Elab.async false

theorem bank : kit.RangeOK 0 753 :=
  (kit.combine (kit.combine (kit.combine (kit.combine (kit.combine block0 block1) (kit.combine block2 (kit.combine block3 block4))) (kit.combine (kit.combine block5 block6) (kit.combine block7 (kit.combine block8 block9)))) (kit.combine (kit.combine (kit.combine block10 block11) (kit.combine block12 (kit.combine block13 block14))) (kit.combine (kit.combine block15 block16) (kit.combine block17 (kit.combine block18 block19))))) (kit.combine (kit.combine (kit.combine (kit.combine block20 block21) (kit.combine block22 (kit.combine block23 block24))) (kit.combine (kit.combine block25 block26) (kit.combine block27 (kit.combine block28 block29)))) (kit.combine (kit.combine (kit.combine block30 block31) (kit.combine block32 (kit.combine block33 block34))) (kit.combine (kit.combine block35 (kit.combine block36 block37)) (kit.combine block38 (kit.combine block39 block40))))))

theorem testAll (k : ℕ) : kit.testKey k = true :=
  kit.allOK bank (fun _ h => liveBound h) k

theorem liveUsable {k : ℕ} (h : live k = true) : Words.usable k = true :=
  kit.usableOf h (testAll k)

theorem fitLong {k i : ℕ} (hi : i < wide.length) (h : (b k).testBit i = true) :
    ok k (base wide[i]) := by
  rw [b,Nat.testBit_mod_two_pow,Bool.and_eq_true] at h
  have lim : 0 + i < kit.d := by
    change 0 + i < 385
    rw [wideSize] at hi
    omega
  apply Words.quick_sound (k:=k)
  apply kit.discharge (k:=k) wideEntered hi lim (testAll k)
  simpa only [bits,Nat.zero_add] using h.2

theorem fitShort {k i : ℕ} (hi : i < thirds.length) (h : (s k)[i]? = some true) :
    ok k (base thirds[i]) := by
  have lt : i < 256 := by rwa [thirdsSize] at hi
  have lim : i < (s k).length := by rwa [lengthS]
  rw [List.getElem?_eq_getElem lim,Option.some.injEq] at h
  have bound : 129 + i < kit.d := by
    change 129 + i < 385
    omega
  apply Words.quick_sound (k:=k)
  apply kit.discharge (k:=k) thirdsEntered hi bound (testAll k)
  simpa only [s,bits,List.getElem_map,List.getElem_range] using h

def atlasWith (cache : ℕ → ℕ)
    (correct : ∀ k, live k = true → cache k = tail 117 256 (b k) (s k)) :
    Squares.Atlas (base roots) wide := by
  refine RainShared.makeAtlas (m:=117) (n:=256) (thirds:=thirds) live b s ok
    thirdsSize coverThirds coverPrefix lengthS fitLong fitShort ?_ cache correct
  intro k hk
  obtain ⟨y,t,v,p,u⟩ := Words.atBit (k:=k) (liveUsable hk)
  exact ⟨Words.back k,colour (Words.ink k),0,p,y,t,v,u,fun _ h => h⟩

def atlas : Squares.Atlas (base roots) wide :=
  atlasWith (fun k => tail 117 256 (b k) (s k)) (fun _ _ => rfl)


end EFL13M33Three.QuadNine.OddThree.LongRows.Joint.BankY5.Rain
