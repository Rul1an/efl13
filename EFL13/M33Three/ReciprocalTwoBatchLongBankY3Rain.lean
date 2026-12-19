module
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY3RainPart0
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY3RainPart1
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY3RainPart2
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY3RainPart3
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY3RainPart4
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY3RainPart5
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY3RainPart6
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY3Words
@[expose] public section
namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint.BankY3.Rain
open LL Finset NineRows
open OddTwo.Small (colour)
open EFL13Geometry (Family)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option Elab.async false

theorem bank : kit.RangeOK 0 805 :=
  (kit.combine (kit.combine (kit.combine (kit.combine (kit.combine block0 block1) (kit.combine block2 block3)) (kit.combine (kit.combine block4 block5) (kit.combine block6 block7))) (kit.combine (kit.combine (kit.combine block8 block9) (kit.combine block10 block11)) (kit.combine (kit.combine block12 block13) (kit.combine block14 block15)))) (kit.combine (kit.combine (kit.combine (kit.combine block16 block17) (kit.combine block18 block19)) (kit.combine (kit.combine block20 block21) (kit.combine block22 block23))) (kit.combine (kit.combine (kit.combine block24 block25) (kit.combine block26 block27)) (kit.combine (kit.combine block28 block29) (kit.combine block30 (kit.combine block31 block32))))))

theorem testAll (k : ℕ) : kit.testKey k = true :=
  kit.allOK bank (fun _ h => liveBound h) k

theorem liveUsable {k : ℕ} (h : live k = true) : Words.usable k = true :=
  kit.usableOf h (testAll k)

theorem fitLong {k i : ℕ} (hi : i < wide.length) (h : (b k).testBit i = true) :
    ok k (base wide[i]) := by
  rw [b,Nat.testBit_mod_two_pow,Bool.and_eq_true] at h
  have lim : 0 + i < kit.d := by
    change 0 + i < 382
    rw [wideSize] at hi
    omega
  apply Words.quick_sound (k:=k)
  apply kit.discharge (k:=k) wideEntered hi lim (testAll k)
  simpa only [bits,Nat.zero_add] using h.2

theorem fitShort {k i : ℕ} (hi : i < thirds.length) (h : (s k)[i]? = some true) :
    ok k (base thirds[i]) := by
  have lt : i < 255 := by rwa [thirdsSize] at hi
  have lim : i < (s k).length := by rwa [lengthS]
  rw [List.getElem?_eq_getElem lim,Option.some.injEq] at h
  have bound : 127 + i < kit.d := by
    change 127 + i < 382
    omega
  apply Words.quick_sound (k:=k)
  apply kit.discharge (k:=k) thirdsEntered hi bound (testAll k)
  simpa only [s,bits,List.getElem_map,List.getElem_range] using h

def atlasWith (cache : ℕ → ℕ)
    (correct : ∀ k, live k = true → cache k = tail 114 255 (b k) (s k)) :
    Squares.Atlas (base roots) wide := by
  refine RainShared.makeAtlas (m:=114) (n:=255) (thirds:=thirds) live b s ok
    thirdsSize coverThirds coverPrefix lengthS fitLong fitShort ?_ cache correct
  intro k hk
  obtain ⟨y,t,v,p,u⟩ := Words.atBit (k:=k) (liveUsable hk)
  exact ⟨Words.back k,colour (Words.ink k),0,p,y,t,v,u,fun _ h => h⟩

def atlas : Squares.Atlas (base roots) wide :=
  atlasWith (fun k => tail 114 255 (b k) (s k)) (fun _ _ => rfl)


end EFL13M33Three.QuadNine.OddThree.LongRows.Joint.BankY3.Rain
