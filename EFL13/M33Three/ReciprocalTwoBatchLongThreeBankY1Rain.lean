module
public import EFL13.M33Three.ReciprocalTwoBatchLongThreeBankY1RainPart0
public import EFL13.M33Three.ReciprocalTwoBatchLongThreeBankY1RainPart1
public import EFL13.M33Three.ReciprocalTwoBatchLongThreeBankY1RainPart2
public import EFL13.M33Three.ReciprocalTwoBatchLongThreeBankY1RainPart3
public import EFL13.M33Three.ReciprocalTwoBatchLongThreeBankY1RainPart4
public import EFL13.M33Three.ReciprocalTwoBatchLongThreeBankY1RainPart5
public import EFL13.M33Three.ReciprocalTwoBatchLongThreeBankY1RainPart6
public import EFL13.M33Three.ReciprocalTwoBatchLongThreeBankY1RainPart7
public import EFL13.M33Three.ReciprocalTwoBatchLongThreeBankY1RainPart8
public import EFL13.M33Three.ReciprocalTwoBatchLongThreeBankY1RainPart9
public import EFL13.M33Three.ReciprocalTwoBatchLongThreeBankY1RainPart10
public import EFL13.M33Three.ReciprocalTwoBatchLongThreeBankY1RainPart11
public import EFL13.M33Three.ReciprocalTwoBatchLongThreeBankY1RainPart12
public import EFL13.M33Three.ReciprocalTwoBatchLongThreeBankY1Words
@[expose] public section
namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint.ThreeY1.Rain
open LL Finset NineRows
open OddTwo.Small (colour)
open EFL13Geometry (Family)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option autoImplicit false
set_option exponentiation.threshold 4096
set_option Elab.async false

theorem bank : kit.RangeOK 0 1680 :=
  (kit.combine (kit.combine (kit.combine (kit.combine (kit.combine block0 (kit.combine block1 block2)) (kit.combine (kit.combine block3 block4) (kit.combine block5 block6))) (kit.combine (kit.combine (kit.combine block7 block8) (kit.combine block9 block10)) (kit.combine (kit.combine block11 block12) (kit.combine block13 block14)))) (kit.combine (kit.combine (kit.combine (kit.combine block15 block16) (kit.combine block17 block18)) (kit.combine (kit.combine block19 block20) (kit.combine block21 block22))) (kit.combine (kit.combine (kit.combine block23 block24) (kit.combine block25 block26)) (kit.combine (kit.combine block27 block28) (kit.combine block29 block30))))) (kit.combine (kit.combine (kit.combine (kit.combine block31 (kit.combine block32 block33)) (kit.combine (kit.combine block34 block35) (kit.combine block36 block37))) (kit.combine (kit.combine (kit.combine block38 block39) (kit.combine block40 block41)) (kit.combine (kit.combine block42 block43) (kit.combine block44 block45)))) (kit.combine (kit.combine (kit.combine (kit.combine block46 block47) (kit.combine block48 block49)) (kit.combine (kit.combine block50 block51) (kit.combine block52 block53))) (kit.combine (kit.combine (kit.combine block54 block55) (kit.combine block56 block57)) (kit.combine (kit.combine block58 block59) (kit.combine block60 block61))))))

theorem testAll (k : ℕ) : kit.testKey k = true :=
  kit.allOK bank (fun _ h => liveBound h) k

theorem liveUsable {k : ℕ} (h : live k = true) : Words.usable k = true :=
  kit.usableOf h (testAll k)

theorem fitLong {k i : ℕ} (hi : i < wide.length) (h : (b k).testBit i = true) :
    ok k (base wide[i]) := by
  rw [b,Nat.testBit_mod_two_pow,Bool.and_eq_true] at h
  have lim : 0 + i < kit.d := by
    change 0 + i < 780
    rw [wideSize] at hi
    omega
  apply Words.quick_sound (k:=k)
  apply kit.discharge (k:=k) wideEntered hi lim (testAll k)
  simpa only [bits,Nat.zero_add] using h.2

theorem fitShort {k i : ℕ} (hi : i < thirds.length) (h : (s k)[i]? = some true) :
    ok k (base thirds[i]) := by
  have lt : i < 498 := by rwa [thirdsSize] at hi
  have lim : i < (s k).length := by rwa [lengthS]
  rw [List.getElem?_eq_getElem lim,Option.some.injEq] at h
  have bound : 282 + i < kit.d := by
    change 282 + i < 780
    omega
  apply Words.quick_sound (k:=k)
  apply kit.discharge (k:=k) thirdsEntered hi bound (testAll k)
  simpa only [s,bits,List.getElem_map,List.getElem_range] using h

def atlasWith (cache : ℕ → ℕ)
    (correct : ∀ k, live k = true → cache k = tail 264 498 (b k) (s k)) :
    Squares.Atlas (base roots) wide := by
  refine RainShared.makeAtlas (m:=264) (n:=498) (thirds:=thirds) live b s ok
    thirdsSize coverThirds coverPrefix lengthS fitLong fitShort ?_ cache correct
  intro k hk
  obtain ⟨y,t,v,p,u⟩ := Words.atBit (k:=k) (liveUsable hk)
  exact ⟨Words.back k,colour (Words.ink k),0,p,y,t,v,u,fun _ h => h⟩

def atlas : Squares.Atlas (base roots) wide :=
  atlasWith (fun k => tail 264 498 (b k) (s k)) (fun _ _ => rfl)


end EFL13M33Three.QuadNine.OddThree.LongRows.Joint.ThreeY1.Rain
