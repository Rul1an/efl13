module
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY0RainPart0
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY0RainPart1
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY0RainPart2
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY0RainPart3
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY0RainPart4
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY0Words
@[expose] public section
namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint.BankY0.Rain
open LL Finset NineRows
open OddTwo.Small (colour)
open EFL13Geometry (Family)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option Elab.async false

theorem bank : kit.RangeOK 0 1123 :=
  (kit.combine (kit.combine (kit.combine (kit.combine block0 (kit.combine block1 block2)) (kit.combine block3 (kit.combine block4 block5))) (kit.combine (kit.combine block6 (kit.combine block7 block8)) (kit.combine block9 (kit.combine block10 block11)))) (kit.combine (kit.combine (kit.combine block12 (kit.combine block13 block14)) (kit.combine block15 (kit.combine block16 block17))) (kit.combine (kit.combine block18 (kit.combine block19 block20)) (kit.combine (kit.combine block21 block22) (kit.combine block23 block24)))))

theorem testAll (k : ℕ) : kit.testKey k = true :=
  kit.allOK bank (fun _ h => liveBound h) k

theorem liveUsable {k : ℕ} (h : live k = true) : Words.usable k = true :=
  kit.usableOf h (testAll k)

theorem fitLong {k i : ℕ} (hi : i < wide.length) (h : (b k).testBit i = true) :
    ok k (base wide[i]) := by
  rw [b,Nat.testBit_mod_two_pow,Bool.and_eq_true] at h
  have lim : 0 + i < kit.d := by
    change 0 + i < 386
    rw [wideSize] at hi
    omega
  apply Words.quick_sound (k:=k)
  apply kit.discharge (k:=k) wideEntered hi lim (testAll k)
  simpa only [bits,Nat.zero_add] using h.2

theorem fitShort {k i : ℕ} (hi : i < thirds.length) (h : (s k)[i]? = some true) :
    ok k (base thirds[i]) := by
  have lt : i < 247 := by rwa [thirdsSize] at hi
  have lim : i < (s k).length := by rwa [lengthS]
  rw [List.getElem?_eq_getElem lim,Option.some.injEq] at h
  have bound : 139 + i < kit.d := by
    change 139 + i < 386
    omega
  apply Words.quick_sound (k:=k)
  apply kit.discharge (k:=k) thirdsEntered hi bound (testAll k)
  simpa only [s,bits,List.getElem_map,List.getElem_range] using h

def atlasWith (cache : ℕ → ℕ)
    (correct : ∀ k, live k = true → cache k = tail 90 247 (b k) (s k)) :
    Squares.Atlas (base roots) wide := by
  refine RainShared.makeAtlas (m:=90) (n:=247) (thirds:=thirds) live b s ok
    thirdsSize coverThirds coverPrefix lengthS fitLong fitShort ?_ cache correct
  intro k hk
  obtain ⟨y,t,v,p,u⟩ := Words.atBit (k:=k) (liveUsable hk)
  exact ⟨Words.back k,colour (Words.ink k),0,p,y,t,v,u,fun _ h => h⟩

def atlas : Squares.Atlas (base roots) wide :=
  atlasWith (fun k => tail 90 247 (b k) (s k)) (fun _ _ => rfl)


end EFL13M33Three.QuadNine.OddThree.LongRows.Joint.BankY0.Rain
