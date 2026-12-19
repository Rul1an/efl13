module
public import EFL13.M33Three.NineNorm
public import EFL13.M33Three.NineLayer6
public import EFL13.M33Three.NineProjection
public import EFL13.M33Three.NineBook00
public import EFL13.M33Three.NineBook01
public import EFL13.M33Three.NineBook02
public import EFL13.M33Three.NineBook03
public import EFL13.M33Three.NineBook04
public import EFL13.M33Three.NineBook05
public import EFL13.M33Three.NineBook06
public import EFL13.M33Three.NineBook07
public import EFL13.M33Three.NineBook08
public import EFL13.M33Three.NineBook09
public import EFL13.M33Three.NineBook10
public import EFL13.M33Three.NineBook11
public import EFL13.M33Three.NineBook12
public import EFL13.M33Three.NineBook13
public import EFL13.M33Three.NineBook14
public import EFL13.M33Three.NineBook15
public import EFL13.M33Three.NineBook16
public import EFL13.M33Three.NineBook17
public import EFL13.M33Three.NineBook18
public import EFL13.M33Three.NineBook19
public import EFL13.M33Three.NineBook20
@[expose] public section
namespace EFL13M33Three.NineSplit
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars Outside Seven Rise
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def fillOK (s : List Nat) (d : Deck) :=
  (MaskCompletion.filled s).all (fun t =>
    s.contains t || t.testBit 10 || t.testBit 11 || t.testBit 12 ||
      ((d.drop 6).map Prod.fst).contains t)

def Catalogue (s : List Nat) :=
  ∃ (n : Nat) (d : Deck), (d.take 6).map Prod.fst = s ∧ fillOK s d = true ∧ Joint n d

theorem catalogue : ∀ s ∈ layer6, Catalogue s := by
  intro s hs
  simp only [layer6,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨55,D0.data,by decide +kernel,by decide +kernel,D0.all⟩
  · exact ⟨73,D1.data,by decide +kernel,by decide +kernel,D1.all⟩
  · exact ⟨57,D2.data,by decide +kernel,by decide +kernel,D2.all⟩
  · exact ⟨63,D3.data,by decide +kernel,by decide +kernel,D3.all⟩
  · exact ⟨83,D4.data,by decide +kernel,by decide +kernel,D4.all⟩
  · exact ⟨73,D5.data,by decide +kernel,by decide +kernel,D5.all⟩
  · exact ⟨79,D6.data,by decide +kernel,by decide +kernel,D6.all⟩
  · exact ⟨77,D7.data,by decide +kernel,by decide +kernel,D7.all⟩
  · exact ⟨69,D8.data,by decide +kernel,by decide +kernel,D8.all⟩
  · exact ⟨73,D9.data,by decide +kernel,by decide +kernel,D9.all⟩
  · exact ⟨63,D10.data,by decide +kernel,by decide +kernel,D10.all⟩
  · exact ⟨75,D11.data,by decide +kernel,by decide +kernel,D11.all⟩
  · exact ⟨55,D12.data,by decide +kernel,by decide +kernel,D12.all⟩
  · exact ⟨55,D13.data,by decide +kernel,by decide +kernel,D13.all⟩
  · exact ⟨53,D14.data,by decide +kernel,by decide +kernel,D14.all⟩
  · exact ⟨61,D15.data,by decide +kernel,by decide +kernel,D15.all⟩
  · exact ⟨61,D16.data,by decide +kernel,by decide +kernel,D16.all⟩
  · exact ⟨59,D17.data,by decide +kernel,by decide +kernel,D17.all⟩
  · exact ⟨57,D18.data,by decide +kernel,by decide +kernel,D18.all⟩
  · exact ⟨55,D19.data,by decide +kernel,by decide +kernel,D19.all⟩
  · exact ⟨57,D20.data,by decide +kernel,by decide +kernel,D20.all⟩
theorem atlas {Q : Family} (lin : Linear Q)
    (t : count Q 3 = 13) {a b c : Fin 13} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    {T : Line} (eq : T = {a,b,c}) (ht : T ∈ tri Q)
    (da : degree Q a = 5) (db : degree Q b = 4) (dc : degree Q c = 4) :
    ∃ (s : List Nat) (σ : Equiv.Perm (Fin 13)), Fix σ a b c ∧
      permFamily σ (fixed9 Q T a) = decoded s ∧ Catalogue s := by
  obtain ⟨s,hs,σ,fix,move⟩ := norm layerOK6 lin t ab ac bc eq ht da db dc
  exact ⟨s,σ,fix,move,catalogue s hs⟩
end EFL13M33Three.NineSplit
