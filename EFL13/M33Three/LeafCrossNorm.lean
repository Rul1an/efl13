module
@[expose] public section
namespace EFL13M33Three.Cross.Norm
abbrev Kind := Bool × Bool × Bool × Bool
structure Sig where
  ab : Nat
  ac : Nat
  bc : Nat
  abc : Nat
  ad : Nat
  bd : Nat
  abd : Nat
  cd : Nat
  acd : Nat
  bcd : Nat
  abcd : Nat
  deriving DecidableEq

def Sig.total (s : Sig) :=
  (3 - (s.ab + s.ac + s.abc + s.ad + s.abd + s.acd + s.abcd)) +
  (3 - (s.ab + s.bc + s.abc + s.bd + s.abd + s.bcd + s.abcd)) +
  (3 - (s.ac + s.bc + s.abc + s.cd + s.acd + s.bcd + s.abcd)) +
  (3 - (s.ad + s.bd + s.abd + s.cd + s.acd + s.bcd + s.abcd)) +
  s.ab +
  s.ac +
  s.bc +
  s.abc +
  s.ad +
  s.bd +
  s.abd +
  s.cd +
  s.acd +
  s.bcd +
  s.abcd

def Sig.want (s : Sig) : Kind → Nat
  | (false,false,false,false) => 13 - s.total
  | (true,false,false,false) => (3 - (s.ab + s.ac + s.abc + s.ad + s.abd + s.acd + s.abcd))
  | (false,true,false,false) => (3 - (s.ab + s.bc + s.abc + s.bd + s.abd + s.bcd + s.abcd))
  | (true,true,false,false) => s.ab
  | (false,false,true,false) => (3 - (s.ac + s.bc + s.abc + s.cd + s.acd + s.bcd + s.abcd))
  | (true,false,true,false) => s.ac
  | (false,true,true,false) => s.bc
  | (true,true,true,false) => s.abc
  | (false,false,false,true) => (3 - (s.ad + s.bd + s.abd + s.cd + s.acd + s.bcd + s.abcd))
  | (true,false,false,true) => s.ad
  | (false,true,false,true) => s.bd
  | (true,true,false,true) => s.abd
  | (false,false,true,true) => s.cd
  | (true,false,true,true) => s.acd
  | (false,true,true,true) => s.bcd
  | (true,true,true,true) => s.abcd

def Sig.ok (s : Sig) :=
  decide (s.ab + s.abc + s.abd + s.abcd ≤ 1) &&
  decide (s.ac + s.abc + s.acd + s.abcd ≤ 1) &&
  decide (s.bc + s.abc + s.bcd + s.abcd ≤ 1) &&
  decide (s.ad + s.abd + s.acd + s.abcd ≤ 1) &&
  decide (s.bd + s.abd + s.bcd + s.abcd ≤ 1) &&
  decide (s.cd + s.acd + s.bcd + s.abcd ≤ 1) &&
  decide (s.ab + s.ac + s.abc + s.ad + s.abd + s.acd + s.abcd ≤ 3) &&
  decide (s.ab + s.bc + s.abc + s.bd + s.abd + s.bcd + s.abcd ≤ 3) &&
  decide (s.ac + s.bc + s.abc + s.cd + s.acd + s.bcd + s.abcd ≤ 3) &&
  decide (s.ad + s.bd + s.abd + s.cd + s.acd + s.bcd + s.abcd ≤ 3) &&
  decide (s.total ≤ 11)

def Sig.mark (s : Sig) (z : Kind) :=
  decide (z ≠ (true,true,true,true)) && decide ((if z = (false,false,false,false) then 2 else 0) < s.want z)

def choices : List Nat := [0,1]
def all : List Sig :=
  choices.flatMap fun ab =>
  choices.flatMap fun ac =>
  choices.flatMap fun bc =>
  choices.flatMap fun abc =>
  choices.flatMap fun ad =>
  choices.flatMap fun bd =>
  choices.flatMap fun abd =>
  choices.flatMap fun cd =>
  choices.flatMap fun acd =>
  choices.flatMap fun bcd =>
  choices.flatMap fun abcd =>
  [⟨ab,ac,bc,abc,ad,bd,abd,cd,acd,bcd,abcd⟩]

def bank0 : List Sig := [
  ⟨0,0,0,0,0,0,0,0,0,0,1⟩,
  ⟨0,0,0,0,0,0,0,0,0,1,0⟩,
  ⟨0,0,0,0,0,0,0,0,1,0,0⟩,
  ⟨0,0,0,0,0,0,0,1,0,0,0⟩,
  ⟨0,0,0,0,0,0,1,0,0,0,0⟩,
  ⟨0,0,0,0,0,0,1,1,0,0,0⟩,
  ⟨0,0,0,0,0,1,0,0,0,0,0⟩,
  ⟨0,0,0,0,0,1,0,0,1,0,0⟩,
  ⟨0,0,0,0,0,1,0,1,0,0,0⟩,
  ⟨0,0,0,0,1,0,0,0,0,0,0⟩,
  ⟨0,0,0,0,1,0,0,0,0,1,0⟩,
  ⟨0,0,0,0,1,0,0,1,0,0,0⟩,
  ⟨0,0,0,0,1,1,0,0,0,0,0⟩,
  ⟨0,0,0,0,1,1,0,1,0,0,0⟩,
  ⟨0,0,0,1,0,0,0,0,0,0,0⟩,
  ⟨0,0,0,1,0,0,0,1,0,0,0⟩]

def bank1 : List Sig := [
  ⟨0,0,0,1,0,1,0,0,0,0,0⟩,
  ⟨0,0,0,1,0,1,0,1,0,0,0⟩,
  ⟨0,0,0,1,1,0,0,0,0,0,0⟩,
  ⟨0,0,0,1,1,0,0,1,0,0,0⟩,
  ⟨0,0,0,1,1,1,0,0,0,0,0⟩,
  ⟨0,0,0,1,1,1,0,1,0,0,0⟩,
  ⟨0,0,1,0,0,0,0,0,0,0,0⟩,
  ⟨0,0,1,0,0,0,0,0,1,0,0⟩,
  ⟨0,0,1,0,0,0,0,1,0,0,0⟩,
  ⟨0,0,1,0,0,0,1,0,0,0,0⟩,
  ⟨0,0,1,0,0,0,1,1,0,0,0⟩,
  ⟨0,0,1,0,0,1,0,0,0,0,0⟩,
  ⟨0,0,1,0,0,1,0,0,1,0,0⟩,
  ⟨0,0,1,0,0,1,0,1,0,0,0⟩,
  ⟨0,0,1,0,1,0,0,0,0,0,0⟩,
  ⟨0,0,1,0,1,0,0,1,0,0,0⟩]

def bank2 : List Sig := [
  ⟨0,0,1,0,1,1,0,0,0,0,0⟩,
  ⟨0,0,1,0,1,1,0,1,0,0,0⟩,
  ⟨0,1,0,0,0,0,0,0,0,0,0⟩,
  ⟨0,1,0,0,0,0,0,0,0,1,0⟩,
  ⟨0,1,0,0,0,0,0,1,0,0,0⟩,
  ⟨0,1,0,0,0,0,1,0,0,0,0⟩,
  ⟨0,1,0,0,0,0,1,1,0,0,0⟩,
  ⟨0,1,0,0,0,1,0,0,0,0,0⟩,
  ⟨0,1,0,0,0,1,0,1,0,0,0⟩,
  ⟨0,1,0,0,1,0,0,0,0,0,0⟩,
  ⟨0,1,0,0,1,0,0,0,0,1,0⟩,
  ⟨0,1,0,0,1,0,0,1,0,0,0⟩,
  ⟨0,1,0,0,1,1,0,0,0,0,0⟩,
  ⟨0,1,0,0,1,1,0,1,0,0,0⟩,
  ⟨0,1,1,0,0,0,0,0,0,0,0⟩,
  ⟨0,1,1,0,0,0,0,1,0,0,0⟩]

def bank3 : List Sig := [
  ⟨0,1,1,0,0,0,1,0,0,0,0⟩,
  ⟨0,1,1,0,0,0,1,1,0,0,0⟩,
  ⟨0,1,1,0,0,1,0,0,0,0,0⟩,
  ⟨0,1,1,0,0,1,0,1,0,0,0⟩,
  ⟨0,1,1,0,1,0,0,0,0,0,0⟩,
  ⟨0,1,1,0,1,0,0,1,0,0,0⟩,
  ⟨0,1,1,0,1,1,0,0,0,0,0⟩,
  ⟨0,1,1,0,1,1,0,1,0,0,0⟩,
  ⟨1,0,0,0,0,0,0,0,0,0,0⟩,
  ⟨1,0,0,0,0,0,0,0,0,1,0⟩,
  ⟨1,0,0,0,0,0,0,0,1,0,0⟩,
  ⟨1,0,0,0,0,0,0,1,0,0,0⟩,
  ⟨1,0,0,0,0,1,0,0,0,0,0⟩,
  ⟨1,0,0,0,0,1,0,0,1,0,0⟩,
  ⟨1,0,0,0,0,1,0,1,0,0,0⟩,
  ⟨1,0,0,0,1,0,0,0,0,0,0⟩]

def bank4 : List Sig := [
  ⟨1,0,0,0,1,0,0,0,0,1,0⟩,
  ⟨1,0,0,0,1,0,0,1,0,0,0⟩,
  ⟨1,0,0,0,1,1,0,0,0,0,0⟩,
  ⟨1,0,0,0,1,1,0,1,0,0,0⟩,
  ⟨1,0,1,0,0,0,0,0,0,0,0⟩,
  ⟨1,0,1,0,0,0,0,0,1,0,0⟩,
  ⟨1,0,1,0,0,0,0,1,0,0,0⟩,
  ⟨1,0,1,0,0,1,0,0,0,0,0⟩,
  ⟨1,0,1,0,0,1,0,0,1,0,0⟩,
  ⟨1,0,1,0,0,1,0,1,0,0,0⟩,
  ⟨1,0,1,0,1,0,0,0,0,0,0⟩,
  ⟨1,0,1,0,1,0,0,1,0,0,0⟩,
  ⟨1,0,1,0,1,1,0,0,0,0,0⟩,
  ⟨1,0,1,0,1,1,0,1,0,0,0⟩,
  ⟨1,1,0,0,0,0,0,0,0,0,0⟩,
  ⟨1,1,0,0,0,0,0,0,0,1,0⟩]

def bank5 : List Sig := [
  ⟨1,1,0,0,0,0,0,1,0,0,0⟩,
  ⟨1,1,0,0,0,1,0,0,0,0,0⟩,
  ⟨1,1,0,0,0,1,0,1,0,0,0⟩,
  ⟨1,1,0,0,1,0,0,0,0,0,0⟩,
  ⟨1,1,0,0,1,0,0,0,0,1,0⟩,
  ⟨1,1,0,0,1,0,0,1,0,0,0⟩,
  ⟨1,1,0,0,1,1,0,0,0,0,0⟩,
  ⟨1,1,0,0,1,1,0,1,0,0,0⟩,
  ⟨1,1,1,0,0,0,0,0,0,0,0⟩,
  ⟨1,1,1,0,0,0,0,1,0,0,0⟩,
  ⟨1,1,1,0,0,1,0,0,0,0,0⟩,
  ⟨1,1,1,0,0,1,0,1,0,0,0⟩,
  ⟨1,1,1,0,1,0,0,0,0,0,0⟩,
  ⟨1,1,1,0,1,0,0,1,0,0,0⟩,
  ⟨1,1,1,0,1,1,0,0,0,0,0⟩,
  ⟨1,1,1,0,1,1,0,1,0,0,0⟩]

def banks := [bank0,bank1,bank2,bank3,bank4,bank5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem exactBanks : all.filter Sig.ok = banks.flatten := by decide +kernel

theorem inBanks (s : Sig) (h : s.ok) : s ∈ banks.flatten := by
  rw [← exactBanks]
  refine List.mem_filter.mpr ⟨?_,h⟩
  have two (x : Nat) (hx : x ≤ 1) : x ∈ choices := by simp [choices]; omega
  simp only [Sig.ok,Bool.and_eq_true,decide_eq_true_eq] at h
  unfold all
  refine List.mem_flatMap.mpr ⟨s.ab,two _ (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨s.ac,two _ (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨s.bc,two _ (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨s.abc,two _ (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨s.ad,two _ (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨s.bd,two _ (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨s.abd,two _ (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨s.cd,two _ (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨s.acd,two _ (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨s.bcd,two _ (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨s.abcd,two _ (by omega),?_⟩
  exact List.mem_singleton.mpr rfl

def kinds : List Kind := [(false,false,false,false),(true,false,false,false),(false,true,false,false),(true,true,false,false),(false,false,true,false),(true,false,true,false),(false,true,true,false),(true,true,true,false),(false,false,false,true),(true,false,false,true),(false,true,false,true),(true,true,false,true),(false,false,true,true),(true,false,true,true),(false,true,true,true),(true,true,true,true)]

theorem memKinds (z : Kind) : z ∈ kinds := by
  rcases z with ⟨a,b,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

end EFL13M33Three.Cross.Norm
