module
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Finset.Sort
public import EFL13.M33Three.ExtraPaletteClique
public import EFL13.M33Three.TrianglePacked
@[expose] public section

namespace EFL13M33Three.Triangle.Packed
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars Outside ExtraPalette Finset

/-- All six pairs must share one palette if the four lines are physically compatible. -/
def quartetOK : Option Nat → Option Nat → Option Nat → Option Nat → Option Nat → Option Nat → Bool
  | some a, some b, some c, some d, some e, some f => a &&& b &&& c &&& d &&& e &&& f != 0
  | _,_,_,_,_,_ => true

private theorem packedBit (f : Plan → Bool) (ps : List Plan) (k : Fin ps.length) :
    (pack f ps).testBit k.val = f ps[k.val] := by
  induction ps with
  | nil => exact Fin.elim0 k
  | cons p tail ih =>
    obtain ⟨i,hi⟩ := k
    cases i with
    | zero => exact Nat.testBit_bit_zero _ _
    | succ i => exact (Nat.testBit_bit_succ _ _ _).trans (ih ⟨i,by simpa using hi⟩)

private theorem testMeet {n k : Nat} (bound : k<n) (ws : List Nat)
    (pass : ∀ w ∈ ws, w.testBit k=true) : (meetWords n ws).testBit k=true := by
  induction ws with
  | nil => simpa [meetWords,Nat.testBit_two_pow_sub_one] using bound
  | cons w tail ih =>
    change ((w &&& meetWords n tail).testBit k)=true
    rw [Nat.testBit_and,Bool.and_eq_true]
    exact ⟨pass w (.head _),ih (fun v h => pass v (.tail _ h))⟩

private theorem accepts_comm (xs : Array Nat) (i j : Nat) : accepts xs i j=accepts xs j i := by
  funext p
  simp only [accepts,Nat.and_comm xs[i]! xs[j]!,bne_comm (a:=chosen p i) (b:=chosen p j),
    Bool.and_comm (decide (chosen p i<13)) (decide (chosen p j<13))]

theorem solve_quartets {core : List Nat} (xs : Array Nat) (ps : List Plan) (m : Matrix)
    (cov : potential core=xs.toList) (ok : ∀ p ∈ ps, valid core xs p=true)
    (rows : ∀ i : Fin xs.size, checkRow xs ps m i=true)
    (hit : ∀ a b c d : Fin xs.size, a<b → b<c → c<d →
      quartetOK (entry m a b) (entry m a c) (entry m a d) (entry m b c) (entry m b d) (entry m c d)=true) :
    FamilySol 4 core := by
  apply solve_cliques xs ps cov ok
  intro I hI linI
  let f := I.orderEmbOfFin hI
  have up {i j : Fin 4} (lt : i<j) : f i<f j := f.strictMono lt
  have lin {i j : Fin 4} (lt : i<j) := linI (f i) (I.orderEmbOfFin_mem hI i)
    (f j) (I.orderEmbOfFin_mem hI j) (ne_of_lt (up lt))
  let word (i j : Fin 4) := pack (accepts xs (f i) (f j)) ps
  have cellEq {i j : Fin 4} (lt : i<j) : entry m (f i) (f j)=some (word i j) := by
    have eq := beq_iff_eq.mp (List.all_eq_true.mp (rows (f i)) _ (List.mem_range.mpr (f j).isLt))
    exact eq.trans (ite_eq_left (lin lt))
  have h := hit (f 0) (f 1) (f 2) (f 3) (up (by decide)) (up (by decide)) (up (by decide))
  rw [cellEq (show (0:Fin 4)<1 by decide),cellEq (show (0:Fin 4)<2 by decide),
      cellEq (show (0:Fin 4)<3 by decide),cellEq (show (1:Fin 4)<2 by decide),
      cellEq (show (1:Fin 4)<3 by decide),cellEq (show (2:Fin 4)<3 by decide)] at h
  obtain ⟨k,bit⟩ := Nat.exists_testBit_of_ne_zero (bne_iff_ne.mp h)
  simp only [Nat.testBit_and,Bool.and_eq_true] at bit
  have pair {i j : Fin 4} (lt : i<j) : (word i j).testBit k=true := by
    fin_cases i <;> fin_cases j <;> first | exact absurd lt (by decide) | exact bit.1.1.1.1.1 | exact bit.1.1.1.1.2 | exact bit.1.1.1.2 | exact bit.1.1.2 | exact bit.1.2 | exact bit.2
  have bounded : k<ps.length := by
    apply Classical.byContradiction
    intro hn
    have off : ∀ (ps : List Plan) (g : Plan → Bool) (j : Nat), ps.length≤j → (pack g ps).testBit j=false := by
      intro vals
      induction vals with
      | nil => simp [pack]
      | cons p tail ih =>
        intro g j hj
        cases j with
        | zero => simp at hj
        | succ j => exact (Nat.testBit_bit_succ _ _ _).trans (ih _ _ (by simpa using hj))
    exact Bool.noConfusion ((off _ _ _ (Nat.le_of_not_gt hn)).symm.trans bit.1.1.1.1.1)
  have both (i j : Fin 4) (ne : i≠j) : (accepts xs (f i) (f j)) ps[k]=true := by
    rw [← packedBit (accepts xs (f i) (f j)) ps ⟨k,bounded⟩]
    rcases lt_or_gt_of_ne ne with lt|lt
    · exact pair lt
    · rw [accepts_comm]; exact pair lt
  have liftIndex (v : Fin xs.size) (hv : v ∈ I) : ∃ i, f i=v :=
    ⟨(I.orderIsoOfFin hI).symm ⟨v,hv⟩,congrArg Subtype.val ((I.orderIsoOfFin hI).apply_symm_apply ⟨v,hv⟩)⟩
  let lives := I.toList.map (fun (v : Fin xs.size) => pack (fun p => decide (chosen p v<13)) ps)
  let pairs := I.toList.flatMap (fun (v : Fin xs.size) => (I.toList.filter (fun u => u != v)).map (fun (w : Fin xs.size) => pack (accepts xs v w) ps))
  refine ⟨lives++pairs,?_,?_,?_⟩
  · have allBits : ∀ w ∈ lives++pairs, w.testBit k=true := by
      intro w hw
      rcases List.mem_append.mp hw with left|right
      · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp left
        obtain ⟨i,rfl⟩ := liftIndex v (mem_toList.mp hv)
        let j : Fin 4 := if i=0 then 1 else 0
        have ne : i≠j := by by_cases hi : i=0 <;> simp [j,hi]
        have h := both i j ne
        rw [packedBit _ ps ⟨k,bounded⟩]
        exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
      · obtain ⟨v,hv,hm⟩ := List.mem_flatMap.mp right
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hm
        obtain ⟨hum,diff⟩ := List.mem_filter.mp hu
        obtain ⟨i,rfl⟩ := liftIndex v (mem_toList.mp hv)
        obtain ⟨j,rfl⟩ := liftIndex u (mem_toList.mp hum)
        rw [packedBit _ ps ⟨k,bounded⟩]
        exact both _ _ (fun eq => bne_iff_ne.mp diff (congrArg f eq.symm))
    intro zero
    have b := testMeet bounded _ allBits
    simp [zero] at b
  · intro i hi
    exact List.mem_append_left _ (List.mem_map.mpr ⟨i,mem_toList.mpr hi,rfl⟩)
  · intro i hi j hj ne _
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨i,mem_toList.mpr hi,List.mem_map.mpr ⟨j,List.mem_filter.mpr
      ⟨mem_toList.mpr hj,bne_iff_ne.mpr ne.symm⟩,rfl⟩⟩
end EFL13M33Three.Triangle.Packed
