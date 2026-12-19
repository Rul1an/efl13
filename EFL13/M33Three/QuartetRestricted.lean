module
public import EFL13.M33Three.QuartetOrbit
@[expose] public section
namespace EFL13M33Three.Triangle.Packed.Least.Restricted
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars Outside ExtraPalette Finset Lanes
abbrev Colour (core : List Nat) (xs : Array Nat) := ∀ D : Family, D.card=4 →
    D ⊆ decoded xs.toList → Linear D →
    ∀ P : Family, Linear P → (∀ L ∈ P, 2≤L.card) → decoded core ⊆ P →
    (∀ L ∈ P, 3≤L.card → L ∈ decoded core ∪ D) → Colorable P

theorem choose_pair {core : List Nat} {xs : Array Nat} 
    (fail : ¬ Colour core xs) : ∃ a b : Fin xs.size, First core xs a b := by
  classical
  unfold Colour at fail
  push Not at fail
  obtain ⟨D,num,sub,ld,P,lin,sz,inc,cover,h⟩ := fail
  have indexed (X : Line) (hx : X ∈ D) : ∃ i : Fin xs.size, pt xs i = X := by
    obtain ⟨t,ht,eq⟩ := mem_image.mp (sub hx)
    obtain ⟨i,hi,et⟩ := List.getElem_of_mem (List.mem_toFinset.mp ht)
    have bound : i<xs.size := by simpa using hi
    exact ⟨⟨i,bound⟩,by simpa [pt,getElem!_pos xs i bound] using (congrArg line et).trans eq⟩
  obtain ⟨X,hx,Y,hy,ne⟩ := one_lt_card.mp (show 1<D.card by omega)
  obtain ⟨i,ei⟩ := indexed X hx
  obtain ⟨j,ej⟩ := indexed Y hy
  have init : Bad core xs i j := ⟨D,num,sub,ld,ei.symm ▸ hx,ej.symm ▸ hy,
    by rw [ei,ej];exact ne,P,lin,sz,inc,cover,h⟩
  let A := univ.filter (fun x : Fin xs.size => ∃ y : Fin xs.size, Bad core xs x y)
  obtain ⟨a,ha,ma⟩ := exists_min_image A Fin.val ⟨i,mem_filter.mpr ⟨mem_univ _,j,init⟩⟩
  obtain ⟨v,hv⟩ := (mem_filter.mp ha).2
  let B := univ.filter (fun y : Fin xs.size => Bad core xs a y)
  obtain ⟨b,hb,mb⟩ := exists_min_image B Fin.val ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩⟩
  refine ⟨a,b,(mem_filter.mp hb).2,fun x y bad => ⟨ma x (mem_filter.mpr ⟨mem_univ _,y,bad⟩),?_⟩⟩
  intro eq
  rw [← eq] at bad
  exact mb y (mem_filter.mpr ⟨mem_univ _,bad⟩)

theorem restricted_paint {core : List Nat} (xs : Array Nat) (ps : List Plan)
    
    (ok : ∀ p ∈ ps, valid core xs p=true)
    (paint : ∀ g : Fin 4 ↪o Fin xs.size, First core xs (g 0) (g 1) →
      (∀ i j, i ≠ j → (line xs[(g i).val]! ∩ line xs[(g j).val]!).card≤1) →
      ∃ p ∈ ps, ∀ i j, i ≠ j → accepts xs (g i) (g j) p=true) :
    Colour core xs := by
  classical
  by_contra fail
  obtain ⟨a,b,first⟩ := choose_pair fail
  obtain ⟨D,num,sub,ld,ha,hb,diff,P,lin,sz,fixed,cover,impossible⟩ := first.1
  apply impossible
  have indexed (X : D) : ∃ i : Fin xs.size, line xs[i.val]! = X.val := by
    obtain ⟨t,ht,eq⟩ := mem_image.mp (sub X.property)
    obtain ⟨i,hi,et⟩ := List.getElem_of_mem (List.mem_toFinset.mp ht)
    have bound : i<xs.size := by simpa using hi
    exact ⟨⟨i,bound⟩,by simpa [getElem!_pos xs i bound] using (congrArg line et).trans eq⟩

  choose anyIdx anyPt using indexed
  let idx (X : D) : Fin xs.size :=
    if X.val=pt xs a then a else if X.val=pt xs b then b else anyIdx X
  have physical (X : D) : pt xs (idx X) = X.val := by
    unfold idx
    split
    · exact Eq.symm (by assumption)
    · split
      · exact Eq.symm (by assumption)
      · exact anyPt X
  have inj : Function.Injective idx := fun X Y h => Subtype.ext ((physical X).symm.trans (h ▸ physical Y))
  let I := univ.image idx
  have numI : I.card=4 := by simpa [I,card_image_of_injective _ inj] using num
  let g := I.orderEmbOfFin numI
  have points (i : Fin 4) : ∃ X : D, idx X=g i := by
    obtain ⟨X,_,eq⟩ := mem_image.mp (I.orderEmbOfFin_mem numI i)
    exact ⟨X,eq⟩
  have pre (X : D) : ∃ i, g i=idx X :=
    ⟨(I.orderIsoOfFin numI).symm ⟨idx X,mem_image_of_mem _ (mem_univ X)⟩,
      congrArg Subtype.val ((I.orderIsoOfFin numI).apply_symm_apply _)⟩

  have ia : idx ⟨_,ha⟩=a := by simp [idx]
  have ib : idx ⟨_,hb⟩=b := by simp [idx,diff.symm]
  obtain ⟨i,hi⟩ := pre ⟨_,ha⟩
  obtain ⟨j,hj⟩ := pre ⟨_,hb⟩
  rw [ia] at hi
  rw [ib] at hj
  have pair (x y : Fin 4) (ne : x≠y) : Bad core xs (g x) (g y) := by
    obtain ⟨X,hx⟩ := points x
    obtain ⟨Y,hy⟩ := points y
    rw [← hx,← hy]
    refine ⟨D,num,sub,ld,?_,?_,?_,P,lin,sz,fixed,cover,impossible⟩
    · rw [physical]; exact X.property
    · rw [physical]; exact Y.property
    · rw [physical,physical]
      exact fun e => ne (g.injective (hx.symm.trans ((congrArg idx (Subtype.ext e)).trans hy)))
  have a0 : g 0=a := by
    apply le_antisymm
    · rw [← hi]; exact g.monotone (Fin.zero_le _)
    · exact (first.2 _ _ (pair 0 1 (by decide))).1
  have b1 : g 1=b := by
    apply le_antisymm
    · rw [← hj]
      have nz : j ≠ 0 := by
        intro eq
        rw [eq,a0] at hj
        exact diff (by rw [hj])
      exact g.monotone (by omega)
    · exact (first.2 _ _ (pair 0 1 (by decide))).2 (by rw [a0])
  obtain ⟨p,hp,pairs⟩ := paint g (by rw [a0,b1]; exact first) (by
    intro i j ne
    obtain ⟨X,hx⟩ := points i
    obtain ⟨Y,hy⟩ := points j
    change (pt xs (g i) ∩ pt xs (g j)).card≤1
    rw [← hx,← hy,physical X,physical Y]
    exact ld _ X.property _ Y.property (fun e => ne (g.injective
      (hx.symm.trans ((congrArg idx (Subtype.ext e)).trans hy)))))
  have works (X Y : D) (ne : X≠Y) : accepts xs (idx X) (idx Y) p=true := by
    obtain ⟨i,ei⟩ := pre X
    obtain ⟨j,ej⟩ := pre Y
    rw [← ei,← ej]
    exact pairs _ _ (fun h => ne (inj (ei.symm.trans ((congrArg g h).trans ej))))
  have live (X : D) : decide (chosen p (idx X)<13)=true := by
    obtain ⟨i,ei⟩ := pre X
    let j : Fin 4 := if i=0 then 1 else 0
    have ne : i≠j := by by_cases h : i=0 <;> simp [j,h]
    have h := pairs i j ne
    rw [← ei]
    exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
  apply colour_of_words (ps:=[p]) (by simpa using ok p hp) idx physical [1] (by change meetWords 1 [1] ≠ 0; decide) _ _ lin sz fixed cover
  · intro X
    simp [pack,live X,Nat.bit]
  · intro X Y ne _
    simp [pack,works X Y ne,Nat.bit]
private theorem read_bit {α : Type} (f : α → Bool) (ps : List α) (k : Nat) :
    (pack f ps).testBit k = ((ps[k]?).map f).getD false := by
  induction ps generalizing k with
  | nil => simp [pack]
  | cons p tail ih =>
    cases k with
    | zero => exact Nat.testBit_bit_zero _ _
    | succ k => exact (Nat.testBit_bit_succ _ _ _).trans (ih k)

theorem restricted_matrix {core : List Nat} (xs : Array Nat) (ps : List Plan) (m : Matrix)
    
    (ok : ps.all (valid core xs)=true)
    (rows : ∀ i : Fin xs.size, checkRow xs ps m i=true)
    (hit : ∀ a b c d : Fin xs.size, a<b → b<c → c<d → First core xs a b →
      quartetOK (entry m a b) (entry m a c) (entry m a d) (entry m b c) (entry m b d) (entry m c d)=true) :
    Colour core xs := by
  apply restricted_paint xs ps (List.all_eq_true.mp ok)
  intro g first lin
  let word (i j : Fin 4) := pack (Triangle.accepts xs (g i) (g j)) ps
  have cellEq {i j : Fin 4} (lt : i<j) : entry m (g i) (g j)=some (word i j) := by
    have eq := beq_iff_eq.mp (List.all_eq_true.mp (rows (g i)) _ (List.mem_range.mpr (g j).isLt))
    exact eq.trans (ite_eq_left (lin i j (ne_of_lt lt)))
  have hh := hit (g 0) (g 1) (g 2) (g 3) (g.strictMono (by decide)) (g.strictMono (by decide)) (g.strictMono (by decide)) first
  rw [cellEq (show (0:Fin 4)<1 by decide),cellEq (show (0:Fin 4)<2 by decide),
      cellEq (show (0:Fin 4)<3 by decide),cellEq (show (1:Fin 4)<2 by decide),
      cellEq (show (1:Fin 4)<3 by decide),cellEq (show (2:Fin 4)<3 by decide)] at hh
  obtain ⟨k,bit⟩ := Nat.exists_testBit_of_ne_zero (bne_iff_ne.mp hh)
  simp only [Nat.testBit_and,Bool.and_eq_true] at bit
  have pass {i j : Fin 4} (lt : i<j) : (word i j).testBit k=true := by
    fin_cases i <;> fin_cases j <;> first | exact absurd lt (by decide) | exact bit.1.1.1.1.1 | exact bit.1.1.1.1.2 | exact bit.1.1.1.2 | exact bit.1.1.2 | exact bit.1.2 | exact bit.2
  cases h : ps[k]? with
  | none =>
    have contradiction := pass (show (0:Fin 4)<1 by decide)
    simp [word,read_bit,h] at contradiction
  | some p =>
    refine ⟨p,List.mem_of_getElem? h,?_⟩
    have fw (i j : Fin 4) (lt : i<j) : Triangle.accepts xs (g i) (g j) p=true := by
      simpa only [word,read_bit,h,Option.map_some,Option.getD_some] using pass lt
    intro i j ne
    rcases lt_or_gt_of_ne ne with lt|lt
    · exact fw i j lt
    · have good := fw j i lt
      simpa only [Triangle.accepts,Nat.and_comm xs[(g j).val]! xs[(g i).val]!,
        bne_comm (a:=chosen p (g j)) (b:=chosen p (g i)),Bool.and_comm (decide (chosen p (g j)<13)) (decide (chosen p (g i)<13))]
        using good
theorem solve_domain {core : List Nat} (xs : Array Nat) (ps : List Plan) (m : Matrix)
    (rs : Array Lanes.Row) (h t : Nat) (ops : List Action)
     (ok : ps.all (valid core xs)=true)
    (rows : ∀ i : Fin xs.size, checkRow xs ps m i=true)
    (exactRows : ∀ i : Fin xs.size, checkedRow xs.size h m rs i=true)
    (validOps : ops.all (checked core xs)=true)
    (bound : xs.size ≤ 2^t)
    (all : ∀ a : Fin xs.size, Done xs.size h t m rs ops a) :
    Colour core xs := by
  apply restricted_matrix xs ps m ok rows
  intro a b c d ab bc cd first
  rcases all a with complete|step
  · exact interval_at exactRows bound ab bc cd d.isLt ab b.isLt complete
  have pass := List.all_eq_true.mp step b.val (List.mem_range'_1.mpr ⟨ab,by omega⟩)
  rcases Bool.or_eq_true_iff.mp pass with down|checkedBlock
  · obtain ⟨r,hr,success⟩ := List.any_eq_true.mp down
    rw [not_earlier (List.all_eq_true.mp validOps _ hr) first] at success
    contradiction
  · exact block_at (fun i j => List.all_eq_true.mp (exactRows i) j.val (List.mem_range.mpr j.isLt))
      bound ab bc cd d.isLt checkedBlock

theorem pivot {core : List Nat} {xs : Array Nat} (h : Colour core xs) :
    TenPivot.Sol 4 (decoded core) (decoded xs.toList) := by
  intro D num sub ld P lin sz fixed _ cover
  exact h D num sub ld P lin sz fixed cover
end EFL13M33Three.Triangle.Packed.Least.Restricted
