module
public import EFL13.M33Three.CycleWordOrder
public import EFL13.M33Three.SixCycleCheck
@[expose] public section

namespace EFL13M33Three.SixCycles.WordOrder
abbrev Word := List (Fin 13)
instance (w : Word) : Decidable (ordered w) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

def alphabet : Word := [0,1,2,3,4,5,6]
def slots (four : Bool) : List Word := if four then
  [[0,1,2],[4,5,6],[0,1,2],[4,5,6]] ++ List.replicate 4 alphabet else List.replicate 6 alphabet

def legal : Bool → Word → Bool
  | true, [a,b,c,d,x,y,z,t] => (a != c || b != d) && x != y && y != z && z != t && t != x
  | false, [a,b,c,d,e,f] => a != b && b != c && c != d && d != e && e != f && f != a
  | _, _ => false

def spec : Bool → Word → Spec
  | true, a :: b :: c :: d :: rest =>
    ([4],[3*a.val+(b.val-4),3*c.val+(d.val-4)],rest.map Fin.val)
  | false, w => ([6],[],w.map Fin.val)
  | _, _ => ([],[],[])

def grow (p : Word) : List Word → List Word
  | [] => [p]
  | xs :: more => xs.flatMap fun x => let q := p ++ [x]
                                       if ordered q then grow q more else []

def tailDomain (four : Bool) (p : Word) (rest : List Word) :=
  (grow p rest).filter (legal four)

private theorem prefix_index (u v : Word) (x : Fin 13) :
    u.idxOf x = min ((u++v).idxOf x) u.length := by
  by_cases h : x ∈ u
  · rw [List.idxOf_append,ite_eq_left h,min_eq_left (List.idxOf_lt_length_of_mem h).le]
  · rw [List.idxOf_append,ite_eq_right h,List.idxOf_eq_length h,min_eq_right (by omega)]

theorem ordered_prefix {p w : Word} (h : ordered (p++w)) : ordered p := by
  have preserve (a b : Fin 13) (le : (p++w).idxOf a ≤ (p++w).idxOf b) : p.idxOf a ≤ p.idxOf b := by
    rw [prefix_index p w a,prefix_index p w b]
    exact min_le_min_right _ le
  exact ⟨preserve _ _ h.1,preserve _ _ h.2.1,preserve _ _ h.2.2.1,preserve _ _ h.2.2.2⟩

theorem mem_grow {p w : Word} {domain : List Word}
    (admit : List.Forall₂ (fun x (xs : Word) => x ∈ xs) w domain)
    (ord : ordered (p++w)) : p++w ∈ grow p domain := by
  induction admit generalizing p with
  | nil => simp [grow]
  | @cons x xs w dom hx _ ih =>
    have full : ordered ((p++[x])++w) := by simpa using ord
    have next := ordered_prefix full
    apply List.mem_flatMap.mpr
    refine ⟨x,hx,?_⟩
    simp only [next,ite_true]
    simpa using ih full

def cut (four : Bool) : Nat := if four then 5 else 3
def roots (four : Bool) := grow [] ((slots four).take (cut four))
def branch (four : Bool) (p : Word) := tailDomain four p ((slots four).drop (cut four))

private theorem split_slots {w : Word} {d : List Word}
    (h : List.Forall₂ (fun x (xs : Word) => x ∈ xs) w d) (n : Nat) :
    List.Forall₂ (fun x (xs : Word) => x ∈ xs) (w.take n) (d.take n) ∧
    List.Forall₂ (fun x (xs : Word) => x ∈ xs) (w.drop n) (d.drop n) := by
  induction h generalizing n with
  | nil => simp
  | cons hx ht ih =>
    cases n with
    | zero => exact ⟨.nil,.cons hx ht⟩
    | succ k => exact ⟨.cons hx (ih k).1,(ih k).2⟩

theorem split_domain {four : Bool} {w : Word}
    (admit : List.Forall₂ (fun x (xs : Word) => x ∈ xs) w (slots four))
    (ord : ordered w) (ok : legal four w = true) :
    ∃ p ∈ roots four, w ∈ branch four p := by
  let p := w.take (cut four)
  have split : p ++ w.drop (cut four) = w := List.take_append_drop _ _
  have full : ordered (p ++ w.drop (cut four)) := by rw [split]; exact ord
  have htake : List.Forall₂ (fun x (xs : Word) => x ∈ xs) p ((slots four).take (cut four)) := (split_slots admit (cut four)).1
  have hdrop := (split_slots admit (cut four)).2
  have inside := mem_grow (p := []) htake (by simpa using ordered_prefix full)
  have tail := mem_grow (p := p) hdrop full
  exact ⟨p,by simpa [roots] using inside,List.mem_filter.mpr ⟨by rwa [split] at tail,ok⟩⟩
end EFL13M33Three.SixCycles.WordOrder
