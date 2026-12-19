module
public import EFL13.M33Three.LeafCrossGrid
@[expose] public section
namespace EFL13M33Three.Cross.Grid

def Fits (edges es : List Nat) :=
  es.Sublist edges ∧ es.length = 3 ∧ es.Pairwise (fun a b => a &&& b = 0)

theorem covered {es edges : List Nat} (sub : es.Sublist edges)
    (pair : es.Pairwise (fun a b => a &&& b = 0))
    {u : Nat} (free : ∀ a ∈ es, u &&& a = 0) : es ∈ select es.length u edges := by
  induction sub generalizing u with
  | slnil => simp [select]
  | @cons l r a h ih =>
    cases l with
    | nil => simp [select]
    | cons b bs =>
      have m := ih pair free
      simp only [List.length_cons,select] at m ⊢
      split
      · exact List.mem_append.mpr (.inr m)
      · exact m
  | @cons_cons l r a h ih =>
    obtain ⟨avoid,tail⟩ := List.pairwise_cons.mp pair
    have step : ∀ b ∈ l, (u ||| a) &&& b = 0 := by
      intro b hb
      rw [Nat.and_or_distrib_right,free b (List.mem_cons_of_mem _ hb),avoid b hb,Nat.zero_or]
    rw [List.length_cons,select,ite_eq_left (beq_iff_eq.mpr (free a (by simp)))]
    exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨l,ih tail step,rfl⟩))

theorem Fits.mem {es edges : List Nat} (h : Fits edges es) : es ∈ select 3 0 edges := by
  rw [← h.2.1]
  exact covered h.1 h.2.2 (by simp)

theorem edgeArm {a : Nat} {es : List Nat} (h : a ∈ es) (f : Bool) : a ∈ arm es f :=
  List.mem_append.mpr (.inl h)

theorem spokeArm {p : Nat} {es : List Nat} (hp : p < 10)
    (miss : ∀ a ∈ es, ¬ a.testBit p = true) (f : Bool) : spoke f p ∈ arm es f :=
  List.mem_append.mpr (.inr (List.mem_map.mpr ⟨p,List.mem_filter.mpr
    ⟨List.mem_range.mpr hp,by simp [List.any_eq_false.mpr miss]⟩,rfl⟩))

theorem edgePile {p e : Nat} {base : List Nat} (mem : e ∈ base) (hp : e.testBit p = true) :
    e ∈ pile base p :=
  List.mem_append.mpr (.inl (List.mem_filter.mpr ⟨mem,hp⟩))

theorem spokePile {p : Nat} (hp : p < 10) (base : List Nat) (f : Bool) :
    spoke f p ∈ pile base p := by
  cases f <;> simp [pile,hp]

end EFL13M33Three.Cross.Grid
