module
public import EFL13.QuadHall.Check
@[expose] public section
namespace EFLQuadHall
open EFLM36Census EFLM31One

def oddOK (v : Nat) (os : List Nat) (bs : Bits) :=
  !odd v || (List.zipWith (fun k a => !(odd k && a)) os bs).all id

def shortWalk : Nat → List Nat → List Nat → List Nat → List Matrix
  | 0,[],[],[] => [[]]
  | n+1,k::ks,d::ds,v::os =>
    ((children n (k::ks) (d::ds)).filter (oddOK v os)).flatMap (fun bs =>
      (shortWalk n (growKeys ks bs) (deduct ds bs) os).map (bs :: ·))
  | _,_,_,_ => []

theorem short_complete (n : Nat) (ks ds os : List Nat) (m : Matrix) (old : m ∈ walk n ks ds)
    (ok : accepts os m = true) : m ∈ shortWalk n ks ds os := by
  induction n generalizing ks ds os m with
  | zero =>
    cases ks <;> cases ds <;> simp [walk] at old
    subst m
    cases os <;> simp_all [shortWalk,accepts]
  | succ n ih =>
    cases ks with
    | nil => simp [walk] at old
    | cons k ks =>
      cases ds with
      | nil => simp [walk] at old
      | cons d ds =>
        simp only [walk] at old
        split at old
        next room =>
          obtain ⟨bs,choice,memb⟩ := List.mem_flatMap.mp old
          split at memb
          next sorted =>
            obtain ⟨tail,hit,rfl⟩ := List.mem_map.mp memb
            cases os with
            | nil => simp [accepts] at ok
            | cons v os =>
              obtain ⟨compat,valid⟩ := Bool.and_eq_true_iff.mp ok
              have child : bs ∈ children n (k::ks) (d::ds) := by simp [children,room,choice,sorted]
              exact List.mem_flatMap.mpr ⟨bs,List.mem_filter.mpr ⟨child,compat⟩,
                List.mem_map.mpr ⟨tail,ih _ _ _ _ hit valid,rfl⟩⟩
          next => contradiction
        next => contradiction

def Node (pre : Matrix) (n : Nat) (ks ds os : List Nat) :=
  ∀ m ∈ shortWalk n ks ds os, good (pre ++ m)

theorem split (pre : Matrix) (n k d v : Nat) (ks ds os : List Nat) (rows : List Bits)
    (all : (children n (k::ks) (d::ds)).filter (oddOK v os) = rows)
    (h : every (fun bs => EFLQuadHall.Node (pre ++ [bs]) n (growKeys ks bs) (deduct ds bs) os) rows) :
    EFLQuadHall.Node pre (n+1) (k::ks) (d::ds) (v::os) := by
  intro m mem
  obtain ⟨bs,ch,tail⟩ := List.mem_flatMap.mp mem
  obtain ⟨rest,t,rfl⟩ := List.mem_map.mp tail
  simpa using mem_every rows h bs (all ▸ ch) rest t

theorem leaf (pre : Matrix) (n : Nat) (ks ds os : List Nat) (ps : List Cert)
    (ok : ps.all Cert.valid = true)
    (eq : (shortWalk n ks ds os).map (pre ++ ·) = ps.map Cert.mat) : EFLQuadHall.Node pre n ks ds os := by
  intro m mem
  have found : pre ++ m ∈ ps.map Cert.mat := eq ▸ List.mem_map.mpr ⟨m,mem,rfl⟩
  obtain ⟨p,h,rep⟩ := List.mem_map.mp found
  exact ⟨p,List.all_eq_true.mp ok _ h,rep⟩

theorem root {ds : List Nat} (h : EFLQuadHall.Node [] 13 ds ds ds) : EFLQuadHall.rootGood ds := by
  intro m mem
  obtain ⟨old,ok⟩ := List.mem_filter.mp mem
  exact h m (short_complete _ _ _ _ _ old ok)
end EFLQuadHall
