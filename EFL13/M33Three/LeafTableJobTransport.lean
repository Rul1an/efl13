module
public import EFL13.M33Three.LeafTableJobSpoke
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Table
open EFLF3 EFL13M33Three.Outside.ShortPure Five
variable {ι : Type} [Fintype ι] {v : ι → P}
variable {B : ι → ι → Option C} {W F : ι → Finset C} {T : Finset C}
variable {G : ι → ι → Prop} {p q : P} {U V : Line} {a b : ι}
namespace Job
variable {n k : ℕ} {S : Scheme n k} {D : Fin n → ℕ} {A : Fin n → Finset C} {E : Fin n → Fin n → Prop}

theorem toFits {G : I5 → I5 → Prop} {F : I5 → Finset C} (w : Works G F pale) : Fits G F pale := by
  obtain ⟨B,W,p⟩ := w
  exact ⟨B,W,p.relax⟩

theorem hand492 {F : I5 → Finset C} (h : Local (adj (quint {3,4} {3,4} {3,4} {0,1,2} {0,1,2})) F)
    (sz : ∀ i, (F i).card = quint 1 1 1 2 2 i) : Works (adj (quint {3,4} {3,4} {3,4} {0,1,2} {0,1,2})) F pale := by
  exact grid5 h sz geo492 (by decide) (by decide)

theorem hand679 {F : I5 → Finset C} (h : Local (adj (quint {1,2,3} {0,3} {0,3} {0,1,2,4} {3})) F)
    (sz : ∀ i, (F i).card = quint 1 1 1 2 2 i) : Works (adj (quint {1,2,3} {0,3} {0,3} {0,1,2,4} {3})) F pale := by
  exact junction h sz geo679 (by decide) (by decide) (by decide) (by decide)

def perm693 : Equiv.Perm I5 :=
  ⟨(quint 1 0 2 3 4), (quint 1 0 2 3 4),
    (by change ∀ i : I5, (quint 1 0 2 3 4) ((quint 1 0 2 3 4) i) = i; decide),
    (by change ∀ i : I5, (quint 1 0 2 3 4) ((quint 1 0 2 3 4) i) = i; decide)⟩

theorem hand693 {F : I5 → Finset C} (h : Local (adj (quint {1,3} {0,2,3} {1,3} {0,1,2,4} {3})) F)
    (sz : ∀ i, (F i).card = quint 1 1 1 2 2 i) : Works (adj (quint {1,3} {0,2,3} {1,3} {0,1,2,4} {3})) F pale := by
  have eq : (fun i j => adj (quint {1,3} {0,2,3} {1,3} {0,1,2,4} {3}) (perm693 i) (perm693 j)) = adj (quint {1,2,3} {0,3} {0,3} {0,1,2,4} {3}) := by
    funext i j
    exact propext ((by decide : ∀ i j, adj (quint {1,3} {0,2,3} {1,3} {0,1,2,4} {3}) (perm693 i) (perm693 j) ↔ adj (quint {1,2,3} {0,3} {0,3} {0,1,2,4} {3}) i j) i j)
  apply move perm693
  have local' := LocalMove h perm693
  rw [eq] at local' ⊢
  exact hand679 local' (fun i => (sz _).trans ((by decide :
    ∀ x, quint 1 1 1 2 2 (perm693 x) = quint 1 1 1 2 2 x) i))

def perm694 : Equiv.Perm I5 :=
  ⟨(quint 2 0 1 3 4), (quint 1 2 0 3 4),
    (by change ∀ i : I5, (quint 1 2 0 3 4) ((quint 2 0 1 3 4) i) = i; decide),
    (by change ∀ i : I5, (quint 2 0 1 3 4) ((quint 1 2 0 3 4) i) = i; decide)⟩

theorem hand694 {F : I5 → Finset C} (h : Local (adj (quint {2,3} {2,3} {0,1,3} {0,1,2,4} {3})) F)
    (sz : ∀ i, (F i).card = quint 1 1 1 2 2 i) : Works (adj (quint {2,3} {2,3} {0,1,3} {0,1,2,4} {3})) F pale := by
  have eq : (fun i j => adj (quint {2,3} {2,3} {0,1,3} {0,1,2,4} {3}) (perm694 i) (perm694 j)) = adj (quint {1,2,3} {0,3} {0,3} {0,1,2,4} {3}) := by
    funext i j
    exact propext ((by decide : ∀ i j, adj (quint {2,3} {2,3} {0,1,3} {0,1,2,4} {3}) (perm694 i) (perm694 j) ↔ adj (quint {1,2,3} {0,3} {0,3} {0,1,2,4} {3}) i j) i j)
  apply move perm694
  have local' := LocalMove h perm694
  rw [eq] at local' ⊢
  exact hand679 local' (fun i => (sz _).trans ((by decide :
    ∀ x, quint 1 1 1 2 2 (perm694 x) = quint 1 1 1 2 2 x) i))

theorem hand695 {F : I5 → Finset C} (h : Local (adj (quint {1,2,3} {0,2,3} {0,1,3} {0,1,2,4} {3})) F)
    (sz : ∀ i, (F i).card = quint 1 1 1 2 2 i) : Works (adj (quint {1,2,3} {0,2,3} {0,1,3} {0,1,2,4} {3})) F pale := by
  exact (overfull h sz (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).elim

def perm843 : Equiv.Perm I5 :=
  ⟨(quint 0 1 2 4 3), (quint 0 1 2 4 3),
    (by change ∀ i : I5, (quint 0 1 2 4 3) ((quint 0 1 2 4 3) i) = i; decide),
    (by change ∀ i : I5, (quint 0 1 2 4 3) ((quint 0 1 2 4 3) i) = i; decide)⟩

theorem hand843 {F : I5 → Finset C} (h : Local (adj (quint {1,2,4} {0,4} {0,4} {4} {0,1,2,3})) F)
    (sz : ∀ i, (F i).card = quint 1 1 1 2 2 i) : Works (adj (quint {1,2,4} {0,4} {0,4} {4} {0,1,2,3})) F pale := by
  have eq : (fun i j => adj (quint {1,2,4} {0,4} {0,4} {4} {0,1,2,3}) (perm843 i) (perm843 j)) = adj (quint {1,2,3} {0,3} {0,3} {0,1,2,4} {3}) := by
    funext i j
    exact propext ((by decide : ∀ i j, adj (quint {1,2,4} {0,4} {0,4} {4} {0,1,2,3}) (perm843 i) (perm843 j) ↔ adj (quint {1,2,3} {0,3} {0,3} {0,1,2,4} {3}) i j) i j)
  apply move perm843
  have local' := LocalMove h perm843
  rw [eq] at local' ⊢
  exact hand679 local' (fun i => (sz _).trans ((by decide :
    ∀ x, quint 1 1 1 2 2 (perm843 x) = quint 1 1 1 2 2 x) i))

def perm857 : Equiv.Perm I5 :=
  ⟨(quint 1 0 2 4 3), (quint 1 0 2 4 3),
    (by change ∀ i : I5, (quint 1 0 2 4 3) ((quint 1 0 2 4 3) i) = i; decide),
    (by change ∀ i : I5, (quint 1 0 2 4 3) ((quint 1 0 2 4 3) i) = i; decide)⟩

theorem hand857 {F : I5 → Finset C} (h : Local (adj (quint {1,4} {0,2,4} {1,4} {4} {0,1,2,3})) F)
    (sz : ∀ i, (F i).card = quint 1 1 1 2 2 i) : Works (adj (quint {1,4} {0,2,4} {1,4} {4} {0,1,2,3})) F pale := by
  have eq : (fun i j => adj (quint {1,4} {0,2,4} {1,4} {4} {0,1,2,3}) (perm857 i) (perm857 j)) = adj (quint {1,2,3} {0,3} {0,3} {0,1,2,4} {3}) := by
    funext i j
    exact propext ((by decide : ∀ i j, adj (quint {1,4} {0,2,4} {1,4} {4} {0,1,2,3}) (perm857 i) (perm857 j) ↔ adj (quint {1,2,3} {0,3} {0,3} {0,1,2,4} {3}) i j) i j)
  apply move perm857
  have local' := LocalMove h perm857
  rw [eq] at local' ⊢
  exact hand679 local' (fun i => (sz _).trans ((by decide :
    ∀ x, quint 1 1 1 2 2 (perm857 x) = quint 1 1 1 2 2 x) i))

def perm858 : Equiv.Perm I5 :=
  ⟨(quint 2 0 1 4 3), (quint 1 2 0 4 3),
    (by change ∀ i : I5, (quint 1 2 0 4 3) ((quint 2 0 1 4 3) i) = i; decide),
    (by change ∀ i : I5, (quint 2 0 1 4 3) ((quint 1 2 0 4 3) i) = i; decide)⟩

theorem hand858 {F : I5 → Finset C} (h : Local (adj (quint {2,4} {2,4} {0,1,4} {4} {0,1,2,3})) F)
    (sz : ∀ i, (F i).card = quint 1 1 1 2 2 i) : Works (adj (quint {2,4} {2,4} {0,1,4} {4} {0,1,2,3})) F pale := by
  have eq : (fun i j => adj (quint {2,4} {2,4} {0,1,4} {4} {0,1,2,3}) (perm858 i) (perm858 j)) = adj (quint {1,2,3} {0,3} {0,3} {0,1,2,4} {3}) := by
    funext i j
    exact propext ((by decide : ∀ i j, adj (quint {2,4} {2,4} {0,1,4} {4} {0,1,2,3}) (perm858 i) (perm858 j) ↔ adj (quint {1,2,3} {0,3} {0,3} {0,1,2,4} {3}) i j) i j)
  apply move perm858
  have local' := LocalMove h perm858
  rw [eq] at local' ⊢
  exact hand679 local' (fun i => (sz _).trans ((by decide :
    ∀ x, quint 1 1 1 2 2 (perm858 x) = quint 1 1 1 2 2 x) i))

def perm859 : Equiv.Perm I5 :=
  ⟨(quint 0 1 2 4 3), (quint 0 1 2 4 3),
    (by change ∀ i : I5, (quint 0 1 2 4 3) ((quint 0 1 2 4 3) i) = i; decide),
    (by change ∀ i : I5, (quint 0 1 2 4 3) ((quint 0 1 2 4 3) i) = i; decide)⟩

theorem hand859 {F : I5 → Finset C} (h : Local (adj (quint {1,2,4} {0,2,4} {0,1,4} {4} {0,1,2,3})) F)
    (sz : ∀ i, (F i).card = quint 1 1 1 2 2 i) : Works (adj (quint {1,2,4} {0,2,4} {0,1,4} {4} {0,1,2,3})) F pale := by
  have eq : (fun i j => adj (quint {1,2,4} {0,2,4} {0,1,4} {4} {0,1,2,3}) (perm859 i) (perm859 j)) = adj (quint {1,2,3} {0,2,3} {0,1,3} {0,1,2,4} {3}) := by
    funext i j
    exact propext ((by decide : ∀ i j, adj (quint {1,2,4} {0,2,4} {0,1,4} {4} {0,1,2,3}) (perm859 i) (perm859 j) ↔ adj (quint {1,2,3} {0,2,3} {0,1,3} {0,1,2,4} {3}) i j) i j)
  apply move perm859
  have local' := LocalMove h perm859
  rw [eq] at local' ⊢
  exact hand695 local' (fun i => (sz _).trans ((by decide :
    ∀ x, quint 1 1 1 2 2 (perm859 x) = quint 1 1 1 2 2 x) i))

theorem hand1004 {F : I5 → Finset C} (h : Local (adj (quint {3,4} {3,4} {3,4} {0,1,2,4} {0,1,2,3})) F)
    (sz : ∀ i, (F i).card = quint 1 1 1 2 2 i) : Works (adj (quint {3,4} {3,4} {3,4} {0,1,2,4} {0,1,2,3})) F pale := by
  exact grid5 h sz geo1004 (by decide) (by decide)

end Job
end EFL13M33Three.Outside.Regular.Leaf.Table
