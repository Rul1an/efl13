module
public import EFL13.Rank5Local.K8Reference
@[expose] public section
namespace EFLK8ReferenceExample
open EFLK8Rows EFLK8Packing EFLK8Reference EFLK8Transport
attribute [local instance 2500] Finset.decidableDforallFinset
set_option maxHeartbeats 6000000
def src : List Nat := [1, 2, 132, 4260160]
def dst : List Nat := [1, 2, 132, 4204608]
def colors : List (Fin 13) := [0, 1, 2, 5, 3, 3, 2, 4, 1, 6, 0, 7, 0, 5, 7, 10, 0, 6, 1, 7, 9, 2, 3, 6, 4, 2, 8, 5, 0, 5, 8, 7, 10, 6, 4, 4, 1, 10, 3, 9, 8, 8, 4, 10, 9, 4, 6, 8, 7, 3, 9, 5, 1]
theorem source_ok : Admissible src := by constructor <;> decide +kernel
theorem target_colored : EFL13Completion.Colorable (family dst) :=
  sound dst colors (by decide +kernel) (by decide +kernel)
theorem color : EFL13Completion.Colorable (family src) :=
  reuse src dst 16434768 225 source_ok rfl (by decide +kernel) (by decide +kernel)
    (by decide +kernel) target_colored
end EFLK8ReferenceExample
