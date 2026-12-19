module
public import EFL13.SixQuad.Rep0
@[expose] public section

namespace EFLQ6
open Finset EFLLeeg15
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def representative1 : EFLSK.Cert := ⟨[31, 225, 1824, 3216, 4744, 5188, 6401], [(0, 9), (0, 10), (1, 10), (1, 7), (1, 9), (1, 5), (1, 6), (1, 8), (1, 11), (1, 12), (2, 5), (2, 7), (2, 8), (2, 9), (2, 11), (3, 5), (3, 6), (3, 8), (3, 10), (3, 11), (4, 5), (4, 6), (4, 8), (4, 9), (4, 12), (5, 11), (5, 12), (6, 8), (6, 9), (6, 11), (7, 8), (9, 11)]⟩
theorem representative1_star : representative1.StarCheck := by decide
def representative2 : EFLSK.Cert := ⟨[31, 225, 1824, 3216, 4744, 5188, 6178], [(0, 10), (0, 9), (0, 11), (0, 12), (0, 8), (1, 7), (1, 6), (1, 8), (1, 9), (1, 10), (2, 5), (2, 7), (2, 8), (2, 9), (2, 11), (3, 5), (3, 6), (3, 8), (3, 10), (3, 11), (4, 5), (4, 6), (4, 8), (4, 9), (4, 12), (6, 8), (6, 9), (6, 11), (7, 8), (8, 11), (8, 12), (9, 11)]⟩
theorem representative2_star : representative2.StarCheck := by decide
def representative3 : EFLSK.Cert := ⟨[31, 225, 1794, 3216, 4744, 5188, 6401], [(0, 9), (0, 10), (1, 7), (1, 6), (1, 11), (1, 12), (1, 5), (2, 7), (2, 8), (2, 9), (2, 5), (2, 11), (3, 6), (3, 5), (3, 8), (3, 10), (3, 11), (4, 5), (4, 6), (4, 8), (4, 9), (4, 12), (5, 8), (5, 9), (5, 10), (5, 11), (5, 12), (6, 8), (6, 9), (6, 11), (7, 8), (9, 11)]⟩
theorem representative3_star : representative3.StarCheck := by decide
def representative4 : EFLSK.Cert := ⟨[31, 225, 1794, 3216, 4688, 5160, 6404], [(0, 10), (0, 8), (0, 9), (0, 11), (0, 12), (1, 11), (1, 5), (1, 6), (1, 7), (1, 12), (2, 5), (2, 6), (2, 7), (2, 9), (2, 10), (3, 6), (3, 7), (3, 8), (3, 9), (3, 11), (4, 5), (4, 8), (5, 8), (5, 9), (5, 11), (6, 8), (6, 10), (6, 11), (7, 8), (7, 9), (7, 12), (9, 11)]⟩
theorem representative4_star : representative4.StarCheck := by decide
def representative5 : EFLSK.Cert := ⟨[31, 225, 1794, 3216, 4688, 5160, 6401], [(0, 9), (0, 10), (1, 12), (1, 5), (1, 6), (1, 7), (1, 11), (2, 10), (2, 12), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 11), (3, 6), (3, 7), (3, 8), (3, 9), (3, 11), (4, 5), (4, 8), (5, 8), (5, 9), (5, 11), (6, 8), (6, 10), (6, 11), (7, 8), (7, 9), (7, 12), (9, 11)]⟩
theorem representative5_star : representative5.StarCheck := by decide
def representative6 : EFLSK.Cert := ⟨[31, 225, 1794, 3216, 4680, 5156, 6401], [(0, 9), (0, 10), (1, 12), (1, 5), (1, 6), (1, 7), (1, 11), (2, 6), (2, 7), (2, 8), (2, 9), (2, 11), (3, 5), (3, 7), (3, 8), (3, 10), (3, 11), (4, 5), (4, 6), (4, 8), (4, 9), (4, 12), (5, 8), (5, 9), (5, 11), (6, 8), (6, 10), (6, 11), (7, 8), (7, 9), (7, 12), (9, 11)]⟩
theorem representative6_star : representative6.StarCheck := by decide
def representative7 : EFLSK.Cert := ⟨[31, 225, 1794, 3216, 4488, 4688, 5156], [(0, 10), (0, 8), (0, 9), (0, 11), (0, 12), (1, 7), (1, 5), (1, 6), (1, 11), (1, 12), (2, 6), (2, 7), (2, 8), (2, 9), (2, 11), (3, 5), (3, 6), (3, 9), (3, 10), (3, 11), (4, 5), (4, 8), (5, 8), (5, 9), (5, 11), (6, 8), (6, 10), (6, 11), (7, 9), (8, 11), (9, 11), (11, 12)]⟩
theorem representative7_star : representative7.StarCheck := by decide
def representative8 : EFLSK.Cert := ⟨[31, 225, 1794, 2704, 3144, 4676, 5168], [(0, 9), (0, 10), (0, 11), (0, 8), (0, 12), (1, 6), (1, 5), (1, 7), (1, 11), (1, 12), (2, 5), (2, 7), (2, 8), (2, 10), (2, 11), (3, 5), (3, 7), (3, 8), (3, 9), (3, 12), (4, 6), (4, 8), (5, 8), (5, 9), (5, 11), (6, 8), (7, 8), (7, 10), (7, 12), (8, 11), (8, 12), (11, 12)]⟩
theorem representative8_star : representative8.StarCheck := by decide
def representative9 : EFLSK.Cert := ⟨[31, 225, 1794, 2704, 3144, 4488, 5168], [(0, 10), (0, 8), (0, 9), (0, 11), (0, 12), (1, 7), (1, 5), (1, 6), (1, 11), (1, 12), (2, 7), (2, 10), (2, 11), (2, 5), (2, 6), (2, 8), (2, 9), (2, 12), (3, 5), (3, 9), (4, 6), (4, 8), (5, 8), (5, 9), (5, 11), (6, 8), (6, 9), (6, 12), (7, 10), (8, 11), (9, 12), (11, 12)]⟩
theorem representative9_star : representative9.StarCheck := by decide
def representative10 : EFLSK.Cert := ⟨[31, 225, 1794, 2704, 3144, 4488, 5156], [(0, 10), (0, 8), (0, 9), (0, 11), (0, 12), (1, 7), (1, 5), (1, 6), (1, 11), (1, 12), (2, 6), (2, 7), (2, 8), (2, 9), (2, 11), (3, 5), (3, 9), (4, 5), (4, 6), (4, 8), (4, 10), (4, 12), (5, 8), (5, 9), (5, 11), (6, 8), (6, 9), (6, 12), (7, 10), (8, 11), (9, 12), (11, 12)]⟩
theorem representative10_star : representative10.StarCheck := by decide
def representative11 : EFLSK.Cert := ⟨[31, 225, 802, 3585, 4752, 5186, 6184], [(0, 12), (0, 8), (1, 7), (1, 11), (2, 12), (2, 5), (2, 7), (2, 6), (2, 8), (2, 9), (2, 10), (2, 11), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (4, 5), (4, 6), (4, 8), (4, 10), (4, 11), (5, 10), (6, 8), (6, 9), (6, 11), (7, 8), (7, 10), (7, 11), (8, 10), (8, 11), (8, 12)]⟩
theorem representative11_star : representative11.StarCheck := by decide
def representative12 : EFLSK.Cert := ⟨[31, 225, 802, 3120, 4752, 5377, 6210], [(0, 9), (0, 11), (1, 7), (1, 10), (4, 6), (4, 8), (5, 12), (2, 5), (2, 12), (3, 5), (3, 12), (6, 8), (6, 9), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11), (6, 10), (7, 8), (7, 10), (7, 11), (8, 11), (9, 10), (9, 11)]⟩
theorem representative12_star : representative12.StarCheck := by decide
def representative13 : EFLSK.Cert := ⟨[31, 225, 802, 2704, 4680, 5250, 6180], [(0, 9), (0, 11), (0, 12), (0, 8), (0, 10), (1, 6), (1, 11), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (3, 5), (3, 7), (3, 8), (3, 10), (3, 11), (4, 5), (4, 6), (4, 8), (4, 10), (4, 12), (5, 10), (6, 8), (6, 10), (6, 11), (7, 8), (8, 10), (8, 11), (8, 12), (9, 10), (10, 11)]⟩
theorem representative13_star : representative13.StarCheck := by decide
def certificates : List EFLSK.Cert := [representative0, representative1, representative2, representative3, representative4, representative5, representative6, representative7, representative8, representative9, representative10, representative11, representative12, representative13]

theorem certificates_star : ∀ c ∈ certificates, EFLSK.Cert.StarCheck c := by
  intro c hc
  simp only [certificates, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact representative0_star
  · exact representative1_star
  · exact representative2_star
  · exact representative3_star
  · exact representative4_star
  · exact representative5_star
  · exact representative6_star
  · exact representative7_star
  · exact representative8_star
  · exact representative9_star
  · exact representative10_star
  · exact representative11_star
  · exact representative12_star
  · exact representative13_star
end EFLQ6
