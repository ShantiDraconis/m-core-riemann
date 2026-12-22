import MCore.RH.R0.ConcreteGramLogRate

namespace MCore.RH.R0
open MCore.RH.NB
open MCore.RH.NB.Final

/-- The zero coefficient vector gives a uniform bound, but no decay rate. -/
theorem concreteDN_le_one (N : ℕ) :
    concreteNBData.DN concreteGeneratorFamily N ≤ 1 := by
  have h := concreteNBData.DN_le_coefficient_error_sq
    concreteGeneratorFamily N (fun _ => (0 : ℝ))
  simpa [NBHilbertData.coefficientApproximantAt, concreteNBData_chi_norm] using h

theorem concreteDN_zero :
    concreteNBData.DN concreteGeneratorFamily 0 = 1 := by
  rw [optimalGramCoeff_reduced_energy, concreteNBData_chi_norm]
  norm_num

/-- The N = 0 case fixes a necessary lower bound on the all-N constant. -/
theorem logTwo_le_of_uniform (K : ℝ)
    (h : ∀ N : ℕ, concreteNBData.DN concreteGeneratorFamily N ≤ logMajorant K N) :
    Real.log 2 ≤ K := by
  have h0 := h 0
  rw [concreteDN_zero] at h0
  have h0' : (1 : ℝ) ≤ K / Real.log 2 := by simpa [logMajorant] using h0
  have hpos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  simpa only [one_mul] using (le_div_iff₀ hpos).mp h0'

/-- A proved estimate on an infinite tail extends to all N by enlarging K.
The finite prefix is discharged by concreteDN_le_one, not by a rate assumption. -/
theorem uniform_of_tail (N₀ : ℕ) (K : ℝ)
    (h : ∀ N : ℕ, N₀ ≤ N →
      concreteNBData.DN concreteGeneratorFamily N ≤ logMajorant K N) :
    ConcreteUniformLogDNBound := by
  have hpos (N : ℕ) : 0 < Real.log ((N : ℝ) + 2) := by
    apply Real.log_pos
    exact lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) ((le_add_of_nonneg_left (Nat.cast_nonneg N)))
  let K' := max K (Real.log ((N₀ : ℝ) + 2))
  refine ⟨K', (hpos N₀).le.trans (le_max_right _ _), ?_⟩
  intro N
  by_cases hn : N₀ ≤ N
  · exact (h N hn).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) (hpos N).le)
  · have harg : (N : ℝ) + 2 ≤ (N₀ : ℝ) + 2 :=
      add_le_add_right (by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hn))) 2
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (N : ℝ) + 2) harg
    apply (concreteDN_le_one N).trans
    apply (le_div_iff₀ (hpos N)).mpr
    simpa only [one_mul] using hlog.trans (le_max_right _ _ : _ ≤ K')

#print axioms concreteDN_le_one
#print axioms concreteDN_zero
#print axioms logTwo_le_of_uniform
#print axioms uniform_of_tail
end MCore.RH.R0
