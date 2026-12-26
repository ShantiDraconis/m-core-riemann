import MCore.RH.R0.VasyuninCoprimeBasics

namespace MCore.RH.R0
open MeasureTheory Set Filter Topology
open scoped BigOperators
def RationalAutocorrelationIntegrable : Prop :=
  ∀ h k : ℕ, 0 < h → 0 < k →
    IntegrableOn (rationalAutocorrelationIntegrand h k) (Ioi 0)
theorem rationalAutocorrelation_partial_tendsto
    (hint : RationalAutocorrelationIntegrable) (h k : ℕ) (hh : 0 < h) (hk : 0 < k) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N,
      ∫ t : ℝ in Ioc (n : ℝ) (n + 1), rationalAutocorrelationIntegrand h k t)
      atTop (𝓝 (fractionalAutocorrelation ((h : ℝ) / (k : ℝ)))) := by
  have hInt := hint h k hh hk
  have hlim := intervalIntegral_tendsto_integral_Ioi 0 hInt tendsto_natCast_atTop_atTop
  have hlim' : Tendsto (fun N : ℕ => ∫ t : ℝ in Ioc (0 : ℝ) (N : ℝ), rationalAutocorrelationIntegrand h k t)
    atTop (𝓝 (∫ t : ℝ in Ioi 0, rationalAutocorrelationIntegrand h k t)) := by
    simpa [intervalIntegral.integral_of_le (Nat.cast_nonneg _)] using hlim
  rw [fractionalAutocorrelation_eq_rationalIntegral h k]
  exact hlim'.congr' (Eventually.of_forall fun N => rationalAutocorrelation_finite_blocks h k N hInt)
theorem rationalAutocorrelation_unitBlock_hasSum
    (hint : RationalAutocorrelationIntegrable) (h k : ℕ) (hh : 0 < h) (hk : 0 < k) :
    HasSum (fun n : ℕ => ∫ t : ℝ in Ioc (n : ℝ) (n + 1), rationalAutocorrelationIntegrand h k t)
      (fractionalAutocorrelation ((h : ℝ) / (k : ℝ))) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg
    (f := fun n : ℕ => ∫ t : ℝ in Ioc (n : ℝ) (n + 1), rationalAutocorrelationIntegrand h k t)
    (fun n => integral_nonneg fun t => rationalIntegrand_nonneg h k t) _).mpr
  exact rationalAutocorrelation_partial_tendsto hint h k hh hk
#print axioms rationalAutocorrelation_partial_tendsto
#print axioms rationalAutocorrelation_unitBlock_hasSum
end MCore.RH.R0
