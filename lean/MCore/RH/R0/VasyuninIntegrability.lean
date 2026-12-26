import MCore.RH.R0.VasyuninUnitBlocksReduction
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace MCore.RH.R0
open MeasureTheory Set Filter Topology
open scoped BigOperators
noncomputable def rationalAutocorrelationCutoff (h k : ℕ) : ℝ :=
  1 / ((h + k : ℕ) : ℝ)

theorem rationalAutocorrelationCutoff_pos
    (h k : ℕ) (hh : 0 < h) (hk : 0 < k) :
    0 < rationalAutocorrelationCutoff h k := by
  unfold rationalAutocorrelationCutoff
  positivity

/-- On the initial interval, the rational autocorrelation integrand is constant h/k. -/
theorem rationalAutocorrelationIntegrand_near_zero
    (h k : ℕ) (hh : 0 < h) (hk : 0 < k)
    {t : ℝ}
    (ht0 : 0 < t)
    (htδ : t ≤ rationalAutocorrelationCutoff h k) :
    rationalAutocorrelationIntegrand h k t = (h : ℝ) / (k : ℝ) := by
  have hhR : 0 < (h : ℝ) := by exact_mod_cast hh
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hsum : (1 : ℝ) < ((h + k : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨by omega, by omega⟩
  have ht1 : t < 1 := by
    calc
      t ≤ rationalAutocorrelationCutoff h k := htδ
      _ < 1 := by
        unfold rationalAutocorrelationCutoff
        exact (div_lt_one (by positivity)).mpr hsum
  have hrt0 : 0 ≤ ((h : ℝ) / (k : ℝ)) * t := by positivity
  have hrt1 : ((h : ℝ) / (k : ℝ)) * t < 1 := by
    calc
      ((h : ℝ) / (k : ℝ)) * t
          ≤ ((h : ℝ) / (k : ℝ)) * rationalAutocorrelationCutoff h k := by
            gcongr
      _ = (h : ℝ) / ((k : ℝ) * ((h + k : ℕ) : ℝ)) := by
            unfold rationalAutocorrelationCutoff
            field_simp
      _ < 1 := by
            rw [div_lt_one (mul_pos hkR (by positivity))]
            have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
            calc
              (h : ℝ) ≤ (k : ℝ) * h := le_mul_of_one_le_left hhR.le hk1
              _ < (k : ℝ) * ((h + k : ℕ) : ℝ) := by
                apply mul_lt_mul_of_pos_left _ hkR
                push_cast
                linarith
  unfold rationalAutocorrelationIntegrand
  rw [Int.fract_eq_self.2 ⟨hrt0, hrt1⟩]
  rw [Int.fract_eq_self.2 ⟨ht0.le, ht1⟩]
  field_simp [ht0.ne', hkR.ne']; ring

/-- The rational autocorrelation kernel is globally integrable on the positive half-line. -/
theorem rationalAutocorrelationIntegrable_realized :
    RationalAutocorrelationIntegrable := by
  intro h k hh hk
  let δ := rationalAutocorrelationCutoff h k
  have hδ : 0 < δ := rationalAutocorrelationCutoff_pos h k hh hk
  have hnear :
      IntegrableOn
        (rationalAutocorrelationIntegrand h k)
        (Ioc 0 δ) := by
    have hconst :
        IntegrableOn (fun _ : ℝ => (h : ℝ) / (k : ℝ)) (Ioc 0 δ) := by
      exact integrableOn_const.mpr (Or.inr measure_Ioc_lt_top)
    refine hconst.congr_fun ?_ measurableSet_Ioc
    intro t ht
    exact (rationalAutocorrelationIntegrand_near_zero h k hh hk ht.1 ht.2).symm
  have htailModel :
      IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Ioi δ) := by
    exact integrableOn_Ioi_rpow_of_lt (by norm_num) hδ
  have hmeas :
      AEStronglyMeasurable
        (rationalAutocorrelationIntegrand h k)
        (volume.restrict (Ioi δ)) := by
    have hratio : Measurable (fun t : ℝ => ((h : ℝ) / (k : ℝ)) * t) :=
      measurable_const.mul measurable_id
    have hnum : Measurable (fun t : ℝ =>
        Int.fract (((h : ℝ) / (k : ℝ)) * t) * Int.fract t) :=
      hratio.fract.mul measurable_id.fract
    have hden : Measurable (fun t : ℝ => t ^ 2) := measurable_id.pow_const 2
    exact (hnum.div hden).aestronglyMeasurable.restrict
  have htail :
      IntegrableOn
        (rationalAutocorrelationIntegrand h k)
        (Ioi δ) := by
    refine Integrable.mono' htailModel hmeas ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    have ht0 : 0 < t := hδ.trans ht
    have hfa0 : 0 ≤ Int.fract (((h : ℝ) / (k : ℝ)) * t) := Int.fract_nonneg _
    have hfb0 : 0 ≤ Int.fract t := Int.fract_nonneg _
    have hfa1 : Int.fract (((h : ℝ) / (k : ℝ)) * t) ≤ 1 :=
      (Int.fract_lt_one _).le
    have hfb1 : Int.fract t ≤ 1 := (Int.fract_lt_one _).le
    have hden : 0 < t ^ 2 := sq_pos_of_pos ht0
    rw [Real.norm_eq_abs]
    rw [abs_of_nonneg (show 0 ≤ rationalAutocorrelationIntegrand h k t from div_nonneg (mul_nonneg hfa0 hfb0) hden.le)]
    have hprod : Int.fract (((h : ℝ) / (k : ℝ)) * t) * Int.fract t ≤ 1 := by
      exact mul_le_one₀ hfa1 hfb0 hfb1
    calc
      rationalAutocorrelationIntegrand h k t
          ≤ 1 / t ^ 2 := by
            unfold rationalAutocorrelationIntegrand
            exact div_le_div_of_nonneg_right hprod hden.le
      _ = t ^ (-2 : ℝ) := by
            rw [Real.rpow_neg ht0.le, Real.rpow_two]
            rw [one_div]

  have hunion := hnear.union htail
  have hset : Ioc (0 : ℝ) δ ∪ Ioi δ = Ioi 0 := by
    ext t
    simp only [mem_union, mem_Ioc, mem_Ioi]
    constructor
    · rintro (ht | ht)
      · exact ht.1
      · exact hδ.trans ht
    · intro ht
      by_cases hle : t ≤ δ
      · exact Or.inl ⟨ht, hle⟩
      · exact Or.inr (lt_of_not_ge hle)
  rw [← hset]
  exact hunion


/-- Zero indices are also admissible under the actual totalized Lean definition. -/
theorem rationalAutocorrelationIntegrable_all (h k : ℕ) :
    IntegrableOn (rationalAutocorrelationIntegrand h k) (Ioi 0) := by
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · have hf : rationalAutocorrelationIntegrand 0 k = fun _ => 0 := by
      funext t
      simp [rationalAutocorrelationIntegrand, Int.fract_zero]
    rw [hf]
    exact integrable_zero _ _ _
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hf : rationalAutocorrelationIntegrand h 0 = fun _ => 0 := by
      funext t
      simp [rationalAutocorrelationIntegrand, Int.fract_zero]
    rw [hf]
    exact integrable_zero _ _ _
  exact rationalAutocorrelationIntegrable_realized h k hh hk
theorem finite_blocks_unconditional (h k N : ℕ) :
    (∫ t : ℝ in Ioc (0 : ℝ) (N : ℝ), rationalAutocorrelationIntegrand h k t) =
      ∑ n ∈ Finset.range N, ∫ t : ℝ in Ioc (n : ℝ) (n + 1), rationalAutocorrelationIntegrand h k t :=
  rationalAutocorrelation_finite_blocks h k N (rationalAutocorrelationIntegrable_all h k)
theorem partial_tendsto_unconditional (h k : ℕ) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N,
      ∫ t : ℝ in Ioc (n : ℝ) (n + 1), rationalAutocorrelationIntegrand h k t)
      atTop (𝓝 (fractionalAutocorrelation ((h : ℝ) / (k : ℝ)))) := by
  have hInt := rationalAutocorrelationIntegrable_all h k
  have hlim := intervalIntegral_tendsto_integral_Ioi 0 hInt tendsto_natCast_atTop_atTop
  have hlim' : Tendsto (fun N : ℕ => ∫ t : ℝ in Ioc (0 : ℝ) (N : ℝ), rationalAutocorrelationIntegrand h k t)
    atTop (𝓝 (∫ t : ℝ in Ioi 0, rationalAutocorrelationIntegrand h k t)) := by
    simpa [intervalIntegral.integral_of_le (Nat.cast_nonneg _)] using hlim
  rw [fractionalAutocorrelation_eq_rationalIntegral h k]
  exact hlim'.congr' (Eventually.of_forall fun N => finite_blocks_unconditional h k N)

theorem unitBlock_hasSum_unconditional (h k : ℕ) :
    HasSum (fun n : ℕ => ∫ t : ℝ in Ioc (n : ℝ) (n + 1), rationalAutocorrelationIntegrand h k t)
      (fractionalAutocorrelation ((h : ℝ) / (k : ℝ))) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg
    (f := fun n : ℕ => ∫ t : ℝ in Ioc (n : ℝ) (n + 1), rationalAutocorrelationIntegrand h k t)
    (fun n => integral_nonneg fun t => rationalIntegrand_nonneg h k t) _).mpr
  exact partial_tendsto_unconditional h k


/-- Certified explicit tail control; unlike an estimated Gram minimum this is
valid for all rational indices and every positive real cutoff. -/
theorem rational_tail_bound (h k : ℕ) {T : ℝ} (hT : 0 < T) :
    0 ≤ (∫ t : ℝ in Ioi T, rationalAutocorrelationIntegrand h k t) ∧
      (∫ t : ℝ in Ioi T, rationalAutocorrelationIntegrand h k t) ≤ 1 / T := by
  have hInt := (rationalAutocorrelationIntegrable_all h k).mono_set (s := Ioi T)
    (by intro t ht; exact hT.trans ht)
  have hmodel : IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Ioi T) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hT
  refine ⟨integral_nonneg (rationalIntegrand_nonneg h k), ?_⟩
  have hb : (∫ t : ℝ in Ioi T, rationalAutocorrelationIntegrand h k t) ≤
      ∫ t : ℝ in Ioi T, t ^ (-2 : ℝ) := by
    refine integral_mono_ae hInt hmodel ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    have h0 : 0 < t := hT.trans ht
    have hf := Int.fract_lt_one (((h : ℝ) / (k : ℝ)) * t)
    have hg := Int.fract_lt_one t
    have hprod : Int.fract (((h : ℝ) / (k : ℝ)) * t) * Int.fract t ≤ 1 :=
      mul_le_one₀ hf.le (Int.fract_nonneg _) hg.le
    calc
      rationalAutocorrelationIntegrand h k t ≤ 1 / t ^ 2 :=
        div_le_div_of_nonneg_right hprod (sq_nonneg _)
      _ = t ^ (-2 : ℝ) := by rw [Real.rpow_neg h0.le, Real.rpow_two, one_div]
  rw [integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hT] at hb
  have hcalc : -(T ^ ((-2 : ℝ) + 1)) / ((-2 : ℝ) + 1) = 1 / T := by
    norm_num [Real.rpow_neg_one, one_div]
  rwa [hcalc] at hb

theorem rational_cutoff_error (h k N : ℕ) (hN : 0 < N) :
    0 ≤ fractionalAutocorrelation ((h : ℝ) / (k : ℝ)) -
      (∑ n ∈ Finset.range N, ∫ t : ℝ in Ioc (n : ℝ) (n + 1),
        rationalAutocorrelationIntegrand h k t) ∧
    fractionalAutocorrelation ((h : ℝ) / (k : ℝ)) -
      (∑ n ∈ Finset.range N, ∫ t : ℝ in Ioc (n : ℝ) (n + 1),
        rationalAutocorrelationIntegrand h k t) ≤ 1 / (N : ℝ) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hI := rationalAutocorrelationIntegrable_all h k
  rw [fractionalAutocorrelation_eq_rationalIntegral h k, ← finite_blocks_unconditional]
  have hset : Ioi (0 : ℝ) = Ioc 0 (N : ℝ) ∪ Ioi (N : ℝ) := by
    ext t
    simp only [mem_union, mem_Ioc, mem_Ioi]
    constructor
    · intro ht
      by_cases hx : t ≤ N
      · exact Or.inl ⟨ht, hx⟩
      · exact Or.inr (lt_of_not_ge hx)
    · rintro (ht | ht)
      · exact ht.1
      · exact hNr.trans ht
  have hd : Disjoint (Ioc (0 : ℝ) (N : ℝ)) (Ioi (N : ℝ)) :=
    Set.disjoint_left.mpr (fun _ hx hy => (not_lt_of_ge hx.2) hy)
  rw [hset, setIntegral_union hd measurableSet_Ioi]
  · rw [add_sub_cancel_left]
    exact rational_tail_bound h k hNr
  · exact hI.mono_set (by intro t ht; exact ht.1)
  · exact hI.mono_set (by intro t ht; exact hNr.trans ht)
#print axioms rationalAutocorrelationIntegrable_realized
#print axioms rationalAutocorrelationIntegrable_all
#print axioms finite_blocks_unconditional
#print axioms partial_tendsto_unconditional
#print axioms unitBlock_hasSum_unconditional
#print axioms rational_tail_bound
#print axioms rational_cutoff_error
end MCore.RH.R0
