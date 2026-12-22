module

public import PaperLib.Probability.RandomMatrix.CircularMorris
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.MeasureTheory.Group.Defs
public import TauCeti.RepresentationTheory.Compact.Haar

import PaperLib.Combinatorics.Enumerative.DysonConstantTerm
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Gunson's Circular Torus Integral

Using Dyson's constant term theorem (`PaperLib.Combinatorics.Enumerative.DysonConstantTerm`)
and the canonical normalized Haar probability measure `TauCeti.haarProb Circle`
(`TauCeti.RepresentationTheory.Compact.Haar`), this module establishes **Gunson's circular torus
integral** (Gunson 1962) both on `(0, 2π]^M` under `ProbabilityTheory.zeroTwoPiProbMeasure` and on
`Circle^M` under any left-invariant Borel probability measure `μ` on `Circle`:
$$\int_{\mathbb{T}^M} \prod_{i < j} |z_j - z_i|^{2 k} \, d\mu^{\otimes M}(z)
  = \frac{(M k)!}{(k!)^M}.$$

## Main declarations

* `ProbabilityTheory.map_exp_zeroTwoPiProbMeasure_eq_haarProb`,
  `ProbabilityTheory.eq_haarProb_circle`: identification of `zeroTwoPiProbMeasure.map Circle.exp`
  and every left-invariant Borel probability measure on `Circle` with `TauCeti.haarProb Circle`.
* `ProbabilityTheory.gunson_torus_integral_zeroTwoPi_eq_multinomial`,
  `ProbabilityTheory.gunson_torus_integral_zeroTwoPi`: Gunson's torus integral on `(0, 2π]^M` in
  multinomial and factorial-ratio forms.
* `ProbabilityTheory.gunson_torus_integral_circle_eq_multinomial`,
  `ProbabilityTheory.gunson_torus_integral_circle`: Gunson's torus integral on `Circle^M` for any
  left-invariant Borel probability measure `μ` on `Circle` (including `TauCeti.haarProb Circle`).

## References

* Christopher D. Sinclair, Jonathan M. Wells, *Hyperpfaffian Correlations for Beta-Ensembles:
  Beta an Even Square Integer*, arXiv:2509.05487 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal Nat

namespace ProbabilityTheory

private lemma isProbabilityMeasure_map_exp :
    IsProbabilityMeasure (zeroTwoPiProbMeasure.map Circle.exp) := ⟨by
  rw [Measure.map_apply Circle.exp.continuous.measurable .univ, preimage_univ, measure_univ]⟩

private lemma map_exp_eq_map_addHaar :
    have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    zeroTwoPiProbMeasure.map Circle.exp =
      ((ENNReal.ofReal (2 * Real.pi))⁻¹ • (volume : Measure (AddCircle (2 * Real.pi)))).map
        AddCircle.homeomorphCircle' := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hmk : (volume.restrict (Ioc 0 (2 * Real.pi))).map ((↑) : ℝ → AddCircle (2 * Real.pi)) =
      volume := by
    simpa only [zero_add] using (AddCircle.measurePreserving_mk (2 * Real.pi) 0).map_eq
  have hpush : zeroTwoPiProbMeasure.map ((↑) : ℝ → AddCircle (2 * Real.pi)) =
      (ENNReal.ofReal (2 * Real.pi))⁻¹ • (volume : Measure (AddCircle (2 * Real.pi))) := by
    rw [zeroTwoPiProbMeasure_def, Measure.map_smul, hmk]
    exact (AddCircle.measurable_mk' (a := 2 * Real.pi)).aemeasurable
  have hcomp : (AddCircle.homeomorphCircle' : AddCircle (2 * Real.pi) → Circle) ∘
      ((↑) : ℝ → AddCircle (2 * Real.pi)) = Circle.exp := rfl
  rw [← hcomp, ← Measure.map_map AddCircle.homeomorphCircle'.continuous.measurable
    (AddCircle.measurable_mk' (a := 2 * Real.pi)), hpush]

private lemma isMulLeftInvariant_map_exp :
    (zeroTwoPiProbMeasure.map Circle.exp).IsMulLeftInvariant := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  refine ⟨fun w ↦ ?_⟩
  rw [map_exp_eq_map_addHaar]
  let a : AddCircle (2 * Real.pi) := AddCircle.homeomorphCircle'.symm w
  have hmul (x : AddCircle (2 * Real.pi)) :
      w * AddCircle.homeomorphCircle' x = AddCircle.homeomorphCircle' (a + x) := by
    have hw : AddCircle.homeomorphCircle' a = w := AddCircle.homeomorphCircle'.apply_symm_apply w
    rw [← hw]
    induction a using QuotientAddGroup.induction_on with
    | H r =>
      induction x using QuotientAddGroup.induction_on with
      | H s =>
        change Circle.exp r * Circle.exp s = AddCircle.homeomorphCircle' (↑(r + s))
        rw [AddCircle.homeomorphCircle'_apply_mk, Circle.exp_add]
  change (((ENNReal.ofReal (2 * Real.pi))⁻¹ • (volume : Measure (AddCircle (2 * Real.pi)))).map
      AddCircle.homeomorphCircle').map (w * ·) =
    ((ENNReal.ofReal (2 * Real.pi))⁻¹ • (volume : Measure (AddCircle (2 * Real.pi)))).map
      AddCircle.homeomorphCircle'
  rw [Measure.map_map (continuous_const_mul w).measurable
    AddCircle.homeomorphCircle'.continuous.measurable]
  have hfun : (w * ·) ∘ (AddCircle.homeomorphCircle' : AddCircle (2 * Real.pi) → Circle) =
      (AddCircle.homeomorphCircle' : AddCircle (2 * Real.pi) → Circle) ∘ (a + ·) :=
    funext hmul
  rw [hfun, ← Measure.map_map AddCircle.homeomorphCircle'.continuous.measurable
    (continuous_const_add a).measurable, Measure.map_smul, map_add_left_eq_self volume a]
  exact (continuous_const_add a).measurable.aemeasurable

/-- Every left-invariant Borel probability measure on `Circle` coincides with the canonical
normalized Haar probability measure `TauCeti.haarProb Circle`. -/
theorem eq_haarProb_circle (μ : Measure Circle) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] :
    μ = TauCeti.haarProb Circle := by
  let ν : Measure Circle := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts Circle)
  have hν_univ : ν Set.univ = 1 := by
    rw [← TopologicalSpace.PositiveCompacts.coe_top (α := Circle)]
    exact Measure.haarMeasure_self
  have huniq (ρ : Measure Circle) [IsProbabilityMeasure ρ] [ρ.IsMulLeftInvariant] : ρ = ν := by
    have hsmul : ρ = Measure.haarScalarFactor ρ ν • ν := Measure.isMulLeftInvariant_eq_smul ρ ν
    have hc : Measure.haarScalarFactor ρ ν = 1 := by
      have huniv : (1 : ℝ≥0∞) = (Measure.haarScalarFactor ρ ν : ℝ≥0∞) := by
        calc
          (1 : ℝ≥0∞) = ρ Set.univ := measure_univ.symm
          _ = (Measure.haarScalarFactor ρ ν • ν) Set.univ := by rw [← hsmul]
          _ = (Measure.haarScalarFactor ρ ν : ℝ≥0∞) * ν Set.univ := by
            rw [FunLike.coe_smul, Pi.smul_apply, ENNReal.smul_def, smul_eq_mul]
          _ = (Measure.haarScalarFactor ρ ν : ℝ≥0∞) := by rw [hν_univ, mul_one]
      exact ENNReal.coe_injective huniv.symm
    rw [hsmul, hc, one_smul]
  rw [huniq μ, huniq (TauCeti.haarProb Circle)]

/-- Pushing `zeroTwoPiProbMeasure` forward along `Circle.exp` recovers `TauCeti.haarProb Circle`.
-/
theorem map_exp_zeroTwoPiProbMeasure_eq_haarProb :
    zeroTwoPiProbMeasure.map Circle.exp = TauCeti.haarProb Circle := by
  have : IsProbabilityMeasure (zeroTwoPiProbMeasure.map Circle.exp) := isProbabilityMeasure_map_exp
  have : (zeroTwoPiProbMeasure.map Circle.exp).IsMulLeftInvariant := isMulLeftInvariant_map_exp
  exact eq_haarProb_circle (zeroTwoPiProbMeasure.map Circle.exp)

private lemma integrable_exp_I_mul_zeroTwoPi (n : ℤ) :
    Integrable (fun t : ℝ ↦ Complex.exp (Complex.I * (n : ℂ) * (t : ℂ)))
      zeroTwoPiProbMeasure :=
  integrable_zeroTwoPiProbMeasure_iff.mpr <|
    (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _

private lemma integral_evalLaurentPoly_zeroTwoPi {M : ℕ}
    (f : AddMonoidAlgebra ℂ (Fin M → ℤ)) :
    ∫ θ : Fin M → ℝ,
        Combinatorics.evalLaurentPoly (fun i ↦ Complex.exp (Complex.I * (θ i : ℂ))) f
        ∂(Measure.pi fun _ : Fin M ↦ zeroTwoPiProbMeasure) = f.coeff 0 := by
  have hpoint (θ : Fin M → ℝ) :
      Combinatorics.evalLaurentPoly (fun i ↦ Complex.exp (Complex.I * (θ i : ℂ))) f =
        ∑ k ∈ f.coeff.support,
          f.coeff k * ∏ i : Fin M, Complex.exp (Complex.I * (k i : ℂ) * (θ i : ℂ)) := by
    rw [Combinatorics.evalLaurentPoly_def, Finsupp.sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Complex.exp_intCast_mul]; congr 1; ring
  have hint (k : Fin M → ℤ) :
      Integrable (fun θ : Fin M → ℝ ↦
          f.coeff k * ∏ i : Fin M, Complex.exp (Complex.I * (k i : ℂ) * (θ i : ℂ)))
        (Measure.pi fun _ : Fin M ↦ zeroTwoPiProbMeasure) :=
    (Integrable.fintype_prod fun i ↦ integrable_exp_I_mul_zeroTwoPi (k i)).const_mul _
  simp_rw [hpoint]
  rw [integral_finsetSum _ fun k _ ↦ hint k]
  have hterm (k : Fin M → ℤ) :
      ∫ θ : Fin M → ℝ,
          f.coeff k * ∏ i : Fin M, Complex.exp (Complex.I * (k i : ℂ) * (θ i : ℂ))
          ∂(Measure.pi fun _ : Fin M ↦ zeroTwoPiProbMeasure) =
        if k = 0 then f.coeff k else 0 := by
    rw [integral_const_mul, MeasureTheory.integral_fintype_prod_eq_prod
      (μ := fun _ : Fin M ↦ zeroTwoPiProbMeasure)
      (f := fun (i : Fin M) (t : ℝ) ↦ Complex.exp (Complex.I * (k i : ℂ) * (t : ℂ)))]
    simp_rw [integral_exp_I_mul_zeroTwoPi]
    by_cases hk0 : k = 0
    · subst hk0; simp
    · rw [ite_eq_right hk0]
      obtain ⟨i, hi⟩ : ∃ i, k i ≠ 0 := Function.ne_iff.mp hk0
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]
  simp_rw [hterm]
  by_cases h0 : (0 : Fin M → ℤ) ∈ f.coeff.support
  · rw [Finset.sum_eq_single 0 (fun k _ hk0 ↦ by simp [hk0]) (fun h ↦ absurd h0 h)]
    simp
  · rw [Finset.sum_eq_zero fun k hk ↦ by simp [show k ≠ 0 from fun h0k ↦ h0 (h0k ▸ hk)]]
    exact (Finsupp.notMem_support_iff.mp h0).symm

private lemma multinomial_const_cast_real (M k : ℕ) :
    (Nat.multinomial Finset.univ (fun _ : Fin M ↦ k) : ℝ) =
      ((M * k).factorial : ℝ) / ((k.factorial : ℝ) ^ M) := by
  have hdvd : (k.factorial) ^ M ∣ (M * k).factorial := by
    simpa [Finset.sum_const, Finset.prod_const] using
      Nat.prod_factorial_dvd_factorial_sum (Finset.univ : Finset (Fin M)) (fun _ ↦ k)
  rw [Nat.multinomial]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Finset.prod_const]
  rw [Nat.cast_div hdvd (by positivity), Nat.cast_pow]

/-- **Gunson's circular torus integral** on `(0, 2π]^M` in multinomial form: for all `M, k : ℕ`,
`∫ ∏_{i < j} ‖e^{i θ_j} - e^{i θ_i}‖^{2 k} = Nat.multinomial Finset.univ (fun _ ↦ k)`. -/
theorem gunson_torus_integral_zeroTwoPi_eq_multinomial (M k : ℕ) :
    ∫ θ : Fin M → ℝ,
        (∏ i : Fin M, ∏ j ∈ Finset.Ioi i,
          ‖Complex.exp (Complex.I * (θ j : ℂ)) - Complex.exp (Complex.I * (θ i : ℂ))‖ ^ (2 * k))
        ∂(Measure.pi fun _ : Fin M ↦ zeroTwoPiProbMeasure) =
      (Nat.multinomial Finset.univ (fun _ : Fin M ↦ k) : ℝ) := by
  apply Complex.ofReal_injective
  have hofReal :
      ((∫ θ : Fin M → ℝ, ∏ i : Fin M, ∏ j ∈ Finset.Ioi i,
          ‖Complex.exp (Complex.I * (θ j : ℂ)) -
            Complex.exp (Complex.I * (θ i : ℂ))‖ ^ (2 * k)
          ∂(Measure.pi fun _ : Fin M ↦ zeroTwoPiProbMeasure) : ℝ) : ℂ) =
        ∫ θ : Fin M → ℝ, ((∏ i : Fin M, ∏ j ∈ Finset.Ioi i,
          ‖Complex.exp (Complex.I * (θ j : ℂ)) -
            Complex.exp (Complex.I * (θ i : ℂ))‖ ^ (2 * k) : ℝ) : ℂ)
          ∂(Measure.pi fun _ : Fin M ↦ zeroTwoPiProbMeasure) :=
    (integral_ofReal (𝕜 := ℂ)).symm
  rw [hofReal]
  have hpt (θ : Fin M → ℝ) :
      ((∏ i : Fin M, ∏ j ∈ Finset.Ioi i,
          ‖Complex.exp (Complex.I * (θ j : ℂ)) -
            Complex.exp (Complex.I * (θ i : ℂ))‖ ^ (2 * k) : ℝ) : ℂ) =
        Combinatorics.evalLaurentPoly (fun i ↦ Complex.exp (Complex.I * (θ i : ℂ)))
          (Combinatorics.dysonLaurentPoly ℂ (fun _ : Fin M ↦ k)) := by
    refine (Combinatorics.evalLaurentPoly_dysonLaurentPoly_const_eq_prod_norm k fun i ↦ ?_).symm
    rw [mul_comm Complex.I (θ i : ℂ)]
    exact Complex.norm_exp_ofReal_mul_I (θ i)
  simp_rw [hpt]
  rw [integral_evalLaurentPoly_zeroTwoPi, Combinatorics.dysonConstantTerm_eq_multinomial]
  simp

/-- **Gunson's circular torus integral** on `(0, 2π]^M` in factorial ratio form: for all
`M, k : ℕ`, `∫ ∏_{i < j} ‖e^{i θ_j} - e^{i θ_i}‖^{2 k} = (M k)! / (k!)^M`. -/
theorem gunson_torus_integral_zeroTwoPi (M k : ℕ) :
    ∫ θ : Fin M → ℝ,
        (∏ i : Fin M, ∏ j ∈ Finset.Ioi i,
          ‖Complex.exp (Complex.I * (θ j : ℂ)) - Complex.exp (Complex.I * (θ i : ℂ))‖ ^ (2 * k))
        ∂(Measure.pi fun _ : Fin M ↦ zeroTwoPiProbMeasure) =
      ((M * k).factorial : ℝ) / ((k.factorial : ℝ) ^ M) := by
  rw [gunson_torus_integral_zeroTwoPi_eq_multinomial, multinomial_const_cast_real]

/-- **Gunson's circular torus integral** on `Circle^M` in multinomial form, valid for every
left-invariant Borel probability (Haar) measure `μ` on `Circle` (in particular
`TauCeti.haarProb Circle`). -/
theorem gunson_torus_integral_circle_eq_multinomial (μ : Measure Circle) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] (M k : ℕ) :
    ∫ z : Fin M → Circle,
        (∏ i : Fin M, ∏ j ∈ Finset.Ioi i, ‖(z j : ℂ) - (z i : ℂ)‖ ^ (2 * k))
        ∂(Measure.pi fun _ : Fin M ↦ μ) =
      (Nat.multinomial Finset.univ (fun _ : Fin M ↦ k) : ℝ) := by
  have hpi :
      (Measure.pi fun _ : Fin M ↦ μ) =
        (Measure.pi fun _ : Fin M ↦ zeroTwoPiProbMeasure).map
          (fun (θ : Fin M → ℝ) (i : Fin M) ↦ Circle.exp (θ i)) := by
    rw [eq_haarProb_circle μ, ← map_exp_zeroTwoPiProbMeasure_eq_haarProb]
    exact (Measure.pi_map_pi fun _ : Fin M ↦ Circle.exp.continuous.measurable.aemeasurable).symm
  have hmap_meas : AEMeasurable (fun (θ : Fin M → ℝ) (i : Fin M) ↦ Circle.exp (θ i))
      (Measure.pi fun _ : Fin M ↦ zeroTwoPiProbMeasure) :=
    (continuous_pi fun i ↦ Circle.exp.continuous.comp (continuous_apply i)).measurable.aemeasurable
  have hf_cont : Continuous fun z : Fin M → Circle ↦
      ∏ i : Fin M, ∏ j ∈ Finset.Ioi i, ‖(z j : ℂ) - (z i : ℂ)‖ ^ (2 * k) :=
    continuous_finsetProd _ fun i _ ↦ continuous_finsetProd _ fun j _ ↦
      ((continuous_subtypeVal.comp (continuous_apply j)).sub
        (continuous_subtypeVal.comp (continuous_apply i))).norm.pow (2 * k)
  rw [hpi, MeasureTheory.integral_map hmap_meas hf_cont.aestronglyMeasurable]
  have hrew :
      (fun θ : Fin M → ℝ ↦ ∏ i : Fin M, ∏ j ∈ Finset.Ioi i,
          ‖((Circle.exp (θ j) : Circle) : ℂ) - ((Circle.exp (θ i) : Circle) : ℂ)‖ ^ (2 * k)) =
        fun θ : Fin M → ℝ ↦ ∏ i : Fin M, ∏ j ∈ Finset.Ioi i,
          ‖Complex.exp (Complex.I * (θ j : ℂ)) -
            Complex.exp (Complex.I * (θ i : ℂ))‖ ^ (2 * k) := by
    funext θ
    refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [Circle.coe_exp, mul_comm (Complex.I)]
  rw [hrew, gunson_torus_integral_zeroTwoPi_eq_multinomial]

/-- **Gunson's circular torus integral** on `Circle^M` in factorial ratio form, valid for every
left-invariant Borel probability (Haar) measure `μ` on `Circle` (in particular
`TauCeti.haarProb Circle`). -/
theorem gunson_torus_integral_circle (μ : Measure Circle) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] (M k : ℕ) :
    ∫ z : Fin M → Circle,
        (∏ i : Fin M, ∏ j ∈ Finset.Ioi i, ‖(z j : ℂ) - (z i : ℂ)‖ ^ (2 * k))
        ∂(Measure.pi fun _ : Fin M ↦ μ) =
      ((M * k).factorial : ℝ) / ((k.factorial : ℝ) ^ M) := by
  rw [gunson_torus_integral_circle_eq_multinomial, multinomial_const_cast_real]

end ProbabilityTheory

end
