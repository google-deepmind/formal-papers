module

public import PaperLib.Analysis.NormedSpace.SuperReflexive
public import Mathlib.Analysis.Convex.Uniform.Function
public import Mathlib.Analysis.Convex.Uniform.Space
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.DoubleDual

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.MeanInequalitiesPow
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Convex.Uniform.Modulus
import TauCeti.Analysis.MeanInequalities.Pow

/-!
# Uniform Convexity of Dependent $\ell^p$-Direct Sums ($1 < p < \infty$)

This module extends Day's uniform convexity theorem from $p = 2$
(`NormedSpace.uniformConvexSpace_lp_two_of_hasModulusOfConvexityLowerBound`) and scalar/constant
Bochner spaces (`MeasureTheory.Lp.uniformConvexSpace`) to arbitrary dependent $\ell^p$-direct sums
`lp E p` with $1 < p < \infty$.

Whenever a family $\{E_i\}_{i \in \iota}$ of real normed spaces shares a strictly positive lower
bound $\delta_0$ on `TauCeti.modulusOfConvexity` on $(0, 2]$
(`∀ i, NormedSpace.HasModulusOfConvexityLowerBound δ₀ (E i)`), we obtain:

1. A uniform Clarkson-type inequality for the $q$-th powers of norms (`q = p.toReal`) valid with a
   single constant `δ > 0` depending only on `δ₀`, `q`, and `η`;
2. Quantitative uniform convexity of `lp E p` via a single modulus lower bound `δ₀'` independent of
   the index type `ι` and the specific family `E`;
3. `UniformConvexSpace (lp E p)` and (via Milman–Pettis when `[∀ i, CompleteSpace (E i)]`)
   reflexivity `Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 (lp E p))`, together with
   constant-fiber specializations for `lp (fun _ : ι ↦ E) p` and `lp (fun _ : ι ↦ 𝕜) p`.

## Main declarations

* `NormedSpace.exists_forall_norm_add_rpow_le_of_lowerBound` and
  `NormedSpace.exists_forall_norm_add_rpow_add_mul_norm_sub_rpow_le_of_lowerBound`: pointwise
  Day/Clarkson inequalities depending only on a modulus-of-convexity lower bound `δ₀`.
* `lp.exists_forall_norm_add_rpow_add_mul_norm_sub_rpow_le_of_lowerBound`: the summed estimate on
  `lp E p`.
* `lp.exists_modulus_of_hasModulusOfConvexityLowerBound`: quantitative uniform convexity of `lp E p`
  for all $1 < p < \infty$.
* `lp.uniformConvexSpace_of_hasModulusOfConvexityLowerBound`, `lp.uniformConvexSpace_of_const`,
  `lp.uniformConvexSpace_rclike`: `UniformConvexSpace` results for dependent, constant-fiber,
  and scalar `lp` spaces.
* `lp.surjective_inclusionInDoubleDual_of_hasModulusOfConvexityLowerBound` and
  `lp.surjective_inclusionInDoubleDual_of_const`: reflexivity via Milman–Pettis.

## References

* Deepak Gothwal, *More on the (Uniform) Mazur Intersection Property*, arXiv:2404.11970 (2024)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped ENNReal

namespace NormedSpace

/-- **Uniform power-mean improvement from a modulus lower bound.** Given `δ₀` strictly positive on
`(0, 2]`, `1 < q`, and `η > 0`, there is `κ > 0` depending only on `δ₀`, `q`, and `η` such that
every real seminormed space `E` satisfying `HasModulusOfConvexityLowerBound δ₀ E` obeys
`‖a + b‖ ^ q ≤ (1 - κ) * 2 ^ (q - 1) * (‖a‖ ^ q + ‖b‖ ^ q)` whenever
`η * (‖a‖ ^ q + ‖b‖ ^ q) ≤ ‖a - b‖ ^ q`. -/
theorem exists_forall_norm_add_rpow_le_of_lowerBound {δ₀ : ℝ → ℝ}
    (hδ₀ : ∀ ε, 0 < ε → ε ≤ 2 → 0 < δ₀ ε) {q η : ℝ} (hq : 1 < q) (hη : 0 < η) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E],
      HasModulusOfConvexityLowerBound δ₀ E → ∀ a b : E,
        η * (‖a‖ ^ q + ‖b‖ ^ q) ≤ ‖a - b‖ ^ q →
        ‖a + b‖ ^ q ≤ (1 - κ) * 2 ^ (q - 1) * (‖a‖ ^ q + ‖b‖ ^ q) := by
  have hq0 : 0 < q := by linarith
  set ε : ℝ := min 2 (η ^ q⁻¹)
  have hε₀ : 0 < ε := lt_min zero_lt_two (Real.rpow_pos_of_pos hη q⁻¹)
  have hε₂ : ε ≤ 2 := min_le_left _ _
  have hδ₁ : 0 < 2 * δ₀ ε := mul_pos zero_lt_two (hδ₀ ε hε₀ hε₂)
  obtain ⟨κ, hκ, hreal⟩ := Real.exists_rpow_le_of_le_add_of_le_two_sub_mul hq hδ₁
  have hεq : ε ^ q ≤ η := by
    calc ε ^ q ≤ (η ^ q⁻¹) ^ q :=
          Real.rpow_le_rpow hε₀.le (min_le_right _ _) hq0.le
      _ = η := Real.rpow_inv_rpow hη.le hq0.ne'
  refine ⟨κ, hκ, fun {E} _ _ hE ↦ ?_⟩
  have key (a b : E) (hba : ‖b‖ ≤ ‖a‖) (hab : η * (‖a‖ ^ q + ‖b‖ ^ q) ≤ ‖a - b‖ ^ q) :
      ‖a + b‖ ^ q ≤ (1 - κ) * 2 ^ (q - 1) * (‖a‖ ^ q + ‖b‖ ^ q) := by
    refine hreal _ _ _ (norm_nonneg a) (norm_nonneg b) (norm_nonneg _) (norm_add_le a b) ?_
    rcases (norm_nonneg a).eq_or_lt with ha | ha
    · have hb : ‖b‖ = 0 := le_antisymm (ha ▸ hba) (norm_nonneg b)
      have := norm_add_le a b
      rw [← ha, hb] at this
      rw [← ha, mul_zero]
      linarith
    have hnorm (c : ℝ) (x : E) (hc : 0 ≤ c) : ‖c • x‖ = c * ‖x‖ := by
      rw [norm_smul, Real.norm_of_nonneg hc]
    have hinv : 0 ≤ ‖a‖⁻¹ := inv_nonneg.2 ha.le
    have hx : ‖‖a‖⁻¹ • a‖ ≤ 1 := by rw [hnorm _ _ hinv, inv_mul_cancel₀ ha.ne']
    have hy : ‖‖a‖⁻¹ • b‖ ≤ 1 := by
      rw [hnorm _ _ hinv, inv_mul_le_iff₀ ha, mul_one]
      exact hba
    have hsep : ε ≤ ‖‖a‖⁻¹ • a - ‖a‖⁻¹ • b‖ := by
      rw [← smul_sub, hnorm _ _ hinv, le_inv_mul_iff₀ ha]
      have hbq : 0 ≤ ‖b‖ ^ q := Real.rpow_nonneg (norm_nonneg b) q
      calc ‖a‖ * ε = (ε ^ q * ‖a‖ ^ q) ^ q⁻¹ := by
            rw [Real.mul_rpow (Real.rpow_nonneg hε₀.le _) (Real.rpow_nonneg ha.le _),
              Real.rpow_rpow_inv hε₀.le hq0.ne', Real.rpow_rpow_inv ha.le hq0.ne', mul_comm]
        _ ≤ (η * (‖a‖ ^ q + ‖b‖ ^ q)) ^ q⁻¹ := by
            gcongr
            nlinarith
        _ ≤ (‖a - b‖ ^ q) ^ q⁻¹ := by gcongr
        _ = ‖a - b‖ := Real.rpow_rpow_inv (norm_nonneg _) hq0.ne'
    have hmod := ((hasModulusOfConvexityLowerBound_iff δ₀ E).mp hE ε hε₀ hε₂).trans
      (TauCeti.modulusOfConvexity_le E hx hy hsep)
    rw [← smul_add, hnorm _ _ hinv] at hmod
    have hmul : ‖a‖ * (‖a‖⁻¹ * ‖a + b‖) = ‖a + b‖ := by field_simp [ha.ne']
    nlinarith
  intro a b hab
  rcases le_total ‖b‖ ‖a‖ with h | h
  · exact key a b h hab
  · have := key b a h (by rwa [norm_sub_rev, add_comm (‖b‖ ^ q)])
    rwa [add_comm b, add_comm (‖b‖ ^ q)] at this

/-- **Uniform Clarkson-type inequality from a modulus lower bound.** Given `δ₀` strictly positive
on `(0, 2]`, `1 < q`, and `η > 0`, there is `κ > 0` depending only on `δ₀`, `q`, and `η` such that
every real seminormed space `E` satisfying `HasModulusOfConvexityLowerBound δ₀ E` obeys
`‖a + b‖ ^ q + κ * ‖a - b‖ ^ q ≤ (2 ^ (q - 1) + κ * η) * (‖a‖ ^ q + ‖b‖ ^ q)` for all `a b : E`.
-/
theorem exists_forall_norm_add_rpow_add_mul_norm_sub_rpow_le_of_lowerBound {δ₀ : ℝ → ℝ}
    (hδ₀ : ∀ ε, 0 < ε → ε ≤ 2 → 0 < δ₀ ε) {q η : ℝ} (hq : 1 < q) (hη : 0 < η) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E],
      HasModulusOfConvexityLowerBound δ₀ E → ∀ a b : E,
        ‖a + b‖ ^ q + κ * ‖a - b‖ ^ q ≤ (2 ^ (q - 1) + κ * η) * (‖a‖ ^ q + ‖b‖ ^ q) := by
  obtain ⟨κ, hκ, h⟩ := exists_forall_norm_add_rpow_le_of_lowerBound hδ₀ hq hη
  refine ⟨κ, hκ, fun {E} _ _ hE a b ↦ ?_⟩
  have hq0 : 0 ≤ q := by linarith
  have hmean (x y : E) : ‖x + y‖ ^ q ≤ 2 ^ (q - 1) * (‖x‖ ^ q + ‖y‖ ^ q) := by
    refine (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le x y) hq0).trans ?_
    exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow ‖x‖₊ ‖y‖₊ hq.le
  have hS : 0 ≤ ‖a‖ ^ q + ‖b‖ ^ q := by positivity
  have hκη : 0 ≤ κ * η := mul_nonneg hκ.le hη.le
  by_cases hab : η * (‖a‖ ^ q + ‖b‖ ^ q) ≤ ‖a - b‖ ^ q
  · have hsub : ‖a - b‖ ^ q ≤ 2 ^ (q - 1) * (‖a‖ ^ q + ‖b‖ ^ q) := by
      simpa [sub_eq_add_neg] using hmean a (-b)
    nlinarith [h hE a b hab]
  · push Not at hab
    nlinarith [hmean a b]

end NormedSpace

namespace lp

universe u v

/-- **Summed Clarkson-type inequality on dependent `lp E p`.** Let `1 < p < ∞` and let `δ₀` be a
strictly positive lower bound on `(0, 2]`. For every `η > 0`, there exists `κ > 0`
(independent of `ι` and `E`) such that whenever
`∀ i, HasModulusOfConvexityLowerBound δ₀ (E i)`,
`‖f + g‖ ^ p.toReal + κ * ‖f - g‖ ^ p.toReal ≤`
`(2 ^ (p.toReal - 1) + κ * η) * (‖f‖ ^ p.toReal + ‖g‖ ^ p.toReal)`.
-/
theorem exists_forall_norm_add_rpow_add_mul_norm_sub_rpow_le_of_lowerBound {δ₀ : ℝ → ℝ}
    (hδ₀ : ∀ ε, 0 < ε → ε ≤ 2 → 0 < δ₀ ε) {p : ℝ≥0∞} (hp : 1 < p)
    (hp_top : p ≠ ∞) {η : ℝ} (hη : 0 < η) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {ι : Type u} {E : ι → Type v}
      [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)],
      (∀ i, NormedSpace.HasModulusOfConvexityLowerBound δ₀ (E i)) → ∀ f g : lp E p,
        ‖f + g‖ ^ p.toReal + κ * ‖f - g‖ ^ p.toReal ≤
          (2 ^ (p.toReal - 1) + κ * η) * (‖f‖ ^ p.toReal + ‖g‖ ^ p.toReal) := by
  have hq : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp
  have hq0 : 0 < p.toReal := by linarith
  obtain ⟨κ, hκ, hpt⟩ :=
    NormedSpace.exists_forall_norm_add_rpow_add_mul_norm_sub_rpow_le_of_lowerBound hδ₀ hq hη
  refine ⟨κ, hκ, fun {ι} {E} _ _ hE f g ↦ ?_⟩
  have hsum (h : lp E p) : HasSum (fun i ↦ ‖h i‖ ^ p.toReal) (‖h‖ ^ p.toReal) :=
    lp.hasSum_norm hq0 h
  exact hasSum_le (fun i ↦ hpt (hE i) (f i) (g i))
    ((hsum (f + g)).add ((hsum (f - g)).mul_left κ))
    (((hsum f).add (hsum g)).mul_left _)

/-- **Day's theorem for dependent `lp E p` (quantitative form, `1 < p < ∞`).** Given a strictly
positive lower bound `δ₀` on `(0, 2]`, there exists a single strictly positive lower bound `δ₀'`
on `(0, 2]` such that for every index type `ι` and every family `E` whose fibers satisfy
`NormedSpace.HasModulusOfConvexityLowerBound δ₀ (E i)`, the `lp E p`-sum satisfies
`NormedSpace.HasModulusOfConvexityLowerBound δ₀' (lp E p)`. -/
theorem exists_modulus_of_hasModulusOfConvexityLowerBound {δ₀ : ℝ → ℝ}
    (hδ₀ : ∀ ε, 0 < ε → ε ≤ 2 → 0 < δ₀ ε) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ ∞) :
    ∃ δ₀' : ℝ → ℝ, (∀ ε, 0 < ε → ε ≤ 2 → 0 < δ₀' ε) ∧
      ∀ {ι : Type u} {E : ι → Type v}
        [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)],
        (∀ i, NormedSpace.HasModulusOfConvexityLowerBound δ₀ (E i)) →
        NormedSpace.HasModulusOfConvexityLowerBound δ₀' (lp E p) := by
  have hq : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp
  set q := p.toReal
  have hq0 : 0 < q := by linarith
  let getκ (ε : ℝ) (hε : 0 < ε) :=
    (exists_forall_norm_add_rpow_add_mul_norm_sub_rpow_le_of_lowerBound.{u, v} hδ₀ hp hp_top
      (div_pos (Real.rpow_pos_of_pos hε q) four_pos)).choose
  let hspec (ε : ℝ) (hε : 0 < ε) :=
    (exists_forall_norm_add_rpow_add_mul_norm_sub_rpow_le_of_lowerBound.{u, v} hδ₀ hp hp_top
      (div_pos (Real.rpow_pos_of_pos hε q) four_pos)).choose_spec
  let δ₀' : ℝ → ℝ := fun ε ↦
    if hε : 0 < ε then 1 - (max (2 ^ q - getκ ε hε * ε ^ q / 2) 0) ^ q⁻¹ / 2 else 0
  refine ⟨δ₀', fun ε hε _ ↦ ?_,
    fun {ι} {E} _ _ hE ↦ (NormedSpace.hasModulusOfConvexityLowerBound_iff δ₀' (lp E p)).mpr
      fun ε hε _ ↦ ?_⟩
  · have hκ : 0 < getκ ε hε := (hspec ε hε).1
    have hεq : 0 < ε ^ q := Real.rpow_pos_of_pos hε q
    have hA : max (2 ^ q - getκ ε hε * ε ^ q / 2) 0 < 2 ^ q :=
      max_lt (by linarith [mul_pos hκ hεq]) (by positivity)
    have hroot : (max (2 ^ q - getκ ε hε * ε ^ q / 2) 0) ^ q⁻¹ < 2 := by
      calc (max (2 ^ q - getκ ε hε * ε ^ q / 2) 0) ^ q⁻¹
          < ((2 : ℝ) ^ q) ^ q⁻¹ := Real.rpow_lt_rpow (le_max_right _ _) hA (inv_pos.mpr hq0)
        _ = 2 := Real.rpow_rpow_inv zero_le_two hq0.ne'
    simp only [δ₀', hε, ↓reduceDIte]
    linarith
  · have hκ : 0 < getκ ε hε := (hspec ε hε).1
    have hpt := (hspec ε hε).2 hE
    simp only [δ₀', hε, ↓reduceDIte]
    refine (TauCeti.le_modulusOfConvexity_iff (lp E p)).mpr
      ⟨by linarith [Real.rpow_nonneg (le_max_right (2 ^ q - getκ ε hε * ε ^ q / 2) 0) q⁻¹],
        fun f g hf hg hfg ↦ ?_⟩
    have hfg' := hpt f g
    have hfq : ‖f‖ ^ q ≤ 1 := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow (norm_nonneg _) hf hq0.le
    have hgq : ‖g‖ ^ q ≤ 1 := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow (norm_nonneg _) hg hq0.le
    have hsub : ε ^ q ≤ ‖f - g‖ ^ q := Real.rpow_le_rpow hε.le hfg hq0.le
    have h1 : getκ ε hε * ε ^ q ≤ getκ ε hε * ‖f - g‖ ^ q :=
      mul_le_mul_of_nonneg_left hsub hκ.le
    have h2 : (2 : ℝ) ^ (q - 1) * (1 + 1) = 2 ^ q := by
      rw [Real.rpow_sub_one two_ne_zero]
      ring
    have h2' : (2 ^ (q - 1) + getκ ε hε * (ε ^ q / 4)) * (‖f‖ ^ q + ‖g‖ ^ q) ≤
        (2 ^ (q - 1) + getκ ε hε * (ε ^ q / 4)) * 2 :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hadd : ‖f + g‖ ^ q ≤ max (2 ^ q - getκ ε hε * ε ^ q / 2) 0 :=
      le_max_of_le_left (by change ‖f + g‖ ^ q + getκ ε hε * ‖f - g‖ ^ q ≤ _ at hfg'; linarith)
    have hnorm_add : ‖f + g‖ ≤ (max (2 ^ q - getκ ε hε * ε ^ q / 2) 0) ^ q⁻¹ := by
      calc ‖f + g‖ = (‖f + g‖ ^ q) ^ q⁻¹ :=
            (Real.rpow_rpow_inv (norm_nonneg _) hq0.ne').symm
        _ ≤ (max (2 ^ q - getκ ε hε * ε ^ q / 2) 0) ^ q⁻¹ :=
            Real.rpow_le_rpow (by positivity) hadd (inv_nonneg.mpr hq0.le)
    linarith

/-- **Day's theorem for dependent `lp E p` (qualitative form, `1 < p < ∞`).** If a family of
real normed spaces shares a strictly positive lower bound `δ₀` on their moduli of convexity on
`(0, 2]`, then their `lp E p`-direct sum is uniformly convex. -/
theorem uniformConvexSpace_of_hasModulusOfConvexityLowerBound {δ₀ : ℝ → ℝ}
    (hδ₀ : ∀ ε, 0 < ε → ε ≤ 2 → 0 < δ₀ ε) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ ∞) {ι : Type u} {E : ι → Type v} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℝ (E i)] (hE : ∀ i, NormedSpace.HasModulusOfConvexityLowerBound δ₀ (E i)) :
    UniformConvexSpace (lp E p) := by
  obtain ⟨δ₀', hδ₀', hlp⟩ := exists_modulus_of_hasModulusOfConvexityLowerBound hδ₀ hp hp_top
  exact NormedSpace.uniformConvexSpace_of_hasModulusOfConvexityLowerBound hδ₀' (hlp hE)

/-- Constant-fiber `lp` direct sum `lp (fun _ : ι ↦ E) p` is uniformly convex when `1 < p < ∞`
and `E` is uniformly convex. -/
theorem uniformConvexSpace_of_const {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [UniformConvexSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) :
    UniformConvexSpace (lp (fun _ : ι ↦ E) p) :=
  uniformConvexSpace_of_hasModulusOfConvexityLowerBound
    (fun _ hε _ ↦ TauCeti.modulusOfConvexity_pos E hε) hp hp_top
    (fun _ ↦ NormedSpace.hasModulusOfConvexityLowerBound_modulusOfConvexity E)

/-- Scalar sequence space `lp (fun _ : ι ↦ 𝕜) p` over `[RCLike 𝕜]` is uniformly convex when
`1 < p < ∞`. -/
theorem uniformConvexSpace_rclike {𝕜 ι : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) : UniformConvexSpace (lp (fun _ : ι ↦ 𝕜) p) :=
  uniformConvexSpace_of_const hp hp_top

/-- **Milman–Pettis for uniformly convex dependent `lp` direct sums.** If each `E i` is a Banach
space over `𝕜 ∈ {ℝ, ℂ}` and the family shares a strictly positive modulus-of-convexity lower bound
`δ₀` on `(0, 2]`, then `lp E p` is reflexive for `1 < p < ∞`. -/
theorem surjective_inclusionInDoubleDual_of_hasModulusOfConvexityLowerBound {𝕜 : Type*}
    [RCLike 𝕜] {δ₀ : ℝ → ℝ} (hδ₀ : ∀ ε, 0 < ε → ε ≤ 2 → 0 < δ₀ ε) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) {ι : Type u} {E : ι → Type v}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)] [∀ i, CompleteSpace (E i)]
    (hE : ∀ i, NormedSpace.HasModulusOfConvexityLowerBound δ₀ (E i)) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 (lp E p)) := by
  let instR : ∀ i, NormedSpace ℝ (E i) := fun i ↦ NormedSpace.restrictScalars ℝ 𝕜 (E i)
  have huc : UniformConvexSpace (lp E p) :=
    uniformConvexSpace_of_hasModulusOfConvexityLowerBound hδ₀ hp hp_top hE
  exact TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace

/-- Constant-fiber `lp` direct sum `lp (fun _ : ι ↦ E) p` over a uniformly convex Banach space `E`
is reflexive for `1 < p < ∞`. -/
theorem surjective_inclusionInDoubleDual_of_const {𝕜 ι E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] [UniformConvexSpace E]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 (lp (fun _ : ι ↦ E) p)) := by
  let instR : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  exact surjective_inclusionInDoubleDual_of_hasModulusOfConvexityLowerBound
    (fun _ hε _ ↦ TauCeti.modulusOfConvexity_pos E hε) hp hp_top
    (fun _ ↦ NormedSpace.hasModulusOfConvexityLowerBound_modulusOfConvexity E)

/-- The real sequence space `lp (fun _ : ℕ ↦ ℝ) 2` is uniformly convex. -/
theorem uniformConvexSpace_nat_real_two :
    UniformConvexSpace (lp (fun _ : ℕ ↦ ℝ) 2) :=
  uniformConvexSpace_of_const (by norm_num) (by norm_num)

end lp
