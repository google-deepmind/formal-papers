module

public import PaperLib.Analysis.OperatorAlgebras.QuantumMetric.CompactQuantumMetric
public import PaperLib.Analysis.OperatorAlgebras.QuantumMetric.Trace
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Polar.Basic
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Polar.Connected
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Polar.Continuity

/-!
# The Bures Metric and Quantum Density Metrics on $C^*$-Algebra Density Spaces

This module formalizes tracial invariance $\tau(|a^*|) = \tau(|a|)$
(`PaperLib.PositiveLinearMap.IsTracial.map_cfcAbs_star`) for Mathlib's $C^*$-algebraic modulus
`CFC.abs`, the Bures fidelity $\tau(|\sqrt{x}\sqrt{y}|)$ (`PaperLib.CStarAlgebra.buresFidelity`)
and Bures distance $d_B^\tau(x, y) = \sqrt{1 - \tau(|\sqrt{x}\sqrt{y}|)}$
(`PaperLib.CStarAlgebra.buresDist`), Farenick and Rahaman's theorem that $(D_\tau(A), d_B^\tau)$
is a metric space for any unital $C^*$-algebra $A$ and faithful trace $\tau$
(`PaperLib.CStarAlgebra.buresMetricSpace`), and the density-induced quantum metric
$d_L^\tau(x, y) = \mathrm{mk}_L(\Phi_\tau(x), \Phi_\tau(y))$
(`PaperLib.CStarAlgebra.ExtendedLipSeminorm.quantumDensityDist`,
`PaperLib.CStarAlgebra.ExtendedLipSeminorm.quantumDensityMetricSpace`). All results are proved
under standard Lean axioms.

## Main definitions

* `PaperLib.CStarAlgebra.buresFidelity`, `PaperLib.CStarAlgebra.buresDist`,
  `PaperLib.CStarAlgebra.buresMetricSpace`: the Bures fidelity, Bures distance, and
  Farenick--Rahaman `MetricSpace` structure on $D_\tau(A)$.
* `PaperLib.CStarAlgebra.ExtendedLipSeminorm.quantumDensityDist`,
  `PaperLib.CStarAlgebra.ExtendedLipSeminorm.quantumDensityMetricSpace`: quantum metric on
  $D_\tau(A)$ induced via $\Phi_\tau : D_\tau(A) \hookrightarrow S(A)$.

## Main results

* `PaperLib.PositiveLinearMap.IsTracial.map_cfcAbs_star`: tracial invariance
  $\tau(|a^*|) = \tau(|a|)$.
* `PaperLib.CStarAlgebra.buresFidelity_nonneg`, `PaperLib.CStarAlgebra.buresFidelity_comm`,
  `PaperLib.CStarAlgebra.buresFidelity_le_one`, `PaperLib.CStarAlgebra.continuousOn_buresFidelity`,
  `PaperLib.CStarAlgebra.buresDist_sq`, `PaperLib.CStarAlgebra.buresDist_triangle`,
  `PaperLib.CStarAlgebra.eq_of_buresDist_eq_zero`: metric axioms and continuity of the Bures
  fidelity and Bures distance on $D_\tau(A)$.

## References

* D. Bures, *An extension of Kakutani's theorem on infinite product measures to the tensor product
  of semifinite $w^*$-algebras*, Trans. Amer. Math. Soc. **135** (1969), 199–212,
  `doi:10.1090/s0002-9947-1969-0236719-2`.
* A. Uhlmann, *The "transition probability" in the state space of a \*-algebra*,
  Rep. Math. Phys. **9** (1976), no. 2, 273–279, `doi:10.1016/0034-4877(76)90060-4`.
* P. M. Alberti, *A note on the transition probability over $C^*$-algebras*,
  Lett. Math. Phys. **7** (1983), no. 1, 25–32, `doi:10.1007/bf00398708`.
* O. Bratteli, D. W. Robinson, *Operator Algebras and Quantum Statistical Mechanics 1*,
  Springer, 1987, `doi:10.1007/978-3-662-02520-8`.
* R. V. Kadison, J. R. Ringrose, *Fundamentals of the Theory of Operator Algebras*,
  Birkhäuser Boston, 1992, `doi:10.1007/978-1-4612-2968-1`.
* D. Farenick, M. Rahaman, *Bures contractive channels on operator algebras*,
  New York J. Math. **23** (2017), 1369–1393.
* Konrad Aguilar, Karina Behera, Tron Omland, Nicole Wu, *On the Bures metric, C*-norm, and the
  quantum metric*, arXiv:2406.07219 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped ComplexOrder InnerProductSpace NNReal Topology Polynomial
open CStarAlgebra Filter

namespace PaperLib

namespace PositiveLinearMap

section TracialAbs

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

omit [PartialOrder A] [StarOrderedRing A] in
private lemma mul_star_pow_mul_eq (a : A) :
    ∀ n : ℕ, (a * star a) ^ n * a = a * (star a * a) ^ n
  | 0 => by simp
  | n + 1 => by
    calc (a * star a) ^ (n + 1) * a
      _ = (a * star a) * ((a * star a) ^ n * a) := by rw [pow_succ', mul_assoc]
      _ = (a * star a) * (a * (star a * a) ^ n) := by rw [mul_star_pow_mul_eq a n]
      _ = a * ((star a * a) * (star a * a) ^ n) := by noncomm_ring
      _ = a * (star a * a) ^ (n + 1) := by rw [← pow_succ']

omit [StarOrderedRing A] in
private lemma map_star_mul_pow_eq {τ : A →ₚ[ℂ] ℂ} (hτ : IsTracial τ) (a : A) :
    ∀ n : ℕ, τ ((star a * a) ^ n) = τ ((a * star a) ^ n)
  | 0 => by simp [pow_zero]
  | n + 1 => by
    have h1 : (star a * a) ^ (n + 1) = (star a * a) ^ n * star a * a := by
      rw [pow_succ, mul_assoc]
    have h2 : (a * star a) ^ (n + 1) = a * ((star a * a) ^ n * star a) := by
      rw [pow_succ, ← mul_assoc, mul_star_pow_mul_eq a n, mul_assoc]
    rw [h1, h2, hτ.map_mul_comm _ a]

omit [StarOrderedRing A] in
private lemma map_aeval_star_mul_eq {τ : A →ₚ[ℂ] ℂ} (hτ : IsTracial τ) (a : A) (p : ℝ[X]) :
    τ (Polynomial.aeval (star a * a) p) = τ (Polynomial.aeval (a * star a) p) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | monomial n r =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, ← Complex.coe_smul, map_smul]
    exact congrArg (fun z : ℂ ↦ (r : ℂ) • z) (map_star_mul_pow_eq hτ a n)

/-- For a tracial positive linear functional `τ` on a unital $C^*$-algebra `A`,
`τ (CFC.abs (star a)) = τ (CFC.abs a)` for every `a : A`. -/
theorem IsTracial.map_cfcAbs_star {τ : A →ₚ[ℂ] ℂ} (hτ : IsTracial τ) (a : A) :
    τ (CFC.abs (star a)) = τ (CFC.abs a) := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact congrArg τ (Subsingleton.elim _ _)
  let x : A := star a * a
  let y : A := a * star a
  have hx : 0 ≤ x := star_mul_self_nonneg a
  have hy : 0 ≤ y := mul_star_self_nonneg a
  have habs_star : CFC.abs (star a) = CFC.sqrt y := by
    rw [CFC.abs, star_star]
  have habs_self : CFC.abs a = CFC.sqrt x := rfl
  rw [habs_star, habs_self]
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  let τL : A →L[ℂ] ℂ := (PositiveContinuousLinearMap.ofClass τ).toContinuousLinearMap
  let C : ℝ := ‖τL‖ + 1
  have hC : 0 < C := by positivity
  let δ : ℝ := ε / (2 * C)
  have hδ : 0 < δ := div_pos hε (by positivity)
  let R : ℝ := max ‖x‖ ‖y‖
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 R Real.sqrt
    Real.continuous_sqrt.continuousOn δ hδ
  have hspec_x : ∀ t ∈ spectrum ℝ x, t ∈ Set.Icc 0 R := fun t ht ↦
    ⟨spectrum_nonneg_of_nonneg hx ht,
      (Real.le_norm_self t).trans ((spectrum.norm_le_norm_of_mem ht).trans (le_max_left _ _))⟩
  have hspec_y : ∀ t ∈ spectrum ℝ y, t ∈ Set.Icc 0 R := fun t ht ↦
    ⟨spectrum_nonneg_of_nonneg hy ht,
      (Real.le_norm_self t).trans ((spectrum.norm_le_norm_of_mem ht).trans (le_max_right _ _))⟩
  have hnorm_x : ‖Polynomial.aeval x p - CFC.sqrt x‖ ≤ δ := by
    rw [CFC.sqrt_eq_real_sqrt x hx, cfcₙ_eq_cfc, ← cfc_polynomial p x,
      ← cfc_sub (fun t ↦ p.eval t) Real.sqrt x]
    refine norm_cfc_le hδ.le fun t ht ↦ ?_
    rw [Real.norm_eq_abs]
    exact (hp t (hspec_x t ht)).le
  have hnorm_y : ‖CFC.sqrt y - Polynomial.aeval y p‖ ≤ δ := by
    rw [CFC.sqrt_eq_real_sqrt y hy, cfcₙ_eq_cfc, ← cfc_polynomial p y,
      ← cfc_sub Real.sqrt (fun t ↦ p.eval t) y]
    refine norm_cfc_le hδ.le fun t ht ↦ ?_
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact (hp t (hspec_y t ht)).le
  have hpoly : τL (Polynomial.aeval y p) = τL (Polynomial.aeval x p) :=
    (map_aeval_star_mul_eq hτ a p).symm
  rw [dist_eq_norm]
  calc ‖τL (CFC.sqrt y) - τL (CFC.sqrt x)‖
    _ = ‖τL (CFC.sqrt y - Polynomial.aeval y p) +
          τL (Polynomial.aeval x p - CFC.sqrt x)‖ := by
        rw [map_sub, map_sub, hpoly]
        ring_nf
    _ ≤ ‖τL (CFC.sqrt y - Polynomial.aeval y p)‖ +
          ‖τL (Polynomial.aeval x p - CFC.sqrt x)‖ := norm_add_le _ _
    _ ≤ ‖τL‖ * ‖CFC.sqrt y - Polynomial.aeval y p‖ +
          ‖τL‖ * ‖Polynomial.aeval x p - CFC.sqrt x‖ :=
        add_le_add (τL.le_opNorm _) (τL.le_opNorm _)
    _ ≤ C * δ + C * δ := by
        have hC_ge : ‖τL‖ ≤ C := le_add_of_nonneg_right zero_le_one
        exact add_le_add (mul_le_mul hC_ge hnorm_y (norm_nonneg _) hC.le)
          (mul_le_mul hC_ge hnorm_x (norm_nonneg _) hC.le)
    _ = ε := by
        dsimp [δ]
        field_simp [hC.ne']
        ring

end TracialAbs

end PositiveLinearMap

namespace CStarAlgebra

section BuresMetric

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The **Bures fidelity** `(τ (CFC.abs (CFC.sqrt x * CFC.sqrt y))).re` of two elements `x, y : A`
with respect to a positive linear functional `τ : A →ₚ[ℂ] ℂ`. -/
noncomputable def buresFidelity (τ : A →ₚ[ℂ] ℂ) (x y : A) : ℝ :=
  (τ (CFC.abs (CFC.sqrt x * CFC.sqrt y))).re

/-- Definitional unfolding of `PaperLib.CStarAlgebra.buresFidelity`. -/
lemma buresFidelity_def (τ : A →ₚ[ℂ] ℂ) (x y : A) :
    buresFidelity τ x y = (τ (CFC.abs (CFC.sqrt x * CFC.sqrt y))).re := by
  rfl

/-- `buresFidelity τ x y` is always nonnegative. -/
theorem buresFidelity_nonneg (τ : A →ₚ[ℂ] ℂ) (x y : A) : 0 ≤ buresFidelity τ x y :=
  (Complex.le_def.mp (τ.map_nonneg (CFC.abs_nonneg _))).1

/-- Imaginary part of `τ (CFC.abs (CFC.sqrt x * CFC.sqrt y))` vanishes, so its value equals
`(buresFidelity τ x y : ℂ)`. -/
lemma ofReal_buresFidelity (τ : A →ₚ[ℂ] ℂ) (x y : A) :
    (buresFidelity τ x y : ℂ) = τ (CFC.abs (CFC.sqrt x * CFC.sqrt y)) := by
  have him : (τ (CFC.abs (CFC.sqrt x * CFC.sqrt y))).im = 0 :=
    (Complex.le_def.mp (τ.map_nonneg (CFC.abs_nonneg _))).2.symm
  exact Complex.ext rfl him.symm

/-- For a tracial functional `τ`, `buresFidelity τ x y` is symmetric in `x` and `y`. -/
theorem buresFidelity_comm {τ : A →ₚ[ℂ] ℂ} (hτ : PositiveLinearMap.IsTracial τ) (x y : A) :
    buresFidelity τ x y = buresFidelity τ y x := by
  have hstar : star (CFC.sqrt x * CFC.sqrt y) = CFC.sqrt y * CFC.sqrt x := by
    rw [star_mul, (CFC.sqrt_nonneg x).isSelfAdjoint.star_eq,
      (CFC.sqrt_nonneg y).isSelfAdjoint.star_eq]
  rw [buresFidelity_def, buresFidelity_def, ← hstar, hτ.map_cfcAbs_star]

/-- For `x ≥ 0` with `τ x = 1`, `buresFidelity τ x x = 1`. -/
theorem buresFidelity_self {τ : A →ₚ[ℂ] ℂ} {x : A} (hx : 0 ≤ x) (htr : τ x = 1) :
    buresFidelity τ x x = 1 := by
  rw [buresFidelity_def, CFC.sqrt_mul_sqrt_self x hx, CFC.abs_of_nonneg x hx, htr, Complex.one_re]

/-- `buresFidelity τ` is jointly continuous on `{x : A | 0 ≤ x} ×ˢ {y : A | 0 ≤ y}` in the
$C^*$-norm topology. -/
theorem continuousOn_buresFidelity (τ : A →ₚ[ℂ] ℂ) :
    ContinuousOn (fun p : A × A ↦ buresFidelity τ p.1 p.2)
      ({x : A | 0 ≤ x} ×ˢ {y : A | 0 ≤ y}) := by
  have hτ : Continuous (τ : A → ℂ) :=
    (PositiveContinuousLinearMap.ofClass τ).toContinuousLinearMap.continuous
  have h1 : ContinuousOn (fun p : A × A ↦ CFC.sqrt p.1 * CFC.sqrt p.2)
      ({x : A | 0 ≤ x} ×ˢ {y : A | 0 ≤ y}) :=
    (CFC.continuousOn_sqrt.comp continuous_fst.continuousOn
        (fun _ hp ↦ (Set.mem_prod.mp hp).1)).mul
      (CFC.continuousOn_sqrt.comp continuous_snd.continuousOn
        (fun _ hp ↦ (Set.mem_prod.mp hp).2))
  exact Complex.continuous_re.comp_continuousOn
    (hτ.comp_continuousOn (CFC.continuous_abs.comp_continuousOn h1))

/-- The **Bures distance** `d_B^τ(x, y) = √(1 - τ(|√x √y|))` on `densitySpace A τ`. -/
noncomputable def buresDist (τ : A →ₚ[ℂ] ℂ) (x y : densitySpace A τ) : ℝ :=
  Real.sqrt (1 - buresFidelity τ x.val y.val)

/-- Definitional unfolding of `PaperLib.CStarAlgebra.buresDist`. -/
lemma buresDist_def (τ : A →ₚ[ℂ] ℂ) (x y : densitySpace A τ) :
    buresDist τ x y = Real.sqrt (1 - buresFidelity τ x.val y.val) := by
  rfl

/-- `buresDist τ x y` is always nonnegative. -/
theorem buresDist_nonneg (τ : A →ₚ[ℂ] ℂ) (x y : densitySpace A τ) :
    0 ≤ buresDist τ x y :=
  Real.sqrt_nonneg _

/-- `buresDist τ x x = 0` for every `x ∈ densitySpace A τ`. -/
@[simp]
theorem buresDist_self (τ : A →ₚ[ℂ] ℂ) (x : densitySpace A τ) :
    buresDist τ x x = 0 := by
  rw [buresDist_def, buresFidelity_self x.property.1 x.property.2, sub_self, Real.sqrt_zero]

/-- For a tracial functional `τ`, `buresDist τ x y = buresDist τ y x`. -/
theorem buresDist_comm {τ : A →ₚ[ℂ] ℂ} (hτ : PositiveLinearMap.IsTracial τ)
    (x y : densitySpace A τ) :
    buresDist τ x y = buresDist τ y x := by
  rw [buresDist_def, buresDist_def, buresFidelity_comm hτ]

/-! ### Polar-GNS proof of Farenick--Rahaman (2017) Theorem 2.6 -/

omit [PartialOrder A] [StarOrderedRing A] in
private lemma gns_norm_sub_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u v : H) : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * (⟪u, v⟫_ℂ).re := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (u - v),
    inner_sub_left, inner_sub_right, inner_sub_right,
    ← inner_conj_symm v u, map_sub, map_sub, map_sub,
    inner_self_eq_norm_sq (𝕜 := ℂ) u, inner_self_eq_norm_sq (𝕜 := ℂ) v, RCLike.conj_re]
  simp only [RCLike.re_to_complex]
  ring

omit [PartialOrder A] [StarOrderedRing A] in
private lemma gns_re_inner_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u v : H) : (⟪u, v⟫_ℂ).re ≤ ‖u‖ * ‖v‖ :=
  (Complex.re_le_norm _).trans (norm_inner_le_norm u v)

private lemma isUnit_cfc_sqrt_of_isUnit {x : A} (hx_nonneg : 0 ≤ x) (hx_unit : IsUnit x) :
    IsUnit (CFC.sqrt x) := by
  obtain ⟨u, rfl⟩ := hx_unit
  have hright : CFC.sqrt (u : A) * (CFC.sqrt (u : A) * (u⁻¹ : Aˣ)) = 1 := by
    rw [← mul_assoc, CFC.sqrt_mul_sqrt_self (u : A) hx_nonneg, Units.mul_inv]
  have hleft : ((u⁻¹ : Aˣ) * CFC.sqrt (u : A)) * CFC.sqrt (u : A) = 1 := by
    rw [mul_assoc, CFC.sqrt_mul_sqrt_self (u : A) hx_nonneg, Units.inv_mul]
  have hinv_eq : CFC.sqrt (u : A) * (u⁻¹ : Aˣ) = (u⁻¹ : Aˣ) * CFC.sqrt (u : A) := by
    calc CFC.sqrt (u : A) * (u⁻¹ : Aˣ)
      _ = ((u⁻¹ : Aˣ) * CFC.sqrt (u : A) * CFC.sqrt (u : A)) *
            (CFC.sqrt (u : A) * (u⁻¹ : Aˣ)) := by
          rw [hleft, one_mul]
      _ = ((u⁻¹ : Aˣ) * CFC.sqrt (u : A)) *
            (CFC.sqrt (u : A) * (CFC.sqrt (u : A) * (u⁻¹ : Aˣ))) := by
          simp only [mul_assoc]
      _ = (u⁻¹ : Aˣ) * CFC.sqrt (u : A) := by rw [hright, mul_one]
  exact isUnit_iff_exists.mpr ⟨CFC.sqrt (u : A) * (u⁻¹ : Aˣ), hright, by rw [hinv_eq, hleft]⟩

private lemma re_map_mul_unitary_le_buresFidelity {τ : A →ₚ[ℂ] ℂ}
    (hτ : PositiveLinearMap.IsTracial τ) {c : A} (hc : IsUnit c) (w : unitary A) :
    (τ (c * (w : A))).re ≤ (τ (CFC.abs c)).re := by
  obtain ⟨u, rfl⟩ := hc
  let p : A := CFC.abs (u : A)
  have hp : 0 ≤ p := CFC.abs_nonneg _
  have hpol : (u.polarUnitary : A) * p = u := by
    simp [p, CFC.abs]
  let q : A := CFC.sqrt p
  have hq_sq : q * q = p := CFC.sqrt_mul_sqrt_self p hp
  have hq_sa : IsSelfAdjoint q := (CFC.sqrt_nonneg p).isSelfAdjoint
  let v : unitary A := w * u.polarUnitary
  have hinner :
      ⟪τ.toGNS q, hτ.gnsRightMul (v : A) (τ.toGNS q)⟫_ℂ = τ ((u : A) * (w : A)) := by
    rw [hτ.inner_toGNS_gnsRightMul, hq_sa.star_eq, hq_sq]
    change τ (p * ((w : A) * (u.polarUnitary : A))) = τ ((u : A) * (w : A))
    rw [← mul_assoc, hτ.map_mul_comm (p * (w : A)) (u.polarUnitary : A), ← mul_assoc, hpol]
  have hnorm_q : ‖τ.toGNS q‖ ^ 2 = (τ p).re := by
    rw [← RCLike.ofReal_inj (K := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ) (τ.toGNS q)]
    rw [τ.toGNS_apply, UniformSpace.Completion.inner_coe,
      τ.preGNS_inner_def, τ.ofPreGNS_toPreGNS, hq_sa.star_eq, hq_sq]
    simp
  have hiso : ‖hτ.gnsRightMul (v : A) (τ.toGNS q)‖ = ‖τ.toGNS q‖ := by
    simpa using (hτ.isometry_gnsRightMul_of_mem_unitary v.property).dist_eq (τ.toGNS q) 0
  rw [← hinner]
  calc (⟪τ.toGNS q, hτ.gnsRightMul (v : A) (τ.toGNS q)⟫_ℂ).re
    _ ≤ ‖τ.toGNS q‖ * ‖hτ.gnsRightMul (v : A) (τ.toGNS q)‖ := gns_re_inner_le _ _
    _ = ‖τ.toGNS q‖ ^ 2 := by rw [hiso, sq]
    _ = (τ p).re := hnorm_q

private lemma gns_norm_toGNS_sqrt_eq_one {τ : A →ₚ[ℂ] ℂ} {x : A} (hx : 0 ≤ x) (htrx : τ x = 1) :
    ‖τ.toGNS (CFC.sqrt x)‖ = 1 := by
  have hsq : ‖τ.toGNS (CFC.sqrt x)‖ ^ 2 = 1 := by
    rw [← RCLike.ofReal_inj (K := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ) (τ.toGNS (CFC.sqrt x))]
    rw [τ.toGNS_apply, UniformSpace.Completion.inner_coe,
      τ.preGNS_inner_def, τ.ofPreGNS_toPreGNS,
      (CFC.sqrt_nonneg x).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self x hx, htrx]
    simp
  nlinarith [norm_nonneg (τ.toGNS (CFC.sqrt x))]

private lemma gns_dist_sq_polar {τ : A →ₚ[ℂ] ℂ} (hτ : PositiveLinearMap.IsTracial τ)
    {x y : A} (hx : 0 ≤ x) (htrx : τ x = 1) (hy : 0 ≤ y) (htry : τ y = 1)
    (hx_u : IsUnit x) (hy_u : IsUnit y) :
    ∃ w : unitary A,
      ‖τ.toGNS (CFC.sqrt x) - hτ.gnsRightMul (w : A) (τ.toGNS (CFC.sqrt y))‖ ^ 2 =
        2 * (1 - buresFidelity τ x y) := by
  let sx := CFC.sqrt x
  let sy := CFC.sqrt y
  have ha_u : IsUnit (sx * sy) :=
    (isUnit_cfc_sqrt_of_isUnit hx hx_u).mul (isUnit_cfc_sqrt_of_isUnit hy hy_u)
  obtain ⟨u, hu⟩ := ha_u
  let w : unitary A := star u.polarUnitary
  refine ⟨w, ?_⟩
  have hpol : (w : A) * (sx * sy) = CFC.abs (sx * sy) := by
    have h1 := u.polarUnitary_mul_sqrt_star_mul
    rw [hu] at h1
    have h2 : (w : A) * ((u.polarUnitary : A) * CFC.sqrt (star (sx * sy) * (sx * sy))) =
        (w : A) * (sx * sy) := congrArg (fun z ↦ (w : A) * z) h1
    rw [← mul_assoc] at h2
    have hw : (w : A) * (u.polarUnitary : A) = 1 :=
      Unitary.star_mul_self_of_mem u.polarUnitary.property
    rw [hw, one_mul] at h2
    simpa [CFC.abs] using h2.symm
  have hnorm_x : ‖τ.toGNS sx‖ = 1 := gns_norm_toGNS_sqrt_eq_one hx htrx
  have hnorm_y : ‖τ.toGNS sy‖ = 1 := gns_norm_toGNS_sqrt_eq_one hy htry
  have hnorm_wy : ‖hτ.gnsRightMul (w : A) (τ.toGNS sy)‖ = 1 := by
    have hiso : ‖hτ.gnsRightMul (w : A) (τ.toGNS sy)‖ = ‖τ.toGNS sy‖ := by
      simpa using (hτ.isometry_gnsRightMul_of_mem_unitary w.property).dist_eq (τ.toGNS sy) 0
    rw [hiso, hnorm_y]
  have hinner :
      (⟪τ.toGNS sx, hτ.gnsRightMul (w : A) (τ.toGNS sy)⟫_ℂ).re = buresFidelity τ x y := by
    have hc : ⟪τ.toGNS sx, hτ.gnsRightMul (w : A) (τ.toGNS sy)⟫_ℂ =
        τ (CFC.abs (sx * sy)) := by
      rw [hτ.inner_toGNS_gnsRightMul, (CFC.sqrt_nonneg x).isSelfAdjoint.star_eq,
        hτ.map_mul_comm (sx * sy) (w : A), hpol]
    rw [hc]
    rfl
  rw [gns_norm_sub_sq, hnorm_x, hnorm_wy, hinner]
  ring

private lemma buresFidelity_le_one_and_triangle_of_isUnit {τ : A →ₚ[ℂ] ℂ}
    (hτ : PositiveLinearMap.IsTracial τ)
    {x y z : A} (hx : 0 ≤ x) (htrx : τ x = 1) (hy : 0 ≤ y) (htry : τ y = 1)
    (hz : 0 ≤ z) (htrz : τ z = 1)
    (hx_u : IsUnit x) (hy_u : IsUnit y) (hz_u : IsUnit z) :
    buresFidelity τ x y ≤ 1 ∧
      Real.sqrt (1 - buresFidelity τ x z) ≤
        Real.sqrt (1 - buresFidelity τ x y) + Real.sqrt (1 - buresFidelity τ y z) := by
  obtain ⟨w₁, hw₁⟩ := gns_dist_sq_polar hτ hx htrx hy htry hx_u hy_u
  obtain ⟨w₂, hw₂⟩ := gns_dist_sq_polar hτ hy htry hz htrz hy_u hz_u
  have hfid_xy : buresFidelity τ x y ≤ 1 := by
    have hnn : 0 ≤ ‖τ.toGNS (CFC.sqrt x) - hτ.gnsRightMul (w₁ : A) (τ.toGNS (CFC.sqrt y))‖ ^ 2 :=
      sq_nonneg _
    linarith
  refine ⟨hfid_xy, ?_⟩
  let ξ := τ.toGNS (CFC.sqrt x)
  let η := hτ.gnsRightMul (w₁ : A) (τ.toGNS (CFC.sqrt y))
  let ζ := hτ.gnsRightMul ((w₂ * w₁ : unitary A) : A) (τ.toGNS (CFC.sqrt z))
  have hηζ : ‖η - ζ‖ ^ 2 = 2 * (1 - buresFidelity τ y z) := by
    have hrew : ζ = hτ.gnsRightMul (w₁ : A) (hτ.gnsRightMul (w₂ : A) (τ.toGNS (CFC.sqrt z))) := by
      simp [ζ, hτ.gnsRightMul_mul]
    have hiso : ‖hτ.gnsRightMul (w₁ : A)
        (τ.toGNS (CFC.sqrt y) - hτ.gnsRightMul (w₂ : A) (τ.toGNS (CFC.sqrt z)))‖ =
        ‖τ.toGNS (CFC.sqrt y) - hτ.gnsRightMul (w₂ : A) (τ.toGNS (CFC.sqrt z))‖ := by
      simpa using (hτ.isometry_gnsRightMul_of_mem_unitary w₁.property).dist_eq
        (τ.toGNS (CFC.sqrt y) - hτ.gnsRightMul (w₂ : A) (τ.toGNS (CFC.sqrt z))) 0
    rw [hrew, ← map_sub, hiso, hw₂]
  have hnorm_x : ‖ξ‖ = 1 := gns_norm_toGNS_sqrt_eq_one hx htrx
  have hnorm_z : ‖ζ‖ = 1 := by
    have hiso : ‖ζ‖ = ‖τ.toGNS (CFC.sqrt z)‖ := by
      change ‖(hτ.gnsRightMul ((w₂ * w₁ : unitary A) : A)) (τ.toGNS (CFC.sqrt z))‖ = _
      simpa using (hτ.isometry_gnsRightMul_of_mem_unitary (w₂ * w₁).property).dist_eq
        (τ.toGNS (CFC.sqrt z)) 0
    rw [hiso, gns_norm_toGNS_sqrt_eq_one hz htrz]
  have hxz_u : IsUnit (CFC.sqrt x * CFC.sqrt z) :=
    (isUnit_cfc_sqrt_of_isUnit hx hx_u).mul (isUnit_cfc_sqrt_of_isUnit hz hz_u)
  have hinner_xz : (⟪ξ, ζ⟫_ℂ).re ≤ buresFidelity τ x z := by
    have hc : ⟪ξ, ζ⟫_ℂ = τ (CFC.sqrt x * CFC.sqrt z * ((w₂ * w₁ : unitary A) : A)) := by
      rw [hτ.inner_toGNS_gnsRightMul, (CFC.sqrt_nonneg x).isSelfAdjoint.star_eq]
    rw [hc]
    exact re_map_mul_unitary_le_buresFidelity hτ hxz_u (w₂ * w₁)
  have hξζ_ge : 2 * (1 - buresFidelity τ x z) ≤ ‖ξ - ζ‖ ^ 2 := by
    rw [gns_norm_sub_sq, hnorm_x, hnorm_z]
    linarith
  have htri : ‖ξ - ζ‖ ≤ ‖ξ - η‖ + ‖η - ζ‖ := by
    simpa only [dist_eq_norm] using dist_triangle ξ η ζ
  have hsq : 2 * (1 - buresFidelity τ x z) ≤ (‖ξ - η‖ + ‖η - ζ‖) ^ 2 :=
    hξζ_ge.trans (pow_le_pow_left₀ (norm_nonneg _) htri 2)
  have h1 : ‖ξ - η‖ = Real.sqrt 2 * Real.sqrt (1 - buresFidelity τ x y) := by
    rw [← Real.sqrt_sq (norm_nonneg _), hw₁, Real.sqrt_mul zero_le_two]
  have h2 : ‖η - ζ‖ = Real.sqrt 2 * Real.sqrt (1 - buresFidelity τ y z) := by
    rw [← Real.sqrt_sq (norm_nonneg _), hηζ, Real.sqrt_mul zero_le_two]
  rw [h1, h2, ← mul_add, mul_pow, Real.sq_sqrt zero_le_two] at hsq
  have hle : 1 - buresFidelity τ x z ≤
      (Real.sqrt (1 - buresFidelity τ x y) + Real.sqrt (1 - buresFidelity τ y z)) ^ 2 := by
    linarith
  exact (Real.sqrt_le_sqrt hle).trans_eq
    (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

private noncomputable def densityReg (τ : A →ₚ[ℂ] ℂ) (x : A) (n : ℕ) : A :=
  let ε : ℝ := ((n : ℝ) + 1)⁻¹
  (1 + ε * (τ 1).re)⁻¹ • (x + algebraMap ℝ A ε)

private lemma isUnit_densityReg [Nontrivial A] {τ : A →ₚ[ℂ] ℂ} (hfaith : τ.IsFaithful)
    {x : A} (hx : 0 ≤ x) (n : ℕ) : IsUnit (densityReg τ x n) := by
  let ε : ℝ := ((n : ℝ) + 1)⁻¹
  have hε : 0 < ε := inv_pos.mpr (by positivity)
  have h1pos : 0 < (τ 1).re := PositiveLinearMap.IsFaithful.map_one_pos hfaith
  have hscale : (1 + ε * (τ 1).re) ≠ 0 := by positivity
  have hle : algebraMap ℝ A ε ≤ x + algebraMap ℝ A ε := le_add_of_nonneg_left hx
  have hsa : IsSelfAdjoint (x + algebraMap ℝ A ε) :=
    hx.isSelfAdjoint.add (algebraMap_nonneg A hε.le).isSelfAdjoint
  have hspec : ∀ r ∈ spectrum ℝ (x + algebraMap ℝ A ε), ε ≤ r :=
    (algebraMap_le_iff_le_spectrum (ha := hsa)).mp hle
  have h0not : (0 : ℝ) ∉ spectrum ℝ (x + algebraMap ℝ A ε) := fun h0 ↦ by
    linarith [hspec 0 h0]
  have hu : IsUnit (x + algebraMap ℝ A ε) := by
    rw [spectrum.notMem_iff, map_zero, zero_sub, IsUnit.neg_iff] at h0not
    exact h0not
  obtain ⟨u, hu_eq⟩ := hu
  refine isUnit_iff_exists.mpr ⟨(1 + ε * (τ 1).re) • (u⁻¹ : Aˣ), ?_, ?_⟩
  · change (1 + ε * (τ 1).re)⁻¹ • (x + algebraMap ℝ A ε) * ((1 + ε * (τ 1).re) • (u⁻¹ : Aˣ)) = 1
    rw [← hu_eq, smul_mul_smul_comm, inv_mul_cancel₀ hscale, one_smul, Units.mul_inv]
  · change ((1 + ε * (τ 1).re) • (u⁻¹ : Aˣ)) * ((1 + ε * (τ 1).re)⁻¹ • (x + algebraMap ℝ A ε)) = 1
    rw [← hu_eq, smul_mul_smul_comm, mul_inv_cancel₀ hscale, one_smul, Units.inv_mul]

private lemma densityReg_nonneg [Nontrivial A] {τ : A →ₚ[ℂ] ℂ} (hfaith : τ.IsFaithful)
    {x : A} (hx : 0 ≤ x) (n : ℕ) : 0 ≤ densityReg τ x n := by
  let ε : ℝ := ((n : ℝ) + 1)⁻¹
  have hε : 0 < ε := inv_pos.mpr (by positivity)
  have h1pos : 0 < (τ 1).re := PositiveLinearMap.IsFaithful.map_one_pos hfaith
  exact smul_nonneg (inv_nonneg.mpr (by positivity)) (add_nonneg hx (algebraMap_nonneg A hε.le))

private lemma map_densityReg [Nontrivial A] {τ : A →ₚ[ℂ] ℂ} (hfaith : τ.IsFaithful)
    {x : A} (htr : τ x = 1) (n : ℕ) : τ (densityReg τ x n) = 1 := by
  let ε : ℝ := ((n : ℝ) + 1)⁻¹
  have h1pos : 0 < (τ 1).re := PositiveLinearMap.IsFaithful.map_one_pos hfaith
  have h1 : τ 1 = ((τ 1).re : ℂ) :=
    Complex.ext rfl (Complex.le_def.mp (τ.map_nonneg zero_le_one)).2.symm
  dsimp [densityReg]
  rw [← Complex.coe_smul, map_smul, map_add, Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul,
    map_smul, htr, h1, smul_eq_mul, smul_eq_mul]
  norm_cast
  have hne : (1 + ε * (τ 1).re : ℝ) ≠ 0 := by positivity
  field_simp [hne]

omit [StarOrderedRing A] in
private lemma tendsto_densityReg (τ : A →ₚ[ℂ] ℂ) (x : A) :
    Tendsto (densityReg τ x) atTop (𝓝 x) := by
  have hε : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hscale : Tendsto (fun n : ℕ ↦ (1 + ((n : ℝ) + 1)⁻¹ * (τ 1).re)⁻¹) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 + ((n : ℝ) + 1)⁻¹ * (τ 1).re) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (hε.mul tendsto_const_nhds)
    simpa using h1.inv₀ one_ne_zero
  have hsum : Tendsto (fun n : ℕ ↦ x + algebraMap ℝ A ((n : ℝ) + 1)⁻¹) atTop (𝓝 x) := by
    have h0 : Tendsto (fun n : ℕ ↦ algebraMap ℝ A ((n : ℝ) + 1)⁻¹) atTop (𝓝 (algebraMap ℝ A 0)) :=
      (Algebra.linearMap ℝ A).toContinuousLinearMap.continuous.continuousAt.tendsto.comp hε
    simpa using tendsto_const_nhds.add h0
  have hsmul : Tendsto (fun n : ℕ ↦
      (1 + ((n : ℝ) + 1)⁻¹ * (τ 1).re)⁻¹ • (x + algebraMap ℝ A ((n : ℝ) + 1)⁻¹))
      atTop (𝓝 ((1 : ℝ) • x)) := hscale.smul hsum
  rw [one_smul] at hsmul
  exact hsmul

private lemma tendsto_cfc_sqrt_densityReg [Nontrivial A] {τ : A →ₚ[ℂ] ℂ} (hfaith : τ.IsFaithful)
    {x : A} (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ ↦ CFC.sqrt (densityReg τ x n)) atTop (𝓝 (CFC.sqrt x)) := by
  have hwithin : Tendsto (densityReg τ x) atTop (nhdsWithin x {a : A | 0 ≤ a}) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_densityReg τ x)
      (Eventually.of_forall (densityReg_nonneg hfaith hx))
  exact (CFC.continuousOn_sqrt x hx).tendsto.comp hwithin

private lemma tendsto_buresFidelity_densityReg [Nontrivial A] {τ : A →ₚ[ℂ] ℂ}
    (hfaith : τ.IsFaithful) {x y : A} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Tendsto (fun n : ℕ ↦ buresFidelity τ (densityReg τ x n) (densityReg τ y n))
      atTop (𝓝 (buresFidelity τ x y)) := by
  have hτ : Continuous (τ : A → ℂ) :=
    (PositiveContinuousLinearMap.ofClass τ).toContinuousLinearMap.continuous
  have hprod : Tendsto (fun n : ℕ ↦ CFC.sqrt (densityReg τ x n) * CFC.sqrt (densityReg τ y n))
      atTop (𝓝 (CFC.sqrt x * CFC.sqrt y)) :=
    (tendsto_cfc_sqrt_densityReg hfaith hx).mul (tendsto_cfc_sqrt_densityReg hfaith hy)
  have habs := CFC.continuous_abs.continuousAt.tendsto.comp hprod
  have hmap := hτ.continuousAt.tendsto.comp habs
  exact Complex.continuous_re.continuousAt.tendsto.comp hmap

/-- For a faithful tracial functional `τ` and any `x, y ∈ densitySpace A τ`, the Bures fidelity
satisfies `buresFidelity τ x.val y.val ≤ 1`. -/
theorem buresFidelity_le_one {τ : A →ₚ[ℂ] ℂ} (hτ : PositiveLinearMap.IsTracial τ)
    (hfaith : τ.IsFaithful) (x y : densitySpace A τ) : buresFidelity τ x.val y.val ≤ 1 := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · exfalso
    have h0 : x.val = 0 := Subsingleton.elim _ _
    have h1 := x.property.2
    rw [h0, map_zero] at h1
    exact zero_ne_one h1
  · refine le_of_tendsto (tendsto_buresFidelity_densityReg hfaith x.property.1 y.property.1)
      (Eventually.of_forall fun n ↦ ?_)
    exact (buresFidelity_le_one_and_triangle_of_isUnit hτ
      (densityReg_nonneg hfaith x.property.1 n) (map_densityReg hfaith x.property.2 n)
      (densityReg_nonneg hfaith y.property.1 n) (map_densityReg hfaith y.property.2 n)
      (densityReg_nonneg hfaith y.property.1 n) (map_densityReg hfaith y.property.2 n)
      (isUnit_densityReg hfaith x.property.1 n) (isUnit_densityReg hfaith y.property.1 n)
      (isUnit_densityReg hfaith y.property.1 n)).1

/-- Square of the Bures distance: `buresDist τ x y ^ 2 = 1 - buresFidelity τ x.val y.val`. -/
theorem buresDist_sq {τ : A →ₚ[ℂ] ℂ} (hτ : PositiveLinearMap.IsTracial τ) (hfaith : τ.IsFaithful)
    (x y : densitySpace A τ) :
    buresDist τ x y ^ 2 = 1 - buresFidelity τ x.val y.val :=
  Real.sq_sqrt (sub_nonneg.mpr (buresFidelity_le_one hτ hfaith x y))

/-- Triangle inequality for the Bures distance on `densitySpace A τ`. -/
theorem buresDist_triangle {τ : A →ₚ[ℂ] ℂ} (hτ : PositiveLinearMap.IsTracial τ)
    (hfaith : τ.IsFaithful) (x y z : densitySpace A τ) :
    buresDist τ x z ≤ buresDist τ x y + buresDist τ y z := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · exfalso
    have h0 : x.val = 0 := Subsingleton.elim _ _
    have h1 := x.property.2
    rw [h0, map_zero] at h1
    exact zero_ne_one h1
  · have hxz : Tendsto (fun n : ℕ ↦
        Real.sqrt (1 - buresFidelity τ (densityReg τ x.val n) (densityReg τ z.val n)))
        atTop (𝓝 (buresDist τ x z)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp
        (tendsto_const_nhds.sub
          (tendsto_buresFidelity_densityReg hfaith x.property.1 z.property.1))
    have hxy : Tendsto (fun n : ℕ ↦
        Real.sqrt (1 - buresFidelity τ (densityReg τ x.val n) (densityReg τ y.val n)))
        atTop (𝓝 (buresDist τ x y)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp
        (tendsto_const_nhds.sub
          (tendsto_buresFidelity_densityReg hfaith x.property.1 y.property.1))
    have hyz : Tendsto (fun n : ℕ ↦
        Real.sqrt (1 - buresFidelity τ (densityReg τ y.val n) (densityReg τ z.val n)))
        atTop (𝓝 (buresDist τ y z)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp
        (tendsto_const_nhds.sub
          (tendsto_buresFidelity_densityReg hfaith y.property.1 z.property.1))
    refine le_of_tendsto_of_tendsto' hxz (hxy.add hyz) fun n ↦ ?_
    exact (buresFidelity_le_one_and_triangle_of_isUnit hτ
      (densityReg_nonneg hfaith x.property.1 n) (map_densityReg hfaith x.property.2 n)
      (densityReg_nonneg hfaith y.property.1 n) (map_densityReg hfaith y.property.2 n)
      (densityReg_nonneg hfaith z.property.1 n) (map_densityReg hfaith z.property.2 n)
      (isUnit_densityReg hfaith x.property.1 n) (isUnit_densityReg hfaith y.property.1 n)
      (isUnit_densityReg hfaith z.property.1 n)).2

private noncomputable def resolventPolarApprox (a : A) (n : ℕ) : A :=
  a * cfc (fun r : ℝ ↦ (r + ((n : ℝ) + 1)⁻¹)⁻¹) (CFC.abs a)

private lemma resolventPolarApprox_star_mul_le_one (a : A) (n : ℕ) :
    star (resolventPolarApprox a n) * resolventPolarApprox a n ≤ 1 := by
  let p : A := CFC.abs a
  have hp : 0 ≤ p := CFC.abs_nonneg a
  let invP : A := cfc (fun r : ℝ ↦ (r + ((n : ℝ) + 1)⁻¹)⁻¹) p
  have hinvP_sa : IsSelfAdjoint invP := IsSelfAdjoint.cfc
  have hcont_inv : ContinuousOn (fun r : ℝ ↦ (r + ((n : ℝ) + 1)⁻¹)⁻¹) (spectrum ℝ p) := by
    refine ContinuousOn.inv₀ (continuousOn_id.add continuousOn_const) fun r hr ↦ ?_
    have hr0 : 0 ≤ r := spectrum_nonneg_of_nonneg hp hr
    have hε : 0 < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
    linarith
  have hcont_sq : ContinuousOn (fun r : ℝ ↦ r ^ 2) (spectrum ℝ p) := continuousOn_id.pow 2
  have hcont_12 : ContinuousOn (fun r : ℝ ↦ (r + ((n : ℝ) + 1)⁻¹)⁻¹ * r ^ 2) (spectrum ℝ p) :=
    hcont_inv.mul hcont_sq
  have h1 : star (resolventPolarApprox a n) * resolventPolarApprox a n =
      invP * (p * p) * invP := by
    change star (a * invP) * (a * invP) = invP * (p * p) * invP
    rw [star_mul, hinvP_sa.star_eq, mul_assoc, ← mul_assoc (star a) a, ← CFC.abs_mul_abs a,
      ← mul_assoc]
  have hpp : p * p = cfc (fun r : ℝ ↦ r ^ 2) p := by
    calc p * p = cfc id p * cfc id p := by rw [cfc_id ℝ p]
      _ = cfc (fun r : ℝ ↦ id r * id r) p :=
          (cfc_mul id id p continuousOn_id continuousOn_id).symm
      _ = cfc (fun r : ℝ ↦ r ^ 2) p := cfc_congr fun r _ ↦ (sq r).symm
  have h12 : invP * (p * p) = cfc (fun r : ℝ ↦ (r + ((n : ℝ) + 1)⁻¹)⁻¹ * r ^ 2) p := by
    rw [hpp, ← cfc_mul (fun r : ℝ ↦ (r + ((n : ℝ) + 1)⁻¹)⁻¹) (fun r : ℝ ↦ r ^ 2) p
      hcont_inv hcont_sq]
  have h2 : invP * (p * p) * invP =
      cfc (fun r : ℝ ↦ r ^ 2 * (r + ((n : ℝ) + 1)⁻¹)⁻¹ ^ 2) p := by
    rw [h12, ← cfc_mul (fun r : ℝ ↦ (r + ((n : ℝ) + 1)⁻¹)⁻¹ * r ^ 2)
      (fun r : ℝ ↦ (r + ((n : ℝ) + 1)⁻¹)⁻¹) p hcont_12 hcont_inv]
    exact cfc_congr fun r _ ↦ by ring
  rw [h1, h2]
  refine cfc_le_one (fun r : ℝ ↦ r ^ 2 * (r + ((n : ℝ) + 1)⁻¹)⁻¹ ^ 2) p fun r hr ↦ ?_
  have hr0 : 0 ≤ r := spectrum_nonneg_of_nonneg hp hr
  have hε : 0 < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
  have hden : 0 < r + ((n : ℝ) + 1)⁻¹ := by positivity
  rw [← mul_pow, sq_le_one_iff_abs_le_one, abs_of_nonneg (by positivity), mul_inv_le_iff₀ hden,
    one_mul]
  linarith

private lemma resolventPolarApprox_mul_star_le_one (a : A) (n : ℕ) :
    resolventPolarApprox a n * star (resolventPolarApprox a n) ≤ 1 := by
  have hle : ‖star (resolventPolarApprox a n) * resolventPolarApprox a n‖ ≤ 1 :=
    (norm_le_one_iff_of_nonneg (star (resolventPolarApprox a n) * resolventPolarApprox a n)
      (star_mul_self_nonneg _)).mpr (resolventPolarApprox_star_mul_le_one a n)
  have hnorm_eq : ‖resolventPolarApprox a n * star (resolventPolarApprox a n)‖ =
      ‖star (resolventPolarApprox a n) * resolventPolarApprox a n‖ := by
    rw [CStarRing.norm_self_mul_star, CStarRing.norm_star_mul_self]
  exact (norm_le_one_iff_of_nonneg (resolventPolarApprox a n * star (resolventPolarApprox a n))
    (mul_star_self_nonneg _)).mp (hnorm_eq.le.trans hle)

private lemma tendsto_star_mul_resolventPolarApprox (a : A) :
    Tendsto (fun n : ℕ ↦ star a * resolventPolarApprox a n) atTop (𝓝 (CFC.abs a)) := by
  let p : A := CFC.abs a
  have hp : 0 ≤ p := CFC.abs_nonneg a
  have hrew : (fun n : ℕ ↦ star a * resolventPolarApprox a n) =
      fun n : ℕ ↦ cfc (fun r : ℝ ↦ r ^ 2 * (r + ((n : ℝ) + 1)⁻¹)⁻¹) p := by
    ext n
    have hcont_inv : ContinuousOn (fun r : ℝ ↦ (r + ((n : ℝ) + 1)⁻¹)⁻¹) (spectrum ℝ p) := by
      refine ContinuousOn.inv₀ (continuousOn_id.add continuousOn_const) fun r hr ↦ ?_
      have hr0 : 0 ≤ r := spectrum_nonneg_of_nonneg hp hr
      have hε : 0 < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
      linarith
    have hpp : p * p = cfc (fun r : ℝ ↦ r ^ 2) p := by
      calc p * p = cfc id p * cfc id p := by rw [cfc_id ℝ p]
        _ = cfc (fun r : ℝ ↦ id r * id r) p :=
            (cfc_mul id id p continuousOn_id continuousOn_id).symm
        _ = cfc (fun r : ℝ ↦ r ^ 2) p := cfc_congr fun r _ ↦ (sq r).symm
    change star a * (a * cfc (fun r : ℝ ↦ (r + ((n : ℝ) + 1)⁻¹)⁻¹) p) = _
    rw [← mul_assoc, ← CFC.abs_mul_abs a]
    change (p * p) * cfc (fun r : ℝ ↦ (r + ((n : ℝ) + 1)⁻¹)⁻¹) p = _
    rw [hpp, ← cfc_mul (fun r : ℝ ↦ r ^ 2) (fun r : ℝ ↦ (r + ((n : ℝ) + 1)⁻¹)⁻¹) p
      (continuousOn_id.pow 2) hcont_inv]
  rw [hrew, Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨N, hN⟩ := exists_nat_gt (δ⁻¹)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hcont_f : ContinuousOn (fun r : ℝ ↦ r ^ 2 * (r + ((n : ℝ) + 1)⁻¹)⁻¹) (spectrum ℝ p) := by
    refine (continuousOn_id.pow 2).mul
      (ContinuousOn.inv₀ (continuousOn_id.add continuousOn_const) fun r hr ↦ ?_)
    have hr0 : 0 ≤ r := spectrum_nonneg_of_nonneg hp hr
    have hε : 0 < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
    linarith
  rw [dist_eq_norm]
  change ‖cfc (fun r : ℝ ↦ r ^ 2 * (r + ((n : ℝ) + 1)⁻¹)⁻¹) p - p‖ < δ
  have hsub : cfc (fun r : ℝ ↦ r ^ 2 * (r + ((n : ℝ) + 1)⁻¹)⁻¹) p - p =
      cfc (fun r : ℝ ↦ r ^ 2 * (r + ((n : ℝ) + 1)⁻¹)⁻¹ - id r) p := by
    calc cfc (fun r : ℝ ↦ r ^ 2 * (r + ((n : ℝ) + 1)⁻¹)⁻¹) p - p
      _ = cfc (fun r : ℝ ↦ r ^ 2 * (r + ((n : ℝ) + 1)⁻¹)⁻¹) p - cfc id p := by rw [cfc_id ℝ p]
      _ = cfc (fun r : ℝ ↦ r ^ 2 * (r + ((n : ℝ) + 1)⁻¹)⁻¹ - id r) p :=
          (cfc_sub (fun r : ℝ ↦ r ^ 2 * (r + ((n : ℝ) + 1)⁻¹)⁻¹) id p).symm
  rw [hsub]
  have hε : 0 < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
  refine (norm_cfc_le hε.le fun r hr ↦ ?_).trans_lt ?_
  · have hr0 : 0 ≤ r := spectrum_nonneg_of_nonneg hp hr
    have hden : 0 < r + ((n : ℝ) + 1)⁻¹ := by positivity
    have hid : r ^ 2 * (r + ((n : ℝ) + 1)⁻¹)⁻¹ - id r =
        -(((n : ℝ) + 1)⁻¹ * (r * (r + ((n : ℝ) + 1)⁻¹)⁻¹)) := by
      dsimp [id]
      field_simp [hden.ne']
      ring
    have hfrac : r * (r + ((n : ℝ) + 1)⁻¹)⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ hden, one_mul]
      linarith
    rw [hid, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
    calc ((n : ℝ) + 1)⁻¹ * (r * (r + ((n : ℝ) + 1)⁻¹)⁻¹)
      _ ≤ ((n : ℝ) + 1)⁻¹ * 1 := mul_le_mul_of_nonneg_left hfrac hε.le
      _ = ((n : ℝ) + 1)⁻¹ := mul_one _
  · have hn' : δ⁻¹ < (n : ℝ) + 1 := hN.trans (by exact_mod_cast Nat.lt_succ_of_le hn)
    exact inv_lt_of_inv_lt₀ hδ hn'

private lemma tendsto_gns_sqrt_left_of_fid_one {τ : A →ₚ[ℂ] ℂ}
    (hτ : PositiveLinearMap.IsTracial τ)
    {x y : A} (hx : 0 ≤ x) (htrx : τ x = 1) (hy : 0 ≤ y) (htry : τ y = 1)
    (hfid : τ (CFC.abs (CFC.sqrt x * CFC.sqrt y)) = 1) :
    Tendsto (fun n : ℕ ↦ τ.toGNS (resolventPolarApprox (CFC.sqrt x * CFC.sqrt y) n * CFC.sqrt y))
      atTop (𝓝 (τ.toGNS (CFC.sqrt x))) := by
  let s := CFC.sqrt x
  let t := CFC.sqrt y
  let a := s * t
  let c := resolventPolarApprox a
  have hcont : Continuous (τ : A → ℂ) :=
    (PositiveContinuousLinearMap.ofClass τ).toContinuousLinearMap.continuous
  have hτ_sc : Tendsto (fun n : ℕ ↦ τ (star a * c n)) atTop (𝓝 1) := by
    have h1 := hcont.continuousAt.tendsto.comp (tendsto_star_mul_resolventPolarApprox a)
    rwa [hfid] at h1
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hre : Tendsto (fun n : ℕ ↦ (τ (star a * c n)).re) atTop (𝓝 1) :=
    (Complex.continuous_re.continuousAt.tendsto.comp hτ_sc).trans (by simp)
  rw [Metric.tendsto_atTop] at hre
  obtain ⟨N, hN⟩ := hre (δ ^ 2 / 2) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hdiff : ‖τ.toGNS (s - c n * t)‖ ^ 2 ≤ 2 * (1 - (τ (star a * c n)).re) := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (τ.toGNS (s - c n * t)),
      τ.toGNS_apply, UniformSpace.Completion.inner_coe,
      τ.preGNS_inner_def, τ.ofPreGNS_toPreGNS]
    have hss : τ (star s * s) = 1 := by
      rw [(CFC.sqrt_nonneg x).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self x hx, htrx]
    have hct : (τ (star (c n * t) * (c n * t))).re ≤ 1 := by
      have h1 : star (c n * t) * (c n * t) = t * (star (c n) * c n) * t := by
        rw [star_mul, (CFC.sqrt_nonneg y).isSelfAdjoint.star_eq]
        change t * star (c n) * (c n * t) = t * (star (c n) * c n) * t
        simp only [mul_assoc]
      have h4 : t * (star (c n) * c n) * t ≤ y := by
        have := (CFC.sqrt_nonneg y).isSelfAdjoint.conjugate_le_conjugate
          (resolventPolarApprox_star_mul_le_one a n)
        simpa [t, CFC.sqrt_mul_sqrt_self y hy] using this
      have h5 := (Complex.le_def.mp (OrderHomClass.mono τ (h1.le.trans h4))).1
      rwa [htry, Complex.one_re] at h5
    have ht_star : t = star t := (CFC.sqrt_nonneg y).isSelfAdjoint.star_eq.symm
    have hcross : τ (star s * (c n * t)) = τ (star a * c n) := by
      rw [← mul_assoc, hτ.map_mul_comm (star s * c n) t, ← mul_assoc, ht_star]
      change τ (star t * star s * c n) = τ (star (s * t) * c n)
      rw [star_mul]
    have hcross2 : τ (star (c n * t) * s) = star (τ (star a * c n)) := by
      calc τ (star (c n * t) * s)
        _ = τ (star (star s * (c n * t))) := by
            congr 1
            simp [star_mul, mul_assoc]
        _ = star (τ (star s * (c n * t))) := map_star τ _
        _ = star (τ (star a * c n)) := congrArg star hcross
    have hexp : τ (star (s - c n * t) * (s - c n * t)) =
        τ (star s * s) + τ (star (c n * t) * (c n * t)) -
          (τ (star s * (c n * t)) + τ (star (c n * t) * s)) := by
      rw [star_sub, sub_mul, mul_sub, mul_sub, map_sub, map_sub, map_sub]
      ring
    have hre_eq : (τ (star (s - c n * t) * (s - c n * t))).re =
        1 + (τ (star (c n * t) * (c n * t))).re - 2 * (τ (star a * c n)).re := by
      rw [hexp, hss, hcross, hcross2]
      simp [Complex.add_re, Complex.sub_re]
      ring
    simp only [RCLike.re_to_complex]
    linarith
  have hclose : 1 - (τ (star a * c n)).re < δ ^ 2 / 2 := by
    have := hN n hn
    rw [Real.dist_eq, abs_sub_comm] at this
    exact (le_abs_self _).trans_lt this
  have hnorm_lt : ‖τ.toGNS s - τ.toGNS (c n * t)‖ < δ := by
    rw [← map_sub, ← sq_lt_sq₀ (norm_nonneg _) hδ.le]
    linarith
  rwa [dist_eq_norm, norm_sub_rev]

private lemma tendsto_gns_sqrt_right_of_fid_one {τ : A →ₚ[ℂ] ℂ}
    (hτ : PositiveLinearMap.IsTracial τ)
    {x y : A} (hx : 0 ≤ x) (htrx : τ x = 1) (hy : 0 ≤ y) (htry : τ y = 1)
    (hfid : τ (CFC.abs (CFC.sqrt x * CFC.sqrt y)) = 1) :
    Tendsto (fun n : ℕ ↦
        τ.toGNS (star (resolventPolarApprox (CFC.sqrt x * CFC.sqrt y) n) * CFC.sqrt x))
      atTop (𝓝 (τ.toGNS (CFC.sqrt y))) := by
  let s := CFC.sqrt x
  let t := CFC.sqrt y
  let a := s * t
  let c := resolventPolarApprox a
  have hcont : Continuous (τ : A → ℂ) :=
    (PositiveContinuousLinearMap.ofClass τ).toContinuousLinearMap.continuous
  have hτ_sc : Tendsto (fun n : ℕ ↦ τ (star a * c n)) atTop (𝓝 1) := by
    have h1 := hcont.continuousAt.tendsto.comp (tendsto_star_mul_resolventPolarApprox a)
    rwa [hfid] at h1
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hre : Tendsto (fun n : ℕ ↦ (τ (star a * c n)).re) atTop (𝓝 1) :=
    (Complex.continuous_re.continuousAt.tendsto.comp hτ_sc).trans (by simp)
  rw [Metric.tendsto_atTop] at hre
  obtain ⟨N, hN⟩ := hre (δ ^ 2 / 2) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hdiff : ‖τ.toGNS (t - star (c n) * s)‖ ^ 2 ≤ 2 * (1 - (τ (star a * c n)).re) := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (τ.toGNS (t - star (c n) * s)),
      τ.toGNS_apply, UniformSpace.Completion.inner_coe,
      τ.preGNS_inner_def, τ.ofPreGNS_toPreGNS]
    have htt : τ (star t * t) = 1 := by
      rw [(CFC.sqrt_nonneg y).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self y hy, htry]
    have hcs : (τ (star (star (c n) * s) * (star (c n) * s))).re ≤ 1 := by
      have h1 : star (star (c n) * s) * (star (c n) * s) = s * (c n * star (c n)) * s := by
        rw [star_mul, star_star, (CFC.sqrt_nonneg x).isSelfAdjoint.star_eq]
        simp only [s, mul_assoc]
      have h4 : s * (c n * star (c n)) * s ≤ x := by
        have := (CFC.sqrt_nonneg x).isSelfAdjoint.conjugate_le_conjugate
          (resolventPolarApprox_mul_star_le_one a n)
        simpa [s, CFC.sqrt_mul_sqrt_self x hx] using this
      have h5 := (Complex.le_def.mp (OrderHomClass.mono τ (h1.le.trans h4))).1
      rwa [htrx, Complex.one_re] at h5
    have ht_star : t = star t := (CFC.sqrt_nonneg y).isSelfAdjoint.star_eq.symm
    have hcross2 : τ (star (star (c n) * s) * t) = τ (star a * c n) := by
      rw [star_mul, star_star, mul_assoc, ← mul_assoc, hτ.map_mul_comm (star s * c n) t,
        ← mul_assoc, ht_star]
      change τ (star t * star s * c n) = τ (star (s * t) * c n)
      rw [star_mul]
    have hcross : τ (star t * (star (c n) * s)) = star (τ (star a * c n)) := by
      rw [← hcross2, ← map_star τ, star_mul, star_star]
    have hexp : τ (star (t - star (c n) * s) * (t - star (c n) * s)) =
        τ (star t * t) + τ (star (star (c n) * s) * (star (c n) * s)) -
          (τ (star t * (star (c n) * s)) + τ (star (star (c n) * s) * t)) := by
      rw [star_sub, sub_mul, mul_sub, mul_sub, map_sub, map_sub, map_sub]
      ring
    have hre_eq : (τ (star (t - star (c n) * s) * (t - star (c n) * s))).re =
        1 + (τ (star (star (c n) * s) * (star (c n) * s))).re - 2 * (τ (star a * c n)).re := by
      rw [hexp, htt, hcross, hcross2]
      simp [Complex.add_re, Complex.sub_re]
      ring
    simp only [RCLike.re_to_complex]
    linarith
  have hclose : 1 - (τ (star a * c n)).re < δ ^ 2 / 2 := by
    have := hN n hn
    rw [Real.dist_eq, abs_sub_comm] at this
    exact (le_abs_self _).trans_lt this
  have hnorm_lt : ‖τ.toGNS t - τ.toGNS (star (c n) * s)‖ < δ := by
    rw [← map_sub, ← sq_lt_sq₀ (norm_nonneg _) hδ.le]
    linarith
  rwa [dist_eq_norm, norm_sub_rev]

private lemma toGNS_injective_of_isFaithful {τ : A →ₚ[ℂ] ℂ} (hfaith : τ.IsFaithful) :
    Function.Injective τ.toGNS := by
  intro x y hxy
  have h0 : τ.toGNS (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  have hnorm : ((‖τ.toGNS (x - y)‖ ^ 2 : ℝ) : ℂ) = 0 := by simp [h0]
  rw [τ.toGNS_apply, UniformSpace.Completion.norm_coe, Complex.ofReal_pow, τ.preGNS_norm_sq,
    τ.ofPreGNS_toPreGNS] at hnorm
  exact sub_eq_zero.mp (hfaith (x - y) hnorm)

/-- Definiteness of the Bures distance (Farenick--Rahaman 2017, Theorem 2.6): if
`buresDist τ x y = 0` for a faithful tracial functional `τ`, then `x = y`. -/
theorem eq_of_buresDist_eq_zero {τ : A →ₚ[ℂ] ℂ} (hτ : PositiveLinearMap.IsTracial τ)
    (hfaith : τ.IsFaithful) {x y : densitySpace A τ} (h0 : buresDist τ x y = 0) : x = y := by
  have hfid_re : buresFidelity τ x.val y.val = 1 := by
    have hsq := buresDist_sq hτ hfaith x y
    rw [h0, zero_pow two_ne_zero] at hsq
    linarith
  have hfid : τ (CFC.abs (CFC.sqrt x.val * CFC.sqrt y.val)) = 1 := by
    rw [← ofReal_buresFidelity τ x.val y.val, hfid_re, Complex.ofReal_one]
  let s : A := CFC.sqrt x.val
  let t : A := CFC.sqrt y.val
  let c := resolventPolarApprox (s * t)
  have hlim1 := tendsto_gns_sqrt_left_of_fid_one hτ
    x.property.1 x.property.2 y.property.1 y.property.2 hfid
  have hlim2 := tendsto_gns_sqrt_right_of_fid_one hτ
    x.property.1 x.property.2 y.property.1 y.property.2 hfid
  have hleft_x : Tendsto (fun n : ℕ ↦ τ.toGNS (s * (c n * t))) atTop (𝓝 (τ.toGNS x.val)) := by
    have h1 := (τ.gnsNonUnitalStarAlgHom s).continuous.continuousAt.tendsto.comp hlim1
    have hrew1 : ((τ.gnsNonUnitalStarAlgHom s) ∘ fun n : ℕ ↦ τ.toGNS (c n * t)) =
        fun n : ℕ ↦ τ.toGNS (s * (c n * t)) := by
      ext n
      dsimp only [Function.comp_apply]
      rw [τ.toGNS_apply, τ.toGNS_apply, τ.gnsNonUnitalStarAlgHom_apply_coe,
        τ.leftMulMapPreGNS_apply, τ.ofPreGNS_toPreGNS]
    have hrew2 : (τ.gnsNonUnitalStarAlgHom s) (τ.toGNS s) = τ.toGNS x.val := by
      rw [τ.toGNS_apply, τ.toGNS_apply, τ.gnsNonUnitalStarAlgHom_apply_coe,
        τ.leftMulMapPreGNS_apply, τ.ofPreGNS_toPreGNS, CFC.sqrt_mul_sqrt_self x.val x.property.1]
    change Tendsto ((τ.gnsNonUnitalStarAlgHom s) ∘ fun n : ℕ ↦ τ.toGNS (c n * t)) atTop
      (𝓝 ((τ.gnsNonUnitalStarAlgHom s) (τ.toGNS s))) at h1
    rwa [hrew1, hrew2] at h1
  have hleft_y : Tendsto (fun n : ℕ ↦ τ.toGNS (t * (star (c n) * s))) atTop
      (𝓝 (τ.toGNS y.val)) := by
    have h2 := (τ.gnsNonUnitalStarAlgHom t).continuous.continuousAt.tendsto.comp hlim2
    have hrew1 : ((τ.gnsNonUnitalStarAlgHom t) ∘ fun n : ℕ ↦ τ.toGNS (star (c n) * s)) =
        fun n : ℕ ↦ τ.toGNS (t * (star (c n) * s)) := by
      ext n
      dsimp only [Function.comp_apply]
      rw [τ.toGNS_apply, τ.toGNS_apply, τ.gnsNonUnitalStarAlgHom_apply_coe,
        τ.leftMulMapPreGNS_apply, τ.ofPreGNS_toPreGNS]
    have hrew2 : (τ.gnsNonUnitalStarAlgHom t) (τ.toGNS t) = τ.toGNS y.val := by
      rw [τ.toGNS_apply, τ.toGNS_apply, τ.gnsNonUnitalStarAlgHom_apply_coe,
        τ.leftMulMapPreGNS_apply, τ.ofPreGNS_toPreGNS, CFC.sqrt_mul_sqrt_self y.val y.property.1]
    change Tendsto ((τ.gnsNonUnitalStarAlgHom t) ∘ fun n : ℕ ↦ τ.toGNS (star (c n) * s)) atTop
      (𝓝 ((τ.gnsNonUnitalStarAlgHom t) (τ.toGNS t))) at h2
    rwa [hrew1, hrew2] at h2
  have hconj_y : Tendsto (fun n : ℕ ↦ τ.toGNS (s * (c n * t))) atTop (𝓝 (τ.toGNS y.val)) := by
    have h3 := hτ.gnsConj.continuous.continuousAt.tendsto.comp hleft_y
    have hrew : (hτ.gnsConj ∘ fun n : ℕ ↦ τ.toGNS (t * (star (c n) * s))) =
        fun n : ℕ ↦ τ.toGNS (s * (c n * t)) := by
      ext n
      dsimp only [Function.comp_apply]
      rw [hτ.gnsConj_apply_toGNS, star_mul, star_mul, star_star,
        (CFC.sqrt_nonneg x.val).isSelfAdjoint.star_eq,
        (CFC.sqrt_nonneg y.val).isSelfAdjoint.star_eq, mul_assoc]
    change Tendsto (hτ.gnsConj ∘ fun n : ℕ ↦ τ.toGNS (t * (star (c n) * s))) atTop
      (𝓝 (hτ.gnsConj (τ.toGNS y.val))) at h3
    rw [hrew, hτ.gnsConj_apply_toGNS, y.property.1.isSelfAdjoint.star_eq] at h3
    exact h3
  have hgns_eq : τ.toGNS x.val = τ.toGNS y.val := tendsto_nhds_unique hleft_x hconj_y
  exact Subtype.ext (toGNS_injective_of_isFaithful hfaith hgns_eq)

/-- **Farenick--Rahaman Bures metric** (Farenick--Rahaman 2017, Theorem 2.6): for any unital
$C^*$-algebra `A` and any faithful tracial positive linear functional `τ : A →ₚ[ℂ] ℂ`,
`buresDist τ` defines a genuine `MetricSpace` structure on `densitySpace A τ`. -/
@[expose, instance_reducible]
noncomputable def buresMetricSpace {τ : A →ₚ[ℂ] ℂ} (hτ : PositiveLinearMap.IsTracial τ)
    (hfaith : τ.IsFaithful) : MetricSpace (densitySpace A τ) where
  dist := buresDist τ
  dist_self := buresDist_self τ
  dist_comm := buresDist_comm hτ
  dist_triangle := buresDist_triangle hτ hfaith
  eq_of_dist_eq_zero := eq_of_buresDist_eq_zero hτ hfaith

@[simp]
lemma buresMetricSpace_dist {τ : A →ₚ[ℂ] ℂ} (hτ : PositiveLinearMap.IsTracial τ)
    (hfaith : τ.IsFaithful) (x y : densitySpace A τ) :
    @dist _ (buresMetricSpace hτ hfaith).toDist x y = buresDist τ x y := by
  rfl

end BuresMetric

namespace ExtendedLipSeminorm

section QuantumDensityMetric

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The **quantum density distance** `d_L^τ(x, y) = mk_L(Φ_τ(x), Φ_τ(y))` on `densitySpace A τ`
induced by an extended Lip-seminorm `L` and a tracial functional `τ`. -/
noncomputable def quantumDensityDist (L : ExtendedLipSeminorm A) {τ : A →ₚ[ℂ] ℂ}
    (hτ : PositiveLinearMap.IsTracial τ) (x y : densitySpace A τ) : ℝ :=
  mongeKantorovichDist L (stateOfDensity hτ x) (stateOfDensity hτ y)

/-- Definitional unfolding of `PaperLib.CStarAlgebra.ExtendedLipSeminorm.quantumDensityDist`. -/
lemma quantumDensityDist_def (L : ExtendedLipSeminorm A) {τ : A →ₚ[ℂ] ℂ}
    (hτ : PositiveLinearMap.IsTracial τ) (x y : densitySpace A τ) :
    quantumDensityDist L hτ x y =
      mongeKantorovichDist L (stateOfDensity hτ x) (stateOfDensity hτ y) := by
  rfl

/-- The genuine `MetricSpace` on `densitySpace A τ` induced by an $L$-seminorm `L` via the
injective embedding `stateOfDensity hτ : densitySpace A τ ↪ TauCeti.stateSpace A`. -/
@[expose, instance_reducible]
noncomputable def quantumDensityMetricSpace (L : ExtendedLipSeminorm A) (hL : IsLSeminorm L)
    {τ : A →ₚ[ℂ] ℂ} (hτ : PositiveLinearMap.IsTracial τ) (hfaith : τ.IsFaithful) :
    MetricSpace (densitySpace A τ) :=
  @MetricSpace.induced (densitySpace A τ) (TauCeti.stateSpace A) (stateOfDensity hτ)
    (stateOfDensity_injective hτ hfaith) hL.metricSpace

@[simp]
lemma quantumDensityMetricSpace_dist (L : ExtendedLipSeminorm A) (hL : IsLSeminorm L)
    {τ : A →ₚ[ℂ] ℂ} (hτ : PositiveLinearMap.IsTracial τ) (hfaith : τ.IsFaithful)
    (x y : densitySpace A τ) :
    @dist _ (quantumDensityMetricSpace L hL hτ hfaith).toDist x y =
      quantumDensityDist L hτ x y := by
  rfl

end QuantumDensityMetric

end ExtendedLipSeminorm

section Witnesses

private noncomputable def prodSumTrace : (ℂ × ℂ) →ₚ[ℂ] ℂ where
  toFun x := x.1 + x.2
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add]; ring
  map_smul' c x := by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring
  monotone' x y h := by
    rw [Prod.le_def] at h
    exact add_le_add h.1 h.2

private lemma prodSumTrace_apply (x : ℂ × ℂ) : prodSumTrace x = x.1 + x.2 := by
  rfl

private lemma mem_densitySpace_prodSumTrace :
    ((1 : ℂ), (0 : ℂ)) ∈ densitySpace (ℂ × ℂ) prodSumTrace := by
  rw [mem_densitySpace_iff, Prod.le_def]
  exact ⟨⟨zero_le_one, le_rfl⟩, by simp [prodSumTrace_apply]⟩

/-- Closed-form Bures distance `d_B^τ((1, 0), (y₁, y₂)) = √(1 - √(y₁.re))` on
`densitySpace (ℂ × ℂ) prodSumTrace`. -/
private theorem buresDist_prodSumTrace_eq (y : densitySpace (ℂ × ℂ) prodSumTrace) :
    buresDist prodSumTrace ⟨((1 : ℂ), (0 : ℂ)), mem_densitySpace_prodSumTrace⟩ y =
      Real.sqrt (1 - Real.sqrt y.val.1.re) := by
  have hy_nonneg : (0 : ℂ) ≤ y.val.1 ∧ (0 : ℂ) ≤ y.val.2 := Prod.le_def.mp y.property.1
  have hy1_re : 0 ≤ y.val.1.re := (Complex.le_def.mp hy_nonneg.1).1
  have hsqrt1 : CFC.sqrt ((1 : ℂ), (0 : ℂ)) = ((1 : ℂ), (0 : ℂ)) := by
    rw [CFC.sqrt_map_prod zero_le_one le_rfl, CFC.sqrt_one, CFC.sqrt_zero]
  have hsqrty : CFC.sqrt y.val = (CFC.sqrt y.val.1, CFC.sqrt y.val.2) :=
    CFC.sqrt_map_prod hy_nonneg.1 hy_nonneg.2
  have hprod : CFC.sqrt ((1 : ℂ), (0 : ℂ)) * CFC.sqrt y.val = (CFC.sqrt y.val.1, (0 : ℂ)) := by
    rw [hsqrt1, hsqrty]
    ext <;> simp
  have habs : CFC.abs (CFC.sqrt ((1 : ℂ), (0 : ℂ)) * CFC.sqrt y.val) =
      (CFC.sqrt y.val.1, (0 : ℂ)) := by
    rw [hprod]
    exact CFC.abs_of_nonneg _ (Prod.le_def.mpr ⟨CFC.sqrt_nonneg _, le_rfl⟩)
  have hsqrt_re : (CFC.sqrt y.val.1).re = Real.sqrt y.val.1.re := by
    have hsq : CFC.sqrt y.val.1 * CFC.sqrt y.val.1 = y.val.1 :=
      CFC.sqrt_mul_sqrt_self y.val.1 hy_nonneg.1
    have hnonneg_s : 0 ≤ CFC.sqrt y.val.1 := CFC.sqrt_nonneg _
    have hs_re : 0 ≤ (CFC.sqrt y.val.1).re := (Complex.le_def.mp hnonneg_s).1
    have hs_im : (CFC.sqrt y.val.1).im = 0 := (Complex.le_def.mp hnonneg_s).2.symm
    have hre_sq : y.val.1.re = (CFC.sqrt y.val.1).re * (CFC.sqrt y.val.1).re := by
      have := congrArg Complex.re hsq
      simpa [Complex.mul_re, hs_im] using this.symm
    exact ((Real.sqrt_eq_iff_mul_self_eq hy1_re hs_re).mpr hre_sq).symm
  rw [buresDist_def, buresFidelity_def, habs, prodSumTrace_apply]
  simp [hsqrt_re]

/-- Non-degenerate sanity check on `ℂ × ℂ`: the Bures distance between `(1, 0)` and `(0, 1)` in
`densitySpace (ℂ × ℂ) prodSumTrace` is `1`. -/
example :
    let x₀ : densitySpace (ℂ × ℂ) prodSumTrace :=
      ⟨((1 : ℂ), (0 : ℂ)), mem_densitySpace_prodSumTrace⟩
    let y₀ : densitySpace (ℂ × ℂ) prodSumTrace :=
      ⟨((0 : ℂ), (1 : ℂ)), by
        rw [mem_densitySpace_iff, Prod.le_def]
        exact ⟨⟨le_rfl, zero_le_one⟩, by simp [prodSumTrace_apply]⟩⟩
    buresDist prodSumTrace x₀ y₀ = 1 := by
  dsimp only
  rw [buresDist_prodSumTrace_eq]
  simp

end Witnesses

end CStarAlgebra

end PaperLib
