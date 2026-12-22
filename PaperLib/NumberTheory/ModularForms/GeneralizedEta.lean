module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.NumberTheory.ZetaValues
public import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent
public import TauCeti.NumberTheory.ModularForms.SiegelFunction.Basic

import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ModularGroup
import TauCeti.NumberTheory.ModularForms.SiegelFunction.Asymptotics
import TauCeti.NumberTheory.ModularForms.SiegelFunction.Transform

/-!
# Generalized Dedekind Eta Functions and Cusp Orders

For a positive level $N \ge 1$ and index $g \in \mathbb{Z}$, the **generalized Dedekind eta
function** $\eta_{N, g}$ on the upper half-plane $\mathbb{H}$ is defined by
$$
  \eta_{N, g}(\tau)
  := e^{2\pi i \tau \cdot \frac{N}{2} B_2(g/N)}
     \prod_{m=0}^{\infty} \bigl(1 - q^{Nm + g}\bigr)\bigl(1 - q^{N(m+1) - g}\bigr),
$$
where $q = e^{2\pi i \tau}$ and $B_2(x) = x^2 - x + \frac{1}{6}$ is the second Bernoulli
polynomial. Up to sign, $\eta_{N, g}(\tau)$ coincides with the specialized Siegel function
$-g_{(g/N, 0)}(N\tau)$, which yields holomorphy on $\mathbb{H}$, nonvanishing when
$N \nmid g$, elementary dilation, index-shift, reflection, and translation identities, the
explicit transformation law under $\Gamma_0(N)$ with the Rademacher-type twelfth-root-of-unity
multiplier, and the exact rational leading $q$-exponent at every cusp of
$\mathrm{SL}_2(\mathbb{Z})$.

## Main declarations

* `ModularForm.generalizedEta`, `ModularForm.generalizedEta_def`: definition and defining product
  of $\eta_{N, g}(\tau)$.
* `ModularForm.generalizedEta_eq_neg_siegelFunction`: bridge identity
  $\eta_{N, g}(\tau) = -g_{(g/N, 0)}(N\tau)$.
* `ModularForm.mdifferentiable_generalizedEta`, `ModularForm.generalizedEta_ne_zero`: holomorphy
  of $\eta_{N, g}$ on $\mathbb{H}$ and nonvanishing when $N \nmid g$.
* `ModularForm.generalizedEta_posReal_smul`, `ModularForm.generalizedEta_nsmul`,
  `ModularForm.generalizedEta_add_natCast`, `ModularForm.generalizedEta_neg`,
  `ModularForm.generalizedEta_add_intCast_mul`, `ModularForm.generalizedEta_natCast_sub`,
  `ModularForm.generalizedEta_intCast_vadd`: dilation, index-shift, reflection, and translation
  identities.
* `ModularForm.yangMultiplier`, `ModularForm.siegelFunction_smul_eq_yangMultiplier`,
  `ModularForm.generalizedEta_gamma0_smul`: explicit twelfth-root-of-unity multiplier on
  $\mathrm{SL}_2(\mathbb{Z})$ and transformation law of $\eta_{N, g}$ under $\Gamma_0(N)$.
* `ModularForm.bernoulliPeriod2`, `ModularForm.generalizedEta_tendsto_mul_exp_neg`,
  `ModularForm.generalizedEta_tendsto_log_norm_div_log_norm_q`,
  `ModularForm.generalizedEta_meromorphicAt_cuspFunction`,
  `ModularForm.generalizedEta_leading_qOrder`: periodic second Bernoulli function
  $P_2(t) = B_2(\{t\})$, nonzero leading cusp coefficient, logarithmic $q$-order, cusp
  meromorphy, and Laurent $q$-expansion order formula at arbitrary cusps.

## References

* Y. Yang, *Transformation formulas for generalized Dedekind eta functions*, Bull. London Math.
  Soc. 36 (2004), 671–682.
* D. S. Kubert, S. Lang, *Modular Units*, Grundlehren der mathematischen Wissenschaften 244,
  Springer, 1981, Chapter 2, §1.
* Bishnu Paudel, James A. Sellers, Haiyang Wang, *Eta-Quotient Representations for a Three
  Parameter Family of Modular Functions Associated with the Rogers-Ramanujan Continued
  Fraction*, arXiv:2609.13131 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Complex Filter Matrix Topology
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups Real

namespace ModularForm

section DefinitionAndBridge

/-! ### 1. Definition and Bridge to `TauCeti.ModularForm.siegelFunction` -/

/-- The **generalized Dedekind eta function** $\eta_{N, g}(\tau)$ of level $N$ and index $g$ on
the upper half-plane $\mathbb{H}$, defined by the infinite product
$\exp(2\pi i \tau \cdot \frac{N}{2} B_2(g/N)) \prod_{m=0}^\infty (1 - q^{Nm+g})(1 - q^{N(m+1)-g})$
with $q = \exp(2\pi i \tau)$. -/
noncomputable def generalizedEta (N : ℕ) (g : ℤ) (τ : ℍ) : ℂ :=
  cexp (2 * π * I * (τ : ℂ) * ((N : ℂ) * bernoulliFun 2 ((g : ℝ) / N) / 2)) *
    ∏' m : ℕ, (1 - cexp (2 * π * I * (τ : ℂ)) ^ ((N : ℤ) * m + g)) *
      (1 - cexp (2 * π * I * (τ : ℂ)) ^ ((N : ℤ) * (m + 1) - g))

/-- Explicit defining formula for `ModularForm.generalizedEta`. -/
theorem generalizedEta_def (N : ℕ) (g : ℤ) (τ : ℍ) :
    generalizedEta N g τ =
      cexp (2 * π * I * (τ : ℂ) * ((N : ℂ) * bernoulliFun 2 ((g : ℝ) / N) / 2)) *
        ∏' m : ℕ, (1 - cexp (2 * π * I * (τ : ℂ)) ^ ((N : ℤ) * m + g)) *
          (1 - cexp (2 * π * I * (τ : ℂ)) ^ ((N : ℤ) * (m + 1) - g)) :=
  rfl

private lemma tprod_generalizedEta_eq_siegel_prod {N : ℕ} (hN : 0 < N) (g : ℤ) {q : ℂ}
    (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    ∏' m : ℕ, (1 - q ^ ((N : ℤ) * m + g)) * (1 - q ^ ((N : ℤ) * (m + 1) - g)) =
      (1 - q ^ g) *
        ∏' n : ℕ, (1 - (q ^ N) ^ (n + 1) * q ^ g) * (1 - (q ^ N) ^ (n + 1) * q ^ (-g)) := by
  have hqN : ‖q ^ N‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq hN.ne'
  have hzpow : ∀ (k : ℤ) (m : ℕ), q ^ ((N : ℤ) * m + k) = (q ^ N) ^ m * q ^ k := by
    intro k m
    rw [zpow_add₀ hq0, _root_.zpow_mul, zpow_natCast, zpow_natCast]
  have hrew :
      ∏' m : ℕ, (1 - q ^ ((N : ℤ) * m + g)) * (1 - q ^ ((N : ℤ) * (m + 1) - g)) =
      ∏' m : ℕ, (1 - (q ^ N) ^ m * q ^ g) * (1 - (q ^ N) ^ (m + 1) * q ^ (-g)) := by
    refine tprod_congr fun m ↦ ?_
    have he : (N : ℤ) * (m + 1) - g = (N : ℤ) * ((m + 1 : ℕ) : ℤ) + (-g) := by
      push_cast; ring
    rw [hzpow, he, hzpow]
  set a : ℂ := q ^ N
  set b : ℂ := q ^ g
  set c : ℂ := q ^ (-g)
  have hL : Multipliable fun m : ℕ ↦ 1 - a ^ m * b :=
    multipliable_one_sub_of_summable (by
      simpa only [norm_mul, norm_pow] using
        (summable_geometric_of_lt_one (norm_nonneg a) hqN).mul_right ‖b‖)
  have hR : Multipliable fun m : ℕ ↦ 1 - a ^ (m + 1) * c :=
    TauCeti.multipliable_one_sub_pow_mul hqN c
  have hL1 : Multipliable fun n : ℕ ↦ 1 - a ^ (n + 1) * b :=
    TauCeti.multipliable_one_sub_pow_mul hqN b
  have hprodL : Multipliable fun m : ℕ ↦ (1 - a ^ m * b) * (1 - a ^ (m + 1) * c) :=
    (hL.hasProd.mul hR.hasProd).multipliable
  have hprodR : Multipliable fun n : ℕ ↦ (1 - a ^ (n + 1) * b) * (1 - a ^ (n + 1) * c) :=
    (hL1.hasProd.mul hR.hasProd).multipliable
  rw [hrew]
  change ∏' m : ℕ, (1 - a ^ m * b) * (1 - a ^ (m + 1) * c) =
    (1 - b) * ∏' n : ℕ, (1 - a ^ (n + 1) * b) * (1 - a ^ (n + 1) * c)
  let P : ℕ → ℂ := fun n ↦ ∏ k ∈ Finset.range n, (1 - a ^ (k + 1) * b) * (1 - a ^ (k + 1) * c)
  have hpart : ∀ n : ℕ,
      ∏ m ∈ Finset.range (n + 1), (1 - a ^ m * b) * (1 - a ^ (m + 1) * c) =
        ((1 - b) * P n) * (1 - a ^ (n + 1) * c) := by
    intro n; induction n with
    | zero => simp [P]
    | succ n ih =>
      rw [Finset.prod_range_succ, ih]; simp only [P, Finset.prod_range_succ]; ring
  have hlimL : Filter.Tendsto
      (fun n : ℕ ↦ ∏ m ∈ Finset.range (n + 1), (1 - a ^ m * b) * (1 - a ^ (m + 1) * c))
      Filter.atTop (nhds (∏' m : ℕ, (1 - a ^ m * b) * (1 - a ^ (m + 1) * c))) :=
    hprodL.hasProd.tendsto_prod_nat.comp (Filter.tendsto_add_atTop_nat 1)
  have hlimTail : Filter.Tendsto (fun n : ℕ ↦ 1 - a ^ (n + 1) * c) Filter.atTop (nhds 1) := by
    have hpow : Filter.Tendsto (fun n : ℕ ↦ a ^ (n + 1)) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hqN).comp (Filter.tendsto_add_atTop_nat 1)
    simpa using tendsto_const_nhds.sub (hpow.mul_const c)
  have hlimR : Filter.Tendsto (fun n : ℕ ↦ ((1 - b) * P n) * (1 - a ^ (n + 1) * c))
      Filter.atTop
      (nhds (((1 - b) * ∏' n : ℕ, (1 - a ^ (n + 1) * b) * (1 - a ^ (n + 1) * c)) * 1)) :=
    (tendsto_const_nhds.mul hprodR.hasProd.tendsto_prod_nat).mul hlimTail
  simpa only [mul_one] using tendsto_nhds_unique hlimL (hlimR.congr fun n ↦ (hpart n).symm)

/-- **Bridge between generalized eta functions and Siegel functions**: for `N > 0`,
`generalizedEta N g τ = -siegelFunction ![g / N, 0] (N * τ)`. -/
theorem generalizedEta_eq_neg_siegelFunction {N : ℕ} (hN : 0 < N) (g : ℤ) (τ : ℍ) :
    generalizedEta N g τ =
      -TauCeti.ModularForm.siegelFunction ![((g : ℝ) / N), 0] ((N : ℂ) * (τ : ℂ)) := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  set q : ℂ := cexp (2 * π * I * (τ : ℂ))
  have hqN : cexp (2 * π * I * ((N : ℂ) * (τ : ℂ))) = q ^ N := by
    dsimp only [q]; rw [← exp_natCast_mul]; congr 1; ring
  have hw : cexp (2 * π * I * (((((g : ℝ) / N : ℝ) : ℂ) * ((N : ℂ) * (τ : ℂ)) +
      ((0 : ℝ) : ℂ)))) = q ^ g := by
    dsimp only [q]; rw [← exp_intCast_mul]; congr 1; push_cast; field_simp; ring
  have hwinv : cexp (-(2 * π * I * (((((g : ℝ) / N : ℝ) : ℂ) * ((N : ℂ) * (τ : ℂ)) +
      ((0 : ℝ) : ℂ))))) = q ^ (-g) := by
    rw [Complex.exp_neg, hw, _root_.zpow_neg]
  set P1 : ℂ := cexp (2 * π * I * (τ : ℂ) * ((N : ℂ) * bernoulliFun 2 ((g : ℝ) / N) / 2))
  set P2 : ℂ := cexp (π * I * bernoulliFun 2 ((g : ℝ) / N) * ((N : ℂ) * (τ : ℂ)))
  have hpref : P1 = -(-P2 * cexp (π * I * ((0 : ℝ) : ℂ) * (((g : ℝ) / N : ℝ) - 1))) := by
    simp only [ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, neg_neg, P1, P2]
    congr 1; ring
  have hprod :
      ∏' m : ℕ, (1 - q ^ ((N : ℤ) * m + g)) * (1 - q ^ ((N : ℤ) * (m + 1) - g)) =
      (1 - q ^ g) *
        ∏' n : ℕ, (1 - (q ^ N) ^ (n + 1) * q ^ g) * (1 - (q ^ N) ^ (n + 1) * q ^ (-g)) :=
    tprod_generalizedEta_eq_siegel_prod hN g (Complex.exp_ne_zero _)
      (UpperHalfPlane.norm_exp_two_pi_I_lt_one τ)
  rw [generalizedEta_def, TauCeti.ModularForm.siegelFunction_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  change P1 * ∏' m : ℕ, (1 - q ^ ((N : ℤ) * m + g)) * (1 - q ^ ((N : ℤ) * (m + 1) - g)) =
    -(-P2 * cexp (π * I * ((0 : ℝ) : ℂ) * (((g : ℝ) / N : ℝ) - 1)) *
      (1 - cexp (2 * π * I * (((((g : ℝ) / N : ℝ) : ℂ) * ((N : ℂ) * (τ : ℂ)) + ((0 : ℝ) : ℂ))))) *
      ∏' n : ℕ, (1 - cexp (2 * π * I * ((N : ℂ) * (τ : ℂ))) ^ (n + 1) *
          cexp (2 * π * I * (((((g : ℝ) / N : ℝ) : ℂ) * ((N : ℂ) * (τ : ℂ)) + ((0 : ℝ) : ℂ))))) *
        (1 - cexp (2 * π * I * ((N : ℂ) * (τ : ℂ))) ^ (n + 1) *
          cexp (-(2 * π * I * (((((g : ℝ) / N : ℝ) : ℂ) * ((N : ℂ) * (τ : ℂ)) +
            ((0 : ℝ) : ℂ)))))))
  rw [hqN, hw, hwinv, hpref, hprod]
  ring

end DefinitionAndBridge

section AnalyticAndNonvanishing

/-! ### 2. Analyticity and Nonvanishing on `ℍ` -/

/-- **Holomorphy of generalized eta functions**: for `N > 0` and `g : ℤ`, `generalizedEta N g` is
holomorphic on the upper half-plane `ℍ`. -/
theorem mdifferentiable_generalizedEta {N : ℕ} (hN : 0 < N) (g : ℤ) :
    MDiff (generalizedEta N g) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine UpperHalfPlane.mdifferentiable_iff.mpr ?_
  have hdiff : DifferentiableOn ℂ
      (fun z : ℂ ↦ -TauCeti.ModularForm.siegelFunction ![((g : ℝ) / N), 0] ((N : ℂ) * z))
      {z : ℂ | 0 < z.im} :=
    ((TauCeti.ModularForm.differentiableOn_siegelFunction ![((g : ℝ) / N), 0]).comp
      (DifferentiableOn.const_mul differentiableOn_id (N : ℂ)) fun z hz ↦ by
        simpa [UpperHalfPlane.upperHalfPlaneSet] using mul_pos hNpos hz).neg
  refine hdiff.congr fun z hz ↦ ?_
  simp only [Function.comp_apply, generalizedEta_eq_neg_siegelFunction hN g]
  rw [congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos hz)]

/-- **Nonvanishing of generalized eta functions**: for `N > 0` and `¬ (N ∣ g)`,
`generalizedEta N g τ ≠ 0` everywhere on `ℍ`. -/
theorem generalizedEta_ne_zero {N : ℕ} (hN : 0 < N) {g : ℤ} (hg : ¬ ((N : ℤ) ∣ g)) (τ : ℍ) :
    generalizedEta N g τ ≠ 0 := by
  rw [generalizedEta_eq_neg_siegelFunction hN g τ, neg_ne_zero]
  have him : 0 < ((N : ℂ) * (τ : ℂ)).im := by
    simpa using mul_pos (Nat.cast_pos.mpr hN) τ.im_pos
  refine TauCeti.ModularForm.siegelFunction_ne_zero (fun s hs ↦ hg ?_) him
  have hs0 : (g : ℝ) / (N : ℝ) = (s 0 : ℝ) := by
    simpa using congrFun hs 0
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hgR : (g : ℝ) = (((N : ℤ) * s 0 : ℤ) : ℝ) := by
    rw [div_eq_iff hN0] at hs0
    push_cast
    linarith
  exact ⟨s 0, by exact_mod_cast hgR⟩

end AnalyticAndNonvanishing

section Symmetries

/-! ### 3. Dilation, Index-Shift, Reflection, and Translation Identities -/

/-- **Dilation identity** for `generalizedEta` under positive-real scaling on `ℍ`:
`η_{N, g}(j τ) = η_{jN, jg}(τ)` for `j > 0`. -/
theorem generalizedEta_posReal_smul {N : ℕ} (hN : 0 < N) (g : ℤ) {j : ℕ} (hj : 0 < j) (τ : ℍ) :
    generalizedEta N g ((⟨(j : ℝ), Nat.cast_pos.mpr hj⟩ : {x : ℝ // 0 < x}) • τ) =
      generalizedEta (j * N) (j * g) τ := by
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
  rw [generalizedEta_eq_neg_siegelFunction hN g _,
    generalizedEta_eq_neg_siegelFunction (Nat.mul_pos hj hN) (j * g) τ]
  congr 2
  · ext i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
      field_simp
    · simp
  · simp only [UpperHalfPlane.coe_pos_real_smul, Complex.real_smul]
    push_cast
    ring

/-- **Dilation identity** for `generalizedEta` via `UpperHalfPlane.ofComplex`:
`η_{N, g}(j τ) = η_{jN, jg}(τ)` for `j > 0`. -/
theorem generalizedEta_nsmul {N : ℕ} (hN : 0 < N) (g : ℤ) {j : ℕ} (hj : 0 < j) (τ : ℍ) :
    generalizedEta N g (UpperHalfPlane.ofComplex ((j : ℂ) * (τ : ℂ))) =
      generalizedEta (j * N) (j * g) τ := by
  have him : 0 < ((j : ℂ) * (τ : ℂ)).im := by
    simpa using mul_pos (Nat.cast_pos.mpr hj) τ.im_pos
  have heq : UpperHalfPlane.ofComplex ((j : ℂ) * (τ : ℂ)) =
      (⟨(j : ℝ), Nat.cast_pos.mpr hj⟩ : {x : ℝ // 0 < x}) • τ := by
    ext
    simp [UpperHalfPlane.ofComplex_apply_of_im_pos him, UpperHalfPlane.coe_pos_real_smul,
      Complex.real_smul]
  rw [heq, generalizedEta_posReal_smul hN g hj τ]

/-- **Shift by the level**: `η_{N, g + N}(τ) = -η_{N, g}(τ)`. -/
theorem generalizedEta_add_natCast {N : ℕ} (hN : 0 < N) (g : ℤ) (τ : ℍ) :
    generalizedEta N (g + N) τ = -generalizedEta N g τ := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have him : 0 < ((N : ℂ) * (τ : ℂ)).im := by
    simpa using mul_pos (Nat.cast_pos.mpr hN) τ.im_pos
  have hr : ![(((g + N : ℤ) : ℝ) / N), 0] =
      ![((g : ℝ) / N), 0] + fun i ↦ (![(1 : ℤ), 0] i : ℝ) := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Pi.add_apply, Matrix.cons_val_zero, Int.cast_add, Int.cast_natCast,
        Int.cast_one]
      field_simp
    · simp
  rw [generalizedEta_eq_neg_siegelFunction hN (g + N) τ,
    generalizedEta_eq_neg_siegelFunction hN g τ, hr,
    TauCeti.ModularForm.siegelFunction_add_intCast _ _ him]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_zero,
    ofReal_zero, mul_zero, zero_mul, sub_zero, neg_zero, Complex.exp_zero, zero_add, add_zero,
    zpow_one]
  ring

/-- **Index-shift identity**: `η_{N, g + k N}(τ) = (-1)^k η_{N, g}(τ)` for all `k : ℤ`. -/
theorem generalizedEta_add_intCast_mul {N : ℕ} (hN : 0 < N) (g k : ℤ) (τ : ℍ) :
    generalizedEta N (g + k * N) τ = (-1 : ℂ) ^ k * generalizedEta N g τ := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have him : 0 < ((N : ℂ) * (τ : ℂ)).im := by
    simpa using mul_pos (Nat.cast_pos.mpr hN) τ.im_pos
  have hr : ![(((g + k * N : ℤ) : ℝ) / N), 0] =
      ![((g : ℝ) / N), 0] + fun i ↦ (![k, (0 : ℤ)] i : ℝ) := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Pi.add_apply, Matrix.cons_val_zero, Int.cast_add, Int.cast_mul,
        Int.cast_natCast]
      field_simp
    · simp
  rw [generalizedEta_eq_neg_siegelFunction hN (g + k * N) τ,
    generalizedEta_eq_neg_siegelFunction hN g τ, hr,
    TauCeti.ModularForm.siegelFunction_add_intCast _ _ him]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_zero,
    ofReal_zero, mul_zero, zero_mul, sub_zero, neg_zero, Complex.exp_zero, zero_add, add_zero]
  ring

/-- **Sign-negation identity**: `η_{N, -g}(τ) = -η_{N, g}(τ)`. -/
theorem generalizedEta_neg {N : ℕ} (hN : 0 < N) (g : ℤ) (τ : ℍ) :
    generalizedEta N (-g) τ = -generalizedEta N g τ := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [generalizedEta_eq_neg_siegelFunction hN (-g) τ,
    generalizedEta_eq_neg_siegelFunction hN g τ, neg_inj,
    TauCeti.ModularForm.siegelFunction_def, TauCeti.ModularForm.siegelFunction_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ofReal_zero,
    mul_zero, zero_mul, Complex.exp_zero]
  set w : ℂ := cexp (2 * π * I * ((((g : ℝ) / N : ℝ) : ℂ) * ((N : ℂ) * (τ : ℂ)) + 0))
  have hw0 : w ≠ 0 := Complex.exp_ne_zero _
  have hw_neg :
      cexp (2 * π * I * (((((-g : ℤ) : ℝ) / N : ℝ) : ℂ) * ((N : ℂ) * (τ : ℂ)) + 0)) =
        w⁻¹ := by
    rw [← Complex.exp_neg]; congr 1; push_cast; ring
  have hw_neg_inv :
      cexp (-(2 * π * I *
        (((((-g : ℤ) : ℝ) / N : ℝ) : ℂ) * ((N : ℂ) * (τ : ℂ)) + 0))) = w := by
    rw [Complex.exp_neg, hw_neg, inv_inv]
  have hB : bernoulliFun 2 (((-g : ℤ) : ℝ) / N) =
      bernoulliFun 2 ((g : ℝ) / N) + 2 * ((g : ℝ) / N) := by
    simp only [bernoulliFun_two, Int.cast_neg]; ring
  have hpref :
      cexp (π * I * bernoulliFun 2 (((-g : ℤ) : ℝ) / N) * ((N : ℂ) * (τ : ℂ))) =
        cexp (π * I * bernoulliFun 2 ((g : ℝ) / N) * ((N : ℂ) * (τ : ℂ))) * w := by
    dsimp only [w]; rw [hB, ← Complex.exp_add]; congr 1; push_cast; field_simp; ring
  have hprod :
      ∏' n : ℕ,
          (1 - cexp (2 * π * I * ((N : ℂ) * (τ : ℂ))) ^ (n + 1) * w⁻¹) *
            (1 - cexp (2 * π * I * ((N : ℂ) * (τ : ℂ))) ^ (n + 1) * w) =
        ∏' n : ℕ,
          (1 - cexp (2 * π * I * ((N : ℂ) * (τ : ℂ))) ^ (n + 1) * w) *
            (1 - cexp (2 * π * I * ((N : ℂ) * (τ : ℂ))) ^ (n + 1) * w⁻¹) :=
    tprod_congr fun n ↦ mul_comm _ _
  have hw_sub : w * (1 - w⁻¹) = -(1 - w) := by
    rw [mul_sub, mul_one, mul_inv_cancel₀ hw0]; ring
  have hw_inv :
      cexp (-(2 * π * I * ((((g : ℝ) / N : ℝ) : ℂ) * ((N : ℂ) * (τ : ℂ)) + 0))) = w⁻¹ :=
    Complex.exp_neg _
  rw [hw_neg, hw_neg_inv, hw_inv, hpref, hprod]
  linear_combination
    (-cexp (π * I * bernoulliFun 2 ((g : ℝ) / N) * ((N : ℂ) * (τ : ℂ))) *
      ∏' n : ℕ,
        (1 - cexp (2 * π * I * ((N : ℂ) * (τ : ℂ))) ^ (n + 1) * w) *
          (1 - cexp (2 * π * I * ((N : ℂ) * (τ : ℂ))) ^ (n + 1) * w⁻¹)) * hw_sub


/-- **Reflection identity**: `η_{N, N - g}(τ) = η_{N, g}(τ)`. -/
theorem generalizedEta_natCast_sub {N : ℕ} (hN : 0 < N) (g : ℤ) (τ : ℍ) :
    generalizedEta N ((N : ℤ) - g) τ = generalizedEta N g τ := by
  rw [sub_eq_neg_add, generalizedEta_add_natCast hN (-g) τ,
    generalizedEta_neg hN g τ, neg_neg]

/-- **Horizontal translation identity**: for `b : ℤ`,
`η_{N, g}(τ + b) = exp(π i b N B₂(g/N)) η_{N, g}(τ)`. -/
theorem generalizedEta_intCast_vadd {N : ℕ} (_hN : 0 < N) (g b : ℤ) (τ : ℍ) :
    generalizedEta N g ((b : ℝ) +ᵥ τ) =
      cexp (π * I * b * N * bernoulliFun 2 ((g : ℝ) / N)) * generalizedEta N g τ := by
  have hq : cexp (2 * π * I * (((b : ℝ) +ᵥ τ : ℍ) : ℂ)) = cexp (2 * π * I * (τ : ℂ)) := by
    simp only [UpperHalfPlane.coe_vadd, Complex.ofReal_intCast]
    rw [show 2 * π * I * ((b : ℂ) + (τ : ℂ)) =
      2 * π * I * (τ : ℂ) + (b : ℂ) * (2 * π * I) by ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  simp only [generalizedEta_def, UpperHalfPlane.coe_vadd, Complex.ofReal_intCast]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 1
  · congr 1
    ring
  · refine tprod_congr fun m ↦ ?_
    have hq' : cexp (2 * π * I * ((b : ℂ) + (τ : ℂ))) = cexp (2 * π * I * (τ : ℂ)) := by
      simpa [UpperHalfPlane.coe_vadd] using hq
    rw [hq']

end Symmetries

section GammaZeroTransformation

/-! ### 4. Transformation under `Γ₀(N)` -/

/-- **Yang's twelfth-root-of-unity multiplier** on `SL₂(ℤ)`:
for `Odd c`, `exp(π i (b d (1 - c²) + c (a + d - 3)) / 6)`;
for `Even c`, `-i exp(π i (a c (1 - d²) + d (b - c + 3)) / 6)`. -/
noncomputable def yangMultiplier (a b c d : ℤ) : ℂ :=
  if Odd c then
    cexp (π * I * ((b * d * (1 - c ^ 2) + c * (a + d - 3) : ℤ) / 6))
  else
    -I * cexp (π * I * ((a * c * (1 - d ^ 2) + d * (b - c + 3) : ℤ) / 6))

/-- Explicit defining formula for `ModularForm.yangMultiplier`. -/
theorem yangMultiplier_def (a b c d : ℤ) :
    yangMultiplier a b c d =
      if Odd c then
        cexp (π * I * ((b * d * (1 - c ^ 2) + c * (a + d - 3) : ℤ) / 6))
      else
        -I * cexp (π * I * ((a * c * (1 - d ^ 2) + d * (b - c + 3) : ℤ) / 6)) :=
  rfl

private lemma exp_pi_I_div_six_congr {m n : ℤ} (h : (12 : ℤ) ∣ m - n) :
    cexp (π * I * ((m : ℂ) / 6)) = cexp (π * I * ((n : ℂ) / 6)) := by
  obtain ⟨k, hk⟩ := h
  have harg : π * I * ((m : ℂ) / 6) = π * I * ((n : ℂ) / 6) + (k : ℂ) * (2 * π * I) := by
    have hk' : (m : ℂ) - (n : ℂ) = 12 * (k : ℂ) := by exact_mod_cast hk
    linear_combination (π * I / 6) * hk'
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma twelve_dvd_of_zmod_three_four {x : ℤ}
    (h3 : (x : ZMod 3) = 0) (h4 : (x : ZMod 4) = 0) : (12 : ℤ) ∣ x := by
  have hd3 : (3 : ℤ) ∣ x := (ZMod.intCast_zmod_eq_zero_iff_dvd x 3).mp h3
  have hd4 : (4 : ℤ) ∣ x := (ZMod.intCast_zmod_eq_zero_iff_dvd x 4).mp h4
  omega

private lemma yangMultiplier_T_mul (γ : SL(2, ℤ)) :
    yangMultiplier ((ModularGroup.T * γ) 0 0) ((ModularGroup.T * γ) 0 1)
      ((ModularGroup.T * γ) 1 0) ((ModularGroup.T * γ) 1 1) =
    cexp (π * I / 6) * yangMultiplier (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1) := by
  have ha : (ModularGroup.T * γ) 0 0 = γ 0 0 + γ 1 0 := by
    simp [ModularGroup.coe_T, Matrix.mul_apply, Fin.sum_univ_two]
  have hb : (ModularGroup.T * γ) 0 1 = γ 0 1 + γ 1 1 := by
    simp [ModularGroup.coe_T, Matrix.mul_apply, Fin.sum_univ_two]
  have hc : (ModularGroup.T * γ) 1 0 = γ 1 0 := by simp
  have hd : (ModularGroup.T * γ) 1 1 = γ 1 1 := by simp
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 :=
    Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one γ
  rw [ha, hb, hc, hd]
  simp only [yangMultiplier_def]
  split_ifs with hcOdd
  · rw [← Complex.exp_add]
    have hcongr := exp_pi_I_div_six_congr (m := (γ 0 1 + γ 1 1) * γ 1 1 * (1 - γ 1 0 ^ 2) +
      γ 1 0 * (γ 0 0 + γ 1 0 + γ 1 1 - 3))
      (n := 1 + (γ 0 1 * γ 1 1 * (1 - γ 1 0 ^ 2) + γ 1 0 * (γ 0 0 + γ 1 1 - 3))) ?_
    · rw [hcongr]
      congr 1
      push_cast
      ring
    · obtain ⟨k, hk⟩ := hcOdd
      refine twelve_dvd_of_zmod_three_four ?_ ?_
      · have hdet3 : (γ 0 0 : ZMod 3) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
          simpa using congrArg (Int.cast : ℤ → ZMod 3) hdet
        push_cast
        exact (by decide : ∀ a b c d : ZMod 3, a * d - b * c = 1 →
          (b + d) * d * (1 - c ^ 2) + c * (a + c + d - 3) -
            (1 + (b * d * (1 - c ^ 2) + c * (a + d - 3))) = 0)
          (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1) hdet3
      · have hdet4 : (γ 0 0 : ZMod 4) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
          simpa using congrArg (Int.cast : ℤ → ZMod 4) hdet
        have hc4 : (γ 1 0 : ZMod 4) = 2 * (k : ZMod 4) + 1 := by
          simpa using congrArg (Int.cast : ℤ → ZMod 4) hk
        push_cast
        rw [hc4] at hdet4 ⊢
        exact (by decide : ∀ a b k' d : ZMod 4, a * d - b * (2 * k' + 1) = 1 →
          (b + d) * d * (1 - (2 * k' + 1) ^ 2) + (2 * k' + 1) * (a + (2 * k' + 1) + d - 3) -
            (1 + (b * d * (1 - (2 * k' + 1) ^ 2) + (2 * k' + 1) * (a + d - 3))) = 0)
          (γ 0 0) (γ 0 1) k (γ 1 1) hdet4
  · have hexp :
        cexp (π * I * (((γ 0 0 + γ 1 0) * γ 1 0 * (1 - γ 1 1 ^ 2) +
          γ 1 1 * (γ 0 1 + γ 1 1 - γ 1 0 + 3) : ℤ) / 6)) =
        cexp (π * I / 6) *
          cexp (π * I * ((γ 0 0 * γ 1 0 * (1 - γ 1 1 ^ 2) +
            γ 1 1 * (γ 0 1 - γ 1 0 + 3) : ℤ) / 6)) := by
      rw [← Complex.exp_add]
      have hcongr := exp_pi_I_div_six_congr (m := (γ 0 0 + γ 1 0) * γ 1 0 * (1 - γ 1 1 ^ 2) +
        γ 1 1 * (γ 0 1 + γ 1 1 - γ 1 0 + 3))
        (n := 1 + (γ 0 0 * γ 1 0 * (1 - γ 1 1 ^ 2) + γ 1 1 * (γ 0 1 - γ 1 0 + 3))) ?_
      · rw [hcongr]; congr 1; push_cast; ring
      · obtain ⟨k, hk⟩ := Int.not_odd_iff_even.mp hcOdd
        refine twelve_dvd_of_zmod_three_four ?_ ?_
        · have hdet3 : (γ 0 0 : ZMod 3) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
            simpa using congrArg (Int.cast : ℤ → ZMod 3) hdet
          push_cast
          exact (by decide : ∀ a b c d : ZMod 3, a * d - b * c = 1 →
            (a + c) * c * (1 - d ^ 2) + d * (b + d - c + 3) -
              (1 + (a * c * (1 - d ^ 2) + d * (b - c + 3))) = 0)
            (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1) hdet3
        · have hdet4 : (γ 0 0 : ZMod 4) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
            simpa using congrArg (Int.cast : ℤ → ZMod 4) hdet
          have hc4 : (γ 1 0 : ZMod 4) = (k : ZMod 4) + (k : ZMod 4) := by
            simpa using congrArg (Int.cast : ℤ → ZMod 4) hk
          push_cast; rw [hc4] at hdet4 ⊢
          exact (by decide : ∀ a b k' d : ZMod 4, a * d - b * (k' + k') = 1 →
            (a + (k' + k')) * (k' + k') * (1 - d ^ 2) + d * (b + d - (k' + k') + 3) -
              (1 + (a * (k' + k') * (1 - d ^ 2) + d * (b - (k' + k') + 3))) = 0)
            (γ 0 0) (γ 0 1) k (γ 1 1) hdet4
    linear_combination -I * hexp

private lemma yangMultiplier_S_mul (γ : SL(2, ℤ)) :
    yangMultiplier ((ModularGroup.S * γ) 0 0) ((ModularGroup.S * γ) 0 1)
      ((ModularGroup.S * γ) 1 0) ((ModularGroup.S * γ) 1 1) =
    -I * yangMultiplier (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1) := by
  have ha : (ModularGroup.S * γ) 0 0 = -γ 1 0 := by
    simp [ModularGroup.coe_S, Matrix.mul_apply, Fin.sum_univ_two]
  have hb : (ModularGroup.S * γ) 0 1 = -γ 1 1 := by
    simp [ModularGroup.coe_S, Matrix.mul_apply, Fin.sum_univ_two]
  have hc : (ModularGroup.S * γ) 1 0 = γ 0 0 := by
    simp [ModularGroup.coe_S, Matrix.mul_apply, Fin.sum_univ_two]
  have hd : (ModularGroup.S * γ) 1 1 = γ 0 1 := by
    simp [ModularGroup.coe_S, Matrix.mul_apply, Fin.sum_univ_two]
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 :=
    Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one γ
  rw [ha, hb, hc, hd]
  simp only [yangMultiplier_def]
  by_cases haOdd : Odd (γ 0 0) <;> by_cases hcOdd : Odd (γ 1 0) <;>
    simp only [haOdd, hcOdd, ↓reduceIte]
  · have hnegI : (-I : ℂ) = cexp (π * I * ((-3 : ℤ) / 6)) := by
      have harg : π * I * (((-3 : ℤ) : ℂ) / 6) = -π / 2 * I := by push_cast; ring
      rw [harg, Complex.exp_neg_pi_div_two_mul_I]
    rw [hnegI, ← Complex.exp_add]
    have hcongr := exp_pi_I_div_six_congr (m := -γ 1 1 * γ 0 1 * (1 - γ 0 0 ^ 2) +
      γ 0 0 * (-γ 1 0 + γ 0 1 - 3))
      (n := -3 + (γ 0 1 * γ 1 1 * (1 - γ 1 0 ^ 2) + γ 1 0 * (γ 0 0 + γ 1 1 - 3))) ?_
    · rw [hcongr]
      congr 1
      push_cast
      ring
    · obtain ⟨ka, hka⟩ := haOdd
      obtain ⟨kc, hkc⟩ := hcOdd
      refine twelve_dvd_of_zmod_three_four ?_ ?_
      · have hdet3 : (γ 0 0 : ZMod 3) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
          simpa using congrArg (Int.cast : ℤ → ZMod 3) hdet
        push_cast
        exact (by decide : ∀ a b c d : ZMod 3, a * d - b * c = 1 →
          -d * b * (1 - a ^ 2) + a * (-c + b - 3) -
            (-3 + (b * d * (1 - c ^ 2) + c * (a + d - 3))) = 0)
          (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1) hdet3
      · have hdet4 : (γ 0 0 : ZMod 4) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
          simpa using congrArg (Int.cast : ℤ → ZMod 4) hdet
        have ha4 : (γ 0 0 : ZMod 4) = 2 * (ka : ZMod 4) + 1 := by
          simpa using congrArg (Int.cast : ℤ → ZMod 4) hka
        have hc4 : (γ 1 0 : ZMod 4) = 2 * (kc : ZMod 4) + 1 := by
          simpa using congrArg (Int.cast : ℤ → ZMod 4) hkc
        push_cast
        rw [ha4, hc4] at hdet4 ⊢
        exact (by decide : ∀ ka' b kc' d : ZMod 4,
          (2 * ka' + 1) * d - b * (2 * kc' + 1) = 1 →
          -d * b * (1 - (2 * ka' + 1) ^ 2) + (2 * ka' + 1) * (-(2 * kc' + 1) + b - 3) -
            (-3 + (b * d * (1 - (2 * kc' + 1) ^ 2) +
              (2 * kc' + 1) * ((2 * ka' + 1) + d - 3))) = 0)
          ka (γ 0 1) kc (γ 1 1) hdet4
  · have hnegI2 : (-I : ℂ) * (-I * cexp (π * I * ((γ 0 0 * γ 1 0 * (1 - γ 1 1 ^ 2) +
        γ 1 1 * (γ 0 1 - γ 1 0 + 3) : ℤ) / 6))) =
        cexp (π * I * ((6 + (γ 0 0 * γ 1 0 * (1 - γ 1 1 ^ 2) +
          γ 1 1 * (γ 0 1 - γ 1 0 + 3)) : ℤ) / 6)) := by
      have h1 : (-I : ℂ) * (-I) = cexp (π * I * ((6 : ℤ) / 6)) := by
        rw [show π * I * (((6 : ℤ) : ℂ) / 6) = π * I by push_cast; ring, Complex.exp_pi_mul_I]
        linear_combination Complex.I_sq
      rw [← mul_assoc, h1, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hnegI2]
    refine exp_pi_I_div_six_congr ?_
    obtain ⟨ka, hka⟩ := haOdd
    obtain ⟨kc, hkc⟩ := Int.not_odd_iff_even.mp hcOdd
    refine twelve_dvd_of_zmod_three_four ?_ ?_
    · have hdet3 : (γ 0 0 : ZMod 3) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
        simpa using congrArg (Int.cast : ℤ → ZMod 3) hdet
      push_cast
      exact (by decide : ∀ a b c d : ZMod 3, a * d - b * c = 1 →
        -d * b * (1 - a ^ 2) + a * (-c + b - 3) -
          (6 + (a * c * (1 - d ^ 2) + d * (b - c + 3))) = 0)
        (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1) hdet3
    · have hdet4 : (γ 0 0 : ZMod 4) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
        simpa using congrArg (Int.cast : ℤ → ZMod 4) hdet
      have ha4 : (γ 0 0 : ZMod 4) = 2 * (ka : ZMod 4) + 1 := by
        simpa using congrArg (Int.cast : ℤ → ZMod 4) hka
      have hc4 : (γ 1 0 : ZMod 4) = (kc : ZMod 4) + (kc : ZMod 4) := by
        simpa using congrArg (Int.cast : ℤ → ZMod 4) hkc
      push_cast
      rw [ha4, hc4] at hdet4 ⊢
      exact (by decide : ∀ ka' b kc' d : ZMod 4,
        (2 * ka' + 1) * d - b * (kc' + kc') = 1 →
        -d * b * (1 - (2 * ka' + 1) ^ 2) + (2 * ka' + 1) * (-(kc' + kc') + b - 3) -
          (6 + ((2 * ka' + 1) * (kc' + kc') * (1 - d ^ 2) +
            d * (b - (kc' + kc') + 3))) = 0)
        ka (γ 0 1) kc (γ 1 1) hdet4
  · congr 1
    refine exp_pi_I_div_six_congr ?_
    obtain ⟨ka, hka⟩ := Int.not_odd_iff_even.mp haOdd
    obtain ⟨kc, hkc⟩ := hcOdd
    refine twelve_dvd_of_zmod_three_four ?_ ?_
    · have hdet3 : (γ 0 0 : ZMod 3) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
        simpa using congrArg (Int.cast : ℤ → ZMod 3) hdet
      push_cast
      exact (by decide : ∀ a b c d : ZMod 3, a * d - b * c = 1 →
        -c * a * (1 - b ^ 2) + b * (-d - a + 3) -
          (b * d * (1 - c ^ 2) + c * (a + d - 3)) = 0)
        (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1) hdet3
    · have hdet4 : (γ 0 0 : ZMod 4) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
        simpa using congrArg (Int.cast : ℤ → ZMod 4) hdet
      have ha4 : (γ 0 0 : ZMod 4) = (ka : ZMod 4) + (ka : ZMod 4) := by
        simpa using congrArg (Int.cast : ℤ → ZMod 4) hka
      have hc4 : (γ 1 0 : ZMod 4) = 2 * (kc : ZMod 4) + 1 := by
        simpa using congrArg (Int.cast : ℤ → ZMod 4) hkc
      push_cast
      rw [ha4, hc4] at hdet4 ⊢
      exact (by decide : ∀ ka' b kc' d : ZMod 4,
        (ka' + ka') * d - b * (2 * kc' + 1) = 1 →
        -(2 * kc' + 1) * (ka' + ka') * (1 - b ^ 2) + b * (-d - (ka' + ka') + 3) -
          (b * d * (1 - (2 * kc' + 1) ^ 2) +
            (2 * kc' + 1) * ((ka' + ka') + d - 3)) = 0)
        ka (γ 0 1) kc (γ 1 1) hdet4
  · exfalso
    obtain ⟨ka, hka⟩ := Int.not_odd_iff_even.mp haOdd
    obtain ⟨kc, hkc⟩ := Int.not_odd_iff_even.mp hcOdd
    have hdet2 : (γ 0 0 : ZMod 2) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
      simpa using congrArg (Int.cast : ℤ → ZMod 2) hdet
    have ha2 : (γ 0 0 : ZMod 2) = 0 := by
      have h := congrArg (Int.cast : ℤ → ZMod 2) hka
      simpa [CharTwo.add_self_eq_zero] using h
    have hc2 : (γ 1 0 : ZMod 2) = 0 := by
      have h := congrArg (Int.cast : ℤ → ZMod 2) hkc
      simpa [CharTwo.add_self_eq_zero] using h
    rw [ha2, hc2] at hdet2
    norm_num at hdet2

/-- **Exact `SL₂(ℤ)` transformation of Siegel functions**: for every `γ ∈ SL₂(ℤ)`, the multiplier
in `g_r(γ τ) = ε(γ) g_{r γ}(τ)` equals `yangMultiplier (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1)`. -/
theorem siegelFunction_smul_eq_yangMultiplier (γ : SL(2, ℤ)) (r : Fin 2 → ℝ) (τ : ℍ) :
    TauCeti.ModularForm.siegelFunction r ↑(γ • τ) =
      yangMultiplier (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1) *
        TauCeti.ModularForm.siegelFunction
          (r ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) τ := by
  have hγ : γ ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T * ModularGroup.S} := by
    rw [TauCeti.Matrix.SpecialLinearGroup.closure_S_T_mul_S]
    trivial
  have hgen : ∃ ε : ℂ, ε ≠ 0 ∧
      (∀ x : SL(2, ℤ),
        yangMultiplier ((γ * x) 0 0) ((γ * x) 0 1) ((γ * x) 1 0) ((γ * x) 1 1) =
          ε * yangMultiplier (x 0 0) (x 0 1) (x 1 0) (x 1 1)) ∧
      ∀ (r : Fin 2 → ℝ) (τ : ℍ), TauCeti.ModularForm.siegelFunction r ↑(γ • τ) =
        ε * TauCeti.ModularForm.siegelFunction
          (r ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) τ := by
    induction hγ using Subgroup.closure_induction with
    | one => exact ⟨1, one_ne_zero, fun x ↦ by simp, fun r τ ↦ by simp⟩
    | mem g hg =>
      rcases hg with rfl | rfl
      · refine ⟨-I, neg_ne_zero.mpr I_ne_zero, fun x ↦ yangMultiplier_S_mul x, fun r τ ↦ ?_⟩
        rw [TauCeti.Matrix.SpecialLinearGroup.vecMul_map_modularGroup_S,
          ← TauCeti.ModularForm.siegelFunction_apply_neg_one_div r τ.im_pos,
          ModularGroup.coe_S_smul]
      · refine ⟨cexp (π * I / 6) * (-I),
          mul_ne_zero (Complex.exp_ne_zero _) (neg_ne_zero.mpr I_ne_zero),
          fun x ↦ by rw [mul_assoc, yangMultiplier_T_mul, yangMultiplier_S_mul, mul_assoc],
          fun r τ ↦ ?_⟩
        rw [mul_smul, ModularGroup.coe_T_smul,
          TauCeti.ModularForm.siegelFunction_apply_add_one,
          ModularGroup.coe_S_smul,
          TauCeti.ModularForm.siegelFunction_apply_neg_one_div ![r 0, r 0 + r 1] τ.im_pos,
          Matrix.SpecialLinearGroup.vecMul_map_mul,
          TauCeti.Matrix.SpecialLinearGroup.vecMul_map_modularGroup_T,
          TauCeti.Matrix.SpecialLinearGroup.vecMul_map_modularGroup_S, mul_assoc]
    | mul g h _ _ hg hh =>
      obtain ⟨ε₁, hε₁, hm₁, hs₁⟩ := hg
      obtain ⟨ε₂, hε₂, hm₂, hs₂⟩ := hh
      exact ⟨ε₁ * ε₂, mul_ne_zero hε₁ hε₂,
        fun x ↦ by rw [mul_assoc, hm₁, hm₂, mul_assoc],
        fun r τ ↦ by rw [mul_smul, hs₁, hs₂,
          Matrix.SpecialLinearGroup.vecMul_map_mul, mul_assoc]⟩
    | inv g _ hg =>
      obtain ⟨ε, hε, hm, hs⟩ := hg
      refine ⟨ε⁻¹, inv_ne_zero hε, fun x ↦ ?_, fun r τ ↦ ?_⟩
      · have h := hm (g⁻¹ * x)
        rw [mul_inv_cancel_left] at h
        rw [h, inv_mul_cancel_left₀ hε]
      · have h := hs (r ᵥ* (↑g⁻¹ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) (g⁻¹ • τ)
        rw [smul_inv_smul, Matrix.SpecialLinearGroup.vecMul_map_inv_vecMul_map] at h
        rw [h, inv_mul_cancel_left₀ hε]
  obtain ⟨ε, _, hm, hs⟩ := hgen
  have h1 : yangMultiplier 1 0 0 1 = 1 := by
    rw [yangMultiplier_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]
    have h3 : π * I * (((1 : ℤ) * 0 * (1 - 1 ^ 2) + 1 * (0 - 0 + 3) : ℤ) / 6) = π / 2 * I := by
      push_cast
      ring
    rw [h3, Complex.exp_pi_div_two_mul_I]
    linear_combination -I_sq
  have hεeq : yangMultiplier (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1) = ε := by
    have h := hm 1
    have h00 : ((1 : SL(2, ℤ)) 0 0) = 1 := rfl
    have h01 : ((1 : SL(2, ℤ)) 0 1) = 0 := rfl
    have h10 : ((1 : SL(2, ℤ)) 1 0) = 0 := rfl
    have h11 : ((1 : SL(2, ℤ)) 1 1) = 1 := rfl
    rw [mul_one, h00, h01, h10, h11, h1, mul_one] at h
    exact h
  rw [hεeq]
  exact hs r τ

/-- `yangMultiplier` is a twelfth root of unity whenever `a * d - b * c = 1`. -/
theorem yangMultiplier_pow_twelve {a b c d : ℤ} (hdet : a * d - b * c = 1) :
    yangMultiplier a b c d ^ 12 = 1 := by
  let γ : SL(2, ℤ) := ⟨!![a, b; c, d], by simpa [Matrix.det_fin_two] using hdet⟩
  obtain ⟨ε, hε12, hε⟩ := TauCeti.ModularForm.exists_siegelFunction_smul_eq_mul γ
  have h0 : TauCeti.ModularForm.siegelFunction ![0, 1 / 2] UpperHalfPlane.I ≠ 0 := by
    refine TauCeti.ModularForm.siegelFunction_ne_zero (fun s hs ↦ ?_) UpperHalfPlane.I.im_pos
    have hs1 : (1 / 2 : ℝ) = (s 1 : ℝ) := by simpa using congrFun hs 1
    have hs1' : (1 : ℤ) = 2 * s 1 := by
      exact_mod_cast (show (1 : ℝ) = 2 * (s 1 : ℝ) by linarith)
    omega
  have h1 := siegelFunction_smul_eq_yangMultiplier γ
    (![0, 1 / 2] ᵥ* (↑γ⁻¹ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) UpperHalfPlane.I
  have h2 := hε
    (![0, 1 / 2] ᵥ* (↑γ⁻¹ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) UpperHalfPlane.I
  rw [Matrix.SpecialLinearGroup.vecMul_map_inv_vecMul_map] at h1 h2
  have heq : yangMultiplier a b c d = ε :=
    mul_right_cancel₀ h0 (h1.symm.trans h2)
  rw [heq, hε12]

/-- **Transformation of `generalizedEta` under `Γ₀(N)`** (Yang): for `γ = [a, b; c, d] ∈ Γ₀(N)`
with `c ≠ 0` and `N > 0`,
`η_{N, g}(γ τ) = yangMultiplier a (b N) (c / N) d * exp(π i (g² a b / N - g b)) * η_{N, a g}(τ)`. -/
theorem generalizedEta_gamma0_smul {N : ℕ} (hN : 0 < N) (g : ℤ) {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma0 N) (_hc : γ 1 0 ≠ 0) (τ : ℍ) :
    generalizedEta N g (γ • τ) =
      yangMultiplier (γ 0 0) (γ 0 1 * N) (γ 1 0 / N) (γ 1 1) *
        cexp (π * I * (((g ^ 2 * γ 0 0 * γ 0 1 : ℤ) : ℂ) / N - (g * γ 0 1 : ℤ))) *
        generalizedEta N (γ 0 0 * g) τ := by
  have hdvd : (N : ℤ) ∣ γ 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) N).mp (CongruenceSubgroup.Gamma0_mem.mp hγ)
  have hNC0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hNR0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hcdiv : (γ 1 0 / (N : ℤ)) * (N : ℤ) = γ 1 0 := Int.ediv_mul_cancel hdvd
  have hdet : γ 0 0 * γ 1 1 - (γ 0 1 * N) * (γ 1 0 / N) = 1 := by
    have h := Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one γ
    calc
      γ 0 0 * γ 1 1 - (γ 0 1 * N) * (γ 1 0 / N)
        = γ 0 0 * γ 1 1 - γ 0 1 * ((γ 1 0 / N) * N) := by ring
      _ = γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 := by rw [hcdiv]
      _ = 1 := h
  let γ' : SL(2, ℤ) := ⟨!![γ 0 0, γ 0 1 * N; γ 1 0 / N, γ 1 1], by
    simpa [Matrix.det_fin_two] using hdet⟩
  have hzNim : 0 < ((N : ℂ) * (τ : ℂ)).im := by
    simpa using mul_pos (Nat.cast_pos.mpr hN) τ.im_pos
  let zN : ℍ := UpperHalfPlane.ofComplex ((N : ℂ) * (τ : ℂ))
  have hzN : (zN : ℂ) = (N : ℂ) * (τ : ℂ) :=
    congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos hzNim)
  have hdenγ : ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) ≠ 0 :=
    UpperHalfPlane.denom_ne_zero γ τ
  have hdenγ' : ((γ' 1 0 : ℂ) * (zN : ℂ) + (γ' 1 1 : ℂ)) ≠ 0 :=
    UpperHalfPlane.denom_ne_zero γ' zN
  have hsmul : (N : ℂ) * ↑(γ • τ) = ↑(γ' • zN) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_specialLinearGroup_apply]
    simp only [γ', Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Matrix.cons_val_one, hzN, eq_intCast, Complex.ofReal_intCast]
    have hcC : ((γ 1 0 / (N : ℤ) : ℤ) : ℂ) * (N : ℂ) = (γ 1 0 : ℂ) := by exact_mod_cast hcdiv
    have hden_eq : ((γ 1 0 / (N : ℤ) : ℤ) : ℂ) * ((N : ℂ) * (τ : ℂ)) + (γ 1 1 : ℂ) =
        (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ) := by
      linear_combination (τ : ℂ) * hcC
    rw [hden_eq]
    field_simp
    push_cast
    ring
  have hvec : ![((g : ℝ) / N), 0] ᵥ* (γ' : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ) =
      ![(((γ 0 0 * g : ℤ) : ℝ) / N), 0] + fun i ↦ (![(0 : ℤ), g * γ 0 1] i : ℝ) := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, γ', vecMul, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
        Int.coe_castRingHom, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_fin_one, Matrix.cons_val_one, zero_mul, add_zero, Pi.add_apply]
      push_cast
      ring
    · simp only [Fin.mk_one, γ', vecMul, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
        Int.coe_castRingHom, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_fin_one, Matrix.cons_val_one, zero_mul, add_zero, Pi.add_apply,
        Int.cast_mul]
      field_simp
      push_cast
      ring
  rw [generalizedEta_eq_neg_siegelFunction hN g (γ • τ),
    generalizedEta_eq_neg_siegelFunction hN (γ 0 0 * g) τ, hsmul,
    siegelFunction_smul_eq_yangMultiplier γ' _ zN, hvec,
    TauCeti.ModularForm.siegelFunction_add_intCast _ _ zN.im_pos, hzN]
  simp only [γ', Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
    Matrix.cons_val_one, Int.cast_zero, zero_mul, zero_sub, mul_neg, neg_neg, zero_add, add_zero]
  have hphase : (-1 : ℂ) ^ (g * γ 0 1) *
      cexp (π * I * (((g * γ 0 1 : ℤ) : ℂ) * ((((γ 0 0 * g : ℤ) : ℝ) / N : ℝ) : ℂ))) =
      cexp (π * I * (((g ^ 2 * γ 0 0 * γ 0 1 : ℤ) : ℂ) / N - (g * γ 0 1 : ℤ))) := by
    have hm1 : (-1 : ℂ) ^ (g * γ 0 1) = cexp (π * I * (-((g * γ 0 1 : ℤ) : ℂ))) := by
      rw [show π * I * (-((g * γ 0 1 : ℤ) : ℂ)) = ((g * γ 0 1 : ℤ) : ℂ) * (-(π * I)) by ring,
        exp_intCast_mul, Complex.exp_neg_pi_mul_I]
    rw [hm1, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  linear_combination
    (-(yangMultiplier (γ 0 0) (γ 0 1 * N) (γ 1 0 / N) (γ 1 1) *
      TauCeti.ModularForm.siegelFunction ![(((γ 0 0 * g : ℤ) : ℝ) / N), 0]
        ((N : ℂ) * (τ : ℂ)))) * hphase

end GammaZeroTransformation

section CuspOrder

/-! ### 5. Periodic Bernoulli Polynomial and Leading `q`-Order at Cusps -/

/-- The periodic second Bernoulli function $P_2(t) := B_2(\{t\})$, where $\{t\} = \mathrm{fract}(t)$
is the fractional part of $t \in \mathbb{R}$. -/
noncomputable def bernoulliPeriod2 (t : ℝ) : ℝ :=
  bernoulliFun 2 (Int.fract t)

/-- Explicit defining formula for `ModularForm.bernoulliPeriod2`. -/
theorem bernoulliPeriod2_def (t : ℝ) :
    bernoulliPeriod2 t = bernoulliFun 2 (Int.fract t) :=
  rfl

/-- Periodicity of `bernoulliPeriod2` under integer shifts: `P₂(t + n) = P₂(t)`. -/
@[simp]
theorem bernoulliPeriod2_add_intCast (t : ℝ) (n : ℤ) :
    bernoulliPeriod2 (t + n) = bernoulliPeriod2 t := by
  simp [bernoulliPeriod2_def]

/-- Upper-triangular decomposition of `![![N, 0], ![0, 1]] * γ`: for `N > 0` and `γ ∈ SL₂(ℤ)`,
with `α = gcd(c, N)` and `δ' = N / α`, there exist `γ' ∈ SL₂(ℤ)` and `β : ℤ` such that
`γ' * ![![α, β], ![0, δ']] = ![![N * a, N * b], ![c, d]]`. -/
private lemma exists_sl2z_upper_triangular_decomp {N : ℕ} (hN : 0 < N) (γ : SL(2, ℤ)) :
    let α : ℕ := Int.gcd (γ 1 0) N
    let δ' : ℕ := N / α
    ∃ (γ' : SL(2, ℤ)) (β : ℤ),
      (γ' : Matrix (Fin 2) (Fin 2) ℤ) * !![(α : ℤ), β; 0, (δ' : ℤ)] =
        !![(N : ℤ) * γ 0 0, (N : ℤ) * γ 0 1; γ 1 0, γ 1 1] := by
  intro α δ'
  have hαdvd_c : (α : ℤ) ∣ γ 1 0 := Int.gcd_dvd_left (γ 1 0) N
  have hαdvd_N : α ∣ N := Int.natCast_dvd.mp (Int.gcd_dvd_right (γ 1 0) N)
  have hαδ' : α * δ' = N := Nat.mul_div_cancel' hαdvd_N
  have hαpos : 0 < α := Nat.pos_of_dvd_of_pos hαdvd_N hN
  have hα0 : (α : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hαpos.ne'
  set c' : ℤ := γ 1 0 / (α : ℤ)
  have hc' : c' * (α : ℤ) = γ 1 0 := Int.ediv_mul_cancel hαdvd_c
  set A' : ℤ := (δ' : ℤ) * γ 0 0
  have hcop : IsCoprime A' c' := by
    have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 :=
      Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one γ
    have hcop_ac : IsCoprime (γ 0 0) c' :=
      ⟨γ 1 1, -(γ 0 1 * (α : ℤ)), by linear_combination hdet - γ 0 1 * hc'⟩
    have hgcd_one : Int.gcd c' (δ' : ℤ) = 1 := by
      have hg : (Int.gcd c' (δ' : ℤ) : ℤ) * (α : ℤ) = (α : ℤ) := by
        have h1 : Int.gcd (c' * (α : ℤ)) ((δ' : ℤ) * (α : ℤ)) =
            Int.gcd c' (δ' : ℤ) * Int.natAbs (α : ℤ) := Int.gcd_mul_right c' (α : ℤ) (δ' : ℤ)
        have h2 : (δ' : ℤ) * (α : ℤ) = (N : ℤ) := by exact_mod_cast (mul_comm δ' α).trans hαδ'
        rw [hc', h2] at h1
        have h3 : (Int.gcd (γ 1 0) N : ℤ) = (Int.gcd c' (δ' : ℤ) : ℤ) * (α : ℤ) := by
          exact_mod_cast h1
        exact h3.symm
      exact_mod_cast mul_right_cancel₀ hα0 (hg.trans (one_mul _).symm)
    have hcop_dc : IsCoprime (δ' : ℤ) c' :=
      (Int.isCoprime_iff_gcd_eq_one.mpr hgcd_one).symm
    exact hcop_dc.mul_left hcop_ac
  obtain ⟨x, y, hxy⟩ := hcop
  let γ' : SL(2, ℤ) := ⟨!![A', -y; c', x], by
    simpa [Matrix.det_fin_two] using show A' * x - (-y) * c' = 1 by linear_combination hxy⟩
  let β : ℤ := x * ((N : ℤ) * γ 0 1) - (-y) * γ 1 1
  refine ⟨γ', β, ?_⟩
  have hN_eq : (N : ℤ) = (α : ℤ) * (δ' : ℤ) := by exact_mod_cast hαδ'.symm
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 :=
    Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one γ
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [γ', A', hN_eq, Fin.zero_eta, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one]
    ring
  · simp only [γ', β, A', hN_eq, Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
      Matrix.cons_val_one]
    linear_combination (-(δ' : ℤ) * γ 0 1 * y) * hc' +
      ((α : ℤ) * (δ' : ℤ) * γ 0 1) * hxy + (y * (δ' : ℤ)) * hdet
  · simp only [γ', Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one]
    linear_combination hc'
  · simp only [γ', β, A', hN_eq, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one]
    linear_combination (x * (δ' : ℤ) * γ 0 1) * hc' +
      (γ 1 1) * hxy + (-x * (δ' : ℤ)) * hdet

private lemma exists_sl2z_cusp_action_formula {N : ℕ} (hN : 0 < N) (γ : SL(2, ℤ)) :
    let α : ℕ := Int.gcd (γ 1 0) N
    let δ' : ℕ := N / α
    ∃ (γ' : SL(2, ℤ)) (β : ℤ) (wOf : ℍ → ℍ),
      γ' 0 0 * (α : ℤ) = (N : ℤ) * γ 0 0 ∧
      (∀ τ : ℍ, (wOf τ : ℂ) = ((α : ℂ) * (τ : ℂ) + (β : ℂ)) / (δ' : ℂ)) ∧
      (∀ τ : ℍ, (N : ℂ) * ↑(γ • τ) = ↑(γ' • wOf τ)) := by
  intro α δ'
  have hαdvd_N : α ∣ N := Int.natCast_dvd.mp (Int.gcd_dvd_right (γ 1 0) N)
  have hαδ' : α * δ' = N := Nat.mul_div_cancel' hαdvd_N
  have hαpos : 0 < α := Nat.pos_of_dvd_of_pos hαdvd_N hN
  have hδ'pos : 0 < δ' := Nat.div_pos (Nat.le_of_dvd hN hαdvd_N) hαpos
  have hδ'C0 : (δ' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hδ'pos.ne'
  obtain ⟨γ', β, hdecomp⟩ := exists_sl2z_upper_triangular_decomp hN γ
  have hA' : γ' 0 0 * (α : ℤ) = (N : ℤ) * γ 0 0 := by
    have h := congrFun (congrFun hdecomp 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
  have hC' : γ' 1 0 * (α : ℤ) = γ 1 0 := by
    have h := congrFun (congrFun hdecomp 1) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
  have hB'_eq : γ' 0 0 * β + γ' 0 1 * (δ' : ℤ) = (N : ℤ) * γ 0 1 := by
    have h := congrFun (congrFun hdecomp 0) 1
    dsimp only [δ']
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
  have hD'_eq : γ' 1 0 * β + γ' 1 1 * (δ' : ℤ) = γ 1 1 := by
    have h := congrFun (congrFun hdecomp 1) 1
    dsimp only [δ']
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
  let wOf : ℍ → ℍ := fun τ ↦
    UpperHalfPlane.ofComplex (((α : ℂ) * (τ : ℂ) + (β : ℂ)) / (δ' : ℂ))
  have hw_im : ∀ τ : ℍ, 0 < (((α : ℂ) * (τ : ℂ) + (β : ℂ)) / (δ' : ℂ)).im := by
    intro τ
    have him : (((α : ℂ) * (τ : ℂ) + (β : ℂ)) / (δ' : ℂ)).im =
        (α : ℝ) * τ.im / (δ' : ℝ) := by simp
    rw [him]
    positivity [hαpos, τ.im_pos, hδ'pos]
  have hw_coe : ∀ τ : ℍ, (wOf τ : ℂ) = ((α : ℂ) * (τ : ℂ) + (β : ℂ)) / (δ' : ℂ) := fun τ ↦
    congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos (hw_im τ))
  refine ⟨γ', β, wOf, hA', hw_coe, fun τ ↦ ?_⟩
  rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [hw_coe, eq_intCast, Complex.ofReal_intCast]
  have hden1 : (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ) ≠ 0 := UpperHalfPlane.denom_ne_zero γ τ
  have hden2 : (γ' 1 0 : ℂ) * (((α : ℂ) * (τ : ℂ) + (β : ℂ)) / (δ' : ℂ)) + (γ' 1 1 : ℂ) ≠ 0 := by
    rw [← hw_coe]
    exact UpperHalfPlane.denom_ne_zero γ' (wOf τ)
  have hnum_id : (γ' 0 0 : ℂ) * ((α : ℂ) * (τ : ℂ) + (β : ℂ)) + (γ' 0 1 : ℂ) * (δ' : ℂ) =
      (N : ℂ) * ((γ 0 0 : ℂ) * (τ : ℂ) + (γ 0 1 : ℂ)) := by
    have h1 : (γ' 0 0 : ℂ) * (α : ℂ) = (N : ℂ) * (γ 0 0 : ℂ) := by exact_mod_cast hA'
    have h2 : (γ' 0 0 : ℂ) * (β : ℂ) + (γ' 0 1 : ℂ) * (δ' : ℂ) = (N : ℂ) * (γ 0 1 : ℂ) := by
      exact_mod_cast hB'_eq
    linear_combination (τ : ℂ) * h1 + h2
  have hden_id : (γ' 1 0 : ℂ) * ((α : ℂ) * (τ : ℂ) + (β : ℂ)) + (γ' 1 1 : ℂ) * (δ' : ℂ) =
      (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ) := by
    have h1 : (γ' 1 0 : ℂ) * (α : ℂ) = (γ 1 0 : ℂ) := by exact_mod_cast hC'
    have h2 : (γ' 1 0 : ℂ) * (β : ℂ) + (γ' 1 1 : ℂ) * (δ' : ℂ) = (γ 1 1 : ℂ) := by
      exact_mod_cast hD'_eq
    linear_combination (τ : ℂ) * h1 + h2
  have hquot :
      ((γ' 0 0 : ℂ) * (((α : ℂ) * (τ : ℂ) + (β : ℂ)) / (δ' : ℂ)) + (γ' 0 1 : ℂ)) /
        ((γ' 1 0 : ℂ) * (((α : ℂ) * (τ : ℂ) + (β : ℂ)) / (δ' : ℂ)) + (γ' 1 1 : ℂ)) =
      ((γ' 0 0 : ℂ) * ((α : ℂ) * (τ : ℂ) + (β : ℂ)) + (γ' 0 1 : ℂ) * (δ' : ℂ)) /
        ((γ' 1 0 : ℂ) * ((α : ℂ) * (τ : ℂ) + (β : ℂ)) + (γ' 1 1 : ℂ) * (δ' : ℂ)) := by
    field_simp
  rw [hquot, hnum_id, hden_id]
  ring

/-- **Exact leading-term asymptotic at any cusp of `SL₂(ℤ)`**: for `N > 0`, `¬ (N ∣ g)`, and
`γ ∈ SL₂(ℤ)`, removing `exp(2π i τ · (gcd(c, N)² / (2N)) P₂(a g / gcd(c, N)))` from
`η_{N, g}(γ τ)` leaves a nonzero limit `c₀` as `Im τ → ∞`, with `‖c₀‖ = 1` whenever
`gcd(c, N) ∤ a g`. -/
theorem generalizedEta_tendsto_mul_exp_neg {N : ℕ} (hN : 0 < N) {g : ℤ} (hg : ¬ ((N : ℤ) ∣ g))
    (γ : SL(2, ℤ)) :
    ∃ c₀ : ℂ, c₀ ≠ 0 ∧ (¬ ((Int.gcd (γ 1 0) N : ℤ) ∣ γ 0 0 * g) → ‖c₀‖ = 1) ∧
      Tendsto (fun τ : ℍ ↦ generalizedEta N g (γ • τ) *
        cexp (-(2 * π * I * (τ : ℂ) *
          (((Int.gcd (γ 1 0) N : ℂ) ^ 2 / (2 * N)) *
            bernoulliPeriod2 (((γ 0 0 * g : ℤ) : ℝ) / (Int.gcd (γ 1 0) N : ℕ))))))
        atImInfty (𝓝 c₀) := by
  let α : ℕ := Int.gcd (γ 1 0) N
  let δ' : ℕ := N / α
  have hαdvd_c : (α : ℤ) ∣ γ 1 0 := Int.gcd_dvd_left (γ 1 0) N
  have hαdvd_N : α ∣ N := Int.natCast_dvd.mp (Int.gcd_dvd_right (γ 1 0) N)
  have hαδ' : α * δ' = N := Nat.mul_div_cancel' hαdvd_N
  have hαpos : 0 < α := Nat.pos_of_dvd_of_pos hαdvd_N hN
  have hδ'pos : 0 < δ' := Nat.div_pos (Nat.le_of_dvd hN hαdvd_N) hαpos
  have hαZ0 : (α : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hαpos.ne'
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hNR0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hαR0 : (α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hαpos.ne'
  have hδ'C0 : (δ' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hδ'pos.ne'
  obtain ⟨γ', β, wOf, hA', hw_coe, hsmul⟩ := exists_sl2z_cusp_action_formula hN γ
  let r' : Fin 2 → ℝ := ![((g : ℝ) / N), 0] ᵥ*
    (γ' : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)
  have hr'0 : r' 0 = ((γ 0 0 * g : ℤ) : ℝ) / α := by
    have hA'R : (γ' 0 0 : ℝ) * (α : ℝ) = (N : ℝ) * (γ 0 0 : ℝ) := by exact_mod_cast hA'
    simp only [r', vecMul, dotProduct, Fin.sum_univ_two, Matrix.map_apply, Int.coe_castRingHom,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, add_zero]
    change ((g : ℝ) / N) * (γ' 0 0 : ℝ) = ((γ 0 0 * g : ℤ) : ℝ) / (α : ℝ)
    push_cast
    rw [div_mul_eq_mul_div, div_eq_div_iff hNR0 hαR0]
    linear_combination (g : ℝ) * hA'R
  have hr'1 : r' 1 = ((γ' 0 1 * g : ℤ) : ℝ) / N := by
    simp only [r', vecMul, dotProduct, Fin.sum_univ_two, Matrix.map_apply, Int.coe_castRingHom,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, add_zero]
    push_cast
    ring
  let k₀ : ℤ := ⌊r' 0⌋
  let ρ₀ : ℝ := Int.fract (r' 0)
  have hr'split : r' = ![ρ₀, r' 1] + fun i ↦ (![k₀, (0 : ℤ)] i : ℝ) := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Pi.add_apply, Matrix.cons_val_zero]
      exact (Int.fract_add_floor (r' 0)).symm
    · simp
  let ε₁ : ℂ := yangMultiplier (γ' 0 0) (γ' 0 1) (γ' 1 0) (γ' 1 1)
  let ε₂ : ℂ := (-1 : ℂ) ^ k₀ * cexp (-(π * I * k₀ * r' 1))
  let ε₃ : ℂ := cexp (π * I * bernoulliFun 2 ρ₀ * (β : ℂ) / (δ' : ℂ))
  let L₀ : ℂ := -cexp (π * I * r' 1 * (ρ₀ - 1)) *
    (if ρ₀ = 0 then 1 - cexp (2 * π * I * r' 1) else 1)
  refine ⟨-(ε₁ * ε₂ * ε₃ * L₀), ?_, ?_, ?_⟩
  · have hε₁ : ε₁ ≠ 0 := by
      have hpow := yangMultiplier_pow_twelve
        (Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one γ')
      intro h0
      rw [show yangMultiplier (γ' 0 0) (γ' 0 1) (γ' 1 0) (γ' 1 1) = ε₁ from rfl, h0,
        zero_pow (by decide)] at hpow
      exact zero_ne_one hpow
    have hε₂ : ε₂ ≠ 0 := mul_ne_zero (zpow_ne_zero k₀ (by norm_num)) (Complex.exp_ne_zero _)
    have hε₃ : ε₃ ≠ 0 := Complex.exp_ne_zero _
    have hL₀ : L₀ ≠ 0 := by
      simp only [L₀, neg_mul, neg_ne_zero]
      refine mul_ne_zero (Complex.exp_ne_zero _) ?_
      split_ifs with hρ0
      · have hr'1_not_int : ∀ m : ℤ, r' 1 ≠ (m : ℝ) := by
          intro m hm
          have hαdvd_ag : (α : ℤ) ∣ γ 0 0 * g := by
            have h0 : r' 0 = (k₀ : ℝ) := by
              have hf : r' 0 - (k₀ : ℝ) = 0 := hρ0
              linarith
            rw [hr'0, div_eq_iff hαR0] at h0
            have h0' : (γ 0 0 * g : ℤ) = k₀ * (α : ℤ) := by exact_mod_cast h0
            exact ⟨k₀, h0'.trans (mul_comm _ _)⟩
          have hdet_γ : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 :=
            Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one γ
          have hcop_αa : IsCoprime (α : ℤ) (γ 0 0) := by
            obtain ⟨u, hu⟩ := hαdvd_c
            exact ⟨-(γ 0 1 * u), γ 1 1, by linear_combination hdet_γ + γ 0 1 * hu⟩
          obtain ⟨g₁, hg1⟩ := hcop_αa.dvd_of_dvd_mul_left hαdvd_ag
          have h1 : ((γ' 0 1 * ((α : ℤ) * g₁) : ℤ) : ℝ) = (m : ℝ) * (N : ℝ) := by
            rw [hr'1, hg1, div_eq_iff hNR0] at hm; exact hm
          have hN_eq : (N : ℤ) = (α : ℤ) * (δ' : ℤ) := by exact_mod_cast hαδ'.symm
          have h2 : (α : ℤ) * (γ' 0 1 * g₁) = (α : ℤ) * ((δ' : ℤ) * m) := by
            have h1' : γ' 0 1 * ((α : ℤ) * g₁) = m * (N : ℤ) := by exact_mod_cast h1
            rw [hN_eq] at h1'; linarith
          have hδ'dvd : (δ' : ℤ) ∣ γ' 0 1 * g₁ := ⟨m, mul_left_cancel₀ hαZ0 h2⟩
          have hdet_γ' : γ' 0 0 * γ' 1 1 - γ' 0 1 * γ' 1 0 = 1 :=
            Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one γ'
          have hA'd : γ' 0 0 = (δ' : ℤ) * γ 0 0 := by
            have hN' : (N : ℤ) * γ 0 0 = ((δ' : ℤ) * γ 0 0) * (α : ℤ) := by rw [hN_eq]; ring
            exact mul_right_cancel₀ hαZ0 (hA'.trans hN')
          have hcop_δB : IsCoprime (δ' : ℤ) (γ' 0 1) :=
            ⟨γ 0 0 * γ' 1 1, -γ' 1 0, by linear_combination hdet_γ' - γ' 1 1 * hA'd⟩
          obtain ⟨g₂, hg2⟩ := hcop_δB.dvd_of_dvd_mul_left hδ'dvd
          exact hg ⟨g₂, by rw [hg1, hg2, hN_eq]; ring⟩
        intro hsub
        obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp (sub_eq_zero.mp hsub).symm
        have harg : (r' 1 : ℂ) * (2 * π * I) = (m : ℂ) * (2 * π * I) := by linear_combination hm
        have h2piI : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
        exact hr'1_not_int m (by exact_mod_cast mul_right_cancel₀ h2piI harg)
      · exact one_ne_zero
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero hε₁ hε₂) hε₃) hL₀)
  · intro hndvd
    have hρ0_ne : ρ₀ ≠ 0 := by
      intro h0
      have h0' : r' 0 = (k₀ : ℝ) := by
        have hf : r' 0 - (k₀ : ℝ) = 0 := h0
        linarith
      rw [hr'0, div_eq_iff hαR0] at h0'
      have h0'' : (γ 0 0 * g : ℤ) = k₀ * (α : ℤ) := by exact_mod_cast h0'
      exact hndvd ⟨k₀, h0''.trans (mul_comm _ _)⟩
    have hε₁_norm : ‖ε₁‖ = 1 := by
      have hpow := yangMultiplier_pow_twelve
        (Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one γ')
      have hn : ‖ε₁‖ ^ 12 = 1 := by rw [← norm_pow, show ε₁ ^ 12 = 1 from hpow, norm_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by decide)).mp hn
    have hε₂_norm : ‖ε₂‖ = 1 := by simp [ε₂, norm_zpow, Complex.norm_exp]
    have hε₃_norm : ‖ε₃‖ = 1 := by
      have hre : (π * I * bernoulliFun 2 ρ₀ * (β : ℂ) / (δ' : ℂ)).re = 0 := by
        have hcast : π * I * bernoulliFun 2 ρ₀ * (β : ℂ) / (δ' : ℂ) =
            (((π * bernoulliFun 2 ρ₀ * (β : ℝ) / (δ' : ℝ) : ℝ) : ℂ) * I) := by
          simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_intCast,
            Complex.ofReal_natCast]; ring
        rw [hcast]; simp only [Complex.mul_I_re, Complex.ofReal_im, neg_zero]
      dsimp only [ε₃]; rw [Complex.norm_exp, hre, Real.exp_zero]
    have hL₀_norm : ‖L₀‖ = 1 := by simp [L₀, hρ0_ne, Complex.norm_exp]
    simp [hε₁_norm, hε₂_norm, hε₃_norm, hL₀_norm]
  · have hw_tendsto : Tendsto wOf atImInfty atImInfty := by
      rw [UpperHalfPlane.atImInfty, tendsto_comap_iff]
      have him : Tendsto (fun τ : ℍ ↦ τ.im) atImInfty atTop := tendsto_comap
      have hpos : (0 : ℝ) < (α : ℝ) / (δ' : ℝ) :=
        div_pos (Nat.cast_pos.mpr hαpos) (Nat.cast_pos.mpr hδ'pos)
      have him_eq : ∀ τ : ℍ, (wOf τ).im = (α : ℝ) / (δ' : ℝ) * τ.im := by
        intro τ
        have hdiv_im : (((α : ℂ) * (τ : ℂ) + (β : ℂ)) / (δ' : ℂ)).im =
            (α : ℝ) / (δ' : ℝ) * τ.im := by
          rw [← Complex.ofReal_natCast δ', Complex.div_ofReal_im]
          simp [Complex.add_im, Complex.mul_im]; ring
        rw [← UpperHalfPlane.coe_im, hw_coe]; exact hdiv_im
      exact (him.const_mul_atTop hpos).congr fun τ ↦ (him_eq τ).symm
    have hmain := ((TauCeti.ModularForm.tendsto_siegelFunction_mul_exp_neg
      (r := ![ρ₀, r' 1]) (Int.fract_nonneg (r' 0)) (Int.fract_lt_one (r' 0))).comp
      hw_tendsto).const_mul (-(ε₁ * ε₂ * ε₃))
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hmain
    have hlim_eq :
        -(ε₁ * ε₂ * ε₃) *
            (-cexp (π * I * r' 1 * (ρ₀ - 1)) *
              if ρ₀ = 0 then 1 - cexp (2 * π * I * r' 1) else 1) =
          -(ε₁ * ε₂ * ε₃ * L₀) := by dsimp only [L₀]; ring
    rw [hlim_eq] at hmain
    refine hmain.congr fun τ ↦ ?_
    have hsf_shift :=
      TauCeti.ModularForm.siegelFunction_add_intCast ![ρ₀, r' 1] ![k₀, 0] (wOf τ).im_pos
    rw [← hr'split] at hsf_shift
    rw [Function.comp_apply, generalizedEta_eq_neg_siegelFunction hN g (γ • τ), hsmul τ,
      siegelFunction_smul_eq_yangMultiplier γ' _ (wOf τ), hsf_shift]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_zero,
      mul_zero, zero_add, add_zero]
    have hzero : (k₀ : ℂ) * (r' 1 : ℂ) - (0 : ℂ) * (ρ₀ : ℂ) = (k₀ : ℂ) * (r' 1 : ℂ) := by
      ring
    rw [hzero]
    have hexp_split :
        cexp (π * I * bernoulliFun 2 ρ₀ * (wOf τ : ℂ)) *
          cexp (-(2 * π * I * (τ : ℂ) *
            (((α : ℂ) ^ 2 / (2 * N)) * bernoulliPeriod2 (((γ 0 0 * g : ℤ) : ℝ) / α)))) =
        ε₃ := by
      have hB : bernoulliPeriod2 (((γ 0 0 * g : ℤ) : ℝ) / α) = bernoulliFun 2 ρ₀ := by
        rw [bernoulliPeriod2_def, ← hr'0]
      have harg :
          π * I * bernoulliFun 2 ρ₀ * (((α : ℂ) * (τ : ℂ) + (β : ℂ)) / (δ' : ℂ)) +
            -(2 * π * I * (τ : ℂ) *
              (((α : ℂ) ^ 2 / (2 * N)) * bernoulliFun 2 ρ₀)) =
          π * I * bernoulliFun 2 ρ₀ * (β : ℂ) / (δ' : ℂ) := by
        have hN_eq : (N : ℂ) = (α : ℂ) * (δ' : ℂ) := by exact_mod_cast hαδ'.symm
        rw [hN_eq]; field_simp; ring
      rw [hB, hw_coe, ← Complex.exp_add]; congr 1
    calc
      -(ε₁ * ε₂ * ε₃) *
          (TauCeti.ModularForm.siegelFunction ![ρ₀, r' 1] (wOf τ : ℂ) *
            cexp (-(π * I * bernoulliFun 2 ρ₀ * (wOf τ : ℂ))))
        = -(ε₁ * ε₂ * TauCeti.ModularForm.siegelFunction ![ρ₀, r' 1] (wOf τ : ℂ)) *
            (cexp (-(π * I * bernoulliFun 2 ρ₀ * (wOf τ : ℂ))) * ε₃) := by ring
      _ = -(ε₁ * ε₂ * TauCeti.ModularForm.siegelFunction ![ρ₀, r' 1] (wOf τ : ℂ)) *
            (cexp (-(π * I * bernoulliFun 2 ρ₀ * (wOf τ : ℂ))) *
              (cexp (π * I * bernoulliFun 2 ρ₀ * (wOf τ : ℂ)) *
                cexp (-(2 * π * I * (τ : ℂ) *
                  (((Int.gcd (γ 1 0) N : ℂ) ^ 2 / (2 * N)) *
                    bernoulliPeriod2 (((γ 0 0 * g : ℤ) : ℝ) / (Int.gcd (γ 1 0) N : ℕ))))))) := by
          rw [hexp_split]
      _ = -(ε₁ * (ε₂ * TauCeti.ModularForm.siegelFunction ![ρ₀, r' 1] (wOf τ : ℂ))) *
            cexp (-(2 * π * I * (τ : ℂ) *
              (((Int.gcd (γ 1 0) N : ℂ) ^ 2 / (2 * N)) *
                bernoulliPeriod2 (((γ 0 0 * g : ℤ) : ℝ) / (Int.gcd (γ 1 0) N : ℕ))))) := by
          rw [← mul_assoc (cexp _), ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
          ring
      _ = -(yangMultiplier (γ' 0 0) (γ' 0 1) (γ' 1 0) (γ' 1 1) *
            ((-1) ^ k₀ * cexp (-(π * I * ((k₀ : ℂ) * (r' 1 : ℂ)))) *
              TauCeti.ModularForm.siegelFunction ![ρ₀, r' 1] (wOf τ : ℂ))) *
          cexp (-(2 * π * I * (τ : ℂ) *
            (((Int.gcd (γ 1 0) N : ℂ) ^ 2 / (2 * N)) *
              bernoulliPeriod2 (((γ 0 0 * g : ℤ) : ℝ) / (Int.gcd (γ 1 0) N : ℕ))))) := by
          simp only [ε₁, ε₂, mul_assoc]

private lemma norm_exp_two_pi_I_coe (τ : ℍ) :
    ‖cexp (2 * π * I * (τ : ℂ))‖ = Real.exp (-2 * π * τ.im) := by
  rw [Complex.norm_exp]; congr 1
  simp [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, UpperHalfPlane.coe_im]

/-- **Logarithmic `q`-order at any cusp of `SL₂(ℤ)`** (Yang):
`log ‖η_{N, g}(γ τ)‖ / log ‖q‖ → (gcd(c, N)² / (2N)) P₂(a g / gcd(c, N))` as `Im τ → ∞`. -/
theorem generalizedEta_tendsto_log_norm_div_log_norm_q {N : ℕ} (hN : 0 < N) {g : ℤ}
    (hg : ¬ ((N : ℤ) ∣ g)) (γ : SL(2, ℤ)) :
    Tendsto (fun τ : ℍ ↦ Real.log ‖generalizedEta N g (γ • τ)‖ /
      Real.log ‖cexp (2 * π * I * (τ : ℂ))‖) atImInfty
      (𝓝 (((Int.gcd (γ 1 0) N : ℝ) ^ 2 / (2 * N)) *
        bernoulliPeriod2 (((γ 0 0 * g : ℤ) : ℝ) / (Int.gcd (γ 1 0) N : ℕ)))) := by
  obtain ⟨c₀, hc₀, _, hlim⟩ := generalizedEta_tendsto_mul_exp_neg hN hg γ
  set ord : ℝ := ((Int.gcd (γ 1 0) N : ℝ) ^ 2 / (2 * N)) *
    bernoulliPeriod2 (((γ 0 0 * g : ℤ) : ℝ) / (Int.gcd (γ 1 0) N : ℕ))
  have hordC : (((Int.gcd (γ 1 0) N : ℂ) ^ 2 / (2 * N)) *
      (bernoulliPeriod2 (((γ 0 0 * g : ℤ) : ℝ) / (Int.gcd (γ 1 0) N : ℕ)) : ℂ)) =
      (ord : ℂ) := by
    simp only [ord, ofReal_div, ofReal_mul, ofReal_pow, ofReal_natCast, ofReal_ofNat]
  have hnorm : Tendsto (fun τ : ℍ ↦ ‖generalizedEta N g (γ • τ)‖ /
      ‖cexp (2 * π * I * (τ : ℂ))‖ ^ ord) atImInfty (𝓝 ‖c₀‖) := by
    refine hlim.norm.congr fun τ ↦ ?_
    rw [norm_mul, norm_exp_two_pi_I_coe, ← Real.exp_mul, Complex.norm_exp, hordC]
    have hrhs : ‖generalizedEta N g (γ • τ)‖ / Real.exp (-2 * π * τ.im * ord) =
        ‖generalizedEta N g (γ • τ)‖ * Real.exp (-(-2 * π * τ.im * ord)) := by
      rw [div_eq_mul_inv, Real.exp_neg]
    rw [hrhs]
    congr 2
    simp only [neg_re, mul_re, mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.I_re,
      Complex.I_im, ofReal_re, ofReal_im, mul_zero, zero_add, add_zero, mul_one, coe_im]
    ring
  have hlog := hnorm.log (norm_ne_zero_iff.mpr hc₀)
  have him : Tendsto (fun τ : ℍ ↦ τ.im) atImInfty atTop := tendsto_comap
  have hden : Tendsto (fun τ : ℍ ↦ Real.log ‖cexp (2 * π * I * (τ : ℂ))‖) atImInfty atBot := by
    refine (him.const_mul_atTop_of_neg (neg_neg_of_pos (by positivity : 0 < 2 * π))).congr
      fun τ ↦ ?_
    simp only [norm_exp_two_pi_I_coe, Real.log_exp]; ring
  have h := (hlog.div_atBot hden).add_const ord
  simp only [zero_add] at h
  refine h.congr fun τ ↦ ?_
  have hne : generalizedEta N g (γ • τ) ≠ 0 := generalizedEta_ne_zero hN hg (γ • τ)
  have hq : 0 < ‖cexp (2 * π * I * (τ : ℂ))‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
  have hq1 : ‖cexp (2 * π * I * (τ : ℂ))‖ ≠ 1 :=
    ne_of_lt (UpperHalfPlane.norm_exp_two_pi_I_lt_one τ)
  rw [Real.log_div (norm_ne_zero_iff.mpr hne) (ne_of_gt (Real.rpow_pos_of_pos hq _)),
    Real.log_rpow hq]
  field_simp [Real.log_ne_zero_of_pos_of_ne_one hq hq1]; ring

private lemma bernoulliPeriod2_nat_mul_sq_eq {α : ℕ} (hα : 0 < α) (m : ℤ) :
    6 * (α : ℝ) ^ 2 * bernoulliPeriod2 ((m : ℝ) / α) =
      ((6 * (m % (α : ℤ)) ^ 2 - 6 * (α : ℤ) * (m % (α : ℤ)) + (α : ℤ) ^ 2 : ℤ) : ℝ) := by
  have hαR0 : (α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hα.ne'
  have hαZ0 : (α : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hα.ne'
  have hdiv : (m : ℝ) / (α : ℝ) = ((m / (α : ℤ) : ℤ) : ℝ) + ((m % (α : ℤ) : ℤ) : ℝ) / (α : ℝ) := by
    have he := Int.mul_ediv_add_emod m (α : ℤ)
    have heR : ((m / (α : ℤ) : ℤ) : ℝ) * (α : ℝ) + ((m % (α : ℤ) : ℤ) : ℝ) = (m : ℝ) := by
      have he' : (m / (α : ℤ)) * (α : ℤ) + m % (α : ℤ) = m := by rw [mul_comm]; exact he
      exact_mod_cast he'
    rw [div_eq_iff hαR0, add_mul, div_mul_cancel₀ _ hαR0]; linarith
  have hfract : Int.fract ((m : ℝ) / (α : ℝ)) = ((m % (α : ℤ) : ℤ) : ℝ) / (α : ℝ) := by
    rw [hdiv, add_comm, Int.fract_add_intCast]
    refine Int.fract_eq_self.mpr ⟨?_, ?_⟩
    · refine div_nonneg ?_ (Nat.cast_nonneg α)
      exact_mod_cast Int.emod_nonneg m hαZ0
    · rw [div_lt_one (Nat.cast_pos.mpr hα)]
      exact_mod_cast Int.emod_lt_of_pos m (Int.natCast_pos.mpr hα)
  rw [bernoulliPeriod2_def, hfract, bernoulliFun_two]; push_cast; field_simp

private lemma periodic_generalizedEta_comp_smul {N : ℕ} (hN : 0 < N) (g : ℤ) (γ : SL(2, ℤ)) :
    Function.Periodic ((fun τ : ℍ ↦ generalizedEta N g (γ • τ)) ∘ UpperHalfPlane.ofComplex)
      (12 * N : ℝ) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  refine UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ ?_
  have h12N : ((12 * N : ℝ) +ᵥ τ : ℍ) = (((12 * (N : ℤ) : ℤ) : ℝ) +ᵥ τ : ℍ) := by ext; simp
  rw [h12N, generalizedEta_eq_neg_siegelFunction hN g _,
    generalizedEta_eq_neg_siegelFunction hN g (γ • τ)]
  congr 1
  let α : ℕ := Int.gcd (γ 1 0) N
  let δ' : ℕ := N / α
  have hαdvd_N : α ∣ N := Int.natCast_dvd.mp (Int.gcd_dvd_right (γ 1 0) N)
  have hαδ' : α * δ' = N := Nat.mul_div_cancel' hαdvd_N
  have hαpos : 0 < α := Nat.pos_of_dvd_of_pos hαdvd_N hN
  have hδ'pos : 0 < δ' := Nat.div_pos (Nat.le_of_dvd hN hαdvd_N) hαpos
  have hαR0 : (α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hαpos.ne'
  have hδ'C0 : (δ' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hδ'pos.ne'
  obtain ⟨γ', β, wOf, hA', hw_coe, hsmul⟩ := exists_sl2z_cusp_action_formula hN γ
  rw [hsmul, hsmul, siegelFunction_smul_eq_yangMultiplier γ',
    siegelFunction_smul_eq_yangMultiplier γ']
  congr 1
  have hw_shift : (wOf (((12 * (N : ℤ) : ℤ) : ℝ) +ᵥ τ) : ℂ) =
      (wOf τ : ℂ) + ((12 * (α : ℕ) ^ 2 : ℕ) : ℂ) := by
    rw [hw_coe, hw_coe]
    simp only [UpperHalfPlane.coe_vadd]
    have hN_eq : (N : ℂ) = (α : ℂ) * (δ' : ℂ) := by exact_mod_cast hαδ'.symm
    dsimp only [α, δ'] at hN_eq hδ'C0 ⊢
    push_cast; rw [hN_eq]; field_simp; ring
  have hshift_nat : ∀ (m : ℕ) (r : Fin 2 → ℝ) (z : ℂ),
      TauCeti.ModularForm.siegelFunction r (z + (m : ℂ)) =
        cexp (π * I / 6) ^ m *
          TauCeti.ModularForm.siegelFunction ![r 0, r 1 + (m : ℝ) * r 0] z := by
    intro m; induction m with
    | zero =>
      intro r z
      have hr : ![r 0, r 1 + ((0 : ℕ) : ℝ) * r 0] = r := by ext i; fin_cases i <;> simp
      rw [hr]; simp
    | succ m ih =>
      intro r z
      have hz : z + ((m + 1 : ℕ) : ℂ) = (z + 1) + (m : ℂ) := by push_cast; ring
      rw [hz, ih, TauCeti.ModularForm.siegelFunction_apply_add_one, pow_succ']
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hr : ![r 0, r 0 + (r 1 + (m : ℝ) * r 0)] = ![r 0, r 1 + ((m + 1 : ℕ) : ℝ) * r 0] := by
        ext i; fin_cases i
        · simp
        · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]; push_cast; ring
      rw [hr]; ring
  rw [hw_shift, hshift_nat]
  have h12pow : cexp (π * I / 6) ^ (12 * α ^ 2) = 1 := by
    rw [pow_mul, TauCeti.ModularForm.exp_pi_mul_I_div_six_pow_twelve, one_pow]
  rw [h12pow, one_mul]
  let r' : Fin 2 → ℝ := ![((g : ℝ) / N), 0] ᵥ*
    (γ' : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)
  have hr'0 : r' 0 = ((γ 0 0 * g : ℤ) : ℝ) / α := by
    have hA'R : (γ' 0 0 : ℝ) * (α : ℝ) = (N : ℝ) * (γ 0 0 : ℝ) := by exact_mod_cast hA'
    simp only [r', vecMul, dotProduct, Fin.sum_univ_two, Matrix.map_apply, Int.coe_castRingHom,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, add_zero]
    push_cast; rw [div_mul_eq_mul_div, div_eq_div_iff hN0 hαR0]; linear_combination (g : ℝ) * hA'R
  have hr'vec : ![r' 0, r' 1 + ((12 * α ^ 2 : ℕ) : ℝ) * r' 0] =
      r' + fun i ↦ (![(0 : ℤ), 12 * (α : ℤ) * (γ 0 0 * g)] i : ℝ) := by
    ext i; fin_cases i
    · simp
    · simp only [Pi.add_apply, hr'0]; push_cast; field_simp
  change TauCeti.ModularForm.siegelFunction ![r' 0, r' 1 + ((12 * α ^ 2 : ℕ) : ℝ) * r' 0]
      (wOf τ : ℂ) = TauCeti.ModularForm.siegelFunction r' (wOf τ : ℂ)
  rw [hr'vec, TauCeti.ModularForm.siegelFunction_add_intCast _ _ (wOf τ).im_pos]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_zero,
    zero_mul, zero_sub, mul_neg, neg_neg, zero_add, add_zero, hr'0]
  have hm1 : (-1 : ℂ) ^ (12 * (α : ℤ) * (γ 0 0 * g)) = 1 :=
    Even.neg_one_zpow ⟨6 * (α : ℤ) * (γ 0 0 * g), by ring⟩
  have hexp1 : cexp (π * I * (((12 * (α : ℤ) * (γ 0 0 * g) : ℤ) : ℂ) *
      ((((γ 0 0 * g : ℤ) : ℝ) / α : ℝ) : ℂ))) = 1 := by
    have harg : π * I * (((12 * (α : ℤ) * (γ 0 0 * g) : ℤ) : ℂ) *
        ((((γ 0 0 * g : ℤ) : ℝ) / α : ℝ) : ℂ)) =
        ((6 * (γ 0 0 * g) ^ 2 : ℤ) : ℂ) * (2 * π * I) := by
      have hαC0 : (α : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hαpos.ne'
      push_cast; field_simp; ring
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  rw [hm1, hexp1, mul_one, one_mul]

private lemma generalizedEta_cusp_twisting_analytic {N : ℕ} (hN : 0 < N) {g : ℤ}
    (hg : ¬ ((N : ℤ) ∣ g)) (γ : SL(2, ℤ)) :
    let α : ℕ := Int.gcd (γ 1 0) N
    let K : ℤ := 6 * ((γ 0 0 * g) % (α : ℤ)) ^ 2 -
      6 * (α : ℤ) * ((γ 0 0 * g) % (α : ℤ)) + (α : ℤ) ^ 2
    let f : ℍ → ℂ := fun τ ↦ generalizedEta N g (γ • τ)
    let F : ℍ → ℂ := fun τ ↦ Function.Periodic.qParam (12 * N : ℝ) τ ^ (-K) * f τ
    AnalyticAt ℂ (UpperHalfPlane.cuspFunction (12 * N : ℝ) F) 0 ∧
      UpperHalfPlane.cuspFunction (12 * N : ℝ) F 0 ≠ 0 ∧
      UpperHalfPlane.cuspFunction (12 * N : ℝ) f =ᶠ[𝓝[≠] 0]
        fun q : ℂ ↦ q ^ K * UpperHalfPlane.cuspFunction (12 * N : ℝ) F q := by
  intro α K f F
  have hh : (0 : ℝ) < 12 * N := by positivity
  have hαdvd_N : α ∣ N := Int.natCast_dvd.mp (Int.gcd_dvd_right (γ 1 0) N)
  have hαpos : 0 < α := Nat.pos_of_dvd_of_pos hαdvd_N hN
  obtain ⟨c₀, hc₀, _, hlim⟩ := generalizedEta_tendsto_mul_exp_neg hN hg γ
  have hF_eq : ∀ τ : ℍ, F τ = f τ *
      cexp (-(2 * π * I * (τ : ℂ) *
        (((α : ℂ) ^ 2 / (2 * N)) * bernoulliPeriod2 (((γ 0 0 * g : ℤ) : ℝ) / α)))) := by
    intro τ
    have hK_eq : (K : ℂ) = 6 * (α : ℂ) ^ 2 * bernoulliPeriod2 (((γ 0 0 * g : ℤ) : ℝ) / α) := by
      exact_mod_cast (bernoulliPeriod2_nat_mul_sq_eq hαpos (γ 0 0 * g)).symm
    simp only [F, Function.Periodic.qParam, ← exp_intCast_mul, mul_comm _ (f τ)]
    congr 2
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hB_eq : bernoulliPeriod2 (((γ 0 0 : ℝ) * (g : ℝ)) / (α : ℝ)) =
        bernoulliPeriod2 (((γ 0 0 * g : ℤ) : ℝ) / α) := by congr 1; push_cast; ring
    push_cast; rw [hK_eq, hB_eq]; field_simp; ring
  have hF_tendsto : Tendsto F atImInfty (𝓝 c₀) := hlim.congr fun τ ↦ (hF_eq τ).symm
  have hF_mdiff : MDiff F := by
    have hq_zpow : MDiff (fun τ : ℍ ↦ Function.Periodic.qParam (12 * N : ℝ) τ ^ (-K)) := by
      have heq : (fun τ : ℍ ↦ Function.Periodic.qParam (12 * N : ℝ) τ ^ (-K)) =
          fun τ : ℍ ↦ cexp ((-K : ℂ) * (2 * π * I * (τ : ℂ) / (12 * N : ℝ))) := by
        ext τ; simp [Function.Periodic.qParam, ← exp_intCast_mul, Complex.exp_neg]
      rw [heq]
      exact (by fun_prop : Differentiable ℂ (fun z : ℂ ↦
        cexp ((-K : ℂ) * (2 * π * I * z / (12 * N : ℝ))))).mdifferentiable.comp
        UpperHalfPlane.mdifferentiable_coe
    have hγ_mdiff : MDiff (fun τ : ℍ ↦ γ • τ) := by
      have hg' : 0 < (γ : GL (Fin 2) ℝ).det.val := by
        rw [Matrix.GeneralLinearGroup.val_det_apply]
        have hdet : (γ : GL (Fin 2) ℝ).val.det = 1 := by
          rw [← Matrix.GeneralLinearGroup.val_det_apply]; simp
        linarith
      exact UpperHalfPlane.mdifferentiable_smul hg'
    exact hq_zpow.mul ((mdifferentiable_generalizedEta hN g).comp hγ_mdiff)
  have hF_per : Function.Periodic (F ∘ UpperHalfPlane.ofComplex) (12 * N : ℝ) := by
    intro z
    have hq_per := TauCeti.UpperHalfPlane.periodic_qParam_comp_ofComplex (h := 12 * N) z
    have hf_per := periodic_generalizedEta_comp_smul hN g γ z
    simp only [Function.comp_apply, F, f] at hq_per hf_per ⊢; rw [hq_per, hf_per]
  have han : AnalyticAt ℂ (UpperHalfPlane.cuspFunction (12 * N : ℝ) F) 0 :=
    UpperHalfPlane.analyticAt_cuspFunction_zero hh hF_per hF_mdiff (hF_tendsto.isBigO_one ℝ)
  have hF0 : UpperHalfPlane.cuspFunction (12 * N : ℝ) F 0 = c₀ := by
    have hq0 : Tendsto (fun τ : ℍ ↦ Function.Periodic.qParam (12 * N : ℝ) τ) atImInfty (𝓝 0) :=
      UpperHalfPlane.qParam_tendsto_atImInfty hh
    have hlim1 : Tendsto (fun τ : ℍ ↦ UpperHalfPlane.cuspFunction (12 * N : ℝ) F
        (Function.Periodic.qParam (12 * N : ℝ) τ)) atImInfty
        (𝓝 (UpperHalfPlane.cuspFunction (12 * N : ℝ) F 0)) :=
      han.continuousAt.tendsto.comp hq0
    have hlim2 : Tendsto (fun τ : ℍ ↦ UpperHalfPlane.cuspFunction (12 * N : ℝ) F
        (Function.Periodic.qParam (12 * N : ℝ) τ)) atImInfty (𝓝 c₀) := by
      refine hF_tendsto.congr fun τ ↦ ?_
      have h1 := (Function.Periodic.eq_cuspFunction (f := F ∘ UpperHalfPlane.ofComplex) hh.ne'
        hF_per (τ : ℂ)).symm
      have hτ : UpperHalfPlane.ofComplex (τ : ℂ) = τ :=
        UpperHalfPlane.ofComplex_apply_of_im_pos τ.im_pos
      simp only [Function.comp_apply, hτ] at h1
      exact h1
    exact tendsto_nhds_unique hlim1 hlim2
  have hrel : UpperHalfPlane.cuspFunction (12 * N : ℝ) f =ᶠ[𝓝[≠] 0]
      fun q : ℂ ↦ q ^ K * UpperHalfPlane.cuspFunction (12 * N : ℝ) F q := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)] with q hq hqn
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hq
    rw [TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero hq,
      TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero hq,
      UpperHalfPlane.ofComplex_apply_of_im_pos
        (Function.Periodic.im_invQParam_pos_of_norm_lt_one hh (mem_ball_zero_iff.mp hqn) hq)]
    simp only [F]
    rw [Function.Periodic.qParam_right_inv hh.ne' hq, ← mul_assoc, ← zpow_add₀ hq,
      add_neg_cancel, zpow_zero, one_mul]
  exact ⟨han, hF0 ▸ hc₀, hrel⟩

/-- **Meromorphy of `generalizedEta N g (γ • τ)` at every cusp**: for `N > 0`, `¬ (N ∣ g)`, and
`γ ∈ SL₂(ℤ)`, the cusp function of `τ ↦ η_{N, g}(γ τ)` at period `12 N` is meromorphic at `0`. -/
theorem generalizedEta_meromorphicAt_cuspFunction {N : ℕ} (hN : 0 < N) {g : ℤ}
    (hg : ¬ ((N : ℤ) ∣ g)) (γ : SL(2, ℤ)) :
    MeromorphicAt (UpperHalfPlane.cuspFunction (12 * N : ℝ)
      (fun τ : ℍ ↦ generalizedEta N g (γ • τ))) 0 := by
  obtain ⟨han, _, hrel⟩ := generalizedEta_cusp_twisting_analytic hN hg γ
  exact ((analyticAt_id.meromorphicAt.zpow _).mul han.meromorphicAt).congr hrel.symm

/-- **Yang's leading `q`-order formula at arbitrary cusps**: for `N > 0`, `¬ (N ∣ g)`, and
`γ ∈ SL₂(ℤ)`, the cusp function of `τ ↦ η_{N, g}(γ τ)` at period `12 N` is meromorphic at `0`,
and its Laurent `q`-expansion order divided by `12 N` equals
`(gcd(c, N)² / (2N)) P₂(a g / gcd(c, N))`. -/
theorem generalizedEta_leading_qOrder {N : ℕ} (hN : 0 < N) {g : ℤ} (hg : ¬ ((N : ℤ) ∣ g))
    (γ : SL(2, ℤ)) :
    MeromorphicAt (UpperHalfPlane.cuspFunction (12 * N : ℝ)
      (fun τ : ℍ ↦ generalizedEta N g (γ • τ))) 0 ∧
      (((TauCeti.UpperHalfPlane.laurentQExpansion (12 * N : ℝ)
        (fun τ : ℍ ↦ generalizedEta N g (γ • τ))).orderTop.untop₀ : ℝ) / (12 * N)) =
        ((Int.gcd (γ 1 0) N : ℝ) ^ 2 / (2 * N)) *
          bernoulliPeriod2 (((γ 0 0 * g : ℤ) : ℝ) / (Int.gcd (γ 1 0) N : ℕ)) := by
  have hmero := generalizedEta_meromorphicAt_cuspFunction hN hg γ
  refine ⟨hmero, ?_⟩
  let α : ℕ := Int.gcd (γ 1 0) N
  have hαdvd_N : α ∣ N := Int.natCast_dvd.mp (Int.gcd_dvd_right (γ 1 0) N)
  have hαpos : 0 < α := Nat.pos_of_dvd_of_pos hαdvd_N hN
  let K : ℤ := 6 * ((γ 0 0 * g) % (α : ℤ)) ^ 2 -
    6 * (α : ℤ) * ((γ 0 0 * g) % (α : ℤ)) + (α : ℤ) ^ 2
  obtain ⟨han, hF0, hrel⟩ := generalizedEta_cusp_twisting_analytic hN hg γ
  have hF_ord : meromorphicOrderAt
      (UpperHalfPlane.cuspFunction (12 * N : ℝ)
        (fun τ : ℍ ↦ Function.Periodic.qParam (12 * N : ℝ) τ ^ (-K) *
          generalizedEta N g (γ • τ))) 0 = 0 := by
    rw [han.meromorphicOrderAt_eq, han.analyticOrderAt_eq_zero.mpr hF0]
    rfl
  have hpow_mero : MeromorphicAt (fun q : ℂ ↦ q ^ K) 0 := analyticAt_id.meromorphicAt.zpow K
  have hpow_ord : meromorphicOrderAt (fun q : ℂ ↦ q ^ K) 0 = (K : WithTop ℤ) := by
    rw [show (fun q : ℂ ↦ q ^ K) = (id : ℂ → ℂ) ^ K from rfl,
      meromorphicOrderAt_zpow analyticAt_id.meromorphicAt, meromorphicOrderAt_id, mul_one]
  have hpow_eq : (fun q : ℂ ↦ q ^ K * UpperHalfPlane.cuspFunction (12 * N : ℝ)
        (fun τ : ℍ ↦ Function.Periodic.qParam (12 * N : ℝ) τ ^ (-K) *
          generalizedEta N g (γ • τ)) q) =
      (fun q : ℂ ↦ q ^ K) * UpperHalfPlane.cuspFunction (12 * N : ℝ)
        (fun τ : ℍ ↦ Function.Periodic.qParam (12 * N : ℝ) τ ^ (-K) *
          generalizedEta N g (γ • τ)) := rfl
  have hord_eq : (TauCeti.UpperHalfPlane.laurentQExpansion (12 * N : ℝ)
      (fun τ : ℍ ↦ generalizedEta N g (γ • τ))).orderTop = (K : WithTop ℤ) := by
    rw [TauCeti.UpperHalfPlane.orderTop_laurentQExpansion hmero,
      meromorphicOrderAt_congr hrel, hpow_eq,
      meromorphicOrderAt_mul hpow_mero han.meromorphicAt,
      hpow_ord, hF_ord, add_zero]
  rw [hord_eq, WithTop.untop₀_coe]
  have hK_real : (K : ℝ) = 6 * (α : ℝ) ^ 2 * bernoulliPeriod2 (((γ 0 0 * g : ℤ) : ℝ) / α) :=
    (bernoulliPeriod2_nat_mul_sq_eq hαpos (γ 0 0 * g)).symm
  rw [hK_real]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp
  ring

end CuspOrder

end ModularForm
