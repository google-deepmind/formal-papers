module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Normed.Module.Bases.Unconditional

import Mathlib.Analysis.Complex.PhragmenLindelof

/-!
# Generalized Dirichlet Polynomials, Mean-Value Orthogonality, and Phragmén–Lindelöf Norm Equality

Foundations of generalized Dirichlet polynomials $\sum_{j \in J} a_j e^{-\omega_j s}$ and their
boundary restrictions $\sum_{j \in J} a_j e^{-i \omega_j t}$ in $C_b(\mathbb{R}, \mathbb{C})$
(`ℝ →ᵇ ℂ`): boundary exponential characters `expChar`, finite-dimensional and cutoff subspaces,
ergodic mean-value orthogonality and coefficient extraction, canonical `Module.Basis` and
`UnconditionalSchauderBasis` (`monomialBasisConstant`), and Phragmén–Lindelöf half-plane norm
identities with negative-frequency sharpness counterexamples.

## Main declarations

- `DirichletPolynomial.expChar`, `DirichletPolynomial.expChar_add`,
  `DirichletPolynomial.expChar_neg`, `DirichletPolynomial.norm_expChar`,
  `DirichletPolynomial.expChar_injective`.
- `DirichletPolynomial.spanSubmodule`, `DirichletPolynomial.submodule`,
  `DirichletPolynomial.natCutoffFinset`, `DirichletPolynomial.leSubmodule`,
  `DirichletPolynomial.posNatCutoffFinset`, `DirichletPolynomial.ordinarySubmodule`,
  `DirichletPolynomial.ordinaryLeSubmodule`.
- `DirichletPolynomial.tendsto_mean_expChar`, `DirichletPolynomial.tendsto_mean_mul_expChar_neg`,
  `DirichletPolynomial.norm_coeff_le_norm_sum`, `DirichletPolynomial.linearIndependent_expChar`.
- `DirichletPolynomial.basis`, `DirichletPolynomial.finrank_submodule`,
  `DirichletPolynomial.unconditionalBasis`, `DirichletPolynomial.monomialBasisConstant`,
  `DirichletPolynomial.monomialBasisConstant_le_iff`,
  `DirichletPolynomial.monomialBasisConstant_eq_iSup_unimodular`.
- `DirichletPolynomial.evalHalfPlane`,
  `DirichletPolynomial.norm_evalHalfPlane_le_norm_of_re_nonneg`,
  `DirichletPolynomial.sSup_norm_evalHalfPlane_re_pos`,
  `DirichletPolynomial.sSup_norm_evalHalfPlane_re_nonneg`,
  `DirichletPolynomial.not_bddAbove_norm_exp_of_neg`.

## References

* Andreas Defant, Daniel Galicer, Martín Mansilla, Mieczysław Mastyło, Santiago Muro,
  *Projection constants for spaces of Dirichlet polynomials*, arXiv:2302.00231 (2023) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open BoundedContinuousFunction Filter MeasureTheory Set Topology
open scoped ENNReal lp

namespace DirichletPolynomial

/-! ### 1. Boundary Exponential Characters -/

/-- Boundary exponential character $e_\xi(t) = \exp(-i \xi t)$ bundled in `ℝ →ᵇ ℂ`. -/
def expChar (ξ : ℝ) : ℝ →ᵇ ℂ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun t : ℝ ↦ Complex.exp (-((ξ : ℂ) * (t : ℂ) * Complex.I)), by fun_prop⟩ 2 fun x y ↦ by
      have hnorm : ∀ u : ℝ, ‖Complex.exp (-((ξ : ℂ) * (u : ℂ) * Complex.I))‖ = 1 := fun u ↦ by
        rw [Complex.norm_exp, show (-((ξ : ℂ) * (u : ℂ) * Complex.I)).re = 0 by simp, Real.exp_zero]
      refine (dist_le_norm_add_norm _ _).trans_eq ?_
      dsimp only [ContinuousMap.coe_mk]; rw [hnorm x, hnorm y]; norm_num

theorem expChar_def (ξ : ℝ) :
    ⇑(expChar ξ) = fun t : ℝ ↦ Complex.exp (-((ξ : ℂ) * (t : ℂ) * Complex.I)) := by
  rw [expChar]; rfl

@[simp, grind =]
theorem expChar_apply (ξ t : ℝ) :
    expChar ξ t = Complex.exp (-((ξ : ℂ) * (t : ℂ) * Complex.I)) := by rw [expChar_def]

/-- At zero frequency $\xi = 0$, `expChar 0` is the constant unit function `1`. -/
@[simp]
theorem expChar_zero : expChar 0 = 1 := by ext t; simp

/-- Addition of real frequencies multiplies boundary exponential characters. -/
theorem expChar_add (ξ₁ ξ₂ : ℝ) : expChar (ξ₁ + ξ₂) = expChar ξ₁ * expChar ξ₂ := by
  ext t; simp only [expChar_apply, mul_apply, Complex.ofReal_add, ← Complex.exp_add]; congr 1; ring

/-- Negating a real frequency conjugates the boundary exponential character. -/
theorem expChar_neg (ξ : ℝ) : expChar (-ξ) = star (expChar ξ) := by
  ext t; simp only [expChar_apply, BoundedContinuousFunction.star_apply, Complex.ofReal_neg,
    neg_mul, neg_neg, RCLike.star_def, ← Complex.exp_conj]; congr 1; simp

/-- Subtraction of real frequencies multiplies `expChar ξ₁` by `star (expChar ξ₂)`. -/
theorem expChar_sub (ξ₁ ξ₂ : ℝ) : expChar (ξ₁ - ξ₂) = expChar ξ₁ * star (expChar ξ₂) := by
  rw [sub_eq_add_neg, expChar_add, expChar_neg]

/-- Pointwise product of `expChar ξ₁` and `expChar (-ξ₂)` equals `expChar (ξ₁ - ξ₂)`. -/
theorem expChar_mul_expChar_neg (ξ₁ ξ₂ : ℝ) :
    expChar ξ₁ * expChar (-ξ₂) = expChar (ξ₁ - ξ₂) := by rw [sub_eq_add_neg, expChar_add]

theorem norm_expChar_apply (ξ t : ℝ) : ‖expChar ξ t‖ = 1 := by
  rw [expChar_apply, Complex.norm_exp, show (-((ξ : ℂ) * (t : ℂ) * Complex.I)).re = 0 by simp,
    Real.exp_zero]

/-- Every boundary exponential character has uniform norm `1` in `ℝ →ᵇ ℂ`. -/
@[simp]
theorem norm_expChar (ξ : ℝ) : ‖expChar ξ‖ = 1 := by
  refine le_antisymm
    ((BoundedContinuousFunction.norm_le zero_le_one).mpr fun t ↦ (norm_expChar_apply ξ t).le) ?_
  have h0 := (expChar ξ).norm_coe_le_norm 0; rwa [norm_expChar_apply] at h0

/-- Distinct real frequencies determine distinct boundary exponential characters in `ℝ →ᵇ ℂ`. -/
theorem expChar_injective : Function.Injective expChar := by
  intro ξ₁ ξ₂ h; by_contra hne
  have hd : ξ₁ - ξ₂ ≠ 0 := sub_ne_zero.mpr hne
  let t : ℝ := Real.pi / (ξ₁ - ξ₂)
  have ht_eq : (expChar (ξ₁ - ξ₂)) t = 1 := by
    rw [← expChar_mul_expChar_neg, mul_apply, h, ← mul_apply, expChar_mul_expChar_neg, sub_self,
      expChar_zero, FunLike.coe_one, Pi.one_apply]
  have ht_arg : -(((ξ₁ - ξ₂ : ℝ) : ℂ) * (t : ℂ) * Complex.I) = -((Real.pi : ℂ) * Complex.I) := by
    rw [← Complex.ofReal_mul, mul_div_cancel₀ Real.pi hd]
  rw [expChar_apply, ht_arg, Complex.exp_neg, Complex.exp_pi_mul_I] at ht_eq; norm_num at ht_eq

/-! ### 2. Generalized Dirichlet Polynomial Subspaces -/

section Subspaces
variable {ι : Type*}

/-- The $\mathbb{C}$-linear subspace of `ℝ →ᵇ ℂ` spanned by `{expChar (ω i) | i ∈ S}`. -/
def spanSubmodule (ω : ι → ℝ) (S : Set ι) : Submodule ℂ (ℝ →ᵇ ℂ) :=
  Submodule.span ℂ ((fun i ↦ expChar (ω i)) '' S)

theorem spanSubmodule_def (ω : ι → ℝ) (S : Set ι) :
    spanSubmodule ω S = Submodule.span ℂ ((fun i ↦ expChar (ω i)) '' S) := by rw [spanSubmodule]

theorem expChar_mem_spanSubmodule {ω : ι → ℝ} {S : Set ι} {i : ι} (hi : i ∈ S) :
    expChar (ω i) ∈ spanSubmodule ω S := by
  rw [spanSubmodule_def]; exact Submodule.subset_span ⟨i, hi, rfl⟩

theorem spanSubmodule_mono {ω : ι → ℝ} {S₁ S₂ : Set ι} (h : S₁ ⊆ S₂) :
    spanSubmodule ω S₁ ≤ spanSubmodule ω S₂ := by
  rw [spanSubmodule_def, spanSubmodule_def]; exact Submodule.span_mono (Set.image_mono h)

/-- Finite-dimensional **generalized Dirichlet polynomial subspace** $\mathcal{H}_\infty^J(\omega)$
spanned over `ℂ` by `{expChar (ω i) | i ∈ J}` for `J : Finset ι`. -/
def submodule (ω : ι → ℝ) (J : Finset ι) : Submodule ℂ (ℝ →ᵇ ℂ) :=
  Submodule.span ℂ ((fun i ↦ expChar (ω i)) '' (J : Set ι))

theorem submodule_def (ω : ι → ℝ) (J : Finset ι) :
    submodule ω J = Submodule.span ℂ ((fun i ↦ expChar (ω i)) '' (J : Set ι)) := by rw [submodule]

/-- `submodule ω J` coincides with `spanSubmodule ω (J : Set ι)`. -/
theorem submodule_eq_spanSubmodule (ω : ι → ℝ) (J : Finset ι) :
    submodule ω J = spanSubmodule ω (J : Set ι) := by rw [submodule_def, spanSubmodule_def]

theorem expChar_mem_submodule {ω : ι → ℝ} {J : Finset ι} {i : ι} (hi : i ∈ J) :
    expChar (ω i) ∈ submodule ω J := by
  rw [submodule_def]; exact Submodule.subset_span ⟨i, hi, rfl⟩

theorem sum_smul_expChar_mem_submodule (ω : ι → ℝ) (J : Finset ι) (a : ι → ℂ) :
    (∑ i ∈ J, a i • expChar (ω i)) ∈ submodule ω J :=
  Submodule.sum_mem _ fun _ hi ↦ Submodule.smul_mem _ _ (expChar_mem_submodule hi)

theorem submodule_mono {ω : ι → ℝ} {J₁ J₂ : Finset ι} (h : J₁ ⊆ J₂) :
    submodule ω J₁ ≤ submodule ω J₂ := by
  rw [submodule_def, submodule_def]; exact Submodule.span_mono (Set.image_mono h)

/-- Two frequency maps agreeing on `J` generate the exact same Dirichlet polynomial subspace. -/
theorem submodule_congr {ω₁ ω₂ : ι → ℝ} {J : Finset ι} (h : ∀ i ∈ J, ω₁ i = ω₂ i) :
    submodule ω₁ J = submodule ω₂ J := by
  rw [submodule_def, submodule_def]; congr 1; ext f; simp only [Set.mem_image, Finset.mem_coe]
  exact ⟨fun ⟨i, hi, hf⟩ ↦ ⟨i, hi, h i hi ▸ hf⟩, fun ⟨i, hi, hf⟩ ↦ ⟨i, hi, (h i hi).symm ▸ hf⟩⟩

@[simp]
theorem submodule_empty (ω : ι → ℝ) : submodule ω (∅ : Finset ι) = ⊥ := by simp [submodule_def]

theorem submodule_singleton (ω : ι → ℝ) (i : ι) :
    submodule ω ({i} : Finset ι) = Submodule.span ℂ {expChar (ω i)} := by simp [submodule_def]

/-- Membership in `submodule ω J` is equivalent to admitting an explicit finite expansion
$\sum_{i \in J} a_i e_{\omega_i}$. -/
theorem mem_submodule_iff_exists_sum {ω : ι → ℝ} {J : Finset ι} {f : ℝ →ᵇ ℂ} :
    f ∈ submodule ω J ↔ ∃ a : ι → ℂ, f = ∑ i ∈ J, a i • expChar (ω i) := by
  classical
  refine ⟨fun hf ↦ ?_, fun ⟨a, ha⟩ ↦ ha ▸ sum_smul_expChar_mem_submodule ω J a⟩
  rw [submodule_def] at hf
  induction hf using Submodule.span_induction with
  | mem _ hx =>
    rcases hx with ⟨i₀, hi₀, rfl⟩
    have hi₀' : i₀ ∈ J := hi₀
    refine ⟨fun i ↦ if i = i₀ then 1 else 0, ?_⟩
    simp_rw [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq' J i₀]; simp only [hi₀', ↓reduceIte]
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ hu hv =>
    rcases hu with ⟨au, rfl⟩; rcases hv with ⟨av, rfl⟩
    exact ⟨au + av, by simp [Pi.add_apply, add_smul, Finset.sum_add_distrib]⟩
  | smul c _ _ hu =>
    rcases hu with ⟨au, rfl⟩
    exact ⟨c • au, by simp [Pi.smul_apply, mul_smul, Finset.smul_sum]⟩

/-- Every generalized Dirichlet polynomial subspace over a `Finset` is finite-dimensional. -/
instance instFiniteDimensionalSubmodule (ω : ι → ℝ) (J : Finset ι) :
    FiniteDimensional ℂ (submodule ω J) :=
  FiniteDimensional.span_of_finite ℂ (J.finite_toSet.image fun i ↦ expChar (ω i))

/-- `submodule ω J` is nontrivial if and only if `J` is nonempty. -/
theorem nontrivial_submodule_iff {ω : ι → ℝ} {J : Finset ι} :
    Nontrivial (submodule ω J) ↔ J.Nonempty := by
  refine ⟨fun _ ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
  · by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne
    have : Subsingleton (submodule ω (∅ : Finset ι)) := by rw [submodule_empty]; infer_instance
    exact false_of_nontrivial_of_subsingleton (submodule ω (∅ : Finset ι))
  · refine ⟨⟨0, ⟨expChar (ω i), expChar_mem_submodule hi⟩, fun h ↦ ?_⟩⟩
    have h0 := congrArg (fun u : submodule ω J ↦ (u : ℝ →ᵇ ℂ) 0) h
    simp only [ZeroMemClass.coe_zero, FunLike.coe_zero, Pi.zero_apply, expChar_apply,
      Complex.ofReal_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, zero_ne_one] at h0

end Subspaces

/-- Nonnegative integer cutoff set $\{n \in \mathbb{N} : n \le x\}$, explicitly guarded to be `∅`
when `x < 0` rather than clamping `⌊x⌋₊` to `0`. -/
def natCutoffFinset (x : ℝ) : Finset ℕ := if x < 0 then ∅ else Finset.range (⌊x⌋₊ + 1)

theorem natCutoffFinset_def (x : ℝ) :
    natCutoffFinset x = if x < 0 then ∅ else Finset.range (⌊x⌋₊ + 1) := by rw [natCutoffFinset]

@[simp, grind =]
theorem mem_natCutoffFinset {n : ℕ} {x : ℝ} : n ∈ natCutoffFinset x ↔ (n : ℝ) ≤ x := by
  rw [natCutoffFinset_def]; split_ifs with hx
  · simp only [Finset.notMem_empty, false_iff, not_le]; exact hx.trans_le (Nat.cast_nonneg n)
  · push Not at hx; rw [Finset.mem_range, Nat.lt_succ_iff, Nat.le_floor_iff hx]

@[simp]
theorem natCutoffFinset_of_neg {x : ℝ} (hx : x < 0) : natCutoffFinset x = ∅ := by
  rw [natCutoffFinset_def]; simp only [hx, ↓reduceIte]

/-- For `0 ≤ x`, `natCutoffFinset x` has cardinality `⌊x⌋₊ + 1`. -/
theorem card_natCutoffFinset_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    (natCutoffFinset x).card = ⌊x⌋₊ + 1 := by
  rw [natCutoffFinset_def]; simp only [not_lt.mpr hx, ↓reduceIte, Finset.card_range]

theorem natCutoffFinset_mono {x y : ℝ} (h : x ≤ y) :
    natCutoffFinset x ⊆ natCutoffFinset y := fun _ hn ↦
  mem_natCutoffFinset.mpr ((mem_natCutoffFinset.mp hn).trans h)

/-- Cutoff subspace $\mathcal{H}_\infty^{\le x}(\omega)$ over `{n : ℕ | (n : ℝ) ≤ x}`. -/
def leSubmodule (ω : ℕ → ℝ) (x : ℝ) : Submodule ℂ (ℝ →ᵇ ℂ) := submodule ω (natCutoffFinset x)

theorem leSubmodule_def (ω : ℕ → ℝ) (x : ℝ) :
    leSubmodule ω x = submodule ω (natCutoffFinset x) := by rw [leSubmodule]

theorem leSubmodule_mono {ω : ℕ → ℝ} {x y : ℝ} (h : x ≤ y) :
    leSubmodule ω x ≤ leSubmodule ω y := by
  rw [leSubmodule_def, leSubmodule_def]; exact submodule_mono (natCutoffFinset_mono h)

/-- `leSubmodule ω x` is finite-dimensional over `ℂ`. -/
instance instFiniteDimensionalLeSubmodule (ω : ℕ → ℝ) (x : ℝ) :
    FiniteDimensional ℂ (leSubmodule ω x) := by rw [leSubmodule_def]; infer_instance

/-- Positive-integer cutoff set $\{n \in \mathbb{N} : 1 \le n \le x\}$. -/
def posNatCutoffFinset (x : ℝ) : Finset ℕ := Finset.Icc 1 ⌊x⌋₊

theorem posNatCutoffFinset_def (x : ℝ) : posNatCutoffFinset x = Finset.Icc 1 ⌊x⌋₊ := by
  rw [posNatCutoffFinset]

@[simp, grind =]
theorem mem_posNatCutoffFinset {n : ℕ} {x : ℝ} :
    n ∈ posNatCutoffFinset x ↔ 1 ≤ n ∧ (n : ℝ) ≤ x := by
  rw [posNatCutoffFinset_def, Finset.mem_Icc]
  rcases lt_or_ge x 0 with hx | hx
  · rw [Nat.floor_of_nonpos hx.le]
    refine ⟨fun ⟨_, h0⟩ ↦ False.elim (by omega), fun ⟨h1, _⟩ ↦ False.elim ?_⟩
    have h1r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
    linarith
  · rw [Nat.le_floor_iff hx]

/-- `posNatCutoffFinset x` has cardinality `⌊x⌋₊` for every real `x`. -/
theorem card_posNatCutoffFinset {x : ℝ} : (posNatCutoffFinset x).card = ⌊x⌋₊ := by
  rw [posNatCutoffFinset_def, Nat.card_Icc]; omega

theorem posNatCutoffFinset_mono {x y : ℝ} (h : x ≤ y) :
    posNatCutoffFinset x ⊆ posNatCutoffFinset y := fun _ hn ↦ by
  rw [mem_posNatCutoffFinset] at hn ⊢; exact ⟨hn.1, hn.2.trans h⟩

/-- Ordinary Dirichlet polynomial subspace $\sum_{n \in J} a_n n^{-i t}$ (`ω n = log n`). -/
def ordinarySubmodule (J : Finset ℕ) : Submodule ℂ (ℝ →ᵇ ℂ) :=
  submodule (fun n : ℕ ↦ Real.log (n : ℝ)) J

theorem ordinarySubmodule_def (J : Finset ℕ) :
    ordinarySubmodule J = submodule (fun n : ℕ ↦ Real.log (n : ℝ)) J := by rw [ordinarySubmodule]

/-- `ordinarySubmodule J` is finite-dimensional over `ℂ`. -/
instance instFiniteDimensionalOrdinarySubmodule (J : Finset ℕ) :
    FiniteDimensional ℂ (ordinarySubmodule J) := by rw [ordinarySubmodule_def]; infer_instance

/-- Cutoff subspace $\mathcal{H}_\infty^{\le x}((\log n))$ of ordinary Dirichlet polynomials
$\sum_{1 \le n \le x} a_n n^{-i t}$. -/
def ordinaryLeSubmodule (x : ℝ) : Submodule ℂ (ℝ →ᵇ ℂ) :=
  ordinarySubmodule (posNatCutoffFinset x)

theorem ordinaryLeSubmodule_def (x : ℝ) :
    ordinaryLeSubmodule x = ordinarySubmodule (posNatCutoffFinset x) := by rw [ordinaryLeSubmodule]

theorem ordinaryLeSubmodule_mono {x y : ℝ} (h : x ≤ y) :
    ordinaryLeSubmodule x ≤ ordinaryLeSubmodule y := by
  rw [ordinaryLeSubmodule_def, ordinaryLeSubmodule_def, ordinarySubmodule_def]
  exact submodule_mono (posNatCutoffFinset_mono h)

/-- `ordinaryLeSubmodule x` is finite-dimensional over `ℂ`. -/
instance instFiniteDimensionalOrdinaryLeSubmodule (x : ℝ) :
    FiniteDimensional ℂ (ordinaryLeSubmodule x) := by rw [ordinaryLeSubmodule_def]; infer_instance

/-! ### 3. Mean-Value Orthogonality, Coefficient Extraction, and Monomial Basis -/

/-- **Mean-value orthogonality of exponential characters**:
$\lim_{T \to \infty} (2T)^{-1} \int_{-T}^T e^{-i \xi t}\,dt$ equals `1` if `ξ = 0` and `0`
otherwise. -/
theorem tendsto_mean_expChar (ξ : ℝ) :
    Tendsto (fun T : ℝ ↦ ((2 * T : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T, expChar ξ t)
      atTop (𝓝 (if ξ = 0 then 1 else 0)) := by
  by_cases hξ : ξ = 0
  · subst hξ; simp only [↓reduceIte, expChar_zero, FunLike.coe_one, Pi.one_apply]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    rw [intervalIntegral.integral_const, Complex.real_smul, mul_one, sub_neg_eq_add, ← two_mul]
    exact (inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (by positivity))).symm
  · simp only [hξ, ↓reduceIte]
    let c : ℂ := -((ξ : ℂ) * Complex.I)
    have hc_norm : ‖c‖ = |ξ| := by simp [c]
    have hc_ne : c ≠ 0 := by rw [← norm_ne_zero_iff, hc_norm]; exact abs_ne_zero.mpr hξ
    have hderiv : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ Complex.exp (c * (u : ℂ)) / c)
        (expChar ξ t) t := fun t ↦ by
      have h1 : HasDerivAt (fun u : ℝ ↦ c * (u : ℂ)) (c * 1) t :=
        (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
      rw [mul_one] at h1; have h3 := h1.cexp.div_const c
      rw [mul_div_cancel_right₀ _ hc_ne] at h3
      have heq : expChar ξ t = Complex.exp (c * (t : ℂ)) := by
        rw [expChar_apply]; dsimp only [c]; ring_nf
      rwa [heq]
    have hint : ∀ T : ℝ, ∫ t in (-T)..T, expChar ξ t =
        Complex.exp (c * (T : ℂ)) / c - Complex.exp (c * ((-T : ℝ) : ℂ)) / c := fun T ↦
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
        ((expChar ξ).continuous.intervalIntegrable (-T) T)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (tendsto_inv_atTop_zero.comp (Filter.Tendsto.const_mul_atTop (abs_pos.mpr hξ) tendsto_id))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hexp_norm : ∀ u : ℝ, ‖Complex.exp (c * (u : ℂ)) / c‖ = |ξ|⁻¹ := fun u ↦ by
      have hre : (c * (u : ℂ)).re = 0 := by simp [c]
      rw [norm_div, Complex.norm_exp, hre, Real.exp_zero, hc_norm, one_div]
    have hsub_le : ‖∫ t in (-T)..T, expChar ξ t‖ ≤ 2 * |ξ|⁻¹ := by
      rw [hint T]
      refine (norm_sub_le _ _).trans_eq ?_; rw [hexp_norm T, hexp_norm (-T)]; ring
    calc ‖((2 * T : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T, expChar ξ t‖
        = (2 * T)⁻¹ * ‖∫ t in (-T)..T, expChar ξ t‖ := by
          rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      _ ≤ (2 * T)⁻¹ * (2 * |ξ|⁻¹) :=
          mul_le_mul_of_nonneg_left hsub_le (inv_nonneg.mpr (by positivity))
      _ = (|ξ| * T)⁻¹ := by
          have hTne : T ≠ 0 := hT.ne'; have hξne : |ξ| ≠ 0 := abs_ne_zero.mpr hξ; field_simp

/-- Real-scalar-multiplication form of `DirichletPolynomial.tendsto_mean_expChar`. -/
theorem tendsto_mean_smul_expChar (ξ : ℝ) :
    Tendsto (fun T : ℝ ↦ (2 * T)⁻¹ • ∫ t in (-T)..T, expChar ξ t)
      atTop (𝓝 (if ξ = 0 then 1 else 0)) :=
  (tendsto_mean_expChar ξ).congr fun _ ↦ by rw [Complex.real_smul, Complex.ofReal_inv]

section Orthogonality

variable {ι : Type*} {ω : ι → ℝ}

/-- **Bohr mean-value coefficient extraction**: for injective `ω : ι → ℝ`, `J : Finset ι`,
`a : ι → ℂ`, and `m ∈ J`, averaging $D(t) e^{i \omega_m t}$ over `[-T, T]` recovers `a m`. -/
theorem tendsto_mean_mul_expChar_neg (hω : Function.Injective ω) (J : Finset ι) (a : ι → ℂ)
    {m : ι} (hm : m ∈ J) :
    Tendsto (fun T : ℝ ↦ ((2 * T : ℝ) : ℂ)⁻¹ *
      ∫ t in (-T)..T, (∑ n ∈ J, a n • expChar (ω n)) t * expChar (-ω m) t) atTop (𝓝 (a m)) := by
  classical
  have hpoint : ∀ T : ℝ, ((2 * T : ℝ) : ℂ)⁻¹ *
        ∫ t in (-T)..T, (∑ n ∈ J, a n • expChar (ω n)) t * expChar (-ω m) t =
      ∑ n ∈ J, a n * (((2 * T : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T, expChar (ω n - ω m) t) := fun T ↦ by
    have hfun : (fun t : ℝ ↦ (∑ n ∈ J, a n • expChar (ω n)) t * expChar (-ω m) t) =
        fun t : ℝ ↦ ∑ n ∈ J, a n * expChar (ω n - ω m) t := by
      ext t; rw [FunLike.coe_sum, Finset.sum_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [smul_apply, smul_eq_mul, mul_assoc, ← mul_apply, expChar_mul_expChar_neg]
    rw [hfun, intervalIntegral.integral_finsetSum]
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm (((2 * T : ℝ) : ℂ)⁻¹),
        mul_assoc]
    · exact fun n _ ↦
        (continuous_const.mul (expChar (ω n - ω m)).continuous).intervalIntegrable (-T) T
  have hlim : ∑ n ∈ J, a n * (if ω n - ω m = 0 then (1 : ℂ) else 0) = a m := by
    have hcongr : ∀ n ∈ J, a n * (if ω n - ω m = 0 then (1 : ℂ) else 0) =
        if n = m then a n else 0 := fun n _ ↦ by
      have hinj : ω n - ω m = 0 ↔ n = m := sub_eq_zero.trans hω.eq_iff
      by_cases hnm : n = m
      · subst hnm; simp only [sub_self, ↓reduceIte, mul_one]
      · simp only [mt hinj.mp hnm, hnm, ↓reduceIte, mul_zero]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq' J m]; simp only [hm, ↓reduceIte]
  rw [← hlim]
  exact (tendsto_finsetSum J fun n _ ↦
    (tendsto_mean_expChar (ω n - ω m)).const_mul (a n)).congr fun T ↦ (hpoint T).symm

/-- **Uniform coefficient inequality**: every coefficient `a m` (`m ∈ J`) of a generalized
Dirichlet polynomial $D = \sum_{n \in J} a_n e_{\omega_n}$ with injective `ω` satisfies
`‖a m‖ ≤ ‖D‖`. -/
theorem norm_coeff_le_norm_sum (hω : Function.Injective ω) (J : Finset ι) (a : ι → ℂ)
    {m : ι} (hm : m ∈ J) : ‖a m‖ ≤ ‖∑ n ∈ J, a n • expChar (ω n)‖ := by
  set D := ∑ n ∈ J, a n • expChar (ω n)
  refine le_of_tendsto (tendsto_mean_mul_expChar_neg hω J a hm).norm ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  have hint : ‖∫ t in (-T)..T, D t * expChar (-ω m) t‖ ≤ ‖D‖ * |T - -T| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖D‖) fun t _ ↦ ?_
    rw [norm_mul, norm_expChar_apply, mul_one]; exact D.norm_coe_le_norm t
  calc ‖((2 * T : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T, D t * expChar (-ω m) t‖
      = (2 * T)⁻¹ * ‖∫ t in (-T)..T, D t * expChar (-ω m) t‖ := by
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    _ ≤ (2 * T)⁻¹ * (‖D‖ * |T - -T|) :=
        mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr (by positivity))
    _ = ‖D‖ := by
        have h2T : 2 * T ≠ 0 := by positivity
        rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity), mul_comm ‖D‖, ← mul_assoc,
          inv_mul_cancel₀ h2T, one_mul]

/-- Any injective real frequency family `ω : ι → ℝ` yields a $\mathbb{C}$-linearly independent
family of boundary exponential characters `i ↦ expChar (ω i)` in `ℝ →ᵇ ℂ`. -/
theorem linearIndependent_expChar (hω : Function.Injective ω) :
    LinearIndependent ℂ (fun i : ι ↦ expChar (ω i)) := by
  rw [linearIndependent_iff']; intro s g hsum i hi
  have hle := norm_coeff_le_norm_sum hω s g hi; rwa [hsum, norm_zero, norm_le_zero_iff] at hle

/-- Canonical monomial `Module.Basis` of `submodule ω J` indexed by `J` for injective `ω`. -/
def basis (hω : Function.Injective ω) (J : Finset ι) : Module.Basis J ℂ (submodule ω J) :=
  (Module.Basis.span (linearIndependent_expChar (hω.comp Subtype.val_injective))).map
    (LinearEquiv.ofEq _ _ <| by
      rw [submodule_def]; congr 1; ext f
      exact ⟨fun ⟨⟨x, hx⟩, hf⟩ ↦ ⟨x, hx, hf⟩, fun ⟨x, hx, hf⟩ ↦ ⟨⟨x, hx⟩, hf⟩⟩)

theorem basis_def (hω : Function.Injective ω) (J : Finset ι) (j : J) :
    basis hω J j = ⟨expChar (ω j.val), expChar_mem_submodule j.property⟩ := by
  apply Subtype.ext
  rw [basis, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply, Module.Basis.span_apply]; rfl

@[simp, grind =]
theorem coe_basis_apply (hω : Function.Injective ω) (J : Finset ι) (j : J) :
    ((basis hω J j : submodule ω J) : ℝ →ᵇ ℂ) = expChar (ω j.val) := by rw [basis_def]

/-- Coordinate representation of $\sum_{i \in J} a_i e_{\omega_i}$ in `basis hω J` is `a j.1`. -/
@[simp]
theorem basis_repr_sum (hω : Function.Injective ω) (J : Finset ι) (a : ι → ℂ) (j : J) :
    (basis hω J).repr ⟨∑ i ∈ J, a i • expChar (ω i),
      sum_smul_expChar_mem_submodule ω J a⟩ j = a j.val := by
  have hexp : (⟨∑ i ∈ J, a i • expChar (ω i), sum_smul_expChar_mem_submodule ω J a⟩ :
      submodule ω J) = ∑ k : J, a k.val • basis hω J k := by
    apply Subtype.ext
    change ∑ i ∈ J, a i • expChar (ω i) = (submodule ω J).subtype (∑ k : J, a k.val • basis hω J k)
    rw [map_sum]; simp only [Submodule.subtype_apply, SetLike.val_smul, coe_basis_apply]
    exact (Finset.sum_attach J fun i ↦ a i • expChar (ω i)).symm
  classical
  rw [hexp, map_sum, FunLike.coe_sum, Finset.sum_apply]
  simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- For injective `ω : ι → ℝ`, the complex dimension of `submodule ω J` equals `J.card`. -/
@[simp]
theorem finrank_submodule (hω : Function.Injective ω) (J : Finset ι) :
    Module.finrank ℂ (submodule ω J) = J.card := by
  rw [Module.finrank_eq_card_basis (basis hω J), Fintype.card_coe]

/-- Local-injectivity version of `finrank_submodule` when `Set.InjOn ω (J : Set ι)`. -/
theorem finrank_submodule_of_injOn {J : Finset ι} (hω : Set.InjOn ω (J : Set ι)) :
    Module.finrank ℂ (submodule ω J) = J.card := by
  have heq : submodule ω J = submodule ((J : Set ι).domRestrict ω) Finset.univ := by
    rw [submodule_def, submodule_def]; congr 1; ext f
    exact ⟨fun ⟨x, hx, hf⟩ ↦ ⟨⟨x, hx⟩, Finset.mem_univ _, hf⟩,
      fun ⟨⟨x, hx⟩, _, hf⟩ ↦ ⟨x, hx, hf⟩⟩
  rw [heq, finrank_submodule (Set.injOn_iff_injective.mp hω), Finset.card_univ]
  exact Fintype.card_coe J

end Orthogonality

/-- `n ↦ Real.log (n : ℝ)` is injective on `{n : ℕ | 1 ≤ n}` (guarding `Real.log 0 = 0`). -/
theorem injOn_log_Ici_one : Set.InjOn (fun n : ℕ ↦ Real.log (n : ℝ)) {n : ℕ | 1 ≤ n} := by
  intro m hm n hn hlog
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hm
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  exact Nat.cast_injective (Real.log_injOn_pos hm_pos hn_pos hlog)

/-- Totalization witness for `Real.log 0 = 0`: `n ↦ Real.log (n : ℝ)` is not injective on `ℕ`. -/
theorem not_injective_log_nat : ¬ Function.Injective (fun n : ℕ ↦ Real.log (n : ℝ)) := fun hinj ↦
  Nat.zero_ne_one (hinj (by simp : Real.log ((0 : ℕ) : ℝ) = Real.log ((1 : ℕ) : ℝ)))

/-- For `J : Finset ℕ` with `∀ n ∈ J, 1 ≤ n`, `ordinarySubmodule J` has dimension `J.card`. -/
theorem finrank_ordinarySubmodule {J : Finset ℕ} (hJ : ∀ n ∈ J, 1 ≤ n) :
    Module.finrank ℂ (ordinarySubmodule J) = J.card := by
  rw [ordinarySubmodule_def]
  exact finrank_submodule_of_injOn (injOn_log_Ici_one.mono fun n hn ↦ hJ n hn)

@[simp]
theorem finrank_ordinaryLeSubmodule (x : ℝ) :
    Module.finrank ℂ (ordinaryLeSubmodule x) = ⌊x⌋₊ := by
  rw [ordinaryLeSubmodule_def,
    finrank_ordinarySubmodule fun n hn ↦ (mem_posNatCutoffFinset.mp hn).1, card_posNatCutoffFinset]

section MonomialBasis
variable {ι : Type*} {ω : ι → ℝ}

/-- Continuous linear functional extracting the `j`-th monomial coordinate on `submodule ω J`. -/
def coordCLM (hω : Function.Injective ω) (J : Finset ι) (j : J) : submodule ω J →L[ℂ] ℂ :=
  LinearMap.mkContinuous ((basis hω J).coord j) 1 fun p ↦ by
    rw [one_mul, Module.Basis.coord_apply]
    have hp : (p : ℝ →ᵇ ℂ) =
        ∑ k ∈ (Finset.univ : Finset J), (basis hω J).repr p k • expChar (ω k.val) := by
      conv_lhs => rw [← (basis hω J).sum_repr p]
      change (submodule ω J).subtype (∑ k : J, (basis hω J).repr p k • basis hω J k) = _
      rw [map_sum]; simp only [Submodule.subtype_apply, SetLike.val_smul, coe_basis_apply]
    have hbound := norm_coeff_le_norm_sum (ω := fun k : J ↦ ω k.val)
      (hω.comp Subtype.val_injective) Finset.univ ((basis hω J).repr p) (Finset.mem_univ j)
    rwa [← hp] at hbound

theorem coordCLM_def (hω : Function.Injective ω) (J : Finset ι) (j : J) (p : submodule ω J) :
    coordCLM hω J j p = (basis hω J).repr p j := by rw [coordCLM]; rfl

@[simp, grind =]
theorem coordCLM_apply (hω : Function.Injective ω) (J : Finset ι) (j : J) (p : submodule ω J) :
    coordCLM hω J j p = (basis hω J).repr p j := coordCLM_def hω J j p

/-- Canonical `UnconditionalSchauderBasis` on `submodule ω J` of boundary exponential characters. -/
def unconditionalBasis (hω : Function.Injective ω) (J : Finset ι) :
    UnconditionalSchauderBasis J ℂ (submodule ω J) where
  basis j := basis hω J j
  coord j := coordCLM hω J j
  ortho j₁ j₂ := by
    classical
    simp only [coordCLM_apply, Module.Basis.repr_self, Finsupp.single_apply, Pi.single_apply]
    by_cases h : j₁ = j₂
    · subst h; simp
    · simp only [h, ↓reduceIte]
  expansion p := by
    have hsum : (∑ j : J, coordCLM hω J j p • basis hω J j) = p := by
      simp only [coordCLM_apply]; exact (basis hω J).sum_repr p
    have hhas := hasSum_fintype (L := .unconditional _)
      (fun j : J ↦ coordCLM hω J j p • basis hω J j)
    rwa [hsum] at hhas

theorem unconditionalBasis_def (hω : Function.Injective ω) (J : Finset ι) (j : J) :
    unconditionalBasis hω J j = basis hω J j := by rw [unconditionalBasis]

@[simp, grind =]
theorem coe_unconditionalBasis_apply (hω : Function.Injective ω) (J : Finset ι) (j : J) :
    ((unconditionalBasis hω J j : submodule ω J) : ℝ →ᵇ ℂ) = expChar (ω j.val) := by
  rw [unconditionalBasis_def, coe_basis_apply]

@[simp, grind =]
theorem unconditionalBasis_coord_apply (hω : Function.Injective ω) (J : Finset ι) (j : J)
    (p : submodule ω J) : (unconditionalBasis hω J).coord j p = (basis hω J).repr p j := by
  rw [unconditionalBasis]; simp [coordCLM_apply]

@[simp]
theorem coe_unconditionalBasis_multiplier_apply (hω : Function.Injective ω) (J : Finset ι)
    (c : ℓ^∞(J, ℂ)) (p : submodule ω J) :
    (((unconditionalBasis hω J).unconditional_toProjectionFamily.multiplier c p :
      submodule ω J) : ℝ →ᵇ ℂ) =
      ∑ j : J, (c j * (basis hω J).repr p j) • expChar (ω j.val) := by
  have hexp : (unconditionalBasis hω J).unconditional_toProjectionFamily.multiplier c p =
      ∑ j : J, c j • (unconditionalBasis hω J).coord j p • unconditionalBasis hω J j := by
    rw [TauCeti.ProjectionFamily.Unconditional.multiplier_apply,
      tsum_fintype (L := .unconditional _)]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [GeneralSchauderBasis.toProjectionFamily_component_apply]
  change (submodule ω J).subtype
    ((unconditionalBasis hω J).unconditional_toProjectionFamily.multiplier c p) = _
  rw [hexp, map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Submodule.subtype_apply, SetLike.val_smul, SetLike.val_smul,
    unconditionalBasis_coord_apply, coe_unconditionalBasis_apply, smul_smul]

/-- Unconditional monomial basis constant $\chi_{\mathrm{mon}}(\mathcal{H}_\infty^J(\omega))$
defined as the operator norm of the coordinate multiplier of `unconditionalBasis hω J`. -/
def monomialBasisConstant (hω : Function.Injective ω) (J : Finset ι) : ℝ :=
  ‖(unconditionalBasis hω J).unconditional_toProjectionFamily.multiplier‖

theorem monomialBasisConstant_def (hω : Function.Injective ω) (J : Finset ι) :
    monomialBasisConstant hω J =
      ‖(unconditionalBasis hω J).unconditional_toProjectionFamily.multiplier‖ := by
  rw [monomialBasisConstant]

theorem monomialBasisConstant_nonneg (hω : Function.Injective ω) (J : Finset ι) :
    0 ≤ monomialBasisConstant hω J := by rw [monomialBasisConstant_def]; exact norm_nonneg _

@[simp]
theorem monomialBasisConstant_empty (hω : Function.Injective ω) :
    monomialBasisConstant hω (∅ : Finset ι) = 0 := by
  have : Subsingleton (submodule ω (∅ : Finset ι)) := by rw [submodule_empty]; infer_instance
  rw [monomialBasisConstant_def]
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ le_rfl fun c ↦ ?_) (norm_nonneg _)
  rw [zero_mul]; refine ContinuousLinearMap.opNorm_le_bound _ le_rfl fun p ↦ ?_
  rw [Subsingleton.elim
      ((unconditionalBasis hω (∅ : Finset ι)).unconditional_toProjectionFamily.multiplier c p) 0,
    norm_zero, zero_mul]

/-- When `J` is nonempty, `1 ≤ monomialBasisConstant hω J`. -/
theorem one_le_monomialBasisConstant_of_nonempty (hω : Function.Injective ω) {J : Finset ι}
    (hJ : J.Nonempty) : 1 ≤ monomialBasisConstant hω J := by
  have : Nontrivial (submodule ω J) := nontrivial_submodule_iff.mpr hJ
  have : Nonempty J := hJ.to_subtype
  have h1 : ‖(1 : ℓ^∞(J, ℂ))‖ = 1 := norm_one
  rw [monomialBasisConstant_def]
  have hle :=
    (unconditionalBasis hω J).unconditional_toProjectionFamily.multiplier.le_opNorm (1 : ℓ^∞(J, ℂ))
  rwa [TauCeti.ProjectionFamily.Unconditional.multiplier_one, ContinuousLinearMap.norm_id,
    h1, mul_one] at hle

private lemma star_mul_self_eq_norm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  change (starRingEnd ℂ) z * z = _
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]

private lemma exists_unimodular_multiplier_norm_ge (hω : Function.Injective ω) {J : Finset ι}
    (p : submodule ω J) :
    ∃ c : ℓ^∞(J, ℂ), (∀ j : J, ‖c j‖ = 1) ∧
      ∑ j : J, ‖(basis hω J).repr p j‖ ≤
        ‖(unconditionalBasis hω J).unconditional_toProjectionFamily.multiplier c‖ * ‖p‖ := by
  let ε : J → ℂ := fun j ↦ if (basis hω J).repr p j = 0 then 1
    else star ((basis hω J).repr p j) / ((‖(basis hω J).repr p j‖ : ℝ) : ℂ)
  have hε_norm : ∀ j : J, ‖ε j‖ = 1 := fun j ↦ by
    dsimp only [ε]; split_ifs with h0
    · exact norm_one
    · rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
      exact div_self (norm_pos_iff.mpr h0).ne'
  have hε_mul : ∀ j : J, ε j * (basis hω J).repr p j =
      ((‖(basis hω J).repr p j‖ : ℝ) : ℂ) := fun j ↦ by
    dsimp only [ε]; split_ifs with h0
    · rw [h0, mul_zero, norm_zero, Complex.ofReal_zero]
    · have hne : ((‖(basis hω J).repr p j‖ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr h0).ne'
      rw [div_mul_eq_mul_div, star_mul_self_eq_norm_sq, sq, Complex.ofReal_mul,
        mul_div_cancel_right₀ _ hne]
  let c : ℓ^∞(J, ℂ) := ⟨ε, memℓp_infty ⟨1, by rintro _ ⟨j, rfl⟩; exact (hε_norm j).le⟩⟩
  refine ⟨c, hε_norm, ?_⟩
  set q := (unconditionalBasis hω J).unconditional_toProjectionFamily.multiplier c p
  have hq0 : (q : ℝ →ᵇ ℂ) 0 = ((∑ j : J, ‖(basis hω J).repr p j‖ : ℝ) : ℂ) := by
    rw [coe_unconditionalBasis_multiplier_apply, FunLike.coe_sum, Finset.sum_apply,
      Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_apply, expChar_apply, Complex.ofReal_zero, mul_zero, zero_mul, neg_zero,
      Complex.exp_zero, smul_eq_mul, mul_one]; exact hε_mul j
  calc ∑ j : J, ‖(basis hω J).repr p j‖
      = ‖(q : ℝ →ᵇ ℂ) 0‖ := by
        rw [hq0, Complex.norm_real,
          Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
    _ ≤ ‖q‖ := (q : ℝ →ᵇ ℂ).norm_coe_le_norm 0
    _ ≤ ‖(unconditionalBasis hω J).unconditional_toProjectionFamily.multiplier c‖ * ‖p‖ :=
        ((unconditionalBasis hω J).unconditional_toProjectionFamily.multiplier c).le_opNorm p

/-- The $\ell^1$-sum of monomial coordinates of `p` is bounded by
`monomialBasisConstant hω J * ‖p‖`. -/
theorem sum_norm_coord_le_monomialBasisConstant_mul_norm (hω : Function.Injective ω)
    {J : Finset ι} (p : submodule ω J) :
    ∑ j : J, ‖(basis hω J).repr p j‖ ≤ monomialBasisConstant hω J * ‖p‖ := by
  obtain ⟨c, hc_uni, hc_ge⟩ := exists_unimodular_multiplier_norm_ge hω p
  have hc_norm : ‖c‖ ≤ 1 := lp.norm_le_of_forall_le zero_le_one fun j ↦ (hc_uni j).le
  rw [monomialBasisConstant_def]
  have h1 := (unconditionalBasis hω J).unconditional_toProjectionFamily.multiplier.le_opNorm c
  have h2 := h1.trans (mul_le_of_le_one_right (norm_nonneg _) hc_norm)
  exact hc_ge.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg p))

/-- Coefficient-sum Sidon-type bound:
$\sum_{j \in J} \|a_j\| \le \chi_{\mathrm{mon}}(\mathcal{H}_\infty^J(\omega)) \,
\|\sum_{j \in J} a_j e_{\omega_j}\|$. -/
theorem sum_norm_le_monomialBasisConstant_mul_norm (hω : Function.Injective ω) (J : Finset ι)
    (a : ι → ℂ) : ∑ j ∈ J, ‖a j‖ ≤ monomialBasisConstant hω J * ‖∑ j ∈ J, a j • expChar (ω j)‖ := by
  let p : submodule ω J := ⟨∑ j ∈ J, a j • expChar (ω j), sum_smul_expChar_mem_submodule ω J a⟩
  have hsum : ∑ j ∈ J, ‖a j‖ = ∑ j : J, ‖(basis hω J).repr p j‖ := by
    simp only [p, basis_repr_sum]; exact (Finset.sum_attach J fun j ↦ ‖a j‖).symm
  rw [hsum]; exact sum_norm_coord_le_monomialBasisConstant_mul_norm hω p

/-- `monomialBasisConstant hω J ≤ C` (`0 ≤ C`) if and only if every $\omega$-Dirichlet polynomial
supported on `J` satisfies $\sum_{j \in J} \|a_j\| \le C \|\sum_{j \in J} a_j e_{\omega_j}\|$. -/
theorem monomialBasisConstant_le_iff (hω : Function.Injective ω) {J : Finset ι} {C : ℝ}
    (hC : 0 ≤ C) : monomialBasisConstant hω J ≤ C ↔
      ∀ a : ι → ℂ, ∑ j ∈ J, ‖a j‖ ≤ C * ‖∑ j ∈ J, a j • expChar (ω j)‖ := by
  refine ⟨fun hle a ↦ (sum_norm_le_monomialBasisConstant_mul_norm hω J a).trans
    (mul_le_mul_of_nonneg_right hle (norm_nonneg _)), fun hbound ↦ ?_⟩
  rw [monomialBasisConstant_def]
  refine (unconditionalBasis hω J).unconditional_toProjectionFamily.multiplier.opNorm_le_bound hC
    fun c ↦
    ((unconditionalBasis hω J).unconditional_toProjectionFamily.multiplier c).opNorm_le_bound
      (mul_nonneg hC (norm_nonneg c)) fun p ↦ ?_
  change ‖(((unconditionalBasis hω J).unconditional_toProjectionFamily.multiplier c p :
    submodule ω J) : ℝ →ᵇ ℂ)‖ ≤ _
  rw [coe_unconditionalBasis_multiplier_apply]
  have hp_coord : ∑ j : J, ‖(basis hω J).repr p j‖ ≤ C * ‖p‖ := by
    classical
    let a : ι → ℂ := fun i ↦ if hi : i ∈ J then (basis hω J).repr p ⟨i, hi⟩ else 0
    have hp_eq : ∑ i ∈ J, a i • expChar (ω i) = (p : ℝ →ᵇ ℂ) := by
      conv_rhs => rw [← (basis hω J).sum_repr p]
      change _ = (submodule ω J).subtype (∑ j : J, (basis hω J).repr p j • basis hω J j)
      rw [map_sum, ← Finset.sum_attach J fun i ↦ a i • expChar (ω i)]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [a, j.property, ↓reduceDIte, Submodule.subtype_apply, SetLike.val_smul,
          coe_basis_apply]
    have ha_sum : ∑ j : J, ‖(basis hω J).repr p j‖ = ∑ i ∈ J, ‖a i‖ := by
      rw [← Finset.sum_attach J fun i ↦ ‖a i‖]
      exact Finset.sum_congr rfl fun j _ ↦ by simp only [a, j.property, ↓reduceDIte]
    rw [ha_sum]; have hba := hbound a; rwa [hp_eq, Submodule.norm_coe] at hba
  calc ‖∑ j : J, (c j * (basis hω J).repr p j) • expChar (ω j.val)‖
      ≤ ∑ j : J, ‖(c j * (basis hω J).repr p j) • expChar (ω j.val)‖ := norm_sum_le _ _
    _ ≤ ∑ j : J, ‖c‖ * ‖(basis hω J).repr p j‖ := Finset.sum_le_sum fun j _ ↦ by
        rw [norm_smul, norm_mul, norm_expChar, mul_one]
        exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm ENNReal.top_ne_zero c j)
          (norm_nonneg _)
    _ = ‖c‖ * ∑ j : J, ‖(basis hω J).repr p j‖ := (Finset.mul_sum _ _ _).symm
    _ ≤ ‖c‖ * (C * ‖p‖) := mul_le_mul_of_nonneg_left hp_coord (norm_nonneg c)
    _ = C * ‖c‖ * ‖p‖ := by ring

/-- **Unimodular-multiplier characterization**: `monomialBasisConstant hω J` equals the supremum of
coordinate multiplier operator norms over unimodular phase families `∀ j : J, ‖c j‖ = 1`. -/
theorem monomialBasisConstant_eq_iSup_unimodular (hω : Function.Injective ω) (J : Finset ι) :
    monomialBasisConstant hω J =
      ⨆ c : {c : ℓ^∞(J, ℂ) // ∀ j : J, ‖c j‖ = 1},
        ‖(unconditionalBasis hω J).unconditional_toProjectionFamily.multiplier c.val‖ := by
  have h1_uni : ∀ j : J, ‖(1 : ℓ^∞(J, ℂ)) j‖ = 1 := fun j ↦ by
    rw [FunLike.coe_one, Pi.one_apply, norm_one]
  have : Nonempty {c : ℓ^∞(J, ℂ) // ∀ j : J, ‖c j‖ = 1} := ⟨⟨1, h1_uni⟩⟩
  have hbound : ∀ c : {c : ℓ^∞(J, ℂ) // ∀ j : J, ‖c j‖ = 1},
      ‖(unconditionalBasis hω J).unconditional_toProjectionFamily.multiplier c.val‖ ≤
        monomialBasisConstant hω J := fun c ↦ by
    have hc1 : ‖c.val‖ ≤ 1 := lp.norm_le_of_forall_le zero_le_one fun j ↦ (c.property j).le
    rw [monomialBasisConstant_def]
    exact ((unconditionalBasis hω J).unconditional_toProjectionFamily.multiplier.le_opNorm
      c.val).trans (mul_le_of_le_one_right (norm_nonneg _) hc1)
  have hbdd : BddAbove (Set.range fun c : {c : ℓ^∞(J, ℂ) // ∀ j : J, ‖c j‖ = 1} ↦
      ‖(unconditionalBasis hω J).unconditional_toProjectionFamily.multiplier c.val‖) :=
    ⟨monomialBasisConstant hω J, by rintro _ ⟨c, rfl⟩; exact hbound c⟩
  refine le_antisymm ?_ (ciSup_le hbound)
  have h0_le : 0 ≤ ⨆ c : {c : ℓ^∞(J, ℂ) // ∀ j : J, ‖c j‖ = 1},
      ‖(unconditionalBasis hω J).unconditional_toProjectionFamily.multiplier c.val‖ :=
    le_ciSup_of_le hbdd ⟨1, h1_uni⟩ (norm_nonneg _)
  rw [monomialBasisConstant_le_iff hω h0_le]; intro a
  let p : submodule ω J := ⟨∑ j ∈ J, a j • expChar (ω j), sum_smul_expChar_mem_submodule ω J a⟩
  obtain ⟨c, hc_uni, hc_ge⟩ := exists_unimodular_multiplier_norm_ge hω p
  have hsum : ∑ j ∈ J, ‖a j‖ = ∑ j : J, ‖(basis hω J).repr p j‖ := by
    simp only [p, basis_repr_sum]; exact (Finset.sum_attach J fun j ↦ ‖a j‖).symm
  rw [hsum]
  exact hc_ge.trans (mul_le_mul_of_nonneg_right (le_ciSup hbdd ⟨c, hc_uni⟩) (norm_nonneg p))

end MonomialBasis

/-! ### 4. Holomorphic Extension & Phragmén–Lindelöf Norm Equality -/

section HalfPlane
variable {ι : Type*}

/-- Entire holomorphic evaluation $D(s) = \sum_{j \in J} a_j \exp(-\omega_j s)$ on `ℂ`. -/
def evalHalfPlane (ω : ι → ℝ) (J : Finset ι) (a : ι → ℂ) (s : ℂ) : ℂ :=
  ∑ j ∈ J, a j * Complex.exp (-((ω j : ℂ) * s))

theorem evalHalfPlane_def (ω : ι → ℝ) (J : Finset ι) (a : ι → ℂ) :
    evalHalfPlane ω J a = fun s : ℂ ↦ ∑ j ∈ J, a j * Complex.exp (-((ω j : ℂ) * s)) := by
  funext s; rw [evalHalfPlane]

@[simp, grind =]
theorem evalHalfPlane_apply (ω : ι → ℝ) (J : Finset ι) (a : ι → ℂ) (s : ℂ) :
    evalHalfPlane ω J a s = ∑ j ∈ J, a j * Complex.exp (-((ω j : ℂ) * s)) := by rw [evalHalfPlane]

/-- Every generalized Dirichlet polynomial `evalHalfPlane ω J a` is entire (`Differentiable ℂ`). -/
theorem differentiable_evalHalfPlane (ω : ι → ℝ) (J : Finset ι) (a : ι → ℂ) :
    Differentiable ℂ (evalHalfPlane ω J a) := by rw [evalHalfPlane_def]; fun_prop

/-- Along the imaginary axis `s = t * I`, `evalHalfPlane ω J a` agrees with
`∑ j ∈ J, a j • expChar (ω j)`. -/
@[simp 1100]
theorem evalHalfPlane_mul_I (ω : ι → ℝ) (J : Finset ι) (a : ι → ℂ) (t : ℝ) :
    evalHalfPlane ω J a ((t : ℂ) * Complex.I) = (∑ j ∈ J, a j • expChar (ω j)) t := by
  rw [evalHalfPlane_apply, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [smul_apply, expChar_apply, smul_eq_mul, mul_assoc]

/-- For `∀ j ∈ J, 0 ≤ ω j`, `‖evalHalfPlane ω J a s‖ ≤ ∑ j ∈ J, ‖a j‖` when `0 ≤ s.re`. -/
theorem norm_evalHalfPlane_le_sum_of_re_nonneg {ω : ι → ℝ} {J : Finset ι}
    (hω_nn : ∀ j ∈ J, 0 ≤ ω j) (a : ι → ℂ) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖evalHalfPlane ω J a s‖ ≤ ∑ j ∈ J, ‖a j‖ := by
  rw [evalHalfPlane_apply]; refine (norm_sum_le J _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
  have hre : (-((ω j : ℂ) * s)).re ≤ 0 := by
    simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, neg_nonpos]; exact mul_nonneg (hω_nn j hj) hs
  rw [norm_mul, Complex.norm_exp]
  exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr hre)

/-- **Phragmén–Lindelöf pointwise bound on `{s : ℂ | 0 ≤ s.re}`**: when `∀ j ∈ J, 0 ≤ ω j`,
`‖evalHalfPlane ω J a s‖ ≤ ‖∑ j ∈ J, a j • expChar (ω j)‖` for every `s : ℂ` with `0 ≤ s.re`. -/
theorem norm_evalHalfPlane_le_norm_of_re_nonneg {ω : ι → ℝ} {J : Finset ι}
    (hω_nn : ∀ j ∈ J, 0 ≤ ω j) (a : ι → ℂ) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖evalHalfPlane ω J a s‖ ≤ ‖∑ j ∈ J, a j • expChar (ω j)‖ := by
  refine PhragmenLindelof.right_half_plane_of_bounded_on_real
    (differentiable_evalHalfPlane ω J a).diffContOnCl ?_ ?_ (fun t ↦ ?_) hs
  · refine ⟨0, zero_lt_two, 0, Asymptotics.IsBigO.of_bound (∑ j ∈ J, ‖a j‖) ?_⟩
    filter_upwards [eventually_inf_principal.mpr (Eventually.of_forall fun z (hz : 0 < z.re) ↦ hz)]
      with z hz
    simp only [Real.rpow_zero, mul_one, Real.exp_zero, Real.norm_eq_abs, abs_one, mul_one]
    exact norm_evalHalfPlane_le_sum_of_re_nonneg hω_nn a hz.le
  · refine ⟨∑ j ∈ J, ‖a j‖, eventually_map.mpr ?_⟩
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact norm_evalHalfPlane_le_sum_of_re_nonneg hω_nn a (by simpa using hx)
  · rw [evalHalfPlane_mul_I]; exact (∑ j ∈ J, a j • expChar (ω j)).norm_coe_le_norm t

/-- For `∀ j ∈ J, 0 ≤ ω j`, `‖evalHalfPlane ω J a ·‖` is bounded above on `{s : ℂ | 0 ≤ s.re}`. -/
theorem bddAbove_norm_evalHalfPlane_re_nonneg {ω : ι → ℝ} {J : Finset ι}
    (hω_nn : ∀ j ∈ J, 0 ≤ ω j) (a : ι → ℂ) :
    BddAbove ((fun s : ℂ ↦ ‖evalHalfPlane ω J a s‖) '' {s : ℂ | 0 ≤ s.re}) :=
  ⟨‖∑ j ∈ J, a j • expChar (ω j)‖, by
    rintro _ ⟨s, hs, rfl⟩; exact norm_evalHalfPlane_le_norm_of_re_nonneg hω_nn a hs⟩

/-- For `∀ j ∈ J, 0 ≤ ω j`, `‖evalHalfPlane ω J a ·‖` is bounded above on `{s : ℂ | 0 < s.re}`. -/
theorem bddAbove_norm_evalHalfPlane_re_pos {ω : ι → ℝ} {J : Finset ι}
    (hω_nn : ∀ j ∈ J, 0 ≤ ω j) (a : ι → ℂ) :
    BddAbove ((fun s : ℂ ↦ ‖evalHalfPlane ω J a s‖) '' {s : ℂ | 0 < s.re}) :=
  (bddAbove_norm_evalHalfPlane_re_nonneg hω_nn a).mono
    (Set.image_mono fun s hs ↦ show 0 ≤ s.re from le_of_lt hs)

/-- **Phragmén–Lindelöf closed half-plane norm identity**: for `∀ j ∈ J, 0 ≤ ω j`,
$\sup_{\mathrm{Re}\,s \ge 0} |D(s)| = \|D|_{i\mathbb{R}}\|_\infty$. -/
theorem sSup_norm_evalHalfPlane_re_nonneg {ω : ι → ℝ} {J : Finset ι}
    (hω_nn : ∀ j ∈ J, 0 ≤ ω j) (a : ι → ℂ) :
    sSup ((fun s : ℂ ↦ ‖evalHalfPlane ω J a s‖) '' {s : ℂ | 0 ≤ s.re}) =
      ‖∑ j ∈ J, a j • expChar (ω j)‖ := by
  have hbdd := bddAbove_norm_evalHalfPlane_re_nonneg hω_nn a
  have h0_mem : (0 : ℂ) ∈ {s : ℂ | 0 ≤ s.re} := by simp
  refine le_antisymm (csSup_le ⟨‖evalHalfPlane ω J a 0‖, ⟨0, h0_mem, rfl⟩⟩ ?_) ?_
  · rintro _ ⟨s, hs, rfl⟩; exact norm_evalHalfPlane_le_norm_of_re_nonneg hω_nn a hs
  · have hM_nn := (norm_nonneg _).trans (le_csSup hbdd ⟨0, h0_mem, rfl⟩)
    refine (BoundedContinuousFunction.norm_le hM_nn).mpr fun t ↦ ?_
    rw [← evalHalfPlane_mul_I]; exact le_csSup hbdd ⟨(t : ℂ) * Complex.I, by simp, rfl⟩

/-- **Phragmén–Lindelöf open half-plane norm identity**: for `∀ j ∈ J, 0 ≤ ω j`,
$\sup_{\mathrm{Re}\,s > 0} |D(s)| = \|D|_{i\mathbb{R}}\|_\infty$. -/
theorem sSup_norm_evalHalfPlane_re_pos {ω : ι → ℝ} {J : Finset ι}
    (hω_nn : ∀ j ∈ J, 0 ≤ ω j) (a : ι → ℂ) :
    sSup ((fun s : ℂ ↦ ‖evalHalfPlane ω J a s‖) '' {s : ℂ | 0 < s.re}) =
      ‖∑ j ∈ J, a j • expChar (ω j)‖ := by
  have hbdd := bddAbove_norm_evalHalfPlane_re_pos hω_nn a
  have h1_mem : (1 : ℂ) ∈ {s : ℂ | 0 < s.re} := by simp
  refine le_antisymm (csSup_le ⟨‖evalHalfPlane ω J a 1‖, ⟨1, h1_mem, rfl⟩⟩ ?_) ?_
  · rintro _ ⟨s, hs, rfl⟩; exact norm_evalHalfPlane_le_norm_of_re_nonneg hω_nn a (le_of_lt hs)
  · have hM_nn := (norm_nonneg _).trans (le_csSup hbdd ⟨1, h1_mem, rfl⟩)
    refine (BoundedContinuousFunction.norm_le hM_nn).mpr fun t ↦ ?_
    rw [← evalHalfPlane_mul_I]
    have htend_arg : Tendsto (fun σ : ℝ ↦ (σ : ℂ) + (t : ℂ) * Complex.I)
        (𝓝[>] (0 : ℝ)) (𝓝 ((t : ℂ) * Complex.I)) := by
      have h0 : Tendsto (fun σ : ℝ ↦ (σ : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) :=
        (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).mono_left nhdsWithin_le_nhds
      simpa only [zero_add] using h0.add tendsto_const_nhds
    refine le_of_tendsto (((differentiable_evalHalfPlane ω J a).continuous.norm.tendsto _).comp
      htend_arg) ?_
    filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
    exact le_csSup hbdd ⟨(σ : ℂ) + (t : ℂ) * Complex.I, by simpa using hσ, rfl⟩

end HalfPlane

/-- **Sharpness of frequency nonnegativity (growth along positive reals)**: for `ξ < 0`,
`‖Complex.exp (-((ξ : ℂ) * (σ : ℂ)))‖ → ∞` as `σ → ∞`. -/
theorem tendsto_norm_exp_of_neg {ξ : ℝ} (hξ : ξ < 0) :
    Tendsto (fun σ : ℝ ↦ ‖Complex.exp (-((ξ : ℂ) * (σ : ℂ)))‖) atTop atTop := by
  have heq : (fun σ : ℝ ↦ ‖Complex.exp (-((ξ : ℂ) * (σ : ℂ)))‖) =
      fun σ : ℝ ↦ Real.exp (-ξ * σ) := by ext σ; rw [Complex.norm_exp]; congr 1; simp
  rw [heq]
  exact Real.tendsto_exp_atTop.comp (Filter.Tendsto.const_mul_atTop (neg_pos.mpr hξ) tendsto_id)

/-- **Sharpness of frequency nonnegativity (unboundedness on `{s : ℂ | 0 < s.re}`)**: if `ξ < 0`,
`s ↦ ‖Complex.exp (-((ξ : ℂ) * s))‖` is not bounded above on `{s : ℂ | 0 < s.re}`. -/
theorem not_bddAbove_norm_exp_of_neg {ξ : ℝ} (hξ : ξ < 0) :
    ¬ BddAbove ((fun s : ℂ ↦ ‖Complex.exp (-((ξ : ℂ) * s))‖) '' {s : ℂ | 0 < s.re}) := by
  rintro ⟨B, hB⟩
  obtain ⟨σ, hσ_pos, hσ_gt⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((tendsto_norm_exp_of_neg hξ).eventually_gt_atTop B)).exists
  linarith [hB ⟨(σ : ℂ), by simpa using hσ_pos, rfl⟩]

/-- Singleton `evalHalfPlane` witness of negative-frequency unboundedness: for `ξ < 0`,
`evalHalfPlane (fun _ : ℕ ↦ ξ) {0} 1` has unit norm on `iℝ` while failing `BddAbove` on
`{s : ℂ | 0 < s.re}`. -/
theorem not_bddAbove_norm_evalHalfPlane_singleton_of_neg {ξ : ℝ} (hξ : ξ < 0) :
    ‖∑ j ∈ ({0} : Finset ℕ), (1 : ℕ → ℂ) j • expChar ((fun _ : ℕ ↦ ξ) j)‖ = 1 ∧
      ¬ BddAbove ((fun s : ℂ ↦ ‖evalHalfPlane (fun _ : ℕ ↦ ξ) {0} 1 s‖) '' {s : ℂ | 0 < s.re}) := by
  refine ⟨by simp, ?_⟩
  have heq : (fun s : ℂ ↦ ‖evalHalfPlane (fun _ : ℕ ↦ ξ) {0} 1 s‖) =
      fun s : ℂ ↦ ‖Complex.exp (-((ξ : ℂ) * s))‖ := by ext s; simp [evalHalfPlane_apply]
  rw [heq]; exact not_bddAbove_norm_exp_of_neg hξ

end DirichletPolynomial
