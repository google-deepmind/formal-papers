module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import PaperLib.Probability.ProbabilityMassFunction.Basic

import TauCeti.MeasureTheory.Measure.TotalVariation.Countable

/-!
# Finitely Supported Probability Measures, Markov Extensions, and Symmetric Differences

This module develops finitely supported signed mass, the $\ell^1$-norm, and finitely supported
probability measures on $X \to_0 \mathbb{R}$, establishes canonical equivalences with Mathlib's
standard simplex `Convexity.StdSimplex ℝ X` and finitely supported discrete probability mass
functions `{p : PMF X // p.support.Finite}`, bridges `Finsupp.IsProbMeasure` directly to
`ProbabilityTheory.IsProbDist` on finite types (sharing `PMF.toProbDist` and `StdSimplex`/`PMF`
conversion lemmas with `PaperLib.Probability.ProbabilityMassFunction.Basic`), identifies the
$\ell^1$-distance with countable total variation distance `MeasureTheory.tvDist` (`TauCeti`),
proves $\ell^1$-contractivity of Markov linear extensions via `Finsupp.linearCombination`, and
establishes the pointwise symmetric difference and lattice-meet $\ell^1$-identities.

## Main declarations

- `Finsupp.mass`, `Finsupp.massLinear`, `Finsupp.l1Norm`, `Finsupp.IsProbMeasure`: total signed
  mass, its $\mathbb{R}$-linear bundling, the $\ell^1$-norm, and finitely supported probability
  measures on $X \to_0 \mathbb{R}$.
- `Finsupp.IsProbMeasure.toStdSimplex`, `Convexity.StdSimplex.isProbMeasure_weights`,
  `Finsupp.probMeasureEquivStdSimplex`: canonical equivalence between
  `{η : X →₀ ℝ // η.IsProbMeasure}` and `Convexity.StdSimplex ℝ X`.
- `Finsupp.IsProbMeasure.toPMF`, `PMF.toFinsupp`, `Finsupp.probMeasureEquivPMFFiniteSupport`,
  `Convexity.StdSimplex.equivPMFFiniteSupport`: canonical equivalences with finitely supported
  discrete probability mass functions `{p : PMF X // p.support.Finite}`.
- `Finsupp.isProbMeasure_iff_isProbDist`, `Finsupp.probMeasureEquivProbDist`,
  `Finsupp.IsProbMeasure.toStdSimplex_eq_isProbDist_toStdSimplex`,
  `Finsupp.IsProbMeasure.toPMF_eq_isProbDist_toPMF`: finite-type bridge between
  `Finsupp.IsProbMeasure` and `ProbabilityTheory.IsProbDist`.
- `Finsupp.IsProbMeasure.tvDist_toMeasure_toPMF`: on a countable measurable space with measurable
  singletons, `MeasureTheory.tvDist` between associated measures equals `(η₁ - η₂).l1Norm`.
- `Finsupp.IsProbMeasure.linearCombination`, `Finsupp.l1Norm_linearCombination_le`,
  `Finsupp.l1Norm_linearCombination_sub_le`: preservation of finitely supported probability
  measures and $\ell^1$-contraction for Markov linear extensions.
- `Finsupp.symmDiff`, `Finsupp.IsProbMeasure.l1Norm_sub_eq_two_sub_two_mul_inf`,
  `Finsupp.IsProbMeasure.tfae_l1Norm_symmDiff_eq_two`: pointwise symmetric difference and
  characterizations of $\|\eta_1 \Delta \eta_2\|_1 = 2$ via disjoint supports.

## References

* David I. Spivak, *Kleisli Database Instances*, arXiv:1209.1011 (2012) (source licensed under
  CC BY 3.0).
-/

public section

namespace Finsupp

variable {X Y Z : Type*}

/-- The total signed mass $\sum_{x \in \mathrm{supp}(\eta)} \eta(x)$ of a finitely supported
real-valued function $\eta : X \to_0 \mathbb{R}$. -/
@[expose] noncomputable def mass (η : X →₀ ℝ) : ℝ := η.sum (fun _ a ↦ a)

/-- Unfolding formula for `Finsupp.mass`. -/
lemma mass_def : (mass : (X →₀ ℝ) → ℝ) = fun η ↦ η.sum (fun _ a ↦ a) := rfl

/-- Evaluation of `Finsupp.mass` as a support sum. -/
@[grind =]
lemma mass_apply (η : X →₀ ℝ) : η.mass = η.sum (fun _ a ↦ a) := rfl

/-- The total signed mass bundled as an $\mathbb{R}$-linear functional on $X \to_0 \mathbb{R}$ via
`Finsupp.linearCombination`. -/
@[expose] noncomputable def massLinear : (X →₀ ℝ) →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ (fun _ : X ↦ (1 : ℝ))

/-- Unfolding formula for `Finsupp.massLinear`. -/
lemma massLinear_def :
    (massLinear : (X →₀ ℝ) →ₗ[ℝ] ℝ) = Finsupp.linearCombination ℝ (fun _ : X ↦ (1 : ℝ)) := rfl

/-- Evaluating the linear functional `Finsupp.massLinear` at $\eta$ yields `Finsupp.mass` at
$\eta$. -/
@[simp, grind =]
lemma massLinear_apply (η : X →₀ ℝ) : massLinear η = η.mass := by
  simp [massLinear_def, Finsupp.linearCombination_apply, mass_apply]

/-- The $\ell^1$-norm $\|\eta\|_1 = \sum_{x \in \mathrm{supp}(\eta)} |\eta(x)|$ of a finitely
supported real-valued function $\eta : X \to_0 \mathbb{R}$. -/
@[expose] noncomputable def l1Norm (η : X →₀ ℝ) : ℝ := η.sum (fun _ a ↦ |a|)

/-- Unfolding formula for `Finsupp.l1Norm`. -/
lemma l1Norm_def : (l1Norm : (X →₀ ℝ) → ℝ) = fun η ↦ η.sum (fun _ a ↦ |a|) := rfl

/-- Evaluation of `Finsupp.l1Norm` as a support sum of absolute values. -/
@[grind =]
lemma l1Norm_apply (η : X →₀ ℝ) : η.l1Norm = η.sum (fun _ a ↦ |a|) := rfl

/-- The zero finitely supported function has total signed mass $0$. -/
@[simp]
theorem mass_zero : (0 : X →₀ ℝ).mass = 0 := by simp [mass_apply]

/-- The zero finitely supported function has $\ell^1$-norm $0$. -/
@[simp]
theorem l1Norm_zero : (0 : X →₀ ℝ).l1Norm = 0 := by simp [l1Norm_apply]

/-- Additivity of the total signed mass functional on finitely supported functions. -/
@[simp]
theorem mass_add (η₁ η₂ : X →₀ ℝ) : (η₁ + η₂).mass = η₁.mass + η₂.mass := by
  simp only [← massLinear_apply, map_add]

/-- Real scalar homogeneity of the total signed mass functional on finitely supported functions. -/
@[simp]
theorem mass_smul (c : ℝ) (η : X →₀ ℝ) : (c • η).mass = c * η.mass := by
  simp only [← massLinear_apply, map_smul, smul_eq_mul]

/-- Negating a finitely supported function negates its total signed mass. -/
@[simp]
theorem mass_neg (η : X →₀ ℝ) : (-η).mass = -η.mass := by
  simp only [← massLinear_apply, map_neg]

/-- Compatibility of the total signed mass functional with subtraction. -/
@[simp]
theorem mass_sub (η₁ η₂ : X →₀ ℝ) : (η₁ - η₂).mass = η₁.mass - η₂.mass := by
  simp only [← massLinear_apply, map_sub]

/-- Total signed mass commutes with finite sums of finitely supported functions. -/
@[simp]
theorem mass_sum (s : Finset Z) (g : Z → (X →₀ ℝ)) :
    (∑ z ∈ s, g z).mass = ∑ z ∈ s, (g z).mass := by
  simp only [← massLinear_apply, map_sum]

/-- Nonnegativity of the $\ell^1$-norm $\|\eta\|_1 \ge 0$ for every $\eta : X \to_0 \mathbb{R}$. -/
theorem l1Norm_nonneg (η : X →₀ ℝ) : 0 ≤ η.l1Norm :=
  Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _)

/-- Invariance of the $\ell^1$-norm under negation: $\|-\eta\|_1 = \|\eta\|_1$. -/
@[simp]
theorem l1Norm_neg (η : X →₀ ℝ) : (-η).l1Norm = η.l1Norm := by
  simp only [l1Norm_apply, Finsupp.sum, Finsupp.support_neg, FunLike.coe_neg, Pi.neg_apply,
    abs_neg]

/-- Absolute scalar homogeneity of the $\ell^1$-norm: $\|c\eta\|_1 = |c|\,\|\eta\|_1$. -/
@[simp]
theorem l1Norm_smul (c : ℝ) (η : X →₀ ℝ) : (c • η).l1Norm = |c| * η.l1Norm := by
  rw [l1Norm_apply, Finsupp.sum_smul_index' (by simp), l1Norm_apply]
  simp only [Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun x _ ↦ abs_mul c (η x))

/-- Triangle inequality $\|\eta_1 + \eta_2\|_1 \le \|\eta_1\|_1 + \|\eta_2\|_1$ for the
$\ell^1$-norm on finitely supported functions. -/
theorem l1Norm_add_le (η₁ η₂ : X →₀ ℝ) :
    (η₁ + η₂).l1Norm ≤ η₁.l1Norm + η₂.l1Norm := by
  classical
  simp only [l1Norm_apply]
  rw [Finsupp.sum_of_support_subset (η₁ + η₂) Finsupp.support_add _ (fun _ _ ↦ by simp),
    Finsupp.sum_of_support_subset η₁ Finset.subset_union_left _ (fun _ _ ↦ by simp),
    Finsupp.sum_of_support_subset η₂ Finset.subset_union_right _ (fun _ _ ↦ by simp),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun x _ ↦ ?_)
  simpa only [FunLike.coe_add, Pi.add_apply] using abs_add_le (η₁ x) (η₂ x)

/-- Finite-sum subadditivity of the $\ell^1$-norm on finitely supported functions. -/
theorem l1Norm_sum_le (s : Finset Z) (g : Z → (X →₀ ℝ)) :
    (∑ z ∈ s, g z).l1Norm ≤ ∑ z ∈ s, (g z).l1Norm := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (l1Norm_add_le _ _).trans (add_le_add_right ih _)

/-- Symmetry of the $\ell^1$-distance $\|\eta_1 - \eta_2\|_1 = \|\eta_2 - \eta_1\|_1$. -/
theorem l1Norm_sub_comm (η₁ η₂ : X →₀ ℝ) : (η₁ - η₂).l1Norm = (η₂ - η₁).l1Norm := by
  rw [← l1Norm_neg (η₁ - η₂), neg_sub]

/-- The $\ell^1$-norm $\|\eta\|_1$ vanishes if and only if $\eta = 0$. -/
@[simp]
theorem l1Norm_eq_zero_iff (η : X →₀ ℝ) : η.l1Norm = 0 ↔ η = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hall : ∀ x ∈ η.support, |η x| = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)).1 h
  ext x
  by_cases hx : x ∈ η.support
  · exact abs_eq_zero.1 (hall x hx)
  · exact Finsupp.notMem_support_iff.1 hx

/-- For any pointwise nonnegative finitely supported function $\eta : X \to_0 \mathbb{R}$, its
$\ell^1$-norm coincides with its total signed mass. -/
theorem l1Norm_eq_mass_of_nonneg {η : X →₀ ℝ} (h : ∀ x, 0 ≤ η x) :
    η.l1Norm = η.mass :=
  Finset.sum_congr rfl (fun x _ ↦ abs_of_nonneg (h x))

/-- A finitely supported real-valued function $\eta : X \to_0 \mathbb{R}$ is a finitely supported
probability measure (`Finsupp.IsProbMeasure`) if $\eta(x) \ge 0$ for all $x \in X$ and
$\sum_{x \in \mathrm{supp}(\eta)} \eta(x) = 1$. -/
@[expose] def IsProbMeasure (η : X →₀ ℝ) : Prop := (∀ x, 0 ≤ η x) ∧ η.mass = 1

/-- Unfolding formula for `Finsupp.IsProbMeasure`. -/
lemma isProbMeasure_def (η : X →₀ ℝ) : η.IsProbMeasure = ((∀ x, 0 ≤ η x) ∧ η.mass = 1) := rfl

/-- Characterization of `Finsupp.IsProbMeasure` by pointwise nonnegativity and unit total mass. -/
@[simp, grind =]
lemma isProbMeasure_iff (η : X →₀ ℝ) :
    η.IsProbMeasure ↔ (∀ x, 0 ≤ η x) ∧ η.mass = 1 := Iff.rfl

/-- Every finitely supported probability measure is pointwise nonnegative. -/
lemma IsProbMeasure.nonneg {η : X →₀ ℝ} (h : η.IsProbMeasure) (x : X) : 0 ≤ η x := h.1 x

/-- Every finitely supported probability measure has total signed mass $1$. -/
lemma IsProbMeasure.mass_eq_one {η : X →₀ ℝ} (h : η.IsProbMeasure) : η.mass = 1 := h.2

/-- Every finitely supported probability measure $\eta$ has $\ell^1$-norm $\|\eta\|_1 = 1$. -/
theorem IsProbMeasure.l1Norm_eq_one {η : X →₀ ℝ} (h : η.IsProbMeasure) :
    η.l1Norm = 1 := by rw [l1Norm_eq_mass_of_nonneg h.nonneg, h.mass_eq_one]

/-- Every finitely supported probability measure $\eta$ takes values at most $1$ at every
$x \in X$. -/
theorem IsProbMeasure.le_one {η : X →₀ ℝ} (h : η.IsProbMeasure) (x : X) : η x ≤ 1 := by
  by_cases hx : x ∈ η.support
  · have hmass : ∑ y ∈ η.support, η y = 1 := h.mass_eq_one
    linarith [Finset.single_le_sum (fun y _ ↦ h.nonneg y) hx]
  · rw [Finsupp.notMem_support_iff.1 hx]
    exact zero_le_one

/-- Bundle a finitely supported probability measure $\eta : X \to_0 \mathbb{R}$ as an element of
the standard simplex `Convexity.StdSimplex ℝ X`. -/
@[expose] def IsProbMeasure.toStdSimplex {η : X →₀ ℝ} (h : η.IsProbMeasure) :
    Convexity.StdSimplex ℝ X :=
  ⟨η, h.1, h.2⟩

/-- Unfolding formula for `Finsupp.IsProbMeasure.toStdSimplex`. -/
lemma IsProbMeasure.toStdSimplex_def {η : X →₀ ℝ} (h : η.IsProbMeasure) :
    h.toStdSimplex = ⟨η, h.1, h.2⟩ := rfl

/-- The weight function of `h.toStdSimplex` equals $\eta$. -/
@[simp, grind =]
lemma IsProbMeasure.weights_toStdSimplex {η : X →₀ ℝ} (h : η.IsProbMeasure) :
    h.toStdSimplex.weights = η := rfl

/-- The underlying finitely supported weight function of any element of `Convexity.StdSimplex ℝ X`
is a finitely supported probability measure. -/
lemma _root_.Convexity.StdSimplex.isProbMeasure_weights (s : Convexity.StdSimplex ℝ X) :
    s.weights.IsProbMeasure := ⟨s.nonneg, s.total⟩

/-- Canonical equivalence between finitely supported probability measures on $X$ and the standard
simplex `Convexity.StdSimplex ℝ X`. -/
@[expose] def probMeasureEquivStdSimplex :
    {η : X →₀ ℝ // η.IsProbMeasure} ≃ Convexity.StdSimplex ℝ X where
  toFun η := η.property.toStdSimplex
  invFun s := ⟨s.weights, s.isProbMeasure_weights⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Convexity.StdSimplex.ext rfl

/-- Unfolding formula for `Finsupp.probMeasureEquivStdSimplex`. -/
lemma probMeasureEquivStdSimplex_def :
    (probMeasureEquivStdSimplex : {η : X →₀ ℝ // η.IsProbMeasure} ≃ Convexity.StdSimplex ℝ X) =
      { toFun := fun η ↦ η.property.toStdSimplex
        invFun := fun s ↦ ⟨s.weights, s.isProbMeasure_weights⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Convexity.StdSimplex.ext rfl } := rfl

/-- Forward evaluation of `Finsupp.probMeasureEquivStdSimplex`. -/
@[simp, grind =]
lemma probMeasureEquivStdSimplex_apply (η : {η : X →₀ ℝ // η.IsProbMeasure}) :
    probMeasureEquivStdSimplex η = η.property.toStdSimplex := rfl

/-- Inverse evaluation of `Finsupp.probMeasureEquivStdSimplex`. -/
@[simp, grind =]
lemma probMeasureEquivStdSimplex_symm_apply (s : Convexity.StdSimplex ℝ X) :
    (probMeasureEquivStdSimplex.symm s).val = s.weights := rfl

/-- Associated discrete probability mass function (`PMF`) of a finitely supported probability
measure $\eta : X \to_0 \mathbb{R}$, assigning mass $\mathrm{ofReal}(\eta(x))$ to each $x \in X$. -/
@[expose] noncomputable def IsProbMeasure.toPMF {η : X →₀ ℝ} (h : η.IsProbMeasure) : PMF X :=
  PMF.ofFinset (fun x ↦ ENNReal.ofReal (η x)) η.support (by
    have hd : ProbabilityTheory.IsProbDist (fun x : η.support ↦ η (x : X)) := by
      rw [ProbabilityTheory.isProbDist_iff]
      refine ⟨fun x ↦ h.nonneg x.val, ?_⟩
      rw [Finset.sum_coe_sort η.support (fun x ↦ η x)]
      exact h.mass_eq_one
    rw [← Finset.sum_coe_sort η.support (fun x ↦ ENNReal.ofReal (η x))]
    exact hd.sum_ofReal)
    (fun _ hx ↦ ENNReal.ofReal_eq_zero.mpr (le_of_eq (Finsupp.notMem_support_iff.mp hx)))

/-- Unfolding formula for `Finsupp.IsProbMeasure.toPMF`. -/
lemma IsProbMeasure.toPMF_def {η : X →₀ ℝ} (h : η.IsProbMeasure) :
    h.toPMF = PMF.ofFinset (fun x ↦ ENNReal.ofReal (η x)) η.support
      ((ENNReal.ofReal_sum_of_nonneg fun x _ ↦ h.nonneg x).symm.trans
        ((congrArg ENNReal.ofReal h.mass_eq_one).trans ENNReal.ofReal_one))
      (fun _ hx ↦ ENNReal.ofReal_eq_zero.mpr (le_of_eq (Finsupp.notMem_support_iff.mp hx))) := rfl

/-- Pointwise evaluation of `Finsupp.IsProbMeasure.toPMF` in $[0, \infty]$. -/
@[simp, grind =]
lemma IsProbMeasure.toPMF_apply {η : X →₀ ℝ} (h : η.IsProbMeasure) (x : X) :
    h.toPMF x = ENNReal.ofReal (η x) := rfl

/-- Converting the value of `Finsupp.IsProbMeasure.toPMF` at $x$ back to $\mathbb{R}$ via
`ENNReal.toReal` recovers $\eta(x)$. -/
@[grind =]
lemma IsProbMeasure.toReal_toPMF_apply {η : X →₀ ℝ} (h : η.IsProbMeasure) (x : X) :
    (h.toPMF x).toReal = η x :=
  ENNReal.toReal_ofReal (h.nonneg x)

/-- The `PMF.support` of `Finsupp.IsProbMeasure.toPMF` coincides with the finite support
$\mathrm{supp}(\eta) \subseteq X$. -/
@[simp]
lemma IsProbMeasure.support_toPMF {η : X →₀ ℝ} (h : η.IsProbMeasure) :
    h.toPMF.support = (η.support : Set X) := by
  ext x
  simp only [PMF.mem_support_iff, IsProbMeasure.toPMF_apply, ne_eq, ENNReal.ofReal_eq_zero,
    not_le, Finset.mem_coe, Finsupp.mem_support_iff]
  exact ⟨fun hx ↦ ne_of_gt hx, fun hx ↦ lt_of_le_of_ne (h.nonneg x) (Ne.symm hx)⟩

/-- Every `PMF` arising from a finitely supported probability measure has finite support. -/
lemma IsProbMeasure.finite_support_toPMF {η : X →₀ ℝ} (h : η.IsProbMeasure) :
    h.toPMF.support.Finite := by
  rw [h.support_toPMF]
  exact η.support.finite_toSet

/-- Convert a discrete probability mass function $p$ (`PMF`) on $X$ with finite support into a
finitely supported real-valued function $X \to_0 \mathbb{R}$ via
$x \mapsto (p(x)).\mathrm{toReal}$. -/
@[expose] noncomputable def _root_.PMF.toFinsupp (p : PMF X) (hp : p.support.Finite) : X →₀ ℝ :=
  Finsupp.onFinset hp.toFinset p.toProbDist fun x hx ↦
    hp.mem_toFinset.mpr ((p.mem_support_iff x).mpr (ENNReal.toReal_ne_zero.mp hx).1)

/-- Unfolding formula for `PMF.toFinsupp`. -/
lemma _root_.PMF.toFinsupp_def (p : PMF X) (hp : p.support.Finite) :
    p.toFinsupp hp = Finsupp.onFinset hp.toFinset (fun x ↦ (p x).toReal) fun x hx ↦
      hp.mem_toFinset.mpr ((p.mem_support_iff x).mpr (ENNReal.toReal_ne_zero.mp hx).1) := rfl

/-- Pointwise evaluation of `PMF.toFinsupp` at $x \in X$. -/
@[simp, grind =]
lemma _root_.PMF.toFinsupp_apply (p : PMF X) (hp : p.support.Finite) (x : X) :
    p.toFinsupp hp x = (p x).toReal := rfl

/-- Coercing `PMF.toFinsupp p hp` to a function $X \to \mathbb{R}$ coincides with `p.toProbDist`.
-/
lemma coe_toFinsupp_eq_toProbDist (p : PMF X) (hp : p.support.Finite) :
    (p.toFinsupp hp : X → ℝ) = p.toProbDist :=
  rfl

/-- The finite support of `PMF.toFinsupp p hp` coincides with `hp.toFinset`. -/
@[simp]
lemma _root_.PMF.support_toFinsupp (p : PMF X) (hp : p.support.Finite) :
    (p.toFinsupp hp).support = hp.toFinset := by
  ext x
  simp only [Finsupp.mem_support_iff, PMF.toFinsupp_apply, ← PMF.toProbDist_apply, ne_eq,
    ProbabilityTheory.pmf_toProbDist_eq_zero_iff, hp.mem_toFinset, PMF.mem_support_iff]

/-- For any probability mass function $p$ (`PMF`) on $X$ with finite support, `PMF.toFinsupp`
yields a finitely supported probability measure. -/
theorem _root_.PMF.isProbMeasure_toFinsupp (p : PMF X) (hp : p.support.Finite) :
    (p.toFinsupp hp).IsProbMeasure := by
  refine ⟨p.toProbDist_nonneg, ?_⟩
  rw [mass_apply]
  have hsub : (p.toFinsupp hp).support ⊆ hp.toFinset := Finsupp.support_onFinset_subset
  rw [Finsupp.sum_of_support_subset _ hsub _ (fun _ _ ↦ rfl)]
  simp only [PMF.toFinsupp_apply]
  rw [← ENNReal.toReal_sum (fun x _ ↦ p.apply_ne_top x)]
  have htsum : ∑ x ∈ hp.toFinset, p x = ∑' x, p x :=
    (tsum_eq_sum fun x hx ↦
      (p.apply_eq_zero_iff x).mpr fun hm ↦ hx (hp.mem_toFinset.mpr hm)).symm
  rw [htsum, p.tsum_coe, ENNReal.toReal_one]

/-- Canonical equivalence between finitely supported probability measures on $X$ inside
$X \to_0 \mathbb{R}$ and discrete probability mass functions (`PMF`) on $X$ of finite support. -/
@[expose] noncomputable def probMeasureEquivPMFFiniteSupport :
    {η : X →₀ ℝ // η.IsProbMeasure} ≃ {p : PMF X // p.support.Finite} where
  toFun η := ⟨η.property.toPMF, η.property.finite_support_toPMF⟩
  invFun p := ⟨p.val.toFinsupp p.property, p.val.isProbMeasure_toFinsupp p.property⟩
  left_inv η := by
    ext x
    exact η.property.toReal_toPMF_apply x
  right_inv p := by
    ext x
    exact ENNReal.ofReal_toReal (p.val.apply_ne_top x)

/-- Unfolding formula for `Finsupp.probMeasureEquivPMFFiniteSupport`. -/
lemma probMeasureEquivPMFFiniteSupport_def :
    (probMeasureEquivPMFFiniteSupport :
        {η : X →₀ ℝ // η.IsProbMeasure} ≃ {p : PMF X // p.support.Finite}) =
      { toFun := fun η ↦ ⟨η.property.toPMF, η.property.finite_support_toPMF⟩
        invFun := fun p ↦ ⟨p.val.toFinsupp p.property, p.val.isProbMeasure_toFinsupp p.property⟩
        left_inv := fun η ↦ by ext x; exact ENNReal.toReal_ofReal (η.property.nonneg x)
        right_inv := fun p ↦ by ext x; exact ENNReal.ofReal_toReal (p.val.apply_ne_top x) } := rfl

/-- Forward evaluation of `Finsupp.probMeasureEquivPMFFiniteSupport`. -/
@[simp, grind =]
lemma probMeasureEquivPMFFiniteSupport_apply (η : {η : X →₀ ℝ // η.IsProbMeasure}) :
    (probMeasureEquivPMFFiniteSupport η).val = η.property.toPMF := rfl

/-- Inverse evaluation of `Finsupp.probMeasureEquivPMFFiniteSupport`. -/
@[simp, grind =]
lemma probMeasureEquivPMFFiniteSupport_symm_apply (p : {p : PMF X // p.support.Finite}) :
    (probMeasureEquivPMFFiniteSupport.symm p).val = p.val.toFinsupp p.property := rfl

/-- Canonical equivalence between the real standard simplex `Convexity.StdSimplex ℝ X` and discrete
probability mass functions (`PMF`) on $X$ of finite support. -/
@[expose] noncomputable def _root_.Convexity.StdSimplex.equivPMFFiniteSupport :
    Convexity.StdSimplex ℝ X ≃ {p : PMF X // p.support.Finite} :=
  probMeasureEquivStdSimplex.symm.trans probMeasureEquivPMFFiniteSupport

/-- Unfolding formula for `Convexity.StdSimplex.equivPMFFiniteSupport`. -/
lemma _root_.Convexity.StdSimplex.equivPMFFiniteSupport_def :
    (Convexity.StdSimplex.equivPMFFiniteSupport :
        Convexity.StdSimplex ℝ X ≃ {p : PMF X // p.support.Finite}) =
      probMeasureEquivStdSimplex.symm.trans probMeasureEquivPMFFiniteSupport := rfl

/-- Forward evaluation of `Convexity.StdSimplex.equivPMFFiniteSupport`. -/
@[simp, grind =]
lemma _root_.Convexity.StdSimplex.equivPMFFiniteSupport_apply_coe (s : Convexity.StdSimplex ℝ X) :
    (s.equivPMFFiniteSupport : PMF X) = s.isProbMeasure_weights.toPMF := rfl

/-- Inverse evaluation of `Convexity.StdSimplex.equivPMFFiniteSupport`. -/
@[simp, grind =]
lemma _root_.Convexity.StdSimplex.equivPMFFiniteSupport_symm_apply_weights
    (p : {p : PMF X // p.support.Finite}) :
    (Convexity.StdSimplex.equivPMFFiniteSupport.symm p).weights = p.val.toFinsupp p.property := rfl

section FintypeBridge

/-- On a finite type $X$, `Finsupp.mass` of $\eta : X \to_0 \mathbb{R}$ equals
$\sum_{x \in X} \eta(x)$. -/
theorem mass_eq_sum_fintype [Fintype X] (η : X →₀ ℝ) :
    η.mass = ∑ x : X, η x :=
  Finsupp.sum_fintype η (fun _ a ↦ a) (fun _ ↦ rfl)

/-- On a finite type $X$, `Finsupp.massLinear` at $\eta : X \to_0 \mathbb{R}$ equals
$\sum_{x \in X} \eta(x)$. -/
theorem massLinear_eq_sum_fintype [Fintype X] (η : X →₀ ℝ) :
    massLinear η = ∑ x : X, η x := by
  rw [massLinear_apply, mass_eq_sum_fintype]

/-- On a finite type $X$, `Finsupp.l1Norm` of $\eta : X \to_0 \mathbb{R}$ equals
$\sum_{x \in X} |\eta(x)|$. -/
theorem l1Norm_eq_sum_abs_fintype [Fintype X] (η : X →₀ ℝ) :
    η.l1Norm = ∑ x : X, |η x| :=
  Finsupp.sum_fintype η (fun _ a ↦ |a|) (fun _ ↦ abs_zero)

/-- On a finite type $X$, `Finsupp.IsProbMeasure` coincides with `ProbabilityTheory.IsProbDist`
on the underlying function $\eta : X \to \mathbb{R}$. -/
theorem isProbMeasure_iff_isProbDist [Fintype X] (η : X →₀ ℝ) :
    η.IsProbMeasure ↔ ProbabilityTheory.IsProbDist (η : X → ℝ) := by
  rw [isProbMeasure_iff, ProbabilityTheory.isProbDist_iff, mass_eq_sum_fintype]

/-- Coercing a finitely supported probability measure on a finite type $X$ to $X \to \mathbb{R}$
yields a `ProbabilityTheory.IsProbDist`. -/
lemma IsProbMeasure.isProbDist [Fintype X] {η : X →₀ ℝ} (h : η.IsProbMeasure) :
    ProbabilityTheory.IsProbDist (η : X → ℝ) :=
  (isProbMeasure_iff_isProbDist η).mp h

/-- Transport of `Finsupp.IsProbMeasure` and `ProbabilityTheory.IsProbDist` along
`Finsupp.equivFunOnFinite.symm` on a finite type $X$. -/
theorem isProbMeasure_equivFunOnFinite_symm_iff [Fintype X] (p : X → ℝ) :
    (Finsupp.equivFunOnFinite.symm p).IsProbMeasure ↔ ProbabilityTheory.IsProbDist p := by
  rw [isProbMeasure_iff_isProbDist, Finsupp.coe_equivFunOnFinite_symm]

/-- Canonical equivalence between finitely supported probability measures
`{η : X →₀ ℝ // η.IsProbMeasure}` and finite probability distributions
`{p : X → ℝ // ProbabilityTheory.IsProbDist p}` on a finite type $X$. -/
@[expose] noncomputable def probMeasureEquivProbDist (X : Type*) [Fintype X] :
    {η : X →₀ ℝ // η.IsProbMeasure} ≃ {p : X → ℝ // ProbabilityTheory.IsProbDist p} where
  toFun η := ⟨η.val, η.property.isProbDist⟩
  invFun p := ⟨Finsupp.equivFunOnFinite.symm p.val,
    (isProbMeasure_equivFunOnFinite_symm_iff p.val).mpr p.property⟩
  left_inv η := Subtype.ext (Finsupp.equivFunOnFinite.symm_apply_apply η.val)
  right_inv p := Subtype.ext (Finsupp.equivFunOnFinite.apply_symm_apply p.val)

/-- Forward evaluation of `Finsupp.probMeasureEquivProbDist`. -/
@[simp, grind =]
lemma probMeasureEquivProbDist_apply [Fintype X] (η : {η : X →₀ ℝ // η.IsProbMeasure}) :
    (probMeasureEquivProbDist X η).val = (η.val : X → ℝ) :=
  rfl

/-- Inverse evaluation of `Finsupp.probMeasureEquivProbDist`. -/
@[simp, grind =]
lemma probMeasureEquivProbDist_symm_apply [Fintype X]
    (p : {p : X → ℝ // ProbabilityTheory.IsProbDist p}) :
    ((probMeasureEquivProbDist X).symm p).val = Finsupp.equivFunOnFinite.symm p.val :=
  rfl

/-- On a finite type $X$, `Finsupp.IsProbMeasure.toStdSimplex` coincides with
`ProbabilityTheory.IsProbDist.toStdSimplex` on the coerced function. -/
theorem IsProbMeasure.toStdSimplex_eq_isProbDist_toStdSimplex [Fintype X] {η : X →₀ ℝ}
    (h : η.IsProbMeasure) :
    h.toStdSimplex = h.isProbDist.toStdSimplex := by
  ext x
  rfl

/-- On a finite type $X$, `Finsupp.probMeasureEquivStdSimplex` factors through
`Finsupp.probMeasureEquivProbDist` and `ProbabilityTheory.probDistEquivStdSimplex`. -/
theorem probMeasureEquivStdSimplex_eq_trans [Fintype X] :
    (probMeasureEquivStdSimplex : {η : X →₀ ℝ // η.IsProbMeasure} ≃ Convexity.StdSimplex ℝ X) =
      (probMeasureEquivProbDist X).trans (ProbabilityTheory.probDistEquivStdSimplex X) := by
  ext η x
  rfl

/-- On a finite type $X$, `Finsupp.IsProbMeasure.toPMF` coincides with
`ProbabilityTheory.IsProbDist.toPMF` on the coerced function. -/
theorem IsProbMeasure.toPMF_eq_isProbDist_toPMF [Fintype X] {η : X →₀ ℝ} (h : η.IsProbMeasure) :
    h.toPMF = h.isProbDist.toPMF := by
  ext x
  rfl

/-- Compatibility of `Finsupp.IsProbMeasure.toPMF` and `ProbabilityTheory.IsProbDist.toPMF`
along `Finsupp.equivFunOnFinite.symm`. -/
theorem toPMF_equivFunOnFinite_symm_eq [Fintype X] {p : X → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) :
    ((isProbMeasure_equivFunOnFinite_symm_iff p).mpr hp).toPMF = hp.toPMF := by
  ext x
  simp [IsProbMeasure.toPMF_apply, ProbabilityTheory.IsProbDist.toPMF_apply]

/-- On a finite type $X$, `PMF.toFinsupp` agrees with `Finsupp.equivFunOnFinite.symm P.toProbDist`.
-/
theorem toFinsupp_eq_equivFunOnFinite_symm_toProbDist [Finite X] (P : PMF X) :
    P.toFinsupp (Set.toFinite _) = Finsupp.equivFunOnFinite.symm P.toProbDist := by
  ext x
  rfl

/-- Converting `hp.toPMF` back to $X \to_0 \mathbb{R}$ via `PMF.toFinsupp` recovers
`Finsupp.equivFunOnFinite.symm p`. -/
theorem toFinsupp_isProbDist_toPMF [Fintype X] {p : X → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) :
    hp.toPMF.toFinsupp (Set.toFinite _) = Finsupp.equivFunOnFinite.symm p := by
  rw [toFinsupp_eq_equivFunOnFinite_symm_toProbDist, hp.toProbDist_toPMF]

/-- On a finite type $X$, `Finsupp.probMeasureEquivPMFFiniteSupport` agrees on underlying `PMF`s
with `ProbabilityTheory.probDistEquivPMF` via `Finsupp.probMeasureEquivProbDist`. -/
theorem probMeasureEquivPMFFiniteSupport_coe_eq [Fintype X]
    (η : {η : X →₀ ℝ // η.IsProbMeasure}) :
    (probMeasureEquivPMFFiniteSupport η : PMF X) =
      ProbabilityTheory.probDistEquivPMF X (probMeasureEquivProbDist X η) := by
  ext x
  rfl

end FintypeBridge

/-- A point mass $a \delta_x$ (`Finsupp.single`) has total signed mass $a$. -/
@[simp]
theorem mass_single (x : X) (a : ℝ) : (Finsupp.single x a).mass = a := by
  simp [mass_apply]

/-- A point mass $a \delta_x$ (`Finsupp.single`) has $\ell^1$-norm $|a|$. -/
@[simp]
theorem l1Norm_single (x : X) (a : ℝ) : (Finsupp.single x a).l1Norm = |a| := by
  simp [l1Norm_apply]

/-- For every $x \in X$, the unit point mass $\delta_x$ (`Finsupp.single`) is a finitely supported
probability measure. -/
theorem isProbMeasure_single (x : X) : (Finsupp.single x (1 : ℝ)).IsProbMeasure := by
  refine ⟨fun y ↦ ?_, by simp⟩
  by_cases h : x = y
  · subst h; simp
  · simp [Finsupp.single_eq_of_ne (Ne.symm h)]

/-- On any type $X$, the zero finitely supported function is not a probability measure. -/
theorem not_isProbMeasure_zero : ¬ (0 : X →₀ ℝ).IsProbMeasure := by
  simp

/-- For any element $x \in X$, the negated unit point mass $-\delta_x$ is not a finitely supported
probability measure. -/
theorem not_isProbMeasure_neg_single_one (x : X) :
    ¬ (-Finsupp.single x (1 : ℝ)).IsProbMeasure := by
  intro h
  have hx := h.nonneg x
  simp at hx
  linarith

/-- Non-vacuity witness: on a nontrivial type $X$, there exists a finitely supported probability
measure. -/
theorem exists_isProbMeasure :
    ∃ (X : Type) (_ : Nontrivial X) (η : X →₀ ℝ), η.IsProbMeasure :=
  ⟨Bool, inferInstance, Finsupp.single true 1, isProbMeasure_single true⟩

/-- Non-tautology witness: on a nontrivial type $X$, there exists a finitely supported function
that is not a probability measure. -/
theorem exists_not_isProbMeasure :
    ∃ (X : Type) (_ : Nontrivial X) (η : X →₀ ℝ), ¬ η.IsProbMeasure :=
  ⟨Bool, inferInstance, 0, not_isProbMeasure_zero⟩

/-- Under `Finsupp.IsProbMeasure.toPMF`, the unit point mass $\delta_x$ (`Finsupp.single`)
corresponds to the Dirac probability mass function `PMF.pure`. -/
@[simp]
theorem toPMF_isProbMeasure_single (x : X) :
    (isProbMeasure_single x).toPMF = PMF.pure x := by
  ext y
  by_cases h : y = x
  · subst h; simp
  · simp [h, Finsupp.single_eq_of_ne h]

/-- Pointwise evaluation of the fiber pushforward (`Finsupp.mapDomain`) at $y \in Y$ as the sum
over the fiber $\{x \in \mathrm{supp}(\eta) \mid f(x) = y\}$. -/
theorem mapDomain_apply_sum_filter [DecidableEq Y] (f : X → Y) (η : X →₀ ℝ) (y : Y) :
    Finsupp.mapDomain f η y = ∑ x ∈ η.support with f x = y, η x := by
  rw [Finsupp.mapDomain, Finsupp.sum, sum_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun x _ ↦ ?_)
  by_cases hxy : f x = y
  · rw [ite_eq_left_iff.2 (fun h ↦ absurd hxy h), ← hxy, Finsupp.single_eq_same]
  · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hxy), Finsupp.single_eq_of_ne (Ne.symm hxy)]

/-- Pushing forward $\eta : X \to_0 \mathbb{R}$ along any map $f : X \to Y$ via `Finsupp.mapDomain`
preserves total signed mass. -/
theorem mass_mapDomain (f : X → Y) (η : X →₀ ℝ) :
    (Finsupp.mapDomain f η).mass = η.mass :=
  Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

/-- Pushing forward a finitely supported probability measure along $f : X \to Y$ yields a finitely
supported probability measure on $Y$. -/
theorem IsProbMeasure.mapDomain {η : X →₀ ℝ} (h : η.IsProbMeasure) (f : X → Y) :
    (Finsupp.mapDomain f η).IsProbMeasure :=
  ⟨Finsupp.mapDomain_nonneg h.nonneg, by rw [mass_mapDomain, h.mass_eq_one]⟩

/-- Pushing forward along an equivalence $e : X \simeq Y$ preserves and reflects finitely supported
probability measures. -/
theorem isProbMeasure_mapDomain_equiv_iff (e : X ≃ Y) (η : X →₀ ℝ) :
    (Finsupp.mapDomain e η).IsProbMeasure ↔ η.IsProbMeasure := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mapDomain e⟩
  have heq : Finsupp.mapDomain e.symm (Finsupp.mapDomain e η) = η := by
    rw [← Finsupp.mapDomain_comp, Equiv.symm_comp_self, Finsupp.mapDomain_id]
  exact heq ▸ h.mapDomain e.symm

/-- Pushforward along any map $f : X \to Y$ is $\ell^1$-contractive:
$\|\mathrm{mapDomain}\,f\,\eta\|_1 \le \|\eta\|_1$. -/
theorem l1Norm_mapDomain_le (f : X → Y) (η : X →₀ ℝ) :
    (Finsupp.mapDomain f η).l1Norm ≤ η.l1Norm := by
  refine (l1Norm_sum_le η.support (fun x ↦ Finsupp.single (f x) (η x))).trans ?_
  simp only [l1Norm_apply]
  refine Finset.sum_le_sum (fun x _ ↦ ?_)
  rw [Finsupp.sum_single_index (by simp)]

/-- Pushforward along an injective map $f : X \to Y$ preserves the $\ell^1$-norm. -/
theorem l1Norm_mapDomain_of_injective {f : X → Y} (hf : Function.Injective f) (η : X →₀ ℝ) :
    (Finsupp.mapDomain f η).l1Norm = η.l1Norm :=
  Finsupp.sum_mapDomain_index_inj hf

/-- `Finsupp.IsProbMeasure.toPMF` intertwines `Finsupp.mapDomain` with `PMF.map`. -/
theorem IsProbMeasure.toPMF_mapDomain {η : X →₀ ℝ} (h : η.IsProbMeasure) (f : X → Y) :
    (h.mapDomain f).toPMF = h.toPMF.map f := by
  classical
  ext y
  rw [IsProbMeasure.toPMF_apply, mapDomain_apply_sum_filter, PMF.map_apply,
    ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ h.nonneg x), Finset.sum_filter]
  symm
  refine (tsum_eq_sum (s := η.support) fun x hx ↦ ?_).trans (Finset.sum_congr rfl fun x _ ↦ ?_)
  · simp [Finsupp.notMem_support_iff.mp hx]
  · by_cases hxy : y = f x
    · simp [hxy]
    · have hne : f x ≠ y := fun h' ↦ hxy h'.symm
      simp [hxy, hne]

/-- On a countable measurable space $X$ with measurable singletons, the total variation distance
`MeasureTheory.tvDist` between the measures of two finitely supported probability measures equals
their $\ell^1$-distance $\|\eta_1 - \eta_2\|_1$. -/
theorem IsProbMeasure.tvDist_toMeasure_toPMF [Countable X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {η₁ η₂ : X →₀ ℝ}
    (h₁ : η₁.IsProbMeasure) (h₂ : η₂.IsProbMeasure) :
    MeasureTheory.tvDist h₁.toPMF.toMeasure h₂.toPMF.toMeasure = (η₁ - η₂).l1Norm := by
  rw [MeasureTheory.tvDist_eq_tsum_abs_singleton]
  have hsing : ∀ x : X,
      |h₁.toPMF.toMeasure.real {x} - h₂.toPMF.toMeasure.real {x}| = |(η₁ - η₂) x| := by
    intro x
    rw [MeasureTheory.Measure.real_def, MeasureTheory.Measure.real_def,
      h₁.toPMF.toMeasure_apply_singleton x (measurableSet_singleton x),
      h₂.toPMF.toMeasure_apply_singleton x (measurableSet_singleton x),
      h₁.toReal_toPMF_apply, h₂.toReal_toPMF_apply, FunLike.coe_sub, Pi.sub_apply]
  simp_rw [hsing]
  rw [tsum_eq_sum (s := (η₁ - η₂).support)]
  · rfl
  · intro x hx
    rw [Finsupp.notMem_support_iff.mp hx, abs_zero]

/-- Evaluating `Finsupp.linearCombination` on the unit point mass $\delta_x$ (`Finsupp.single`)
recovers $K(x)$. -/
theorem linearCombination_single_one (K : X → (Y →₀ ℝ)) (x : X) :
    Finsupp.linearCombination ℝ K (Finsupp.single x 1) = K x := by
  simp

/-- If $K(x)$ is a finitely supported probability measure on $Y$ for every $x \in X$ and $\eta$ is
a finitely supported probability measure on $X$, then the linear extension of $K$ via
`Finsupp.linearCombination` applied to $\eta$ is a finitely supported probability measure on
$Y$. -/
theorem IsProbMeasure.linearCombination {K : X → (Y →₀ ℝ)} (hK : ∀ x, (K x).IsProbMeasure)
    {η : X →₀ ℝ} (hη : η.IsProbMeasure) :
    (Finsupp.linearCombination ℝ K η).IsProbMeasure := by
  refine ⟨fun y ↦ ?_, ?_⟩
  · rw [Finsupp.linearCombination_apply, Finsupp.sum, sum_apply]
    exact Finset.sum_nonneg (fun x _ ↦ mul_nonneg (hη.nonneg x) ((hK x).nonneg y))
  · rw [Finsupp.linearCombination_apply, Finsupp.sum, mass_sum]
    have hcongr : ∑ x ∈ η.support, (η x • K x).mass = ∑ x ∈ η.support, η x :=
      Finset.sum_congr rfl (fun x _ ↦ by rw [mass_smul, (hK x).mass_eq_one, mul_one])
    rw [hcongr]
    exact hη.mass_eq_one

/-- If $\|K(x)\|_1 \le 1$ for every $x \in X$, then `Finsupp.linearCombination` for $K$ over
$\mathbb{R}$ is $\ell^1$-contractive on $X \to_0 \mathbb{R}$. -/
theorem l1Norm_linearCombination_le {K : X → (Y →₀ ℝ)} (hK : ∀ x, (K x).l1Norm ≤ 1)
    (η : X →₀ ℝ) :
    (Finsupp.linearCombination ℝ K η).l1Norm ≤ η.l1Norm := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  refine (l1Norm_sum_le η.support (fun x ↦ η x • K x)).trans ?_
  rw [l1Norm_apply, Finsupp.sum]
  refine Finset.sum_le_sum (fun x _ ↦ ?_)
  rw [l1Norm_smul]
  exact mul_le_of_le_one_right (abs_nonneg (η x)) (hK x)

/-- If $\|K(x)\|_1 \le 1$ for every $x \in X$, then `Finsupp.linearCombination` for $K$ over
$\mathbb{R}$ is an $\ell^1$-distance contraction on $X \to_0 \mathbb{R}$. -/
theorem l1Norm_linearCombination_sub_le {K : X → (Y →₀ ℝ)} (hK : ∀ x, (K x).l1Norm ≤ 1)
    (η₁ η₂ : X →₀ ℝ) :
    (Finsupp.linearCombination ℝ K η₁ - Finsupp.linearCombination ℝ K η₂).l1Norm ≤
      (η₁ - η₂).l1Norm := by
  rw [← map_sub]
  exact l1Norm_linearCombination_le hK (η₁ - η₂)

/-- The pointwise symmetric difference $(\eta_1 \Delta \eta_2)(x) = |\eta_1(x) - \eta_2(x)|$ of two
finitely supported real-valued functions $\eta_1, \eta_2 : X \to_0 \mathbb{R}$. -/
@[expose] protected noncomputable def symmDiff (η₁ η₂ : X →₀ ℝ) : X →₀ ℝ :=
  Finsupp.zipWith (fun a b ↦ |a - b|) (by simp) η₁ η₂

/-- Unfolding formula for `Finsupp.symmDiff`. -/
lemma symmDiff_def (η₁ η₂ : X →₀ ℝ) :
    η₁.symmDiff η₂ = Finsupp.zipWith (fun a b ↦ |a - b|) (by simp) η₁ η₂ := rfl

/-- Pointwise evaluation of `Finsupp.symmDiff`. -/
@[simp, grind =]
lemma symmDiff_apply (η₁ η₂ : X →₀ ℝ) (x : X) :
    η₁.symmDiff η₂ x = |η₁ x - η₂ x| :=
  Finsupp.zipWith_apply

/-- The finite support of $\eta_1 \Delta \eta_2$ coincides with $\mathrm{supp}(\eta_1 - \eta_2)$. -/
@[simp]
theorem support_symmDiff (η₁ η₂ : X →₀ ℝ) :
    (η₁.symmDiff η₂).support = (η₁ - η₂).support := by
  ext x
  simp [Finsupp.mem_support_iff]

/-- The finite support of $\eta_1 \Delta \eta_2$ is contained in
$\mathrm{supp}(\eta_1) \cup \mathrm{supp}(\eta_2)$. -/
theorem support_symmDiff_subset [DecidableEq X] (η₁ η₂ : X →₀ ℝ) :
    (η₁.symmDiff η₂).support ⊆ η₁.support ∪ η₂.support := by
  rw [support_symmDiff]
  exact Finsupp.support_sub

/-- The pointwise symmetric difference of $\eta$ with itself is $0$. -/
@[simp]
theorem symmDiff_self (η : X →₀ ℝ) : η.symmDiff η = 0 := by
  ext x
  simp

/-- Pointwise symmetric difference with $0$ on the right applies absolute value coordinatewise. -/
@[simp]
theorem symmDiff_zero_right (η : X →₀ ℝ) : η.symmDiff 0 = η.mapRange abs abs_zero := by
  ext x
  simp

/-- Pointwise symmetric difference with $0$ on the left applies absolute value coordinatewise. -/
@[simp]
theorem symmDiff_zero_left (η : X →₀ ℝ) : (0 : X →₀ ℝ).symmDiff η = η.mapRange abs abs_zero := by
  ext x
  simp

/-- Symmetry of the pointwise symmetric difference on $X \to_0 \mathbb{R}$. -/
theorem symmDiff_comm (η₁ η₂ : X →₀ ℝ) : η₁.symmDiff η₂ = η₂.symmDiff η₁ := by
  ext x
  simp [abs_sub_comm]

/-- If $\eta_1, \eta_2 : X \to_0 \mathbb{R}$ are pointwise nonnegative, then their lattice meet
$\eta_1 \sqcap \eta_2$ is pointwise nonnegative. -/
theorem inf_nonneg {η₁ η₂ : X →₀ ℝ} (h₁ : ∀ x, 0 ≤ η₁ x) (h₂ : ∀ x, 0 ≤ η₂ x) (x : X) :
    0 ≤ (η₁ ⊓ η₂) x := by
  simp [h₁ x, h₂ x]

/-- The pointwise symmetric difference $\eta_1 \Delta \eta_2$ is pointwise nonnegative at every
$x \in X$. -/
theorem symmDiff_nonneg (η₁ η₂ : X →₀ ℝ) (x : X) : 0 ≤ η₁.symmDiff η₂ x := by simp

/-- Pointwise decomposition identity $(\eta_1 \Delta \eta_2) + 2(\eta_1 \sqcap \eta_2) =
\eta_1 + \eta_2$ in $X \to_0 \mathbb{R}$. -/
theorem symmDiff_add_two_smul_inf (η₁ η₂ : X →₀ ℝ) :
    η₁.symmDiff η₂ + (2 : ℝ) • (η₁ ⊓ η₂) = η₁ + η₂ := by
  ext x
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    symmDiff_apply, Finsupp.inf_apply]
  rcases le_total (η₁ x) (η₂ x) with h | h
  · rw [inf_eq_left.2 h, abs_of_nonpos (sub_nonpos.2 h)]; ring
  · rw [inf_eq_right.2 h, abs_of_nonneg (sub_nonneg.2 h)]; ring

/-- The $\ell^1$-norm of $\eta_1 \Delta \eta_2$ coincides with $\|\eta_1 - \eta_2\|_1$. -/
theorem l1Norm_symmDiff (η₁ η₂ : X →₀ ℝ) :
    (η₁.symmDiff η₂).l1Norm = (η₁ - η₂).l1Norm := by
  simp only [l1Norm_apply, Finsupp.sum, support_symmDiff]
  exact Finset.sum_congr rfl (fun x _ ↦ by simp)

/-- The total signed mass of $\eta_1 \Delta \eta_2$ coincides with $\|\eta_1 - \eta_2\|_1$. -/
theorem mass_symmDiff (η₁ η₂ : X →₀ ℝ) :
    (η₁.symmDiff η₂).mass = (η₁ - η₂).l1Norm := by
  rw [← l1Norm_eq_mass_of_nonneg (symmDiff_nonneg η₁ η₂), l1Norm_symmDiff]

/-- For pointwise nonnegative $\eta_1, \eta_2 : X \to_0 \mathbb{R}$,
$\|\eta_1 - \eta_2\|_1 = \|\eta_1\|_1 + \|\eta_2\|_1 - 2\|\eta_1 \sqcap \eta_2\|_1$. -/
theorem l1Norm_sub_eq_add_sub_two_mul_l1Norm_inf {η₁ η₂ : X →₀ ℝ}
    (h₁ : ∀ x, 0 ≤ η₁ x) (h₂ : ∀ x, 0 ≤ η₂ x) :
    (η₁ - η₂).l1Norm = η₁.l1Norm + η₂.l1Norm - 2 * (η₁ ⊓ η₂).l1Norm := by
  have h := congr_arg mass (symmDiff_add_two_smul_inf η₁ η₂)
  rw [mass_add, mass_smul, mass_add, mass_symmDiff, ← l1Norm_eq_mass_of_nonneg h₁,
    ← l1Norm_eq_mass_of_nonneg h₂, ← l1Norm_eq_mass_of_nonneg (inf_nonneg h₁ h₂)] at h
  linarith

/-- For finitely supported probability measures $\eta_1, \eta_2$,
$\|\eta_1 - \eta_2\|_1 = 2 - 2\|\eta_1 \sqcap \eta_2\|_1$. -/
theorem IsProbMeasure.l1Norm_sub_eq_two_sub_two_mul_inf {η₁ η₂ : X →₀ ℝ}
    (h₁ : η₁.IsProbMeasure) (h₂ : η₂.IsProbMeasure) :
    (η₁ - η₂).l1Norm = 2 - 2 * (η₁ ⊓ η₂).l1Norm := by
  rw [l1Norm_sub_eq_add_sub_two_mul_l1Norm_inf h₁.nonneg h₂.nonneg,
    h₁.l1Norm_eq_one, h₂.l1Norm_eq_one]
  ring

/-- For finitely supported probability measures $\eta_1, \eta_2$, $\|\eta_1 - \eta_2\|_1 \le 2$. -/
theorem IsProbMeasure.l1Norm_sub_le_two {η₁ η₂ : X →₀ ℝ}
    (h₁ : η₁.IsProbMeasure) (h₂ : η₂.IsProbMeasure) :
    (η₁ - η₂).l1Norm ≤ 2 := by
  rw [h₁.l1Norm_sub_eq_two_sub_two_mul_inf h₂]
  linarith [l1Norm_nonneg (η₁ ⊓ η₂)]

/-- For finitely supported probability measures $\eta_1, \eta_2$,
$\|\eta_1 \sqcap \eta_2\|_1 \le 1$. -/
theorem IsProbMeasure.l1Norm_inf_le_one {η₁ η₂ : X →₀ ℝ}
    (h₁ : η₁.IsProbMeasure) (h₂ : η₂.IsProbMeasure) :
    (η₁ ⊓ η₂).l1Norm ≤ 1 := by
  linarith [h₁.l1Norm_sub_eq_two_sub_two_mul_inf h₂, l1Norm_nonneg (η₁ - η₂)]

/-- The $\ell^1$-norm of $\eta_1 \sqcap \eta_2$ vanishes if and only if
$\eta_1 \sqcap \eta_2 = 0$. -/
theorem l1Norm_inf_eq_zero_iff (η₁ η₂ : X →₀ ℝ) :
    (η₁ ⊓ η₂).l1Norm = 0 ↔ η₁ ⊓ η₂ = 0 :=
  l1Norm_eq_zero_iff (η₁ ⊓ η₂)

/-- For finitely supported probability measures $\eta_1, \eta_2$,
$\|\eta_1 \Delta \eta_2\|_1 = 2$ if and only if $\|\eta_1 \sqcap \eta_2\|_1 = 0$. -/
theorem IsProbMeasure.l1Norm_symmDiff_eq_two_iff_l1Norm_inf_eq_zero
    {η₁ η₂ : X →₀ ℝ} (h₁ : η₁.IsProbMeasure) (h₂ : η₂.IsProbMeasure) :
    (η₁.symmDiff η₂).l1Norm = 2 ↔ (η₁ ⊓ η₂).l1Norm = 0 := by
  rw [l1Norm_symmDiff, h₁.l1Norm_sub_eq_two_sub_two_mul_inf h₂]
  constructor <;> intro h <;> linarith

/-- For finitely supported probability measures $\eta_1, \eta_2$, $\eta_1 \sqcap \eta_2 = 0$ if
and only if $\mathrm{supp}(\eta_1)$ and $\mathrm{supp}(\eta_2)$ are disjoint. -/
theorem IsProbMeasure.inf_eq_zero_iff_disjoint_support {η₁ η₂ : X →₀ ℝ}
    (h₁ : η₁.IsProbMeasure) (h₂ : η₂.IsProbMeasure) :
    η₁ ⊓ η₂ = 0 ↔ Disjoint η₁.support η₂.support := by
  rw [Finset.disjoint_left]
  simp only [Finsupp.ext_iff, FunLike.coe_zero, Pi.zero_apply, Finsupp.inf_apply,
    Finsupp.mem_support_iff, not_not]
  refine ⟨fun h a ha ↦ ?_, fun h a ↦ ?_⟩
  · rcases le_total (η₁ a) (η₂ a) with hle | hle
    · exact absurd ((inf_eq_left.2 hle).symm.trans (h a)) ha
    · exact (inf_eq_right.2 hle).symm.trans (h a)
  · by_cases ha : η₁ a = 0
    · exact le_antisymm (ha ▸ inf_le_left) (le_inf (h₁.nonneg a) (h₂.nonneg a))
    · exact le_antisymm (h ha ▸ inf_le_right) (le_inf (h₁.nonneg a) (h₂.nonneg a))

/-- For finitely supported probability measures $\eta_1, \eta_2$, $\|\eta_1 \sqcap \eta_2\|_1 = 0$
if and only if $\mathrm{supp}(\eta_1)$ and $\mathrm{supp}(\eta_2)$ are disjoint. -/
theorem IsProbMeasure.l1Norm_inf_eq_zero_iff_disjoint_support {η₁ η₂ : X →₀ ℝ}
    (h₁ : η₁.IsProbMeasure) (h₂ : η₂.IsProbMeasure) :
    (η₁ ⊓ η₂).l1Norm = 0 ↔ Disjoint η₁.support η₂.support :=
  (l1Norm_inf_eq_zero_iff η₁ η₂).trans (h₁.inf_eq_zero_iff_disjoint_support h₂)

/-- For finitely supported probability measures $\eta_1, \eta_2$,
$\|\eta_1 \Delta \eta_2\|_1 = 2$ if and only if $\mathrm{supp}(\eta_1)$ and
$\mathrm{supp}(\eta_2)$ are disjoint. -/
theorem IsProbMeasure.l1Norm_symmDiff_eq_two_iff_disjoint_support {η₁ η₂ : X →₀ ℝ}
    (h₁ : η₁.IsProbMeasure) (h₂ : η₂.IsProbMeasure) :
    (η₁.symmDiff η₂).l1Norm = 2 ↔ Disjoint η₁.support η₂.support :=
  (h₁.l1Norm_symmDiff_eq_two_iff_l1Norm_inf_eq_zero h₂).trans
    (h₁.l1Norm_inf_eq_zero_iff_disjoint_support h₂)

/-- Bundled 3-way equivalence for finitely supported probability measures $\eta_1, \eta_2$:
(i) $\|\eta_1 \Delta \eta_2\|_1 = 2$,
(ii) $\|\eta_1 \sqcap \eta_2\|_1 = 0$, and
(iii) $\mathrm{supp}(\eta_1)$ and $\mathrm{supp}(\eta_2)$ are disjoint. -/
theorem IsProbMeasure.tfae_l1Norm_symmDiff_eq_two {η₁ η₂ : X →₀ ℝ}
    (h₁ : η₁.IsProbMeasure) (h₂ : η₂.IsProbMeasure) :
    [(η₁.symmDiff η₂).l1Norm = 2,
      (η₁ ⊓ η₂).l1Norm = 0,
      Disjoint η₁.support η₂.support].TFAE := by
  tfae_have 1 ↔ 2 := h₁.l1Norm_symmDiff_eq_two_iff_l1Norm_inf_eq_zero h₂
  tfae_have 2 ↔ 3 := h₁.l1Norm_inf_eq_zero_iff_disjoint_support h₂
  tfae_finish

end Finsupp
