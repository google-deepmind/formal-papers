module

public import PaperLib.NumericalAnalysis.Approximation.Subdivision.Laurent
public import PaperLib.NumericalAnalysis.Approximation.Subdivision.CardinalBSpline
public import TauCeti.Algebra.Group.BackwardDiff

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Stationary Binary Subdivision Schemes and Uniform Convergence

Operator-theoretic and uniform convergence theory of stationary univariate binary subdivision
schemes $(S_a f)_i = \sum_{j \in \mathbb{Z}} a_{i - 2j} f_j$ with finitely supported real masks
$a : \mathbb{Z} \to \mathbb{R}$, covering operator algebraic identities, dyadic kernel expansion,
backward difference schemes (via `TauCeti.bwdDiff`), uniform convergence
(`PaperLib.Subdivision.IsConvergentScheme`), necessary and sufficient convergence conditions,
cardinal B-spline convergence ($d \ge 1$), and degree-$0$ Haar sharpness.

## Main declarations

* `PaperLib.Subdivision.subdivisionStep`, `PaperLib.Subdivision.subdivisionStep_def`,
  `PaperLib.Subdivision.subdivisionStep_eq_sum`, `PaperLib.Subdivision.subdivisionStep_zero`,
  `PaperLib.Subdivision.subdivisionStep_add`, `PaperLib.Subdivision.subdivisionStep_smul`,
  `PaperLib.Subdivision.subdivisionStep_nonneg`,
  `PaperLib.Subdivision.memℓp_infty_subdivisionStep`,
  `PaperLib.Subdivision.ofSeq_subdivisionStep_eq`
* `PaperLib.Subdivision.subdivisionIter`, `PaperLib.Subdivision.subdivisionIter_def`,
  `PaperLib.Subdivision.subdivisionIter_zero`, `PaperLib.Subdivision.subdivisionIter_succ`,
  `PaperLib.Subdivision.subdivisionIter_succ'`, `PaperLib.Subdivision.subdivisionIter_add`,
  `PaperLib.Subdivision.subdivisionIter_smul`, `PaperLib.Subdivision.subdivisionIter_nonneg`,
  `PaperLib.Subdivision.memℓp_infty_subdivisionIter`,
  `PaperLib.Subdivision.memℓp_infty_backwardDiff`, `PaperLib.Subdivision.backwardDiffLp`,
  `PaperLib.Subdivision.backwardDiffLp_apply`
* `PaperLib.Subdivision.subdivisionIter_eq_tsum_kernel`,
  `PaperLib.Subdivision.support_subdivisionIter_delta_subset`,
  `PaperLib.Subdivision.finite_support_subdivisionIter_delta`
* `PaperLib.Subdivision.backwardDiff_subdivisionStep_eq`,
  `PaperLib.Subdivision.backwardDiff_subdivisionIter_eq`,
  `PaperLib.Subdivision.monotone_subdivisionIter`,
  `PaperLib.Subdivision.backwardDiff_subdivisionStep_norm_le`,
  `PaperLib.Subdivision.backwardDiff_subdivisionIter_norm_le`
* `PaperLib.Subdivision.IsConvergentScheme`, `PaperLib.Subdivision.isConvergentScheme_def`,
  `PaperLib.Subdivision.IsConvergentScheme.unique_limit`,
  `PaperLib.Subdivision.IsConvergentScheme.support_subset_Ioo_of_mask_subset`,
  `PaperLib.Subdivision.IsConvergentScheme.hasCompactSupport`,
  `PaperLib.Subdivision.IsConvergentScheme.limit_eq_tsum`,
  `PaperLib.Subdivision.IsConvergentScheme.two_scale_refinable`,
  `PaperLib.Subdivision.IsConvergentScheme.mask_support_subset_of_support_subset`,
  `PaperLib.Subdivision.IsConvergentScheme.even_odd_sum_one`,
  `PaperLib.Subdivision.IsConvergentScheme.laurentEval_one_eq_two`,
  `PaperLib.Subdivision.IsConvergentScheme.laurentEval_neg_one_eq_zero`,
  `PaperLib.Subdivision.IsConvergentScheme.existsUnique_diffMask`,
  `PaperLib.Subdivision.IsConvergentScheme.tsum_shift_eq_one`,
  `PaperLib.Subdivision.IsConvergentScheme.monotone_limit`
* `PaperLib.Subdivision.isConvergentScheme_cardinalBSpline`,
  `PaperLib.Subdivision.not_isConvergentScheme_cardinalBSpline_zero`

## References

* A. S. Cavaretta, W. Dahmen, and C. A. Micchelli, *Stationary subdivision*,
  Mem. Amer. Math. Soc. **93** (1991), no. 453, DOI: `10.1090/memo/0453`.
* N. Dyn, *Subdivision Schemes in Computer-Aided Geometric Design*, in *Advances in Numerical
  Analysis, Vol. II*, Oxford Univ. Press, 1992, pp. 36–104,
  DOI: `10.1093/oso/9780198534396.003.0002`.
* N. Dyn and D. Levin, *Subdivision schemes in geometric modelling*, Acta Numer. **11** (2002),
  73–144, DOI: `10.1017/s0962492902000028`.
* C. Conti and K. Hormann, *Polynomial reproduction for univariate subdivision schemes of any
  arity*, J. Approx. Theory **163** (2010), 413–437, DOI: `10.1016/j.jat.2010.11.002`.
* I. J. Schoenberg, *Cardinal Spline Interpolation*, SIAM, 1973, DOI: `10.1137/1.9781611970555`.
* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Springer, 1993,
  DOI: `10.1007/978-3-662-02888-9`.

All results are proved under standard Lean axioms.
* Sergio López-Ureña, *Activation functions enabling the addition of neurons and layers without
  altering outcomes*, arXiv:2410.12625 (2024) (source licensed under CC BY 4.0).
-/

public section

open Finset Function
open scoped ENNReal LaurentPolynomial

namespace PaperLib.Subdivision

open _root_.LaurentPolynomial (T)

private lemma tsum_eq_sum_of_supp {f : ℤ → ℝ} {s : Finset ℤ} (hf : ∀ x, f x ≠ 0 → x ∈ s) :
    (∑' x : ℤ, f x) = ∑ x ∈ s, f x :=
  tsum_eq_sum fun x hx ↦ by_contra fun hne ↦ hx (hf x hne)

private lemma tsum_mul_tsum_swap {f : ℤ → ℝ} {g : ℤ → ℤ → ℝ} {S T : Finset ℤ}
    (hf : ∀ j, f j ≠ 0 → j ∈ S) (hg : ∀ j ∈ S, ∀ l, g j l ≠ 0 → l ∈ T) :
    (∑' j : ℤ, f j * ∑' l : ℤ, g j l) = ∑' l : ℤ, ∑' j : ℤ, f j * g j l := by
  rw [tsum_eq_sum_of_supp fun j hne ↦ hf j (left_ne_zero_of_mul hne),
    tsum_eq_sum_of_supp (s := T) fun l hne ↦ by
      by_contra hl; apply hne
      rw [tsum_eq_sum_of_supp fun j hj ↦ hf j (left_ne_zero_of_mul hj)]
      exact Finset.sum_eq_zero fun j hj ↦ by
        rw [show g j l = 0 by by_contra h0; exact hl (hg j hj l h0), mul_zero]]
  rw [Finset.sum_congr rfl fun j hj ↦ by rw [tsum_eq_sum_of_supp (hg j hj), Finset.mul_sum],
    Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦
    (tsum_eq_sum_of_supp fun j hne ↦ hf j (left_ne_zero_of_mul hne)).symm

private lemma two_zpow_neg_mul_zpow (k : ℕ) : (2 : ℝ) ^ (-(k : ℤ)) * (2 : ℝ) ^ (k : ℤ) = 1 := by
  rw [← zpow_add₀ two_ne_zero, neg_add_cancel, zpow_zero]

private lemma two_zpow_mul_neg (k : ℕ) : (2 : ℝ) ^ (k : ℤ) * (2 : ℝ) ^ (-(k : ℤ)) = 1 := by
  rw [← zpow_add₀ two_ne_zero, add_neg_cancel, zpow_zero]

private lemma two_zpow_neg_mul_sub_one (k : ℕ) (c : ℝ) :
    (2 : ℝ) ^ (-(k : ℤ)) * (((2 : ℝ) ^ k - 1) * c) = c - (2 : ℝ) ^ (-(k : ℤ)) * c := by
  rw [← zpow_natCast (2 : ℝ) k]
  calc (2 : ℝ) ^ (-(k : ℤ)) * (((2 : ℝ) ^ (k : ℤ) - 1) * c)
      = ((2 : ℝ) ^ (-(k : ℤ)) * (2 : ℝ) ^ (k : ℤ)) * c - (2 : ℝ) ^ (-(k : ℤ)) * c := by ring
    _ = c - (2 : ℝ) ^ (-(k : ℤ)) * c := by rw [two_zpow_neg_mul_zpow, one_mul]

/-! ### 1. Subdivision operator, iteration, and backward difference -/

section Operators

/-- Single stationary binary subdivision step $(S_a f)_i = \sum_{j \in \mathbb{Z}} a_{i - 2j} f_j$
for a real mask `a : ℤ → ℝ` and bilateral sequence `f : ℤ → ℝ`. -/
noncomputable def subdivisionStep (a : ℤ → ℝ) (f : ℤ → ℝ) (i : ℤ) : ℝ :=
  ∑' j : ℤ, a (i - 2 * j) * f j

/-- Definitional unfolding of `PaperLib.Subdivision.subdivisionStep`. -/
theorem subdivisionStep_def (a f : ℤ → ℝ) (i : ℤ) :
    subdivisionStep a f i = ∑' j : ℤ, a (i - 2 * j) * f j := by rfl

/-- Finite-sum formula for `subdivisionStep a f i` over any `Finset` containing all indices `j`
with `a (i - 2 * j) ≠ 0`. -/
theorem subdivisionStep_eq_sum (a f : ℤ → ℝ) (i : ℤ) {F : Finset ℤ}
    (hF : ∀ j, a (i - 2 * j) ≠ 0 → j ∈ F) :
    subdivisionStep a f i = ∑ j ∈ F, a (i - 2 * j) * f j :=
  tsum_eq_sum_of_supp fun j hne ↦ hF j (left_ne_zero_of_mul hne)

private noncomputable def activeStepFinset {a : ℤ → ℝ} (ha : (Function.support a).Finite)
    (i : ℤ) : Finset ℤ := ha.toFinset.image fun k ↦ (i - k) / 2

private lemma mem_activeStepFinset {a : ℤ → ℝ} (ha : (Function.support a).Finite)
    {i j : ℤ} (hne : a (i - 2 * j) ≠ 0) : j ∈ activeStepFinset ha i :=
  Finset.mem_image.mpr ⟨i - 2 * j, ha.mem_toFinset.mpr hne, by omega⟩

/-- Subdivision of the zero sequence is zero. -/
@[simp, grind =] theorem subdivisionStep_zero (a : ℤ → ℝ) : subdivisionStep a 0 = 0 := by
  ext i; simp [subdivisionStep_def]

/-- Additivity of `subdivisionStep a` for a finitely supported mask `a`. -/
@[simp, grind =]
theorem subdivisionStep_add {a : ℤ → ℝ} (ha : (Function.support a).Finite) (f g : ℤ → ℝ) :
    subdivisionStep a (f + g) = subdivisionStep a f + subdivisionStep a g := by
  ext i; let F := activeStepFinset ha i
  have hF : ∀ j, a (i - 2 * j) ≠ 0 → j ∈ F := fun _ hne ↦ mem_activeStepFinset ha hne
  simp only [Pi.add_apply]; rw [subdivisionStep_eq_sum a (f + g) i hF,
    subdivisionStep_eq_sum a f i hF, subdivisionStep_eq_sum a g i hF, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ mul_add _ _ _

/-- Scalar homogeneity of `subdivisionStep a` for a finitely supported mask `a`. -/
@[simp, grind =]
theorem subdivisionStep_smul {a : ℤ → ℝ} (ha : (Function.support a).Finite) (c : ℝ) (f : ℤ → ℝ) :
    subdivisionStep a (c • f) = c • subdivisionStep a f := by
  ext i; let F := activeStepFinset ha i
  have hF : ∀ j, a (i - 2 * j) ≠ 0 → j ∈ F := fun _ hne ↦ mem_activeStepFinset ha hne
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [subdivisionStep_eq_sum a (c • f) i hF, subdivisionStep_eq_sum a f i hF, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [Pi.smul_apply, smul_eq_mul]; ring

/-- Nonnegativity preservation of `subdivisionStep a` when `0 ≤ a` and `0 ≤ f`. -/
theorem subdivisionStep_nonneg {a f : ℤ → ℝ} (ha : ∀ l, 0 ≤ a l) (hf : ∀ j, 0 ≤ f j) (i : ℤ) :
    0 ≤ subdivisionStep a f i := tsum_nonneg fun j ↦ mul_nonneg (ha (i - 2 * j)) (hf j)

/-- Identification of `PaperLib.Subdivision.BilateralSeries.ofSeq (subdivisionStep a f)` with
upsampled Cauchy convolution
`(PaperLib.LaurentPolynomial.ofMask a ha) •`
`(PaperLib.Subdivision.BilateralSeries.ofSeq f).compSq`. -/
theorem ofSeq_subdivisionStep_eq {a : ℤ → ℝ} (ha : (Function.support a).Finite) (f : ℤ → ℝ) :
    BilateralSeries.ofSeq (subdivisionStep a f) =
      (LaurentPolynomial.ofMask a ha) • (BilateralSeries.ofSeq f).compSq := by
  ext i; rw [BilateralSeries.ofSeq_coeff, subdivisionStep_def,
    BilateralSeries.smul_compSq_coeff_eq_tsum]
  exact tsum_congr fun j ↦ by
    rw [BilateralSeries.ofSeq_coeff, LaurentPolynomial.coeff_ofMask, mul_comm]

/-- Boundedness preservation `Memℓp (subdivisionStep a f) ∞` for a finitely supported mask `a`. -/
theorem memℓp_infty_subdivisionStep {a : ℤ → ℝ} (ha : (Function.support a).Finite)
    {f : ℤ → ℝ} (hf : Memℓp f ∞) : Memℓp (subdivisionStep a f) ∞ := by
  let c : lp (fun _ : ℤ ↦ ℝ) ∞ := ⟨f, hf⟩
  have hmem := BilateralSeries.memℓp_infty_smul_compSq_ofLp (LaurentPolynomial.ofMask a ha) c
  have heq : ((LaurentPolynomial.ofMask a ha) • (BilateralSeries.ofLp c).compSq).coeff =
      subdivisionStep a f := by
    ext i; rw [BilateralSeries.ofMask_smul_compSq_ofLp_coeff, subdivisionStep_def]
    exact tsum_congr fun j ↦ mul_comm (c j) (a (i - 2 * j))
  rwa [heq] at hmem

/-- `k`-fold iterate $S_a^k f$ of the stationary binary subdivision operator `subdivisionStep a`. -/
noncomputable def subdivisionIter (a : ℤ → ℝ) (k : ℕ) (f : ℤ → ℝ) : ℤ → ℝ :=
  (subdivisionStep a)^[k] f

/-- Definitional unfolding of `PaperLib.Subdivision.subdivisionIter`. -/
theorem subdivisionIter_def (a : ℤ → ℝ) (k : ℕ) (f : ℤ → ℝ) :
    subdivisionIter a k f = (subdivisionStep a)^[k] f := by rfl

@[simp, grind =]
theorem subdivisionIter_zero (a : ℤ → ℝ) (f : ℤ → ℝ) : subdivisionIter a 0 f = f := by rfl

@[simp, grind =]
theorem subdivisionIter_succ (a : ℤ → ℝ) (k : ℕ) (f : ℤ → ℝ) :
    subdivisionIter a (k + 1) f = subdivisionStep a (subdivisionIter a k f) :=
  Function.iterate_succ_apply' (subdivisionStep a) k f

/-- Forward recurrence `subdivisionIter a (k + 1) f = subdivisionIter a k (subdivisionStep a f)`. -/
theorem subdivisionIter_succ' (a : ℤ → ℝ) (k : ℕ) (f : ℤ → ℝ) :
    subdivisionIter a (k + 1) f = subdivisionIter a k (subdivisionStep a f) :=
  Function.iterate_succ_apply (subdivisionStep a) k f

/-- Additivity of `subdivisionIter a k` for a finitely supported mask `a`. -/
theorem subdivisionIter_add {a : ℤ → ℝ} (ha : (Function.support a).Finite) (k : ℕ)
    (f g : ℤ → ℝ) :
    subdivisionIter a k (f + g) = subdivisionIter a k f + subdivisionIter a k g := by
  induction k with
  | zero => rfl
  | succ k ih => rw [subdivisionIter_succ, ih, subdivisionStep_add ha, ← subdivisionIter_succ,
      ← subdivisionIter_succ]

/-- Scalar homogeneity of `subdivisionIter a k` for a finitely supported mask `a`. -/
theorem subdivisionIter_smul {a : ℤ → ℝ} (ha : (Function.support a).Finite) (k : ℕ)
    (c : ℝ) (f : ℤ → ℝ) : subdivisionIter a k (c • f) = c • subdivisionIter a k f := by
  induction k with
  | zero => rfl
  | succ k ih => rw [subdivisionIter_succ, ih, subdivisionStep_smul ha, ← subdivisionIter_succ]

/-- Nonnegativity preservation of `subdivisionIter a k` when `0 ≤ a` and `0 ≤ f`. -/
theorem subdivisionIter_nonneg {a f : ℤ → ℝ} (ha : ∀ l, 0 ≤ a l) (hf : ∀ j, 0 ≤ f j)
    (k : ℕ) (i : ℤ) : 0 ≤ subdivisionIter a k f i := by
  induction k generalizing i with
  | zero => exact hf i
  | succ k ih => rw [subdivisionIter_succ]; exact subdivisionStep_nonneg ha ih i

/-- Boundedness preservation `Memℓp (subdivisionIter a k f) ∞` for a finitely supported mask `a`. -/
theorem memℓp_infty_subdivisionIter {a : ℤ → ℝ} (ha : (Function.support a).Finite)
    {f : ℤ → ℝ} (hf : Memℓp f ∞) (k : ℕ) : Memℓp (subdivisionIter a k f) ∞ := by
  induction k with
  | zero => exact hf
  | succ k ih => rw [subdivisionIter_succ]; exact memℓp_infty_subdivisionStep ha ih

/-- `TauCeti.bwdDiff 1` preserves `ℓ^∞(ℤ)` membership. -/
theorem memℓp_infty_backwardDiff {f : ℤ → ℝ} (hf : Memℓp f ∞) :
    Memℓp (TauCeti.bwdDiff (1 : ℤ) f) ∞ := by
  let c : lp (fun _ : ℤ ↦ ℝ) ∞ := ⟨f, hf⟩
  rw [memℓp_infty_iff]; refine ⟨2 * ‖c‖, ?_⟩; rintro _ ⟨i, rfl⟩
  dsimp only; rw [TauCeti.bwdDiff_apply, Real.norm_eq_abs]
  calc |f i - f (i - 1)| ≤ |f i| + |f (i - 1)| := abs_sub _ _
    _ ≤ ‖c‖ + ‖c‖ := add_le_add (lp.norm_apply_le_norm ENNReal.top_ne_zero c i)
        (lp.norm_apply_le_norm ENNReal.top_ne_zero c (i - 1))
    _ = 2 * ‖c‖ := by ring

/-- Bundled backward difference `backwardDiffLp` on `lp (fun _ : ℤ ↦ ℝ) ∞`. -/
noncomputable def backwardDiffLp (f : lp (fun _ : ℤ ↦ ℝ) ∞) : lp (fun _ : ℤ ↦ ℝ) ∞ :=
  ⟨TauCeti.bwdDiff (1 : ℤ) (f : ℤ → ℝ), memℓp_infty_backwardDiff (lp.memℓp f)⟩

@[simp, grind =]
theorem backwardDiffLp_apply (f : lp (fun _ : ℤ ↦ ℝ) ∞) (i : ℤ) :
    backwardDiffLp f i = TauCeti.bwdDiff (1 : ℤ) (f : ℤ → ℝ) i := by rfl

end Operators

/-! ### 2. Dyadic kernel expansion and finite support propagation -/

section KernelAndSupport

private lemma exists_mask_Icc_bounds {a : ℤ → ℝ} (ha : (Function.support a).Finite) :
    ∃ L R : ℤ, Function.support a ⊆ Set.Icc L R := by
  rcases ha.toFinset.eq_empty_or_nonempty with hemp | hne
  · exact ⟨0, 0, fun l hl ↦ by
      have : l ∈ ha.toFinset := ha.mem_toFinset.mpr hl; rw [hemp] at this; simp at this⟩
  · exact ⟨ha.toFinset.min' hne, ha.toFinset.max' hne, fun l hl ↦
      ⟨Finset.min'_le _ _ (ha.mem_toFinset.mpr hl), Finset.le_max' _ _ (ha.mem_toFinset.mpr hl)⟩⟩

/-- Affine support propagation under `k`-fold subdivision of the unit impulse `Pi.single 0 1`:
if `Function.support a ⊆ Set.Icc L R`, then
`Function.support (subdivisionIter a k (Pi.single 0 1))` is contained in
`Set.Icc ((2 ^ k - 1) * L) ((2 ^ k - 1) * R)`. -/
theorem support_subdivisionIter_delta_subset {a : ℤ → ℝ} {L R : ℤ}
    (hsupp : Function.support a ⊆ Set.Icc L R) (k : ℕ) :
    Function.support (subdivisionIter a k (Pi.single 0 1)) ⊆
      Set.Icc ((2 ^ k - 1) * L) ((2 ^ k - 1) * R) := by
  induction k with
  | zero =>
    intro i hi; rw [Function.mem_support, subdivisionIter_zero, Pi.single_apply] at hi
    have hi0 : i = 0 := by by_contra hne; exact hi (ite_eq_right hne)
    subst hi0; simp
  | succ k ih =>
    intro i hi; rw [Function.mem_support, subdivisionIter_succ, subdivisionStep_def] at hi
    obtain ⟨j, hj⟩ : ∃ j : ℤ, a (i - 2 * j) * subdivisionIter a k (Pi.single 0 1) j ≠ 0 := by
      by_contra hall; push Not at hall; exact hi (by simp_rw [hall]; exact tsum_zero)
    have ha_mem := hsupp (left_ne_zero_of_mul hj); have hd_mem := ih (right_ne_zero_of_mul hj)
    rw [Set.mem_Icc] at ha_mem hd_mem ⊢; have hpow : (2 : ℤ) ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
    rw [show (2 ^ (k + 1) - 1) * L = L + 2 * ((2 ^ k - 1) * L) by rw [hpow]; ring,
      show (2 ^ (k + 1) - 1) * R = R + 2 * ((2 ^ k - 1) * R) by rw [hpow]; ring]; omega

/-- Finiteness of `Function.support (subdivisionIter a k (Pi.single 0 1))` for every `k : ℕ` when
`a` has finite support. -/
theorem finite_support_subdivisionIter_delta {a : ℤ → ℝ} (ha : (Function.support a).Finite)
    (k : ℕ) : (Function.support (subdivisionIter a k (Pi.single 0 1))).Finite := by
  obtain ⟨L, R, hsupp⟩ := exists_mask_Icc_bounds ha
  exact (Set.finite_Icc _ _).subset (support_subdivisionIter_delta_subset hsupp k)

/-- **Dyadic kernel expansion**: `(subdivisionIter a k f) i` expands as the discrete convolution of
`f` against the `k`-step fundamental kernel `subdivisionIter a k (Pi.single 0 1)` at scale
`2^k`. -/
theorem subdivisionIter_eq_tsum_kernel {a : ℤ → ℝ} (ha : (Function.support a).Finite)
    (k : ℕ) (f : ℤ → ℝ) (i : ℤ) :
    (subdivisionIter a k f) i =
      ∑' l : ℤ, subdivisionIter a k (Pi.single 0 1) (i - 2 ^ k * l) * f l := by
  induction k generalizing f i with
  | zero =>
    rw [subdivisionIter_zero, tsum_eq_single i]
    · simp
    · intro l hl
      rw [subdivisionIter_zero, Pi.single_eq_of_ne (by rw [pow_zero, one_mul]; omega), zero_mul]
  | succ k ih =>
    have hdk := finite_support_subdivisionIter_delta ha k
    let Fj : Finset ℤ := activeStepFinset ha i
    let Fl : Finset ℤ := Fj.biUnion fun j ↦ hdk.toFinset.image fun m ↦ (j - m) / 2 ^ k
    rw [subdivisionIter_succ, subdivisionStep_def]; simp_rw [ih f]
    rw [tsum_mul_tsum_swap (S := Fj) (T := Fl)
      (fun _ hne ↦ mem_activeStepFinset ha hne) (fun j hj l hl ↦
        Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_image.mpr
          ⟨j - 2 ^ k * l, hdk.mem_toFinset.mpr (left_ne_zero_of_mul hl), by
            have hpos : (0 : ℤ) < 2 ^ k := by positivity
            rw [show j - (j - 2 ^ k * l) = 2 ^ k * l by omega,
              Int.mul_ediv_cancel_left l hpos.ne']⟩⟩)]
    refine tsum_congr fun l ↦ ?_
    simp_rw [← mul_assoc]; rw [tsum_mul_right]; congr 1
    rw [subdivisionIter_succ, subdivisionStep_def]
    refine (tsum_congr fun j : ℤ ↦ ?_).trans
      (Equiv.tsum_eq (Equiv.subRight ((2 : ℤ) ^ k * l)) fun j ↦
        a (i - 2 ^ (k + 1) * l - 2 * j) * subdivisionIter a k (Pi.single 0 1) j)
    simp only [Equiv.subRight_apply]; congr 2; rw [pow_succ' 2 k]; ring

end KernelAndSupport

/-! ### 3. Backward difference scheme, monotonicity, and contraction bound -/

section DifferenceScheme

/-- **Difference scheme intertwining identity**: whenever
`PaperLib.LaurentPolynomial.ofMask a ha = (1 + T 1) * PaperLib.LaurentPolynomial.ofMask b hb`,
the backward difference satisfies
`TauCeti.bwdDiff 1 (subdivisionStep a f) = subdivisionStep b (TauCeti.bwdDiff 1 f)` for every
`f : ℤ → ℝ`. -/
theorem backwardDiff_subdivisionStep_eq {a b : ℤ → ℝ}
    (ha : (Function.support a).Finite) (hb : (Function.support b).Finite)
    (hab : LaurentPolynomial.ofMask a ha = (1 + T 1) * LaurentPolynomial.ofMask b hb)
    (f : ℤ → ℝ) :
    TauCeti.bwdDiff (1 : ℤ) (subdivisionStep a f) =
      subdivisionStep b (TauCeti.bwdDiff (1 : ℤ) f) := by
  ext i
  have ha_coeff : ∀ m : ℤ, a m = b m + b (m - 1) := fun m ↦ by
    simpa [LaurentPolynomial.mul_one_add_T_coeff] using
      congrArg (fun p : ℝ[T;T⁻¹] ↦ p.coeff m) hab
  let F : Finset ℤ := activeStepFinset hb i ∪ activeStepFinset hb (i - 1) ∪
    (activeStepFinset hb i).image (fun r ↦ r - 1)
  have hFb : ∀ m, b (i - 2 * m) ≠ 0 → m ∈ F := fun m hm ↦
    Finset.mem_union_left _ (Finset.mem_union_left _ (mem_activeStepFinset hb hm))
  have hFb_shift : ∀ m, b (i - 2 * m - 1) ≠ 0 → m ∈ F := fun m hm ↦
    Finset.mem_union_left _ (Finset.mem_union_right _
      (mem_activeStepFinset hb (by convert hm using 2; omega)))
  have hFb_prev : ∀ m, b (i - 2 * (m + 1)) ≠ 0 → m ∈ F := fun m hm ↦
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m + 1, mem_activeStepFinset hb hm, by omega⟩)
  rw [TauCeti.bwdDiff_apply,
    subdivisionStep_eq_sum a f i (fun m hm ↦ by
      rw [ha_coeff] at hm; rcases ne_or_eq (b (i - 2 * m)) 0 with h1 | h1
      · exact hFb m h1
      · rw [h1, zero_add] at hm; exact hFb_shift m hm),
    subdivisionStep_eq_sum a f (i - 1) (fun m hm ↦ by
      rw [ha_coeff] at hm; rcases ne_or_eq (b (i - 1 - 2 * m)) 0 with h1 | h1
      · exact hFb_shift m (by convert h1 using 2; omega)
      · rw [h1, zero_add] at hm; exact hFb_prev m (by convert hm using 2; omega)),
    subdivisionStep_eq_sum b (TauCeti.bwdDiff (1 : ℤ) f) i hFb]
  have hsplit1 : ∑ m ∈ F, a (i - 2 * m) * f m =
      (∑ m ∈ F, b (i - 2 * m) * f m) + (∑ m ∈ F, b (i - 2 * m - 1) * f m) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun m _ ↦ by rw [ha_coeff, add_mul]
  have hsplit2 : ∑ m ∈ F, a (i - 1 - 2 * m) * f m =
      (∑ m ∈ F, b (i - 2 * m - 1) * f m) + (∑ m ∈ F, b (i - 2 * (m + 1)) * f m) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [show i - 1 - 2 * m = i - 2 * m - 1 by omega, ha_coeff,
      show i - 2 * m - 1 - 1 = i - 2 * (m + 1) by omega, add_mul]
  have hshift : ∑ m ∈ F, b (i - 2 * (m + 1)) * f m = ∑ m ∈ F, b (i - 2 * m) * f (m - 1) := by
    rw [← Finset.sum_subset (Finset.filter_subset (fun m ↦ b (i - 2 * (m + 1)) ≠ 0) F)
        (fun m hm hnot ↦ by
          simp only [Finset.mem_filter, hm, true_and, not_not] at hnot; rw [hnot, zero_mul]),
      ← Finset.sum_subset (Finset.filter_subset (fun m ↦ b (i - 2 * m) ≠ 0) F)
        (fun m hm hnot ↦ by
          simp only [Finset.mem_filter, hm, true_and, not_not] at hnot; rw [hnot, zero_mul])]
    refine Finset.sum_bij' (fun m _ ↦ m + 1) (fun n _ ↦ n - 1)
      (fun m hm ↦ by simp only [Finset.mem_filter] at hm ⊢; exact ⟨hFb (m + 1) hm.2, hm.2⟩)
      (fun n hn ↦ by
        simp only [Finset.mem_filter] at hn ⊢
        have hn' : b (i - 2 * (n - 1 + 1)) ≠ 0 := by rw [show n - 1 + 1 = n by omega]; exact hn.2
        exact ⟨hFb_prev (n - 1) hn', hn'⟩)
      (fun _ _ ↦ by omega) (fun _ _ ↦ by omega) (fun _ _ ↦ by simp)
  have hdiff : ∑ j ∈ F, b (i - 2 * j) * TauCeti.bwdDiff (1 : ℤ) f j =
      (∑ m ∈ F, b (i - 2 * m) * f m) - (∑ m ∈ F, b (i - 2 * m) * f (m - 1)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [TauCeti.bwdDiff_apply, mul_sub]
  linarith

/-- Iterated difference scheme intertwining identity
`TauCeti.bwdDiff 1 (subdivisionIter a k f) = subdivisionIter b k (TauCeti.bwdDiff 1 f)`. -/
theorem backwardDiff_subdivisionIter_eq {a b : ℤ → ℝ}
    (ha : (Function.support a).Finite) (hb : (Function.support b).Finite)
    (hab : LaurentPolynomial.ofMask a ha = (1 + T 1) * LaurentPolynomial.ofMask b hb)
    (k : ℕ) (f : ℤ → ℝ) :
    TauCeti.bwdDiff (1 : ℤ) (subdivisionIter a k f) =
      subdivisionIter b k (TauCeti.bwdDiff (1 : ℤ) f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [subdivisionIter_succ, backwardDiff_subdivisionStep_eq ha hb hab, ih, ← subdivisionIter_succ]

private lemma monotone_iff_backwardDiff_nonneg (g : ℤ → ℝ) :
    Monotone g ↔ ∀ i : ℤ, 0 ≤ TauCeti.bwdDiff (1 : ℤ) g i := by
  refine ⟨fun hg i ↦ by rw [TauCeti.bwdDiff_apply]; exact sub_nonneg.mpr (hg (by omega)),
    fun hd i j hij ↦ ?_⟩
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hij)
  have htrans : ∀ m : ℕ, g i ≤ g (i + (m : ℤ)) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have hstep := hd (i + (m : ℤ) + 1)
      rw [TauCeti.bwdDiff_apply, add_sub_cancel_right, sub_nonneg] at hstep
      rw [show i + ((m + 1 : ℕ) : ℤ) = i + (m : ℤ) + 1 by push_cast; ring]; exact ih.trans hstep
  rw [show j = i + (n : ℤ) by omega]; exact htrans n

/-- **Discrete monotonicity preservation**: if
`PaperLib.LaurentPolynomial.ofMask a ha = (1 + T 1) * PaperLib.LaurentPolynomial.ofMask b hb`
with `0 ≤ b` and `f : ℤ → ℝ` is monotone, then `subdivisionIter a k f` is monotone for every
`k : ℕ`. -/
theorem monotone_subdivisionIter {a b : ℤ → ℝ}
    (ha : (Function.support a).Finite) (hb : (Function.support b).Finite)
    (hab : LaurentPolynomial.ofMask a ha = (1 + T 1) * LaurentPolynomial.ofMask b hb)
    (hb_nonneg : ∀ l, 0 ≤ b l) {f : ℤ → ℝ} (hf : Monotone f) (k : ℕ) :
    Monotone (subdivisionIter a k f) := by
  rw [monotone_iff_backwardDiff_nonneg] at hf ⊢
  intro i; rw [backwardDiff_subdivisionIter_eq ha hb hab]
  exact subdivisionIter_nonneg hb_nonneg hf k i

private lemma subdivisionStep_const_one_eq_paritySum {b : ℤ → ℝ}
    (hb : (Function.support b).Finite) (i : ℤ) :
    subdivisionStep b (fun _ ↦ 1) i =
      if Even i then LaurentPolynomial.evenCoeffSum (LaurentPolynomial.ofMask b hb)
      else LaurentPolynomial.oddCoeffSum (LaurentPolynomial.ofMask b hb) := by
  rw [subdivisionStep_def]; simp only [mul_one]
  rcases Int.even_or_odd' i with ⟨m, rfl | rfl⟩
  · rw [ite_eq_left (even_two_mul m),
      LaurentPolynomial.evenCoeffSum_eq_tsum (R := ℝ) (LaurentPolynomial.ofMask b hb)]
    exact (tsum_congr fun j : ℤ ↦ by
      simp only [Equiv.subLeft_apply, LaurentPolynomial.coeff_ofMask]; congr 1; ring).trans
      (Equiv.tsum_eq (Equiv.subLeft m) fun j ↦ (LaurentPolynomial.ofMask b hb).coeff (2 * j))
  · rw [ite_eq_right (Int.not_even_iff_odd.mpr ⟨m, rfl⟩),
      LaurentPolynomial.oddCoeffSum_eq_tsum (R := ℝ) (LaurentPolynomial.ofMask b hb)]
    exact (tsum_congr fun j : ℤ ↦ by
      simp only [Equiv.subLeft_apply, LaurentPolynomial.coeff_ofMask]; congr 1; ring).trans
      (Equiv.tsum_eq (Equiv.subLeft m) fun j ↦ (LaurentPolynomial.ofMask b hb).coeff (2 * j + 1))

/-- **Single-step backward difference contraction bound**: when `0 ≤ b` and both parity sums of `b`
equal `1 / 2`,
`|TauCeti.bwdDiff 1 (subdivisionStep a f) i| ≤ (1 / 2) * ‖backwardDiffLp f‖`. -/
theorem backwardDiff_subdivisionStep_norm_le {a b : ℤ → ℝ}
    (ha : (Function.support a).Finite) (hb : (Function.support b).Finite)
    (hab : LaurentPolynomial.ofMask a ha = (1 + T 1) * LaurentPolynomial.ofMask b hb)
    (hb_nonneg : ∀ l, 0 ≤ b l)
    (hb_even : LaurentPolynomial.evenCoeffSum (LaurentPolynomial.ofMask b hb) = 1 / 2)
    (hb_odd : LaurentPolynomial.oddCoeffSum (LaurentPolynomial.ofMask b hb) = 1 / 2)
    (f : lp (fun _ : ℤ ↦ ℝ) ∞) (i : ℤ) :
    |TauCeti.bwdDiff (1 : ℤ) (subdivisionStep a f) i| ≤ (1 / 2) * ‖backwardDiffLp f‖ := by
  rw [backwardDiff_subdivisionStep_eq ha hb hab]
  let F := activeStepFinset hb i
  have hF : ∀ j, b (i - 2 * j) ≠ 0 → j ∈ F := fun _ hne ↦ mem_activeStepFinset hb hne
  rw [subdivisionStep_eq_sum b (TauCeti.bwdDiff (1 : ℤ) (f : ℤ → ℝ)) i hF]
  have hsum_half : ∑ j ∈ F, b (i - 2 * j) = 1 / 2 := by
    have h1 := subdivisionStep_eq_sum b (fun _ ↦ 1) i hF; simp only [mul_one] at h1
    rw [← h1, subdivisionStep_const_one_eq_paritySum hb i, hb_even, hb_odd]; split_ifs <;> rfl
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j ∈ F, |b (i - 2 * j) * TauCeti.bwdDiff (1 : ℤ) (f : ℤ → ℝ) j|
      ≤ ∑ j ∈ F, b (i - 2 * j) * ‖backwardDiffLp f‖ :=
        Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul, abs_of_nonneg (hb_nonneg _)]
          exact mul_le_mul_of_nonneg_left
            (lp.norm_apply_le_norm ENNReal.top_ne_zero (backwardDiffLp f) j) (hb_nonneg _)
    _ = (1 / 2) * ‖backwardDiffLp f‖ := by rw [← Finset.sum_mul, hsum_half]

/-- **Iterated backward difference contraction bound**:
`|TauCeti.bwdDiff 1 (subdivisionIter a k f) i| ≤ (1 / 2) ^ k * ‖backwardDiffLp f‖` for all
`k : ℕ`. -/
theorem backwardDiff_subdivisionIter_norm_le {a b : ℤ → ℝ}
    (ha : (Function.support a).Finite) (hb : (Function.support b).Finite)
    (hab : LaurentPolynomial.ofMask a ha = (1 + T 1) * LaurentPolynomial.ofMask b hb)
    (hb_nonneg : ∀ l, 0 ≤ b l)
    (hb_even : LaurentPolynomial.evenCoeffSum (LaurentPolynomial.ofMask b hb) = 1 / 2)
    (hb_odd : LaurentPolynomial.oddCoeffSum (LaurentPolynomial.ofMask b hb) = 1 / 2)
    (f : lp (fun _ : ℤ ↦ ℝ) ∞) (k : ℕ) (i : ℤ) :
    |TauCeti.bwdDiff (1 : ℤ) (subdivisionIter a k f) i| ≤ (1 / 2) ^ k * ‖backwardDiffLp f‖ := by
  induction k generalizing i with
  | zero =>
    rw [subdivisionIter_zero, pow_zero, one_mul]
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero (backwardDiffLp f) i
  | succ k ih =>
    let gk : lp (fun _ : ℤ ↦ ℝ) ∞ :=
      ⟨subdivisionIter a k f, memℓp_infty_subdivisionIter ha (lp.memℓp f) k⟩
    have hnorm_gk : ‖backwardDiffLp gk‖ ≤ (1 / 2) ^ k * ‖backwardDiffLp f‖ :=
      lp.norm_le_of_forall_le (by positivity) fun j ↦ ih j
    rw [subdivisionIter_succ]
    calc |TauCeti.bwdDiff (1 : ℤ) (subdivisionStep a gk) i|
        ≤ (1 / 2) * ‖backwardDiffLp gk‖ :=
          backwardDiff_subdivisionStep_norm_le ha hb hab hb_nonneg hb_even hb_odd gk i
      _ ≤ (1 / 2) ^ (k + 1) * ‖backwardDiffLp f‖ := by
          have := mul_le_mul_of_nonneg_left hnorm_gk (by positivity : (0 : ℝ) ≤ 1 / 2)
          linarith [show (1 / 2 : ℝ) * ((1 / 2) ^ k * ‖backwardDiffLp f‖) =
            (1 / 2) ^ (k + 1) * ‖backwardDiffLp f‖ by ring]

end DifferenceScheme

/-! ### 4. Uniform convergence of stationary binary subdivision schemes -/

section Convergence

/-- Uniform convergence predicate for a stationary binary subdivision scheme with mask `a : ℤ → ℝ`
and nontrivial continuous basic limit function `φ : ℝ → ℝ`. -/
def IsConvergentScheme (a : ℤ → ℝ) (φ : ℝ → ℝ) : Prop :=
  (Function.support a).Finite ∧ Continuous φ ∧ (∃ t₀ : ℝ, φ t₀ ≠ 0) ∧
    (∀ f₀ : lp (fun _ : ℤ ↦ ℝ) ∞, ∃ f_inf : ℝ → ℝ, Continuous f_inf ∧
      ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ i : ℤ,
        |subdivisionIter a k f₀ i - f_inf ((2 : ℝ) ^ (-(k : ℤ)) * (i : ℝ))| < ε) ∧
    (∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ i : ℤ,
      |subdivisionIter a k (Pi.single 0 1) i - φ ((2 : ℝ) ^ (-(k : ℤ)) * (i : ℝ))| < ε)

/-- Definitional unfolding of `PaperLib.Subdivision.IsConvergentScheme`. -/
theorem isConvergentScheme_def (a : ℤ → ℝ) (φ : ℝ → ℝ) :
    IsConvergentScheme a φ ↔
      (Function.support a).Finite ∧ Continuous φ ∧ (∃ t₀ : ℝ, φ t₀ ≠ 0) ∧
        (∀ f₀ : lp (fun _ : ℤ ↦ ℝ) ∞, ∃ f_inf : ℝ → ℝ, Continuous f_inf ∧
          ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ i : ℤ,
            |subdivisionIter a k f₀ i - f_inf ((2 : ℝ) ^ (-(k : ℤ)) * (i : ℝ))| < ε) ∧
        (∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ i : ℤ,
          |subdivisionIter a k (Pi.single 0 1) i - φ ((2 : ℝ) ^ (-(k : ℤ)) * (i : ℝ))| < ε) :=
  Iff.rfl

private lemma exists_two_zpow_neg_lt {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → (2 : ℝ) ^ (-(k : ℤ)) < δ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ); refine ⟨N + 1, fun k hk ↦ ?_⟩
  have hk_lt : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self
  have hN_le : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : N ≤ k)
  have h1 : 1 / δ < (2 : ℝ) ^ k := by linarith
  rw [zpow_neg, zpow_natCast, inv_lt_comm₀ (by positivity) hδ]; rwa [one_div] at h1

private lemma abs_dyadicFloor_sub_le (k : ℕ) (t : ℝ) :
    |(2 : ℝ) ^ (-(k : ℤ)) * (⌊(2 : ℝ) ^ (k : ℤ) * t⌋ : ℝ) - t| ≤ (2 : ℝ) ^ (-(k : ℤ)) := by
  have h2neg : (0 : ℝ) < (2 : ℝ) ^ (-(k : ℤ)) := by positivity
  have hfl := mul_le_mul_of_nonneg_left (Int.floor_le ((2 : ℝ) ^ (k : ℤ) * t)) h2neg.le
  have hlt := mul_le_mul_of_nonneg_left (Int.lt_floor_add_one ((2 : ℝ) ^ (k : ℤ) * t)).le h2neg.le
  rw [mul_add, mul_one, ← mul_assoc, two_zpow_neg_mul_zpow, one_mul] at hlt
  rw [← mul_assoc, two_zpow_neg_mul_zpow, one_mul] at hfl
  rw [abs_le]; constructor <;> linarith

private lemma tendsto_dyadicFloor_grid (t : ℝ) :
    Filter.Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ (-(k : ℤ)) * (⌊(2 : ℝ) ^ (k : ℤ) * t⌋ : ℝ))
      Filter.atTop (nhds t) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨K, hK⟩ := exists_two_zpow_neg_lt hε
  exact ⟨K, fun k hk ↦ (abs_dyadicFloor_sub_le k t).trans_lt (hK k hk)⟩

private lemma tendsto_dyadic_of_uniform {g : ℕ → ℤ → ℝ} {f : ℝ → ℝ} (hf_cont : Continuous f)
    {e : ℕ → ℤ}
    (hf_conv : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ i : ℤ,
      |g k i - f ((2 : ℝ) ^ (e k) * (i : ℝ))| < ε)
    {idx : ℕ → ℤ} {t : ℝ}
    (hidx : Filter.Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ (e k) * (idx k : ℝ))
      Filter.atTop (nhds t)) :
    Filter.Tendsto (fun k : ℕ ↦ g k (idx k)) Filter.atTop (nhds (f t)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ, hcont_δ⟩ :=
    Metric.continuousAt_iff.mp (hf_cont.continuousAt (x := t)) (ε / 2) (half_pos hε)
  obtain ⟨K₁, hK₁⟩ := hf_conv (ε / 2) (half_pos hε)
  obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp hidx δ hδ
  refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩; rw [Real.dist_eq]
  calc |g k (idx k) - f t|
      ≤ |g k (idx k) - f ((2 : ℝ) ^ (e k) * (idx k : ℝ))| +
          |f ((2 : ℝ) ^ (e k) * (idx k : ℝ)) - f t| := abs_sub_le _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hK₁ k ((le_max_left K₁ K₂).trans hk) (idx k))
        (by simpa [Real.dist_eq] using hcont_δ (hK₂ k ((le_max_right K₁ K₂).trans hk)))
    _ = ε := add_halves ε

private lemma tendsto_dyadicFloor_eval {g : ℕ → ℤ → ℝ} {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_conv : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ i : ℤ,
      |g k i - f ((2 : ℝ) ^ (-(k : ℤ)) * (i : ℝ))| < ε) (t : ℝ) :
    Filter.Tendsto (fun k : ℕ ↦ g k ⌊(2 : ℝ) ^ (k : ℤ) * t⌋) Filter.atTop (nhds (f t)) :=
  tendsto_dyadic_of_uniform (e := fun k ↦ -(k : ℤ)) hf_cont hf_conv (tendsto_dyadicFloor_grid t)

private lemma tendsto_finset_sum_atTop {ι : Type*} (s : Finset ι) (u : ι → ℕ → ℝ) (l : ι → ℝ)
    (hu : ∀ i ∈ s, Filter.Tendsto (u i) Filter.atTop (nhds (l i))) :
    Filter.Tendsto (fun k : ℕ ↦ ∑ i ∈ s, u i k) Filter.atTop (nhds (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hu a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))

/-- **Uniqueness of continuous limit functions**: if `f₁` and `f₂` are both continuous limits on
dyadic grids of `subdivisionIter a k f₀`, then `f₁ = f₂`. -/
theorem IsConvergentScheme.unique_limit {a : ℤ → ℝ} {φ : ℝ → ℝ} (_h : IsConvergentScheme a φ)
    {f₀ : lp (fun _ : ℤ ↦ ℝ) ∞} {f₁ f₂ : ℝ → ℝ} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (hc₁ : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ i : ℤ,
      |subdivisionIter a k f₀ i - f₁ ((2 : ℝ) ^ (-(k : ℤ)) * (i : ℝ))| < ε)
    (hc₂ : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ i : ℤ,
      |subdivisionIter a k f₀ i - f₂ ((2 : ℝ) ^ (-(k : ℤ)) * (i : ℝ))| < ε) :
    f₁ = f₂ :=
  funext fun t ↦ tendsto_nhds_unique (tendsto_dyadicFloor_eval hf₁ hc₁ t)
    (tendsto_dyadicFloor_eval hf₂ hc₂ t)

/-- **Support localization of the basic limit function**: if `Function.support a ⊆ Set.Icc L R`,
then `Function.support φ ⊆ Set.Ioo (L : ℝ) (R : ℝ)`. -/
theorem IsConvergentScheme.support_subset_Ioo_of_mask_subset {a : ℤ → ℝ} {φ : ℝ → ℝ}
    (h : IsConvergentScheme a φ) {L R : ℤ} (hsupp : Function.support a ⊆ Set.Icc L R) :
    Function.support φ ⊆ Set.Ioo (L : ℝ) (R : ℝ) := by
  have hvan_half : ∀ (c : ℤ) (sgn : ℝ), sgn = 1 ∨ sgn = -1 →
      (sgn = 1 → c = L) → (sgn = -1 → c = R) →
      ∀ t : ℝ, sgn * t < sgn * (c : ℝ) → φ t = 0 := by
    intro c sgn hsgn hcL hcR t ht
    obtain ⟨K, hK⟩ := exists_two_zpow_neg_lt
      (δ := (sgn * (c : ℝ) - sgn * t) / (2 * (|(c : ℝ)| + 1))) (by positivity)
    refine tendsto_nhds_unique (tendsto_dyadicFloor_eval h.2.1 h.2.2.2.2 t)
      (tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨K, fun k hk ↦ Eq.symm ?_⟩))
    by_contra hne; have hmem := support_subdivisionIter_delta_subset hsupp k hne
    have hfl := abs_le.mp (abs_dyadicFloor_sub_le k t)
    have hstep := (lt_div_iff₀ (by positivity)).mp (hK k hk)
    have hc_abs : -|(c : ℝ)| ≤ (c : ℝ) ∧ (c : ℝ) ≤ |(c : ℝ)| := ⟨neg_abs_le _, le_abs_self _⟩
    have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ (-(k : ℤ)) := by positivity
    rcases hsgn with rfl | rfl
    · obtain rfl := hcL rfl
      have hle : (((2 : ℤ) ^ k - 1) * c : ℝ) ≤ (⌊(2 : ℝ) ^ (k : ℤ) * t⌋ : ℝ) := by
        exact_mod_cast hmem.1
      have hmul := mul_le_mul_of_nonneg_left hle h2pos
      rw [show (((2 : ℤ) ^ k - 1) * c : ℝ) = ((2 : ℝ) ^ k - 1) * (c : ℝ) by push_cast; ring,
        two_zpow_neg_mul_sub_one] at hmul; nlinarith
    · obtain rfl := hcR rfl
      have hge : (⌊(2 : ℝ) ^ (k : ℤ) * t⌋ : ℝ) ≤ (((2 : ℤ) ^ k - 1) * c : ℝ) := by
        exact_mod_cast hmem.2
      have hmul := mul_le_mul_of_nonneg_left hge h2pos
      rw [show (((2 : ℤ) ^ k - 1) * c : ℝ) = ((2 : ℝ) ^ k - 1) * (c : ℝ) by push_cast; ring,
        two_zpow_neg_mul_sub_one] at hmul; nlinarith
  have hvanish_lt : ∀ t : ℝ, t < (L : ℝ) → φ t = 0 := fun t ht ↦
    hvan_half L 1 (Or.inl rfl) (fun _ ↦ rfl) (by norm_num) t (by linarith)
  have hvanish_gt : ∀ t : ℝ, (R : ℝ) < t → φ t = 0 := fun t ht ↦
    hvan_half R (-1) (Or.inr rfl) (by norm_num) (fun _ ↦ rfl) t (by linarith)
  have hphi_bdry : ∀ (c sgn : ℝ), (∀ t, sgn * t < sgn * c → φ t = 0) →
      sgn = 1 ∨ sgn = -1 → φ c = 0 := fun c sgn hvan hsgn ↦ by
    by_contra hne
    obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp
      (h.2.1.continuousAt (x := c)) |φ c| (abs_pos.mpr hne)
    have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    have h1 := hcont (by
      rw [Real.dist_eq, show c - sgn * (δ / 2) - c = -(sgn * (δ / 2)) by ring, abs_neg, abs_mul,
        hsgn_abs, one_mul, abs_of_pos (half_pos hδ)]; exact half_lt_self hδ)
    have hlt : sgn * (c - sgn * (δ / 2)) < sgn * c := by rcases hsgn with rfl | rfl <;> linarith
    rw [Real.dist_eq, hvan _ hlt, zero_sub, abs_neg] at h1; exact lt_irrefl _ h1
  have hphi_L : φ (L : ℝ) = 0 := hphi_bdry L 1 (fun t ht ↦ hvanish_lt t (by linarith)) (Or.inl rfl)
  have hphi_R : φ (R : ℝ) = 0 :=
    hphi_bdry R (-1) (fun t ht ↦ hvanish_gt t (by linarith)) (Or.inr rfl)
  intro t ht; rw [Function.mem_support] at ht; rw [Set.mem_Ioo]
  refine ⟨?_, ?_⟩
  · by_contra hle; rcases lt_or_eq_of_le (not_lt.mp hle) with hlt | heq
    · exact ht (hvanish_lt t hlt)
    · exact ht (heq ▸ hphi_L)
  · by_contra hge; rcases lt_or_eq_of_le (not_lt.mp hge) with hlt | heq
    · exact ht (hvanish_gt t hlt)
    · exact ht (heq ▸ hphi_R)

/-- Compactness of the support of the basic limit function `φ` for any convergent scheme. -/
theorem IsConvergentScheme.hasCompactSupport {a : ℤ → ℝ} {φ : ℝ → ℝ}
    (h : IsConvergentScheme a φ) : HasCompactSupport φ := by
  obtain ⟨L, R, hsupp⟩ := exists_mask_Icc_bounds h.1
  have hsub : Function.support φ ⊆ Set.Icc (L : ℝ) (R : ℝ) := fun t ht ↦
    Set.Ioo_subset_Icc_self (h.support_subset_Ioo_of_mask_subset hsupp ht)
  exact isCompact_Icc.of_isClosed_subset isClosed_closure (closure_minimal hsub isClosed_Icc)

private lemma mem_Icc_of_sub_mem_Ioo {L R : ℤ} {t : ℝ} {l : ℤ}
    (hmem : (L : ℝ) < t - (l : ℝ) ∧ t - (l : ℝ) < (R : ℝ)) :
    l ∈ Finset.Icc (⌊t⌋ - (2 * max |L| |R| + 3)) (⌈t⌉ + (2 * max |L| |R| + 3)) := by
  rw [Finset.mem_Icc]; let B : ℤ := 2 * max |L| |R| + 3
  have : 0 ≤ |L| := abs_nonneg L; have : 0 ≤ |R| := abs_nonneg R
  have : -|(L : ℝ)| ≤ (L : ℝ) := neg_abs_le _
  have : |(L : ℝ)| ≤ (B : ℝ) - 2 := by exact_mod_cast (by omega : |L| ≤ B - 2)
  have : (R : ℝ) ≤ |(R : ℝ)| := le_abs_self _
  have : |(R : ℝ)| ≤ (B : ℝ) - 2 := by exact_mod_cast (by omega : |R| ≤ B - 2)
  have : (⌊t⌋ : ℝ) ≤ t := Int.floor_le t; have : t ≤ (⌈t⌉ : ℝ) := Int.le_ceil t
  have hlow : ⌊t⌋ - B - 1 < l := by
    exact_mod_cast (show ((⌊t⌋ - B : ℤ) : ℝ) - 1 < (l : ℝ) by push_cast; linarith)
  have hhigh : l < ⌈t⌉ + B + 1 := by
    exact_mod_cast (show (l : ℝ) < ((⌈t⌉ + B : ℤ) : ℝ) + 1 by push_cast; linarith)
  exact ⟨by omega, by omega⟩

private lemma mem_dyadic_sub_finset {L R : ℤ} {t : ℝ} {k : ℕ} {l : ℤ}
    (hmem : (2 ^ k - 1) * L ≤ ⌊(2 : ℝ) ^ (k : ℤ) * t⌋ - 2 ^ k * l ∧
      ⌊(2 : ℝ) ^ (k : ℤ) * t⌋ - 2 ^ k * l ≤ (2 ^ k - 1) * R) :
    l ∈ Finset.Icc (⌊t⌋ - (2 * max |L| |R| + 3)) (⌈t⌉ + (2 * max |L| |R| + 3)) := by
  rw [Finset.mem_Icc]; let M : ℤ := max |L| |R|; let B : ℤ := 2 * M + 3
  have : 0 ≤ |L| := abs_nonneg L; have : 0 ≤ |R| := abs_nonneg R
  have h2neg : (0 : ℝ) < (2 : ℝ) ^ (-(k : ℤ)) := by positivity
  have hx_near := abs_le.mp (abs_dyadicFloor_sub_le k t)
  have h2neg_le : (2 : ℝ) ^ (-(k : ℤ)) ≤ 1 := by
    rw [zpow_neg, zpow_natCast]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have h1 : (((2 : ℤ) ^ k - 1) * L : ℝ) ≤ ((⌊(2 : ℝ) ^ (k : ℤ) * t⌋ - 2 ^ k * l : ℤ) : ℝ) := by
    exact_mod_cast hmem.1
  have h2 : ((⌊(2 : ℝ) ^ (k : ℤ) * t⌋ - 2 ^ k * l : ℤ) : ℝ) ≤ (((2 : ℤ) ^ k - 1) * R : ℝ) := by
    exact_mod_cast hmem.2
  have hmul1 := mul_le_mul_of_nonneg_left h1 h2neg.le
  have hmul2 := mul_le_mul_of_nonneg_left h2 h2neg.le
  have hrew_l : (2 : ℝ) ^ (-(k : ℤ)) * ((⌊(2 : ℝ) ^ (k : ℤ) * t⌋ - 2 ^ k * l : ℤ) : ℝ) =
      (2 : ℝ) ^ (-(k : ℤ)) * (⌊(2 : ℝ) ^ (k : ℤ) * t⌋ : ℝ) - (l : ℝ) := by
    push_cast; rw [← zpow_natCast (2 : ℝ) k]; ring_nf; rw [two_zpow_neg_mul_zpow]; ring
  rw [hrew_l] at hmul1 hmul2
  rw [show (((2 : ℤ) ^ k - 1) * L : ℝ) = ((2 : ℝ) ^ k - 1) * (L : ℝ) by push_cast; ring,
    two_zpow_neg_mul_sub_one] at hmul1
  rw [show (((2 : ℤ) ^ k - 1) * R : ℝ) = ((2 : ℝ) ^ k - 1) * (R : ℝ) by push_cast; ring,
    two_zpow_neg_mul_sub_one] at hmul2
  have : (0 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 0 ≤ M)
  have := abs_le.mp (by exact_mod_cast le_max_left |L| |R| : |(L : ℝ)| ≤ (M : ℝ))
  have := abs_le.mp (by exact_mod_cast le_max_right |L| |R| : |(R : ℝ)| ≤ (M : ℝ))
  have : (2 : ℝ) ^ (-(k : ℤ)) * (L : ℝ) ≤ (M : ℝ) := by nlinarith
  have : -(M : ℝ) ≤ (2 : ℝ) ^ (-(k : ℤ)) * (R : ℝ) := by nlinarith
  have : (B : ℝ) = 2 * (M : ℝ) + 3 := by dsimp [B]; push_cast; ring
  have : (⌊t⌋ : ℝ) ≤ t := Int.floor_le t; have : t ≤ (⌈t⌉ : ℝ) := Int.le_ceil t
  have hlow_int : ⌊t⌋ - B - 1 < l := by
    exact_mod_cast (show ((⌊t⌋ - B : ℤ) : ℝ) - 1 < (l : ℝ) by push_cast; linarith)
  have hhigh_int : l < ⌈t⌉ + B + 1 := by
    exact_mod_cast (show (l : ℝ) < ((⌈t⌉ + B : ℤ) : ℝ) + 1 by push_cast; linarith)
  exact ⟨by omega, by omega⟩

/-- **Series representation of limit functions**: for any `f₀ : lp (fun _ : ℤ ↦ ℝ) ∞` with
continuous limit `f_inf`, `f_inf t = ∑' l : ℤ, f₀ l * φ (t - (l : ℝ))` for all `t : ℝ`. -/
theorem IsConvergentScheme.limit_eq_tsum {a : ℤ → ℝ} {φ : ℝ → ℝ} (h : IsConvergentScheme a φ)
    (f₀ : lp (fun _ : ℤ ↦ ℝ) ∞) {f_inf : ℝ → ℝ} (hf_cont : Continuous f_inf)
    (hf_conv : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ i : ℤ,
      |subdivisionIter a k f₀ i - f_inf ((2 : ℝ) ^ (-(k : ℤ)) * (i : ℝ))| < ε)
    (t : ℝ) :
    f_inf t = ∑' l : ℤ, f₀ l * φ (t - (l : ℝ)) := by
  obtain ⟨L, R, hsupp⟩ := exists_mask_Icc_bounds h.1
  have hphi_supp := h.support_subset_Ioo_of_mask_subset hsupp
  let S : Finset ℤ := Finset.Icc (⌊t⌋ - (2 * max |L| |R| + 3)) (⌈t⌉ + (2 * max |L| |R| + 3))
  have hlim_rhs : Filter.Tendsto
      (fun k : ℕ ↦ ∑ l ∈ S, subdivisionIter a k (Pi.single 0 1)
        (⌊(2 : ℝ) ^ (k : ℤ) * t⌋ - 2 ^ k * l) * f₀ l)
      Filter.atTop (nhds (∑ l ∈ S, φ (t - (l : ℝ)) * f₀ l)) := by
    refine tendsto_finset_sum_atTop S _ _ fun l _ ↦ Filter.Tendsto.mul_const (f₀ l) ?_
    refine tendsto_dyadic_of_uniform (e := fun k ↦ -(k : ℤ)) h.2.1 h.2.2.2.2 ?_
    have hidx_eq : ∀ k : ℕ,
        (2 : ℝ) ^ (-(k : ℤ)) * ((⌊(2 : ℝ) ^ (k : ℤ) * t⌋ - 2 ^ k * l : ℤ) : ℝ) =
          (2 : ℝ) ^ (-(k : ℤ)) * (⌊(2 : ℝ) ^ (k : ℤ) * t⌋ : ℝ) - (l : ℝ) := fun k ↦ by
      push_cast; rw [← zpow_natCast (2 : ℝ) k]; ring_nf; rw [two_zpow_neg_mul_zpow]; ring
    simp_rw [hidx_eq]; exact (tendsto_dyadicFloor_grid t).sub tendsto_const_nhds
  have hlim_lhs : Filter.Tendsto
      (fun k : ℕ ↦ ∑ l ∈ S, subdivisionIter a k (Pi.single 0 1)
        (⌊(2 : ℝ) ^ (k : ℤ) * t⌋ - 2 ^ k * l) * f₀ l)
      Filter.atTop (nhds (f_inf t)) := by
    refine (tendsto_dyadicFloor_eval hf_cont hf_conv t).congr fun k ↦ ?_
    rw [subdivisionIter_eq_tsum_kernel h.1 k f₀, tsum_eq_sum_of_supp fun l hne ↦
      mem_dyadic_sub_finset
        (support_subdivisionIter_delta_subset hsupp k (left_ne_zero_of_mul hne))]
  rw [tendsto_nhds_unique hlim_lhs hlim_rhs, tsum_eq_sum_of_supp fun l hne ↦
    mem_Icc_of_sub_mem_Ioo (hphi_supp (right_ne_zero_of_mul hne))]
  exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _

/-- **Two-scale refinement equation**: the basic limit function `φ` satisfies
`φ t = ∑' l : ℤ, a l * φ (2 * t - (l : ℝ))` for every `t : ℝ`. -/
theorem IsConvergentScheme.two_scale_refinable {a : ℤ → ℝ} {φ : ℝ → ℝ}
    (h : IsConvergentScheme a φ) (t : ℝ) :
    φ t = ∑' l : ℤ, a l * φ (2 * t - (l : ℝ)) := by
  have ha_mem : Memℓp a ∞ := by
    rw [memℓp_infty_iff]; refine ⟨∑ l ∈ h.1.toFinset, |a l|, ?_⟩
    rintro _ ⟨l, rfl⟩; dsimp only; rw [Real.norm_eq_abs]
    by_cases hl : l ∈ h.1.toFinset
    · exact Finset.single_le_sum (fun m _ ↦ abs_nonneg (a m)) hl
    · have ha0 : a l = 0 := by by_contra hne; exact hl (h.1.mem_toFinset.mpr hne)
      rw [ha0, abs_zero]; exact Finset.sum_nonneg fun m _ ↦ abs_nonneg (a m)
  let aLp : lp (fun _ : ℤ ↦ ℝ) ∞ := ⟨a, ha_mem⟩
  obtain ⟨f_inf, hf_cont, hf_conv⟩ := h.2.2.2.1 aLp
  have hstep_delta : subdivisionStep a (Pi.single 0 1) = a := by
    ext i; rw [subdivisionStep_def, tsum_eq_single 0]
    · simp
    · intro j hj; rw [Pi.single_eq_of_ne hj, mul_zero]
  have hiter_eq : ∀ k : ℕ,
      subdivisionIter a k aLp = subdivisionIter a (k + 1) (Pi.single 0 1) := fun k ↦ by
    change subdivisionIter a k a = subdivisionIter a (k + 1) (Pi.single 0 1)
    rw [subdivisionIter_succ', hstep_delta]
  have hlim1 : Filter.Tendsto
      (fun k : ℕ ↦ subdivisionIter a (k + 1) (Pi.single 0 1) ⌊(2 : ℝ) ^ ((k + 1 : ℕ) : ℤ) * t⌋)
      Filter.atTop (nhds (φ t)) :=
    (tendsto_dyadicFloor_eval h.2.1 h.2.2.2.2 t).comp (Filter.tendsto_add_atTop_nat 1)
  have hlim2 : Filter.Tendsto
      (fun k : ℕ ↦ subdivisionIter a k aLp ⌊(2 : ℝ) ^ ((k + 1 : ℕ) : ℤ) * t⌋)
      Filter.atTop (nhds (f_inf (2 * t))) := by
    have h2t : ∀ k : ℕ, (2 : ℝ) ^ ((k + 1 : ℕ) : ℤ) * t = (2 : ℝ) ^ (k : ℤ) * (2 * t) := fun k ↦ by
      push_cast; rw [zpow_add₀ two_ne_zero, zpow_one]; ring
    simpa only [h2t] using tendsto_dyadicFloor_eval hf_cont hf_conv (2 * t)
  rw [tendsto_nhds_unique hlim1 (by simpa only [hiter_eq] using hlim2),
    h.limit_eq_tsum aLp hf_cont hf_conv (2 * t)]
  rfl

private lemma parity_eig_of_heaviside {a : ℤ → ℝ} (ha : (Function.support a).Finite)
    {H_inf : ℝ → ℝ} (hH_cont : Continuous H_inf)
    (hH_conv : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ i : ℤ,
      |subdivisionIter a k heavisideLp i - H_inf ((2 : ℝ) ^ (-(k : ℤ)) * (i : ℝ))| < ε)
    (δ : ℤ) (t : ℝ) :
    H_inf t = (∑' r : ℤ, a (2 * r + δ)) * H_inf t := by
  let F : Finset ℤ := ha.toFinset.image fun r ↦ (r - δ) / 2
  have hF : ∀ r : ℤ, a (2 * r + δ) ≠ 0 → r ∈ F := fun r hr ↦
    Finset.mem_image.mpr ⟨2 * r + δ, ha.mem_toFinset.mpr hr, by omega⟩
  have hH_succ : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ i : ℤ,
      |subdivisionIter a (k + 1) heavisideLp i -
        H_inf ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) * (i : ℝ))| < ε := fun ε hε ↦ by
    obtain ⟨K, hK⟩ := hH_conv ε hε; exact ⟨K, fun k hk i ↦ hK (k + 1) (by omega) i⟩
  have hlim_lhs : Filter.Tendsto
      (fun k : ℕ ↦ subdivisionIter a (k + 1) heavisideLp (2 * ⌊(2 : ℝ) ^ (k : ℤ) * t⌋ + δ))
      Filter.atTop (nhds (H_inf t)) := by
    refine tendsto_dyadic_of_uniform (g := fun k i ↦ subdivisionIter a (k + 1) heavisideLp i)
      (e := fun k ↦ -((k + 1 : ℕ) : ℤ)) hH_cont hH_succ ?_
    have hrew : ∀ k : ℕ,
        (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) * ((2 * ⌊(2 : ℝ) ^ (k : ℤ) * t⌋ + δ : ℤ) : ℝ) =
          (2 : ℝ) ^ (-(k : ℤ)) * (⌊(2 : ℝ) ^ (k : ℤ) * t⌋ : ℝ) +
            (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) * (δ : ℝ) := fun k ↦ by
      push_cast; rw [zpow_neg, zpow_neg, zpow_add₀ two_ne_zero, zpow_one]; field_simp
    simp_rw [hrew]
    have hzero : Filter.Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) * (δ : ℝ))
        Filter.atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨K, hK⟩ := exists_two_zpow_neg_lt (δ := ε / (|(δ : ℝ)| + 1)) (by positivity)
      refine ⟨K, fun k hk ↦ ?_⟩; rw [Real.dist_eq, sub_zero, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)))]
      have hstep := (lt_div_iff₀ (by positivity)).mp (hK (k + 1) (by omega))
      nlinarith [abs_nonneg (δ : ℝ)]
    simpa using (tendsto_dyadicFloor_grid t).add hzero
  have hlim_rhs : Filter.Tendsto
      (fun k : ℕ ↦ ∑ r ∈ F, a (2 * r + δ) *
        subdivisionIter a k heavisideLp (⌊(2 : ℝ) ^ (k : ℤ) * t⌋ - r))
      Filter.atTop (nhds ((∑' r : ℤ, a (2 * r + δ)) * H_inf t)) := by
    rw [tsum_eq_sum_of_supp hF, Finset.sum_mul]
    refine tendsto_finset_sum_atTop F _ _ fun r _ ↦ Filter.Tendsto.const_mul (a (2 * r + δ)) ?_
    refine tendsto_dyadic_of_uniform (e := fun k ↦ -(k : ℤ)) hH_cont hH_conv ?_
    have hrew : ∀ k : ℕ,
        (2 : ℝ) ^ (-(k : ℤ)) * ((⌊(2 : ℝ) ^ (k : ℤ) * t⌋ - r : ℤ) : ℝ) =
          (2 : ℝ) ^ (-(k : ℤ)) * (⌊(2 : ℝ) ^ (k : ℤ) * t⌋ : ℝ) -
            (2 : ℝ) ^ (-(k : ℤ)) * (r : ℝ) := fun k ↦ by push_cast; ring
    simp_rw [hrew]
    have hzero : Filter.Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ (-(k : ℤ)) * (r : ℝ))
        Filter.atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨K, hK⟩ := exists_two_zpow_neg_lt (δ := ε / (|(r : ℝ)| + 1)) (by positivity)
      refine ⟨K, fun k hk ↦ ?_⟩; rw [Real.dist_eq, sub_zero, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-(k : ℤ)))]
      have hstep := (lt_div_iff₀ (by positivity)).mp (hK k hk)
      nlinarith [abs_nonneg (r : ℝ)]
    simpa using (tendsto_dyadicFloor_grid t).sub hzero
  refine tendsto_nhds_unique (hlim_lhs.congr fun k ↦ ?_) hlim_rhs
  let m := ⌊(2 : ℝ) ^ (k : ℤ) * t⌋
  rw [subdivisionIter_succ, subdivisionStep_eq_sum a (subdivisionIter a k heavisideLp) (2 * m + δ)
    (F := F.image fun r ↦ m - r) (fun j hj ↦ ?_),
    Finset.sum_image (fun r₁ _ r₂ _ h_eq ↦ by omega)]
  · exact Finset.sum_congr rfl fun r _ ↦ by congr 2; ring
  · exact Finset.mem_image.mpr ⟨m - j, hF (m - j) (by convert hj using 2; omega), by omega⟩

/-- **Necessary parity sum conditions**: for any convergent scheme `IsConvergentScheme a φ`,
both even- and odd-index coefficient sums of `a` equal `1`. -/
theorem IsConvergentScheme.even_odd_sum_one {a : ℤ → ℝ} {φ : ℝ → ℝ}
    (h : IsConvergentScheme a φ) (ha : (Function.support a).Finite) :
    LaurentPolynomial.evenCoeffSum (LaurentPolynomial.ofMask a ha) = 1 ∧
      LaurentPolynomial.oddCoeffSum (LaurentPolynomial.ofMask a ha) = 1 := by
  obtain ⟨H_inf, hH_cont, hH_conv⟩ := h.2.2.2.1 heavisideLp
  obtain ⟨t₀, ht₀⟩ := h.2.2.1; obtain ⟨L, R, hsupp⟩ := exists_mask_Icc_bounds h.1
  have hphi_supp := h.support_subset_Ioo_of_mask_subset hsupp
  let S₀ := Finset.Icc (⌊t₀⌋ - (2 * max |L| |R| + 3)) (⌈t₀⌉ + (2 * max |L| |R| + 3))
  have hsum_t₀ : Summable (fun l : ℤ ↦ heavisideLp l * φ (t₀ - (l : ℝ))) :=
    summable_of_ne_finset_zero (s := S₀) fun l hl ↦ by
      rw [show φ (t₀ - (l : ℝ)) = 0 by
        by_contra hne; exact hl (mem_Icc_of_sub_mem_Ioo (hphi_supp hne)), mul_zero]
  have hsum_prev : Summable (fun l : ℤ ↦ heavisideLp (l - 1) * φ (t₀ - (l : ℝ))) :=
    summable_of_ne_finset_zero (s := S₀) fun l hl ↦ by
      rw [show φ (t₀ - (l : ℝ)) = 0 by
        by_contra hne; exact hl (mem_Icc_of_sub_mem_Ioo (hphi_supp hne)), mul_zero]
  have hdiff : H_inf t₀ - H_inf (t₀ - 1) = φ t₀ := by
    rw [h.limit_eq_tsum heavisideLp hH_cont hH_conv t₀,
      h.limit_eq_tsum heavisideLp hH_cont hH_conv (t₀ - 1)]
    have hshift : (∑' l : ℤ, heavisideLp (l - 1) * φ (t₀ - (l : ℝ))) =
        ∑' l : ℤ, heavisideLp l * φ (t₀ - 1 - (l : ℝ)) := by
      simpa only [Equiv.subRight_apply, Int.cast_sub, Int.cast_one, sub_sub_sub_cancel_right] using
        Equiv.tsum_eq (Equiv.subRight (1 : ℤ)) (fun l : ℤ ↦ heavisideLp l * φ (t₀ - 1 - (l : ℝ)))
    rw [← hshift, ← hsum_t₀.tsum_sub hsum_prev, tsum_eq_single 0]
    · simp
    · intro l hl
      rw [heavisideLp_apply, heavisideLp_apply, heavisideSeq_def, heavisideSeq_def]
      split_ifs <;> simp <;> omega
  obtain ⟨t₁, ht₁⟩ : ∃ t₁ : ℝ, H_inf t₁ ≠ 0 := by
    by_cases h0 : H_inf t₀ = 0
    · exact ⟨t₀ - 1, fun h1 ↦ ht₀ (by linarith)⟩
    · exact ⟨t₀, h0⟩
  refine ⟨?_, ?_⟩
  · have h1 := parity_eig_of_heaviside ha hH_cont hH_conv 0 t₁
    rw [LaurentPolynomial.evenCoeffSum_eq_tsum (R := ℝ)]
    simp only [LaurentPolynomial.coeff_ofMask, add_zero] at h1 ⊢
    nth_rw 1 [← one_mul (H_inf t₁)] at h1; exact (mul_right_cancel₀ ht₁ h1).symm
  · have h1 := parity_eig_of_heaviside ha hH_cont hH_conv 1 t₁
    rw [LaurentPolynomial.oddCoeffSum_eq_tsum (R := ℝ)]
    simp only [LaurentPolynomial.coeff_ofMask] at h1 ⊢
    nth_rw 1 [← one_mul (H_inf t₁)] at h1; exact (mul_right_cancel₀ ht₁ h1).symm

/-- Necessary unit evaluation `TauCeti.laurentEval 1 (ofMask a ha) = 2` for any convergent
scheme. -/
theorem IsConvergentScheme.laurentEval_one_eq_two {a : ℤ → ℝ} {φ : ℝ → ℝ}
    (h : IsConvergentScheme a φ) (ha : (Function.support a).Finite) :
    TauCeti.laurentEval (1 : ℝˣ) (LaurentPolynomial.ofMask a ha) = 2 :=
  ((LaurentPolynomial.evenCoeffSum_eq_one_and_oddCoeffSum_eq_one_real_iff _).mp
    (h.even_odd_sum_one ha)).1

/-- Necessary root condition `TauCeti.laurentEval (-1) (ofMask a ha) = 0` for any convergent
scheme. -/
theorem IsConvergentScheme.laurentEval_neg_one_eq_zero {a : ℤ → ℝ} {φ : ℝ → ℝ}
    (h : IsConvergentScheme a φ) (ha : (Function.support a).Finite) :
    TauCeti.laurentEval (-1 : ℝˣ) (LaurentPolynomial.ofMask a ha) = 0 :=
  ((LaurentPolynomial.evenCoeffSum_eq_one_and_oddCoeffSum_eq_one_real_iff _).mp
    (h.even_odd_sum_one ha)).2

/-- **Existence and uniqueness of the difference mask**: for any convergent scheme
`IsConvergentScheme a φ`, there is a unique finitely supported mask `b : ℤ → ℝ` such that
`PaperLib.LaurentPolynomial.ofMask a ha = (1 + T 1) * PaperLib.LaurentPolynomial.ofMask b hb`
and `TauCeti.laurentEval (1 : ℝˣ) (PaperLib.LaurentPolynomial.ofMask b hb) = 1`. -/
theorem IsConvergentScheme.existsUnique_diffMask {a : ℤ → ℝ} {φ : ℝ → ℝ}
    (h : IsConvergentScheme a φ) (ha : (Function.support a).Finite) :
    ∃! b : ℤ → ℝ, ∃ hb : (Function.support b).Finite,
      LaurentPolynomial.ofMask a ha = (1 + T 1) * LaurentPolynomial.ofMask b hb ∧
      TauCeti.laurentEval (1 : ℝˣ) (LaurentPolynomial.ofMask b hb) = 1 := by
  obtain ⟨q, hq⟩ := (LaurentPolynomial.exists_eq_one_add_T_mul_iff
    (LaurentPolynomial.ofMask a ha)).mpr (h.laurentEval_neg_one_eq_zero ha)
  have hqb : (Function.support q.coeff).Finite :=
    q.coeff.support.finite_toSet.subset fun _ hi ↦ Finsupp.mem_support_iff.mpr hi
  refine ⟨q.coeff, ⟨hqb, by simpa using hq, ?_⟩, ?_⟩
  · rw [LaurentPolynomial.ofMask_coeff]
    exact LaurentPolynomial.laurentEval_one_of_eq_one_add_T_mul hq (h.laurentEval_one_eq_two ha)
  · rintro b' ⟨hb', hqb', _⟩
    have hpoly : LaurentPolynomial.ofMask b' hb' = q :=
      LaurentPolynomial.one_add_T_mul_right_injective (hqb'.symm.trans hq)
    ext i; rw [← LaurentPolynomial.coeff_ofMask b' hb' i, hpoly]

/-- **Partition of unity**: for any convergent scheme `IsConvergentScheme a φ`, the integer
translates of `φ` sum identically to `1`: `∑' l : ℤ, φ (t - (l : ℝ)) = 1`. -/
theorem IsConvergentScheme.tsum_shift_eq_one {a : ℤ → ℝ} {φ : ℝ → ℝ}
    (h : IsConvergentScheme a φ) (t : ℝ) :
    (∑' l : ℤ, φ (t - (l : ℝ))) = 1 := by
  have h1_mem : Memℓp (fun _ : ℤ ↦ (1 : ℝ)) ∞ := by
    rw [memℓp_infty_iff]; exact ⟨1, by rintro _ ⟨_, rfl⟩; norm_num⟩
  let c1 : lp (fun _ : ℤ ↦ ℝ) ∞ := ⟨fun _ ↦ 1, h1_mem⟩
  obtain ⟨f_inf, hf_cont, hf_conv⟩ := h.2.2.2.1 c1
  have hpar := h.even_odd_sum_one h.1
  have hiter_one : ∀ (k : ℕ) (i : ℤ), subdivisionIter a k c1 i = 1 := by
    intro k; induction k with
    | zero => intro i; rfl
    | succ k ih =>
      intro i; rw [subdivisionIter_succ, show subdivisionIter a k c1 = fun _ ↦ 1 from funext ih,
        subdivisionStep_const_one_eq_paritySum h.1 i, hpar.1, hpar.2]; split_ifs <;> rfl
  have hf_one : f_inf t = 1 := tendsto_nhds_unique (tendsto_dyadicFloor_eval hf_cont hf_conv t)
    (tendsto_const_nhds.congr fun k ↦ (hiter_one k _).symm)
  rw [h.limit_eq_tsum c1 hf_cont hf_conv t] at hf_one
  simpa [c1] using hf_one

/-- **Mask support localization**: if `Function.support φ ⊆ Set.Ioo 0 ((d : ℝ) + 1)`, then
`1 ≤ d` and `Function.support a ⊆ Set.Icc 0 ((d : ℤ) + 1)`. -/
theorem IsConvergentScheme.mask_support_subset_of_support_subset {a : ℤ → ℝ} {φ : ℝ → ℝ}
    (h : IsConvergentScheme a φ) {d : ℕ}
    (hφ : Function.support φ ⊆ Set.Ioo (0 : ℝ) ((d : ℝ) + 1)) :
    1 ≤ d ∧ Function.support a ⊆ Set.Icc (0 : ℤ) ((d : ℤ) + 1) := by
  have hd1 : 1 ≤ d := by
    by_contra hd0; obtain rfl : d = 0 := by omega
    have hpart := h.tsum_shift_eq_one 0
    have hall : ∀ l : ℤ, φ (0 - (l : ℝ)) = 0 := fun l ↦ by
      by_contra hne; have hmem := hφ hne; simp only [Nat.cast_zero, zero_add, Set.mem_Ioo] at hmem
      have : (0 : ℤ) < 0 - l := by exact_mod_cast hmem.1
      have : 0 - l < (1 : ℤ) := by exact_mod_cast hmem.2
      omega
    simp_rw [hall, tsum_zero] at hpart; norm_num at hpart
  have ha_ne : h.1.toFinset.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    obtain ⟨t₀, ht₀⟩ := h.2.2.1; apply ht₀; rw [h.two_scale_refinable t₀]
    have hall : ∀ l : ℤ, a l * φ (2 * t₀ - (l : ℝ)) = 0 := fun l ↦ by
      have ha0 : a l = 0 := by
        by_contra hne; have : l ∈ h.1.toFinset := h.1.mem_toFinset.mpr hne
        rw [hemp] at this; simp at this
      rw [ha0, zero_mul]
    simp_rw [hall]; exact tsum_zero
  let lmin := h.1.toFinset.min' ha_ne; let lmax := h.1.toFinset.max' ha_ne
  have hlmin_ne : a lmin ≠ 0 := h.1.mem_toFinset.mp (Finset.min'_mem _ ha_ne)
  have hlmax_ne : a lmax ≠ 0 := h.1.mem_toFinset.mp (Finset.max'_mem _ ha_ne)
  have hS_ne : (Function.support φ).Nonempty := h.2.2.1
  have hS_bddBelow : BddBelow (Function.support φ) := ⟨0, fun _ ht ↦ (hφ ht).1.le⟩
  have hS_bddAbove : BddAbove (Function.support φ) := ⟨(d : ℝ) + 1, fun _ ht ↦ (hφ ht).2.le⟩
  let m_inf := sInf (Function.support φ); let m_sup := sSup (Function.support φ)
  have hm_inf_le_lmin : m_inf ≤ (lmin : ℝ) := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨u, hu, hu_lt⟩ := exists_lt_of_csInf_lt hS_ne
      (lt_add_of_pos_right m_inf (lt_min hε (by norm_num : (0 : ℝ) < 1 / 2)))
    let t := (u + (lmin : ℝ)) / 2
    have hphi_t : φ t ≠ 0 := by
      rw [h.two_scale_refinable t, tsum_eq_single lmin]
      · rw [show 2 * t - (lmin : ℝ) = u by dsimp [t]; ring]; exact mul_ne_zero hlmin_ne hu
      · intro l hl; by_cases ha0 : a l = 0
        · rw [ha0, zero_mul]
        · have hl_ge : (lmin : ℝ) + 1 ≤ (l : ℝ) := by
            exact_mod_cast lt_of_le_of_ne (Finset.min'_le _ _ (h.1.mem_toFinset.mpr ha0)) hl.symm
          have h2t_lt : 2 * t - (l : ℝ) < m_inf := by
            have := min_le_right ε (1 / 2); dsimp [t]; linarith
          rw [Function.notMem_support.mp fun hm ↦ not_lt_of_ge (csInf_le hS_bddBelow hm) h2t_lt,
            mul_zero]
    have ht_ge : m_inf ≤ t := csInf_le hS_bddBelow hphi_t
    have := min_le_left ε (1 / 2); dsimp [t] at ht_ge; linarith
  have hlmax_le_m_sup : (lmax : ℝ) ≤ m_sup := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨u, hu, hu_gt⟩ := exists_lt_of_lt_csSup hS_ne
      (sub_lt_self m_sup (lt_min hε (by norm_num : (0 : ℝ) < 1 / 2)))
    let t := (u + (lmax : ℝ)) / 2
    have hphi_t : φ t ≠ 0 := by
      rw [h.two_scale_refinable t, tsum_eq_single lmax]
      · rw [show 2 * t - (lmax : ℝ) = u by dsimp [t]; ring]; exact mul_ne_zero hlmax_ne hu
      · intro l hl; by_cases ha0 : a l = 0
        · rw [ha0, zero_mul]
        · have hl_le : (l : ℝ) + 1 ≤ (lmax : ℝ) := by
            exact_mod_cast lt_of_le_of_ne (Finset.le_max' _ _ (h.1.mem_toFinset.mpr ha0)) hl
          have h2t_gt : m_sup < 2 * t - (l : ℝ) := by
            have := min_le_right ε (1 / 2); dsimp [t]; linarith
          rw [Function.notMem_support.mp fun hm ↦ not_lt_of_ge (le_csSup hS_bddAbove hm) h2t_gt,
            mul_zero]
    have ht_le : t ≤ m_sup := le_csSup hS_bddAbove hphi_t
    have := min_le_left ε (1 / 2); dsimp [t] at ht_le; linarith
  have hlmin_nonneg : (0 : ℤ) ≤ lmin := by
    exact_mod_cast (le_csInf hS_ne fun _ ht ↦ (hφ ht).1.le).trans hm_inf_le_lmin
  have hlmax_le : lmax ≤ (d : ℤ) + 1 := by
    exact_mod_cast hlmax_le_m_sup.trans (csSup_le hS_ne fun _ ht ↦ (hφ ht).2.le)
  refine ⟨hd1, fun l hl ↦ ?_⟩
  have hmem := h.1.mem_toFinset.mpr hl
  exact ⟨hlmin_nonneg.trans (Finset.min'_le _ _ hmem), (Finset.le_max' _ _ hmem).trans hlmax_le⟩

/-- **Monotonicity of continuous limit functions**: if
`PaperLib.LaurentPolynomial.ofMask a ha = (1 + T 1) * PaperLib.LaurentPolynomial.ofMask b hb`
with `0 ≤ b` and `f₀ : lp (fun _ : ℤ ↦ ℝ) ∞` is monotone, then its continuous limit `f_inf` is
monotone on `ℝ`. -/
theorem IsConvergentScheme.monotone_limit {a b : ℤ → ℝ} {φ : ℝ → ℝ}
    (_h : IsConvergentScheme a φ) {ha : (Function.support a).Finite}
    {hb : (Function.support b).Finite}
    (hab : LaurentPolynomial.ofMask a ha = (1 + T 1) * LaurentPolynomial.ofMask b hb)
    (hb_nonneg : ∀ l, 0 ≤ b l) {f₀ : lp (fun _ : ℤ ↦ ℝ) ∞} (hf₀_mono : Monotone (f₀ : ℤ → ℝ))
    {f_inf : ℝ → ℝ} (hf_cont : Continuous f_inf)
    (hf_conv : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ i : ℤ,
      |subdivisionIter a k f₀ i - f_inf ((2 : ℝ) ^ (-(k : ℤ)) * (i : ℝ))| < ε) :
    Monotone f_inf := by
  intro s t hst
  refine le_of_tendsto_of_tendsto (tendsto_dyadicFloor_eval hf_cont hf_conv s)
    (tendsto_dyadicFloor_eval hf_cont hf_conv t) (Filter.Eventually.of_forall fun k ↦ ?_)
  apply monotone_subdivisionIter ha hb hab hb_nonneg hf₀_mono k
  exact Int.floor_mono (mul_le_mul_of_nonneg_left hst (by positivity))

end Convergence

/-! ### 5. Cardinal B-spline convergence and degree-0 Haar sharpness -/

section CardinalBSplineConvergence

private lemma cardinalMask_succ_eq_half_sum (m : ℕ) (i : ℤ) :
    BSpline.cardinalMask (m + 1) i =
      (1 / 2 : ℝ) * (BSpline.cardinalMask m i + BSpline.cardinalMask m (i - 1)) := by
  rcases lt_or_ge i 0 with hi_neg | hi_nonneg
  · rw [BSpline.cardinalMask_eq_zero_of_lt_zero (m + 1) hi_neg,
      BSpline.cardinalMask_eq_zero_of_lt_zero m hi_neg,
      BSpline.cardinalMask_eq_zero_of_lt_zero m (by omega)]; ring
  · obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le hi_nonneg
    rcases eq_or_ne r 0 with rfl | hr_ne
    · rw [BSpline.cardinalMask_of_nat (m + 1) 0 (by omega),
        BSpline.cardinalMask_of_nat m 0 (by omega),
        BSpline.cardinalMask_eq_zero_of_lt_zero m (by omega)]
      simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, add_zero]; push_cast
      rw [show -((m : ℤ) + 1) = -(m : ℤ) - 1 by omega, zpow_sub₀ two_ne_zero, zpow_one]; ring
    · obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr_ne
      rcases lt_or_ge s (m + 1) with hs_lt | hs_ge
      · rw [BSpline.cardinalMask_of_nat (m + 1) (s + 1) (by omega),
          BSpline.cardinalMask_of_nat m (s + 1) (by omega),
          show ((s + 1 : ℕ) : ℤ) - 1 = (s : ℤ) by push_cast; ring,
          BSpline.cardinalMask_of_nat m s (by omega), Nat.choose_succ_succ (m + 1) s, Nat.cast_add]
        push_cast; rw [show -((m : ℤ) + 1) = -(m : ℤ) - 1 by omega, zpow_sub₀ two_ne_zero, zpow_one]
        ring
      · rcases eq_or_ne s (m + 1) with rfl | hs_gt
        · rw [BSpline.cardinalMask_of_nat (m + 1) (m + 2) (by omega),
            BSpline.cardinalMask_eq_zero_of_gt m (by omega),
            show ((m + 2 : ℕ) : ℤ) - 1 = ((m + 1 : ℕ) : ℤ) by push_cast; ring,
            BSpline.cardinalMask_of_nat m (m + 1) (by omega)]
          simp only [Nat.choose_self, Nat.cast_one, mul_one, zero_add]; push_cast
          rw [show -((m : ℤ) + 1) = -(m : ℤ) - 1 by omega, zpow_sub₀ two_ne_zero, zpow_one]; ring
        · rw [BSpline.cardinalMask_eq_zero_of_gt (m + 1) (by omega),
            BSpline.cardinalMask_eq_zero_of_gt m (by omega),
            BSpline.cardinalMask_eq_zero_of_gt m (by omega)]; ring

private lemma cardinalMask_factorization (m : ℕ) :
    let ha := BSpline.finite_support_cardinalMask (m + 1)
    let b : ℤ → ℝ := fun l ↦ (1 / 2 : ℝ) * BSpline.cardinalMask m l
    let hb : (Function.support b).Finite :=
      (BSpline.finite_support_cardinalMask m).subset fun l hl h0 ↦ hl (by simp [b, h0])
    LaurentPolynomial.ofMask (BSpline.cardinalMask (m + 1)) ha =
      (1 + T 1) * LaurentPolynomial.ofMask b hb ∧
      (∀ l, 0 ≤ b l) ∧
      LaurentPolynomial.evenCoeffSum (LaurentPolynomial.ofMask b hb) = 1 / 2 ∧
      LaurentPolynomial.oddCoeffSum (LaurentPolynomial.ofMask b hb) = 1 / 2 := by
  intro ha b hb
  have hfac : LaurentPolynomial.ofMask (BSpline.cardinalMask (m + 1)) ha =
      (1 + T 1) * LaurentPolynomial.ofMask b hb := by
    ext i; rw [LaurentPolynomial.coeff_ofMask, LaurentPolynomial.mul_one_add_T_coeff,
      LaurentPolynomial.coeff_ofMask, LaurentPolynomial.coeff_ofMask]
    dsimp [b]; rw [cardinalMask_succ_eq_half_sum]; ring
  have hm_sum1 : TauCeti.laurentEval (1 : ℝˣ)
      (LaurentPolynomial.ofMask (BSpline.cardinalMask m)
        (BSpline.finite_support_cardinalMask m)) = 2 := by
    rw [LaurentPolynomial.laurentEval_one_ofMask_eq_sum _
      (s := (Finset.range (m + 2)).map ⟨Nat.cast, Nat.cast_injective⟩) (fun i hi ↦ ?_)]
    · simp only [Finset.sum_map, Function.Embedding.coeFn_mk]
      rw [Finset.sum_congr rfl (fun l hl ↦ BSpline.cardinalMask_of_nat m l
        (Nat.le_of_lt_succ (Finset.mem_range.mp hl))), ← Finset.mul_sum]
      have hbin : (∑ l ∈ Finset.range (m + 2), ((m + 1).choose l : ℝ)) = (2 : ℝ) ^ (m + 1) := by
        exact_mod_cast Nat.sum_range_choose (m + 1)
      rw [hbin, zpow_neg, zpow_natCast, pow_succ']; field_simp
    · rcases lt_or_ge i 0 with hlt | hge
      · exact absurd (BSpline.cardinalMask_eq_zero_of_lt_zero m hlt) hi
      · obtain ⟨l, rfl⟩ := Int.eq_ofNat_of_zero_le hge
        rcases le_or_gt l (m + 1) with hle | hgt
        · exact Finset.mem_map.mpr ⟨l, Finset.mem_range.mpr (by omega), rfl⟩
        · exact absurd (BSpline.cardinalMask_eq_zero_of_gt m (by omega)) hi
  have hm_neg1 : TauCeti.laurentEval (-1 : ℝˣ)
      (LaurentPolynomial.ofMask (BSpline.cardinalMask m)
        (BSpline.finite_support_cardinalMask m)) = 0 := by
    cases m with
    | zero =>
      rw [LaurentPolynomial.laurentEval_neg_one_apply, Finsupp.sum]
      refine (Finset.sum_subset (LaurentPolynomial.support_ofMask_subset _ (s := {0, 1})
        (fun i hi ↦ ?_)) (fun i _ hnot ↦ by simp [Finsupp.notMem_support_iff.mp hnot])).trans ?_
      · rcases lt_or_ge i 0 with hlt | hge
        · exact absurd (BSpline.cardinalMask_eq_zero_of_lt_zero 0 hlt) hi
        · rcases le_or_gt i 1 with hle | hgt
          · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
          · exact absurd (BSpline.cardinalMask_eq_zero_of_gt 0 hgt) hi
      · rw [Finset.sum_insert (by simp), Finset.sum_singleton, LaurentPolynomial.coeff_ofMask,
          LaurentPolynomial.coeff_ofMask,
          show BSpline.cardinalMask 0 0 = 1 by
            simpa using BSpline.cardinalMask_of_nat 0 0 (by omega),
          show BSpline.cardinalMask 0 1 = 1 by
            simpa using BSpline.cardinalMask_of_nat 0 1 (by omega)]
        norm_num
    | succ k =>
      have hk_fac : LaurentPolynomial.ofMask (BSpline.cardinalMask (k + 1))
          (BSpline.finite_support_cardinalMask (k + 1)) =
          (1 + T 1) *
            LaurentPolynomial.ofMask (fun l ↦ (1 / 2 : ℝ) * BSpline.cardinalMask k l)
              ((BSpline.finite_support_cardinalMask k).subset fun l hl h0 ↦ hl (by simp [h0])) := by
        ext i; rw [LaurentPolynomial.coeff_ofMask, LaurentPolynomial.mul_one_add_T_coeff,
          LaurentPolynomial.coeff_ofMask, LaurentPolynomial.coeff_ofMask,
          cardinalMask_succ_eq_half_sum]; ring
      exact (LaurentPolynomial.exists_eq_one_add_T_mul_iff _).mp ⟨_, hk_fac⟩
  have hm_par :=
    (LaurentPolynomial.evenCoeffSum_eq_one_and_oddCoeffSum_eq_one_real_iff _).mpr ⟨hm_sum1, hm_neg1⟩
  have hb_even : LaurentPolynomial.evenCoeffSum (LaurentPolynomial.ofMask b hb) = 1 / 2 := by
    rw [LaurentPolynomial.evenCoeffSum_eq_tsum (R := ℝ)]
    have h1 := hm_par.1; rw [LaurentPolynomial.evenCoeffSum_eq_tsum (R := ℝ)] at h1
    simp only [LaurentPolynomial.coeff_ofMask] at h1 ⊢; dsimp [b]; rw [tsum_mul_left, h1, mul_one]
  have hb_odd : LaurentPolynomial.oddCoeffSum (LaurentPolynomial.ofMask b hb) = 1 / 2 := by
    rw [LaurentPolynomial.oddCoeffSum_eq_tsum (R := ℝ)]
    have h2 := hm_par.2; rw [LaurentPolynomial.oddCoeffSum_eq_tsum (R := ℝ)] at h2
    simp only [LaurentPolynomial.coeff_ofMask] at h2 ⊢; dsimp [b]; rw [tsum_mul_left, h2, mul_one]
  exact ⟨hfac, fun l ↦ mul_nonneg (by norm_num) (BSpline.cardinalMask_nonneg m l), hb_even, hb_odd⟩

private lemma cardinal_eq_tsum_subdivisionIter_delta (d k : ℕ) (t : ℝ) :
    BSpline.cardinal d t =
      ∑' m : ℤ, subdivisionIter (BSpline.cardinalMask d) k (Pi.single 0 1) m *
        BSpline.cardinal d ((2 : ℝ) ^ (k : ℤ) * t - (m : ℝ)) := by
  induction k generalizing t with
  | zero =>
    rw [tsum_eq_single 0]
    · simp
    · intro m hm; rw [subdivisionIter_zero, Pi.single_eq_of_ne hm, zero_mul]
  | succ k ih =>
    have ha := BSpline.finite_support_cardinalMask d
    have hdk := finite_support_subdivisionIter_delta ha k
    have hdk1 := finite_support_subdivisionIter_delta ha (k + 1)
    let Fm : Finset ℤ := hdk.toFinset
    let Fn : Finset ℤ := (Fm.biUnion fun m ↦ ha.toFinset.image fun r ↦ 2 * m + r) ∪ hdk1.toFinset
    rw [ih t]
    have hrew : ∀ m : ℤ,
        BSpline.cardinal d ((2 : ℝ) ^ (k : ℤ) * t - (m : ℝ)) =
          ∑' n : ℤ, BSpline.cardinalMask d (n - 2 * m) *
            BSpline.cardinal d ((2 : ℝ) ^ ((k + 1 : ℕ) : ℤ) * t - (n : ℝ)) := fun m ↦ by
      rw [BSpline.cardinal_eq_tsum_cardinalMask d]
      refine (tsum_congr fun r : ℤ ↦ ?_).trans
        (Equiv.tsum_eq (Equiv.addRight (2 * m)) fun n ↦
          BSpline.cardinalMask d (n - 2 * m) *
            BSpline.cardinal d ((2 : ℝ) ^ ((k + 1 : ℕ) : ℤ) * t - (n : ℝ)))
      simp only [Equiv.coe_addRight, add_sub_cancel_right]; congr 2
      push_cast; rw [zpow_add₀ two_ne_zero, zpow_one]; ring
    simp_rw [hrew]
    rw [tsum_mul_tsum_swap (S := Fm) (T := Fn)
      (fun _ hm ↦ hdk.mem_toFinset.mpr hm) (fun m hm n hn ↦
        Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨m, hm, Finset.mem_image.mpr
          ⟨n - 2 * m, ha.mem_toFinset.mpr (left_ne_zero_of_mul hn), by omega⟩⟩))]
    refine tsum_congr fun n ↦ ?_
    simp_rw [← mul_assoc]; rw [tsum_mul_right]; congr 1
    rw [subdivisionIter_succ, subdivisionStep_def]
    exact tsum_congr fun m ↦ mul_comm _ _

private lemma cardinal_shift_series_continuous (d : ℕ) (hd : 1 ≤ d)
    (f₀ : lp (fun _ : ℤ ↦ ℝ) ∞) :
    Continuous (fun t : ℝ ↦ ∑' l : ℤ, f₀ l * BSpline.cardinal d (t - (l : ℝ))) := by
  rw [continuous_iff_continuousAt]; intro t₀
  let S : Finset ℤ := Finset.Icc (⌊t₀ - 1⌋ - (d : ℤ) - 1) ⌈t₀ + 1⌉
  have hcont_S : Continuous (fun t : ℝ ↦ ∑ l ∈ S, f₀ l * BSpline.cardinal d (t - (l : ℝ))) := by
    induction S using Finset.induction_on with
    | empty => simp [continuous_const]
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (continuous_const.mul
        ((BSpline.continuous_cardinal hd).comp (continuous_id.sub continuous_const))).add ih
  refine hcont_S.continuousAt.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (by linarith : t₀ - 1 < t₀) (by linarith : t₀ < t₀ + 1)] with t ht
  refine tsum_eq_sum_of_supp fun l hne ↦ ?_
  by_contra hl; rw [Finset.mem_Icc] at hl; push Not at hl
  have hphi := right_ne_zero_of_mul hne
  by_cases hlow : ⌊t₀ - 1⌋ - (d : ℤ) - 1 ≤ l
  · have : (⌈t₀ + 1⌉ : ℝ) + 1 ≤ (l : ℝ) := by exact_mod_cast hl hlow
    have : t₀ + 1 ≤ (⌈t₀ + 1⌉ : ℝ) := Int.le_ceil _
    exact hphi (BSpline.cardinal_eq_zero_of_le_zero hd (by linarith [ht.2]))
  · have : (l : ℝ) ≤ (⌊t₀ - 1⌋ : ℝ) - (d : ℝ) - 2 := by
      exact_mod_cast (by omega : l ≤ ⌊t₀ - 1⌋ - (d : ℤ) - 2)
    have : (⌊t₀ - 1⌋ : ℝ) ≤ t₀ - 1 := Int.floor_le _
    exact hphi (BSpline.cardinal_eq_zero_of_ge hd (by linarith [ht.1]))

private lemma cardinal_shift_series_dyadic_eq (d : ℕ) (hd : 1 ≤ d) (k : ℕ)
    (f₀ : lp (fun _ : ℤ ↦ ℝ) ∞) (i : ℤ) :
    (∑' l : ℤ, f₀ l * BSpline.cardinal d ((2 : ℝ) ^ (-(k : ℤ)) * (i : ℝ) - (l : ℝ))) =
      ∑' n : ℤ, subdivisionIter (BSpline.cardinalMask d) k f₀ n *
        BSpline.cardinal d ((i : ℝ) - (n : ℝ)) := by
  have ha := BSpline.finite_support_cardinalMask d
  have hdk := finite_support_subdivisionIter_delta ha k
  let Sn : Finset ℤ := Finset.Icc (i - (d : ℤ) - 1) (i + 1)
  let Sl : Finset ℤ := Sn.biUnion fun n ↦ hdk.toFinset.image fun m ↦ (n - m) / 2 ^ k
  have hSn_zero : ∀ n : ℤ, n ∉ Sn → BSpline.cardinal d ((i : ℝ) - (n : ℝ)) = 0 := by
    intro n hn; rw [Finset.mem_Icc] at hn; push Not at hn
    by_cases hlow : i - (d : ℤ) - 1 ≤ n
    · have : (i : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : i + 1 ≤ n)
      exact BSpline.cardinal_eq_zero_of_le_zero hd (by linarith)
    · have : (n : ℝ) ≤ (i : ℝ) - (d : ℝ) - 2 := by
        exact_mod_cast (by omega : n ≤ i - (d : ℤ) - 2)
      exact BSpline.cardinal_eq_zero_of_ge hd (by linarith)
  have hSl_mem : ∀ n ∈ Sn, ∀ l : ℤ,
      subdivisionIter (BSpline.cardinalMask d) k (Pi.single 0 1) (n - 2 ^ k * l) ≠ 0 → l ∈ Sl := by
    intro n hn l hl
    refine Finset.mem_biUnion.mpr ⟨n, hn, Finset.mem_image.mpr
      ⟨n - 2 ^ k * l, hdk.mem_toFinset.mpr hl, ?_⟩⟩
    have hpos : (0 : ℤ) < 2 ^ k := by positivity
    rw [show n - (n - 2 ^ k * l) = 2 ^ k * l by omega, Int.mul_ediv_cancel_left l hpos.ne']
  have harg : ∀ (l m : ℤ),
      (2 : ℝ) ^ (k : ℤ) * ((2 : ℝ) ^ (-(k : ℤ)) * (i : ℝ) - (l : ℝ)) - (m : ℝ) =
        (i : ℝ) - ((2 ^ k * l + m : ℤ) : ℝ) := by
    intro l m; push_cast; rw [← zpow_natCast (2 : ℝ) k]
    calc (2 : ℝ) ^ (k : ℤ) * ((2 : ℝ) ^ (-(k : ℤ)) * (i : ℝ) - (l : ℝ)) - (m : ℝ)
        = ((2 : ℝ) ^ (k : ℤ) * (2 : ℝ) ^ (-(k : ℤ))) * (i : ℝ) -
            ((2 : ℝ) ^ (k : ℤ) * (l : ℝ) + (m : ℝ)) := by ring
      _ = (i : ℝ) - ((2 : ℝ) ^ (k : ℤ) * (l : ℝ) + (m : ℝ)) := by rw [two_zpow_mul_neg, one_mul]
  rw [tsum_eq_sum_of_supp (s := Sl) (fun l hne ↦ by
    have hphi_ne := right_ne_zero_of_mul hne
    rw [cardinal_eq_tsum_subdivisionIter_delta d k _] at hphi_ne
    obtain ⟨m, hm⟩ : ∃ m : ℤ, subdivisionIter (BSpline.cardinalMask d) k (Pi.single 0 1) m *
        BSpline.cardinal d ((2 : ℝ) ^ (k : ℤ) *
          ((2 : ℝ) ^ (-(k : ℤ)) * (i : ℝ) - (l : ℝ)) - (m : ℝ)) ≠ 0 := by
      by_contra hall; push Not at hall; exact hphi_ne (by simp_rw [hall]; exact tsum_zero)
    rw [harg l m] at hm
    have hmem_Sn : 2 ^ k * l + m ∈ Sn := by
      by_contra hnot_Sn; exact hm (by rw [hSn_zero _ hnot_Sn, mul_zero])
    exact hSl_mem _ hmem_Sn l (by convert left_ne_zero_of_mul hm using 2; omega)),
    tsum_eq_sum_of_supp (s := Sn) (fun n hne ↦ by
      by_contra hn; exact right_ne_zero_of_mul hne (hSn_zero n hn))]
  have hterm_l : ∀ l ∈ Sl,
      f₀ l * BSpline.cardinal d ((2 : ℝ) ^ (-(k : ℤ)) * (i : ℝ) - (l : ℝ)) =
      ∑ n ∈ Sn, subdivisionIter (BSpline.cardinalMask d) k (Pi.single 0 1) (n - 2 ^ k * l) *
        f₀ l * BSpline.cardinal d ((i : ℝ) - (n : ℝ)) := fun l _ ↦ by
    rw [cardinal_eq_tsum_subdivisionIter_delta d k _,
      tsum_eq_sum_of_supp (s := Sn.image fun n ↦ n - 2 ^ k * l) (fun m hm ↦ by
        rw [harg l m] at hm
        have hmem_Sn : 2 ^ k * l + m ∈ Sn := by
          by_contra hnot_Sn; exact right_ne_zero_of_mul hm (hSn_zero _ hnot_Sn)
        exact Finset.mem_image.mpr ⟨2 ^ k * l + m, hmem_Sn, by omega⟩),
      Finset.sum_image (fun n₁ _ n₂ _ h_eq ↦ by omega), Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [harg l (n - 2 ^ k * l), show 2 ^ k * l + (n - 2 ^ k * l) = n by omega]; ring
  rw [Finset.sum_congr rfl hterm_l, Finset.sum_comm]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [← Finset.sum_mul]; congr 1
  rw [subdivisionIter_eq_tsum_kernel ha k f₀ n,
    tsum_eq_sum_of_supp fun l hne ↦ hSl_mem n hn l (left_ne_zero_of_mul hne)]

private lemma cardinal_subdivision_error_bound {d : ℕ} (hd : 1 ≤ d)
    (f₀ : lp (fun _ : ℤ ↦ ℝ) ∞) (k : ℕ) (i : ℤ) :
    |subdivisionIter (BSpline.cardinalMask d) k f₀ i -
      (∑' l : ℤ, f₀ l * BSpline.cardinal d ((2 : ℝ) ^ (-(k : ℤ)) * (i : ℝ) - (l : ℝ)))| ≤
      (d : ℝ) * (1 / 2) ^ k * ‖backwardDiffLp f₀‖ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have ha := BSpline.finite_support_cardinalMask (m + 1)
  let b : ℤ → ℝ := fun l ↦ (1 / 2 : ℝ) * BSpline.cardinalMask m l
  have hb : (Function.support b).Finite :=
    (BSpline.finite_support_cardinalMask m).subset fun l hl h0 ↦ hl (by simp [b, h0])
  obtain ⟨hab, hb_nonneg, hb_even, hb_odd⟩ := cardinalMask_factorization m
  rw [cardinal_shift_series_dyadic_eq (m + 1) hd k f₀ i]
  let Sn : Finset ℤ := Finset.Icc (i - ((m + 1 : ℕ) : ℤ)) (i - 1)
  have hSn_phi : ∀ n : ℤ, n ∉ Sn → BSpline.cardinal (m + 1) ((i : ℝ) - (n : ℝ)) = 0 := by
    intro n hn; by_contra hne
    have hmem := (BSpline.support_cardinal hd).subset hne; rw [Set.mem_Ioo] at hmem
    push_cast at hmem; apply hn; rw [Finset.mem_Icc]
    have : i - (m : ℤ) - 2 < n := by
      exact_mod_cast (by linarith : (i : ℝ) - (m : ℝ) - 2 < (n : ℝ))
    have : n < i := by exact_mod_cast (by linarith : (n : ℝ) < (i : ℝ))
    exact ⟨by omega, by omega⟩
  have hpart_fin : ∑ n ∈ Sn, BSpline.cardinal (m + 1) ((i : ℝ) - (n : ℝ)) = 1 := by
    rw [← BSpline.tsum_cardinal_sub_int (m + 1) (i : ℝ),
      tsum_eq_sum_of_supp fun n hne ↦ by_contra fun hn ↦ hne (hSn_phi n hn)]
  rw [tsum_eq_sum_of_supp fun n hne ↦ by_contra fun hn ↦ right_ne_zero_of_mul hne (hSn_phi n hn)]
  have hdiff_eq :
      subdivisionIter (BSpline.cardinalMask (m + 1)) k f₀ i -
        ∑ n ∈ Sn, subdivisionIter (BSpline.cardinalMask (m + 1)) k f₀ n *
          BSpline.cardinal (m + 1) ((i : ℝ) - (n : ℝ)) =
      ∑ n ∈ Sn, (subdivisionIter (BSpline.cardinalMask (m + 1)) k f₀ i -
        subdivisionIter (BSpline.cardinalMask (m + 1)) k f₀ n) *
          BSpline.cardinal (m + 1) ((i : ℝ) - (n : ℝ)) := by
    conv_lhs =>
      rw [show subdivisionIter (BSpline.cardinalMask (m + 1)) k f₀ i =
        ∑ n ∈ Sn, subdivisionIter (BSpline.cardinalMask (m + 1)) k f₀ i *
          BSpline.cardinal (m + 1) ((i : ℝ) - (n : ℝ)) by rw [← Finset.mul_sum, hpart_fin, mul_one]]
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun n _ ↦ (sub_mul _ _ _).symm
  rw [hdiff_eq]
  have hnode_bound : ∀ n ∈ Sn,
      |subdivisionIter (BSpline.cardinalMask (m + 1)) k f₀ i -
        subdivisionIter (BSpline.cardinalMask (m + 1)) k f₀ n| ≤
      ((m + 1 : ℕ) : ℝ) * ((1 / 2) ^ k * ‖backwardDiffLp f₀‖) := by
    intro n hn; rw [Finset.mem_Icc] at hn
    obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hn.2)
    have htele : ∀ s : ℕ,
        |subdivisionIter (BSpline.cardinalMask (m + 1)) k f₀ (n + (s : ℤ)) -
          subdivisionIter (BSpline.cardinalMask (m + 1)) k f₀ n| ≤
        (s : ℝ) * ((1 / 2) ^ k * ‖backwardDiffLp f₀‖) := fun s ↦ by
      induction s with
      | zero => simp
      | succ s ihs =>
        have hstep := backwardDiff_subdivisionIter_norm_le ha hb hab hb_nonneg hb_even hb_odd
          f₀ k (n + ((s + 1 : ℕ) : ℤ))
        rw [TauCeti.bwdDiff_apply,
          show n + ((s + 1 : ℕ) : ℤ) - 1 = n + (s : ℤ) by push_cast; ring] at hstep
        calc |subdivisionIter (BSpline.cardinalMask (m + 1)) k f₀ (n + ((s + 1 : ℕ) : ℤ)) -
                subdivisionIter (BSpline.cardinalMask (m + 1)) k f₀ n|
            ≤ |subdivisionIter (BSpline.cardinalMask (m + 1)) k f₀ (n + ((s + 1 : ℕ) : ℤ)) -
                subdivisionIter (BSpline.cardinalMask (m + 1)) k f₀ (n + (s : ℤ))| +
              |subdivisionIter (BSpline.cardinalMask (m + 1)) k f₀ (n + (s : ℤ)) -
                subdivisionIter (BSpline.cardinalMask (m + 1)) k f₀ n| := abs_sub_le _ _ _
          _ ≤ (1 / 2) ^ k * ‖backwardDiffLp f₀‖ +
                (s : ℝ) * ((1 / 2) ^ k * ‖backwardDiffLp f₀‖) := add_le_add hstep ihs
          _ = ((s + 1 : ℕ) : ℝ) * ((1 / 2) ^ k * ‖backwardDiffLp f₀‖) := by push_cast; ring
    have h_ir : i = n + ((r + 1 : ℕ) : ℤ) := by
      have : (i : ℝ) = (n : ℝ) + ((r + 1 : ℕ) : ℝ) := by
        have h2 : (r : ℝ) = (i : ℝ) - 1 - (n : ℝ) := by exact_mod_cast hr.symm
        push_cast; linarith
      exact_mod_cast this
    rw [h_ir]
    exact (htele (r + 1)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : r + 1 ≤ m + 1)) (by positivity))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ n ∈ Sn, |(subdivisionIter (BSpline.cardinalMask (m + 1)) k f₀ i -
          subdivisionIter (BSpline.cardinalMask (m + 1)) k f₀ n) *
            BSpline.cardinal (m + 1) ((i : ℝ) - (n : ℝ))|
      ≤ ∑ n ∈ Sn, (((m + 1 : ℕ) : ℝ) * ((1 / 2) ^ k * ‖backwardDiffLp f₀‖)) *
          BSpline.cardinal (m + 1) ((i : ℝ) - (n : ℝ)) :=
        Finset.sum_le_sum fun n hn ↦ by
          rw [abs_mul, abs_of_nonneg (BSpline.cardinal_nonneg _ _)]
          exact mul_le_mul_of_nonneg_right (hnode_bound n hn) (BSpline.cardinal_nonneg _ _)
    _ = ((m + 1 : ℕ) : ℝ) * (1 / 2) ^ k * ‖backwardDiffLp f₀‖ := by
        rw [← Finset.mul_sum, hpart_fin, mul_one, mul_assoc]

private lemma exists_half_pow_mul_lt (C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → (1 / 2 : ℝ) ^ k * C < ε := by
  by_cases hC0 : C = 0
  · subst hC0; exact ⟨0, fun _ _ ↦ by simpa using hε⟩
  · obtain ⟨N, hN⟩ := exists_nat_gt (C / ε); refine ⟨N + 1, fun k hk ↦ ?_⟩
    have hk_lt : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self
    have hN_le : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : N ≤ k)
    have h1 : C / ε < (2 : ℝ) ^ k := by linarith
    rw [one_div, inv_pow, inv_mul_lt_iff₀ (by positivity)]; rwa [div_lt_iff₀ hε] at h1

/-- **Uniform convergence of cardinal B-spline subdivision**: for every degree `1 ≤ d`, the
stationary binary subdivision scheme with binomial mask `PaperLib.BSpline.cardinalMask d` converges
uniformly on dyadic grids to the cardinal B-spline `PaperLib.BSpline.cardinal d`. -/
theorem isConvergentScheme_cardinalBSpline {d : ℕ} (hd : 1 ≤ d) :
    IsConvergentScheme (BSpline.cardinalMask d) (BSpline.cardinal d) := by
  have hconv_lp : ∀ f₀ : lp (fun _ : ℤ ↦ ℝ) ∞,
      ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ i : ℤ,
        |subdivisionIter (BSpline.cardinalMask d) k f₀ i -
          (∑' l : ℤ, f₀ l * BSpline.cardinal d ((2 : ℝ) ^ (-(k : ℤ)) * (i : ℝ) - (l : ℝ)))| <
          ε := by
    intro f₀ ε hε
    obtain ⟨K, hK⟩ := exists_half_pow_mul_lt ((d : ℝ) * ‖backwardDiffLp f₀‖) ε (by positivity) hε
    refine ⟨K, fun k hk i ↦ (cardinal_subdivision_error_bound hd f₀ k i).trans_lt ?_⟩
    rw [show (d : ℝ) * (1 / 2) ^ k * ‖backwardDiffLp f₀‖ =
      (1 / 2 : ℝ) ^ k * ((d : ℝ) * ‖backwardDiffLp f₀‖) by ring]
    exact hK k hk
  refine ⟨BSpline.finite_support_cardinalMask d, BSpline.continuous_cardinal hd,
    ⟨1, ((BSpline.cardinal_pos_iff hd 1).mpr
      ⟨zero_lt_one, by exact_mod_cast (by omega : 1 < d + 1)⟩).ne'⟩,
    fun f₀ ↦ ⟨fun t ↦ ∑' l : ℤ, f₀ l * BSpline.cardinal d (t - (l : ℝ)),
      cardinal_shift_series_continuous d hd f₀, hconv_lp f₀⟩,
    fun ε hε ↦ ?_⟩
  obtain ⟨K, hK⟩ := hconv_lp (lp.single ∞ 0 1) ε hε
  refine ⟨K, fun k hk i ↦ ?_⟩
  have hdelta_sum :
      (∑' l : ℤ, (Pi.single (0 : ℤ) (1 : ℝ) : ℤ → ℝ) l *
        BSpline.cardinal d ((2 : ℝ) ^ (-(k : ℤ)) * (i : ℝ) - (l : ℝ))) =
      BSpline.cardinal d ((2 : ℝ) ^ (-(k : ℤ)) * (i : ℝ)) := by
    rw [tsum_eq_single 0]
    · simp
    · intro l hl; rw [Pi.single_eq_of_ne hl, zero_mul]
  have hK' := hK k hk i
  simp only [lp.coeFn_single, lp.single_apply] at hK'
  rwa [hdelta_sum] at hK'

/-- **Haar sharpness counterexample**: at degree `d = 0`, the mask `PaperLib.BSpline.cardinalMask 0`
admits no continuous basic limit function `φ` making
`PaperLib.Subdivision.IsConvergentScheme (PaperLib.BSpline.cardinalMask 0) φ` hold. -/
theorem not_isConvergentScheme_cardinalBSpline_zero :
    ¬ ∃ φ, IsConvergentScheme (BSpline.cardinalMask 0) φ := by
  rintro ⟨φ, h⟩
  have hsupp : Function.support (BSpline.cardinalMask 0) ⊆ Set.Icc (0 : ℤ) 1 := by
    intro l hl; rw [Function.mem_support] at hl; rw [Set.mem_Icc]
    exact ⟨by by_contra hlt; exact hl (BSpline.cardinalMask_eq_zero_of_lt_zero 0 (not_le.mp hlt)),
      by by_contra hgt; exact hl (BSpline.cardinalMask_eq_zero_of_gt 0 (by omega))⟩
  have hphi_supp : Function.support φ ⊆ Set.Ioo (0 : ℝ) ((0 : ℕ) + 1) := by
    simpa using h.support_subset_Ioo_of_mask_subset hsupp
  have ⟨hd1, _⟩ := h.mask_support_subset_of_support_subset (d := 0) hphi_supp
  omega

end CardinalBSplineConvergence

end PaperLib.Subdivision
