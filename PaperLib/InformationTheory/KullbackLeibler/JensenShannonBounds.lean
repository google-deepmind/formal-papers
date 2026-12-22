module

public import PaperLib.InformationTheory.KullbackLeibler.FiniteJensenShannon
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Topsøe Bounds on Finite Jensen–Shannon Divergence, Hellinger Metric, and Fisher–Rao Angle

Global non-asymptotic comparisons between the finite Jensen–Shannon divergence
(`InformationTheory.finiteJSD`, `InformationTheory.finiteJSDBase2`), Hellinger and Bhattacharyya
geometry, triangular discrimination, total variation, and the Bhattacharyya / Fisher–Rao angle on
finite probability simplices `Convexity.StdSimplex ℝ ι`:

1. **Bhattacharyya, Hellinger, and triangular primitives**:
   `InformationTheory.simplexBhattacharyya`, `InformationTheory.simplexHellingerSq`,
   `InformationTheory.simplexHellingerDist`, `InformationTheory.simplexTriangularDiscrim`,
   Euclidean chord identities, and the metric triangle inequality for `simplexHellingerDist`.
2. **Topsøe's Hellinger and Fisher–Rao inequalities**: sharp two-sided Hellinger sandwiches with
   equality characterizations, cubic Bhattacharyya-angle comparison
   `InformationTheory.arccos_sub_sqrt_two_mul_hellinger_bounds`, and global bi-Lipschitz comparisons
   with $\arccos B(p, q)$.
3. **Triangular discrimination and Pinsker–Lin $\ell^1$ bounds**: $\frac{1}{4}\Delta \le
   D_{\mathrm{JS}} \le \frac{\log 2}{2}\Delta$ and $\frac{1}{8}\|p - q\|_1^2 \le
   D_{\mathrm{JS}} \le \frac{\log 2}{2}\|p - q\|_1$.

## Main declarations

- `InformationTheory.simplexBhattacharyya`, `InformationTheory.simplexHellingerSq`,
  `InformationTheory.simplexHellingerDist`, `InformationTheory.simplexTriangularDiscrim`,
  `InformationTheory.simplexHellingerSq_eq_one_sub_simplexBhattacharyya`,
  `InformationTheory.sum_sq_sqrt_sub_eq_two_mul_one_sub_simplexBhattacharyya`,
  `InformationTheory.simplexHellingerDist_eq_sqrt_two_mul_sin`,
  `InformationTheory.sqrt_sum_sq_sqrt_sub_eq_two_mul_sin_arccos_div_two`,
  `InformationTheory.simplexHellingerDist_triangle`.
- `InformationTheory.log_two_mul_simplexHellingerSq_le_finiteJSD`,
  `InformationTheory.finiteJSD_le_simplexHellingerSq`,
  `InformationTheory.half_mul_simplexHellingerSq_le_finiteJSD`,
  `InformationTheory.simplexHellingerSq_le_neg_log_simplexBhattacharyya`,
  `InformationTheory.finiteJSD_eq_simplexHellingerSq_iff`,
  `InformationTheory.finiteJSD_eq_log_two_mul_simplexHellingerSq_iff`,
  `InformationTheory.arccos_sub_sqrt_two_mul_hellinger_bounds`,
  `InformationTheory.sqrt_log_two_div_pi_mul_geodesic_le_sqrt_log_two_mul_simplexHellingerDist`,
  `InformationTheory.sqrt_log_two_mul_simplexHellingerDist_le_finiteJSDist`,
  `InformationTheory.finiteJSDist_le_simplexHellingerDist`,
  `InformationTheory.simplexHellingerDist_le_inv_two_sqrt_two_mul_geodesic`,
  `InformationTheory.finiteJSDistBase2_le_arccos_div_sqrt_two_log_two`,
  `InformationTheory.two_div_pi_mul_arccos_le_finiteJSDistBase2`.
- `InformationTheory.quarter_mul_simplexTriangularDiscrim_le_finiteJSD`,
  `InformationTheory.finiteJSD_le_log_two_div_two_mul_simplexTriangularDiscrim`,
  `InformationTheory.one_eighth_mul_l1_sq_le_finiteJSD`,
  `InformationTheory.finiteJSD_le_log_two_div_two_mul_l1`.

## References

* Brian Keith-Norambuena, *An Information-Geometric Justification for Composite Coherence in
  Event-Based Narrative Extraction*, arXiv:2606.29118 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset Real Set
open scoped BigOperators

namespace InformationTheory

section HellingerAndFisherRao

/-- **Bhattacharyya coefficient** $B(p, q) = \sum_{i \in \iota} \sqrt{p_i q_i}$. -/
def simplexBhattacharyya {ι : Type*} [Fintype ι] (p q : Convexity.StdSimplex ℝ ι) : ℝ :=
  ∑ i : ι, √(p.weights i * q.weights i)

/-- Definitional unfolding of `InformationTheory.simplexBhattacharyya`. -/
lemma simplexBhattacharyya_def {ι : Type*} [Fintype ι] (p q : Convexity.StdSimplex ℝ ι) :
    simplexBhattacharyya p q = ∑ i : ι, √(p.weights i * q.weights i) := by rfl

/-- **Squared Hellinger distance**
$H^2(p, q) = \frac{1}{2} \sum_{i \in \iota} (\sqrt{p_i} - \sqrt{q_i})^2$. -/
def simplexHellingerSq {ι : Type*} [Fintype ι] (p q : Convexity.StdSimplex ℝ ι) : ℝ :=
  (1 / 2) * ∑ i : ι, (√(p.weights i) - √(q.weights i)) ^ 2

/-- Definitional unfolding of `InformationTheory.simplexHellingerSq`. -/
lemma simplexHellingerSq_def {ι : Type*} [Fintype ι] (p q : Convexity.StdSimplex ℝ ι) :
    simplexHellingerSq p q = (1 / 2) * ∑ i : ι, (√(p.weights i) - √(q.weights i)) ^ 2 := by rfl

/-- **Hellinger metric** $H(p, q) = \sqrt{H^2(p, q)}$ on $\Delta_\iota$. -/
def simplexHellingerDist {ι : Type*} [Fintype ι] (p q : Convexity.StdSimplex ℝ ι) : ℝ :=
  √(simplexHellingerSq p q)

/-- Definitional unfolding of `InformationTheory.simplexHellingerDist`. -/
lemma simplexHellingerDist_def {ι : Type*} [Fintype ι] (p q : Convexity.StdSimplex ℝ ι) :
    simplexHellingerDist p q = √(simplexHellingerSq p q) := by rfl

/-- **Triangular discrimination**
$\Delta(p, q) = \sum_{p_i + q_i > 0} \frac{(p_i - q_i)^2}{p_i + q_i}$ on $\Delta_\iota$. -/
def simplexTriangularDiscrim {ι : Type*} [Fintype ι] (p q : Convexity.StdSimplex ℝ ι) : ℝ :=
  ∑ i : ι, if p.weights i + q.weights i = 0 then 0
    else (p.weights i - q.weights i) ^ 2 / (p.weights i + q.weights i)

/-- Definitional unfolding of `InformationTheory.simplexTriangularDiscrim`. -/
lemma simplexTriangularDiscrim_def {ι : Type*} [Fintype ι] (p q : Convexity.StdSimplex ℝ ι) :
    simplexTriangularDiscrim p q = ∑ i : ι, if p.weights i + q.weights i = 0 then 0
      else (p.weights i - q.weights i) ^ 2 / (p.weights i + q.weights i) := by rfl

/-- Identity $H^2(p, q) = 1 - B(p, q)$ on the probability simplex. -/
theorem simplexHellingerSq_eq_one_sub_simplexBhattacharyya {ι : Type*} [Fintype ι]
    (p q : Convexity.StdSimplex ℝ ι) :
    simplexHellingerSq p q = 1 - simplexBhattacharyya p q := by
  rw [simplexHellingerSq_def, simplexBhattacharyya_def]
  have hterm : ∀ i : ι, (√(p.weights i) - √(q.weights i)) ^ 2 =
      p.weights i + q.weights i - 2 * √(p.weights i * q.weights i) := fun i ↦ by
    rw [sub_sq, Real.sq_sqrt (p.weights_nonneg i), Real.sq_sqrt (q.weights_nonneg i),
      Real.sqrt_mul (p.weights_nonneg i)]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    p.total_of_fintype, q.total_of_fintype]; ring

/-- Unhalved Euclidean Hellinger chord identity
$\sum_{i \in \iota} (\sqrt{p_i} - \sqrt{q_i})^2 = 2 (1 - B(p, q))$. -/
theorem sum_sq_sqrt_sub_eq_two_mul_one_sub_simplexBhattacharyya {ι : Type*} [Fintype ι]
    (p q : Convexity.StdSimplex ℝ ι) :
    ∑ i : ι, (√(p.weights i) - √(q.weights i)) ^ 2 = 2 * (1 - simplexBhattacharyya p q) := by
  have h := simplexHellingerSq_eq_one_sub_simplexBhattacharyya p q
  rw [simplexHellingerSq_def] at h; linarith

/-- Nonnegativity of `InformationTheory.simplexBhattacharyya`. -/
@[simp] theorem simplexBhattacharyya_nonneg {ι : Type*} [Fintype ι]
    (p q : Convexity.StdSimplex ℝ ι) : 0 ≤ simplexBhattacharyya p q :=
  Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _

/-- Self-affinity `simplexBhattacharyya p p = 1`. -/
@[simp, grind =] theorem simplexBhattacharyya_self {ι : Type*} [Fintype ι]
    (p : Convexity.StdSimplex ℝ ι) : simplexBhattacharyya p p = 1 := by
  simp only [simplexBhattacharyya_def, Real.sqrt_mul_self (p.weights_nonneg _), p.total_of_fintype]

/-- Symmetry of `InformationTheory.simplexBhattacharyya`. -/
theorem simplexBhattacharyya_comm {ι : Type*} [Fintype ι] (p q : Convexity.StdSimplex ℝ ι) :
    simplexBhattacharyya p q = simplexBhattacharyya q p := by
  simp only [simplexBhattacharyya_def, mul_comm]

/-- Nonnegativity of `InformationTheory.simplexHellingerSq`. -/
@[simp] theorem simplexHellingerSq_nonneg {ι : Type*} [Fintype ι]
    (p q : Convexity.StdSimplex ℝ ι) : 0 ≤ simplexHellingerSq p q :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Upper bound `simplexBhattacharyya p q ≤ 1`. -/
theorem simplexBhattacharyya_le_one {ι : Type*} [Fintype ι] (p q : Convexity.StdSimplex ℝ ι) :
    simplexBhattacharyya p q ≤ 1 := by
  linarith [simplexHellingerSq_nonneg p q, simplexHellingerSq_eq_one_sub_simplexBhattacharyya p q]

/-- Upper bound `simplexHellingerSq p q ≤ 1`. -/
theorem simplexHellingerSq_le_one {ι : Type*} [Fintype ι] (p q : Convexity.StdSimplex ℝ ι) :
    simplexHellingerSq p q ≤ 1 := by
  linarith [simplexBhattacharyya_nonneg p q, simplexHellingerSq_eq_one_sub_simplexBhattacharyya p q]

/-- Zero self-divergence for `InformationTheory.simplexHellingerSq`. -/
@[simp, grind =] theorem simplexHellingerSq_self {ι : Type*} [Fintype ι]
    (p : Convexity.StdSimplex ℝ ι) : simplexHellingerSq p p = 0 := by simp [simplexHellingerSq_def]

/-- Symmetry of `InformationTheory.simplexHellingerSq`. -/
theorem simplexHellingerSq_comm {ι : Type*} [Fintype ι] (p q : Convexity.StdSimplex ℝ ι) :
    simplexHellingerSq p q = simplexHellingerSq q p := by
  simp only [simplexHellingerSq_def, sub_sq_comm]

/-- Definiteness of `InformationTheory.simplexHellingerSq`. -/
@[simp, grind =] theorem simplexHellingerSq_eq_zero_iff {ι : Type*} [Fintype ι]
    (p q : Convexity.StdSimplex ℝ ι) : simplexHellingerSq p q = 0 ↔ p = q := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ simplexHellingerSq_self p⟩
  rw [simplexHellingerSq_def, mul_eq_zero, or_iff_right (by norm_num),
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at h
  ext i
  exact (Real.sqrt_inj (p.weights_nonneg i) (q.weights_nonneg i)).1
    (sub_eq_zero.1 (sq_eq_zero_iff.1 (h i (Finset.mem_univ i))))

/-- Nonnegativity of `InformationTheory.simplexHellingerDist`. -/
@[simp] theorem simplexHellingerDist_nonneg {ι : Type*} [Fintype ι]
    (p q : Convexity.StdSimplex ℝ ι) : 0 ≤ simplexHellingerDist p q := Real.sqrt_nonneg _

/-- Zero self-distance for `InformationTheory.simplexHellingerDist`. -/
@[simp, grind =] theorem simplexHellingerDist_self {ι : Type*} [Fintype ι]
    (p : Convexity.StdSimplex ℝ ι) : simplexHellingerDist p p = 0 := by
  simp [simplexHellingerDist_def]

/-- Symmetry of `InformationTheory.simplexHellingerDist`. -/
theorem simplexHellingerDist_comm {ι : Type*} [Fintype ι] (p q : Convexity.StdSimplex ℝ ι) :
    simplexHellingerDist p q = simplexHellingerDist q p := by
  rw [simplexHellingerDist_def, simplexHellingerSq_comm, ← simplexHellingerDist_def]

/-- Definiteness of `InformationTheory.simplexHellingerDist`. -/
@[simp, grind =] theorem simplexHellingerDist_eq_zero_iff {ι : Type*} [Fintype ι]
    (p q : Convexity.StdSimplex ℝ ι) : simplexHellingerDist p q = 0 ↔ p = q := by
  rw [simplexHellingerDist_def, Real.sqrt_eq_zero (simplexHellingerSq_nonneg p q),
    simplexHellingerSq_eq_zero_iff]

/-- Triangle inequality for `InformationTheory.simplexHellingerDist`. -/
theorem simplexHellingerDist_triangle {ι : Type*} [Fintype ι]
    (p q r : Convexity.StdSimplex ℝ ι) :
    simplexHellingerDist p r ≤ simplexHellingerDist p q + simplexHellingerDist q r := by
  let emb : Convexity.StdSimplex ℝ ι → EuclideanSpace ℝ ι :=
    fun s ↦ WithLp.toLp 2 (fun i ↦ (1 / √2) * √(s.weights i))
  have hdist : ∀ u v : Convexity.StdSimplex ℝ ι,
      dist (emb u) (emb v) = simplexHellingerDist u v := fun u v ↦ by
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      simplexHellingerDist_def, simplexHellingerSq_def, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [emb, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, ← mul_sub, mul_pow, one_div,
      inv_pow, Real.sq_sqrt zero_le_two]
  rw [← hdist p r, ← hdist p q, ← hdist q r]; exact dist_triangle _ _ _

/-- Nonnegativity of `InformationTheory.simplexTriangularDiscrim`. -/
@[simp] theorem simplexTriangularDiscrim_nonneg {ι : Type*} [Fintype ι]
    (p q : Convexity.StdSimplex ℝ ι) : 0 ≤ simplexTriangularDiscrim p q := by
  rw [simplexTriangularDiscrim_def]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact div_nonneg (sq_nonneg _) (add_nonneg (p.weights_nonneg i) (q.weights_nonneg i))

/-- Zero self-divergence for `InformationTheory.simplexTriangularDiscrim`. -/
@[simp, grind =] theorem simplexTriangularDiscrim_self {ι : Type*} [Fintype ι]
    (p : Convexity.StdSimplex ℝ ι) : simplexTriangularDiscrim p p = 0 := by
  simp [simplexTriangularDiscrim_def]

/-- Symmetry of `InformationTheory.simplexTriangularDiscrim`. -/
theorem simplexTriangularDiscrim_comm {ι : Type*} [Fintype ι] (p q : Convexity.StdSimplex ℝ ι) :
    simplexTriangularDiscrim p q = simplexTriangularDiscrim q p := by
  rw [simplexTriangularDiscrim_def, simplexTriangularDiscrim_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [add_comm (p.weights i)]; split_ifs <;> [rfl; rw [sub_sq_comm]]

private lemma pos_of_one_lt_of_deriv2_pos (f f' f'' : ℝ → ℝ)
    (hf0 : f 1 = 0) (hf'0 : f' 1 = 0)
    (hf : ∀ s ∈ Set.Ici (1 : ℝ), HasDerivAt f (f' s) s)
    (hf' : ∀ s ∈ Set.Ici (1 : ℝ), HasDerivAt f' (f'' s) s)
    (hf'' : ∀ s : ℝ, 1 < s → 0 < f'' s) {t : ℝ} (ht : 1 < t) : 0 < f t := by
  have hmono' : StrictMonoOn f' (Set.Ici 1) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 1)
      (fun s hs ↦ (hf' s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hf' s (interior_subset hs)).hasDerivWithinAt)
      (fun s hs ↦ hf'' s (by simpa using hs))
  have hmono : StrictMonoOn f (Set.Ici 1) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 1)
      (fun s hs ↦ (hf s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hf s (interior_subset hs)).hasDerivWithinAt)
      (fun s hs ↦ hf'0 ▸ hmono' (le_rfl : (1 : ℝ) ∈ Set.Ici 1) (interior_subset hs)
        (by simpa using hs))
  exact hf0 ▸ hmono (le_rfl : (1 : ℝ) ∈ Set.Ici 1) ht.le ht

private lemma nonneg_on_Ico_of_deriv2_nonneg (f f' f'' : ℝ → ℝ)
    (hf0 : f 0 = 0) (hf'0 : f' 0 = 0)
    (hf : ∀ s ∈ Set.Ico (0 : ℝ) 1, HasDerivAt f (f' s) s)
    (hf' : ∀ s ∈ Set.Ico (0 : ℝ) 1, HasDerivAt f' (f'' s) s)
    (hf'' : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ f'' s) :
    ∀ s ∈ Set.Ico (0 : ℝ) 1, 0 ≤ f s := by
  have hmono' : MonotoneOn f' (Set.Ico 0 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 1)
      (fun s hs ↦ (hf' s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hf' s (interior_subset hs)).hasDerivWithinAt)
      (fun s hs ↦ hf'' s (by simpa using hs))
  have hmono : MonotoneOn f (Set.Ico 0 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 1)
      (fun s hs ↦ (hf s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hf s (interior_subset hs)).hasDerivWithinAt)
      (fun s hs ↦ hf'0 ▸ hmono' (Set.left_mem_Ico.2 zero_lt_one) (interior_subset hs)
        (by simpa using (interior_subset hs : s ∈ Set.Ico 0 1).1))
  intro s hs; exact hf0 ▸ hmono (Set.left_mem_Ico.2 zero_lt_one) hs hs.1

private lemma hasDerivAt_log_two_sq_div {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun s : ℝ ↦ Real.log (2 * s ^ 2 / (s ^ 2 + 1))) (2 / (s * (s ^ 2 + 1))) s := by
  have ha : HasDerivAt (fun s : ℝ ↦ 2 * s ^ 2) (4 * s) s :=
    ((hasDerivAt_pow 2 s).const_mul 2).congr_deriv (by ring)
  have hb : HasDerivAt (fun s : ℝ ↦ s ^ 2 + 1) (2 * s) s :=
    ((hasDerivAt_pow 2 s).add_const 1).congr_deriv (by ring)
  have hdiv : HasDerivAt (fun s : ℝ ↦ 2 * s ^ 2 / (s ^ 2 + 1)) (4 * s / (s ^ 2 + 1) ^ 2) s := by
    refine (ha.div hb (by positivity)).congr_deriv ?_; field_simp; ring
  refine (hdiv.log (div_pos (by positivity) (by positivity)).ne').congr_deriv ?_
  field_simp [hs.ne']; ring

private lemma hasDerivAt_log_two_div {s : ℝ} :
    HasDerivAt (fun s : ℝ ↦ Real.log (2 / (s ^ 2 + 1))) (-2 * s / (s ^ 2 + 1)) s := by
  have hb : HasDerivAt (fun s : ℝ ↦ s ^ 2 + 1) (2 * s) s :=
    ((hasDerivAt_pow 2 s).add_const 1).congr_deriv (by ring)
  have hdiv : HasDerivAt (fun s : ℝ ↦ 2 / (s ^ 2 + 1)) (-4 * s / (s ^ 2 + 1) ^ 2) s := by
    refine ((hasDerivAt_const s (2 : ℝ)).div hb (by positivity)).congr_deriv ?_; field_simp; ring
  refine (hdiv.log (div_pos zero_lt_two (by positivity)).ne').congr_deriv ?_; field_simp; ring

private lemma hasDerivAt_sq_mul_log_two_sq_div {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun s : ℝ ↦ s ^ 2 * Real.log (2 * s ^ 2 / (s ^ 2 + 1)))
      (2 * s * Real.log (2 * s ^ 2 / (s ^ 2 + 1)) + 2 * s / (s ^ 2 + 1)) s := by
  refine ((hasDerivAt_pow 2 s).mul (hasDerivAt_log_two_sq_div hs)).congr_deriv ?_
  field_simp [hs.ne']; ring

private lemma hellinger_phi_pos_of_one_lt {t : ℝ} (ht : 1 < t) :
    0 < (t ^ 2 + 1) / 2 - t -
      (1 / 2) * (t ^ 2 * Real.log (2 * t ^ 2 / (t ^ 2 + 1)) + Real.log (2 / (t ^ 2 + 1))) := by
  let φ : ℝ → ℝ := fun s ↦ (s ^ 2 + 1) / 2 - s -
    (1 / 2) * (s ^ 2 * Real.log (2 * s ^ 2 / (s ^ 2 + 1)) + Real.log (2 / (s ^ 2 + 1)))
  let φ' : ℝ → ℝ := fun s ↦ s - 1 - s * Real.log (2 * s ^ 2 / (s ^ 2 + 1))
  let φ'' : ℝ → ℝ := fun s ↦ (s ^ 2 - 1) / (s ^ 2 + 1) - Real.log (2 * s ^ 2 / (s ^ 2 + 1))
  have h1_arg : (2 * (1 : ℝ) ^ 2 / ((1 : ℝ) ^ 2 + 1)) = 1 := by norm_num
  have h2_arg : ((2 : ℝ) / ((1 : ℝ) ^ 2 + 1)) = 1 := by norm_num
  refine pos_of_one_lt_of_deriv2_pos φ φ' φ''
    (by dsimp [φ]; rw [h1_arg, h2_arg, Real.log_one]; ring)
    (by dsimp [φ']; rw [h1_arg, Real.log_one]; ring)
    (fun s hs ↦ ?_) (fun s hs ↦ ?_) (fun s hs1 ↦ ?_) ht
  · have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs
    have hpoly : HasDerivAt (fun s : ℝ ↦ (s ^ 2 + 1) / 2 - s) (s - 1) s :=
      ((((hasDerivAt_pow 2 s).add_const 1).div_const 2).sub (hasDerivAt_id s)).congr_deriv (by ring)
    refine (hpoly.sub (((hasDerivAt_sq_mul_log_two_sq_div hs_pos).add
      hasDerivAt_log_two_div).const_mul (1 / 2))).congr_deriv ?_
    dsimp [φ']; field_simp [hs_pos.ne']; ring
  · have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs
    refine (((hasDerivAt_id s).sub_const 1).sub
      ((hasDerivAt_id s).mul (hasDerivAt_log_two_sq_div hs_pos))).congr_deriv ?_
    dsimp [φ'']; field_simp [hs_pos.ne']; ring
  · set w := 2 * s ^ 2 / (s ^ 2 + 1)
    have hw_gt1 : 1 < w := by dsimp [w]; rw [one_lt_div (by positivity)]; nlinarith
    have hlog_lt := Real.log_lt_sub_one_of_pos (zero_lt_one.trans hw_gt1) hw_gt1.ne'
    have hw_sub : w - 1 = (s ^ 2 - 1) / (s ^ 2 + 1) := by dsimp [w]; field_simp; ring
    dsimp [φ'']; linarith

private lemma hellinger_psi_pos_of_one_lt {t : ℝ} (ht : 1 < t) :
    0 < (1 / 2) * (t ^ 2 * Real.log (2 * t ^ 2 / (t ^ 2 + 1)) + Real.log (2 / (t ^ 2 + 1))) -
      Real.log 2 * ((t ^ 2 + 1) / 2 - t) := by
  let ψ : ℝ → ℝ := fun s ↦ (1 / 2) *
    (s ^ 2 * Real.log (2 * s ^ 2 / (s ^ 2 + 1)) + Real.log (2 / (s ^ 2 + 1))) -
      Real.log 2 * ((s ^ 2 + 1) / 2 - s)
  let ψ' : ℝ → ℝ := fun s ↦ Real.log 2 + s * Real.log (s ^ 2 / (s ^ 2 + 1))
  let ψ'' : ℝ → ℝ := fun s ↦ Real.log (s ^ 2 / (s ^ 2 + 1)) + 2 / (s ^ 2 + 1)
  refine pos_of_one_lt_of_deriv2_pos ψ ψ' ψ''
    (by dsimp [ψ]; rw [one_pow, one_mul]; norm_num)
    (by
      dsimp [ψ']
      rw [show (1 : ℝ) * Real.log ((1 : ℝ) ^ 2 / ((1 : ℝ) ^ 2 + 1)) = Real.log 2⁻¹ by norm_num,
        Real.log_inv]; ring)
    (fun s hs ↦ ?_) (fun s hs ↦ ?_) (fun s hs1 ↦ ?_) ht
  · have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs
    have hpoly : HasDerivAt (fun s : ℝ ↦ Real.log 2 * ((s ^ 2 + 1) / 2 - s))
        (Real.log 2 * (s - 1)) s :=
      ((((hasDerivAt_pow 2 s).add_const 1).div_const 2).sub (hasDerivAt_id s)).const_mul
        (Real.log 2) |>.congr_deriv (by ring)
    refine (((hasDerivAt_sq_mul_log_two_sq_div hs_pos).add hasDerivAt_log_two_div).const_mul
      (1 / 2) |>.sub hpoly).congr_deriv ?_
    dsimp [ψ']
    rw [show 2 * s ^ 2 / (s ^ 2 + 1) = 2 * (s ^ 2 / (s ^ 2 + 1)) by ring,
      Real.log_mul two_ne_zero (by positivity)]
    field_simp [hs_pos.ne']; ring
  · have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs
    have ha : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * s) s :=
      (hasDerivAt_pow 2 s).congr_deriv (by ring)
    have hb : HasDerivAt (fun s : ℝ ↦ s ^ 2 + 1) (2 * s) s :=
      ((hasDerivAt_pow 2 s).add_const 1).congr_deriv (by ring)
    have hdiv : HasDerivAt (fun s : ℝ ↦ s ^ 2 / (s ^ 2 + 1)) (2 * s / (s ^ 2 + 1) ^ 2) s := by
      refine (ha.div hb (by positivity)).congr_deriv ?_; field_simp; ring
    have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (s ^ 2 / (s ^ 2 + 1)))
        (2 / (s * (s ^ 2 + 1))) s := by
      refine (hdiv.log (div_pos (by positivity) (by positivity)).ne').congr_deriv ?_
      field_simp [hs_pos.ne']
    refine (((hasDerivAt_id s).mul hlog).const_add (Real.log 2)).congr_deriv ?_
    dsimp [ψ'']; field_simp [hs_pos.ne']
  · set w := (s ^ 2 + 1) / s ^ 2
    have hw_gt1 : 1 < w := by dsimp [w]; rw [one_lt_div (by positivity)]; linarith
    have hlog_lt := Real.log_lt_sub_one_of_pos (zero_lt_one.trans hw_gt1) hw_gt1.ne'
    have hlog_eq : Real.log (s ^ 2 / (s ^ 2 + 1)) = -Real.log w := by rw [← Real.log_inv, inv_div]
    have hcmp : w - 1 < 2 / (s ^ 2 + 1) := by
      dsimp [w]; rw [sub_lt_iff_lt_add']
      have hdiff : 2 / (s ^ 2 + 1) - 1 / s ^ 2 = (s ^ 2 - 1) / (s ^ 2 * (s ^ 2 + 1)) := by
        field_simp; ring
      have hpos : 0 < (s ^ 2 - 1) / (s ^ 2 * (s ^ 2 + 1)) := div_pos (by nlinarith) (by positivity)
      have hw_sub : (s ^ 2 + 1) / s ^ 2 = 1 + 1 / s ^ 2 := by field_simp
      linarith
    dsimp [ψ'']; linarith

private lemma pointwise_jsd_hellinger_bounds {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.log 2 * ((1 / 2) * (√x - √y) ^ 2) ≤ finiteJSKernel x y ∧
      finiteJSKernel x y ≤ (1 / 2) * (√x - √y) ^ 2 ∧
      (finiteJSKernel x y = (1 / 2) * (√x - √y) ^ 2 ↔ x = y) ∧
      (finiteJSKernel x y = Real.log 2 * ((1 / 2) * (√x - √y) ^ 2) ↔ x * y * (x - y) = 0) := by
  wlog hyx : y ≤ x generalizing x y
  · obtain ⟨h1, h2, h3, h4⟩ := this hy hx (le_of_not_ge hyx)
    rw [finiteJSKernel_comm, sub_sq_comm (√y) (√x)] at h1 h2 h3 h4
    refine ⟨h1, h2, h3.trans eq_comm, h4.trans ?_⟩
    constructor <;> intro h <;> linear_combination -h
  rcases hy.eq_or_lt with rfl | hy_pos
  · have heq0 : finiteJSKernel x 0 = Real.log 2 * ((1 / 2) * (√x - √0) ^ 2) := by
      rw [finiteJSKernel_zero_right, Real.sqrt_zero, sub_zero, Real.sq_sqrt hx]; ring
    have hlog_lt1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    refine ⟨heq0.ge, ?_, ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩, iff_of_true heq0 (by simp)⟩
    · rw [finiteJSKernel_zero_right, Real.sqrt_zero, sub_zero, Real.sq_sqrt hx]
      exact (mul_le_mul_of_nonneg_right (by linarith) hx).trans_eq rfl
    · rw [finiteJSKernel_zero_right, Real.sqrt_zero, sub_zero, Real.sq_sqrt hx] at h
      exact (mul_eq_zero.1 (by linarith : (1 - Real.log 2) * x = 0)).resolve_left (by linarith)
  rcases hyx.eq_or_lt with rfl | hlt
  · simp
  · have hx_pos : 0 < x := hy_pos.trans hlt
    set t := √(x / y)
    have ht_gt1 : 1 < t := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one ((one_lt_div hy_pos).2 hlt)
    have ht_sq : t ^ 2 = x / y := Real.sq_sqrt (div_nonneg hx hy)
    have h_js_scale : finiteJSKernel x y = y * ((1 / 2) *
        (t ^ 2 * Real.log (2 * t ^ 2 / (t ^ 2 + 1)) + Real.log (2 / (t ^ 2 + 1)))) := by
      have hxy : 0 < x + y := by positivity
      rw [finiteJSKernel_of_add_pos hxy, ht_sq,
        show 2 * x / (x + y) = 2 * (x / y) / (x / y + 1) by field_simp [hy_pos.ne'],
        show 2 * y / (x + y) = 2 / (x / y + 1) by field_simp [hy_pos.ne']]
      field_simp [hy_pos.ne']
    have h_hell_scale : (1 / 2) * (√x - √y) ^ 2 = y * ((t ^ 2 + 1) / 2 - t) := by
      dsimp [t]; rw [sub_sq, Real.sq_sqrt hx, Real.sq_sqrt hy,
        Real.sq_sqrt (div_nonneg hx hy), Real.sqrt_div hx y]
      field_simp [(Real.sqrt_pos.2 hy_pos).ne']
      have hsy : √y * √y = y := Real.mul_self_sqrt hy
      linear_combination -2 * √x * hsy
    have h1 : Real.log 2 * ((1 / 2) * (√x - √y) ^ 2) < finiteJSKernel x y := by
      rw [h_js_scale, h_hell_scale]; nlinarith [hellinger_psi_pos_of_one_lt ht_gt1]
    have h2 : finiteJSKernel x y < (1 / 2) * (√x - √y) ^ 2 := by
      rw [h_js_scale, h_hell_scale]; nlinarith [hellinger_phi_pos_of_one_lt ht_gt1]
    refine ⟨h1.le, h2.le, ⟨fun h ↦ False.elim (h2.ne h), fun h ↦ False.elim (hlt.ne' h)⟩,
      ⟨fun h ↦ False.elim (h1.ne' h), fun h ↦ ?_⟩⟩
    rcases mul_eq_zero.1 h with hxy0 | hsub0
    · rcases mul_eq_zero.1 hxy0 with rfl | rfl <;> linarith
    · exact False.elim (hlt.ne' (sub_eq_zero.1 hsub0))

/-- **Topsøe's Hellinger lower bound**: $(\log 2) H^2(p, q) \le D_{\mathrm{JS}}(p, q)$. -/
theorem log_two_mul_simplexHellingerSq_le_finiteJSD {ι : Type*} [Fintype ι]
    (p q : Convexity.StdSimplex ℝ ι) :
    Real.log 2 * simplexHellingerSq p q ≤ finiteJSD p q := by
  rw [simplexHellingerSq_def, finiteJSD_def, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ by
    have h := (pointwise_jsd_hellinger_bounds (p.weights_nonneg i) (q.weights_nonneg i)).1
    linarith

/-- **Topsøe's Hellinger upper bound**: $D_{\mathrm{JS}}(p, q) \le H^2(p, q)$. -/
theorem finiteJSD_le_simplexHellingerSq {ι : Type*} [Fintype ι]
    (p q : Convexity.StdSimplex ℝ ι) : finiteJSD p q ≤ simplexHellingerSq p q := by
  rw [simplexHellingerSq_def, finiteJSD_def, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    (pointwise_jsd_hellinger_bounds (p.weights_nonneg i) (q.weights_nonneg i)).2.1

/-- **Half-Hellinger lower bound**: $\frac{1}{2} H^2(p, q) \le D_{\mathrm{JS}}(p, q)$. -/
theorem half_mul_simplexHellingerSq_le_finiteJSD {ι : Type*} [Fintype ι]
    (p q : Convexity.StdSimplex ℝ ι) : (1 / 2) * simplexHellingerSq p q ≤ finiteJSD p q := by
  have hlog : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  exact (mul_le_mul_of_nonneg_right hlog (simplexHellingerSq_nonneg p q)).trans
    (log_two_mul_simplexHellingerSq_le_finiteJSD p q)

/-- **Bhattacharyya logarithmic upper bound**: when $B(p, q) > 0$,
$H^2(p, q) \le -\log B(p, q)$. -/
theorem simplexHellingerSq_le_neg_log_simplexBhattacharyya {ι : Type*} [Fintype ι]
    {p q : Convexity.StdSimplex ℝ ι} (hB : 0 < simplexBhattacharyya p q) :
    simplexHellingerSq p q ≤ -Real.log (simplexBhattacharyya p q) := by
  rw [simplexHellingerSq_eq_one_sub_simplexBhattacharyya]
  linarith [Real.log_le_sub_one_of_pos hB]

/-- **Equality in Topsøe's Hellinger upper bound**: $D_{\mathrm{JS}}(p, q) = H^2(p, q)$
if and only if $p = q$. -/
theorem finiteJSD_eq_simplexHellingerSq_iff {ι : Type*} [Fintype ι]
    (p q : Convexity.StdSimplex ℝ ι) : finiteJSD p q = simplexHellingerSq p q ↔ p = q := by
  rw [finiteJSD_def, simplexHellingerSq_def, Finset.mul_sum, Finset.sum_eq_sum_iff_of_le
    fun i _ ↦ (pointwise_jsd_hellinger_bounds (p.weights_nonneg i) (q.weights_nonneg i)).2.1]
  simp_rw [Finset.mem_univ, true_implies,
    (pointwise_jsd_hellinger_bounds (p.weights_nonneg _) (q.weights_nonneg _)).2.2.1]
  exact ⟨fun h ↦ Convexity.StdSimplex.ext (Finsupp.ext fun i ↦ h i), fun h i ↦ by rw [h]⟩

/-- **Equality in Topsøe's Hellinger lower bound**:
$D_{\mathrm{JS}}(p, q) = (\log 2) H^2(p, q)$ if and only if
$p_i q_i (p_i - q_i) = 0$ for all $i$. -/
theorem finiteJSD_eq_log_two_mul_simplexHellingerSq_iff {ι : Type*} [Fintype ι]
    (p q : Convexity.StdSimplex ℝ ι) :
    finiteJSD p q = Real.log 2 * simplexHellingerSq p q ↔
      ∀ i : ι, p.weights i * q.weights i * (p.weights i - q.weights i) = 0 := by
  rw [finiteJSD_def, simplexHellingerSq_def, Finset.mul_sum, Finset.mul_sum, eq_comm,
    Finset.sum_eq_sum_iff_of_le fun i _ ↦ by
      have h := (pointwise_jsd_hellinger_bounds (p.weights_nonneg i) (q.weights_nonneg i)).1
      linarith]
  refine forall_congr' fun i ↦ ?_
  simp only [Finset.mem_univ, true_implies]
  rw [eq_comm, show Real.log 2 * ((1 / 2) * (√(p.weights i) - √(q.weights i)) ^ 2) =
    Real.log 2 * (1 / 2 * (√(p.weights i) - √(q.weights i)) ^ 2) by rfl]
  exact (pointwise_jsd_hellinger_bounds (p.weights_nonneg i) (q.weights_nonneg i)).2.2.2

/-- Disjoint-support vertices on `Bool` attain equality in Topsøe's Hellinger lower bound. -/
theorem finiteJSD_eq_log_two_mul_simplexHellingerSq_single :
    finiteJSD (Convexity.StdSimplex.single false) (Convexity.StdSimplex.single true) =
      Real.log 2 * simplexHellingerSq
        (Convexity.StdSimplex.single false) (Convexity.StdSimplex.single true) := by
  rw [finiteJSD_eq_log_two_mul_simplexHellingerSq_iff]
  intro b; cases b <;> simp

/-- **Spherical chord formula for Hellinger distance**:
$H(p, q) = \sqrt{2} \sin\bigl(\frac{1}{2}\arccos B(p, q)\bigr)$. -/
theorem simplexHellingerDist_eq_sqrt_two_mul_sin {ι : Type*} [Fintype ι]
    (p q : Convexity.StdSimplex ℝ ι) :
    simplexHellingerDist p q = √2 * Real.sin (Real.arccos (simplexBhattacharyya p q) / 2) := by
  set α := Real.arccos (simplexBhattacharyya p q) / 2
  have hB0 : 0 ≤ simplexBhattacharyya p q := simplexBhattacharyya_nonneg p q
  have hB1 : simplexBhattacharyya p q ≤ 1 := simplexBhattacharyya_le_one p q
  have hα0 : 0 ≤ α := div_nonneg (Real.arccos_nonneg _) zero_le_two
  have hαπ : α ≤ π := by
    have hle : Real.arccos (simplexBhattacharyya p q) ≤ π / 2 := Real.arccos_le_pi_div_two.mpr hB0
    dsimp [α]; linarith [Real.pi_pos]
  have hcos : Real.cos (2 * α) = simplexBhattacharyya p q := by
    rw [show 2 * α = Real.arccos (simplexBhattacharyya p q) by ring]
    exact Real.cos_arccos (by linarith) hB1
  have hsq : simplexHellingerSq p q = (√2 * Real.sin α) ^ 2 := by
    rw [simplexHellingerSq_eq_one_sub_simplexBhattacharyya, ← hcos,
      Real.cos_two_mul, mul_pow, Real.sq_sqrt zero_le_two]
    linarith [Real.sin_sq_add_cos_sq α]
  rw [simplexHellingerDist_def, hsq,
    Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi hα0 hαπ))]

/-- **Unhalved Euclidean Hellinger chord identity**:
$\sqrt{\sum_{i \in \iota} (\sqrt{p_i} - \sqrt{q_i})^2} =
2 \sin\bigl(\frac{1}{2}\arccos B(p, q)\bigr)$. -/
theorem sqrt_sum_sq_sqrt_sub_eq_two_mul_sin_arccos_div_two {ι : Type*} [Fintype ι]
    (p q : Convexity.StdSimplex ℝ ι) :
    √(∑ i : ι, (√(p.weights i) - √(q.weights i)) ^ 2) =
      2 * Real.sin (Real.arccos (simplexBhattacharyya p q) / 2) := by
  have h2 : ∑ i : ι, (√(p.weights i) - √(q.weights i)) ^ 2 = 2 * simplexHellingerSq p q := by
    rw [simplexHellingerSq_def]; ring
  rw [h2, Real.sqrt_mul zero_le_two, ← simplexHellingerDist_def,
    simplexHellingerDist_eq_sqrt_two_mul_sin, ← mul_assoc, Real.mul_self_sqrt zero_le_two]

/-- **Fisher–Rao geodesic lower bound on Hellinger distance**:
$\frac{\sqrt{\log 2}}{\pi} d_{\mathrm{FR}}(p, q) \le \sqrt{\log 2}\, H(p, q)$
where $d_{\mathrm{FR}}(p, q) = 2 \arccos B(p, q)$. -/
theorem sqrt_log_two_div_pi_mul_geodesic_le_sqrt_log_two_mul_simplexHellingerDist
    {ι : Type*} [Fintype ι] (p q : Convexity.StdSimplex ℝ ι) :
    (√(Real.log 2) / π) * (2 * Real.arccos (simplexBhattacharyya p q)) ≤
      √(Real.log 2) * simplexHellingerDist p q := by
  set α := Real.arccos (simplexBhattacharyya p q) / 2
  have hB0 : 0 ≤ simplexBhattacharyya p q := simplexBhattacharyya_nonneg p q
  have hα0 : 0 ≤ α := div_nonneg (Real.arccos_nonneg _) zero_le_two
  have hα_pi4 : α ≤ π / 4 := by
    have hle : Real.arccos (simplexBhattacharyya p q) ≤ π / 2 := Real.arccos_le_pi_div_two.mpr hB0
    dsimp [α]; linarith
  have hsin_ge : (2 * √2 / π) * α ≤ Real.sin α := by
    set t := (4 / π) * α
    have ht0 : 0 ≤ t := mul_nonneg (by positivity) hα0
    have ht1 : t ≤ 1 := by dsimp [t]; rw [div_mul_eq_mul_div, div_le_one Real.pi_pos]; linarith
    have hconc := strictConcaveOn_sin_Icc.concaveOn.2 (x := (0 : ℝ)) (y := π / 4)
      ⟨le_rfl, Real.pi_pos.le⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩
      (sub_nonneg.2 ht1) ht0 (by ring)
    have hcomb : (1 - t) • (0 : ℝ) + t • (π / 4) = α := by
      rw [smul_eq_mul, smul_eq_mul]; dsimp [t]; field_simp [Real.pi_pos.ne']; ring
    rw [hcomb, Real.sin_zero, Real.sin_pi_div_four, smul_eq_mul, smul_eq_mul, mul_zero,
      zero_add] at hconc
    refine hconc.trans_eq' ?_; dsimp [t]; ring
  have hH : (1 / π) * (2 * Real.arccos (simplexBhattacharyya p q)) ≤ simplexHellingerDist p q := by
    rw [simplexHellingerDist_eq_sqrt_two_mul_sin]
    calc (1 / π) * (2 * Real.arccos (simplexBhattacharyya p q))
        = √2 * ((2 * √2 / π) * α) := by
          dsimp [α]; have h2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
          calc (1 / π) * (2 * Real.arccos (simplexBhattacharyya p q))
              = (2 * (√2 * √2) / π) * (Real.arccos (simplexBhattacharyya p q) / 2) := by
                rw [h2]; ring
            _ = √2 * ((2 * √2 / π) * (Real.arccos (simplexBhattacharyya p q) / 2)) := by ring
      _ ≤ √2 * Real.sin α := mul_le_mul_of_nonneg_left hsin_ge (Real.sqrt_nonneg _)
  calc (√(Real.log 2) / π) * (2 * Real.arccos (simplexBhattacharyya p q))
      = √(Real.log 2) * ((1 / π) * (2 * Real.arccos (simplexBhattacharyya p q))) := by ring
    _ ≤ √(Real.log 2) * simplexHellingerDist p q :=
        mul_le_mul_of_nonneg_left hH (Real.sqrt_nonneg _)

/-- **Lower metric Hellinger bound**: $\sqrt{\log 2}\, H(p, q) \le d_{\mathrm{JS}}(p, q)$. -/
theorem sqrt_log_two_mul_simplexHellingerDist_le_finiteJSDist {ι : Type*} [Fintype ι]
    (p q : Convexity.StdSimplex ℝ ι) :
    √(Real.log 2) * simplexHellingerDist p q ≤ finiteJSDist p q := by
  rw [simplexHellingerDist_def, finiteJSDist_def, ← Real.sqrt_mul (Real.log_nonneg (by norm_num))]
  exact Real.sqrt_le_sqrt (log_two_mul_simplexHellingerSq_le_finiteJSD p q)

/-- **Upper metric Hellinger bound**: $d_{\mathrm{JS}}(p, q) \le H(p, q)$. -/
theorem finiteJSDist_le_simplexHellingerDist {ι : Type*} [Fintype ι]
    (p q : Convexity.StdSimplex ℝ ι) : finiteJSDist p q ≤ simplexHellingerDist p q := by
  rw [finiteJSDist_def, simplexHellingerDist_def]
  exact Real.sqrt_le_sqrt (finiteJSD_le_simplexHellingerSq p q)

/-- **Fisher–Rao geodesic upper bound on Hellinger distance**:
$H(p, q) \le \frac{1}{2\sqrt{2}}\, d_{\mathrm{FR}}(p, q)$
where $d_{\mathrm{FR}}(p, q) = 2 \arccos B(p, q)$. -/
theorem simplexHellingerDist_le_inv_two_sqrt_two_mul_geodesic {ι : Type*} [Fintype ι]
    (p q : Convexity.StdSimplex ℝ ι) :
    simplexHellingerDist p q ≤
      (1 / (2 * √2)) * (2 * Real.arccos (simplexBhattacharyya p q)) := by
  rw [simplexHellingerDist_eq_sqrt_two_mul_sin]
  have hsin := Real.sin_le (div_nonneg (Real.arccos_nonneg (simplexBhattacharyya p q)) zero_le_two)
  calc √2 * Real.sin (Real.arccos (simplexBhattacharyya p q) / 2)
      ≤ √2 * (Real.arccos (simplexBhattacharyya p q) / 2) :=
        mul_le_mul_of_nonneg_left hsin (Real.sqrt_nonneg _)
    _ = (1 / (2 * √2)) * (2 * Real.arccos (simplexBhattacharyya p q)) := by
        have h2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
        calc √2 * (Real.arccos (simplexBhattacharyya p q) / 2)
            = (√2 * √2 * Real.arccos (simplexBhattacharyya p q)) / (2 * √2) := by
              field_simp [Real.sqrt_ne_zero'.2 zero_lt_two]
          _ = (2 * Real.arccos (simplexBhattacharyya p q)) / (2 * √2) := by rw [h2]
          _ = (1 / (2 * √2)) * (2 * Real.arccos (simplexBhattacharyya p q)) := by ring

/-- **Base-2 Jensen–Shannon distance vs Bhattacharyya angle (upper bound)**:
$d_{\mathrm{JS}, 2}(p, q) \le \frac{\arccos B(p, q)}{\sqrt{2 \log 2}}$. -/
theorem finiteJSDistBase2_le_arccos_div_sqrt_two_log_two {ι : Type*} [Fintype ι]
    (p q : Convexity.StdSimplex ℝ ι) :
    finiteJSDistBase2 p q ≤ Real.arccos (simplexBhattacharyya p q) / √(2 * Real.log 2) := by
  rw [finiteJSDistBase2_eq_div]
  have h1 := (finiteJSDist_le_simplexHellingerDist p q).trans
    (simplexHellingerDist_le_inv_two_sqrt_two_mul_geodesic p q)
  calc finiteJSDist p q / √(Real.log 2)
      ≤ ((1 / (2 * √2)) * (2 * Real.arccos (simplexBhattacharyya p q))) / √(Real.log 2) :=
        div_le_div_of_nonneg_right h1 (Real.sqrt_nonneg _)
    _ = Real.arccos (simplexBhattacharyya p q) / √(2 * Real.log 2) := by
        rw [Real.sqrt_mul zero_le_two]
        field_simp [Real.sqrt_ne_zero'.2 zero_lt_two,
          Real.sqrt_ne_zero'.2 (Real.log_pos one_lt_two)]

/-- **Base-2 Jensen–Shannon distance vs Bhattacharyya angle (lower bound)**:
$\frac{2}{\pi} \arccos B(p, q) \le d_{\mathrm{JS}, 2}(p, q)$. -/
theorem two_div_pi_mul_arccos_le_finiteJSDistBase2 {ι : Type*} [Fintype ι]
    (p q : Convexity.StdSimplex ℝ ι) :
    (2 / π) * Real.arccos (simplexBhattacharyya p q) ≤ finiteJSDistBase2 p q := by
  have hpos : 0 < √(Real.log 2) := Real.sqrt_pos.2 (Real.log_pos one_lt_two)
  have h := (sqrt_log_two_div_pi_mul_geodesic_le_sqrt_log_two_mul_simplexHellingerDist p q).trans
    (sqrt_log_two_mul_simplexHellingerDist_le_finiteJSDist p q)
  rw [finiteJSDistBase2_eq_div, le_div_iff₀ hpos]
  calc (2 / π) * Real.arccos (simplexBhattacharyya p q) * √(Real.log 2)
      = (√(Real.log 2) / π) * (2 * Real.arccos (simplexBhattacharyya p q)) := by ring
    _ ≤ finiteJSDist p q := h

private lemma hasDerivAt_symm_kl {s : ℝ} (hs0 : 0 < 1 + s) (hs1 : 0 < 1 - s) :
    HasDerivAt (fun s : ℝ ↦ (1 + s) * Real.log (1 + s) + (1 - s) * Real.log (1 - s))
      (Real.log (1 + s) - Real.log (1 - s)) s := by
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 s :=
    ((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) s :=
    ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).congr_deriv (by ring)
  exact ((hasDerivAt_mul_log hs0.ne').comp s h1 |>.add
    ((hasDerivAt_mul_log hs1.ne').comp s h2)).congr_deriv (by ring)

private lemma hasDerivAt_symm_kl_deriv {s : ℝ} (hs0 : 0 < 1 + s) (hs1 : 0 < 1 - s) :
    HasDerivAt (fun s : ℝ ↦ Real.log (1 + s) - Real.log (1 - s)) (2 / (1 - s ^ 2)) s := by
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 s :=
    ((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) s :=
    ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).congr_deriv (by ring)
  refine ((h1.log hs0.ne').sub (h2.log hs1.ne')).congr_deriv ?_
  rw [show 1 - s ^ 2 = (1 - s) * (1 + s) by ring]; field_simp [hs0.ne', hs1.ne']; ring

private lemma scalar_symm_kl_bounds_on_unit {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t ^ 2 ≤ (1 + t) * Real.log (1 + t) + (1 - t) * Real.log (1 - t) ∧
      (1 + t) * Real.log (1 + t) + (1 - t) * Real.log (1 - t) ≤ 2 * Real.log 2 * t ^ 2 := by
  let g : ℝ → ℝ := fun s ↦ (1 + s) * Real.log (1 + s) + (1 - s) * Real.log (1 - s)
  let g' : ℝ → ℝ := fun s ↦ Real.log (1 + s) - Real.log (1 - s)
  let g'' : ℝ → ℝ := fun s ↦ 2 / (1 - s ^ 2)
  have hg_cont : Continuous g :=
    (Real.continuous_mul_log.comp (continuous_const.add continuous_id)).add
      (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))
  have h_low : t ^ 2 ≤ g t := by
    rcases eq_or_lt_of_le ht1 with rfl | ht_lt1
    · dsimp [g]; have hlog2 : (1 : ℝ) ≤ (1 + 1) * Real.log (1 + 1) := by
        norm_num; linarith [Real.log_two_gt_d9]
      simpa using hlog2
    · have hnn := nonneg_on_Ico_of_deriv2_nonneg (fun s ↦ g s - s ^ 2)
        (fun s ↦ g' s - 2 * s) (fun s ↦ g'' s - 2) (by simp [g]) (by simp [g'])
        (fun s hs ↦ ((hasDerivAt_symm_kl (by linarith [hs.1]) (sub_pos.2 hs.2)).sub
          (hasDerivAt_pow 2 s)).congr_deriv (by dsimp [g']; ring))
        (fun s hs ↦ ((hasDerivAt_symm_kl_deriv (by linarith [hs.1]) (sub_pos.2 hs.2)).sub
          ((hasDerivAt_id s).const_mul 2)).congr_deriv (by dsimp [g'']; ring))
        (fun s hs ↦ by
          dsimp [g'']; have h1s2 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
          rw [sub_nonneg, le_div_iff₀ h1s2]; nlinarith [sq_nonneg s])
        t ⟨ht0, ht_lt1⟩
      linarith
  have h_high : g t ≤ 2 * Real.log 2 * t ^ 2 := by
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · simp [g]
    let N : ℝ → ℝ := fun s ↦ s * g' s - 2 * g s
    let N' : ℝ → ℝ := fun s ↦ s * g'' s - g' s
    let N'' : ℝ → ℝ := fun s ↦ 4 * s ^ 2 / (1 - s ^ 2) ^ 2
    have hN_nonneg : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ N s := fun s hs ↦
      nonneg_on_Ico_of_deriv2_nonneg N N' N'' (by simp [N, g, g']) (by simp [N', g', g''])
        (fun s hs ↦ (((hasDerivAt_id s).mul (hasDerivAt_symm_kl_deriv (by linarith [hs.1])
          (sub_pos.2 hs.2))).sub ((hasDerivAt_symm_kl (by linarith [hs.1])
          (sub_pos.2 hs.2)).const_mul 2)).congr_deriv (by dsimp [N', g', g'']; ring))
        (fun s hs ↦ by
          have h1s2 : 1 - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2]
          have hb : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-2 * s) s :=
            ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_pow 2 s)).congr_deriv (by ring)
          have hg''_d : HasDerivAt g'' (4 * s / (1 - s ^ 2) ^ 2) s := by
            refine ((hasDerivAt_const s (2 : ℝ)).div hb h1s2).congr_deriv ?_
            field_simp [h1s2]; ring
          refine (((hasDerivAt_id s).mul hg''_d).sub
            (hasDerivAt_symm_kl_deriv (by linarith [hs.1]) (sub_pos.2 hs.2))).congr_deriv ?_
          dsimp [N'', g'']; field_simp [h1s2]; ring)
        (fun s _ ↦ by dsimp [N'']; positivity) s (Ioo_subset_Ico_self hs)
    let q : ℝ → ℝ := fun s ↦ g s / s ^ 2
    have hq_cont : ContinuousOn q (Set.Ioc 0 1) :=
      hg_cont.continuousOn.div (continuousOn_id.pow 2) fun s hs ↦ pow_ne_zero 2 hs.1.ne'
    have hq_mono : MonotoneOn q (Set.Ioc 0 1) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc 0 1) hq_cont
        (f' := fun s ↦ N s / s ^ 3) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
      · rw [interior_Ioc] at hs
        refine (((hasDerivAt_symm_kl (by linarith [hs.1]) (sub_pos.2 hs.2)).div
          (hasDerivAt_pow 2 s) (pow_ne_zero 2 hs.1.ne')).congr_deriv ?_).hasDerivWithinAt
        dsimp [N, g, g']; field_simp [hs.1.ne']
      · rw [interior_Ioc] at hs; exact div_nonneg (hN_nonneg s hs) (pow_nonneg hs.1.le 3)
    have hqt := hq_mono ⟨ht_pos, ht1⟩ (Set.right_mem_Ioc.2 zero_lt_one) ht1
    have hq1 : q 1 = 2 * Real.log 2 := by dsimp [q, g]; norm_num
    rw [hq1] at hqt; exact (div_le_iff₀ (sq_pos_of_pos ht_pos)).1 hqt
  exact ⟨h_low, h_high⟩

private lemma pointwise_jsd_triangular_bounds {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : x + y ≠ 0) :
    (1 / 4) * ((x - y) ^ 2 / (x + y)) ≤ finiteJSKernel x y ∧
      finiteJSKernel x y ≤ (Real.log 2 / 2) * ((x - y) ^ 2 / (x + y)) := by
  wlog hyx : y ≤ x generalizing x y
  · have h := this hy hx (by linarith) (le_of_not_ge hyx)
    rw [finiteJSKernel_comm, sub_sq_comm y x, add_comm y x] at h; exact h
  have hs_pos : 0 < x + y := lt_of_le_of_ne (add_nonneg hx hy) (Ne.symm hxy)
  set s := (x + y) / 2; set t := (x - y) / (x + y)
  obtain ⟨hlow, hhigh⟩ := scalar_symm_kl_bounds_on_unit
    (div_nonneg (sub_nonneg.2 hyx) hs_pos.le) (div_le_one_of_le₀ (by linarith) hs_pos.le)
  have hjs : finiteJSKernel x y =
      (s / 2) * ((1 + t) * Real.log (1 + t) + (1 - t) * Real.log (1 - t)) := by
    rw [finiteJSKernel_of_add_pos hs_pos,
      show 1 + t = 2 * x / (x + y) by dsimp [t]; field_simp [hxy]; ring,
      show 1 - t = 2 * y / (x + y) by dsimp [t]; field_simp [hxy]; ring]
    dsimp [s]; field_simp [hxy]
  have htri : (x - y) ^ 2 / (x + y) = 2 * s * t ^ 2 := by dsimp [s, t]; field_simp [hxy]
  rw [hjs, htri]
  have hs0 : 0 ≤ s / 2 := by dsimp [s]; positivity
  refine ⟨?_, (mul_le_mul_of_nonneg_left hhigh hs0).trans_eq (by ring)⟩
  dsimp [s, t] at hlow ⊢
  nlinarith [mul_le_mul_of_nonneg_left hlow hs0]

/-- **Topsøe's triangular discrimination lower bound**:
$\frac{1}{4}\, \Delta(p, q) \le D_{\mathrm{JS}}(p, q)$. -/
theorem quarter_mul_simplexTriangularDiscrim_le_finiteJSD {ι : Type*} [Fintype ι]
    (p q : Convexity.StdSimplex ℝ ι) :
    (1 / 4) * simplexTriangularDiscrim p q ≤ finiteJSD p q := by
  rw [simplexTriangularDiscrim_def, finiteJSD_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split_ifs with hxy
  · simp [finiteJSKernel_def, hxy]
  · exact (pointwise_jsd_triangular_bounds (p.weights_nonneg i) (q.weights_nonneg i) hxy).1

/-- **Topsøe's triangular discrimination upper bound**:
$D_{\mathrm{JS}}(p, q) \le \frac{\log 2}{2}\, \Delta(p, q)$. -/
theorem finiteJSD_le_log_two_div_two_mul_simplexTriangularDiscrim {ι : Type*} [Fintype ι]
    (p q : Convexity.StdSimplex ℝ ι) :
    finiteJSD p q ≤ (Real.log 2 / 2) * simplexTriangularDiscrim p q := by
  rw [simplexTriangularDiscrim_def, finiteJSD_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split_ifs with hxy
  · simp [finiteJSKernel_def, hxy]
  · exact (pointwise_jsd_triangular_bounds (p.weights_nonneg i) (q.weights_nonneg i) hxy).2

/-- **Pinsker $\ell^1$ lower bound on finite Jensen–Shannon divergence**:
$\frac{1}{8}\,\|p - q\|_{\ell^1}^2 \le D_{\mathrm{JS}}(p, q)$. -/
theorem one_eighth_mul_l1_sq_le_finiteJSD {ι : Type*} [Fintype ι]
    (p q : Convexity.StdSimplex ℝ ι) :
    (1 / 8) * (∑ i : ι, |p.weights i - q.weights i|) ^ 2 ≤ finiteJSD p q := by
  let a : ι → ℝ := fun i ↦ if p.weights i + q.weights i = 0 then 0
    else |p.weights i - q.weights i| / √(p.weights i + q.weights i)
  let b : ι → ℝ := fun i ↦ √(p.weights i + q.weights i)
  have hab : ∀ i : ι, a i * b i = |p.weights i - q.weights i| := fun i ↦ by
    dsimp [a, b]; split_ifs with hxy
    · simp [show p.weights i = 0 by linarith [p.weights_nonneg i, q.weights_nonneg i],
        show q.weights i = 0 by linarith [p.weights_nonneg i, q.weights_nonneg i]]
    · exact div_mul_cancel₀ _ (Real.sqrt_pos.2 (lt_of_le_of_ne
        (add_nonneg (p.weights_nonneg i) (q.weights_nonneg i)) (Ne.symm hxy))).ne'
  have ha_sq : ∑ i : ι, a i ^ 2 = simplexTriangularDiscrim p q := by
    rw [simplexTriangularDiscrim_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [a]; split_ifs
    · simp
    · rw [div_pow, sq_abs, Real.sq_sqrt (add_nonneg (p.weights_nonneg i) (q.weights_nonneg i))]
  have hb_sq : ∑ i : ι, b i ^ 2 = 2 := by
    have hterm : ∀ i : ι, b i ^ 2 = p.weights i + q.weights i := fun i ↦
      Real.sq_sqrt (add_nonneg (p.weights_nonneg i) (q.weights_nonneg i))
    simp_rw [hterm, Finset.sum_add_distrib, p.total_of_fintype, q.total_of_fintype]; ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  simp_rw [hab, ha_sq, hb_sq] at hcs
  linarith [quarter_mul_simplexTriangularDiscrim_le_finiteJSD p q]

/-- **Lin's $\ell^1$ upper bound on finite Jensen–Shannon divergence**:
$D_{\mathrm{JS}}(p, q) \le \frac{\log 2}{2}\,\|p - q\|_{\ell^1}$. -/
theorem finiteJSD_le_log_two_div_two_mul_l1 {ι : Type*} [Fintype ι]
    (p q : Convexity.StdSimplex ℝ ι) :
    finiteJSD p q ≤ (Real.log 2 / 2) * ∑ i : ι, |p.weights i - q.weights i| := by
  have htri_le : simplexTriangularDiscrim p q ≤ ∑ i : ι, |p.weights i - q.weights i| := by
    rw [simplexTriangularDiscrim_def]; refine Finset.sum_le_sum fun i _ ↦ ?_
    split_ifs with hxy
    · exact abs_nonneg _
    · have hs_pos : 0 < p.weights i + q.weights i :=
        lt_of_le_of_ne (add_nonneg (p.weights_nonneg i) (q.weights_nonneg i)) (Ne.symm hxy)
      have habs : |p.weights i - q.weights i| ≤ p.weights i + q.weights i :=
        (abs_sub _ _).trans_eq (by
          rw [abs_of_nonneg (p.weights_nonneg i), abs_of_nonneg (q.weights_nonneg i)])
      rw [← sq_abs]
      calc |p.weights i - q.weights i| ^ 2 / (p.weights i + q.weights i)
          ≤ (|p.weights i - q.weights i| * (p.weights i + q.weights i)) /
              (p.weights i + q.weights i) := by
            rw [sq]; exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left habs (abs_nonneg _)) hs_pos.le
        _ = |p.weights i - q.weights i| := mul_div_cancel_right₀ _ hs_pos.ne'
  exact (finiteJSD_le_log_two_div_two_mul_simplexTriangularDiscrim p q).trans
    (mul_le_mul_of_nonneg_left htri_le (div_nonneg (Real.log_nonneg (by norm_num)) zero_le_two))


/-- **Two-sided cubic comparison between Bhattacharyya angle and Hellinger distance**:
$\sqrt{2}\,H(p, q) \le \arccos B(p, q) \le \sqrt{2}\,H(p, q) + \frac{2\sqrt{2}}{3} H(p, q)^3$. -/
theorem arccos_sub_sqrt_two_mul_hellinger_bounds {ι : Type*} [Fintype ι]
    (p q : Convexity.StdSimplex ℝ ι) :
    √2 * simplexHellingerDist p q ≤ Real.arccos (simplexBhattacharyya p q) ∧
      Real.arccos (simplexBhattacharyya p q) ≤
        √2 * simplexHellingerDist p q + (2 * √2 / 3) * simplexHellingerDist p q ^ 3 := by
  set α := Real.arccos (simplexBhattacharyya p q) / 2
  have hB0 : 0 ≤ simplexBhattacharyya p q := simplexBhattacharyya_nonneg p q
  have hα0 : 0 ≤ α := div_nonneg (Real.arccos_nonneg _) zero_le_two
  have hα_pi4 : α ≤ π / 4 := by
    have hle : Real.arccos (simplexBhattacharyya p q) ≤ π / 2 := Real.arccos_le_pi_div_two.mpr hB0
    dsimp [α]; linarith
  have hH : simplexHellingerDist p q = √2 * Real.sin α :=
    simplexHellingerDist_eq_sqrt_two_mul_sin p q
  have h2α : Real.arccos (simplexBhattacharyya p q) = 2 * α := by dsimp [α]; ring
  have hlo : √2 * simplexHellingerDist p q ≤ Real.arccos (simplexBhattacharyya p q) := by
    rw [hH, h2α, ← mul_assoc, Real.mul_self_sqrt zero_le_two]
    exact mul_le_mul_of_nonneg_left (Real.sin_le hα0) zero_le_two
  have hhi : Real.arccos (simplexBhattacharyya p q) ≤
      √2 * simplexHellingerDist p q + (2 * √2 / 3) * simplexHellingerDist p q ^ 3 := by
    rcases hα0.eq_or_lt with hα_eq | hα_pos
    · rw [h2α, ← hα_eq, mul_zero, hH, ← hα_eq, Real.sin_zero, mul_zero, mul_zero, zero_pow
        (by norm_num), mul_zero, add_zero]
    · have hsin_gt : α - α ^ 3 / 6 < Real.sin α := Real.sin_gt_sub_cube hα_pos
      have hα_le_1 : α ≤ 1 := hα_pi4.trans (by linarith [Real.pi_le_four])
      have hsin_ge_half : α / √2 ≤ Real.sin α := by
        have h1 : (2 * √2 / π) * α ≤ Real.sin α := by
          set t := (4 / π) * α
          have ht0 : 0 ≤ t := mul_nonneg (by positivity) hα0
          have ht1 : t ≤ 1 := by
            dsimp [t]; rw [div_mul_eq_mul_div, div_le_one Real.pi_pos]; linarith
          have hconc := strictConcaveOn_sin_Icc.concaveOn.2 (x := (0 : ℝ)) (y := π / 4)
            ⟨le_rfl, Real.pi_pos.le⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩
            (sub_nonneg.2 ht1) ht0 (by ring)
          have hcomb : (1 - t) • (0 : ℝ) + t • (π / 4) = α := by
            rw [smul_eq_mul, smul_eq_mul]; dsimp [t]; field_simp [Real.pi_pos.ne']; ring
          rw [hcomb, Real.sin_zero, Real.sin_pi_div_four, smul_eq_mul, smul_eq_mul, mul_zero,
            zero_add] at hconc
          refine hconc.trans_eq' ?_; dsimp [t]; ring
        have hcoeff : 1 / √2 ≤ 2 * √2 / π := by
          rw [div_le_div_iff₀ (Real.sqrt_pos.2 zero_lt_two) Real.pi_pos, one_mul,
            mul_assoc, Real.mul_self_sqrt zero_le_two]
          linarith [Real.pi_le_four]
        calc α / √2 = (1 / √2) * α := by ring
          _ ≤ (2 * √2 / π) * α := mul_le_mul_of_nonneg_right hcoeff hα0
          _ ≤ Real.sin α := h1
      have hα_le_H : α ≤ simplexHellingerDist p q := by
        rw [hH]
        calc α = √2 * (α / √2) := by field_simp [Real.sqrt_ne_zero'.2 zero_lt_two]
          _ ≤ √2 * Real.sin α := mul_le_mul_of_nonneg_left hsin_ge_half (Real.sqrt_nonneg _)
      have hcube : α ^ 3 ≤ simplexHellingerDist p q ^ 3 :=
        pow_le_pow_left₀ hα0 hα_le_H 3
      have h2s : √2 * simplexHellingerDist p q = 2 * Real.sin α := by
        rw [hH, ← mul_assoc, Real.mul_self_sqrt zero_le_two]
      have hsqrt2_ge1 : (1 : ℝ) ≤ √2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      rw [h2α, h2s]
      have h13 : 2 * (α ^ 3 / 6) ≤ (2 * √2 / 3) * simplexHellingerDist p q ^ 3 := by
        calc 2 * (α ^ 3 / 6) = (1 / 3) * α ^ 3 := by ring
          _ ≤ (2 * √2 / 3) * α ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hα0 3)
          _ ≤ (2 * √2 / 3) * simplexHellingerDist p q ^ 3 :=
              mul_le_mul_of_nonneg_left hcube (by positivity)
      linarith
  exact ⟨hlo, hhi⟩

end HellingerAndFisherRao

end InformationTheory
