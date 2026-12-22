module

public import PaperLib.Analysis.OrthogonalPolynomials.GasperJacobiPositivity
public import PaperLib.Analysis.OrthogonalPolynomials.ParabolicBiangle.Basic
public import PaperLib.Analysis.OrthogonalPolynomials.ParabolicBiangle.CornerKernel
public import PaperLib.Analysis.OrthogonalPolynomials.ParabolicBiangle.ProductTranslate
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import PaperLib.Analysis.OrthogonalPolynomials.ParabolicBiangle.CornerL1Bound
import PaperLib.Analysis.OrthogonalPolynomials.ParabolicBiangle.ProductFormula
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.Data.ENNReal.Inv
import TauCeti.MeasureTheory.Integral.SchurTest

/-!
# Cesàro Summability and Hypergroup Product Theory on the Parabolic Biangle

Cesàro $(C, \delta)$ summability and $L^p$ convolution theory for Koornwinder orthogonal
polynomial expansions on $\Pi = \{(x_1, x_2) \in \mathbb{R}^2 : x_1^2 \le x_2 \le 1\}$:
1. Unconditional polynomial Cesàro $(C, \delta)$ convergence for $\delta > 0$, uniform translation
   contraction, $L^p$ membership of Cesàro means, and subcritical origin sign failure at
   $a = b = 0$, $n = 1$ ($\delta < 2$), proved under standard Lean axioms.
2. Koornwinder–Schwartz (1997) product formula for $0 \le b \le a$
   (`ParabolicBiangle.koornwinder_schwartz_parabolic_product`), proved under standard Lean axioms
   via `PaperLib.ParabolicBiangle.koornwinder_schwartz_product_formula`, together with kernel
   translation identities, pushforward invariance of `parabolicMeasure`, $L^p$ translation
   contraction, Young's inequality for `parabolicConv`, and $L^1$ domination.
3. The zu Castell–Filbir–Xu (2009) uniform $L^1$ corner kernel bound for $\delta > a + b + 3/2$
   (`ParabolicBiangle.castell_filbir_xu_parabolicCesaroKernel_corner_l1_bdd`), proved under
   standard Lean axioms via `PaperLib.ParabolicBiangle.castell_filbir_xu_corner_l1_bdd`, together
   with corner convergence, uniform $C(\Pi)$ convergence, and $L^p(\mu_{a,b})$ convergence
   ($1 \le p < \infty$), plus kernel and mean positivity for
   $\delta \ge a + 2b + 4$ via Gasper's theorem in `GasperJacobiPositivity`.

## Main declarations

* Standard Lean axioms: `ParabolicBiangle.parabolicCesaroMean_const`,
  `ParabolicBiangle.tendsto_parabolicCesaroMean_poly_uniform`,
  `ParabolicBiangle.sSup_abs_parabolicTranslate_le`, `ParabolicBiangle.parabolicCesaroMeanLp`,
  `ParabolicBiangle.parabolicConv`,
  `ParabolicBiangle.parabolicCesaroKernel_zero_zero_corner_origin_eq`,
  `ParabolicBiangle.koornwinder_schwartz_parabolic_product`,
  `ParabolicBiangle.map_parabolicProductMap_eq_parabolicMeasure`,
  `ParabolicBiangle.eLpNorm_parabolicTranslate_le`, `ParabolicBiangle.eLpNorm_parabolicConv_le`,
  `ParabolicBiangle.castell_filbir_xu_parabolicCesaroKernel_corner_l1_bdd`,
  `ParabolicBiangle.parabolicCesaroMean_tendsto_corner`,
  `ParabolicBiangle.parabolicCesaroMean_tendsto_uniform`,
  `ParabolicBiangle.parabolicCesaroMean_tendsto_eLpNorm`.
* Corollaries (via Gasper's Jacobi kernel positivity):
  `ParabolicBiangle.parabolicCesaroKernel_corner_nonneg`,
  `ParabolicBiangle.parabolicCesaroKernel_nonneg`,
  `ParabolicBiangle.parabolicCesaroMean_nonneg`.

## References

* T. H. Koornwinder and A. L. Schwartz, *Product formulas and associated hypergroups for orthogonal
  polynomials on the simplex and on a parabolic biangle*, Constructive Approximation 13 (1997),
  537–567.
* W. zu Castell, F. Filbir, and Y. Xu, *Cesàro means of Jacobi expansions on the parabolic
  biangle*, Journal of Approximation Theory 159 (2009), 167–179.
* Yuan Xu, *Fourier orthogonal series on a paraboloid*, arXiv:2108.00247 (2021) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Finset MeasureTheory PaperLib.ParabolicBiangle
open scoped Nat Topology ENNReal

namespace ParabolicBiangle

section StandardAxioms

private lemma ring_choose_add_nat_eq (s : ℝ) (n : ℕ) :
    Ring.choose (s + n) n = (ascPochhammer ℝ n).eval (s + 1) / (n ! : ℝ) := by
  rw [eq_div_iff (Nat.cast_ne_zero.mpr n.factorial_ne_zero), mul_comm]
  have h : (n ! : ℝ) * Ring.multichoose (s + 1) n = (ascPochhammer ℕ n).smeval (s + 1) := by
    simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer (s + 1) n
  rw [Ring.multichoose_eq, Polynomial.ascPochhammer_smeval_eq_eval] at h
  rwa [show s + 1 + (n : ℝ) - 1 = s + n by ring] at h

private lemma ring_choose_pos_of_pos {s : ℝ} (hs : 0 < s) (n : ℕ) :
    0 < Ring.choose (s - 1 + n) n := by
  rw [ring_choose_add_nat_eq, show s - 1 + 1 = s by ring]
  exact div_pos (ascPochhammer_pos n s hs) (by exact_mod_cast n.factorial_pos)

private lemma sum_ring_choose_hockey_stick_local (δ : ℝ) (N : ℕ) :
    ∑ r ∈ Finset.range (N + 1), Ring.choose (δ - 1 + (r : ℝ)) r =
      Ring.choose (δ + (N : ℝ)) N := by
  induction N with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ,
      show δ + ((M : ℝ) + 1) = (δ + (M : ℝ)) + 1 by ring,
      Ring.choose_succ_succ (δ + (M : ℝ)) M,
      show δ - 1 + ((M : ℝ) + 1) = δ + (M : ℝ) by ring, add_comm]

private lemma ring_choose_mono_of_pos {δ : ℝ} (hδ : 0 < δ) {r n : ℕ} (hrn : r ≤ n) :
    Ring.choose (δ + (r : ℝ)) r ≤ Ring.choose (δ + (n : ℝ)) n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hrn
  induction k with
  | zero => simp
  | succ k ih =>
    refine (ih (by omega)).trans ?_; set m := r + k
    have hpos : 0 < Ring.choose (δ + (m : ℝ)) m := by
      simpa [show δ + 1 - 1 = δ by ring] using ring_choose_pos_of_pos (by linarith : 0 < δ + 1) m
    have hstep : Ring.choose (δ + ((m + 1 : ℕ) : ℝ)) (m + 1) =
        ((δ + (m : ℝ) + 1) / ((m : ℝ) + 1)) * Ring.choose (δ + (m : ℝ)) m := by
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      have hrec := Ring.choose_smul_choose (δ + ((m + 1 : ℕ) : ℝ)) (Nat.succ_pos m)
      simp only [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right, Nat.cast_succ,
        Nat.cast_zero, zero_add, Nat.succ_sub_one] at hrec
      change ((m : ℝ) + 1) * Ring.choose (δ + ((m : ℝ) + 1)) (m + 1) =
        (δ + ((m : ℝ) + 1)) * Ring.choose (δ + ((m : ℝ) + 1) - 1) m at hrec
      rw [show δ + ((m : ℝ) + 1) - 1 = δ + (m : ℝ) by ring] at hrec
      rw [Nat.cast_succ, div_mul_eq_mul_div, eq_div_iff hm1]; linarith
    change Ring.choose (δ + (m : ℝ)) m ≤ Ring.choose (δ + ((m + 1 : ℕ) : ℝ)) (m + 1); rw [hstep]
    exact le_mul_of_one_le_left hpos.le
      ((one_le_div (by positivity : (0 : ℝ) < (m : ℝ) + 1)).mpr (by linarith))

private lemma ring_choose_cesaro_weight_le {δ : ℝ} (hδ : 0 < δ) (m n : ℕ) :
    Ring.choose (δ - 1 + ((n - m : ℕ) : ℝ)) (n - m) / Ring.choose (δ + (n : ℝ)) n ≤
      δ / (δ + ((n - m : ℕ) : ℝ)) := by
  set r := n - m
  have hrel : (δ + (r : ℝ)) * Ring.choose (δ - 1 + (r : ℝ)) r =
      δ * Ring.choose (δ + (r : ℝ)) r := by
    rw [ring_choose_add_nat_eq (δ - 1) r, ring_choose_add_nat_eq δ r, show δ - 1 + 1 = δ by ring]
    have hstep : δ * (ascPochhammer ℝ r).eval (δ + 1) =
        (ascPochhammer ℝ r).eval δ * (δ + (r : ℝ)) := by
      have hL := congrArg (Polynomial.eval δ) (ascPochhammer_succ_left ℝ r)
      have hR := congrArg (Polynomial.eval δ) (ascPochhammer_succ_right ℝ r)
      simp only [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_natCast] at hL hR
      linarith
    field_simp [Nat.cast_ne_zero.mpr r.factorial_ne_zero]; linear_combination -hstep
  have hden : 0 < Ring.choose (δ + (n : ℝ)) n := by
    simpa [show δ + 1 - 1 = δ by ring] using ring_choose_pos_of_pos (by linarith : 0 < δ + 1) n
  have hdr : (0 : ℝ) < δ + (r : ℝ) := by positivity
  have heq : Ring.choose (δ - 1 + (r : ℝ)) r =
      (δ / (δ + (r : ℝ))) * Ring.choose (δ + (r : ℝ)) r := by
    field_simp [hdr.ne']; linarith [hrel]
  refine (div_le_iff₀ hden).mpr ?_
  rw [heq]
  exact mul_le_mul_of_nonneg_left (ring_choose_mono_of_pos hδ (Nat.sub_le n m)) (by positivity)

private lemma continuous_eval_mvPoly2 (q : MvPolynomial (Fin 2) ℝ) :
    Continuous fun x : ℝ × ℝ ↦ MvPolynomial.eval ![x.1, x.2] q := by
  rw [show (fun x : ℝ × ℝ ↦ MvPolynomial.eval ![x.1, x.2] q) =
      fun x : ℝ × ℝ ↦ ∑ s ∈ q.support, q.coeff s * (x.1 ^ s 0 * x.2 ^ s 1) from funext fun x ↦ by
    conv_lhs => rw [q.as_sum]
    rw [map_sum]; exact Finset.sum_congr rfl fun s _ ↦ by
      simp [MvPolynomial.eval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two]]
  fun_prop

private lemma exists_mvPolynomial_abs_sub_lt {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f parabolicBiangle) {η : ℝ} (hη : 0 < η) :
    ∃ p : MvPolynomial (Fin 2) ℝ,
      ∀ z ∈ parabolicBiangle, |MvPolynomial.eval ![z.1, z.2] p - f z| < η := by
  have hcomp : CompactSpace parabolicBiangle :=
    isCompact_iff_compactSpace.mp isCompact_parabolicBiangle
  let Φ : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] C(parabolicBiangle, ℝ) :=
    { toFun := fun p ↦ ⟨fun z ↦ MvPolynomial.eval ![z.val.1, z.val.2] p,
        (continuous_eval_mvPoly2 p).comp continuous_subtypeVal⟩
      map_one' := by ext; simp
      map_mul' := fun _ _ ↦ by ext; simp
      map_zero' := by ext; simp
      map_add' := fun _ _ ↦ by ext; simp
      commutes' := fun _ ↦ by ext; simp }
  have hsep : Φ.range.SeparatesPoints := by
    intro u v huv; by_cases h1 : u.val.1 = v.val.1
    · have h2 : u.val.2 ≠ v.val.2 := fun h2 ↦ huv (Subtype.ext (Prod.ext h1 h2))
      exact ⟨_, ⟨Φ (MvPolynomial.X 1), ⟨MvPolynomial.X 1, rfl⟩, rfl⟩, by simpa [Φ] using h2⟩
    · exact ⟨_, ⟨Φ (MvPolynomial.X 0), ⟨MvPolynomial.X 0, rfl⟩, rfl⟩, by simpa [Φ] using h1⟩
  obtain ⟨⟨g, p, rfl⟩, hg⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints Φ.range hsep
      ⟨parabolicBiangle.domRestrict f, continuousOn_iff_continuous_domRestrict.mp hf⟩ η hη
  refine ⟨p, fun z hz ↦ ?_⟩
  simpa [Φ, Real.norm_eq_abs] using (ContinuousMap.norm_lt_iff _ hη).mp hg ⟨z, hz⟩

private lemma integrable_mul_of_continuousOn {a b : ℝ}
    {f g : ℝ × ℝ → ℝ} (hf : Integrable f (parabolicMeasure a b))
    (hg : ContinuousOn g parabolicBiangle) :
    Integrable (fun y ↦ f y * g y) (parabolicMeasure a b) := by
  obtain ⟨C, hC⟩ := isCompact_parabolicBiangle.exists_bound_of_continuousOn hg
  have hm : AEStronglyMeasurable g (parabolicMeasure a b) := by
    rw [parabolicMeasure_def]
    exact (hg.aestronglyMeasurable measurableSet_parabolicBiangle).mono_ac
      (withDensity_absolutelyContinuous _ _)
  exact (hf.bdd_mul hm ((ae_parabolicMeasure_mem a b).mono fun y hy ↦ by
    simpa [Real.norm_eq_abs] using hC y hy)).congr
    (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)

/-- Continuity of `y ↦ parabolicReprodKernel a b n x y` on `parabolicBiangle`. -/
theorem continuousOn_parabolicReprodKernel_right (a b : ℝ) (n : ℕ) (x : ℝ × ℝ) :
    ContinuousOn (parabolicReprodKernel a b n x) parabolicBiangle :=
  (continuous_eval_mvPoly2 (parabolicReprodKernelPoly a b n x)).continuousOn.congr fun _ hy ↦
    (eval_parabolicReprodKernelPoly a b n x hy).symm

/-- Continuity of `y ↦ parabolicCesaroKernel a b δ n x y` on `parabolicBiangle`. -/
theorem continuousOn_parabolicCesaroKernel_right (a b δ : ℝ) (n : ℕ) (x : ℝ × ℝ) :
    ContinuousOn (parabolicCesaroKernel a b δ n x) parabolicBiangle := by
  rw [show parabolicCesaroKernel a b δ n x = fun y ↦ (Ring.choose (δ + (n : ℝ)) n)⁻¹ *
      ∑ m ∈ Finset.range (n + 1), Ring.choose (δ - 1 + ((n - m : ℕ) : ℝ)) (n - m) *
        parabolicSumKernel a b m x y from funext (parabolicCesaroKernel_def a b δ n x)]
  exact (continuousOn_finsetSum _ fun m _ ↦
    (continuousOn_parabolicSumKernel_right a b m x).const_mul _).const_mul _

/-- Exact reproduction of constant functions by the Cesàro `(C, δ)` mean `parabolicCesaroMean`
for `-1 < a`, `-1 / 2 < b`, `0 < δ`, and `x ∈ parabolicBiangle`. -/
theorem parabolicCesaroMean_const {a b δ : ℝ} (ha : -1 < a) (hb : -1 / 2 < b)
    (hδ : 0 < δ) (n : ℕ) (c : ℝ) {x : ℝ × ℝ} (hx : x ∈ parabolicBiangle) :
    parabolicCesaroMean a b δ n (fun _ ↦ c) x = c := by
  have hden_pos : 0 < Ring.choose (δ + (n : ℝ)) n := by
    simpa [show δ + 1 - 1 = δ by ring] using ring_choose_pos_of_pos (by linarith : 0 < δ + 1) n
  have hsum_eq : (fun y : ℝ × ℝ ↦ c * parabolicCesaroKernel a b δ n x y) = fun y ↦
      ∑ m ∈ Finset.range (n + 1), ((Ring.choose (δ + (n : ℝ)) n)⁻¹ *
        Ring.choose (δ - 1 + ((n - m : ℕ) : ℝ)) (n - m)) *
          (c * parabolicSumKernel a b m x y) := by
    ext y; rw [parabolicCesaroKernel_def, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [parabolicCesaroMean_def, hsum_eq,
    MeasureTheory.integral_finsetSum (Finset.range (n + 1)) fun m _ ↦
      ((integrable_parabolicMeasure_of_continuousOn ha hb
        (continuousOn_parabolicSumKernel_right a b m x)).const_mul c).const_mul _]
  have hterm : ∀ m ∈ Finset.range (n + 1),
      ∫ y, ((Ring.choose (δ + (n : ℝ)) n)⁻¹ *
        Ring.choose (δ - 1 + ((n - m : ℕ) : ℝ)) (n - m)) *
          (c * parabolicSumKernel a b m x y) ∂(parabolicMeasure a b) =
      (Ring.choose (δ + (n : ℝ)) n)⁻¹ * Ring.choose (δ - 1 + ((n - m : ℕ) : ℝ)) (n - m) * c := by
    intro m _
    have h1 : ∫ y, parabolicSumKernel a b m x y ∂(parabolicMeasure a b) = 1 := by
      simpa using integral_parabolicMeasure_eval_mul_parabolicSumKernel ha hb m (p := 1)
        (by simp) hx
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, h1, mul_one]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Finset.mul_sum,
    show ∑ m ∈ Finset.range (n + 1), Ring.choose (δ - 1 + ((n - m : ℕ) : ℝ)) (n - m) =
      ∑ r ∈ Finset.range (n + 1), Ring.choose (δ - 1 + (r : ℝ)) r from
      Finset.sum_bij' (fun m _ ↦ n - m) (fun r _ ↦ n - r)
        (fun m hm ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hm; omega))
        (fun r hr ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega))
        (fun m hm ↦ by have := Finset.mem_range.mp hm; omega)
        (fun r hr ↦ by have := Finset.mem_range.mp hr; omega) (fun _ _ ↦ rfl),
    sum_ring_choose_hockey_stick_local δ n, inv_mul_cancel₀ hden_pos.ne', one_mul]

/-- Uniform convergence of Cesàro `(C, δ)` means `parabolicCesaroMean a b δ n` on
`parabolicBiangle` for every bivariate polynomial `p` and every `δ > 0`, proved unconditionally
under standard Lean axioms. -/
theorem tendsto_parabolicCesaroMean_poly_uniform {a b δ : ℝ} (ha : -1 < a)
    (hb : -1 / 2 < b) (hδ : 0 < δ) (p : MvPolynomial (Fin 2) ℝ) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ parabolicBiangle,
      |parabolicCesaroMean a b δ n (fun y ↦ MvPolynomial.eval ![y.1, y.2] p) x -
        MvPolynomial.eval ![x.1, x.2] p| < ε := by
  intro ε hε; set d := p.totalDegree
  set P : ℝ × ℝ → ℝ := fun y ↦ MvPolynomial.eval ![y.1, y.2] p
  have hp_cont : Continuous P := continuous_eval_mvPoly2 p
  obtain ⟨Mp, hMp⟩ := isCompact_parabolicBiangle.exists_bound_of_continuousOn hp_cont.continuousOn
  have hMp_nn : 0 ≤ Mp := le_trans (abs_nonneg _)
    (by simpa [Real.norm_eq_abs] using hMp _ parabolicCorner_mem_parabolicBiangle)
  have hK_bdd : ∀ m : ℕ, ∃ Mm : ℝ, 0 ≤ Mm ∧
      ∀ x ∈ parabolicBiangle, ∀ y ∈ parabolicBiangle, |parabolicSumKernel a b m x y| ≤ Mm := by
    intro m
    let F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun z ↦ ∑ r ∈ Finset.range (m + 1),
      ∑ k ∈ Finset.range (r + 1), MvPolynomial.eval ![z.1.1, z.1.2] (parabolicBasisPoly a b k r) *
        MvPolynomial.eval ![z.2.1, z.2.2] (parabolicBasisPoly a b k r) /
        parabolicBasisNormSq a b k r
    have hcont2 : Continuous F := continuous_finsetSum _ fun r _ ↦
      continuous_finsetSum _ fun k _ ↦ (((continuous_eval_mvPoly2 _).comp continuous_fst).mul
        ((continuous_eval_mvPoly2 _).comp continuous_snd)).div_const _
    obtain ⟨Mm, hMm⟩ := (isCompact_parabolicBiangle.prod
      isCompact_parabolicBiangle).exists_bound_of_continuousOn hcont2.continuousOn
    refine ⟨max Mm 0, le_max_right _ _, fun x hx y hy ↦ ?_⟩
    have heq : parabolicSumKernel a b m x y = F (x, y) := by
      simp_rw [parabolicSumKernel_def, parabolicReprodKernel_def]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [parabolicBasisFun_eq_eval_parabolicBasisPoly a b k r hx,
        parabolicBasisFun_eq_eval_parabolicBasisPoly a b k r hy]
    exact heq ▸ le_trans (by simpa [Real.norm_eq_abs] using hMm (x, y) ⟨hx, hy⟩) (le_max_left _ _)
  choose Mfun hMfun_nn hMfun using hK_bdd
  set B : ℝ := ∑ m ∈ Finset.range d, (Mp * Mfun m + Mp)
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun m _ ↦
    add_nonneg (mul_nonneg hMp_nn (hMfun_nn m)) hMp_nn
  obtain ⟨K, hK⟩ := exists_nat_gt (δ * (B + 1) / ε); refine ⟨d + K, fun n hn x hx ↦ ?_⟩
  have hdn : d ≤ n := le_trans (Nat.le_add_right d K) hn
  have hden_pos : 0 < Ring.choose (δ + (n : ℝ)) n := by
    simpa [show δ + 1 - 1 = δ by ring] using ring_choose_pos_of_pos (by linarith : 0 < δ + 1) n
  let w (m : ℕ) : ℝ :=
    Ring.choose (δ - 1 + ((n - m : ℕ) : ℝ)) (n - m) / Ring.choose (δ + (n : ℝ)) n
  let err (m : ℕ) : ℝ := ∫ y, P y * parabolicSumKernel a b m x y ∂(parabolicMeasure a b) - P x
  have hint_P (m) : Integrable (fun y ↦ P y * parabolicSumKernel a b m x y)
      (parabolicMeasure a b) := integrable_parabolicMeasure_of_continuousOn ha hb
    (hp_cont.continuousOn.mul (continuousOn_parabolicSumKernel_right a b m x))
  have hint_c (m) : Integrable (fun y ↦ P x * parabolicSumKernel a b m x y)
      (parabolicMeasure a b) := integrable_parabolicMeasure_of_continuousOn ha hb
    ((continuousOn_parabolicSumKernel_right a b m x).const_mul (P x))
  have hexp :
      parabolicCesaroMean a b δ n P x - P x = ∑ m ∈ Finset.range (n + 1), w m * err m := by
    conv_lhs => rhs; rw [← parabolicCesaroMean_const ha hb hδ n (P x) hx]
    have hkc := continuousOn_parabolicCesaroKernel_right a b δ n x
    rw [parabolicCesaroMean_def, parabolicCesaroMean_def, ← integral_sub
      (integrable_parabolicMeasure_of_continuousOn ha hb (show ContinuousOn (fun y ↦ P y *
        parabolicCesaroKernel a b δ n x y) parabolicBiangle from hp_cont.continuousOn.mul hkc))
      (integrable_parabolicMeasure_of_continuousOn ha hb (show ContinuousOn (fun y ↦ P x *
        parabolicCesaroKernel a b δ n x y) parabolicBiangle from hkc.const_mul (P x)))]
    have hfn : (fun y : ℝ × ℝ ↦
          P y * parabolicCesaroKernel a b δ n x y - P x * parabolicCesaroKernel a b δ n x y) =
        fun y ↦ ∑ m ∈ Finset.range (n + 1), w m *
          (P y * parabolicSumKernel a b m x y - P x * parabolicSumKernel a b m x y) := by
      ext y; rw [parabolicCesaroKernel_def]; simp_rw [← sub_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_; dsimp only [w]; ring
    rw [hfn, MeasureTheory.integral_finsetSum (Finset.range (n + 1)) (fun m _ ↦
        show Integrable (fun y ↦ w m *
          (P y * parabolicSumKernel a b m x y - P x * parabolicSumKernel a b m x y))
          (parabolicMeasure a b) from ((hint_P m).sub (hint_c m)).const_mul _)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [MeasureTheory.integral_const_mul, integral_sub (hint_P m) (hint_c m),
      MeasureTheory.integral_const_mul,
      show ∫ y, parabolicSumKernel a b m x y ∂(parabolicMeasure a b) = 1 by
        simpa using integral_parabolicMeasure_eval_mul_parabolicSumKernel ha hb m (p := 1)
          (by simp) hx, mul_one]
  have hvanish : ∑ m ∈ Finset.range (n + 1), w m * err m = ∑ m ∈ Finset.range d, w m * err m := by
    rw [← Finset.sum_subset (Finset.range_mono (by omega : d ≤ n + 1))]
    intro m _ hmd; have hdm : d ≤ m := by simp only [Finset.mem_range, not_lt] at hmd ⊢; exact hmd
    dsimp only [err]
    rw [integral_parabolicMeasure_eval_mul_parabolicSumKernel ha hb m hdm hx, sub_self, mul_zero]
  rw [hexp, hvanish]; refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
  have hterm_le :
      ∀ m ∈ Finset.range d, |w m * err m| ≤ (δ / (δ + (K : ℝ))) * (Mp * Mfun m + Mp) := by
    intro m hm; have hmd : m < d := Finset.mem_range.mp hm
    have hw_nn : 0 ≤ w m := div_nonneg (ring_choose_pos_of_pos hδ _).le hden_pos.le
    have hw_le : w m ≤ δ / (δ + (K : ℝ)) :=
      (ring_choose_cesaro_weight_le hδ m n).trans (div_le_div_of_nonneg_left hδ.le (by positivity)
        (add_le_add_right (by exact_mod_cast (by omega : K ≤ n - m)) δ))
    have hint_le : |err m| ≤ Mp * Mfun m + Mp := by
      have := isProbabilityMeasure_parabolicMeasure ha hb
      refine (abs_sub _ _).trans (add_le_add ?_ (by simpa [Real.norm_eq_abs] using hMp x hx))
      refine abs_integral_le_integral_abs.trans <|
        (integral_mono_ae (hint_P m).abs (integrable_const (Mp * Mfun m))
          ((ae_parabolicMeasure_mem a b).mono fun y hy ↦ ?_)).trans (by simp)
      dsimp only; change |P y * parabolicSumKernel a b m x y| ≤ Mp * Mfun m; rw [abs_mul]
      exact mul_le_mul (by simpa [Real.norm_eq_abs] using hMp y hy) (hMfun m x hx y hy)
        (abs_nonneg _) hMp_nn
    rw [abs_mul, abs_of_nonneg hw_nn]
    exact mul_le_mul hw_le hint_le (abs_nonneg _) (by positivity)
  refine (Finset.sum_le_sum hterm_le).trans_lt ?_; rw [← Finset.mul_sum]
  calc (δ / (δ + (K : ℝ))) * B
      ≤ (δ / (δ + (K : ℝ))) * (B + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ < (δ / (δ * (B + 1) / ε)) * (B + 1) := by
        have hpos1 : 0 < δ * (B + 1) / ε := by positivity
        exact mul_lt_mul_of_pos_right
          (div_lt_div_of_pos_left hδ hpos1 (lt_add_of_pos_of_lt hδ hK)) (by positivity)
    _ = ε := by field_simp [hδ.ne', hε.ne', (by linarith : B + 1 ≠ 0)]

/-- Convergence of Cesàro `(C, δ)` means at `parabolicCorner` for every bivariate polynomial `p`
and every `δ > 0`, proved unconditionally under standard Lean axioms. -/
theorem tendsto_parabolicCesaroMean_poly_corner {a b δ : ℝ} (ha : -1 < a)
    (hb : -1 / 2 < b) (hδ : 0 < δ) (p : MvPolynomial (Fin 2) ℝ) :
    Filter.Tendsto
      (fun n ↦ parabolicCesaroMean a b δ n (fun y ↦ MvPolynomial.eval ![y.1, y.2] p)
        parabolicCorner)
      Filter.atTop (nhds (MvPolynomial.eval ![1, 1] p)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := tendsto_parabolicCesaroMean_poly_uniform ha hb hδ p ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  simpa [Real.dist_eq, parabolicCorner_fst, parabolicCorner_snd] using
    hN n hn parabolicCorner parabolicCorner_mem_parabolicBiangle

/-- Uniform ($L^\infty$) contraction of `parabolicTranslate` on `parabolicBiangle` for
`0 ≤ b ≤ a`, proved under standard Lean axioms. -/
theorem sSup_abs_parabolicTranslate_le {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a)
    {x : ℝ × ℝ} (hx : x ∈ parabolicBiangle) {g : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g parabolicBiangle) :
    sSup ((fun y ↦ |parabolicTranslate a b x g y|) '' parabolicBiangle) ≤
      sSup ((fun z ↦ |g z|) '' parabolicBiangle) := by
  have hS_bdd : BddAbove ((fun z ↦ |g z|) '' parabolicBiangle) :=
    (isCompact_parabolicBiangle.image_of_continuousOn hg.abs).bddAbove
  refine csSup_le ⟨|parabolicTranslate a b x g parabolicCorner|,
    parabolicCorner, parabolicCorner_mem_parabolicBiangle, rfl⟩ ?_
  rintro _ ⟨y, hy, rfl⟩
  exact abs_parabolicTranslate_le hb hba hx hy hg fun z hz ↦ le_csSup hS_bdd ⟨z, hz, rfl⟩

/-- Integrability of `parabolicTranslate a b x g` against `parabolicMeasure a b` for continuous
`g` on `parabolicBiangle` (`0 ≤ b ≤ a`, `x ∈ parabolicBiangle`), proved under standard Lean
axioms. -/
theorem integrable_parabolicTranslate_of_continuousOn {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a)
    {x : ℝ × ℝ} (hx : x ∈ parabolicBiangle) {g : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g parabolicBiangle) :
    Integrable (parabolicTranslate a b x g) (parabolicMeasure a b) := by
  have := isProbabilityMeasure_parabolicMeasure (by linarith : -1 < a) (by linarith : -1 / 2 < b)
  have := isProbabilityMeasure_parabolicProductMeasure hb hba
  set K : Set (ℝ × ℝ × ℝ × ℝ) :=
    Set.Icc 0 1 ×ˢ (Set.Icc 0 Real.pi ×ˢ (Set.Icc 0 Real.pi ×ˢ Set.Icc 0 Real.pi))
  have hS_ae : ∀ᵐ yω ∂((parabolicMeasure a b).prod (parabolicProductMeasure a b)),
      yω ∈ parabolicBiangle ×ˢ K := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_parabolicMeasure_mem a b),
      Measure.quasiMeasurePreserving_snd.ae (ae_parabolicProductMeasure_mem hb hba)] with _ h1 h2
    exact ⟨h1, h2.1, h2.2.1, h2.2.2⟩
  have hon : Integrable (fun yω : (ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ) ↦
      g (parabolicProductMap x yω.1 yω.2))
      ((parabolicMeasure a b).prod (parabolicProductMeasure a b)) := by
    have hcomp := (hg.comp (continuous_parabolicProductMap.comp
      (continuous_const.prodMk continuous_id)).continuousOn
      (s := parabolicBiangle ×ˢ K) (fun yω hyω ↦
        parabolicProductMap_mem_parabolicBiangle hx hyω.1
          ⟨hyω.2.1, hyω.2.2.1, hyω.2.2.2.1, hyω.2.2.2.2⟩)).integrableOn_compact
      (μ := (parabolicMeasure a b).prod (parabolicProductMeasure a b))
      (isCompact_parabolicBiangle.prod
        (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))))
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hS_ae] at hcomp
  rw [show parabolicTranslate a b x g = fun y ↦
      ∫ ω, g (parabolicProductMap x y ω) ∂(parabolicProductMeasure a b) from
    funext (parabolicTranslate_def a b x g)]
  exact hon.integral_prod_left

/-- Continuity of `x ↦ parabolicCesaroMean a b δ n f x` on `parabolicBiangle`. -/
theorem continuousOn_parabolicCesaroMean {a b : ℝ} (_ha : -1 < a) (_hb : -1 / 2 < b)
    (δ : ℝ) (n : ℕ) {f : ℝ × ℝ → ℝ} (hf : Integrable f (parabolicMeasure a b)) :
    ContinuousOn (parabolicCesaroMean a b δ n f) parabolicBiangle := by
  have hint (m k : ℕ) : Integrable (fun y ↦ f y * parabolicBasisFun a b k m y)
      (parabolicMeasure a b) :=
    integrable_mul_of_continuousOn hf (continuousOn_parabolicBasisFun a b k m)
  have heq : parabolicCesaroMean a b δ n f = fun x ↦ (Ring.choose (δ + (n : ℝ)) n)⁻¹ *
      ∑ m ∈ Finset.range (n + 1), Ring.choose (δ + ((n - m : ℕ) : ℝ)) (n - m) *
        ∑ k ∈ Finset.range (m + 1),
          ((∫ y, f y * parabolicBasisFun a b k m y ∂(parabolicMeasure a b)) /
            parabolicBasisNormSq a b k m) * parabolicBasisFun a b k m x := by
    ext x; rw [parabolicCesaroMean_def]
    have hfun : (fun y : ℝ × ℝ ↦ f y * parabolicCesaroKernel a b δ n x y) = fun y ↦
        ∑ m ∈ Finset.range (n + 1),
          ((Ring.choose (δ + (n : ℝ)) n)⁻¹ * Ring.choose (δ + ((n - m : ℕ) : ℝ)) (n - m)) *
            ∑ k ∈ Finset.range (m + 1), (parabolicBasisFun a b k m x /
              parabolicBasisNormSq a b k m) * (f y * parabolicBasisFun a b k m y) := by
      ext y; rw [parabolicCesaroKernel_eq_sum_reprodKernel, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [parabolicReprodKernel_def]; simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hfun, MeasureTheory.integral_finsetSum (Finset.range (n + 1)) fun m _ ↦
        (integrable_finsetSum _ fun k _ ↦ (hint m k).const_mul _).const_mul _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum (Finset.range (m + 1))
        fun k _ ↦ (hint m k).const_mul _, mul_assoc]
    congr 2; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [MeasureTheory.integral_const_mul]; ring
  rw [heq]
  exact (continuousOn_finsetSum _ fun m _ ↦ (continuousOn_finsetSum _ fun k _ ↦
    (continuousOn_parabolicBasisFun a b k m).const_mul _).const_mul _).const_mul _

/-- For every `p : ℝ≥0∞` and `f ∈ L¹(parabolicMeasure a b)`, `parabolicCesaroMean a b δ n f`
belongs to `Lᵖ(parabolicMeasure a b)` under standard Lean axioms. -/
theorem memLp_parabolicCesaroMean {a b : ℝ} (ha : -1 < a) (hb : -1 / 2 < b)
    (δ : ℝ) (n : ℕ) {f : ℝ × ℝ → ℝ} (hf : Integrable f (parabolicMeasure a b)) (p : ℝ≥0∞) :
    MemLp (parabolicCesaroMean a b δ n f) p (parabolicMeasure a b) := by
  have := isProbabilityMeasure_parabolicMeasure ha hb
  have hcont := continuousOn_parabolicCesaroMean ha hb δ n hf
  obtain ⟨M, hM⟩ := isCompact_parabolicBiangle.exists_bound_of_continuousOn hcont
  refine MemLp.of_bound ?_ M ((ae_parabolicMeasure_mem a b).mono fun x hx ↦ hM x hx)
  rw [parabolicMeasure_def]
  exact (hcont.aestronglyMeasurable measurableSet_parabolicBiangle).mono_ac
    (withDensity_absolutelyContinuous _ _)

/-- For `1 ≤ p` and `MemLp f p (parabolicMeasure a b)`, `parabolicCesaroMean a b δ n f` belongs to
`L^q(parabolicMeasure a b)` for all `q : ℝ≥0∞`. -/
theorem memLp_parabolicCesaroMean_of_memLp {a b : ℝ} (ha : -1 < a) (hb : -1 / 2 < b)
    (δ : ℝ) (n : ℕ) {p q : ℝ≥0∞} (hp : 1 ≤ p) {f : ℝ × ℝ → ℝ}
    (hf : MemLp f p (parabolicMeasure a b)) :
    MemLp (parabolicCesaroMean a b δ n f) q (parabolicMeasure a b) := by
  have := isProbabilityMeasure_parabolicMeasure ha hb
  exact memLp_parabolicCesaroMean ha hb δ n (hf.integrable hp) q

/-- Cesàro `(C, δ)` mean operator lifted to `Lp ℝ p (parabolicMeasure a b)` for `1 ≤ p`. -/
def parabolicCesaroMeanLp {a b : ℝ} (ha : -1 < a) (hb : -1 / 2 < b) (δ : ℝ) (n : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (f : Lp ℝ p (parabolicMeasure a b)) :
    Lp ℝ p (parabolicMeasure a b) :=
  (memLp_parabolicCesaroMean_of_memLp ha hb δ n hp (Lp.memLp f)).toLp
    (parabolicCesaroMean a b δ n f)

/-- Definitional unfolding of `parabolicCesaroMeanLp`. -/
theorem parabolicCesaroMeanLp_def {a b : ℝ} (ha : -1 < a) (hb : -1 / 2 < b) (δ : ℝ) (n : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (f : Lp ℝ p (parabolicMeasure a b)) :
    parabolicCesaroMeanLp ha hb δ n hp f = (memLp_parabolicCesaroMean_of_memLp ha hb δ n hp
      (Lp.memLp f)).toLp (parabolicCesaroMean a b δ n f) := (rfl)

/-- Almost-everywhere equality between `parabolicCesaroMeanLp` and `parabolicCesaroMean`. -/
theorem coeFn_parabolicCesaroMeanLp {a b : ℝ} (ha : -1 < a) (hb : -1 / 2 < b) (δ : ℝ)
    (n : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p) (f : Lp ℝ p (parabolicMeasure a b)) :
    parabolicCesaroMeanLp ha hb δ n hp f =ᵐ[parabolicMeasure a b]
      parabolicCesaroMean a b δ n f := MemLp.coeFn_toLp _

/-- Parabolic biangle convolution `(f * g)(x) = ∫ y, f y * parabolicTranslate a b x g y dμ`. -/
def parabolicConv (a b : ℝ) (f g : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  ∫ y, f y * parabolicTranslate a b x g y ∂(parabolicMeasure a b)

/-- Definitional unfolding of `parabolicConv`. -/
theorem parabolicConv_def (a b : ℝ) (f g : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    parabolicConv a b f g x = ∫ y, f y * parabolicTranslate a b x g y ∂(parabolicMeasure a b) :=
  (rfl)

/-- Closed form `(δ - 2) / (δ + 1)` for `parabolicCesaroKernel 0 0 δ 1 parabolicCorner (0, 0)`
when `δ + 1 ≠ 0`, proved under standard Lean axioms. -/
theorem parabolicCesaroKernel_zero_zero_corner_origin_eq {δ : ℝ} (hδ : δ + 1 ≠ 0) :
    parabolicCesaroKernel 0 0 δ 1 parabolicCorner (0, 0) = (δ - 2) / (δ + 1) := by
  have hP0 : parabolicBasisFun 0 0 0 1 parabolicCorner = -1 := by
    rw [parabolicBasisFun_def, parabolicCorner_fst, parabolicCorner_snd, Real.sqrt_one, div_one,
      Nat.cast_zero, zero_add, Nat.sub_zero, zero_div, Real.rpow_zero, mul_one,
      Polynomial.jacobiPoly_zero, Polynomial.eval_one, mul_one, Polynomial.jacobiPoly_one]
    norm_num
  have hP0_0 : parabolicBasisFun 0 0 0 1 (0, 0) = 1 := by
    rw [parabolicBasisFun_def, Nat.cast_zero, zero_add, Nat.sub_zero, zero_div, Real.rpow_zero,
      mul_one, Polynomial.jacobiPoly_zero, Polynomial.eval_one, mul_one,
      Polynomial.jacobiPoly_one]; norm_num
  have hP1_0 : parabolicBasisFun 0 0 1 1 (0, 0) = 0 := by
    rw [parabolicBasisFun_def, Nat.cast_one, Real.zero_rpow (by norm_num), mul_zero, zero_mul]
  have hN0 : parabolicBasisNormSq 0 0 0 1 = 1 / 3 := by
    rw [parabolicBasisNormSq_def, Nat.cast_zero, add_zero, Nat.sub_zero,
      Polynomial.normalizedJacobiNormSq_zero (by norm_num) (by norm_num),
      div_self (Polynomial.jacobiBetaConst_pos (by norm_num) (by norm_num)).ne', one_mul, mul_one,
      Polynomial.normalizedJacobiNormSq_eq_pochhammer (by norm_num) (by norm_num) 1
        (Or.inl one_ne_zero)]
    norm_num [ascPochhammer_one]
  have hR1 : parabolicReprodKernel 0 0 1 parabolicCorner (0, 0) = -3 := by
    rw [parabolicReprodKernel_def, Finset.sum_range_succ, Finset.sum_range_one, hP0, hP0_0, hP1_0,
      hN0]; norm_num
  have hS1 : parabolicSumKernel 0 0 1 parabolicCorner (0, 0) = -2 := by
    rw [parabolicSumKernel_def, Finset.sum_range_succ, Finset.sum_range_one,
      parabolicReprodKernel_zero (by norm_num) (by norm_num), hR1]; norm_num
  rw [parabolicCesaroKernel_def, Finset.sum_range_succ, Finset.sum_range_one,
    parabolicSumKernel_zero (by norm_num) (by norm_num), hS1]
  simp only [Nat.sub_zero, Nat.sub_self, Nat.cast_one, Nat.cast_zero, add_zero,
    Ring.choose_zero_right, Ring.choose_one_right, one_mul, mul_one]
  field_simp [hδ]; ring

/-- Sharpness counterexample under standard Lean axioms: at `a = 0, b = 0`, the degree-`1` corner
Cesàro kernel at `(0, 0)` is strictly negative for every `-1 < δ < 2`, including values
`3 / 2 < δ < 2` above the $L^1$ summability threshold `a + b + 3 / 2 = 3 / 2`. -/
theorem parabolicCesaroKernel_zero_zero_corner_origin_neg {δ : ℝ} (hδ_gt : -1 < δ)
    (hδ_lt : δ < 2) :
    parabolicCesaroKernel 0 0 δ 1 parabolicCorner (0, 0) < 0 := by
  have hδ1 : 0 < δ + 1 := by linarith
  rw [parabolicCesaroKernel_zero_zero_corner_origin_eq hδ1.ne']
  exact div_neg_of_neg_of_pos (by linarith) hδ1

end StandardAxioms

section KoornwinderSchwartzProductAndTranslation

/-- **Koornwinder–Schwartz Product Formula on the Parabolic Biangle** (T. H. Koornwinder and
A. L. Schwartz, *Constructive Approximation* 13 (1997), 537–567, Theorem 3.3): for `0 ≤ b ≤ a`,
`k ≤ n`, and `x, y ∈ parabolicBiangle`, the product
`parabolicBasisFun a b k n x * parabolicBasisFun a b k n y` equals
`parabolicBasisFun a b k n parabolicCorner *`
`parabolicTranslate a b x (parabolicBasisFun a b k n) y`, proved under standard Lean axioms. -/
theorem koornwinder_schwartz_parabolic_product
    {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) {k n : ℕ} (hkn : k ≤ n)
    {x y : ℝ × ℝ} (hx : x ∈ parabolicBiangle) (hy : y ∈ parabolicBiangle) :
    parabolicBasisFun a b k n x * parabolicBasisFun a b k n y =
      parabolicBasisFun a b k n parabolicCorner *
        parabolicTranslate a b x (parabolicBasisFun a b k n) y :=
  koornwinder_schwartz_product_formula hb hba hkn hx hy

/-- Generalized-translation identity for `parabolicReprodKernel` (`0 ≤ b ≤ a`). -/
theorem parabolicReprodKernel_eq_translate {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (n : ℕ)
    {x y : ℝ × ℝ} (hx : x ∈ parabolicBiangle) (hy : y ∈ parabolicBiangle) :
    parabolicReprodKernel a b n x y =
      parabolicTranslate a b x (parabolicReprodKernel a b n parabolicCorner) y := by
  have := isProbabilityMeasure_parabolicProductMeasure hb hba
  have hint : ∀ k ∈ Finset.range (n + 1), Integrable (fun ω : ℝ × ℝ × ℝ × ℝ ↦
      (parabolicBasisFun a b k n parabolicCorner / parabolicBasisNormSq a b k n) *
        parabolicBasisFun a b k n (parabolicProductMap x y ω)) (parabolicProductMeasure a b) :=
    fun k _ ↦ (integrable_parabolicProductMeasure_of_continuousOn hb hba hx hy
      (continuousOn_parabolicBasisFun a b k n)).const_mul _
  have hexp : (fun ω : ℝ × ℝ × ℝ × ℝ ↦
        parabolicReprodKernel a b n parabolicCorner (parabolicProductMap x y ω)) =
      fun ω ↦ ∑ k ∈ Finset.range (n + 1),
        (parabolicBasisFun a b k n parabolicCorner / parabolicBasisNormSq a b k n) *
          parabolicBasisFun a b k n (parabolicProductMap x y ω) := by
    ext ω; rw [parabolicReprodKernel_def]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [parabolicTranslate_def, hexp, MeasureTheory.integral_finsetSum (Finset.range (n + 1)) hint,
    parabolicReprodKernel_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hne :=
    parabolicBasisFun_corner_ne_zero (by linarith : -1 < a) (by linarith : -1 / 2 < b) k n
  rw [MeasureTheory.integral_const_mul, ← parabolicTranslate_def, ← div_mul_eq_mul_div,
    mul_comm (parabolicBasisFun a b k n parabolicCorner / _), ← mul_div_assoc,
    mul_comm (parabolicTranslate _ _ _ _ _),
    ← koornwinder_schwartz_parabolic_product hb hba
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hx hy]
  field_simp [hne]

/-- Generalized-translation identity for `parabolicSumKernel` (`0 ≤ b ≤ a`). -/
theorem parabolicSumKernel_eq_translate {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (n : ℕ)
    {x y : ℝ × ℝ} (hx : x ∈ parabolicBiangle) (hy : y ∈ parabolicBiangle) :
    parabolicSumKernel a b n x y =
      parabolicTranslate a b x (parabolicSumKernel a b n parabolicCorner) y := by
  have := isProbabilityMeasure_parabolicProductMeasure hb hba
  rw [parabolicTranslate_def]; simp_rw [parabolicSumKernel_def]
  rw [MeasureTheory.integral_finsetSum (Finset.range (n + 1)) fun m _ ↦
    integrable_parabolicProductMeasure_of_continuousOn hb hba hx hy
      (continuousOn_parabolicReprodKernel_right a b m parabolicCorner)]
  simp_rw [← parabolicTranslate_def]
  exact Finset.sum_congr rfl fun m _ ↦ parabolicReprodKernel_eq_translate hb hba m hx hy

/-- Generalized-translation identity for `parabolicCesaroKernel` (`0 ≤ b ≤ a`). -/
theorem parabolicCesaroKernel_eq_translate {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (δ : ℝ) (n : ℕ)
    {x y : ℝ × ℝ} (hx : x ∈ parabolicBiangle) (hy : y ∈ parabolicBiangle) :
    parabolicCesaroKernel a b δ n x y =
      parabolicTranslate a b x (parabolicCesaroKernel a b δ n parabolicCorner) y := by
  have := isProbabilityMeasure_parabolicProductMeasure hb hba
  rw [parabolicTranslate_def]; simp_rw [parabolicCesaroKernel_def]
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum (Finset.range (n + 1))
    fun m _ ↦ (integrable_parabolicProductMeasure_of_continuousOn hb hba hx hy
      (continuousOn_parabolicSumKernel_right a b m parabolicCorner)).const_mul _]
  congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [MeasureTheory.integral_const_mul, ← parabolicTranslate_def,
    ← parabolicSumKernel_eq_translate hb hba m hx hy]

/-- Integral invariance of `parabolicTranslate` on `parabolicBasisFun a b k n`. -/
theorem integral_parabolicTranslate_parabolicBasisFun {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a)
    {x : ℝ × ℝ} (hx : x ∈ parabolicBiangle) {k n : ℕ} (hkn : k ≤ n) :
    ∫ y, parabolicTranslate a b x (parabolicBasisFun a b k n) y ∂(parabolicMeasure a b) =
      ∫ y, parabolicBasisFun a b k n y ∂(parabolicMeasure a b) := by
  have ha : -1 < a := by linarith
  have hb' : -1 / 2 < b := by linarith
  have := isProbabilityMeasure_parabolicMeasure ha hb'
  apply mul_left_cancel₀ (parabolicBasisFun_corner_ne_zero ha hb' k n)
  rw [← MeasureTheory.integral_const_mul]
  have hcongr : ∫ y, parabolicBasisFun a b k n parabolicCorner *
        parabolicTranslate a b x (parabolicBasisFun a b k n) y ∂(parabolicMeasure a b) =
      ∫ y, parabolicBasisFun a b k n x *
        parabolicBasisFun a b k n y ∂(parabolicMeasure a b) :=
    MeasureTheory.integral_congr_ae ((ae_parabolicMeasure_mem a b).mono fun y hy ↦ by
      dsimp only; rw [← koornwinder_schwartz_parabolic_product hb hba hkn hx hy])
  rw [hcongr, MeasureTheory.integral_const_mul]
  have hmul_one : ∫ y, parabolicBasisFun a b k n y ∂(parabolicMeasure a b) =
      if n = 0 ∧ k = 0 then parabolicBasisNormSq a b k n else 0 := by
    simpa [parabolicBasisFun_zero_zero] using
      integral_parabolicBasisFun_mul ha hb' (k' := 0) (n' := 0) hkn le_rfl
  rw [hmul_one]; split_ifs with h0
  · rcases h0 with ⟨rfl, rfl⟩; simp [parabolicBasisNormSq_zero_zero ha hb']
  · simp

/-- Integral invariance of `parabolicTranslate` on bivariate polynomials (`0 ≤ b ≤ a`). -/
theorem integral_parabolicTranslate_eval_mvPolynomial {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a)
    {x : ℝ × ℝ} (hx : x ∈ parabolicBiangle) (p : MvPolynomial (Fin 2) ℝ) :
    ∫ y, parabolicTranslate a b x (fun z ↦ MvPolynomial.eval ![z.1, z.2] p) y
        ∂(parabolicMeasure a b) =
      ∫ y, MvPolynomial.eval ![y.1, y.2] p ∂(parabolicMeasure a b) := by
  have ha : -1 < a := by linarith
  have hb' : -1 / 2 < b := by linarith
  have := isProbabilityMeasure_parabolicProductMeasure hb hba
  obtain ⟨c, hc⟩ := exists_sum_parabolicBasisPoly_eq ha hb' p.totalDegree le_rfl
  have hp_eq : ∀ z ∈ parabolicBiangle, MvPolynomial.eval ![z.1, z.2] p =
      ∑ m ∈ Finset.range (p.totalDegree + 1), ∑ k ∈ Finset.range (m + 1),
        c m k * parabolicBasisFun a b k m z := fun z hz ↦ by
    conv_lhs => rw [hc]
    simp only [map_sum, Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul,
      MvPolynomial.eval_C]
    exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ by
      rw [parabolicBasisFun_eq_eval_parabolicBasisPoly a b k m hz]
  have hT_eq : ∀ y ∈ parabolicBiangle,
      parabolicTranslate a b x (fun z ↦ MvPolynomial.eval ![z.1, z.2] p) y =
      ∑ m ∈ Finset.range (p.totalDegree + 1), ∑ k ∈ Finset.range (m + 1),
        c m k * parabolicTranslate a b x (parabolicBasisFun a b k m) y := fun y hy ↦ by
    rw [parabolicTranslate_def]
    have hPi (m k) := (integrable_parabolicProductMeasure_of_continuousOn hb hba hx hy
      (continuousOn_parabolicBasisFun a b k m)).const_mul (c m k)
    rw [MeasureTheory.integral_congr_ae ((ae_parabolicProductMeasure_mem hb hba).mono fun ω hω ↦
          hp_eq _ (parabolicProductMap_mem_parabolicBiangle hx hy hω)),
      MeasureTheory.integral_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun k _ ↦ hPi m k]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum _ fun k _ ↦ hPi m k]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [MeasureTheory.integral_const_mul, parabolicTranslate_def]
  have hTi (m k) := (integrable_parabolicTranslate_of_continuousOn hb hba hx
    (continuousOn_parabolicBasisFun a b k m)).const_mul (c m k)
  have hMi (m k) := (integrable_parabolicMeasure_of_continuousOn ha hb'
    (continuousOn_parabolicBasisFun a b k m)).const_mul (c m k)
  rw [MeasureTheory.integral_congr_ae ((ae_parabolicMeasure_mem a b).mono hT_eq),
    MeasureTheory.integral_congr_ae ((ae_parabolicMeasure_mem a b).mono hp_eq),
    MeasureTheory.integral_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun k _ ↦ hTi m k,
    MeasureTheory.integral_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun k _ ↦ hMi m k]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum _ fun k _ ↦ hTi m k,
    MeasureTheory.integral_finsetSum _ fun k _ ↦ hMi m k]
  exact Finset.sum_congr rfl fun k hk ↦ by
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      integral_parabolicTranslate_parabolicBasisFun hb hba hx
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]

/-- Integral invariance of `parabolicTranslate` for continuous functions on `parabolicBiangle`. -/
theorem integral_parabolicTranslate_eq_of_continuousOn {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a)
    {x : ℝ × ℝ} (hx : x ∈ parabolicBiangle) {g : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g parabolicBiangle) :
    ∫ y, parabolicTranslate a b x g y ∂(parabolicMeasure a b) =
      ∫ y, g y ∂(parabolicMeasure a b) := by
  have ha : -1 < a := by linarith
  have hb' : -1 / 2 < b := by linarith
  have := isProbabilityMeasure_parabolicMeasure ha hb'
  have := isProbabilityMeasure_parabolicProductMeasure hb hba
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  obtain ⟨p, hp⟩ := exists_mvPolynomial_abs_sub_lt hg (half_pos hε)
  set P : ℝ × ℝ → ℝ := fun z ↦ MvPolynomial.eval ![z.1, z.2] p
  have hP_cont : ContinuousOn P parabolicBiangle := (continuous_eval_mvPoly2 p).continuousOn
  have hTP := integrable_parabolicTranslate_of_continuousOn hb hba hx hP_cont
  have hTg := integrable_parabolicTranslate_of_continuousOn hb hba hx hg
  have hMP := integrable_parabolicMeasure_of_continuousOn ha hb' hP_cont
  have hMg := integrable_parabolicMeasure_of_continuousOn ha hb' hg
  have hdiff1 : |∫ y, parabolicTranslate a b x P y ∂(parabolicMeasure a b) -
      ∫ y, parabolicTranslate a b x g y ∂(parabolicMeasure a b)| ≤ ε / 2 := by
    rw [← integral_sub hTP hTg]
    refine abs_integral_le_integral_abs.trans <|
      (integral_mono_ae (hTP.sub hTg).abs (integrable_const (ε / 2))
        ((ae_parabolicMeasure_mem a b).mono fun y hy ↦ ?_)).trans (by simp)
    change |parabolicTranslate a b x P y - parabolicTranslate a b x g y| ≤ ε / 2
    rw [show parabolicTranslate a b x P y - parabolicTranslate a b x g y =
        parabolicTranslate a b x (fun z ↦ P z - g z) y by
      rw [parabolicTranslate_def, parabolicTranslate_def, parabolicTranslate_def, ← integral_sub
        (integrable_parabolicProductMeasure_of_continuousOn hb hba hx hy hP_cont)
        (integrable_parabolicProductMeasure_of_continuousOn hb hba hx hy hg)]]
    exact abs_parabolicTranslate_le hb hba hx hy (hP_cont.sub hg) fun z hz ↦ (hp z hz).le
  have hdiff2 :
      |∫ y, P y ∂(parabolicMeasure a b) - ∫ y, g y ∂(parabolicMeasure a b)| ≤ ε / 2 := by
    rw [← integral_sub hMP hMg]
    exact abs_integral_le_integral_abs.trans <|
      (integral_mono_ae (hMP.sub hMg).abs (integrable_const (ε / 2))
        ((ae_parabolicMeasure_mem a b).mono fun y hy ↦ (hp y hy).le)).trans (by simp)
  rw [Real.dist_eq, integral_parabolicTranslate_eval_mvPolynomial hb hba hx p] at *
  calc |∫ y, parabolicTranslate a b x g y ∂(parabolicMeasure a b) -
          ∫ y, g y ∂(parabolicMeasure a b)|
      ≤ |∫ y, parabolicTranslate a b x g y ∂(parabolicMeasure a b) -
          ∫ y, P y ∂(parabolicMeasure a b)| +
        |∫ y, P y ∂(parabolicMeasure a b) - ∫ y, g y ∂(parabolicMeasure a b)| := abs_sub_le _ _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add (by rwa [abs_sub_comm]) hdiff2
    _ = ε := add_halves ε

/-- Pushforward invariance of `parabolicProductMap` against `parabolicMeasure a b`. -/
theorem map_parabolicProductMap_eq_parabolicMeasure {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a)
    {x : ℝ × ℝ} (hx : x ∈ parabolicBiangle) :
    Measure.map (fun yω : (ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ) ↦ parabolicProductMap x yω.1 yω.2)
        ((parabolicMeasure a b).prod (parabolicProductMeasure a b)) =
      parabolicMeasure a b := by
  have := isProbabilityMeasure_parabolicMeasure (by linarith : -1 < a) (by linarith : -1 / 2 < b)
  have := isProbabilityMeasure_parabolicProductMeasure hb hba
  set T : (ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ) → ℝ × ℝ := fun yω ↦ parabolicProductMap x yω.1 yω.2
  have hT_meas : Measurable T :=
    (continuous_parabolicProductMap.comp (continuous_const.prodMk continuous_id)).measurable
  have := Measure.isFiniteMeasure_map
    ((parabolicMeasure a b).prod (parabolicProductMeasure a b)) T
  refine MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
  have hint_f : Integrable (fun yω ↦ f (T yω))
      ((parabolicMeasure a b).prod (parabolicProductMeasure a b)) :=
    (BoundedContinuousFunction.integrable _ f).comp_measurable hT_meas
  rw [MeasureTheory.integral_map hT_meas.aemeasurable f.continuous.aestronglyMeasurable,
    MeasureTheory.integral_prod _ hint_f]
  simpa only [T, parabolicTranslate_def] using
    integral_parabolicTranslate_eq_of_continuousOn hb hba hx f.continuous.continuousOn

/-- `MeasurePreserving` packaging of `map_parabolicProductMap_eq_parabolicMeasure`. -/
theorem measurePreserving_parabolicProductMap {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a)
    {x : ℝ × ℝ} (hx : x ∈ parabolicBiangle) :
    MeasurePreserving (fun yω : (ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ) ↦ parabolicProductMap x yω.1 yω.2)
      ((parabolicMeasure a b).prod (parabolicProductMeasure a b)) (parabolicMeasure a b) :=
  ⟨(continuous_parabolicProductMap.comp (continuous_const.prodMk continuous_id)).measurable,
    map_parabolicProductMap_eq_parabolicMeasure hb hba hx⟩

/-- Generalized translation `parabolicTranslate a b x` preserves `L¹(parabolicMeasure a b)`. -/
theorem integrable_parabolicTranslate {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a)
    {x : ℝ × ℝ} (hx : x ∈ parabolicBiangle) {g : ℝ × ℝ → ℝ}
    (hg : Integrable g (parabolicMeasure a b)) :
    Integrable (parabolicTranslate a b x g) (parabolicMeasure a b) := by
  have := isProbabilityMeasure_parabolicMeasure (by linarith : -1 < a) (by linarith : -1 / 2 < b)
  have := isProbabilityMeasure_parabolicProductMeasure hb hba
  rw [show parabolicTranslate a b x g = fun y ↦
      ∫ ω, g (parabolicProductMap x y ω) ∂(parabolicProductMeasure a b) from
    funext (parabolicTranslate_def a b x g)]
  exact ((measurePreserving_parabolicProductMap hb hba hx).integrable_comp_of_integrable
    hg).integral_prod_left

/-- Integral invariance `∫ parabolicTranslate a b x g dμ = ∫ g dμ` for every
`g ∈ L¹(parabolicMeasure a b)` (`0 ≤ b ≤ a`, `x ∈ parabolicBiangle`). -/
theorem integral_parabolicTranslate_eq {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a)
    {x : ℝ × ℝ} (hx : x ∈ parabolicBiangle) {g : ℝ × ℝ → ℝ}
    (hg : Integrable g (parabolicMeasure a b)) :
    ∫ y, parabolicTranslate a b x g y ∂(parabolicMeasure a b) =
      ∫ y, g y ∂(parabolicMeasure a b) := by
  have := isProbabilityMeasure_parabolicMeasure (by linarith : -1 < a) (by linarith : -1 / 2 < b)
  have := isProbabilityMeasure_parabolicProductMeasure hb hba
  have hmp := measurePreserving_parabolicProductMap hb hba hx
  have hint : Integrable (fun yω : (ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ) ↦
      g (parabolicProductMap x yω.1 yω.2))
      ((parabolicMeasure a b).prod (parabolicProductMeasure a b)) :=
    hmp.integrable_comp_of_integrable hg
  have hmap : ∫ yω : (ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ), g (parabolicProductMap x yω.1 yω.2)
        ∂((parabolicMeasure a b).prod (parabolicProductMeasure a b)) =
      ∫ y, g y ∂(parabolicMeasure a b) := by
    have h := MeasureTheory.integral_map
      (μ := (parabolicMeasure a b).prod (parabolicProductMeasure a b))
      hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hg.aestronglyMeasurable)
    rw [hmp.map_eq] at h; exact h.symm
  simpa only [parabolicTranslate_def] using (MeasureTheory.integral_prod _ hint).symm.trans hmap

/-- $L^1(parabolicMeasure a b)$ contraction of `parabolicTranslate` for all `L¹` functions. -/
theorem integral_abs_parabolicTranslate_le {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a)
    {x : ℝ × ℝ} (hx : x ∈ parabolicBiangle) {g : ℝ × ℝ → ℝ}
    (hg : Integrable g (parabolicMeasure a b)) :
    ∫ y, |parabolicTranslate a b x g y| ∂(parabolicMeasure a b) ≤
      ∫ y, |g y| ∂(parabolicMeasure a b) :=
  (MeasureTheory.integral_mono (integrable_parabolicTranslate hb hba hx hg).abs
    (integrable_parabolicTranslate hb hba hx hg.abs) fun _ ↦ by
      simp only [parabolicTranslate_def]; exact abs_integral_le_integral_abs).trans_eq
    (integral_parabolicTranslate_eq hb hba hx hg.abs)

private lemma lintegral_rpow_le_of_prob {Ω : Type*} [MeasurableSpace Ω]
    {σ : Measure Ω} [IsProbabilityMeasure σ] {f : Ω → ℝ≥0∞} (hf : AEMeasurable f σ)
    {r : ℝ} (hr : 1 ≤ r) :
    (∫⁻ ω, f ω ∂σ) ^ r ≤ ∫⁻ ω, f ω ^ r ∂σ := by
  rcases eq_or_lt_of_le hr with rfl | hr1
  · simp
  · have hpos : 0 < r := by linarith
    have hconj : r.HolderConjugate (r / (r - 1)) :=
      Real.holderConjugate_iff.mpr ⟨hr1, by field_simp [show r - 1 ≠ 0 by linarith]; ring⟩
    have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq σ hconj hf
      (aemeasurable_const : AEMeasurable (fun _ : Ω ↦ (1 : ℝ≥0∞)) σ)
    simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ] at hholder
    exact (ENNReal.rpow_le_rpow hholder hpos.le).trans_eq (by
      rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hpos.ne', ENNReal.rpow_one])

/-- $L^p(\mu_{a,b})$ contraction of `parabolicTranslate a b x` for every `1 ≤ p ≤ ∞` and every
`AEStronglyMeasurable` function `g`. -/
theorem eLpNorm_parabolicTranslate_le {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a)
    {x : ℝ × ℝ} (hx : x ∈ parabolicBiangle) {g : ℝ × ℝ → ℝ}
    (hg : AEStronglyMeasurable g (parabolicMeasure a b)) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (parabolicTranslate a b x g) p (parabolicMeasure a b) ≤
      eLpNorm g p (parabolicMeasure a b) := by
  have := isProbabilityMeasure_parabolicMeasure (by linarith : -1 < a) (by linarith : -1 / 2 < b)
  have := isProbabilityMeasure_parabolicProductMeasure hb hba
  rcases eq_or_ne (eLpNorm g p (parabolicMeasure a b)) ⊤ with htop | hlt_top
  · rw [htop]; exact le_top
  have hmem : MemLp g p (parabolicMeasure a b) :=
    memLp_iff_eLpNorm_of_isFiniteMeasure.mpr (lt_top_iff_ne_top.mpr hlt_top)
  have hint_g : Integrable g (parabolicMeasure a b) := hmem.integrable hp
  have hmp := measurePreserving_parabolicProductMap hb hba hx
  have hint_comp : Integrable (fun yω : (ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ) ↦
      g (parabolicProductMap x yω.1 yω.2))
      ((parabolicMeasure a b).prod (parabolicProductMeasure a b)) :=
    hmp.integrable_comp_of_integrable hint_g
  have hmeas_T := (integrable_parabolicTranslate hb hba hx hint_g).aestronglyMeasurable
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · rw [eLpNorm_exponent_top hmeas_T, eLpNorm_exponent_top hg]
    refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
    filter_upwards [Measure.ae_ae_of_ae_prod
      (hmp.quasiMeasurePreserving.ae (ae_le_eLpNormEssSup (f := g) (μ := parabolicMeasure a b)))]
      with y hy
    calc ‖parabolicTranslate a b x g y‖ₑ
        ≤ ∫⁻ ω, ‖g (parabolicProductMap x y ω)‖ₑ ∂(parabolicProductMeasure a b) := by
          rw [parabolicTranslate_def]; exact eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ _, eLpNormEssSup g (parabolicMeasure a b) ∂(parabolicProductMeasure a b) :=
          lintegral_mono_ae hy
      _ = eLpNormEssSup g (parabolicMeasure a b) := by simp
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    have hr : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
    have hpos : 0 < p.toReal := by linarith
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hmeas_T,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hg]
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    calc ∫⁻ y, ‖parabolicTranslate a b x g y‖ₑ ^ p.toReal ∂(parabolicMeasure a b)
        ≤ ∫⁻ y, (∫⁻ ω, ‖g (parabolicProductMap x y ω)‖ₑ ∂(parabolicProductMeasure a b)) ^ p.toReal
            ∂(parabolicMeasure a b) := lintegral_mono fun _ ↦ ENNReal.rpow_le_rpow (by
          rw [parabolicTranslate_def]; exact eNorm_integral_le_lintegral_eNorm _) hpos.le
      _ ≤ ∫⁻ y, ∫⁻ ω, ‖g (parabolicProductMap x y ω)‖ₑ ^ p.toReal ∂(parabolicProductMeasure a b)
            ∂(parabolicMeasure a b) := lintegral_mono_ae (hint_comp.prod_right_ae.mono fun _ hy ↦
          lintegral_rpow_le_of_prob hy.aestronglyMeasurable.eNorm hr)
      _ = ∫⁻ z, ‖g z‖ₑ ^ p.toReal ∂(parabolicMeasure a b) := by
          rw [← lintegral_prod _ (hint_comp.aestronglyMeasurable.eNorm.pow_const p.toReal)]
          have hlm := MeasureTheory.lintegral_map'
            (μ := (parabolicMeasure a b).prod (parabolicProductMeasure a b))
            (hmp.map_eq.symm ▸ (hg.eNorm.pow_const p.toReal)) hmp.measurable.aemeasurable
          rw [hmp.map_eq] at hlm; exact hlm.symm

private theorem measurePreserving_parabolicProductMap_triple {a b : ℝ} (hb : 0 ≤ b)
    (hba : b ≤ a) :
    MeasurePreserving (fun xyω : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ × ℝ × ℝ) ↦
        parabolicProductMap xyω.1.1 xyω.1.2 xyω.2)
      (((parabolicMeasure a b).prod (parabolicMeasure a b)).prod (parabolicProductMeasure a b))
      (parabolicMeasure a b) := by
  have := isProbabilityMeasure_parabolicMeasure (by linarith : -1 < a) (by linarith : -1 / 2 < b)
  have := isProbabilityMeasure_parabolicProductMeasure hb hba
  set F : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ × ℝ × ℝ) → ℝ × ℝ :=
    fun xyω ↦ parabolicProductMap xyω.1.1 xyω.1.2 xyω.2
  have hF_meas : Measurable F := (continuous_parabolicProductMap.comp
    ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))).measurable
  refine ⟨hF_meas, ?_⟩
  have := Measure.isFiniteMeasure_map
    (((parabolicMeasure a b).prod (parabolicMeasure a b)).prod (parabolicProductMeasure a b)) F
  refine MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure fun h ↦ ?_
  rw [MeasureTheory.integral_map hF_meas.aemeasurable h.continuous.aestronglyMeasurable]
  have hassoc := (MeasureTheory.measurePreserving_prodAssoc (parabolicMeasure a b)
    (parabolicMeasure a b) (parabolicProductMeasure a b)).symm.integral_comp'
    (fun xyω ↦ h (F xyω))
  have hint2 : Integrable (fun xyω : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ)) ↦
      h (parabolicProductMap xyω.1 xyω.2.1 xyω.2.2))
      ((parabolicMeasure a b).prod ((parabolicMeasure a b).prod (parabolicProductMeasure a b))) :=
    (BoundedContinuousFunction.integrable _ h).comp_measurable
      continuous_parabolicProductMap.measurable
  rw [← hassoc]
  change ∫ xyω : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ)),
      h (parabolicProductMap xyω.1 xyω.2.1 xyω.2.2) ∂((parabolicMeasure a b).prod
        ((parabolicMeasure a b).prod (parabolicProductMeasure a b))) = _
  rw [MeasureTheory.integral_prod _ hint2]
  have hslice : (fun x : ℝ × ℝ ↦ ∫ y : (ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ),
        h (parabolicProductMap x y.1 y.2)
        ∂((parabolicMeasure a b).prod (parabolicProductMeasure a b))) =ᵐ[parabolicMeasure a b]
      fun _ ↦ ∫ z : ℝ × ℝ, h z ∂(parabolicMeasure a b) :=
    (ae_parabolicMeasure_mem a b).mono fun x hx ↦ by
      have hmp := measurePreserving_parabolicProductMap hb hba hx
      have hlm := MeasureTheory.integral_map
        (μ := (parabolicMeasure a b).prod (parabolicProductMeasure a b))
        hmp.measurable.aemeasurable h.continuous.aestronglyMeasurable
      rw [hmp.map_eq] at hlm; exact hlm.symm
  rw [MeasureTheory.integral_congr_ae hslice, MeasureTheory.integral_const]
  simp [Measure.real_def]

/-- Young's inequality for parabolic biangle convolution `parabolicConv`: for `0 ≤ b ≤ a`,
`1 ≤ p`, and `AEStronglyMeasurable` functions `f, g` with respect to `parabolicMeasure a b`,
`‖parabolicConv a b f g‖_{L^p} ≤ ‖f‖_{L^p} * ‖g‖_{L¹}`. -/
theorem eLpNorm_parabolicConv_le {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a)
    {f g : ℝ × ℝ → ℝ} (hf : AEStronglyMeasurable f (parabolicMeasure a b))
    (hg : AEStronglyMeasurable g (parabolicMeasure a b)) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (parabolicConv a b f g) p (parabolicMeasure a b) ≤
      eLpNorm f p (parabolicMeasure a b) * eLpNorm g 1 (parabolicMeasure a b) := by
  have := isProbabilityMeasure_parabolicMeasure (by linarith : -1 < a) (by linarith : -1 / 2 < b)
  have := isProbabilityMeasure_parabolicProductMeasure hb hba
  set μ := parabolicMeasure a b
  by_cases hg0 : eLpNorm g 1 μ = 0
  · have hae_g0 : g =ᵐ[μ] 0 := (eLpNorm_eq_zero_iff one_ne_zero).mp hg0
    have hconv0 : parabolicConv a b f g =ᵐ[μ] 0 :=
      (ae_parabolicMeasure_mem a b).mono fun x hx ↦ by
        have hT0 : parabolicTranslate a b x g =ᵐ[μ] 0 :=
          (Measure.ae_ae_of_ae_prod
            ((measurePreserving_parabolicProductMap hb hba hx).quasiMeasurePreserving.ae
              hae_g0)).mono fun _ hy ↦ by
            simp only [parabolicTranslate_def]; exact MeasureTheory.integral_eq_zero_of_ae hy
        exact MeasureTheory.integral_eq_zero_of_ae (hT0.mono fun _ hy ↦ by simp [hy])
    rw [eLpNorm_congr_ae hconv0, eLpNorm_zero]; exact zero_le
  by_cases hf0 : eLpNorm f p μ = 0
  · have hae_f0 : f =ᵐ[μ] 0 := (eLpNorm_eq_zero_iff (zero_lt_one.trans_le hp).ne').mp hf0
    rw [show parabolicConv a b f g = 0 from funext fun _ ↦
        MeasureTheory.integral_eq_zero_of_ae (hae_f0.mono fun _ hy ↦ by simp [hy]), eLpNorm_zero]
    exact zero_le
  rcases eq_or_ne (eLpNorm f p μ) ⊤ with hftop | hflt
  · rw [hftop, ENNReal.top_mul hg0]; exact le_top
  rcases eq_or_ne (eLpNorm g 1 μ) ⊤ with hgtop | hglt
  · rw [hgtop, ENNReal.mul_top hf0]; exact le_top
  have hf_mem : MemLp f p μ :=
    memLp_iff_eLpNorm_of_isFiniteMeasure.mpr (lt_top_iff_ne_top.mpr hflt)
  have hg_mem : MemLp g 1 μ :=
    memLp_iff_eLpNorm_of_isFiniteMeasure.mpr (lt_top_iff_ne_top.mpr hglt)
  have hint3 : Integrable (fun xyω : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ × ℝ × ℝ) ↦
      g (parabolicProductMap xyω.1.1 xyω.1.2 xyω.2))
      (((parabolicMeasure a b).prod (parabolicMeasure a b)).prod (parabolicProductMeasure a b)) :=
    (measurePreserving_parabolicProductMap_triple hb hba).integrable_comp_of_integrable
      (hg_mem.integrable le_rfl)
  have hT_meas : AEStronglyMeasurable
      (Function.uncurry fun x y ↦ parabolicTranslate a b x g y) (μ.prod μ) := by
    simpa only [Function.uncurry_def, parabolicTranslate_def] using
      hint3.aestronglyMeasurable.integral_prod_right'
  have hA : ∀ᵐ x ∂μ, ∫⁻ y, ‖parabolicTranslate a b x g y‖ₑ ∂μ ≤ eLpNorm g 1 μ :=
    (ae_parabolicMeasure_mem a b).mono fun x hx ↦ by
      rw [← eLpNorm_one_eq_lintegral_eNorm
        (integrable_parabolicTranslate hb hba hx (hg_mem.integrable le_rfl)).aestronglyMeasurable]
      exact eLpNorm_parabolicTranslate_le hb hba hx hg le_rfl
  have hB : ∀ᵐ y ∂μ, ∫⁻ x, ‖parabolicTranslate a b x g y‖ₑ ∂μ ≤ eLpNorm g 1 μ :=
    (ae_parabolicMeasure_mem a b).mono fun y hy ↦ by
      rw [show (fun x ↦ ‖parabolicTranslate a b x g y‖ₑ) = fun x ↦ ‖parabolicTranslate a b y g x‖ₑ
          from funext fun x ↦ by rw [parabolicTranslate_symm],
        ← eLpNorm_one_eq_lintegral_eNorm (integrable_parabolicTranslate hb hba hy
          (hg_mem.integrable le_rfl)).aestronglyMeasurable]
      exact eLpNorm_parabolicTranslate_le hb hba hy hg le_rfl
  have hconv_meas : AEStronglyMeasurable (parabolicConv a b f g) μ := by
    have hT_enorm : AEMeasurable
        (fun xy : (ℝ × ℝ) × (ℝ × ℝ) ↦ ‖parabolicTranslate a b xy.1 g xy.2‖ₑ) (μ.prod μ) :=
      hT_meas.eNorm
    have hcol_ae := Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae
        hT_enorm.ae_eq_mk)
    have hfin_int : ∫⁻ xy : (ℝ × ℝ) × (ℝ × ℝ),
        ‖f xy.2 * parabolicTranslate a b xy.1 g xy.2‖ₑ ∂(μ.prod μ) < ⊤ := by
      have hprod_enorm : AEMeasurable
          (fun xy : (ℝ × ℝ) × (ℝ × ℝ) ↦ ‖f xy.2‖ₑ * ‖parabolicTranslate a b xy.1 g xy.2‖ₑ)
          (μ.prod μ) := (hf.comp_snd).eNorm.mul hT_enorm
      rw [show (fun xy : (ℝ × ℝ) × (ℝ × ℝ) ↦ ‖f xy.2 * parabolicTranslate a b xy.1 g xy.2‖ₑ) =
          fun xy ↦ ‖f xy.2‖ₑ * ‖parabolicTranslate a b xy.1 g xy.2‖ₑ from
          funext fun _ ↦ eNorm_mul _ _,
        lintegral_prod_symm _ hprod_enorm]
      calc ∫⁻ y, ∫⁻ x, ‖f y‖ₑ * ‖parabolicTranslate a b x g y‖ₑ ∂μ ∂μ
          = ∫⁻ y, ‖f y‖ₑ * ∫⁻ x, ‖parabolicTranslate a b x g y‖ₑ ∂μ ∂μ := lintegral_congr_ae
            (hcol_ae.mono fun _ hy ↦ lintegral_const_mul'' _
              ((hT_enorm.measurable_mk.comp measurable_prodMk_right).aemeasurable.congr
                (hy.mono fun _ h ↦ h.symm)))
        _ ≤ ∫⁻ y, ‖f y‖ₑ * eLpNorm g 1 μ ∂μ := lintegral_mono_ae (hB.mono fun _ hy ↦ by gcongr)
        _ = (∫⁻ y, ‖f y‖ₑ ∂μ) * eLpNorm g 1 μ := lintegral_mul_const'' _ hf.eNorm
        _ < ⊤ := ENNReal.mul_lt_top (by
            rw [← eLpNorm_one_eq_lintegral_eNorm (hf_mem.mono_exponent hp).aestronglyMeasurable]
            exact (hf_mem.mono_exponent hp).eLpNorm_lt_top) (lt_top_iff_ne_top.mpr hglt)
    exact Integrable.aestronglyMeasurable
      (⟨(hf.comp_snd).mul hT_meas, hfin_int⟩ : Integrable _ (μ.prod μ)) |>.integral_prod_right'
  have hpt : ∀ x, ‖parabolicConv a b f g x‖ₑ ≤
      ∫⁻ y, ‖parabolicTranslate a b x g y‖ₑ * ‖f y‖ₑ ∂μ := fun x ↦ by
    rw [parabolicConv_def]; refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_
    dsimp only [μ]; simp_rw [eNorm_mul, mul_comm]
  have hschur := TauCeti.eLpNorm_lintegral_mul_le (μ := μ) (ν := μ)
    (k := fun x y ↦ ‖parabolicTranslate a b x g y‖ₑ) hT_meas.eNorm hf.eNorm hp hA hB
  refine (eLpNorm_mono_eNorm hconv_meas hpt).trans (hschur.trans_eq ?_)
  have h0 : 0 ≤ 1 - p.toReal⁻¹ := by
    simpa only [one_div] using ENNReal.one_sub_one_div_toReal_nonneg hp
  rw [← ENNReal.rpow_add_of_nonneg _ _ h0 (by positivity), sub_add_cancel, ENNReal.rpow_one,
    eLpNorm_eNorm f hf, mul_comm]

/-- Uniform ($L^\infty$) bound for `parabolicConv` against `L¹` functions. -/
theorem abs_parabolicConv_le {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a)
    {f g : ℝ × ℝ → ℝ} (hf : ContinuousOn f parabolicBiangle)
    (hg : Integrable g (parabolicMeasure a b)) {M : ℝ} (hM : ∀ z ∈ parabolicBiangle, |f z| ≤ M)
    {x : ℝ × ℝ} (hx : x ∈ parabolicBiangle) :
    |parabolicConv a b f g x| ≤ M * ∫ y, |g y| ∂(parabolicMeasure a b) := by
  have hM_nn : 0 ≤ M :=
    le_trans (abs_nonneg _) (hM parabolicCorner parabolicCorner_mem_parabolicBiangle)
  have hT_int := integrable_parabolicTranslate hb hba hx hg; rw [parabolicConv_def]
  calc |∫ y, f y * parabolicTranslate a b x g y ∂(parabolicMeasure a b)|
      ≤ ∫ y, |f y * parabolicTranslate a b x g y| ∂(parabolicMeasure a b) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ y, M * |parabolicTranslate a b x g y| ∂(parabolicMeasure a b) :=
        integral_mono_ae (integrable_mul_of_continuousOn hT_int hf |>.congr
          (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)).abs (hT_int.abs.const_mul M)
          ((ae_parabolicMeasure_mem a b).mono fun y hy ↦ by
            dsimp only; rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hM y hy) (abs_nonneg _))
    _ = M * ∫ y, |parabolicTranslate a b x g y| ∂(parabolicMeasure a b) :=
        MeasureTheory.integral_const_mul _ _
    _ ≤ M * ∫ y, |g y| ∂(parabolicMeasure a b) :=
        mul_le_mul_of_nonneg_left (integral_abs_parabolicTranslate_le hb hba hx hg) hM_nn

/-- Convolution identity for `parabolicProj a b n f` (`0 ≤ b ≤ a`, `x ∈ parabolicBiangle`). -/
theorem parabolicProj_eq_conv {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (n : ℕ) (f : ℝ × ℝ → ℝ)
    {x : ℝ × ℝ} (hx : x ∈ parabolicBiangle) :
    parabolicProj a b n f x =
      parabolicConv a b f (parabolicReprodKernel a b n parabolicCorner) x := by
  rw [parabolicProj_def, parabolicConv_def]
  exact MeasureTheory.integral_congr_ae ((ae_parabolicMeasure_mem a b).mono fun y hy ↦ by
    dsimp only; rw [parabolicReprodKernel_eq_translate hb hba n hx hy])

/-- Convolution identity for `parabolicCesaroMean a b δ n f` (`0 ≤ b ≤ a`). -/
theorem parabolicCesaroMean_eq_conv {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (δ : ℝ) (n : ℕ)
    (f : ℝ × ℝ → ℝ) {x : ℝ × ℝ} (hx : x ∈ parabolicBiangle) :
    parabolicCesaroMean a b δ n f x =
      parabolicConv a b f (parabolicCesaroKernel a b δ n parabolicCorner) x := by
  rw [parabolicCesaroMean_def, parabolicConv_def]
  exact MeasureTheory.integral_congr_ae ((ae_parabolicMeasure_mem a b).mono fun y hy ↦ by
    dsimp only; rw [parabolicCesaroKernel_eq_translate hb hba δ n hx hy])

/-- Corner domination of the $L^1(\mu_{a,b})$ norm of `parabolicCesaroKernel a b δ n x`. -/
theorem integral_abs_parabolicCesaroKernel_le_corner {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a)
    (δ : ℝ) (n : ℕ) {x : ℝ × ℝ} (hx : x ∈ parabolicBiangle) :
    ∫ y, |parabolicCesaroKernel a b δ n x y| ∂(parabolicMeasure a b) ≤
      ∫ y, |parabolicCesaroKernel a b δ n parabolicCorner y| ∂(parabolicMeasure a b) := by
  have hcongr : ∫ y, |parabolicCesaroKernel a b δ n x y| ∂(parabolicMeasure a b) =
      ∫ y, |parabolicTranslate a b x (parabolicCesaroKernel a b δ n parabolicCorner) y|
        ∂(parabolicMeasure a b) :=
    MeasureTheory.integral_congr_ae ((ae_parabolicMeasure_mem a b).mono fun y hy ↦ by
      dsimp only; rw [parabolicCesaroKernel_eq_translate hb hba δ n hx hy])
  rw [hcongr]
  exact integral_abs_parabolicTranslate_le hb hba hx
    (integrable_parabolicMeasure_of_continuousOn (by linarith) (by linarith)
      (continuousOn_parabolicCesaroKernel_right a b δ n parabolicCorner))

end KoornwinderSchwartzProductAndTranslation

section CesaroSummabilityAndPositivity

/-- **Uniform $L^1$ Bound for the Corner Cesàro Kernel on the Parabolic Biangle**
(W. zu Castell, F. Filbir, and Y. Xu, *Journal of Approximation Theory* 159 (2009), 167–179,
Theorem 3.2): for `-1 < a`, `-1 / 2 < b`, and `a + b + 3 / 2 < δ`, the `L¹(parabolicMeasure a b)`
norms of `parabolicCesaroKernel a b δ n parabolicCorner` are uniformly bounded in `n : ℕ`, proved
under standard Lean axioms. -/
theorem castell_filbir_xu_parabolicCesaroKernel_corner_l1_bdd
    {a b δ : ℝ} (ha : -1 < a) (hb : -1 / 2 < b) (hδ : a + b + 3 / 2 < δ) :
    ∃ C > (0 : ℝ), ∀ n : ℕ,
      ∫ x, |parabolicCesaroKernel a b δ n parabolicCorner x| ∂(parabolicMeasure a b) ≤ C :=
  castell_filbir_xu_corner_l1_bdd ha hb hδ

private lemma exists_cesaro_N_of_l1_bdd {a b : ℝ} (δ C : ℝ) (ha : -1 < a)
    (hb : -1 / 2 < b) (hδ : 0 < δ) (hC_pos : 0 < C)
    {S : Set (ℝ × ℝ)} (hS : S ⊆ parabolicBiangle)
    (hC : ∀ (n : ℕ) {x : ℝ × ℝ}, x ∈ S →
      ∫ y, |parabolicCesaroKernel a b δ n x y| ∂(parabolicMeasure a b) ≤ C)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f parabolicBiangle) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ S, |parabolicCesaroMean a b δ n f x - f x| < ε := by
  set η : ℝ := ε / (3 * (C + 1)); have hη : 0 < η := by positivity
  obtain ⟨p, hp⟩ := exists_mvPolynomial_abs_sub_lt hf hη
  set P : ℝ × ℝ → ℝ := fun z ↦ MvPolynomial.eval ![z.1, z.2] p
  have hP_cont : ContinuousOn P parabolicBiangle := (continuous_eval_mvPoly2 p).continuousOn
  obtain ⟨N, hN⟩ := tendsto_parabolicCesaroMean_poly_uniform ha hb hδ p (ε / 3) (by positivity)
  refine ⟨N, fun n hn x hxS ↦ ?_⟩; have hx := hS hxS
  have hk_cont := continuousOn_parabolicCesaroKernel_right a b δ n x
  have hfi : Integrable (fun y ↦ f y * parabolicCesaroKernel a b δ n x y)
      (parabolicMeasure a b) := integrable_parabolicMeasure_of_continuousOn ha hb (hf.mul hk_cont)
  have hPi : Integrable (fun y ↦ P y * parabolicCesaroKernel a b δ n x y)
      (parabolicMeasure a b) :=
    integrable_parabolicMeasure_of_continuousOn ha hb (hP_cont.mul hk_cont)
  have h1 : |parabolicCesaroMean a b δ n f x - parabolicCesaroMean a b δ n P x| ≤ η * C := by
    rw [parabolicCesaroMean_def, parabolicCesaroMean_def, ← integral_sub hfi hPi,
      show (fun y ↦ f y * parabolicCesaroKernel a b δ n x y -
          P y * parabolicCesaroKernel a b δ n x y) =
        fun y ↦ (f y - P y) * parabolicCesaroKernel a b δ n x y from funext fun _ ↦ by ring]
    calc |∫ y, (f y - P y) * parabolicCesaroKernel a b δ n x y ∂(parabolicMeasure a b)|
        ≤ ∫ y, |(f y - P y) * parabolicCesaroKernel a b δ n x y| ∂(parabolicMeasure a b) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ y, η * |parabolicCesaroKernel a b δ n x y| ∂(parabolicMeasure a b) :=
          integral_mono_ae
            (integrable_parabolicMeasure_of_continuousOn ha hb ((hf.sub hP_cont).mul hk_cont)).abs
            ((integrable_parabolicMeasure_of_continuousOn ha hb hk_cont).abs.const_mul η)
            ((ae_parabolicMeasure_mem a b).mono fun y hy ↦ by
              dsimp only; rw [abs_mul, abs_sub_comm]
              exact mul_le_mul_of_nonneg_right (hp y hy).le (abs_nonneg _))
      _ = η * ∫ y, |parabolicCesaroKernel a b δ n x y| ∂(parabolicMeasure a b) :=
          MeasureTheory.integral_const_mul _ _
      _ ≤ η * C := mul_le_mul_of_nonneg_left (hC n hxS) hη.le
  have h2 := hN n hn x hx; have h3 := hp x hx
  calc |parabolicCesaroMean a b δ n f x - f x|
      ≤ |parabolicCesaroMean a b δ n f x - parabolicCesaroMean a b δ n P x| +
        |parabolicCesaroMean a b δ n P x - P x| + |P x - f x| := by
          linarith [abs_sub_le (parabolicCesaroMean a b δ n f x)
            (parabolicCesaroMean a b δ n P x) (P x),
            abs_sub_le (parabolicCesaroMean a b δ n f x) (P x) (f x)]
    _ < η * C + ε / 3 + η := by linarith
    _ = 2 * ε / 3 := by dsimp only [η]; field_simp [show C + 1 ≠ 0 by positivity]; ring
    _ < ε := by linarith

/-- Corner Cesàro `(C, δ)` convergence on `parabolicBiangle` without requiring `0 ≤ b ≤ a`. -/
theorem parabolicCesaroMean_tendsto_corner {a b δ : ℝ} (ha : -1 < a) (hb : -1 / 2 < b)
    (hδ : a + b + 3 / 2 < δ) {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f parabolicBiangle) :
    Filter.Tendsto (fun n ↦ parabolicCesaroMean a b δ n f parabolicCorner)
      Filter.atTop (nhds (f parabolicCorner)) := by
  obtain ⟨C, hC_pos, hC⟩ := castell_filbir_xu_parabolicCesaroKernel_corner_l1_bdd ha hb hδ
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := exists_cesaro_N_of_l1_bdd δ C ha hb (by linarith) hC_pos
    (S := {parabolicCorner}) (Set.singleton_subset_iff.mpr parabolicCorner_mem_parabolicBiangle)
    (fun n _ hx ↦ by simpa [Set.mem_singleton_iff.mp hx] using hC n) hf hε
  exact ⟨N, fun n hn ↦ by simpa [Real.dist_eq] using hN n hn _ rfl⟩

/-- Corner Cesàro `(C, δ)` kernel positivity for `a + 2 * b + 4 ≤ δ`, via Gasper's theorem. -/
theorem parabolicCesaroKernel_corner_nonneg {a b δ : ℝ} (ha : -1 < a)
    (hb : -1 / 2 < b) (hδ : a + 2 * b + 4 ≤ δ) (n : ℕ)
    {x : ℝ × ℝ} (hx : x ∈ parabolicBiangle) :
    0 ≤ parabolicCesaroKernel a b δ n parabolicCorner x := by
  have hδ0 : 0 < δ := by linarith
  rw [parabolicCesaroKernel_corner_eq ha hb hδ0 hx n]
  refine mul_nonneg (mul_nonneg (div_nonneg hδ0.le (by positivity))
    (Polynomial.jacobiWeightNormConst_pos (by linarith) (by linarith)).le) ?_
  exact intervalIntegral.integral_nonneg (by norm_num : (-1 : ℝ) ≤ 1) fun t ht ↦ mul_nonneg
    (Polynomial.jacobiCesaroKernel_nonneg_of_neg_half_le (α := a + b + 1) (β := b)
      (by linarith) (by linarith) (by linarith) n ⟨by norm_num, le_rfl⟩
      (parabolicCornerArg_mem_Icc hx ht)) (Polynomial.jacobiWeight_nonneg _ _ ht)

/-- Nonnegativity of `parabolicCesaroKernel a b δ n x y` on `parabolicBiangle × parabolicBiangle`
for `0 ≤ b ≤ a` and `a + 2 * b + 4 ≤ δ`. -/
theorem parabolicCesaroKernel_nonneg {a b δ : ℝ} (hb : 0 ≤ b) (hba : b ≤ a)
    (hδ : a + 2 * b + 4 ≤ δ) (n : ℕ) {x y : ℝ × ℝ} (hx : x ∈ parabolicBiangle)
    (hy : y ∈ parabolicBiangle) :
    0 ≤ parabolicCesaroKernel a b δ n x y := by
  have := isProbabilityMeasure_parabolicProductMeasure hb hba
  rw [parabolicCesaroKernel_eq_translate hb hba δ n hx hy, parabolicTranslate_def]
  exact MeasureTheory.integral_nonneg_of_ae <|
    (ae_parabolicProductMeasure_mem hb hba).mono fun ω hω ↦
      parabolicCesaroKernel_corner_nonneg (by linarith) (by linarith) hδ n
        (parabolicProductMap_mem_parabolicBiangle hx hy hω)

/-- Positivity of `parabolicCesaroMean a b δ n f` on `parabolicBiangle`. -/
theorem parabolicCesaroMean_nonneg {a b δ : ℝ} (hb : 0 ≤ b) (hba : b ≤ a)
    (hδ : a + 2 * b + 4 ≤ δ) (n : ℕ) {f : ℝ × ℝ → ℝ}
    (hf : 0 ≤ᵐ[parabolicMeasure a b] f) {x : ℝ × ℝ} (hx : x ∈ parabolicBiangle) :
    0 ≤ parabolicCesaroMean a b δ n f x := by
  rw [parabolicCesaroMean_def]; refine MeasureTheory.integral_nonneg_of_ae ?_
  filter_upwards [hf, ae_parabolicMeasure_mem a b] with y hfy hy
  exact mul_nonneg hfy (parabolicCesaroKernel_nonneg hb hba hδ n hx hy)

/-- Uniform $L^1(\mu_{a,b})$ bound for `parabolicCesaroKernel a b δ n x` on `parabolicBiangle`. -/
theorem parabolicCesaroKernel_l1_bdd {a b δ : ℝ} (hb : 0 ≤ b) (hba : b ≤ a)
    (hδ : a + b + 3 / 2 < δ) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) {x : ℝ × ℝ}, x ∈ parabolicBiangle →
      ∫ y, |parabolicCesaroKernel a b δ n x y| ∂(parabolicMeasure a b) ≤ C := by
  obtain ⟨C, hC_pos, hC⟩ :=
    castell_filbir_xu_parabolicCesaroKernel_corner_l1_bdd (by linarith) (by linarith) hδ
  exact ⟨C, hC_pos, fun n _ hx ↦
    (integral_abs_parabolicCesaroKernel_le_corner hb hba δ n hx).trans (hC n)⟩

/-- Pointwise-uniform convergence of Cesàro `(C, δ)` means on `parabolicBiangle`. -/
theorem parabolicCesaroMean_tendsto_uniform_forall {a b δ : ℝ} (hb : 0 ≤ b) (hba : b ≤ a)
    (hδ : a + b + 3 / 2 < δ) {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f parabolicBiangle) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ parabolicBiangle,
      |parabolicCesaroMean a b δ n f x - f x| < ε := by
  obtain ⟨C, hC_pos, hC⟩ := parabolicCesaroKernel_l1_bdd hb hba hδ
  exact fun ε hε ↦ exists_cesaro_N_of_l1_bdd δ C (by linarith) (by linarith) (by linarith) hC_pos
    Set.Subset.rfl hC hf hε

/-- Uniform ($C(\Pi)$) convergence of Cesàro `(C, δ)` means on `parabolicBiangle`. -/
theorem parabolicCesaroMean_tendsto_uniform {a b δ : ℝ} (hb : 0 ≤ b) (hba : b ≤ a)
    (hδ : a + b + 3 / 2 < δ) {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f parabolicBiangle) :
    Filter.Tendsto
      (fun n ↦ sSup ((fun x ↦ |parabolicCesaroMean a b δ n f x - f x|) '' parabolicBiangle))
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := parabolicCesaroMean_tendsto_uniform_forall hb hba hδ hf (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  set Tn : Set ℝ := (fun x ↦ |parabolicCesaroMean a b δ n f x - f x|) '' parabolicBiangle
  have hs_nn : 0 ≤ sSup Tn := le_trans (abs_nonneg _) (le_csSup
    ⟨ε / 2, by rintro _ ⟨x, hx, rfl⟩; exact (hN n hn x hx).le⟩
    ⟨parabolicCorner, parabolicCorner_mem_parabolicBiangle, rfl⟩)
  have hs_le : sSup Tn ≤ ε / 2 := csSup_le
    ⟨_, parabolicCorner, parabolicCorner_mem_parabolicBiangle, rfl⟩
    (by rintro _ ⟨x, hx, rfl⟩; exact (hN n hn x hx).le)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hs_nn]; linarith

/-- $L^p(\mu_{a,b})$ norm convergence of Cesàro `(C, δ)` means for `0 ≤ b ≤ a`,
`a + b + 3 / 2 < δ`, and `1 ≤ p < ∞`. -/
theorem parabolicCesaroMean_tendsto_eLpNorm {a b δ : ℝ} (hb : 0 ≤ b) (hba : b ≤ a)
    (hδ : a + b + 3 / 2 < δ) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    {f : ℝ × ℝ → ℝ} (hf : MemLp f p (parabolicMeasure a b)) :
    Filter.Tendsto
      (fun n ↦ eLpNorm (fun x ↦ parabolicCesaroMean a b δ n f x - f x) p (parabolicMeasure a b))
      Filter.atTop (nhds 0) := by
  have ha : -1 < a := by linarith
  have hb' : -1 / 2 < b := by linarith
  have := isProbabilityMeasure_parabolicMeasure ha hb'
  obtain ⟨C, hC_pos, hC⟩ := castell_filbir_xu_parabolicCesaroKernel_corner_l1_bdd ha hb' hδ
  rw [ENNReal.tendsto_nhds_zero]; intro ε hε; set ε₁ : ℝ≥0∞ := min ε 1
  have hε₁_top : ε₁ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right ε 1)
  have hε₁_real : 0 < ε₁.toReal := ENNReal.toReal_pos (lt_min hε zero_lt_one).ne' hε₁_top
  set η_real : ℝ := ε₁.toReal / (3 * (C + 1)); have hη_real : 0 < η_real := by positivity
  set η : ℝ≥0∞ := ENNReal.ofReal η_real
  obtain ⟨g, hg_eLp, hg_mem⟩ := MeasureTheory.MemLp.exists_boundedContinuous_eLpNorm_sub_le
    hp_top hf (ENNReal.ofReal_pos.mpr hη_real).ne'
  obtain ⟨N, hN⟩ := parabolicCesaroMean_tendsto_uniform_forall hb hba hδ
    g.continuous.continuousOn η_real hη_real
  rw [Filter.eventually_atTop]; refine ⟨N, fun n hn ↦ ?_⟩
  have hk_int (h : ℝ × ℝ → ℝ) (hh : Integrable h (parabolicMeasure a b)) (x : ℝ × ℝ) :=
    integrable_mul_of_continuousOn hh (continuousOn_parabolicCesaroKernel_right a b δ n x)
  have hsplit_mean : (fun x ↦ parabolicCesaroMean a b δ n f x - f x) =
      (fun x ↦ parabolicCesaroMean a b δ n (fun y ↦ f y - g y) x) +
        (fun x ↦ (parabolicCesaroMean a b δ n g x - g x) + (g x - f x)) := by
    ext x
    have hsub : parabolicCesaroMean a b δ n f x - parabolicCesaroMean a b δ n g x =
        parabolicCesaroMean a b δ n (fun y ↦ f y - g y) x := by
      rw [parabolicCesaroMean_def, parabolicCesaroMean_def, parabolicCesaroMean_def,
        ← integral_sub (hk_int f (hf.integrable hp) x) (hk_int g (hg_mem.integrable hp) x)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
    dsimp only [Pi.add_apply]; linarith
  have hK_int := integrable_parabolicMeasure_of_continuousOn ha hb'
    (continuousOn_parabolicCesaroKernel_right a b δ n parabolicCorner)
  have hK_l1 : eLpNorm (parabolicCesaroKernel a b δ n parabolicCorner) 1 (parabolicMeasure a b) ≤
      ENNReal.ofReal C := by
    rw [eLpNorm_one_eq_lintegral_eNorm hK_int.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hK_int]
    exact ENNReal.ofReal_le_ofReal (by simpa [Real.norm_eq_abs] using hC n)
  have hterm1 : eLpNorm (parabolicCesaroMean a b δ n (fun y ↦ f y - g y)) p
      (parabolicMeasure a b) ≤ η * ENNReal.ofReal C := by
    rw [eLpNorm_congr_ae ((ae_parabolicMeasure_mem a b).mono fun x hx ↦
      parabolicCesaroMean_eq_conv hb hba δ n _ hx)]
    exact (eLpNorm_parabolicConv_le hb hba (hf.aestronglyMeasurable.sub
      hg_mem.aestronglyMeasurable) hK_int.aestronglyMeasurable hp).trans
      (mul_le_mul' hg_eLp hK_l1)
  have hterm2 :
      eLpNorm (fun x ↦ parabolicCesaroMean a b δ n g x - g x) p (parabolicMeasure a b) ≤ η :=
    (eLpNorm_le_of_ae_bound ((memLp_parabolicCesaroMean ha hb' δ n (hg_mem.integrable hp)
      p).aestronglyMeasurable.sub hg_mem.aestronglyMeasurable) (C := η_real)
      ((ae_parabolicMeasure_mem a b).mono fun x hx ↦ by
        simpa [Real.norm_eq_abs] using (hN n hn x hx).le)).trans (by simp [η])
  have hterm3 : eLpNorm (fun x ↦ (g : ℝ × ℝ → ℝ) x - f x) p (parabolicMeasure a b) ≤ η := by
    rwa [show (fun x ↦ (g : ℝ × ℝ → ℝ) x - f x) = -(f - (g : ℝ × ℝ → ℝ)) by ext x; simp,
      eLpNorm_neg]
  have hstep1 : eLpNorm (fun x ↦ parabolicCesaroMean a b δ n f x - f x) p (parabolicMeasure a b) ≤
      eLpNorm (parabolicCesaroMean a b δ n (fun y ↦ f y - g y)) p (parabolicMeasure a b) +
        eLpNorm (fun x ↦ (parabolicCesaroMean a b δ n g x - g x) + (g x - f x)) p
          (parabolicMeasure a b) := by rw [hsplit_mean]; exact eLpNorm_add_le hp
  calc eLpNorm (fun x ↦ parabolicCesaroMean a b δ n f x - f x) p (parabolicMeasure a b)
      ≤ eLpNorm (parabolicCesaroMean a b δ n (fun y ↦ f y - g y)) p (parabolicMeasure a b) +
          (eLpNorm (fun x ↦ parabolicCesaroMean a b δ n g x - g x) p (parabolicMeasure a b) +
            eLpNorm (fun x ↦ g x - f x) p (parabolicMeasure a b)) :=
        hstep1.trans (add_le_add le_rfl (eLpNorm_add_le hp))
    _ ≤ η * ENNReal.ofReal C + (η + η) := add_le_add hterm1 (add_le_add hterm2 hterm3)
    _ = ENNReal.ofReal (η_real * (C + 2)) := by
        dsimp only [η]
        rw [← ENNReal.ofReal_mul hη_real.le, ← ENNReal.ofReal_add hη_real.le hη_real.le,
          ← ENNReal.ofReal_add (mul_nonneg hη_real.le hC_pos.le) (by linarith)]
        congr 1; ring
    _ ≤ ε₁ := by
        rw [← ENNReal.ofReal_toReal hε₁_top]; refine ENNReal.ofReal_le_ofReal ?_
        dsimp only [η_real]
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < 3 * (C + 1))]
        nlinarith [hε₁_real, hC_pos]
    _ ≤ ε := min_le_left ε 1

/-- Convergence in `Lp ℝ p (parabolicMeasure a b)` of `parabolicCesaroMeanLp` for `0 ≤ b ≤ a`,
`a + b + 3 / 2 < δ`, and `1 ≤ p < ∞`. -/
theorem parabolicCesaroMean_tendsto_lp {a b δ : ℝ} (hb : 0 ≤ b) (hba : b ≤ a)
    (hδ : a + b + 3 / 2 < δ) {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    (f : Lp ℝ p (parabolicMeasure a b)) :
    Filter.Tendsto
      (fun n ↦ parabolicCesaroMeanLp (by linarith) (by linarith) δ n hp.out f)
      Filter.atTop (nhds f) := by
  rw [Metric.tendsto_atTop]
  have hlim := ENNReal.tendsto_toReal ENNReal.zero_ne_top |>.comp
    (parabolicCesaroMean_tendsto_eLpNorm hb hba hδ hp.out hp_top (Lp.memLp f))
  simp only [Function.comp_def, ENNReal.toReal_zero, Metric.tendsto_atTop] at hlim
  intro ε hε; obtain ⟨N, hN⟩ := hlim ε hε; refine ⟨N, fun n hn ↦ ?_⟩
  have hcoe := coeFn_parabolicCesaroMeanLp (by linarith : -1 < a)
    (by linarith : -1 / 2 < b) δ n hp.out f
  have hdist : dist (parabolicCesaroMeanLp (by linarith) (by linarith) δ n hp.out f) f =
      (eLpNorm (fun x ↦ parabolicCesaroMean a b δ n f x - f x) p
        (parabolicMeasure a b)).toReal := by
    rw [MeasureTheory.Lp.dist_def]; congr 1
    exact eLpNorm_congr_ae (hcoe.mono fun x hx ↦ by dsimp only [Pi.sub_apply]; rw [hx])
  simpa [Real.dist_eq, hdist] using hN n hn

end CesaroSummabilityAndPositivity

end ParabolicBiangle
