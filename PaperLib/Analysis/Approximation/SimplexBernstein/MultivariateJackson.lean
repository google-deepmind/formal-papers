module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Holder

import PaperLib.Analysis.Approximation.SimplexBernstein.PeriodicModulus
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.Holder.Localization
import TauCeti.Analysis.Normed.Operator.Holder
import TauCeti.Topology.MetricSpace.Holder

/-!
# Multivariate Jackson Polynomial Approximation for $C^{a, \alpha}$ Functions

Pure-proof under standard Lean axioms of the multivariate Jackson theorem for $C^{a, \alpha}$
functions on compact
subsets of `EuclideanSpace ℝ (Fin D)`, via smooth compactly supported localization, Chebyshev
pullback to `(AddCircle (2 * π))^D`, tensorized even generalized Jackson operators from
`PaperLib.Analysis.Approximation.SimplexBernstein.PeriodicModulus`, and exact
Chebyshev-to-polynomial conversion.

## Main declarations

* `MvPolynomial.exists_poly_approx_of_contDiffOn_holderOnWith`: uniform polynomial approximation
  rate $O(k^{-(a + \alpha)})$ on compact Euclidean sets for $C^a$ functions whose $a$-th Fréchet
  derivative is `HolderOnWith` on an open neighborhood.
* `MvPolynomial.exists_poly_approx_of_contDiffOn_holder`: explicit norm-bound form of the
  multivariate Jackson theorem on compact Euclidean subsets.

## References

* Jessica Taylor, *Dice enterprises and polynomial approximation: uniform query tails*,
  arXiv:2610.38964 (2026) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set
open scoped Finset NNReal Real Topology

namespace MvPolynomial

private instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

private lemma iterDiff_liftPeriodic_eq_diff_iteratedDeriv {T : ℝ} (r : ℕ) (h : ℝ) :
    ∀ {g : ℝ → ℝ} (hper : Function.Periodic g T) (hg : ContDiff ℝ r g) (y : ℝ),
      ∃ ξ : ℝ, AddCircle.iterDiff (r + 1) h
        (AddCircle.liftPeriodic (T := T) (fun s ↦ (g s : ℂ))
          (hper.comp fun z : ℝ ↦ (z : ℂ)) (Complex.continuous_ofReal.comp hg.continuous))
        (y : AddCircle T) =
        (((-h) ^ r * (iteratedDeriv r g ξ - iteratedDeriv r g (ξ + h)) : ℝ) : ℂ) := by
  induction r with
  | zero =>
    intro g hper hg y; refine ⟨y, ?_⟩
    rw [AddCircle.iterDiff_succ, AddCircle.iterDiff_zero, AddCircle.iterDiff_zero,
      ← AddCircle.coe_add, AddCircle.liftPeriodic_coe, AddCircle.liftPeriodic_coe]; simp
  | succ k ih =>
    intro g hper hg y
    set f := AddCircle.liftPeriodic (T := T) (fun s ↦ (g s : ℂ))
      (hper.comp fun z : ℝ ↦ (z : ℂ)) (Complex.continuous_ofReal.comp hg.continuous)
    have hg_diff : Differentiable ℝ g := hg.differentiable (by exact_mod_cast Nat.succ_ne_zero k)
    have hg' : ContDiff ℝ k (deriv g) := (contDiff_succ_iff_deriv.mp hg).2.2
    set f' := AddCircle.liftPeriodic (T := T) (fun s ↦ ((deriv g s : ℝ) : ℂ))
      (hper.deriv.comp fun z : ℝ ↦ (z : ℂ)) (Complex.continuous_ofReal.comp hg'.continuous)
    set φ : ℝ → ℝ := fun u ↦ ∑ i ∈ Finset.range (k + 2),
      (-1 : ℝ) ^ i * ((k + 1).choose i : ℝ) * g (u + (i : ℝ) * h)
    have hf_eq (u : ℝ) : AddCircle.iterDiff (k + 1) h f (u : AddCircle T) = (φ u : ℂ) := by
      dsimp only [φ]; rw [AddCircle.iterDiff_def, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [← AddCircle.coe_add]; dsimp only [f]; rw [AddCircle.liftPeriodic_coe]; push_cast; ring
    have hφ_diff : Differentiable ℝ φ := Differentiable.fun_sum fun _ _ ↦
      (hg_diff.comp (differentiable_id.add (differentiable_const _))).const_mul _
    have hφ_deriv (u : ℝ) :
        ((deriv φ u : ℝ) : ℂ) = AddCircle.iterDiff (k + 1) h f' (u : AddCircle T) := by
      have hd_sum : deriv φ u = ∑ i ∈ Finset.range (k + 2),
          (-1 : ℝ) ^ i * ((k + 1).choose i : ℝ) * deriv g (u + (i : ℝ) * h) := by
        have hhd : HasDerivAt φ (∑ i ∈ Finset.range (k + 2),
            (-1 : ℝ) ^ i * ((k + 1).choose i : ℝ) * deriv g (u + (i : ℝ) * h)) u :=
          HasDerivAt.fun_sum fun i _ ↦ (by
            simpa only [mul_one, Function.comp_def, id_eq] using
              (hg_diff (u + (i : ℝ) * h)).hasDerivAt.comp u ((hasDerivAt_id u).add_const _) :
            HasDerivAt (fun x : ℝ ↦ g (x + (i : ℝ) * h)) _ u).const_mul _
        exact hhd.deriv
      rw [hd_sum, Complex.ofReal_sum, AddCircle.iterDiff_def]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [← AddCircle.coe_add]; dsimp only [f']; rw [AddCircle.liftPeriodic_coe]; push_cast; ring
    rcases eq_or_ne h 0 with rfl | hh_ne
    · exact ⟨y, by rw [AddCircle.iterDiff_zero_step (by omega), neg_zero,
        zero_pow (Nat.succ_ne_zero k), zero_mul, Complex.ofReal_zero]⟩
    · have hmvt : ∃ c : ℝ, φ y - φ (y + h) = (-h) * deriv φ c := by
        rcases lt_or_gt_of_ne hh_ne with hh_neg | hh_pos
        · obtain ⟨c, -, hcd⟩ := exists_deriv_eq_slope φ (by linarith : y + h < y)
            hφ_diff.continuous.continuousOn hφ_diff.differentiableOn
          exact ⟨c, by rw [hcd]; field_simp [hh_ne]; ring⟩
        · obtain ⟨c, -, hcd⟩ := exists_deriv_eq_slope φ (by linarith : y < y + h)
            hφ_diff.continuous.continuousOn hφ_diff.differentiableOn
          exact ⟨c, by rw [hcd]; field_simp [hh_ne]; ring⟩
      obtain ⟨c, hc⟩ := hmvt; obtain ⟨ξ, hξ⟩ := ih hper.deriv hg' c
      refine ⟨ξ, ?_⟩
      rw [AddCircle.iterDiff_succ, ← AddCircle.coe_add, hf_eq y, hf_eq (y + h),
        ← Complex.ofReal_sub, hc, Complex.ofReal_mul, hφ_deriv c, hξ, ← Complex.ofReal_mul,
        ← iteratedDeriv_succ' (n := k), pow_succ']
      congr 1; ring

private lemma smoothModulus_le_of_holderWith_iteratedDeriv {T : ℝ} {a : ℕ} {L α : ℝ≥0}
    {g : ℝ → ℝ} (hper : Function.Periodic g T) (hg : ContDiff ℝ a g)
    (hH : HolderWith L α (iteratedDeriv a g)) {t : ℝ} (ht : 0 ≤ t) :
    AddCircle.smoothModulus (a + 1)
      (AddCircle.liftPeriodic (T := T) (fun s ↦ (g s : ℂ))
        (hper.comp fun z : ℝ ↦ (z : ℂ)) (Complex.continuous_ofReal.comp hg.continuous)) t ≤
      (L : ℝ) * t ^ ((a : ℝ) + (α : ℝ)) := by
  refine AddCircle.smoothModulus_le (a + 1) _ t fun h x hh ↦ ?_
  rw [max_eq_right ht] at hh
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  obtain ⟨ξ, hξ⟩ := iterDiff_liftPeriodic_eq_diff_iteratedDeriv a h hper hg y
  change ‖AddCircle.iterDiff (a + 1) h _ (y : AddCircle T)‖ ≤ _
  rw [hξ, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg]
  have hdist : |iteratedDeriv a g ξ - iteratedDeriv a g (ξ + h)| ≤ (L : ℝ) * |h| ^ (α : ℝ) := by
    simpa [Real.dist_eq] using hH.dist_le ξ (ξ + h)
  refine (mul_le_mul (pow_le_pow_left₀ (abs_nonneg h) hh a)
    (hdist.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg h) hh α.coe_nonneg) L.coe_nonneg))
    (abs_nonneg _) (pow_nonneg ht a)).trans_eq ?_
  rw [← Real.rpow_natCast t a, Real.rpow_add_of_nonneg ht (Nat.cast_nonneg a) α.coe_nonneg]; ring

private lemma totalDegree_aeval_poly_le {σ : Type*} (P : Polynomial ℝ) {q : MvPolynomial σ ℝ}
    (hq : q.totalDegree ≤ 1) : (P.aeval q).totalDegree ≤ P.natDegree := by
  rw [show P.aeval q = ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i • q ^ i by
    conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        map_pow, Polynomial.aeval_X]]
  refine (totalDegree_finsetSum (Finset.range (P.natDegree + 1)) _).trans
    (Finset.sup_le fun i hi ↦ (totalDegree_smul_le _ _).trans ((totalDegree_pow q i).trans
      ((Nat.mul_le_mul_left i hq).trans (by rw [Finset.mem_range] at hi; omega))))

private lemma vars_aeval_poly_subset {σ : Type*} (P : Polynomial ℝ)
    (q : MvPolynomial σ ℝ) : (P.aeval q).vars ⊆ q.vars := by
  classical
  rw [show P.aeval q = ∑ i ∈ Finset.range (P.natDegree + 1), C (P.coeff i) * q ^ i by
    conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]; rfl]
  exact (vars_sum_subset _ _).trans (Finset.biUnion_subset.mpr fun i _ ↦
    (vars_mul _ _).trans (by rw [vars_C, Finset.empty_union]; exact vars_pow q i))

private lemma re_eq_sum_fourierCoeff_chebyshev {N : ℕ} {Q : C(AddCircle (2 * Real.pi), ℂ)}
    (hQ : Q ∈ AddCircle.trigPolySubspace (2 * Real.pi) N) (heven : ∀ u, Q (-u) = Q u) (θ : ℝ) :
    (Q (θ : AddCircle (2 * Real.pi))).re = ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
      (AddCircle.fourierCoeff (T := 2 * Real.pi) Q k).re *
        (Polynomial.Chebyshev.T ℝ k).eval (Real.cos θ) := by
  set b := AddCircle.trigPolyBasis (T := 2 * Real.pi) N
  set c := b.repr ⟨Q, hQ⟩
  have hsum : Q = ∑ k : Finset.Icc (-(N : ℤ)) N, c k • AddCircle.fourier (T :=
      2 * Real.pi) k.val := by
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, AddCircle.coe_trigPolyBasis, b, c]
      using congrArg Subtype.val (b.sum_repr ⟨Q, hQ⟩).symm
  have lhs_eq : (Q (θ : AddCircle (2 * Real.pi))).re = ∑ k : Finset.Icc (-(N : ℤ)) N,
      (AddCircle.fourierCoeff (T := 2 * Real.pi) Q k.val).re *
        (Polynomial.Chebyshev.T ℝ k.val).eval (Real.cos θ) := by
    conv_lhs => rw [show Q (θ : AddCircle (2 * Real.pi)) = ((1 / 2 : ℝ) : ℂ) *
      (Q (θ : AddCircle (2 * Real.pi)) + Q (-(θ : AddCircle (2 * Real.pi)))) by
      rw [heven]; push_cast; ring, ← AddCircle.coe_neg, hsum]
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, ← Finset.sum_add_distrib, Finset.mul_sum, Complex.re_sum,
      Polynomial.Chebyshev.T_real_cos]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hck : AddCircle.fourierCoeff (T := 2 * Real.pi) (⇑Q) k.val = c k :=
      (AddCircle.trigPolyBasis_repr_apply (T := 2 * Real.pi) N ⟨Q, hQ⟩ k).symm
    rw [hck, AddCircle.fourier_coe_apply, AddCircle.fourier_coe_apply]
    set z : ℂ := ((k.val : ℝ) * θ : ℂ)
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) * (θ : ℂ) / (2 * Real.pi : ℝ) =
          z * Complex.I by
        dsimp only [z]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero],
      show 2 * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) * ((-θ : ℝ) : ℂ) / (2 * Real.pi : ℝ) =
          -(z * Complex.I) by
        dsimp only [z]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero],
      show c k * Complex.exp (z * Complex.I) + c k * Complex.exp (-(z * Complex.I)) =
          c k * (2 * Complex.cos z) by rw [Complex.cos]; field_simp,
      show Complex.cos z = (Real.cos ((k.val : ℝ) * θ) : ℂ) by
        rw [Complex.ofReal_cos]; congr 1; dsimp only [z]; push_cast; rfl,
      show (((1 / 2 : ℝ) : ℂ) * (c k * (2 * (Real.cos ((k.val : ℝ) * θ) : ℂ)))) =
          c k * (Real.cos ((k.val : ℝ) * θ) : ℂ) by push_cast; ring,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  exact lhs_eq.trans (Finset.sum_attach (Finset.Icc (-(N : ℤ)) N) fun k ↦
    (AddCircle.fourierCoeff (T :=
        2 * Real.pi) Q k).re * (Polynomial.Chebyshev.T ℝ k).eval (Real.cos θ))

private lemma negSin_iteratedDeriv_bound_and_holder {α : ℝ≥0} (hα1 : α ≤ 1) (i : ℕ) :
    (∀ θ : ℝ, |iteratedDeriv i (fun t ↦ -Real.sin t) θ| ≤ 1) ∧
      HolderWith 3 α (iteratedDeriv i (fun t ↦ -Real.sin t)) := by
  have heq (m : ℕ) :
      iteratedDeriv m (fun t : ℝ ↦ -Real.sin t) = fun t ↦ -iteratedDeriv m Real.sin t :=
    funext fun t ↦ iteratedDeriv_neg m Real.sin t
  have hbd (m : ℕ) (θ : ℝ) : |iteratedDeriv m (fun t ↦ -Real.sin t) θ| ≤ 1 := by
    rw [heq m, abs_neg]; exact Real.abs_iteratedDeriv_sin_le_one m θ
  refine ⟨hbd i, ?_⟩
  have hlip : LipschitzWith 1 (iteratedDeriv i (fun t ↦ -Real.sin t)) :=
    lipschitzWith_of_nnNorm_deriv_le
      (fun t ↦ by rw [heq i]; exact (Real.differentiable_iteratedDeriv_sin i t).neg)
      fun t ↦ by
        rw [← iteratedDeriv_succ, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_one]
        exact hbd (i + 1) t
  have h := (hlip.lipschitzOnWith : LipschitzOnWith 1 _ Set.univ).holderOnWith_of_norm_le (M := 1)
    (fun t _ ↦ by rw [Real.norm_eq_abs, NNReal.coe_one]; exact hbd i t) hα1
  rw [show (1 : ℝ≥0) + 2 * 1 = 3 by norm_num] at h
  exact holderOnWith_univ.mp h

private lemma exists_holderWith_iteratedDeriv_cos_comp {a : ℕ} {α : ℝ≥0} (hα1 : α ≤ 1)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → ℝ} (hG : ContDiff ℝ a G) {M : ℝ≥0}
    (hGb : ∀ j ≤ a, ∀ x, ‖iteratedFDeriv ℝ j G x‖ ≤ M)
    {H : ℝ≥0} (hGH : HolderWith H α (iteratedFDeriv ℝ a G))
    (v : E) {R : ℝ≥0} (hv : ‖v‖ ≤ R) :
    ∃ K : ℝ≥0, ∀ x₀ : E,
      HolderWith K α (iteratedDeriv a (fun θ : ℝ ↦ G (x₀ + Real.cos θ • v))) := by
  have hallH : ∀ j ≤ a, HolderWith (H + 3 * M) α (iteratedFDeriv ℝ j G) := fun j hj ↦ by
    rcases hj.eq_or_lt with rfl | hlt; · exact hGH.mono le_self_add
    have hlow := hG.contDiffOn.holderOnWith_iteratedFDeriv_of_lt isOpen_univ convex_univ hlt hα1
      (fun x _ ↦ hGb j hj x) (fun x _ ↦ hGb (j + 1) (by omega) x)
    rw [show M + 2 * M = 3 * M by ring] at hlow
    exact (holderOnWith_univ.mp hlow).mono le_add_self
  set Φ : ℕ → E → ℝ := fun k x ↦ iteratedFDeriv ℝ k G x (fun _ : Fin k ↦ v)
  have hΦ_bound (k : ℕ) (hk : k ≤ a) (x : E) : |Φ k x| ≤ (M : ℝ) * (R : ℝ) ^ k := by
    dsimp only [Φ]; rw [← Real.norm_eq_abs]
    refine ((iteratedFDeriv ℝ k G x).le_opNorm _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul (hGb k hk x) (pow_le_pow_left₀ (norm_nonneg v) hv k)
      (pow_nonneg (norm_nonneg v) k) M.coe_nonneg
  have hΦ_holder (k : ℕ) (hk : k ≤ a) (x₀ : E) :
      HolderWith ((H + 3 * M) * R ^ k * R ^ (α : ℝ)) α (fun θ : ℝ ↦ Φ k (x₀ + Real.cos θ • v)) := by
    refine holderOnWith_univ.mp (HolderOnWith.of_dist_le fun θ₁ _ θ₂ _ ↦ ?_)
    dsimp only [Φ]; set p₁ : E := x₀ + Real.cos θ₁ • v; set p₂ : E := x₀ + Real.cos θ₂ • v
    rw [Real.dist_eq, show iteratedFDeriv ℝ k G p₁ (fun _ ↦ v) -
      iteratedFDeriv ℝ k G p₂ (fun _ ↦ v) = (iteratedFDeriv ℝ k G p₁ - iteratedFDeriv ℝ k G p₂)
        (fun _ ↦ v) from rfl, ← Real.norm_eq_abs]
    have hop : ‖(iteratedFDeriv ℝ k G p₁ - iteratedFDeriv ℝ k G p₂) (fun _ : Fin k ↦ v)‖ ≤
        ‖iteratedFDeriv ℝ k G p₁ - iteratedFDeriv ℝ k G p₂‖ * (R : ℝ) ^ k := by
      refine ((iteratedFDeriv ℝ k G p₁ - iteratedFDeriv ℝ k G p₂).le_opNorm _).trans ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg v) hv k) (norm_nonneg _)
    have hp_dist : dist p₁ p₂ ≤ (R : ℝ) * dist θ₁ θ₂ := by
      dsimp only [p₁, p₂]; rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul (by simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul θ₁ θ₂)
        hv (norm_nonneg v) dist_nonneg).trans_eq (mul_comm _ _)
    have hH_dist : ‖iteratedFDeriv ℝ k G p₁ - iteratedFDeriv ℝ k G p₂‖ ≤
        ((H + 3 * M : ℝ≥0) : ℝ) * ((R : ℝ) * dist θ₁ θ₂) ^ (α : ℝ) := by
      rw [← dist_eq_norm]; exact ((hallH k hk).dist_le p₁ p₂).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow dist_nonneg hp_dist α.coe_nonneg) (by positivity))
    refine hop.trans ((mul_le_mul_of_nonneg_right hH_dist (pow_nonneg R.coe_nonneg k)).trans_eq ?_)
    rw [Real.mul_rpow R.coe_nonneg dist_nonneg, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_pow,
      NNReal.coe_rpow]; ring
  have hΦ_deriv {k : ℕ} (hk : k < a) (x₀ : E) (θ : ℝ) :
      HasDerivAt (fun t : ℝ ↦ Φ k (x₀ + Real.cos t • v))
        (-Real.sin θ * Φ (k + 1) (x₀ + Real.cos θ • v)) θ := by
    let ev : (E [×k]→L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ E) ℝ (fun _ ↦ v)
    have hpath : HasDerivAt (fun t : ℝ ↦ x₀ + Real.cos t • v) ((-Real.sin θ) • v) θ := by
      simpa using ((Real.hasDerivAt_cos θ).smul_const v).const_add x₀
    refine (ev.hasFDerivAt.comp_hasDerivAt θ ((hG.contDiffAt.differentiableAt_iteratedFDeriv
      (by exact_mod_cast hk)).hasFDerivAt.comp_hasDerivAt θ hpath)).congr_deriv ?_
    rw [map_smul, map_smul, smul_eq_mul]
    exact congrArg (-Real.sin θ * ·) (by
      dsimp only [ev, Φ]
      rw [ContinuousMultilinearMap.apply_apply, iteratedFDeriv_succ_apply_left]; rfl)
  have hind : ∀ n k : ℕ, k + n ≤ a →
      (∀ x₀ : E, ContDiff ℝ n (fun t : ℝ ↦ Φ k (x₀ + Real.cos t • v))) ∧
      ∃ B K : ℝ≥0, ∀ j ≤ n, ∀ x₀ : E,
        (∀ θ : ℝ, |iteratedDeriv j (fun t : ℝ ↦ Φ k (x₀ + Real.cos t • v)) θ| ≤ B) ∧
        HolderWith K α (iteratedDeriv j (fun t : ℝ ↦ Φ k (x₀ + Real.cos t • v))) := by
    intro n; induction n with
    | zero =>
      intro k hk
      refine ⟨fun x₀ ↦ contDiff_zero.mpr ?_, M * R ^ k,
        (H + 3 * M) * R ^ k * R ^ (α : ℝ), fun j hj x₀ ↦ ?_⟩
      · exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ E) ℝ (fun _ ↦ v)).continuous.comp
          ((hG.continuous_iteratedFDeriv (by exact_mod_cast hk)).comp (by fun_prop))
      · obtain rfl : j = 0 := Nat.le_zero.mp hj
        exact ⟨fun θ ↦ by
            rw [iteratedDeriv_zero, NNReal.coe_mul, NNReal.coe_pow]; exact hΦ_bound k hk _,
          by simpa [iteratedDeriv_zero] using hΦ_holder k hk x₀⟩
    | succ m ihm =>
      intro k hk
      obtain ⟨hcd1, B₁, K₁, h1⟩ := ihm (k + 1) (by omega)
      have hka : k < a := by omega
      have hderiv_eq (x₀ : E) : deriv (fun t : ℝ ↦ Φ k (x₀ + Real.cos t • v)) =
          (fun t : ℝ ↦ -Real.sin t) * (fun t : ℝ ↦ Φ (k + 1) (x₀ + Real.cos t • v)) :=
        funext fun θ ↦ (hΦ_deriv hka x₀ θ).deriv
      have hcd : ∀ x₀ : E, ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞)
          (fun t : ℝ ↦ Φ k (x₀ + Real.cos t • v)) := fun x₀ ↦ by
        rw [Nat.cast_add, Nat.cast_one]
        exact contDiff_succ_iff_deriv.mpr ⟨fun θ ↦ (hΦ_deriv hka x₀ θ).differentiableAt,
          by simp, by rw [hderiv_eq x₀]; exact Real.contDiff_sin.neg.mul (hcd1 x₀)⟩
      set B₀ : ℝ≥0 := M * R ^ k
      set K₀ : ℝ≥0 := (H + 3 * M) * R ^ k * R ^ (α : ℝ)
      refine ⟨hcd, max B₀ ((2 : ℝ≥0) ^ m * B₁), max K₀ ((2 : ℝ≥0) ^ m * (K₁ + 3 * B₁)),
        fun j hj x₀ ↦ ?_⟩
      rcases eq_or_ne j 0 with rfl | hj0
      · refine ⟨fun θ ↦ ?_, ?_⟩
        · refine le_trans ?_ (NNReal.coe_le_coe.mpr (le_max_left B₀ _))
          rw [iteratedDeriv_zero]; dsimp only [B₀]; push_cast; exact hΦ_bound k (by omega) _
        · simpa only [iteratedDeriv_zero] using
            (hΦ_holder k (by omega) x₀).mono (le_max_left K₀ _)
      · obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
        have hl : l ≤ m := by omega
        have hleib (θ : ℝ) : iteratedDeriv (l + 1) (fun t : ℝ ↦ Φ k (x₀ + Real.cos t • v)) θ =
            ∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) * iteratedDeriv i (fun t ↦ -Real.sin t) θ *
              iteratedDeriv (l - i) (fun t : ℝ ↦ Φ (k + 1) (x₀ + Real.cos t • v)) θ := by
          rw [iteratedDeriv_succ', hderiv_eq x₀]
          exact iteratedDeriv_mul Real.contDiff_sin.neg.contDiffAt
            ((hcd1 x₀).of_le (by exact_mod_cast hl)).contDiffAt
        refine ⟨fun θ ↦ ?_, ?_⟩
        · rw [hleib θ]
          refine ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum (g := fun i ↦ (l.choose i : ℝ) * (B₁ : ℝ)) fun i _ ↦ ?_)).trans ?_
          · rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
            exact (mul_le_mul (mul_le_mul_of_nonneg_left
              ((negSin_iteratedDeriv_bound_and_holder hα1 i).1 θ) (Nat.cast_nonneg _))
              ((h1 (l - i) (by omega) x₀).1 θ) (abs_nonneg _) (by positivity)).trans_eq (by ring)
          · rw [← Finset.sum_mul, show (∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ)) =
              (2 : ℝ) ^ l by exact_mod_cast Nat.sum_range_choose l]
            exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hl) B₁.coe_nonneg).trans
              (by exact_mod_cast le_max_right B₀ ((2 : ℝ≥0) ^ m * B₁))
        · rw [show iteratedDeriv (l + 1) (fun t : ℝ ↦ Φ k (x₀ + Real.cos t • v)) =
              fun θ ↦ ∑ i ∈ Finset.range (l + 1),
                (l.choose i : ℝ) • ((fun t ↦ iteratedDeriv i (fun s ↦ -Real.sin s) t *
                  iteratedDeriv (l - i) (fun s ↦ Φ (k + 1) (x₀ + Real.cos s • v)) t) θ) from
            funext fun θ ↦ by
              rw [hleib θ]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_assoc]]
          have hterm (i : ℕ) (hi : i ∈ Finset.range (l + 1)) :
              HolderWith ((l.choose i : ℝ≥0) * (K₁ + 3 * B₁)) α
                (fun θ ↦ (l.choose i : ℝ) • (iteratedDeriv i (fun s ↦ -Real.sin s) θ *
                  iteratedDeriv (l - i) (fun s ↦ Φ (k + 1) (x₀ + Real.cos s • v)) θ)) := by
            have hns := negSin_iteratedDeriv_bound_and_holder hα1 i
            have hmul := (ContinuousLinearMap.mul ℝ ℝ).holderWith_comp₂ (Mf := 1) (Mg := B₁)
              hns.2 (h1 (l - i) (by omega) x₀).2
              (fun t ↦ by rw [Real.norm_eq_abs, NNReal.coe_one]; exact hns.1 t)
              (fun t ↦ by rw [Real.norm_eq_abs]; exact (h1 (l - i) (by omega) x₀).1 t)
            have hop : ‖ContinuousLinearMap.mul ℝ ℝ‖₊ ≤ 1 := by
              exact_mod_cast ContinuousLinearMap.opNorm_mul_le (𝕜 := ℝ) (R := ℝ)
            have hmono : HolderWith (K₁ + 3 * B₁) α (fun θ ↦
                iteratedDeriv i (fun s ↦ -Real.sin s) θ *
                  iteratedDeriv (l - i) (fun s ↦ Φ (k + 1) (x₀ + Real.cos s • v)) θ) :=
              hmul.mono ((mul_le_mul_of_nonneg_right hop zero_le).trans_eq (by ring))
            refine (hmono.smul (l.choose i : ℝ)).mono ?_
            rw [mul_comm]; exact le_of_eq (by congr 1; simp)
          refine (HolderWith.sum hterm).mono ?_
          rw [← Finset.sum_mul, show (∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ≥0)) =
              (2 : ℝ≥0) ^ l by exact_mod_cast Nat.sum_range_choose l]
          exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hl) zero_le).trans
            (le_max_right K₀ _)
  obtain ⟨_, K, hKb⟩ := (hind a 0 (by omega)).2
  exact ⟨K, fun x₀ ↦ by
    rw [← show (fun θ : ℝ ↦ Φ 0 (x₀ + Real.cos θ • v)) = fun θ ↦ G (x₀ + Real.cos θ • v) from
      funext fun _ ↦ by simp [Φ]]; exact (hKb a le_rfl x₀).2⟩

private lemma exists_global_contDiff_holderWith_of_isCompact
    {D a : ℕ} {K U V : Set (EuclideanSpace ℝ (Fin D))}
    (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) (hVU : V ⊆ U)
    {α : ℝ≥0} (hα1 : α ≤ 1) {L : ℝ≥0} {g : EuclideanSpace ℝ (Fin D) → ℝ}
    (hg : ContDiffOn ℝ a g U) (hH : HolderOnWith L α (iteratedFDeriv ℝ a g) V) :
    ∃ G : EuclideanSpace ℝ (Fin D) → ℝ,
      ContDiff ℝ a G ∧ HasCompactSupport G ∧ (∀ x ∈ K, G x = g x) ∧
      ∃ M H : ℝ≥0, (∀ j ≤ a, ∀ x, ‖iteratedFDeriv ℝ j G x‖ ≤ M) ∧
        HolderWith H α (iteratedFDeriv ℝ a G) := by
  obtain ⟨χ, hχ_inf, -, hKχ, hχ_cpt, hχV⟩ := hK.exists_contDiff_cutoff hV hKV
  have hgV : ContDiffOn ℝ a g V := hg.mono hVU
  have hcont_gV (j : ℕ) (hj : j ≤ a) : ContinuousOn (iteratedFDeriv ℝ j g) V :=
    (hgV.continuousOn_iteratedFDerivWithin (by exact_mod_cast hj) hV.uniqueDiffOn).congr
      fun _ hy ↦ (iteratedFDerivWithin_of_isOpen j hV hy).symm
  have hloc (j : ℕ) (hj : j ≤ a) : ∃ δ > 0, ∃ H_j M_j : ℝ≥0,
      HolderOnWith H_j α (iteratedFDeriv ℝ j g) (Metric.thickening δ (tsupport χ)) ∧
      ∀ y ∈ Metric.thickening δ (tsupport χ), ‖iteratedFDeriv ℝ j g y‖ ≤ M_j := by
    refine hχ_cpt.exists_holderOnWith_thickening_and_norm_le fun x hx ↦ ?_
    obtain ⟨r, hr_pos, hrV⟩ := Metric.isOpen_iff.mp hV x (hχV hx)
    rcases hj.eq_or_lt with rfl | hlt; · exact ⟨r, hr_pos, L, hH.mono hrV⟩
    have hcb : Metric.closedBall x (r / 2) ⊆ V :=
      (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hrV
    obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall x (r / 2)).exists_bound_of_continuousOn
      ((hcont_gV j hj).mono hcb)
    obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall x (r / 2)).exists_bound_of_continuousOn
      ((hcont_gV (j + 1) (by omega)).mono hcb)
    exact ⟨r / 2, half_pos hr_pos, M₂.toNNReal + 2 * M₁.toNNReal,
      (hgV.mono (Metric.ball_subset_closedBall.trans hcb)).holderOnWith_iteratedFDeriv_of_lt
        Metric.isOpen_ball (convex_ball x (r / 2)) hlt hα1
        (fun y hy ↦ (hM₁ y (Metric.ball_subset_closedBall hy)).trans (Real.le_coe_toNNReal _))
        (fun y hy ↦ (hM₂ y (Metric.ball_subset_closedBall hy)).trans (Real.le_coe_toNNReal _))⟩
  choose δ hδ_pos Hj Mj hHj hMj using fun j : Fin (a + 1) ↦ hloc j.val (Nat.lt_succ_iff.mp j.isLt)
  set δ₀ : ℝ := (Finset.univ.image δ).min' (Finset.image_nonempty.mpr Finset.univ_nonempty)
  have hδ₀_pos : 0 < δ₀ := by
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp
      (Finset.min'_mem (Finset.univ.image δ) (Finset.image_nonempty.mpr Finset.univ_nonempty))
    change 0 < (Finset.univ.image δ).min' _; rw [← hj]; exact hδ_pos j
  set W : Set (EuclideanSpace ℝ (Fin D)) := V ∩ Metric.thickening δ₀ (tsupport χ)
  have hW_open : IsOpen W := hV.inter Metric.isOpen_thickening
  have hχW : tsupport χ ⊆ W := fun x hx ↦ ⟨hχV hx, Metric.self_subset_thickening hδ₀_pos _ hx⟩
  have hW_sub (j : Fin (a + 1)) : W ⊆ Metric.thickening (δ j) (tsupport χ) :=
    Set.inter_subset_right.trans (Metric.thickening_mono
      (Finset.min'_le _ _ (Finset.mem_image_of_mem δ (Finset.mem_univ j))) _)
  set M_g : ℝ≥0 := ∑ j : Fin (a + 1), Mj j; set H_g : ℝ≥0 := ∑ j : Fin (a + 1), Hj j
  have hgb : ∀ j ≤ a, ∀ x ∈ W, ‖iteratedFDeriv ℝ j g x‖ ≤ M_g := fun j hj x hx ↦
    (hMj ⟨j, by omega⟩ x (hW_sub ⟨j, by omega⟩ hx)).trans
      (by exact_mod_cast Finset.single_le_sum (f := Mj) (fun _ _ ↦ zero_le) (Finset.mem_univ _))
  have hgH : ∀ j ≤ a, HolderOnWith H_g α (iteratedFDeriv ℝ j g) W := fun j hj ↦
    ((hHj ⟨j, by omega⟩).mono (hW_sub ⟨j, by omega⟩)).mono_const
      (Finset.single_le_sum (f := Hj) (fun _ _ ↦ zero_le) (Finset.mem_univ _))
  have hχ_j_bd (j : Fin (a + 2)) : ∃ N_j : ℝ≥0, ∀ x, ‖iteratedFDeriv ℝ j.val χ x‖ ≤ N_j := by
    obtain ⟨B, hB⟩ := (hχ_inf.continuous_iteratedFDeriv (by simp)).norm
      |>.bddAbove_range_of_hasCompactSupport (hχ_cpt.iteratedFDeriv (𝕜 := ℝ) j.val).norm
    exact ⟨B.toNNReal, fun x ↦ (hB ⟨x, rfl⟩).trans (Real.le_coe_toNNReal _)⟩
  choose Nj hNj using hχ_j_bd
  set N_χ : ℝ≥0 := ∑ j : Fin (a + 2), Nj j
  have hχb : ∀ j ≤ a + 1, ∀ x, ‖iteratedFDeriv ℝ j χ x‖ ≤ N_χ := fun j hj x ↦
    (hNj ⟨j, by omega⟩ x).trans
      (by exact_mod_cast Finset.single_le_sum (f := Nj) (fun _ _ ↦ zero_le) (Finset.mem_univ _))
  have hχa : ContDiff ℝ a χ := hχ_inf.of_le (by simp)
  have hχH : ∀ j ≤ a, HolderWith (3 * N_χ) α (iteratedFDeriv ℝ j χ) := fun j hj ↦ by
    have hlow := (hχ_inf.of_le (by simp) : ContDiff ℝ (a + 1) χ).contDiffOn
      |>.holderOnWith_iteratedFDeriv_of_lt (k := a + 1) isOpen_univ convex_univ (by omega) hα1
        (fun x _ ↦ hχb j (by omega) x) (fun x _ ↦ hχb (j + 1) (by omega) x)
    convert holderOnWith_univ.mp hlow using 1; ring
  have hgW : ContDiffOn ℝ a g W := hgV.mono Set.inter_subset_left
  refine ⟨fun x ↦ χ x • g x, hgW.contDiff_smul_of_tsupport_subset hW_open hχa.contDiffOn hχW,
    hχ_cpt.smul_right, fun x hx ↦ by simp [show χ x = 1 from interior_subset (hKχ hx)],
    ⟨(2 : ℝ≥0) ^ a * N_χ * M_g, _, fun j hj x ↦ ?_,
      ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip)
        |>.holderWith_iteratedFDeriv_of_tsupport_subset_right hgW hχa hW_open hχW
          hgb (fun i hi ↦ hχb i (by omega)) hgH hχH⟩⟩
  refine (TauCeti.norm_iteratedFDeriv_cutoff_smul_le hgW hχa hW_open hχW hj
    (fun i hi y hy ↦ hgb i hi y (hχW hy)) (fun i hi ↦ hχb i (by omega)) x).trans ?_
  push_cast; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ one_le_two hj) N_χ.coe_nonneg) M_g.coe_nonneg

/-! ### Tensorized Generalized Jackson Operator and Multivariate Polynomial Extraction -/

private def cosLift : C(AddCircle (2 * Real.pi), ℝ) :=
  ⟨Real.cos_periodic.lift, continuous_coinduced_dom.mpr Real.continuous_cos⟩

private lemma cosLift_coe (θ : ℝ) : cosLift (θ : AddCircle (2 * Real.pi)) = Real.cos θ := rfl

private lemma cosLift_neg (u : AddCircle (2 * Real.pi)) : cosLift (-u) = cosLift u := by
  obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk'_surjective _ u
  change cosLift (-(θ : AddCircle (2 * Real.pi))) = cosLift (θ : AddCircle (2 * Real.pi))
  rw [← AddCircle.coe_neg, cosLift_coe, cosLift_coe, Real.cos_neg]

private def sliceMap {D : ℕ} (i : Fin D) (Φ : C(Fin D → AddCircle (2 * Real.pi), ℂ))
    (u : Fin D → AddCircle (2 * Real.pi)) : C(AddCircle (2 * Real.pi), ℂ) :=
  ⟨fun t ↦ Φ (Function.update u i t), Φ.continuous.comp (continuous_const.update i continuous_id)⟩

private lemma sliceMap_update_self {D : ℕ} (i : Fin D) (Φ : C(Fin D → AddCircle (2 * Real.pi), ℂ))
    (u : Fin D → AddCircle (2 * Real.pi)) (t : AddCircle (2 * Real.pi)) :
    sliceMap i Φ (Function.update u i t) = sliceMap i Φ u := by
  ext s; change Φ (Function.update (Function.update u i t) i s) = Φ (Function.update u i s)
  rw [Function.update_idem]

private lemma norm_sum_Icc_choose_mul_le (r : ℕ) {g : ℕ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hg : ∀ j ∈ Finset.Icc 1 r, ‖g j‖ ≤ M) :
    ‖∑ j ∈ Finset.Icc 1 r, ((-1 : ℝ) ^ (j + 1) * (r.choose j : ℝ) : ℂ) * g j‖ ≤
      (2 : ℝ) ^ r * M := by
  refine (norm_sum_le _ _).trans
    ((Finset.sum_le_sum (g := fun j ↦ (r.choose j : ℝ) * M) fun j hj ↦ ?_).trans ?_)
  · rw [norm_mul, show ((-1 : ℝ) ^ (j + 1) * (r.choose j : ℝ) : ℂ) =
      (((-1 : ℝ) ^ (j + 1) * (r.choose j : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg_one_pow, one_mul,
      abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hg j hj) (Nat.cast_nonneg _)
  · refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.range (r + 1))
      (fun j hj ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2))
      (fun _ _ _ ↦ mul_nonneg (Nat.cast_nonneg _) hM)).trans_eq ?_
    rw [← Finset.sum_mul]; congr 1; exact_mod_cast Nat.sum_range_choose r

private def coordJacksonOp {D : ℕ} (m r p : ℕ) (i : Fin D)
    (Φ : C(Fin D → AddCircle (2 * Real.pi), ℂ)) : C(Fin D → AddCircle (2 * Real.pi), ℂ) where
  toFun u := AddCircle.genJacksonOp (T := 2 * Real.pi) m r p (sliceMap i Φ u) (u i)
  continuous_toFun := by
    set Ker : C(AddCircle (2 * Real.pi), ℂ) :=
      ⟨AddCircle.powerFejerKernel (T := 2 * Real.pi) m p,
        AddCircle.continuous_powerFejerKernel m p⟩
    refine (continuous_of_dominated (μ := AddCircle.haarAddCircle)
      (bound := fun _ ↦ ‖Ker‖ * ((2 : ℝ) ^ r * ‖Φ‖))
      (fun u ↦ (by fun_prop : Continuous fun w : AddCircle (2 * Real.pi) ↦
        AddCircle.powerFejerKernel (T := 2 * Real.pi) m p w *
          ∑ j ∈ Finset.Icc 1 r, ((-1 : ℝ) ^ (j + 1) * (r.choose j : ℝ) : ℂ) *
            Φ (Function.update u i (u i + j • w))).aestronglyMeasurable)
      (fun u ↦ Eventually.of_forall fun w ↦ by
        rw [norm_mul]
        exact mul_le_mul (Ker.norm_coe_le_norm w)
          (norm_sum_Icc_choose_mul_le r (norm_nonneg Φ) fun _ _ ↦ Φ.norm_coe_le_norm _)
          (norm_nonneg _) (norm_nonneg Ker))
      (integrable_const _)
      (Eventually.of_forall fun w ↦ continuous_const.mul (continuous_finsetSum _ fun j _ ↦
        continuous_const.mul (Φ.continuous.comp
          (continuous_id.update i ((continuous_apply i).add continuous_const)))))).congr
      fun u ↦ by simp [AddCircle.genJacksonOp_apply, sliceMap]

private lemma coordJacksonOp_apply {D : ℕ} (m r p : ℕ) (i : Fin D)
    (Φ : C(Fin D → AddCircle (2 * Real.pi), ℂ)) (u : Fin D → AddCircle (2 * Real.pi)) :
    coordJacksonOp m r p i Φ u =
      AddCircle.genJacksonOp (T := 2 * Real.pi) m r p (sliceMap i Φ u) (u i) := rfl

private lemma coordJacksonOp_eq_integral {D : ℕ} (m r p : ℕ) (i : Fin D)
    (Φ : C(Fin D → AddCircle (2 * Real.pi), ℂ)) (u : Fin D → AddCircle (2 * Real.pi)) :
    coordJacksonOp m r p i Φ u = ∫ w : AddCircle (2 * Real.pi),
      AddCircle.powerFejerKernel (T := 2 * Real.pi) m p w *
        ∑ j ∈ Finset.Icc 1 r, ((-1 : ℝ) ^ (j + 1) * (r.choose j : ℝ) : ℂ) *
          Φ (Function.update u i (u i + j • w)) ∂AddCircle.haarAddCircle := by
  rw [coordJacksonOp_apply, AddCircle.genJacksonOp_apply]; rfl

private lemma coordJacksonOp_sub {D : ℕ} (m r p : ℕ) (i : Fin D)
    (Φ₁ Φ₂ : C(Fin D → AddCircle (2 * Real.pi), ℂ)) :
    coordJacksonOp m r p i (Φ₁ - Φ₂) = coordJacksonOp m r p i Φ₁ - coordJacksonOp m r p i Φ₂ := by
  ext u; simp only [sub_apply, coordJacksonOp_eq_integral]
  rw [← integral_sub
    ((by fun_prop : Continuous fun w ↦ _).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((by fun_prop : Continuous fun w ↦ _).integrable_of_hasCompactSupport (.of_compactSpace _))]
  refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  dsimp only; rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma norm_coordJacksonOp_le {D m : ℕ} (hm : 1 ≤ m) (r p : ℕ) (i : Fin D)
    (Φ : C(Fin D → AddCircle (2 * Real.pi), ℂ)) :
    ‖coordJacksonOp m r p i Φ‖ ≤ (2 : ℝ) ^ r * ‖Φ‖ := by
  rw [ContinuousMap.norm_le _ (by positivity)]; intro u; rw [coordJacksonOp_apply]
  exact ((AddCircle.genJacksonOp m r p (sliceMap i Φ u)).norm_coe_le_norm (u i)).trans
    ((AddCircle.norm_genJacksonOp_le hm r p (sliceMap i Φ u)).trans
      (mul_le_mul_of_nonneg_left
        ((ContinuousMap.norm_le _ (norm_nonneg Φ)).mpr fun _ ↦ Φ.norm_coe_le_norm _)
        (by positivity)))

private lemma coordJacksonOp_even {D : ℕ} (m r p : ℕ) (i j : Fin D)
    {Φ : C(Fin D → AddCircle (2 * Real.pi), ℂ)}
    (heven : ∀ j u t, Φ (Function.update u j (-t)) = Φ (Function.update u j t))
    (u : Fin D → AddCircle (2 * Real.pi)) (t : AddCircle (2 * Real.pi)) :
    coordJacksonOp m r p i Φ (Function.update u j (-t)) =
      coordJacksonOp m r p i Φ (Function.update u j t) := by
  rcases eq_or_ne j i with rfl | hji
  · rw [coordJacksonOp_apply, coordJacksonOp_apply, sliceMap_update_self, sliceMap_update_self,
      Function.update_self, Function.update_self]
    exact AddCircle.genJacksonOp_even m r p (fun s ↦ heven j u s) t
  · simp only [coordJacksonOp_eq_integral, Function.update_of_ne (Ne.symm hji)]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    dsimp only; congr 1; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    congr 1; rw [Function.update_comm hji, Function.update_comm hji]; exact heven j _ t

private lemma coordJacksonOp_indep {D : ℕ} (m r p : ℕ) (i j : Fin D) (hji : j ≠ i)
    {Φ : C(Fin D → AddCircle (2 * Real.pi), ℂ)}
    (hindep : ∀ u t, Φ (Function.update u j t) = Φ u)
    (u : Fin D → AddCircle (2 * Real.pi)) (t : AddCircle (2 * Real.pi)) :
    coordJacksonOp m r p i Φ (Function.update u j t) = coordJacksonOp m r p i Φ u := by
  simp only [coordJacksonOp_eq_integral, Function.update_of_ne (Ne.symm hji)]
  refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  dsimp only; congr 1; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  congr 1; rw [Function.update_comm hji]; exact hindep _ t

private def coordFourierCoeffRe {D : ℕ} (i : Fin D) (k : ℤ)
    (G_op : C(Fin D → AddCircle (2 * Real.pi), ℂ)) : C(Fin D → AddCircle (2 * Real.pi), ℂ) where
  toFun u := ((AddCircle.fourierCoeff (T :=
      2 * Real.pi) (fun t ↦ G_op (Function.update u i t)) k).re : ℂ)
  continuous_toFun := Complex.continuous_ofReal.comp (Complex.continuous_re.comp <|
    (continuous_of_dominated (μ := AddCircle.haarAddCircle) (bound := fun _ ↦ ‖G_op‖)
      (fun u ↦ (by fun_prop : Continuous fun w : AddCircle (2 * Real.pi) ↦
        AddCircle.fourier (T :=
            2 * Real.pi) (-k) w * G_op (Function.update u i w)).aestronglyMeasurable)
      (fun u ↦ Eventually.of_forall fun w ↦ by
        rw [norm_mul, AddCircle.fourier_apply, Circle.norm_coe, one_mul]; exact
            G_op.norm_coe_le_norm _)
      (integrable_const _)
      (Eventually.of_forall fun w ↦ continuous_const.mul
        (G_op.continuous.comp (continuous_id.update i continuous_const)))).congr
      fun _ ↦ by simp [AddCircle.fourierCoeff])

private lemma chebMv_props {D N₁ : ℕ} {R : ℝ} (hR : 0 < R) (i₀ : Fin D)
    (k : Finset.Icc (-(N₁ : ℤ)) N₁) :
    let q : MvPolynomial (Fin D) ℝ := (Polynomial.Chebyshev.T ℝ k.val).aeval (C R⁻¹ * X i₀)
    q.totalDegree ≤ N₁ ∧ (∀ j ∈ q.vars, j = i₀) ∧ ∀ u : Fin D → AddCircle (2 * Real.pi),
      MvPolynomial.eval (fun i ↦ R * cosLift (u i)) q =
        (Polynomial.Chebyshev.T ℝ k.val).eval (cosLift (u i₀)) := by
  refine ⟨(totalDegree_aeval_poly_le _ ((totalDegree_mul _ _).trans
      (by simp [totalDegree_C, totalDegree_X]))).trans
    (by rw [Polynomial.Chebyshev.natDegree_T]; have := Finset.mem_Icc.mp k.property; omega),
    fun j hj ↦ ?_, fun u ↦ ?_⟩
  · have h2 := vars_mul (C R⁻¹ : MvPolynomial (Fin D) ℝ) (X i₀)
      (vars_aeval_poly_subset (Polynomial.Chebyshev.T ℝ k.val) (C R⁻¹ * X i₀) hj)
    rwa [vars_C, Finset.empty_union, vars_X, Finset.mem_singleton] at h2
  · set P_T : Polynomial ℝ := Polynomial.Chebyshev.T ℝ k.val
    rw [show P_T.aeval (C R⁻¹ * X i₀ : MvPolynomial (Fin D) ℝ) =
        ∑ l ∈ Finset.range (P_T.natDegree + 1), C (P_T.coeff l) * (C R⁻¹ * X i₀) ^ l by
      conv_lhs => rw [P_T.as_sum_range_C_mul_X_pow]
      rw [map_sum]; exact Finset.sum_congr rfl fun l _ ↦ by
        rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]; rfl,
      map_sum, show P_T.eval (cosLift (u i₀)) = ∑ l ∈ Finset.range (P_T.natDegree + 1),
        P_T.coeff l * cosLift (u i₀) ^ l by
        conv_lhs => rw [P_T.as_sum_range_C_mul_X_pow]
        simp [Polynomial.eval_finsetSum]]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [inv_mul_cancel_left₀ hR.ne']

private lemma exists_poly_approx_of_global_contDiff_holder
    {D a : ℕ} {α : ℝ≥0} (hα1 : α ≤ 1) {R : ℝ} (hR : 0 < R)
    {G : EuclideanSpace ℝ (Fin D) → ℝ} (hG : ContDiff ℝ a G) {M H : ℝ≥0}
    (hGb : ∀ j ≤ a, ∀ x, ‖iteratedFDeriv ℝ j G x‖ ≤ M)
    (hGH : HolderWith H α (iteratedFDeriv ℝ a G)) :
    ∃ C > 0, ∀ k : ℕ, 1 ≤ k → ∃ P : MvPolynomial (Fin D) ℝ, P.totalDegree ≤ k ∧
      ∀ x : EuclideanSpace ℝ (Fin D), (∀ i, |x i| ≤ R) →
        |G x - MvPolynomial.eval (fun i ↦ x i) P| ≤ C * (k : ℝ) ^ (-((a : ℝ) + (α : ℝ))) := by
  rcases Nat.eq_zero_or_pos D with rfl | hD_pos
  · refine ⟨1, zero_lt_one, fun k _ ↦ ⟨C (G 0), by simp, fun x _ ↦ ?_⟩⟩
    rw [Subsingleton.elim x 0, eval_C, sub_self, abs_zero]; positivity
  set r : ℕ := a + 1; set p : ℕ := (r + 3) / 2
  have hp_ge : r + 2 ≤ 2 * p := by omega
  have hp_pos : 0 < p := by omega
  choose Ki hKi using fun i : Fin D ↦ exists_holderWith_iteratedDeriv_cos_comp hα1 hG hGb hGH
    (EuclideanSpace.single i R) (R := R.toNNReal)
    (by rw [PiLp.norm_single, Real.norm_of_nonneg hR.le, Real.coe_toNNReal _ hR.le])
  set K_max : ℝ≥0 := ∑ i : Fin D, Ki i
  have hK_le (i : Fin D) : Ki i ≤ K_max :=
    Finset.single_le_sum (f := Ki) (fun _ _ ↦ zero_le) (Finset.mem_univ i)
  set mapR : (Fin D → AddCircle (2 * Real.pi)) → EuclideanSpace ℝ (Fin D) :=
    fun u ↦ (EuclideanSpace.equiv (Fin D) ℝ).symm (fun i ↦ R * cosLift (u i))
  have hmapR_cont : Continuous mapR := (EuclideanSpace.equiv (Fin D) ℝ).symm.continuous.comp
    (continuous_pi fun i ↦ continuous_const.mul (cosLift.continuous.comp (continuous_apply i)))
  set F : C(Fin D → AddCircle (2 * Real.pi), ℂ) :=
    ⟨fun u ↦ (G (mapR u) : ℂ), Complex.continuous_ofReal.comp (hG.continuous.comp hmapR_cont)⟩
  have hF_even (j : Fin D) (u : Fin D → AddCircle (2 * Real.pi)) (t : AddCircle (2 * Real.pi)) :
      F (Function.update u j (-t)) = F (Function.update u j t) := by
    change ((G (mapR (Function.update u j (-t))) : ℝ) : ℂ) = (G (mapR (Function.update u j t)) : ℂ)
    congr 2; ext i
    change R * cosLift (Function.update u j (-t) i) = R * cosLift (Function.update u j t i)
    rcases eq_or_ne i j with rfl | hij
    · simp [cosLift_neg]
    · simp [hij]
  set C₁ : ℝ := (2 : ℝ) ^ r * (1 + 2 * (Real.pi ^ 2 / 4) ^ p) *
    ((K_max : ℝ) * (2 * Real.pi) ^ ((a : ℝ) + (α : ℝ)))
  have hT_err {m : ℕ} (hm : 1 ≤ m) (i : Fin D) :
      ‖F - coordJacksonOp m r p i F‖ ≤ C₁ * (m : ℝ) ^ (-((a : ℝ) + (α : ℝ))) := by
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    rw [ContinuousMap.norm_le _ (by positivity)]; intro u
    set sl := sliceMap i F u
    rw [show (F - coordJacksonOp m r p i F) u = (sl - AddCircle.genJacksonOp m r p sl) (u i) by
      simp only [sub_apply, coordJacksonOp_apply]
      change F u - _ = F (Function.update u i (u i)) - _; rw [Function.update_eq_self]]
    refine ((sl - AddCircle.genJacksonOp m r p sl).norm_coe_le_norm (u i)).trans
      ((AddCircle.norm_sub_genJacksonOp_le hm hp_ge sl).trans ?_)
    set x₀ : EuclideanSpace ℝ (Fin D) :=
      (EuclideanSpace.equiv (Fin D) ℝ).symm (Function.update (fun j ↦ R * cosLift (u j)) i 0)
    set g_sl : ℝ → ℝ := fun θ ↦ G (x₀ + Real.cos θ • EuclideanSpace.single i R)
    have hg_per : Function.Periodic g_sl (2 * Real.pi) := fun θ ↦ by
      dsimp only [g_sl]; rw [Real.cos_add_two_pi]
    have hg_cd : ContDiff ℝ a g_sl :=
      hG.comp (contDiff_const.add (Real.contDiff_cos.smul contDiff_const))
    have hsl_eq : sl = AddCircle.liftPeriodic (T := 2 * Real.pi) (fun s ↦ (g_sl s : ℂ))
        (hg_per.comp fun z : ℝ ↦ (z : ℂ)) (Complex.continuous_ofReal.comp hg_cd.continuous) := by
      ext t; obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk'_surjective _ t
      rw [show (QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 * Real.pi))) θ =
        (θ : AddCircle (2 * Real.pi)) from rfl, AddCircle.liftPeriodic_coe]
      change ((G (mapR (Function.update u i (θ : AddCircle (2 * Real.pi)))) : ℝ) : ℂ) =
        (G (x₀ + Real.cos θ • EuclideanSpace.single i R) : ℂ)
      congr 2; ext j
      change R * cosLift (Function.update u i (θ : AddCircle (2 * Real.pi)) j) =
        Function.update (fun k ↦ R * cosLift (u k)) i 0 j +
          Real.cos θ * (EuclideanSpace.single i R : EuclideanSpace ℝ (Fin D)) j
      rcases eq_or_ne j i with rfl | hij
      · simp [cosLift_coe, EuclideanSpace.single, mul_comm]
      · simp [EuclideanSpace.single, hij]
    have hmod : AddCircle.smoothModulus r sl (2 * Real.pi / (m : ℝ)) ≤
        (K_max : ℝ) * (2 * Real.pi / (m : ℝ)) ^ ((a : ℝ) + (α : ℝ)) := by
      rw [hsl_eq]; exact smoothModulus_le_of_holderWith_iteratedDeriv hg_per hg_cd
        ((hKi i x₀).mono (hK_le i)) (by positivity)
    refine (mul_le_mul_of_nonneg_left hmod (by positivity)).trans_eq ?_
    dsimp only [C₁]
    rw [Real.div_rpow (by positivity) hm_pos.le, Real.rpow_neg hm_pos.le, div_eq_mul_inv]; ring
  have htensor {m : ℕ} (hm : 1 ≤ m) :
      ∃ P : MvPolynomial (Fin D) ℝ, P.totalDegree ≤ D * (p * (m - 1)) ∧
        ∀ u : Fin D → AddCircle (2 * Real.pi),
          |(F u).re - MvPolynomial.eval (fun i ↦ R * cosLift (u i)) P| ≤
            (∑ d ∈ Finset.range D, ((2 : ℝ) ^ r) ^ d) * C₁ * (m : ℝ) ^ (-((a : ℝ) + (α : ℝ))) := by
    set N₁ : ℕ := p * (m - 1)
    have hstage : ∀ d : ℕ, d ≤ D →
        ∃ H_d : C(Fin D → AddCircle (2 * Real.pi), ℂ),
          ‖F - H_d‖ ≤
            (∑ l ∈ Finset.range d, ((2 : ℝ) ^ r) ^ l) * C₁ * (m : ℝ) ^ (-((a : ℝ) + (α : ℝ))) ∧
          ∃ (ι : Type) (_ : Fintype ι) (Ps : ι → MvPolynomial (Fin D) ℝ)
            (Φs : ι → C(Fin D → AddCircle (2 * Real.pi), ℂ)),
            (∀ q, (Ps q).totalDegree ≤ d * N₁) ∧ (∀ q, ∀ j ∈ (Ps q).vars, j.val < d) ∧
            (∀ q u, (Φs q u).im = 0) ∧
            (∀ q (j : Fin D) u t, Φs q (Function.update u j (-t)) = Φs q (Function.update u j t)) ∧
            (∀ q (j : Fin D), j.val < d → ∀ u t, Φs q (Function.update u j t) = Φs q u) ∧
            (∀ u, H_d u = ∑ q : ι,
              ((MvPolynomial.eval (fun i ↦ R * cosLift (u i)) (Ps q) : ℝ) : ℂ) * Φs q u) := by
      intro d; induction d with
      | zero =>
        exact fun _ ↦ ⟨F, by simp, PUnit, inferInstance, fun _ ↦ 1, fun _ ↦ F,
          fun _ ↦ by simp, fun _ _ hj ↦ by simp at hj, fun _ _ ↦ Complex.ofReal_im _,
          fun _ ↦ hF_even, fun _ _ hj ↦ by omega, fun _ ↦ by simp⟩
      | succ d ih =>
        intro hd
        obtain ⟨H_d, hH_err, ι, hfin, Ps, Φs, hdeg, hvars, hreal, heven, hindep, hexp⟩ :=
          ih (by omega)
        let i₀ : Fin D := ⟨d, hd⟩
        refine ⟨coordJacksonOp m r p i₀ H_d, ?_, ?_⟩
        · rw [show F - coordJacksonOp m r p i₀ H_d =
            (F - coordJacksonOp m r p i₀ F) + coordJacksonOp m r p i₀ (F - H_d) by
            rw [coordJacksonOp_sub]; abel]
          refine (norm_add_le _ _).trans ((add_le_add (hT_err hm i₀)
            ((norm_coordJacksonOp_le hm r p i₀ _).trans
              (mul_le_mul_of_nonneg_left hH_err (by positivity)))).trans_eq ?_)
          rw [show (∑ l ∈ Finset.range (d + 1), ((2 : ℝ) ^ r) ^ l) =
              1 + (2 : ℝ) ^ r * ∑ l ∈ Finset.range d, ((2 : ℝ) ^ r) ^ l by
            rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum, add_comm]
            congr 1; exact Finset.sum_congr rfl fun l _ ↦ pow_succ' ((2 : ℝ) ^ r) l]; ring
        · let K_idx := Finset.Icc (-(N₁ : ℤ)) N₁
          let chebMv (k : K_idx) : MvPolynomial (Fin D) ℝ :=
            (Polynomial.Chebyshev.T ℝ k.val).aeval (C R⁻¹ * X i₀)
          let Ps' (pk : ι × K_idx) : MvPolynomial (Fin D) ℝ := Ps pk.1 * chebMv pk.2
          let Φs' (pk : ι × K_idx) : C(Fin D → AddCircle (2 * Real.pi), ℂ) :=
            coordFourierCoeffRe i₀ pk.2.val (coordJacksonOp m r p i₀ (Φs pk.1))
          refine ⟨ι × K_idx, inferInstance, Ps', Φs', fun pk ↦ ?_, fun pk j hj ↦ ?_,
            fun _ _ ↦ by dsimp only [Φs', coordFourierCoeffRe]; exact Complex.ofReal_im _,
            fun pk j u t ↦ ?_, fun pk j hj u t ↦ ?_, fun u ↦ ?_⟩
          · exact (totalDegree_mul _ _).trans ((Nat.add_le_add (hdeg pk.1)
              (chebMv_props hR i₀ pk.2).1).trans (by rw [Nat.succ_mul]))
          · rcases Finset.mem_union.mp (vars_mul _ _ hj) with h1 | h2
            · exact Nat.lt_succ_of_lt (hvars pk.1 j h1)
            · rw [(chebMv_props hR i₀ pk.2).2.1 j h2]; simp [i₀]
          · dsimp only [Φs', coordFourierCoeffRe, ContinuousMap.coe_mk]; congr 2
            rcases eq_or_ne j i₀ with rfl | hji
            · simp only [Function.update_idem]
            · simp only [AddCircle.fourierCoeff]
              refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
              dsimp only; congr 1; rw [Function.update_comm hji, Function.update_comm hji]
              exact coordJacksonOp_even m r p i₀ j (heven pk.1) _ t
          · dsimp only [Φs', coordFourierCoeffRe, ContinuousMap.coe_mk]; congr 2
            rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with hjd | hjd
            · subst i₀; obtain rfl : j = ⟨d, hd⟩ := Fin.ext hjd; simp only [Function.update_idem]
            · have hji : j ≠ i₀ := fun h ↦ by subst h; simp [i₀] at hjd
              simp only [AddCircle.fourierCoeff]
              refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
              dsimp only; congr 1; rw [Function.update_comm hji]
              exact coordJacksonOp_indep m r p i₀ j hji (hindep pk.1 j hjd) _ t
          · have hP_const (q : ι) (t : AddCircle (2 * Real.pi)) :
                MvPolynomial.eval (fun i ↦ R * cosLift ((Function.update u i₀ t) i)) (Ps q) =
                  MvPolynomial.eval (fun i ↦ R * cosLift (u i)) (Ps q) :=
              eval₂Hom_congr' rfl (fun j hj _ ↦ by
                rw [Function.update_of_ne (fun h ↦ by subst h; exact (lt_irrefl d) (hvars q _ hj))])
                rfl
            have hT_lin : coordJacksonOp m r p i₀ H_d u = ∑ q : ι,
                ((MvPolynomial.eval (fun i ↦ R * cosLift (u i)) (Ps q) : ℝ) : ℂ) *
                  coordJacksonOp m r p i₀ (Φs q) u := by
              simp only [coordJacksonOp_eq_integral, hexp]
              have hswap (w : AddCircle (2 * Real.pi)) :
                  AddCircle.powerFejerKernel (T := 2 * Real.pi) m p w * ∑ j ∈ Finset.Icc 1 r,
                      ((-1 : ℝ) ^ (j + 1) * (r.choose j : ℝ) : ℂ) * ∑ q : ι,
                        ((MvPolynomial.eval (fun i ↦
                          R * cosLift ((Function.update u i₀ (u i₀ + j • w)) i)) (Ps q) : ℝ) : ℂ) *
                          Φs q (Function.update u i₀ (u i₀ + j • w)) =
                    ∑ q : ι, ((MvPolynomial.eval (fun i ↦ R * cosLift (u i)) (Ps q) : ℝ) : ℂ) *
                      (AddCircle.powerFejerKernel (T := 2 * Real.pi) m p w * ∑ j ∈ Finset.Icc 1 r,
                        ((-1 : ℝ) ^ (j + 1) * (r.choose j : ℝ) : ℂ) *
                          Φs q (Function.update u i₀ (u i₀ + j • w))) := by
                simp_rw [hP_const, Finset.mul_sum]; rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
              simp_rw [hswap]; rw [integral_finsetSum _ fun _ _ ↦
                (by fun_prop : Continuous fun w ↦ _).integrable_of_hasCompactSupport
                  (.of_compactSpace _)]
              exact Finset.sum_congr rfl fun _ _ ↦ integral_const_mul _ _
            rw [hT_lin, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            set sl_q := sliceMap i₀ (Φs q) u
            set Q_sl := AddCircle.genJacksonOp (T := 2 * Real.pi) m r p sl_q
            have hQ_eq (t : AddCircle (2 * Real.pi)) :
                Q_sl t = coordJacksonOp m r p i₀ (Φs q) (Function.update u i₀ t) := by
              rw [coordJacksonOp_apply, sliceMap_update_self, Function.update_self]
            obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk'_surjective _ (u i₀)
            have hθ' : (θ : AddCircle (2 * Real.pi)) = u i₀ := hθ
            have hQ_re : (Q_sl (u i₀)).re = ∑ k : K_idx,
                (AddCircle.fourierCoeff (T := 2 * Real.pi)
                  (fun t ↦ coordJacksonOp m r p i₀ (Φs q) (Function.update u i₀ t)) k.val).re *
                MvPolynomial.eval (fun i ↦ R * cosLift (u i)) (chebMv k) := by
              rw [← hθ', re_eq_sum_fourierCoeff_chebyshev
                (AddCircle.genJacksonOp_mem_trigPolySubspace hm r p sl_q)
                (fun s ↦ AddCircle.genJacksonOp_even m r p (fun s' ↦ heven q i₀ u s') s) θ,
                ← Finset.sum_attach]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [(chebMv_props hR i₀ k).2.2 u, ← hθ', cosLift_coe,
                show AddCircle.fourierCoeff (T :=
                    2 * Real.pi) (⇑Q_sl) k.val = _ by rw [funext hQ_eq]]
            have hQ_val : coordJacksonOp m r p i₀ (Φs q) u = ∑ k : K_idx,
                ((MvPolynomial.eval (fun i ↦ R * cosLift (u i)) (chebMv k) : ℝ) : ℂ) *
                  Φs' (q, k) u := by
              rw [show coordJacksonOp m r p i₀ (Φs q) u =
                  ((coordJacksonOp m r p i₀ (Φs q) u).re : ℂ) from Complex.ext rfl
                    (by rw [coordJacksonOp_apply,
                      AddCircle.genJacksonOp_im_eq_zero m r p (fun _ ↦ hreal q _) (u i₀),
                      Complex.ofReal_im]),
                show (coordJacksonOp m r p i₀ (Φs q) u).re = (Q_sl (u i₀)).re by
                  rw [hQ_eq, Function.update_eq_self],
                hQ_re, Complex.ofReal_sum]
              exact Finset.sum_congr rfl fun k _ ↦ by
                dsimp only [Φs', coordFourierCoeffRe, ContinuousMap.coe_mk]; push_cast; ring
            rw [hQ_val, Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by
              dsimp only [Ps']; rw [map_mul, Complex.ofReal_mul]; ring
    obtain ⟨H_D, hH_err, ι, hfin, Ps, Φs, hdeg, -, -, -, hindep, hexp⟩ := hstage D le_rfl
    have hconst (q : ι) (u : Fin D → AddCircle (2 * Real.pi)) : Φs q u = Φs q 0 := by
      have hupd (n : ℕ) (hn : n ≤ D) :
          Φs q (fun i : Fin D ↦ if i.val < n then (0 : AddCircle (2 * Real.pi)) else u i) =
            Φs q u := by
        induction n with
        | zero => simp
        | succ k ih =>
          rw [show (fun i : Fin D ↦ if i.val < k + 1 then (0 : AddCircle (2 * Real.pi)) else u i) =
              Function.update (fun i : Fin D ↦ if i.val < k then 0 else u i) ⟨k, hn⟩ 0 by
            ext i; rcases eq_or_ne i ⟨k, hn⟩ with rfl | hik; · simp
            rw [Function.update_of_ne hik]
            have hne : i.val ≠ k := fun h ↦ hik (Fin.ext h)
            by_cases hlt : i.val < k <;> simp [hlt, show (i.val < k + 1) ↔ i.val < k by omega],
            hindep q ⟨k, hn⟩ hn, ih (by omega)]
      simpa only [Fin.is_lt, ↓reduceIte, Pi.zero_def] using (hupd D le_rfl).symm
    refine ⟨∑ q : ι, (Φs q 0).re • Ps q,
      (totalDegree_finsetSum Finset.univ _).trans
        (Finset.sup_le fun q _ ↦ (totalDegree_smul_le _ _).trans (hdeg q)), fun u ↦ ?_⟩
    rw [← show (H_D u).re = MvPolynomial.eval (fun i ↦ R * cosLift (u i))
        (∑ q : ι, (Φs q 0).re • Ps q) by
      rw [hexp u, Complex.re_sum, map_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [hconst q u, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        smul_eq_C_mul, map_mul, eval_C, mul_comm], ← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (((F - H_D).norm_coe_le_norm u).trans hH_err)
  set C_sum : ℝ := (∑ d ∈ Finset.range D, ((2 : ℝ) ^ r) ^ d) * C₁ + 1
  have hC_sum_pos : 0 < C_sum := by positivity
  refine ⟨C_sum * ((D * p : ℕ) : ℝ) ^ ((a : ℝ) + (α : ℝ)), by positivity, fun k hk ↦ ?_⟩
  set m : ℕ := k / (D * p) + 1; have hm : 1 ≤ m := Nat.le_add_left 1 _
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hDp_pos : 0 < D * p := Nat.mul_pos hD_pos hp_pos
  obtain ⟨P, hP_deg, hP_err⟩ := htensor hm
  refine ⟨P, hP_deg.trans (by rw [show m - 1 = k / (D * p) by omega, ← mul_assoc]
                              exact Nat.mul_div_le k (D * p)), fun x hx ↦ ?_⟩
  set u : Fin D → AddCircle (2 * Real.pi) :=
    fun i ↦ (Real.arccos (x i / R) : AddCircle (2 * Real.pi))
  have hcos_u (i : Fin D) : R * cosLift (u i) = x i := by
    have hbd : -1 ≤ x i / R ∧ x i / R ≤ 1 := abs_le.mp <| by
      rw [abs_div, abs_of_pos hR]; exact (div_le_one hR).mpr (hx i)
    dsimp only [u]; rw [cosLift_coe, Real.cos_arccos hbd.1 hbd.2, mul_div_cancel₀ _ hR.ne']
  rw [← show (F u).re = G x by
      change ((G (mapR u) : ℝ) : ℂ).re = G x
      rw [Complex.ofReal_re]; congr 1; ext i; exact hcos_u i,
    ← show MvPolynomial.eval (fun i ↦ R * cosLift (u i)) P = MvPolynomial.eval (fun i ↦ x i) P by
      simp_rw [hcos_u]]
  refine (hP_err u).trans ?_
  have hDp_pos' : (0 : ℝ) < (D * p : ℕ) := by exact_mod_cast hDp_pos
  have hpow : (m : ℝ) ^ (-((a : ℝ) + (α : ℝ))) ≤
      ((D * p : ℕ) : ℝ) ^ ((a : ℝ) + (α : ℝ)) * (k : ℝ) ^ (-((a : ℝ) + (α : ℝ))) := by
    rw [Real.rpow_neg hm_pos.le, Real.rpow_neg hk_pos.le, ← Real.inv_rpow hm_pos.le,
      ← Real.inv_rpow hk_pos.le, ← Real.mul_rpow hDp_pos'.le (inv_nonneg.mpr hk_pos.le)]
    refine Real.rpow_le_rpow (inv_nonneg.mpr hm_pos.le) ?_ (by positivity)
    rw [inv_le_iff_one_le_mul₀ hm_pos, show ((D * p : ℕ) : ℝ) * (k : ℝ)⁻¹ * (m : ℝ) =
      (((D * p : ℕ) : ℝ) * (m : ℝ)) / (k : ℝ) by ring, one_le_div hk_pos]
    exact_mod_cast (Nat.lt_mul_div_succ k hDp_pos).le
  exact (mul_le_mul_of_nonneg_right (by dsimp only [C_sum]; linarith) (by positivity)).trans
    ((mul_le_mul_of_nonneg_left hpow hC_sum_pos.le).trans_eq (by ring))

/-- **Multivariate Jackson Theorem for $C^{a, \alpha}$ functions on compact Euclidean subsets**
(with `HolderOnWith` regularity): for any compact `K ⊆ U` (open), `a : ℕ`, `0 < α ≤ 1`, and
`g : EuclideanSpace ℝ (Fin D) → ℝ` with `ContDiffOn ℝ a g U` whose `a`-th Fréchet derivative is
`α`-Hölder on an open set `V` with `K ⊆ V ⊆ U`, there exists `C > 0` such that for every `k ≥ 1`
there is `P : MvPolynomial (Fin D) ℝ` of total degree `≤ k` satisfying
`|g x - P(x)| ≤ C * k ^ (-(a + α))` uniformly on `K`. -/
theorem exists_poly_approx_of_contDiffOn_holderOnWith {D a : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) {K U : Set (EuclideanSpace ℝ (Fin D))}
    (hK : IsCompact K) {g : EuclideanSpace ℝ (Fin D) → ℝ} (hg : ContDiffOn ℝ a g U)
    (hholder : ∃ V, IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧
      ∃ L : ℝ≥0, HolderOnWith L ⟨α, hα0.le⟩ (iteratedFDeriv ℝ a g) V) :
    ∃ C > 0, ∀ k : ℕ, 1 ≤ k → ∃ P : MvPolynomial (Fin D) ℝ, P.totalDegree ≤ k ∧
      ∀ x ∈ K, |g x - MvPolynomial.eval (fun i ↦ x i) P| ≤ C * (k : ℝ) ^ (-((a : ℝ) + α)) := by
  obtain ⟨V, hV, hKV, hVU, L, hL⟩ := hholder
  obtain ⟨G, hG, -, hGK, M, H, hGb, hGH⟩ :=
    exists_global_contDiff_holderWith_of_isCompact hK hV hKV hVU (by exact_mod_cast hα1) hg hL
  obtain ⟨B, hB⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin D))
  obtain ⟨C, hC_pos, hC⟩ := exists_poly_approx_of_global_contDiff_holder (α := ⟨α, hα0.le⟩)
    (by exact_mod_cast hα1) (lt_of_lt_of_le zero_lt_one (le_max_right B 1)) hG hGb hGH
  refine ⟨C, hC_pos, fun k hk ↦ ?_⟩
  obtain ⟨P, hP_deg, hP_err⟩ := hC k hk
  refine ⟨P, hP_deg, fun x hxK ↦ ?_⟩
  rw [← hGK x hxK]
  exact hP_err x fun i ↦
    ((by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i : |x i| ≤ ‖x‖)).trans
      ((mem_closedBall_zero_iff.mp (hB hxK)).trans (le_max_left B 1))

/-- **Multivariate Jackson Theorem for $C^{a, \alpha}$ functions on compact Euclidean subsets**:
for compact `K ⊆ U`, `a : ℕ`, `0 < α ≤ 1`, and `g : EuclideanSpace ℝ (Fin D) → ℝ` with
`ContDiffOn ℝ a g U` whose `a`-th Fréchet derivative satisfies an `α`-Hölder norm bound on an open
set `V` with `K ⊆ V ⊆ U`, there exists `C > 0` such that for every `k ≥ 1` there is
`P : MvPolynomial (Fin D) ℝ` of total degree `≤ k` with
`|g x - P(x)| ≤ C * k ^ (-(a + α))` uniformly on `K`. -/
theorem exists_poly_approx_of_contDiffOn_holder {D a : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) {K U : Set (EuclideanSpace ℝ (Fin D))}
    (hK : IsCompact K) {g : EuclideanSpace ℝ (Fin D) → ℝ} (hg : ContDiffOn ℝ a g U)
    (hholder : ∃ V, IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧ ∃ L ≥ 0, ∀ x ∈ V, ∀ y ∈ V,
      ‖iteratedFDeriv ℝ a g x - iteratedFDeriv ℝ a g y‖ ≤ L * ‖x - y‖ ^ α) :
    ∃ C > 0, ∀ k : ℕ, 1 ≤ k → ∃ P : MvPolynomial (Fin D) ℝ, P.totalDegree ≤ k ∧
      ∀ x ∈ K, |g x - MvPolynomial.eval (fun i ↦ x i) P| ≤ C * (k : ℝ) ^ (-((a : ℝ) + α)) := by
  obtain ⟨V, hV, hKV, hVU, L, hL0, hL⟩ := hholder
  refine exists_poly_approx_of_contDiffOn_holderOnWith hα0 hα1 hK hg
    ⟨V, hV, hKV, hVU, L.toNNReal, HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L hL0]; exact hL x hx y hy

end MvPolynomial
