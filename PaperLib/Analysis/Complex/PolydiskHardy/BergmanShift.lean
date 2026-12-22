/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.BergmanProjection
public import PaperLib.Analysis.Complex.DiskSpace.BlochDuality
public import PaperLib.Analysis.Complex.DiskSpace.DirichletIso

/-!
# The Bergman Shift, Submodule Wandering Spaces, and Lacunary Infinite-Index Chains

Building on the Hilbert-space structure and monomial orthonormal basis
`Complex.DiskBergmanSpace.orthonormalBasis` ($\epsilon_n(z) = \sqrt{n + 1}\,z^n$) of
`Complex.DiskBergmanSpace 2` ($A^2(\mathbb{D})$), this module develops the radial-derivative inner
product on `Complex.DiskDirichletSpace 2`, defines the Bergman shift operator
$M_z : A^2(\mathbb{D}) \to A^2(\mathbb{D})$, proves its Hilbert-basis action, norm $1$, and sharp
lower bound $\|M_z f\|_{A^2} \ge 2^{-1/2} \|f\|_{A^2}$, develops Hilbert-space invariant-submodule
wandering spaces $\mathcal{W}_T(\mathcal{M}) = \mathcal{M} \cap (T\mathcal{M})^\perp$, orthogonal
splittings, generated invariant subspaces, and strict intermediate invariant subspaces across
finite-to-infinite jumps in wandering dimension for bounded-below operators, and constructs an
infinite-index strictly decreasing chain of closed $M_z$-invariant subspaces of $A^2(\mathbb{D})$
via super-lacunary Taylor series.

## Main declarations

* `Complex.DiskBergmanSpace.hasSum_taylorCoeffCLM_norm_sq`,
  `Complex.DiskDirichletSpace.radialDerivInner`,
  `Complex.DiskDirichletSpace.radialDerivInner_eq_integral`,
  `Complex.DiskDirichletSpace.hasSum_radialDerivInner`:
  Parseval `HasSum` on $A^2(\mathbb{D})$ and radial-derivative inner product on $D^2(\mathbb{D})$.
* `Complex.DiskBergmanSpace.shift`, `Complex.DiskBergmanSpace.shift_monomial`,
  `Complex.DiskBergmanSpace.shift_orthonormalBasis`,
  `Complex.DiskBergmanSpace.shift_pow_orthonormalBasis`,
  `Complex.DiskBergmanSpace.orthonormalBasis_repr_shift_pow`,
  `Complex.DiskBergmanSpace.norm_shift_apply_le`,
  `Complex.DiskBergmanSpace.one_div_sqrt_two_mul_norm_le_norm_shift`,
  `Complex.DiskBergmanSpace.norm_shift_eq_one`:
  the Bergman shift $M_z$, its action on monomials and `orthonormalBasis`, norm $1$, and lower
  bound.
* `ContinuousLinearMap.wanderingSubmodule`, `ContinuousLinearMap.isClosed_wanderingSubmodule`,
  `ContinuousLinearMap.isClosed_map_of_boundedBelow`,
  `ContinuousLinearMap.wanderingSubmodule_sup_map_eq`,
  `ContinuousLinearMap.generatedInvariantSubspace`,
  `ContinuousLinearMap.wanderingSubmodule_generatedInvariantSubspace_eq`,
  `ContinuousLinearMap.exists_strict_intermediate_invariant_of_wandering`,
  `Complex.DiskBergmanSpace.exists_infinite_wandering_chain`:
  Hilbert-space submodule wandering spaces, generated invariant subspaces, strict intermediate
  invariant subspaces, and the lacunary infinite-index chain for $M_z$.

## References

* Shunhua Sun, Anjian Xu, *Characterizations of functions in wandering subspaces of the Bergman
  Shift via the Hardy space of the Bidisc*, arXiv:2209.08981 (2022) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace Real ComplexConjugate

namespace Complex

namespace DiskBergmanSpace

/-! ### Parseval `HasSum` Formula on `DiskBergmanSpace 2` -/

/-- Parseval's identity in `DiskBergmanSpace 2`:
$\sum_{n=0}^\infty \frac{|c_n(f)|^2}{n + 1} = \|f\|_{A^2(\mathbb{D})}^2$. -/
theorem hasSum_taylorCoeffCLM_norm_sq (f : DiskBergmanSpace 2) :
    HasSum (fun n : ℕ ↦ ‖taylorCoeffCLM 2 n f‖ ^ 2 / ((n : ℝ) + 1)) (‖f‖ ^ 2) := by
  have hlp := lp.hasSum_norm (by simp : 0 < (2 : ℝ≥0∞).toReal) (orthonormalBasis.repr f)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] at hlp
  refine hlp.congr_fun fun n ↦ ?_
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  symm
  change ‖orthonormalBasis.repr f n‖ ^ 2 = ‖taylorCoeffCLM 2 n f‖ ^ 2 / ((n : ℝ) + 1)
  rw [orthonormalBasis_repr_apply, norm_mul, norm_inv,
    Complex.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt hpos.le,
    div_eq_inv_mul]

end DiskBergmanSpace

namespace DiskDirichletSpace

/-! ### Radial-Derivative Inner Product on `DiskDirichletSpace 2` -/

/-- Radial-derivative inner product on `DiskDirichletSpace 2`, pulled back from
`DiskBergmanSpace 2` along the isomorphism `bergmanIso 2` ($f \mapsto (z f(z))'$). -/
@[expose] def radialDerivInner (f g : DiskDirichletSpace 2) : ℂ :=
  ⟪bergmanIso 2 f, bergmanIso 2 g⟫_ℂ

/-- Definitional expansion of `DiskDirichletSpace.radialDerivInner`. -/
theorem radialDerivInner_def (f g : DiskDirichletSpace 2) :
    radialDerivInner f g = ⟪bergmanIso 2 f, bergmanIso 2 g⟫_ℂ :=
  rfl

/-- Area-integral formula for `radialDerivInner`:
`∫ w, star (deriv (fun z ↦ z * f z) w) * deriv (fun z ↦ z * g z) w ∂diskAreaMeasure`. -/
theorem radialDerivInner_eq_integral (f g : DiskDirichletSpace 2) :
    radialDerivInner f g =
      ∫ w, star (deriv (fun z ↦ z * f z) w) * deriv (fun z ↦ z * g z) w ∂diskAreaMeasure := by
  rw [radialDerivInner_def, DiskBergmanSpace.inner_eq_integral]
  refine integral_congr_ae (ae_mem_ball_diskAreaMeasure.mono fun w hw ↦ ?_)
  dsimp only
  rw [bergmanIso_apply_eq_deriv_mul f hw, bergmanIso_apply_eq_deriv_mul g hw]

private lemma taylorCoeffCLM_monomial_dirichlet (n k : ℕ) :
    taylorCoeffCLM 2 n (monomial 2 k) = if n = k then 1 else 0 := by
  have heq : (monomial 2 k : ℂ → ℂ) =ᶠ[𝓝 0] (fun z : ℂ ↦ z ^ k) :=
    Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
      fun _ hz ↦ monomial_apply_of_mem 2 k hz
  rw [taylorCoeffCLM_apply, heq.iteratedDeriv_eq n, iteratedDeriv_pow]
  by_cases hnk : n = k
  · subst hnk
    simp only [↓reduceIte, Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  · simp only [hnk, ↓reduceIte]
    rcases lt_or_gt_of_ne hnk with hlt | hgt
    · simp [zero_pow (by omega : k - n ≠ 0)]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hgt]; simp

private lemma taylorCoeffCLM_bergmanIso_two (k : ℕ) (f : DiskDirichletSpace 2) :
    DiskBergmanSpace.taylorCoeffCLM 2 k (bergmanIso 2 f) =
      ((k : ℂ) + 1) * taylorCoeffCLM 2 k f := by
  let L : DiskDirichletSpace 2 →L[ℂ] ℂ :=
    (DiskBergmanSpace.taylorCoeffCLM 2 k).comp (bergmanIso 2).toContinuousLinearMap -
      ((k : ℂ) + 1) • taylorCoeffCLM 2 k
  have hsub : Submodule.span ℂ (Set.range (monomial 2)) ≤ LinearMap.ker L.toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨m, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, L,
      _root_.sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, bergmanIso_monomial, map_smul, smul_eq_mul,
      _root_.smul_apply, DiskBergmanSpace.taylorCoeffCLM_monomial,
      taylorCoeffCLM_monomial_dirichlet]
    split_ifs with hkm
    · subst hkm; ring
    · simp
  have hmem : f ∈ LinearMap.ker L.toLinearMap :=
    (Submodule.span ℂ (Set.range (monomial 2))).topologicalClosure_minimal hsub
      (ContinuousLinearMap.isClosed_ker L) <| by
        rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
        exact (dense_span_monomial (p := 2)).closure_eq ▸ mem_univ f
  exact sub_eq_zero.mp hmem

/-- Power-series Parseval identity for `radialDerivInner`:
$\sum_{k=0}^\infty (k + 1)\,\overline{c_k(f)}\,c_k(g) = \langle Jf, Jg \rangle_{A^2}$. -/
theorem hasSum_radialDerivInner (f g : DiskDirichletSpace 2) :
    HasSum (fun k : ℕ ↦ ((k : ℂ) + 1) * star (taylorCoeffCLM 2 k f) * taylorCoeffCLM 2 k g)
      (radialDerivInner f g) := by
  rw [radialDerivInner_def]
  refine (DiskBergmanSpace.orthonormalBasis.hasSum_inner_mul_inner
    (bergmanIso 2 f) (bergmanIso 2 g)).congr_fun fun k ↦ ?_
  have h1 : ⟪DiskBergmanSpace.orthonormalBasis k, bergmanIso 2 g⟫_ℂ =
      (Real.sqrt ((k : ℝ) + 1) : ℂ)⁻¹ * (((k : ℂ) + 1) * taylorCoeffCLM 2 k g) := by
    rw [← DiskBergmanSpace.orthonormalBasis.repr_apply_apply,
      DiskBergmanSpace.orthonormalBasis_repr_apply, taylorCoeffCLM_bergmanIso_two]
  have h2 : ⟪bergmanIso 2 f, DiskBergmanSpace.orthonormalBasis k⟫_ℂ =
      (Real.sqrt ((k : ℝ) + 1) : ℂ)⁻¹ * (((k : ℂ) + 1) * star (taylorCoeffCLM 2 k f)) := by
    rw [← inner_conj_symm, ← DiskBergmanSpace.orthonormalBasis.repr_apply_apply,
      DiskBergmanSpace.orthonormalBasis_repr_apply, taylorCoeffCLM_bergmanIso_two, map_mul,
      map_inv₀, Complex.conj_ofReal, map_mul, map_add, Complex.conj_natCast, map_one,
      ← Complex.star_def]
  symm
  rw [h1, h2]
  have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hsq : (Real.sqrt ((k : ℝ) + 1) : ℂ) * (Real.sqrt ((k : ℝ) + 1) : ℂ) = ((k : ℂ) + 1) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le]; push_cast; rfl
  calc
    ((Real.sqrt ((k : ℝ) + 1) : ℂ)⁻¹ * (((k : ℂ) + 1) * star (taylorCoeffCLM 2 k f))) *
        ((Real.sqrt ((k : ℝ) + 1) : ℂ)⁻¹ * (((k : ℂ) + 1) * taylorCoeffCLM 2 k g))
        = (((Real.sqrt ((k : ℝ) + 1) : ℂ) * (Real.sqrt ((k : ℝ) + 1) : ℂ))⁻¹ * ((k : ℂ) + 1)) *
            (((k : ℂ) + 1) * star (taylorCoeffCLM 2 k f) * taylorCoeffCLM 2 k g) := by
              rw [mul_inv]; ring
    _ = ((k : ℂ) + 1) * star (taylorCoeffCLM 2 k f) * taylorCoeffCLM 2 k g := by
          rw [hsq, inv_mul_cancel₀ (by exact_mod_cast hpos.ne'), one_mul]

end DiskDirichletSpace

namespace DiskBergmanSpace

/-! ### The Bergman Shift Operator `DiskBergmanSpace.shift` -/

private lemma memLp_mul_id_two (f : DiskBergmanSpace 2) :
    MemLp (fun z : ℂ ↦ z * f z) (ENNReal.ofReal 2) diskAreaMeasure := by
  refine f.memLp.norm.mono'
    (aestronglyMeasurable_diskAreaMeasure_of_continuousOn (continuousOn_id.mul f.continuousOn))
    (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ ?_)
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right (mem_ball_zero_iff.mp hz).le (norm_nonneg _)).trans_eq
    (one_mul _)

private lemma norm_mkOfDifferentiableOn_mul_id_le (f : DiskBergmanSpace 2) :
    ‖mkOfDifferentiableOn 2 (fun z : ℂ ↦ z * f z)
      (differentiableOn_id.mul f.differentiableOn) (memLp_mul_id_two f)‖ ≤ ‖f‖ := by
  let F : DiskBergmanSpace 2 := mkOfDifferentiableOn 2 (fun z : ℂ ↦ z * f z)
    (differentiableOn_id.mul f.differentiableOn) (memLp_mul_id_two f)
  have hpow : ‖F‖ ^ (2 : ℝ) ≤ ‖f‖ ^ (2 : ℝ) := by
    rw [norm_rpow_eq_integral, norm_rpow_eq_integral]
    refine integral_mono_ae F.integrable_norm_rpow f.integrable_norm_rpow ?_
    filter_upwards [ae_mem_ball_diskAreaMeasure] with z hz
    rw [mkOfDifferentiableOn_apply_of_mem _ _ _ _ hz, norm_mul]
    refine Real.rpow_le_rpow (by positivity) ?_ zero_le_two
    exact (mul_le_mul_of_nonneg_right (mem_ball_zero_iff.mp hz).le (norm_nonneg _)).trans_eq
      (one_mul _)
  exact (Real.rpow_le_rpow_iff (norm_nonneg F) (norm_nonneg f) zero_lt_two).mp hpow

/-- The Bergman shift $M_z : A^2(\mathbb{D}) \to A^2(\mathbb{D})$, sending $f$ to $z \mapsto z f(z)$
on `Metric.ball (0 : ℂ) 1` (and `0` outside). -/
def shift : DiskBergmanSpace 2 →L[ℂ] DiskBergmanSpace 2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ mkOfDifferentiableOn 2 (fun z : ℂ ↦ z * f z)
        (differentiableOn_id.mul f.differentiableOn) (memLp_mul_id_two f)
      map_add' := fun f g ↦ by ext z hz; simp [hz, mul_add]
      map_smul' := fun c f ↦ by ext z hz; simp [hz]; ring }
    1 (fun f ↦ by simpa using norm_mkOfDifferentiableOn_mul_id_le f)

/-- Definitional expansion of `DiskBergmanSpace.shift`. -/
theorem shift_def (f : DiskBergmanSpace 2) (z : ℂ) :
    shift f z = (ball (0 : ℂ) 1).indicator (fun w ↦ w * f w) z :=
  mkOfDifferentiableOn_def 2 (fun w ↦ w * f w)
    (differentiableOn_id.mul f.differentiableOn) (memLp_mul_id_two f) z

@[simp, grind =]
theorem shift_apply_of_mem (f : DiskBergmanSpace 2) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    shift f z = z * f z := by
  rw [shift_def, indicator_of_mem hz]

/-- Outside `Metric.ball (0 : ℂ) 1`, `shift f` vanishes. -/
@[grind =]
theorem shift_apply_of_notMem (f : DiskBergmanSpace 2) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    shift f z = 0 := by
  rw [shift_def, indicator_of_notMem hz]

/-- Action of `shift` on monomials: $M_z(z^n) = z^{n+1}$. -/
@[simp, grind =]
theorem shift_monomial (n : ℕ) : shift (monomial 2 n) = monomial 2 (n + 1) := by
  ext z hz; simp [hz, pow_succ']

/-- The $0$-th Taylor coefficient of `shift f` vanishes. -/
@[grind =]
theorem taylorCoeffCLM_shift_zero (f : DiskBergmanSpace 2) :
    taylorCoeffCLM 2 0 (shift f) = 0 := by
  rw [taylorCoeffCLM_apply]; simp [mem_ball_self zero_lt_one]

/-- Shifting shifts Taylor coefficients up by one: $c_{n+1}(M_z f) = c_n(f)$. -/
@[grind =]
theorem taylorCoeffCLM_shift_succ (n : ℕ) (f : DiskBergmanSpace 2) :
    taylorCoeffCLM 2 (n + 1) (shift f) = taylorCoeffCLM 2 n f := by
  let L : DiskBergmanSpace 2 →L[ℂ] ℂ := (taylorCoeffCLM 2 (n + 1)).comp shift - taylorCoeffCLM 2 n
  have hsub : Submodule.span ℂ (Set.range (monomial 2)) ≤ LinearMap.ker L.toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, L,
      _root_.sub_apply, ContinuousLinearMap.comp_apply, shift_monomial,
      taylorCoeffCLM_monomial]
    by_cases hnk : n = k <;> simp [hnk]
  have hmem : f ∈ LinearMap.ker L.toLinearMap :=
    (Submodule.span ℂ (Set.range (monomial 2))).topologicalClosure_minimal hsub
      (ContinuousLinearMap.isClosed_ker L) <| by
        rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
        exact (dense_span_monomial (p := 2)).closure_eq ▸ mem_univ f
  exact sub_eq_zero.mp hmem

/-- Weighted-shift action of `shift` on the orthonormal basis `orthonormalBasis`:
$M_z(\epsilon_n) = \sqrt{\frac{n + 1}{n + 2}}\,\epsilon_{n+1}$. -/
theorem shift_orthonormalBasis (n : ℕ) :
    shift (orthonormalBasis n) =
      (Real.sqrt (((n : ℝ) + 1) / ((n : ℝ) + 2)) : ℂ) • orthonormalBasis (n + 1) := by
  rw [orthonormalBasis_apply, map_smul, shift_monomial, orthonormalBasis_apply, smul_smul]
  congr 1; push_cast; rw [← Complex.ofReal_mul]; congr 1
  have h1 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < (n : ℝ) + 1 + 1 := by positivity
  rw [show (n : ℝ) + 2 = (n : ℝ) + 1 + 1 by ring, Real.sqrt_div h1,
    div_mul_cancel₀ _ (Real.sqrt_pos.mpr h2).ne']

/-- Iterated action of `shift ^ d` on `orthonormalBasis`:
$M_z^d(\epsilon_n) = \sqrt{\frac{n + 1}{n + d + 1}}\,\epsilon_{n+d}$. -/
theorem shift_pow_orthonormalBasis (d n : ℕ) :
    (shift ^ d) (orthonormalBasis n) =
      (Real.sqrt (((n : ℝ) + 1) / ((n : ℝ) + (d : ℝ) + 1)) : ℂ) • orthonormalBasis (n + d) := by
  induction d with
  | zero =>
    simp only [pow_zero, one_apply_eq_self, Nat.cast_zero, add_zero]
    rw [div_self (by positivity : ((n : ℝ) + 1) ≠ 0), Real.sqrt_one, Complex.ofReal_one, one_smul]
  | succ d ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, shift_orthonormalBasis, smul_smul,
      Nat.add_assoc]
    congr 1; rw [← Complex.ofReal_mul]; congr 1
    have hnd1 : (0 : ℝ) < (n : ℝ) + (d : ℝ) + 1 := by positivity
    have hnd2 : (0 : ℝ) < (n : ℝ) + (d : ℝ) + 2 := by positivity
    push_cast
    rw [← Real.sqrt_mul (by positivity)]
    congr 1; field_simp [hnd1.ne', hnd2.ne', (show (n : ℝ) + ((d : ℝ) + 1) + 1 ≠ 0 by linarith)]
    ring

/-- Coordinate action of `shift ^ d` in `orthonormalBasis`: `0` when `n < d`, and
$\sqrt{\frac{n - d + 1}{n + 1}}\,\langle \epsilon_{n-d}, f \rangle$ when $d \le n$. -/
theorem orthonormalBasis_repr_shift_pow (d n : ℕ) (f : DiskBergmanSpace 2) :
    orthonormalBasis.repr ((shift ^ d) f) n =
      if n < d then 0
      else (Real.sqrt ((((n - d : ℕ) : ℝ) + 1) / ((n : ℝ) + 1)) : ℂ) *
        orthonormalBasis.repr f (n - d) := by
  let L : DiskBergmanSpace 2 →L[ℂ] ℂ := (innerSL ℂ (orthonormalBasis n)).comp (shift ^ d)
  have hsum := L.hasSum (orthonormalBasis.hasSum_repr f)
  have hval : L f = orthonormalBasis.repr ((shift ^ d) f) n := by
    simp [L, orthonormalBasis.repr_apply_apply]
  have hon := orthonormal_iff_ite.mp orthonormalBasis.orthonormal
  rw [← hval]
  split_ifs with hlt
  · refine (hsum.congr_fun fun k ↦ ?_).unique hasSum_zero
    simp only [L, ContinuousLinearMap.comp_apply, map_smul, shift_pow_orthonormalBasis,
      innerSL_apply_apply, hon n (k + d), smul_eq_mul]
    simp [show n ≠ k + d by omega]
  · have hle : d ≤ n := Nat.le_of_not_lt hlt
    refine (hsum.congr_fun fun k ↦ ?_).unique
      (hasSum_ite_eq (n - d) ((Real.sqrt ((((n - d : ℕ) : ℝ) + 1) / ((n : ℝ) + 1)) : ℂ) *
        orthonormalBasis.repr f (n - d)))
    simp only [L, ContinuousLinearMap.comp_apply, map_smul, shift_pow_orthonormalBasis,
      innerSL_apply_apply, hon n (k + d), smul_eq_mul]
    by_cases hk : k = n - d
    · subst hk
      simp only [↓reduceIte, Nat.sub_add_cancel hle, mul_one]
      rw [show ((n - d : ℕ) : ℝ) + (d : ℝ) + 1 = (n : ℝ) + 1 by exact_mod_cast (by omega)]
      ring
    · simp [hk, show n ≠ k + d by omega]

/-- The Bergman shift is contractive: `‖shift f‖ ≤ ‖f‖`. -/
theorem norm_shift_apply_le (f : DiskBergmanSpace 2) : ‖shift f‖ ≤ ‖f‖ :=
  norm_mkOfDifferentiableOn_mul_id_le f

/-- Sharp lower bound for the Bergman shift:
`(Real.sqrt 2)⁻¹ * ‖f‖ ≤ ‖shift f‖` for all `f : DiskBergmanSpace 2`. -/
theorem one_div_sqrt_two_mul_norm_le_norm_shift (f : DiskBergmanSpace 2) :
    (Real.sqrt 2)⁻¹ * ‖f‖ ≤ ‖shift f‖ := by
  have hf_sum := lp.hasSum_norm (by simp : 0 < (2 : ℝ≥0∞).toReal) (orthonormalBasis.repr f)
  have hsf_sum := lp.hasSum_norm (by simp : 0 < (2 : ℝ≥0∞).toReal) (orthonormalBasis.repr (shift f))
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] at hf_sum hsf_sum
  have hsf_shift := (hasSum_nat_add_iff'
    (f := fun n : ℕ ↦ ‖(orthonormalBasis.repr (shift f) : ℕ → ℂ) n‖ ^ 2) 1).mpr hsf_sum
  have h0 : ‖(orthonormalBasis.repr (shift f) : ℕ → ℂ) 0‖ ^ 2 = 0 := by
    have hr0 := orthonormalBasis_repr_shift_pow 1 0 f; rw [pow_one] at hr0
    change ‖orthonormalBasis.repr (shift f) 0‖ ^ 2 = 0; simp [hr0]
  simp only [Finset.sum_range_one, h0, sub_zero] at hsf_shift
  have hsq_le : ((Real.sqrt 2)⁻¹ * ‖f‖) ^ 2 ≤ ‖shift f‖ ^ 2 := by
    rw [mul_pow, inv_pow, Real.sq_sqrt zero_le_two, ← one_div]
    refine hasSum_le (fun k ↦ ?_) (hf_sum.mul_left (1 / 2 : ℝ)) hsf_shift
    have hr := orthonormalBasis_repr_shift_pow 1 (k + 1) f; rw [pow_one] at hr
    change (1 / 2 : ℝ) * ‖orthonormalBasis.repr f k‖ ^ 2 ≤
      ‖orthonormalBasis.repr (shift f) (k + 1)‖ ^ 2
    rw [hr, ite_eq_right (by omega), Nat.add_sub_cancel, norm_mul,
      Complex.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (by positivity),
      Nat.cast_add, Nat.cast_one]
    exact mul_le_mul_of_nonneg_right
      ((div_le_div_iff₀ zero_lt_two (by positivity)).mpr (by linarith)) (sq_nonneg _)
  have hsqrt := Real.sqrt_le_sqrt hsq_le
  rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (norm_nonneg _)] at hsqrt

/-- The operator norm of the Bergman shift equals `1`. -/
theorem norm_shift_eq_one : ‖shift‖ = 1 := by
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ zero_le_one _) ?_
  have hle : ∀ n : ℕ, Real.sqrt (((n : ℝ) + 1) / ((n : ℝ) + 2)) ≤ ‖shift‖ := fun n ↦ by
    have hop := shift.le_opNorm (orthonormalBasis n)
    rwa [orthonormalBasis.orthonormal.1 n, mul_one, shift_orthonormalBasis, norm_smul,
      orthonormalBasis.orthonormal.1 (n + 1), mul_one,
      Complex.norm_of_nonneg (Real.sqrt_nonneg _)] at hop
  have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
      fun n ↦ by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
  have hlim_div : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / ((n : ℝ) + 2)) atTop (𝓝 1) :=
    ((by simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1 :
      Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1))).congr fun n ↦ by
        have hpos : ((n : ℝ) + 2) ≠ 0 := by positivity
        field_simp [hpos]; ring
  have hlim_sqrt : Tendsto ((Real.sqrt) ∘ fun n : ℕ ↦ ((n : ℝ) + 1) / ((n : ℝ) + 2))
      atTop (𝓝 (Real.sqrt 1)) := (Real.continuous_sqrt.tendsto 1).comp hlim_div
  rw [Real.sqrt_one] at hlim_sqrt
  exact le_of_tendsto hlim_sqrt (Eventually.of_forall hle)

end DiskBergmanSpace

end Complex

/-! ### General Hilbert-Space Wandering Subspaces and Intermediate Invariant Subspaces -/

namespace ContinuousLinearMap

section WanderingBasic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The wandering subspace $\mathcal{W}_T(\mathcal{M}) = \mathcal{M} \cap (T\mathcal{M})^\perp$
of a bounded linear operator `T : H →L[ℂ] H` on a submodule `M : Submodule ℂ H`. -/
@[expose] def wanderingSubmodule (T : H →L[ℂ] H) (M : Submodule ℂ H) : Submodule ℂ H :=
  M ⊓ (M.map T.toLinearMap)ᗮ

/-- Definitional expansion of `ContinuousLinearMap.wanderingSubmodule`. -/
theorem wanderingSubmodule_def (T : H →L[ℂ] H) (M : Submodule ℂ H) :
    T.wanderingSubmodule M = M ⊓ (M.map T.toLinearMap)ᗮ :=
  rfl

@[simp, grind =]
theorem mem_wanderingSubmodule_iff (T : H →L[ℂ] H) (M : Submodule ℂ H) {x : H} :
    x ∈ T.wanderingSubmodule M ↔ x ∈ M ∧ ∀ y ∈ M, ⟪T y, x⟫_ℂ = 0 := by
  simp [wanderingSubmodule_def, Submodule.mem_orthogonal]

/-- `T.wanderingSubmodule M` is a submodule of `M`. -/
theorem wanderingSubmodule_le (T : H →L[ℂ] H) (M : Submodule ℂ H) :
    T.wanderingSubmodule M ≤ M :=
  inf_le_left

/-- Whenever `M` is closed in `H`, `T.wanderingSubmodule M` is closed in `H`. -/
theorem isClosed_wanderingSubmodule (T : H →L[ℂ] H) {M : Submodule ℂ H}
    (hM : IsClosed (M : Set H)) :
    IsClosed ((T.wanderingSubmodule M : Submodule ℂ H) : Set H) :=
  hM.inter (M.map T.toLinearMap).isClosed_orthogonal

/-- Every vector in `T.wanderingSubmodule M` is orthogonal to every vector in
`M.map T.toLinearMap`. -/
theorem inner_eq_zero_of_mem_wanderingSubmodule_of_mem_map {T : H →L[ℂ] H} {M : Submodule ℂ H}
    {w y : H} (hw : w ∈ T.wanderingSubmodule M) (hy : y ∈ M.map T.toLinearMap) :
    ⟪w, y⟫_ℂ = 0 :=
  Submodule.inner_left_of_mem_orthogonal hy hw.2

/-- The closed `T`-invariant subspace generated by `W : Submodule ℂ H`, namely the closure of
$\sum_{j=0}^\infty T^j(W)$. -/
@[expose] def generatedInvariantSubspace (T : H →L[ℂ] H) (W : Submodule ℂ H) : Submodule ℂ H :=
  (⨆ j : ℕ, W.map ((T ^ j).toLinearMap)).topologicalClosure

/-- Definitional expansion of `ContinuousLinearMap.generatedInvariantSubspace`. -/
theorem generatedInvariantSubspace_def (T : H →L[ℂ] H) (W : Submodule ℂ H) :
    T.generatedInvariantSubspace W = (⨆ j : ℕ, W.map ((T ^ j).toLinearMap)).topologicalClosure :=
  rfl

/-- `T.generatedInvariantSubspace W` is closed in `H`. -/
theorem isClosed_generatedInvariantSubspace (T : H →L[ℂ] H) (W : Submodule ℂ H) :
    IsClosed ((T.generatedInvariantSubspace W : Submodule ℂ H) : Set H) :=
  Submodule.isClosed_topologicalClosure _

/-- `T.generatedInvariantSubspace W` is `T`-invariant. -/
theorem map_generatedInvariantSubspace_le (T : H →L[ℂ] H) (W : Submodule ℂ H) :
    (T.generatedInvariantSubspace W).map T.toLinearMap ≤ T.generatedInvariantSubspace W := by
  let S : Submodule ℂ H := ⨆ j : ℕ, W.map ((T ^ j).toLinearMap)
  have hS_inv : S.map T.toLinearMap ≤ S := by
    rw [Submodule.map_iSup]
    refine iSup_le fun j ↦ ?_
    rw [← Submodule.map_comp]
    have hcomp : T.toLinearMap.comp (T ^ j).toLinearMap = (T ^ (j + 1)).toLinearMap := by
      rw [pow_succ']; rfl
    rw [hcomp]
    exact le_iSup (fun k : ℕ ↦ W.map ((T ^ k).toLinearMap)) (j + 1)
  rw [generatedInvariantSubspace_def, Submodule.map_le_iff_le_comap]
  refine S.topologicalClosure_minimal ?_
    ((Submodule.isClosed_topologicalClosure S).preimage T.continuous)
  rw [← Submodule.map_le_iff_le_comap]
  exact hS_inv.trans S.le_topologicalClosure

/-- `W` is contained in `T.generatedInvariantSubspace W`. -/
theorem le_generatedInvariantSubspace (T : H →L[ℂ] H) (W : Submodule ℂ H) :
    W ≤ T.generatedInvariantSubspace W := by
  refine le_trans ?_ (Submodule.le_topologicalClosure _)
  have h0 : W = W.map ((T ^ 0).toLinearMap) := by ext x; simp [one_apply_eq_self]
  exact h0.trans_le (le_iSup (fun j : ℕ ↦ W.map ((T ^ j).toLinearMap)) 0)

/-- Minimality of `T.generatedInvariantSubspace W`: any closed `T`-invariant submodule containing
`W` contains `T.generatedInvariantSubspace W`. -/
theorem generatedInvariantSubspace_le_of_invariant {T : H →L[ℂ] H} {W M' : Submodule ℂ H}
    (hM'_closed : IsClosed (M' : Set H)) (hM'_inv : M'.map T.toLinearMap ≤ M') (hW : W ≤ M') :
    T.generatedInvariantSubspace W ≤ M' := by
  refine (⨆ j : ℕ, W.map ((T ^ j).toLinearMap)).topologicalClosure_minimal
    (iSup_le fun j ↦ ?_) hM'_closed
  induction j with
  | zero =>
    have h0 : W.map ((T ^ 0).toLinearMap) = W := by ext x; simp [one_apply_eq_self]
    exact h0.trans_le hW
  | succ j ih =>
    have hcomp : (T ^ (j + 1)).toLinearMap = T.toLinearMap.comp (T ^ j).toLinearMap := by
      rw [pow_succ']; rfl
    rw [hcomp, Submodule.map_comp]
    exact (Submodule.map_mono ih).trans hM'_inv

end WanderingBasic

section WanderingComplete

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If `T : H →L[ℂ] H` on a complete Hilbert space `H` is bounded below (`c * ‖x‖ ≤ ‖T x‖` with
`0 < c`), then `T` maps every closed submodule `M` to a closed submodule `M.map T.toLinearMap`. -/
theorem isClosed_map_of_boundedBelow {T : H →L[ℂ] H} {c : ℝ} (hc : 0 < c)
    (hbelow : ∀ x : H, c * ‖x‖ ≤ ‖T x‖) {M : Submodule ℂ H} (hM : IsClosed (M : Set H)) :
    IsClosed ((M.map T.toLinearMap : Submodule ℂ H) : Set H) := by
  have hanti : AntilipschitzWith (Real.toNNReal c⁻¹) T :=
    AntilipschitzWith.of_le_mul_dist fun x y ↦ by
      rw [Real.coe_toNNReal _ (inv_nonneg.mpr hc.le), dist_eq_norm, dist_eq_norm, ← map_sub]
      exact (le_inv_mul_iff₀ hc).mpr (hbelow (x - y))
  exact (hanti.isClosedEmbedding T.uniformContinuous).isClosedMap (M : Set H) hM

/-- Orthogonal wandering decomposition: for a bounded-below operator `T` on a complete Hilbert
space `H` and any closed `T`-invariant submodule `M`,
`T.wanderingSubmodule M ⊔ M.map T.toLinearMap = M`. -/
theorem wanderingSubmodule_sup_map_eq {T : H →L[ℂ] H} {c : ℝ} (hc : 0 < c)
    (hbelow : ∀ x : H, c * ‖x‖ ≤ ‖T x‖) {M : Submodule ℂ H} (hM : IsClosed (M : Set H))
    (hinv : M.map T.toLinearMap ≤ M) :
    T.wanderingSubmodule M ⊔ M.map T.toLinearMap = M := by
  let : CompleteSpace ↥(M.map T.toLinearMap) :=
    (isClosed_map_of_boundedBelow hc hbelow hM).completeSpace_coe
  rw [wanderingSubmodule_def, sup_comm, inf_comm]
  exact Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hinv

private lemma isClosed_sup_of_orthogonal {A B : Submodule ℂ H}
    (hA : IsClosed (A : Set H)) (hB : IsClosed (B : Set H)) (hortho : A ≤ Bᗮ) :
    IsClosed ((A ⊔ B : Submodule ℂ H) : Set H) := by
  let : CompleteSpace ↥A := hA.completeSpace_coe
  let : CompleteSpace ↥B := hB.completeSpace_coe
  have hBA : B ≤ Aᗮ := Submodule.le_orthogonal_iff_le_orthogonal.mp hortho
  have heq : A ⊔ B = LinearMap.ker
      (ContinuousLinearMap.id ℂ H - (A.starProjection + B.starProjection)).toLinearMap := by
    ext x
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, _root_.sub_apply,
      ContinuousLinearMap.id_apply, _root_.add_apply, sub_eq_zero]
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
      have hPa : A.starProjection a = a := Submodule.starProjection_eq_self_iff.mpr ha
      have hPb : B.starProjection b = b := Submodule.starProjection_eq_self_iff.mpr hb
      have hPab : A.starProjection b = 0 :=
        LinearMap.mem_ker.mp ((Submodule.ker_starProjection A).symm ▸ hBA hb)
      have hPba : B.starProjection a = 0 :=
        LinearMap.mem_ker.mp ((Submodule.ker_starProjection B).symm ▸ hortho ha)
      rw [map_add, map_add, hPa, hPab, hPba, hPb, add_zero, zero_add]
    · rw [hx]
      exact Submodule.add_mem_sup (Submodule.starProjection_apply_mem A x)
        (Submodule.starProjection_apply_mem B x)
  rw [heq]
  exact ContinuousLinearMap.isClosed_ker _

/-- If `T` is bounded below and `W` is a closed subspace wandering under positive powers of `T`
(`⟪(T ^ k) w₁, w₂⟫_ℂ = 0` for all `w₁, w₂ ∈ W` and `1 ≤ k`), then the wandering subspace of
`T.generatedInvariantSubspace W` equals `W`. -/
theorem wanderingSubmodule_generatedInvariantSubspace_eq {T : H →L[ℂ] H} {c : ℝ} (hc : 0 < c)
    (hbelow : ∀ x : H, c * ‖x‖ ≤ ‖T x‖) {W : Submodule ℂ H} (hW : IsClosed (W : Set H))
    (hortho : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ k : ℕ, 1 ≤ k → ⟪(T ^ k) w₁, w₂⟫_ℂ = 0) :
    T.wanderingSubmodule (T.generatedInvariantSubspace W) = W := by
  let S : Submodule ℂ H := ⨆ j : ℕ, W.map ((T ^ j).toLinearMap)
  let M : Submodule ℂ H := T.generatedInvariantSubspace W
  have hW_perp : W ≤ (M.map T.toLinearMap)ᗮ := by
    intro w₂ hw₂
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨x, hx, rfl⟩
    let K : Submodule ℂ H := LinearMap.ker ((innerSL ℂ w₂).comp T).toLinearMap
    have hK_closed : IsClosed (K : Set H) := ContinuousLinearMap.isClosed_ker _
    have hsub : S ≤ K := by
      refine iSup_le fun j ↦ ?_
      rintro _ ⟨w₁, hw₁, rfl⟩
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
        innerSL_apply_apply, inner_eq_zero_symm, ContinuousLinearMap.coe_coe]
      have hpow : T ((T ^ j) w₁) = (T ^ (j + 1)) w₁ := by rw [pow_succ']; rfl
      rw [hpow]
      exact hortho w₁ hw₁ w₂ hw₂ (j + 1) (by omega)
    have hxK : x ∈ K := S.topologicalClosure_minimal hsub hK_closed hx
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, inner_eq_zero_symm] at hxK
    exact hxK
  refine le_antisymm ?_ (le_inf (T.le_generatedInvariantSubspace W) hW_perp)
  have hTM_closed : IsClosed ((M.map T.toLinearMap : Submodule ℂ H) : Set H) :=
    isClosed_map_of_boundedBelow hc hbelow (T.isClosed_generatedInvariantSubspace W)
  have hM_le_sum : M ≤ W ⊔ M.map T.toLinearMap := by
    refine S.topologicalClosure_minimal (iSup_le fun j ↦ ?_)
      (isClosed_sup_of_orthogonal hW hTM_closed hW_perp)
    cases j with
    | zero =>
      have h0 : W.map ((T ^ 0).toLinearMap) = W := by ext x; simp [one_apply_eq_self]
      exact h0.trans_le le_sup_left
    | succ k =>
      rintro _ ⟨w, hw, rfl⟩
      refine (le_sup_right : M.map T.toLinearMap ≤ W ⊔ M.map T.toLinearMap)
        ⟨(T ^ k) w, ?_, by rw [pow_succ']; rfl⟩
      exact Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem k ⟨w, hw, rfl⟩)
  intro x hx
  rcases Submodule.mem_sup.mp (hM_le_sum hx.1) with ⟨w, hw, y, hy, rfl⟩
  have hy_perp : y ∈ (M.map T.toLinearMap)ᗮ := by
    simpa using Submodule.sub_mem _ hx.2 (hW_perp hw)
  have hy0 : y = 0 := by
    have hmem : y ∈ M.map T.toLinearMap ⊓ (M.map T.toLinearMap)ᗮ := ⟨hy, hy_perp⟩
    rwa [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hmem
  rw [hy0, add_zero]; exact hw

private lemma exists_ne_zero_in_orthogonal_of_not_finiteDimensional
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (hE : ¬ FiniteDimensional ℂ E) (F : Submodule ℂ E) [FiniteDimensional ℂ ↥F] :
    ∃ x : E, x ∈ Fᗮ ∧ x ≠ 0 := by
  let : CompleteSpace ↥F := F.isClosed_of_finiteDimensional.completeSpace_coe
  have hinf : ¬ FiniteDimensional ℂ ↥(Fᗮ) := fun hfin ↦ by
    let : FiniteDimensional ℂ ↥(Fᗮ) := hfin
    have htop : (F ⊔ Fᗮ : Submodule ℂ E) = ⊤ := Submodule.sup_orthogonal_of_hasOrthogonalProjection
    let : FiniteDimensional ℂ ↥(F ⊔ Fᗮ : Submodule ℂ E) := inferInstance
    rw [htop] at this
    exact hE (Module.Finite.equiv (Submodule.topEquiv (R := ℂ) (M := E)))
  have hnt : Nontrivial ↥(Fᗮ) := by
    by_contra hsub
    let : Subsingleton ↥(Fᗮ) := not_nontrivial_iff_subsingleton.mp hsub
    exact hinf inferInstance
  obtain ⟨u, hu⟩ := exists_ne (0 : ↥(Fᗮ))
  exact ⟨u.val, u.property, fun h0 ↦ hu (Subtype.ext h0)⟩

/-- Strict intermediate invariant subspace theorem: if `T : H →L[ℂ] H` is bounded below on a
complete Hilbert space `H` and `N < M` are closed `T`-invariant subspaces such that
`T.wanderingSubmodule N` is finite-dimensional while `T.wanderingSubmodule M` is
infinite-dimensional, then there exists a closed `T`-invariant subspace `L` with `N < L` and
`L < M`. -/
theorem exists_strict_intermediate_invariant_of_wandering {T : H →L[ℂ] H} {c : ℝ} (hc : 0 < c)
    (hbelow : ∀ x : H, c * ‖x‖ ≤ ‖T x‖) {N M : Submodule ℂ H}
    (hN_closed : IsClosed (N : Set H)) (hM_closed : IsClosed (M : Set H))
    (hN_inv : N.map T.toLinearMap ≤ N) (hM_inv : M.map T.toLinearMap ≤ M) (hNM : N < M)
    (hWN_fin : FiniteDimensional ℂ ↥(T.wanderingSubmodule N))
    (hWM_inf : ¬ FiniteDimensional ℂ ↥(T.wanderingSubmodule M)) :
    ∃ L : Submodule ℂ H, IsClosed (L : Set H) ∧ L.map T.toLinearMap ≤ L ∧ N < L ∧ L < M := by
  let WN : Submodule ℂ H := T.wanderingSubmodule N
  let WM : Submodule ℂ H := T.wanderingSubmodule M
  let : FiniteDimensional ℂ ↥WN := hWN_fin
  let : CompleteSpace ↥WM := (T.isClosed_wanderingSubmodule hM_closed).completeSpace_coe
  let P : H →L[ℂ] ↥WM := WM.orthogonalProjectionOnto
  let F : Submodule ℂ ↥WM := LinearMap.range (P.toLinearMap.comp WN.subtype)
  let : FiniteDimensional ℂ ↥F := Module.Finite.range (P.toLinearMap.comp WN.subtype)
  obtain ⟨x₁, hx₁_F, hx₁_ne⟩ := exists_ne_zero_in_orthogonal_of_not_finiteDimensional hWM_inf F
  obtain ⟨x₂, hx₂_F', hx₂_ne⟩ :=
    exists_ne_zero_in_orthogonal_of_not_finiteDimensional hWM_inf (F ⊔ (ℂ ∙ x₁))
  let v₁ : H := x₁.val; let v₂ : H := x₂.val
  have hv₁_ne : v₁ ≠ 0 := fun h0 ↦ hx₁_ne (Subtype.ext h0)
  have hv₂_ne : v₂ ≠ 0 := fun h0 ↦ hx₂_ne (Subtype.ext h0)
  have hv₁_WN : ∀ u ∈ WN, ⟪u, v₁⟫_ℂ = 0 := fun u hu ↦ by
    have hproj := WM.starProjection_inner_eq_zero u v₁ x₁.property
    rw [inner_sub_left, sub_eq_zero] at hproj
    exact hproj.trans ((F.mem_orthogonal x₁).mp hx₁_F (P u) ⟨⟨u, hu⟩, rfl⟩)
  have hv₂_WN : ∀ u ∈ WN, ⟪u, v₂⟫_ℂ = 0 := fun u hu ↦ by
    have hproj := WM.starProjection_inner_eq_zero u v₂ x₂.property
    rw [inner_sub_left, sub_eq_zero] at hproj
    exact hproj.trans (((F ⊔ (ℂ ∙ x₁)).mem_orthogonal x₂).mp hx₂_F' (P u)
      ((le_sup_left : F ≤ F ⊔ (ℂ ∙ x₁)) ⟨⟨u, hu⟩, rfl⟩))
  have hv₁₂ : ⟪v₁, v₂⟫_ℂ = 0 := ((F ⊔ (ℂ ∙ x₁)).mem_orthogonal x₂).mp hx₂_F' x₁
    ((le_sup_right : (ℂ ∙ x₁) ≤ F ⊔ (ℂ ∙ x₁)) (Submodule.mem_span_singleton_self x₁))
  let L : Submodule ℂ H := M.map T.toLinearMap ⊔ (WN ⊔ (ℂ ∙ v₁))
  have hL_closed : IsClosed (L : Set H) := Submodule.isClosed_sup_finiteDimensional
    (M.map T.toLinearMap) (WN ⊔ (ℂ ∙ v₁)) (isClosed_map_of_boundedBelow hc hbelow hM_closed)
  have hL_le_M : L ≤ M := sup_le hM_inv (sup_le ((T.wanderingSubmodule_le N).trans hNM.le)
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr x₁.property.1)))
  have hN_le_TM_WN : N ≤ M.map T.toLinearMap ⊔ WN := by
    rw [← wanderingSubmodule_sup_map_eq hc hbelow hN_closed hN_inv, sup_comm]
    exact sup_le_sup_right (Submodule.map_mono hNM.le) WN
  have hN_le_L : N ≤ L := hN_le_TM_WN.trans (sup_le_sup_left le_sup_left _)
  have hv₁_not_N : v₁ ∉ N := fun hv₁N ↦ by
    rcases Submodule.mem_sup.mp (hN_le_TM_WN hv₁N) with ⟨y, hy, w, hw, heq⟩
    have hself : ⟪y + w, v₁⟫_ℂ = 0 := by
      rw [inner_add_left, (Submodule.mem_orthogonal _ v₁).mp x₁.property.2 y hy,
        hv₁_WN w hw, add_zero]
    rw [heq] at hself; exact hv₁_ne (inner_self_eq_zero.mp hself)
  have hv₁_mem_L : v₁ ∈ L := (le_sup_right : WN ⊔ (ℂ ∙ v₁) ≤ L)
    ((le_sup_right : (ℂ ∙ v₁) ≤ WN ⊔ (ℂ ∙ v₁)) (Submodule.mem_span_singleton_self v₁))
  have hv₂_not_L : v₂ ∉ L := fun hv₂L ↦ by
    have hL_perp : L ≤ (ℂ ∙ v₂)ᗮ := sup_le
      (fun y hy ↦ Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
        ((Submodule.mem_orthogonal _ v₂).mp x₂.property.2 y hy))
      (sup_le (fun u hu ↦ Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (hv₂_WN u hu))
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
          (Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hv₁₂))))
    exact hv₂_ne (inner_self_eq_zero.mp
      (Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hL_perp hv₂L)))
  exact ⟨L, hL_closed, (Submodule.map_mono hL_le_M).trans le_sup_left,
    lt_of_le_of_ne hN_le_L (fun hEq ↦ hv₁_not_N (hEq ▸ hv₁_mem_L)),
    lt_of_le_of_ne hL_le_M (fun hEq ↦ hv₂_not_L (hEq.symm ▸ x₂.property.1))⟩

end WanderingComplete

end ContinuousLinearMap

/-! ### Lacunary Infinite-Index Chain for the Bergman Shift -/

namespace Complex

namespace DiskBergmanSpace

private def lacunarySeq : ℕ → ℕ
  | 0 => 1
  | t + 1 => 64 * (t + 2) ^ 4 * (lacunarySeq t + 1)

private lemma one_le_lacunarySeq (t : ℕ) : 1 ≤ lacunarySeq t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    dsimp [lacunarySeq]; have := Nat.one_le_pow 4 (t + 2) (by omega); nlinarith

private lemma two_mul_lacunarySeq_lt_succ (t : ℕ) : 2 * lacunarySeq t < lacunarySeq (t + 1) := by
  dsimp [lacunarySeq]
  have : 16 ≤ (t + 2) ^ 4 := (by norm_num : 16 ≤ 2 ^ 4).trans (Nat.pow_le_pow_left (by omega) 4)
  nlinarith

private lemma strictMono_lacunarySeq : StrictMono lacunarySeq :=
  strictMono_nat_of_lt_succ fun t ↦
    lt_of_le_of_lt (Nat.le_mul_of_pos_left _ zero_lt_two) (two_mul_lacunarySeq_lt_succ t)

private lemma lacunarySeq_add_lt_succ (t : ℕ) :
    lacunarySeq t + t + 1 < lacunarySeq (t + 1) := by
  dsimp [lacunarySeq]
  have h1 := Nat.le_self_pow (by norm_num : 4 ≠ 0) (t + 2)
  have h2 := one_le_lacunarySeq t; nlinarith

private lemma lt_lacunarySeq (t : ℕ) : t < lacunarySeq t := by
  induction t with
  | zero => exact zero_lt_one
  | succ t ih => have := lacunarySeq_add_lt_succ t; omega

private def lacunaryCoord (k q : ℕ) : ℂ :=
  ∑ t ∈ Finset.range q,
    if lacunarySeq t = q ∧ (Nat.pairEquiv.symm t).1 = k then
      (((Nat.pairEquiv.symm t).2 : ℂ) + 1)⁻¹
    else 0

private lemma lacunaryCoord_apply_eq (k m : ℕ) :
    lacunaryCoord k (lacunarySeq (Nat.pairEquiv (k, m))) = ((m : ℂ) + 1)⁻¹ := by
  let t₀ := Nat.pairEquiv (k, m)
  rw [lacunaryCoord, Finset.sum_eq_single t₀]
  · simp [t₀]
  · intro t _ hne; split_ifs with h
    · exact absurd (strictMono_lacunarySeq.injective h.1) hne
    · rfl
  · intro hnot; exact absurd (Finset.mem_range.mpr (lt_lacunarySeq t₀)) hnot

private lemma lacunaryCoord_apply_of_ne {k k' : ℕ} (hne : k ≠ k') (m : ℕ) :
    lacunaryCoord k (lacunarySeq (Nat.pairEquiv (k', m))) = 0 :=
  Finset.sum_eq_zero fun t _ ↦ by
    split_ifs with h
    · have ht := strictMono_lacunarySeq.injective h.1
      rw [ht, Nat.pairEquiv.symm_apply_apply] at h; exact absurd h.2.symm hne
    · rfl

private lemma lacunaryCoord_apply_of_not_mem_range (k : ℕ) {q : ℕ}
    (hq : q ∉ Set.range lacunarySeq) : lacunaryCoord k q = 0 :=
  Finset.sum_eq_zero fun t _ ↦ by simp [show lacunarySeq t ≠ q from fun heq ↦ hq ⟨t, heq⟩]

private lemma sum_inv_nat_add_one_sq_le_two (M : ℕ) :
    ∑ m ∈ Finset.range M, 1 / ((m : ℝ) + 1) ^ 2 ≤ 2 := by
  suffices h : ∀ K : ℕ, ∑ m ∈ Finset.range K, 1 / ((m : ℝ) + 1) ^ 2 ≤
      2 - 1 / ((K : ℝ) + 1 / 2) by linarith [h M, show 0 ≤ 1 / ((M : ℝ) + 1 / 2) by positivity]
  intro K; induction K with
  | zero => norm_num
  | succ K ih =>
    rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
    have h1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (K : ℝ) + 1 / 2 := by positivity
    have h3 : (0 : ℝ) < (K : ℝ) + 1 + 1 / 2 := by positivity
    have hdiff : 1 / ((K : ℝ) + 1) ^ 2 ≤
        1 / ((K : ℝ) + 1 / 2) - 1 / ((K : ℝ) + 1 + 1 / 2) := by
      rw [div_sub_div _ _ h2.ne' h3.ne', div_le_div_iff₀ (sq_pos_of_pos h1) (mul_pos h2 h3)]
      nlinarith
    linarith

private lemma memℓp_lacunaryCoord (k : ℕ) : Memℓp (lacunaryCoord k) 2 := by
  classical
  refine memℓp_gen' (C := 2) fun s ↦ ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  let Q : Finset ℕ := (Finset.range (s.sup id + 1)).image fun m ↦
    lacunarySeq (Nat.pairEquiv (k, m))
  let s_nz : Finset ℕ := s.filter fun q ↦ lacunaryCoord k q ≠ 0
  have hs_eq : ∑ q ∈ s, ‖lacunaryCoord k q‖ ^ 2 = ∑ q ∈ s_nz, ‖lacunaryCoord k q‖ ^ 2 :=
    (Finset.sum_subset (Finset.filter_subset _ s) fun q hqs hnot ↦ by
      have h0 : lacunaryCoord k q = 0 := by
        by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hqs, hne⟩)
      simp [h0]).symm
  have hsub : s_nz ⊆ Q := fun q hq ↦ by
    rcases Finset.mem_filter.mp hq with ⟨hqs, hne⟩
    by_contra hnotQ
    refine hne (Finset.sum_eq_zero fun t ht ↦ ?_)
    split_ifs with h
    · let m := (Nat.pairEquiv.symm t).2
      have hpair : Nat.pairEquiv (k, m) = t := by
        rw [← h.2]; exact Nat.pairEquiv.apply_symm_apply t
      have hm_le : m ≤ t := by have := Nat.right_le_pair k m; rwa [← hpair]
      have hq_le : q ≤ s.sup id := Finset.le_sup (f := id) hqs
      have ht_lt : t < q := Finset.mem_range.mp ht
      exact absurd (Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (by omega),
        by rw [hpair, h.1]⟩) hnotQ
    · rfl
  have hinj : Set.InjOn (fun m : ℕ ↦ lacunarySeq (Nat.pairEquiv (k, m)))
      (Finset.range (s.sup id + 1) : Set ℕ) := fun a _ b _ hab ↦
    (Prod.mk.inj (Nat.pairEquiv.injective (strictMono_lacunarySeq.injective hab))).2
  rw [hs_eq]
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _).trans ?_
  rw [Finset.sum_image hinj]
  refine (le_of_eq (Finset.sum_congr rfl fun m _ ↦ ?_)).trans
    (sum_inv_nat_add_one_sq_le_two (s.sup id + 1))
  rw [lacunaryCoord_apply_eq, norm_inv,
    show ((m : ℂ) + 1) = (((m : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_of_nonneg (by positivity), inv_pow, one_div]

private def lacunaryVec (k : ℕ) : DiskBergmanSpace 2 :=
  orthonormalBasis.repr.symm ⟨lacunaryCoord k, memℓp_lacunaryCoord k⟩

private lemma orthonormalBasis_repr_lacunaryVec (k q : ℕ) :
    orthonormalBasis.repr (lacunaryVec k) q = lacunaryCoord k q := by
  change (orthonormalBasis.repr
    (orthonormalBasis.repr.symm ⟨lacunaryCoord k, memℓp_lacunaryCoord k⟩)) q = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

private lemma repr_eq_zero_of_mem_span_lacunaryVec {w : DiskBergmanSpace 2}
    (hw : w ∈ Submodule.span ℂ (Set.range lacunaryVec)) {q : ℕ}
    (hq : q ∉ Set.range lacunarySeq) : orthonormalBasis.repr w q = 0 := by
  refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy ↦ by simp [map_add, hx, hy])
    (fun c x _ hx ↦ by simp [map_smul, hx]) hw
  rintro _ ⟨k, rfl⟩
  rw [orthonormalBasis_repr_lacunaryVec, lacunaryCoord_apply_of_not_mem_range k hq]

private lemma scaled_repr_eq_of_mem_span_lacunaryVec {w : DiskBergmanSpace 2}
    (hw : w ∈ Submodule.span ℂ (Set.range lacunaryVec)) (k₁ m₁ m₂ : ℕ) :
    ((m₁ : ℂ) + 1) * orthonormalBasis.repr w (lacunarySeq (Nat.pairEquiv (k₁, m₁))) =
      ((m₂ : ℂ) + 1) * orthonormalBasis.repr w (lacunarySeq (Nat.pairEquiv (k₁, m₂))) := by
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ hx hy ↦ by simp only [map_add, FunLike.coe_add, Pi.add_apply, mul_add, hx, hy])
    (fun c x _ hx ↦ by
      simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      linear_combination c * hx) hw
  rintro _ ⟨k, rfl⟩; rw [orthonormalBasis_repr_lacunaryVec, orthonormalBasis_repr_lacunaryVec]
  by_cases hkk₁ : k = k₁
  · subst hkk₁; rw [lacunaryCoord_apply_eq, lacunaryCoord_apply_eq,
      mul_inv_cancel₀ (by exact_mod_cast (Nat.succ_ne_zero m₁)),
      mul_inv_cancel₀ (by exact_mod_cast (Nat.succ_ne_zero m₂))]
  · rw [lacunaryCoord_apply_of_ne hkk₁, lacunaryCoord_apply_of_ne hkk₁, mul_zero, mul_zero]

private lemma norm_orthonormalBasis_repr_le (v : DiskBergmanSpace 2) (q : ℕ) :
    ‖orthonormalBasis.repr v q‖ ≤ ‖v‖ := by
  rw [orthonormalBasis.repr_apply_apply]
  exact (norm_inner_le_norm _ _).trans_eq (by rw [orthonormalBasis.orthonormal.1 q, one_mul])

private lemma repr_sum_shift_pow_eq_filter_range {S : Finset ℕ} (hS : ∀ d ∈ S, 1 ≤ d)
    {h : ℕ → DiskBergmanSpace 2}
    (hh : ∀ d ∈ S, h d ∈ Submodule.span ℂ (Set.range lacunaryVec))
    {M_bound q : ℕ} (hq_lt : q < lacunarySeq M_bound) :
    orthonormalBasis.repr (∑ d ∈ S, (shift ^ d) (h d)) q =
      ∑ u ∈ (Finset.range M_bound).filter
          (fun u ↦ lacunarySeq u ≤ q ∧ q - lacunarySeq u ∈ S),
        orthonormalBasis.repr ((shift ^ (q - lacunarySeq u)) (h (q - lacunarySeq u))) q := by
  classical
  simp_rw [orthonormalBasis.repr_apply_apply]
  rw [inner_sum]; simp_rw [← orthonormalBasis.repr_apply_apply]
  let U := (Finset.range M_bound).filter fun u ↦ lacunarySeq u ≤ q ∧ q - lacunarySeq u ∈ S
  let φ : ℕ → ℕ := fun u ↦ q - lacunarySeq u
  have hsub : U.image φ ⊆ S := fun d hd ↦ by
    rcases Finset.mem_image.mp hd with ⟨u, hu, rfl⟩; exact (Finset.mem_filter.mp hu).2.2
  have hinj : Set.InjOn φ (U : Set ℕ) := fun u₁ hu₁ u₂ hu₂ heq ↦ by
    have h1 := (Finset.mem_filter.mp hu₁).2.1; have h2 := (Finset.mem_filter.mp hu₂).2.1
    exact strictMono_lacunarySeq.injective (by dsimp [φ] at heq; omega)
  rw [← Finset.sum_subset hsub, Finset.sum_image hinj]
  intro d hdS hdnot; rw [orthonormalBasis_repr_shift_pow]
  split_ifs with hlt
  · rfl
  · have hle : d ≤ q := Nat.le_of_not_lt hlt
    have hnot_mem : q - d ∉ Set.range lacunarySeq := by
      rintro ⟨u, hu⟩; have hd1 := hS d hdS
      have hu_lt : u < M_bound :=
        strictMono_lacunarySeq.lt_iff_lt.mp (by omega : lacunarySeq u < lacunarySeq M_bound)
      have huU : u ∈ U := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hu_lt, by omega, by rwa [show q - lacunarySeq u = d by omega]⟩
      exact hdnot (Finset.mem_image.mpr ⟨u, huU, by dsimp [φ]; omega⟩)
    rw [repr_eq_zero_of_mem_span_lacunaryVec (hh d hdS) hnot_mem, mul_zero]

private def LacunaryEscapeState (S : Finset ℕ) (h : ℕ → DiskBergmanSpace 2) (t q : ℕ) : Prop :=
  1 ≤ t ∧ lacunarySeq t ≤ q ∧ q < 2 * lacunarySeq t ∧
    (1 : ℝ) / 2 < ‖∑ u ∈ (Finset.range t).filter (fun u ↦ q - lacunarySeq u ∈ S),
      orthonormalBasis.repr ((shift ^ (q - lacunarySeq u)) (h (q - lacunarySeq u))) q‖

private lemma lacunaryEscapeState_step {S : Finset ℕ} (hS : ∀ d ∈ S, 1 ≤ d)
    {h : ℕ → DiskBergmanSpace 2}
    (hh : ∀ d ∈ S, h d ∈ Submodule.span ℂ (Set.range lacunaryVec))
    (hy_small : ∀ q ∉ Set.range lacunarySeq,
      ‖orthonormalBasis.repr (∑ d ∈ S, (shift ^ d) (h d)) q‖ < 1 / 2)
    {t q : ℕ} (hP : LacunaryEscapeState S h t q) :
    ∃ t' q' : ℕ, t < t' ∧ LacunaryEscapeState S h t' q' := by
  rcases hP with ⟨ht1, hNt_le, hq_lt2, hsum_gt⟩
  let U : Finset ℕ := (Finset.range t).filter fun u ↦ q - lacunarySeq u ∈ S
  have hex_u : ∃ u ∈ U, 1 / (2 * (t : ℝ)) <
      ‖orthonormalBasis.repr ((shift ^ (q - lacunarySeq u)) (h (q - lacunarySeq u))) q‖ := by
    by_contra hall; push Not at hall
    have hcard : (U.card : ℝ) ≤ (t : ℝ) := by
      exact_mod_cast (Finset.card_filter_le (Finset.range t) _).trans_eq (Finset.card_range t)
    have ht_ne : (t : ℝ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
    have hle : ∑ u ∈ U,
        ‖orthonormalBasis.repr ((shift ^ (q - lacunarySeq u)) (h (q - lacunarySeq u))) q‖ ≤
        1 / 2 := by
      calc
        ∑ u ∈ U, ‖orthonormalBasis.repr ((shift ^ (q - lacunarySeq u)) (h (q - lacunarySeq u))) q‖
            ≤ (U.card : ℝ) * (1 / (2 * (t : ℝ))) := by
              simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hall
        _ ≤ (t : ℝ) * (1 / (2 * (t : ℝ))) := mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 1 / 2 := by field_simp [ht_ne]
    linarith [hsum_gt.trans_le (norm_sum_le _ _)]
  obtain ⟨u, huU, hu_gt⟩ := hex_u
  rcases Finset.mem_filter.mp huU with ⟨hu_r, hd₁_S⟩
  have hu_lt_t : u < t := Finset.mem_range.mp hu_r
  let d₁ : ℕ := q - lacunarySeq u
  have hd₁_ge1 : 1 ≤ d₁ := hS d₁ hd₁_S
  have hNu_lt_Nt : lacunarySeq u < lacunarySeq t := strictMono_lacunarySeq hu_lt_t
  rw [orthonormalBasis_repr_shift_pow d₁ q (h d₁), ite_eq_right (by omega),
    show q - d₁ = lacunarySeq u by omega, norm_mul,
    Complex.norm_of_nonneg (Real.sqrt_nonneg _)] at hu_gt
  have hsqrt_le : Real.sqrt (((lacunarySeq u : ℝ) + 1) / ((q : ℝ) + 1)) ≤
      1 / (8 * ((t : ℝ) + 1) ^ 2) := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' ht1
    have hNu_le_Ns : lacunarySeq u ≤ lacunarySeq s :=
      strictMono_lacunarySeq.monotone (by omega : u ≤ s)
    have hN_rec : lacunarySeq (s + 1) = 64 * (s + 2) ^ 4 * (lacunarySeq s + 1) := rfl
    have hmul := Nat.mul_le_mul_left (64 * (s + 2) ^ 4)
      (by omega : lacunarySeq u + 1 ≤ lacunarySeq s + 1)
    have hcast : ((64 * (s + 2) ^ 4 * (lacunarySeq u + 1) : ℕ) : ℝ) ≤ ((q + 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (by omega)
    push_cast at hcast
    have hdiv_le : ((lacunarySeq u : ℝ) + 1) / ((q : ℝ) + 1) ≤
        (1 / (8 * (((s + 1 : ℕ) : ℝ) + 1) ^ 2)) ^ 2 := by
      rw [div_pow, one_pow, mul_pow, ← pow_mul, show (8 : ℝ) ^ 2 = 64 by norm_num,
        div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast; linarith
    exact (Real.sqrt_le_sqrt hdiv_le).trans_eq (Real.sqrt_sq (by positivity))
  have hhd₁_gt : 4 * ((t : ℝ) + 1) < ‖orthonormalBasis.repr (h d₁) (lacunarySeq u)‖ := by
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
    have h8_pos : (0 : ℝ) < 8 * ((t : ℝ) + 1) ^ 2 := by positivity
    have hmul := mul_lt_mul_of_pos_left
      (hu_gt.trans_le (mul_le_mul_of_nonneg_right hsqrt_le (norm_nonneg _))) h8_pos
    rw [← mul_assoc, mul_one_div_cancel h8_pos.ne', one_mul] at hmul
    have halg : 4 * ((t : ℝ) + 1) ≤ 8 * ((t : ℝ) + 1) ^ 2 * (1 / (2 * (t : ℝ))) := by
      rw [mul_one_div, le_div_iff₀ (by positivity)]; nlinarith
    exact halg.trans_lt hmul
  let k₁ : ℕ := (Nat.pairEquiv.symm u).1
  let m₁ : ℕ := (Nat.pairEquiv.symm u).2
  have hpair_u : Nat.pairEquiv (k₁, m₁) = u := Nat.pairEquiv.apply_symm_apply u
  have hex_m' : ∃ m' ∈ Finset.range (t + 2), t < Nat.pairEquiv (k₁, m') := by
    by_contra hall_le; push Not at hall_le
    have hinj_m : Set.InjOn (fun m' : ℕ ↦ Nat.pairEquiv (k₁, m')) (Finset.range (t + 2) : Set ℕ) :=
      fun a _ b _ hab ↦ (Prod.mk.inj (Nat.pairEquiv.injective hab)).2
    have hsub : (Finset.range (t + 2)).image (fun m' ↦ Nat.pairEquiv (k₁, m')) ⊆
        Finset.range (t + 1) := fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨m', hm', rfl⟩
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hall_le m' hm'))
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj_m, Finset.card_range, Finset.card_range] at hcard_le; omega
  obtain ⟨m', hm'_r, ht_lt_t'⟩ := hex_m'
  let t' : ℕ := Nat.pairEquiv (k₁, m')
  have hhd₁_t' : (8 : ℝ) / 3 < ‖orthonormalBasis.repr (h d₁) (lacunarySeq t')‖ := by
    have hscale := congrArg (‖·‖) (scaled_repr_eq_of_mem_span_lacunaryVec (hh d₁ hd₁_S) k₁ m' m₁)
    rw [norm_mul, norm_mul, hpair_u,
      show ((m' : ℂ) + 1) = (((m' : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      show ((m₁ : ℂ) + 1) = (((m₁ : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_of_nonneg (by positivity), Complex.norm_of_nonneg (by positivity)] at hscale
    have hm₁_ge1 : (1 : ℝ) ≤ (m₁ : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m₁]
    have hm'_le : m' ≤ t + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm'_r)
    have hm'_le_t2 : (m' : ℝ) + 1 ≤ (t : ℝ) + 2 := by exact_mod_cast (by omega : m' + 1 ≤ t + 2)
    have ht_real : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
    refine lt_of_mul_lt_mul_left ?_ (by positivity : (0 : ℝ) ≤ (t : ℝ) + 2)
    calc
      ((t : ℝ) + 2) * (8 / 3 : ℝ) <
          1 * ‖orthonormalBasis.repr (h d₁) (lacunarySeq u)‖ := by linarith
      _ ≤ ((m₁ : ℝ) + 1) * ‖orthonormalBasis.repr (h d₁) (lacunarySeq u)‖ :=
            mul_le_mul_of_nonneg_right hm₁_ge1 (norm_nonneg _)
      _ = ((m' : ℝ) + 1) * ‖orthonormalBasis.repr (h d₁) (lacunarySeq t')‖ := hscale.symm
      _ ≤ ((t : ℝ) + 2) * ‖orthonormalBasis.repr (h d₁) (lacunarySeq t')‖ :=
            mul_le_mul_of_nonneg_right hm'_le_t2 (norm_nonneg _)
  let q' : ℕ := lacunarySeq t' + d₁
  have hd₁_lt_Nt' : d₁ < lacunarySeq t' := by
    have := strictMono_lacunarySeq.monotone (by omega : t + 1 ≤ t')
    have := two_mul_lacunarySeq_lt_succ t; omega
  have hq'_lt2 : q' < 2 * lacunarySeq t' := by omega
  have hq'_lt_succ : q' < lacunarySeq (t' + 1) := hq'_lt2.trans (two_mul_lacunarySeq_lt_succ t')
  have hq'_not_range : q' ∉ Set.range lacunarySeq := by
    rintro ⟨r, hr⟩
    rcases le_or_gt r t' with hle | hgt
    · have := strictMono_lacunarySeq.monotone hle; omega
    · have := strictMono_lacunarySeq.monotone (by omega : t' + 1 ≤ r); omega
  have hy_q'_lt := hy_small q' hq'_not_range
  have hd₁_term_gt : (1 : ℝ) < ‖orthonormalBasis.repr ((shift ^ d₁) (h d₁)) q'‖ := by
    rw [orthonormalBasis_repr_shift_pow d₁ q' (h d₁), ite_eq_right (by omega),
      show q' - d₁ = lacunarySeq t' by omega, norm_mul,
      Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hdiv_ge : (1 : ℝ) / 2 ≤ ((lacunarySeq t' : ℝ) + 1) / ((q' : ℝ) + 1) := by
      rw [div_le_div_iff₀ zero_lt_two (by positivity)]
      have hcast : ((q' + 1 : ℕ) : ℝ) ≤ ((2 * lacunarySeq t' : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      push_cast at hcast; linarith
    have hone_lt : (1 : ℝ) < Real.sqrt (1 / 2) * (8 / 3 : ℝ) := by
      have hsqrt := Real.sqrt_lt_sqrt zero_le_one
        (show (1 : ℝ) < (Real.sqrt (1 / 2) * (8 / 3 : ℝ)) ^ 2 by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num)
      rwa [Real.sqrt_one, Real.sqrt_sq (by positivity)] at hsqrt
    exact hone_lt.trans ((mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hdiv_ge)
      (by norm_num)).trans_lt (mul_lt_mul_of_pos_left hhd₁_t' (Real.sqrt_pos.mpr (by positivity))))
  have hy_decomp := repr_sum_shift_pow_eq_filter_range hS hh hq'_lt_succ
  have hfilter_split :
      (Finset.range (t' + 1)).filter (fun u' ↦ lacunarySeq u' ≤ q' ∧ q' - lacunarySeq u' ∈ S) =
        insert t' ((Finset.range t').filter (fun u' ↦ q' - lacunarySeq u' ∈ S)) := by
    ext u'; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Nat.lt_succ_iff]
    refine ⟨fun ⟨hu'_le, _, hmemS⟩ ↦ hu'_le.eq_or_lt.imp id (fun h ↦ ⟨h, hmemS⟩), ?_⟩
    rintro (rfl | ⟨hlt', hmemS⟩)
    · exact ⟨le_rfl, by omega, by rwa [show q' - lacunarySeq t' = d₁ by omega]⟩
    · have := strictMono_lacunarySeq hlt'; exact ⟨hlt'.le, by omega, hmemS⟩
  have ht'_not_mem : t' ∉ (Finset.range t').filter (fun u' ↦ q' - lacunarySeq u' ∈ S) :=
    fun hm ↦ (lt_irrefl t') (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)
  rw [hfilter_split, Finset.sum_insert ht'_not_mem,
    show q' - lacunarySeq t' = d₁ by omega] at hy_decomp
  refine ⟨t', q', ht_lt_t', by omega, by omega, hq'_lt2, ?_⟩
  let rem := ∑ u' ∈ (Finset.range t').filter (fun u' ↦ q' - lacunarySeq u' ∈ S),
    orthonormalBasis.repr ((shift ^ (q' - lacunarySeq u')) (h (q' - lacunarySeq u'))) q'
  have htri_y : ‖orthonormalBasis.repr ((shift ^ d₁) (h d₁)) q'‖ ≤
      ‖orthonormalBasis.repr (∑ d ∈ S, (shift ^ d) (h d)) q'‖ + ‖rem‖ := by
    rw [hy_decomp]
    simpa [add_sub_cancel_right] using
      norm_sub_le (orthonormalBasis.repr ((shift ^ d₁) (h d₁)) q' + rem) rem
  linarith

private lemma half_le_norm_lacunary_sub_shifted {F S : Finset ℕ} {c : ℕ → ℂ} {k₀ : ℕ}
    (hk₀ : k₀ ∈ F) (hc₀ : c k₀ = 1) (hS : ∀ d ∈ S, 1 ≤ d) {h : ℕ → DiskBergmanSpace 2}
    (hh : ∀ d ∈ S, h d ∈ Submodule.span ℂ (Set.range lacunaryVec)) :
    (1 : ℝ) / 2 ≤ ‖(∑ k ∈ F, c k • lacunaryVec k) - ∑ d ∈ S, (shift ^ d) (h d)‖ := by
  classical
  let g : DiskBergmanSpace 2 := ∑ k ∈ F, c k • lacunaryVec k
  let y : DiskBergmanSpace 2 := ∑ d ∈ S, (shift ^ d) (h d)
  by_contra hlt; push Not at hlt
  have hg_span : g ∈ Submodule.span ℂ (Set.range lacunaryVec) :=
    Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  have hcoord_lt : ∀ q : ℕ, ‖orthonormalBasis.repr g q - orthonormalBasis.repr y q‖ < 1 / 2 :=
    fun q ↦ by
      have hle := norm_orthonormalBasis_repr_le (g - y) q
      rw [orthonormalBasis.repr_apply_apply, inner_sub_right, ← orthonormalBasis.repr_apply_apply,
        ← orthonormalBasis.repr_apply_apply] at hle
      exact hle.trans_lt hlt
  have hy_small : ∀ q ∉ Set.range lacunarySeq, ‖orthonormalBasis.repr y q‖ < 1 / 2 := fun q hq ↦ by
    have hc_lt := hcoord_lt q
    rwa [repr_eq_zero_of_mem_span_lacunaryVec hg_span hq, zero_sub, norm_neg] at hc_lt
  have hno_P : ∀ K t q : ℕ, S.sup id + 1 - t ≤ K → ¬ LacunaryEscapeState S h t q := by
    intro K; induction K with
    | zero =>
      rintro t q hK ⟨ht1, hNt_le, _, hsum_gt⟩
      have hempty : (Finset.range t).filter (fun u ↦ q - lacunarySeq u ∈ S) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro u hu hmemS
        have hu_lt : u < t := Finset.mem_range.mp hu
        obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' ht1
        have := strictMono_lacunarySeq.monotone (by omega : u ≤ s)
        have := lacunarySeq_add_lt_succ s
        have hle_sup : q - lacunarySeq u ≤ S.sup id := Finset.le_sup (f := id) hmemS
        omega
      rw [hempty, Finset.sum_empty, norm_zero] at hsum_gt; linarith
    | succ K ih =>
      intro t q hK hP
      by_cases hzero : S.sup id + 1 - t = 0
      · exact ih t q (by omega) hP
      · obtain ⟨t', q', htt', hP'⟩ := lacunaryEscapeState_step hS hh hy_small hP
        exact ih t' q' (by omega) hP'
  let t₀ : ℕ := Nat.pairEquiv (k₀, 0)
  have hg_t₀ : orthonormalBasis.repr g (lacunarySeq t₀) = 1 := by
    rw [orthonormalBasis.repr_apply_apply, inner_sum]
    have hcongr : ∑ k ∈ F, ⟪orthonormalBasis (lacunarySeq t₀), c k • lacunaryVec k⟫_ℂ =
        ∑ k ∈ F, if k = k₀ then 1 else 0 := Finset.sum_congr rfl fun k _ ↦ by
      rw [inner_smul_right, ← orthonormalBasis.repr_apply_apply, orthonormalBasis_repr_lacunaryVec]
      by_cases hkk₀ : k = k₀
      · subst hkk₀; rw [ite_eq_left rfl, hc₀, one_mul]
        simpa [t₀] using lacunaryCoord_apply_eq k 0
      · rw [ite_eq_right hkk₀, lacunaryCoord_apply_of_ne hkk₀ 0, mul_zero]
    rw [hcongr, Finset.sum_ite_eq' F k₀, ite_eq_left hk₀]
  have hy_t₀_gt : (1 : ℝ) / 2 < ‖orthonormalBasis.repr y (lacunarySeq t₀)‖ := by
    have hc_lt := hcoord_lt (lacunarySeq t₀)
    have htri := norm_le_norm_sub_add (orthonormalBasis.repr g (lacunarySeq t₀))
      (orthonormalBasis.repr y (lacunarySeq t₀))
    rw [hg_t₀] at hc_lt htri; rw [norm_one] at htri; linarith
  rcases Nat.eq_zero_or_pos t₀ with ht₀0 | ht₀_pos
  · have hy0 : orthonormalBasis.repr y (lacunarySeq 0) = 0 := by
      rw [repr_sum_shift_pow_eq_filter_range hS hh (strictMono_lacunarySeq zero_lt_one)]
      have hempty : (Finset.range 1).filter
          (fun u ↦ lacunarySeq u ≤ lacunarySeq 0 ∧ lacunarySeq 0 - lacunarySeq u ∈ S) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro u hu ⟨_, hmemS⟩
        have hu0 : u = 0 := Nat.lt_one_iff.mp (Finset.mem_range.mp hu)
        subst hu0; rw [Nat.sub_self] at hmemS; exact absurd (hS 0 hmemS) (by omega)
      rw [hempty, Finset.sum_empty]
    rw [ht₀0, hy0, norm_zero] at hy_t₀_gt; linarith
  · refine hno_P (S.sup id + 1 - t₀) t₀ (lacunarySeq t₀) le_rfl ⟨ht₀_pos, le_rfl, ?_, ?_⟩
    · have := one_le_lacunarySeq t₀; omega
    · have hdecomp := repr_sum_shift_pow_eq_filter_range hS hh
        (strictMono_lacunarySeq (Nat.lt_succ_self t₀))
      have hfilter_eq : (Finset.range (t₀ + 1)).filter
          (fun u ↦ lacunarySeq u ≤ lacunarySeq t₀ ∧ lacunarySeq t₀ - lacunarySeq u ∈ S) =
          (Finset.range t₀).filter (fun u ↦ lacunarySeq t₀ - lacunarySeq u ∈ S) := by
        ext u; simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
        refine ⟨fun ⟨hu_le, _, hmemS⟩ ↦ ?_,
          fun ⟨hlt', hmemS⟩ ↦ ⟨hlt'.le, (strictMono_lacunarySeq hlt').le, hmemS⟩⟩
        rcases hu_le.eq_or_lt with rfl | hlt'
        · rw [Nat.sub_self] at hmemS; exact absurd (hS 0 hmemS) (by omega)
        · exact ⟨hlt', hmemS⟩
      rw [hfilter_eq] at hdecomp
      dsimp only [y] at hy_t₀_gt
      rwa [hdecomp] at hy_t₀_gt

private def lacunaryGenSet (r : ℕ) : Set (DiskBergmanSpace 2) :=
  {v | ∃ (d k : ℕ), r ≤ k ∧ v = (shift ^ d) (lacunaryVec k)}

private def lacunarySubmodule (r : ℕ) : Submodule ℂ (DiskBergmanSpace 2) :=
  (Submodule.span ℂ (lacunaryGenSet r)).topologicalClosure

private def shiftedLacunarySubmodule : Submodule ℂ (DiskBergmanSpace 2) :=
  Submodule.span ℂ {v | ∃ (d k : ℕ), 1 ≤ d ∧ v = (shift ^ d) (lacunaryVec k)}

private lemma sum_subset_ite_eq {E : Type*} [AddCommMonoid E] {A B : Finset ℕ} (hAB : A ⊆ B)
    (g : ℕ → E) : ∑ x ∈ B, (if x ∈ A then g x else 0) = ∑ x ∈ A, g x :=
  ((Finset.sum_congr rfl fun x hx ↦ by rw [ite_eq_left hx]).trans
    (Finset.sum_subset hAB fun x _ hx ↦ by rw [ite_eq_right hx])).symm

private lemma mem_shiftedLacunarySubmodule_decomp {y : DiskBergmanSpace 2}
    (hy : y ∈ shiftedLacunarySubmodule) :
    ∃ (S : Finset ℕ) (h : ℕ → DiskBergmanSpace 2), (∀ d ∈ S, 1 ≤ d) ∧
      (∀ d ∈ S, h d ∈ Submodule.span ℂ (Set.range lacunaryVec)) ∧
      y = ∑ d ∈ S, (shift ^ d) (h d) := by
  classical
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨d, k, hd1, rfl⟩
    refine ⟨{d}, fun _ ↦ lacunaryVec k, ?_, fun _ _ ↦ Submodule.subset_span ⟨k, rfl⟩, by simp⟩
    intro j hj; rwa [Finset.mem_singleton.mp hj]
  · exact ⟨∅, fun _ ↦ 0, by simp, by simp, by simp⟩
  · rintro x y _ _ ⟨S₁, h₁, hS₁, hh₁, rfl⟩ ⟨S₂, h₂, hS₂, hh₂, rfl⟩
    refine ⟨S₁ ∪ S₂, fun d ↦ (if d ∈ S₁ then h₁ d else 0) + (if d ∈ S₂ then h₂ d else 0),
      fun d hd ↦ (Finset.mem_union.mp hd).elim (hS₁ d) (hS₂ d),
      fun d _ ↦ Submodule.add_mem _
        (by split_ifs with h <;> [exact hh₁ d h; exact Submodule.zero_mem _])
        (by split_ifs with h <;> [exact hh₂ d h; exact Submodule.zero_mem _]), ?_⟩
    simp_rw [map_add, Finset.sum_add_distrib, apply_ite ⇑(shift ^ _), map_zero,
      sum_subset_ite_eq Finset.subset_union_left, sum_subset_ite_eq Finset.subset_union_right]
  · rintro a x _ ⟨S, h, hS, hh, rfl⟩
    refine ⟨S, fun d ↦ a • h d, hS, fun d hd ↦ Submodule.smul_mem _ a (hh d hd), ?_⟩
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun d _ ↦ (map_smul _ _ _).symm

private lemma span_lacunaryGenSet_decomp {r : ℕ} {z : DiskBergmanSpace 2}
    (hz : z ∈ Submodule.span ℂ (lacunaryGenSet r)) :
    ∃ (F₀ : Finset ℕ) (c₀ : ℕ → ℂ) (y : DiskBergmanSpace 2),
      (∀ k ∈ F₀, r ≤ k) ∧ y ∈ shiftedLacunarySubmodule ∧
        z = (∑ k ∈ F₀, c₀ k • lacunaryVec k) + y := by
  classical
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨d, k, hrk, rfl⟩
    cases d with
    | zero =>
      refine ⟨{k}, fun _ ↦ 1, 0, ?_, Submodule.zero_mem _, by simp [one_apply_eq_self]⟩
      intro j hj; rwa [Finset.mem_singleton.mp hj]
    | succ d =>
      exact ⟨∅, fun _ ↦ 0, (shift ^ (d + 1)) (lacunaryVec k), by simp,
        Submodule.subset_span ⟨d + 1, k, by omega, rfl⟩, by simp⟩
  · exact ⟨∅, fun _ ↦ 0, 0, by simp, Submodule.zero_mem _, by simp⟩
  · rintro x y _ _ ⟨F₁, c₁, y₁, hF₁, hy₁, rfl⟩ ⟨F₂, c₂, y₂, hF₂, hy₂, rfl⟩
    refine ⟨F₁ ∪ F₂, fun k ↦ (if k ∈ F₁ then c₁ k else 0) + (if k ∈ F₂ then c₂ k else 0),
      y₁ + y₂, fun k hk ↦ (Finset.mem_union.mp hk).elim (hF₁ k) (hF₂ k),
      Submodule.add_mem _ hy₁ hy₂, ?_⟩
    simp_rw [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul,
      sum_subset_ite_eq Finset.subset_union_left, sum_subset_ite_eq Finset.subset_union_right]
    abel
  · rintro a x _ ⟨F₀, c₀, y, hF₀, hy, rfl⟩
    refine ⟨F₀, fun k ↦ a * c₀ k, a • y, hF₀, Submodule.smul_mem _ a hy, ?_⟩
    rw [smul_add, Finset.smul_sum]; congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul]

private lemma linearIndependent_proj_lacunaryVec (r : ℕ)
    (hclosed : IsClosed (lacunarySubmodule r : Set (DiskBergmanSpace 2)))
    (hinv : (lacunarySubmodule r).map shift.toLinearMap ≤ lacunarySubmodule r) :
    let Wr := shift.wanderingSubmodule (lacunarySubmodule r)
    let _ : CompleteSpace ↥Wr := (shift.isClosed_wanderingSubmodule hclosed).completeSpace_coe
    LinearIndependent ℂ (fun j : ℕ ↦ Wr.orthogonalProjectionOnto (lacunaryVec (r + j))) := by
  classical
  let Wr : Submodule ℂ (DiskBergmanSpace 2) := shift.wanderingSubmodule (lacunarySubmodule r)
  let : CompleteSpace ↥Wr := (shift.isClosed_wanderingSubmodule hclosed).completeSpace_coe
  rw [linearIndependent_iff']
  intro s c hsum j₀ hj₀
  by_contra hcj₀
  let x : DiskBergmanSpace 2 := ∑ j ∈ s, ((c j₀)⁻¹ * c j) • lacunaryVec (r + j)
  have hx_mem : x ∈ lacunarySubmodule r :=
    Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ <|
      Submodule.le_topologicalClosure _ <|
        Submodule.subset_span ⟨0, r + j, by omega, by simp [one_apply_eq_self]⟩
  have hx_proj : Wr.orthogonalProjectionOnto x = 0 := by
    dsimp only [x]; rw [map_sum]
    have heq : (∑ j ∈ s, Wr.orthogonalProjectionOnto (((c j₀)⁻¹ * c j) • lacunaryVec (r + j))) =
        (c j₀)⁻¹ • ∑ j ∈ s, c j • Wr.orthogonalProjectionOnto (lacunaryVec (r + j)) := by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, mul_smul]
    rw [heq, hsum, smul_zero]
  have hx_orth : x ∈ Wrᗮ := Submodule.orthogonalProjectionOnto_eq_zero_iff.mp hx_proj
  have hsplit := shift.wanderingSubmodule_sup_map_eq
    (inv_pos.mpr (Real.sqrt_pos.mpr zero_lt_two))
    one_div_sqrt_two_mul_norm_le_norm_shift hclosed hinv
  have hx_map : x ∈ (lacunarySubmodule r).map shift.toLinearMap := by
    rcases Submodule.mem_sup.mp (hsplit ▸ hx_mem) with ⟨u, hu, v, hv, hxeq⟩
    have hv_orth : v ∈ Wrᗮ := Submodule.mem_orthogonal _ _ |>.mpr fun w hw ↦
      shift.inner_eq_zero_of_mem_wanderingSubmodule_of_mem_map hw hv
    have hu_orth : u ∈ Wrᗮ := by
      have hsub := Submodule.sub_mem _ (hxeq ▸ hx_orth) hv_orth
      rwa [add_sub_cancel_right] at hsub
    have hu0 : u = 0 := by
      have hmem : u ∈ Wr ⊓ Wrᗮ := ⟨hu, hu_orth⟩
      rwa [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hmem
    rwa [← hxeq, hu0, zero_add]
  rcases hx_map with ⟨m, hm, hm_eq⟩
  change shift m = x at hm_eq
  have hm_cl : m ∈ closure (Submodule.span ℂ (lacunaryGenSet r) : Set _) := by
    rwa [← Submodule.topologicalClosure_coe]
  have hmap_sub : (Submodule.span ℂ (lacunaryGenSet r)).map shift.toLinearMap ≤
      shiftedLacunarySubmodule := by
    rw [Submodule.map_span_le]
    rintro _ ⟨d, k, _, rfl⟩
    exact Submodule.subset_span ⟨d + 1, k, by omega, by rw [pow_succ']; rfl⟩
  have hshift_cl : x ∈ closure (shiftedLacunarySubmodule : Set _) := by
    rw [← hm_eq]
    exact closure_mono hmap_sub
      (image_closure_subset_closure_image shift.continuous ⟨m, hm_cl, rfl⟩)
  obtain ⟨y, hy, hdist⟩ := Metric.mem_closure_iff.mp hshift_cl (1 / 2) (by norm_num)
  obtain ⟨S', h', hS', hh', rfl⟩ := mem_shiftedLacunarySubmodule_decomp hy
  let F_x : Finset ℕ := s.image (r + ·)
  let c_x : ℕ → ℂ := fun k ↦ if r ≤ k ∧ k - r ∈ s then (c j₀)⁻¹ * c (k - r) else 0
  have hx_eq : x = ∑ k ∈ F_x, c_x k • lacunaryVec k := by
    dsimp only [x, F_x, c_x]
    rw [Finset.sum_image (fun a _ b _ hab ↦ by omega)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hcond : r ≤ r + j ∧ (r + j) - r ∈ s := ⟨by omega, by rwa [Nat.add_sub_cancel_left]⟩
    rw [ite_eq_left hcond, Nat.add_sub_cancel_left]
  have hcj₀_val : c_x (r + j₀) = 1 := by
    dsimp only [c_x]
    have hcond : r ≤ r + j₀ ∧ (r + j₀) - r ∈ s := ⟨by omega, by rwa [Nat.add_sub_cancel_left]⟩
    rw [ite_eq_left hcond, Nat.add_sub_cancel_left, inv_mul_cancel₀ hcj₀]
  have hge := half_le_norm_lacunary_sub_shifted (k₀ := r + j₀)
    (Finset.mem_image.mpr ⟨j₀, hj₀, rfl⟩) hcj₀_val hS' hh'
  rw [← hx_eq] at hge
  rw [dist_eq_norm] at hdist
  linarith

/-- **Lacunary infinite-index invariant subspace chain for the Bergman shift**:
there exists a sequence `(M r)` of closed `shift`-invariant subspaces of `DiskBergmanSpace 2`
such that `M (r + 1) < M r` and `shift.wanderingSubmodule (M r)` is infinite-dimensional for every
`r : ℕ`. -/
theorem exists_infinite_wandering_chain :
    ∃ M : ℕ → Submodule ℂ (DiskBergmanSpace 2),
      ∀ r : ℕ,
        IsClosed (M r : Set (DiskBergmanSpace 2)) ∧
          (M r).map shift.toLinearMap ≤ M r ∧
          M (r + 1) < M r ∧
          ¬ FiniteDimensional ℂ ↥(shift.wanderingSubmodule (M r)) := by
  classical
  refine ⟨lacunarySubmodule, fun r ↦ ?_⟩
  have hclosed : IsClosed (lacunarySubmodule r : Set (DiskBergmanSpace 2)) :=
    Submodule.isClosed_topologicalClosure _
  have hspan_inv : (Submodule.span ℂ (lacunaryGenSet r)).map shift.toLinearMap ≤
      Submodule.span ℂ (lacunaryGenSet r) := by
    rw [Submodule.map_span_le]
    rintro _ ⟨d, k, hrk, rfl⟩
    exact Submodule.subset_span ⟨d + 1, k, hrk, by rw [pow_succ']; rfl⟩
  have hinv : (lacunarySubmodule r).map shift.toLinearMap ≤ lacunarySubmodule r := by
    rw [lacunarySubmodule, Submodule.map_le_iff_le_comap]
    refine (Submodule.span ℂ (lacunaryGenSet r)).topologicalClosure_minimal ?_
      (hclosed.preimage shift.continuous)
    rw [← Submodule.map_le_iff_le_comap]
    exact hspan_inv.trans (Submodule.le_topologicalClosure _)
  have hmono : lacunarySubmodule (r + 1) ≤ lacunarySubmodule r :=
    Submodule.topologicalClosure_mono <| Submodule.span_mono fun _ ⟨d, k, hrk, h⟩ ↦
      ⟨d, k, by omega, h⟩
  have hfr_mem : lacunaryVec r ∈ lacunarySubmodule r :=
    Submodule.le_topologicalClosure _ <|
      Submodule.subset_span ⟨0, r, le_rfl, by simp [one_apply_eq_self]⟩
  have hfr_not_mem : lacunaryVec r ∉ lacunarySubmodule (r + 1) := fun hmem ↦ by
    have hcl : lacunaryVec r ∈ closure (Submodule.span ℂ (lacunaryGenSet (r + 1)) : Set _) := by
      rwa [← Submodule.topologicalClosure_coe]
    obtain ⟨z, hz, hdist⟩ := Metric.mem_closure_iff.mp hcl (1 / 2) (by norm_num)
    obtain ⟨F₀, c₀, y, hF₀, hy, rfl⟩ := span_lacunaryGenSet_decomp hz
    obtain ⟨S, h, hS, hh, rfl⟩ := mem_shiftedLacunarySubmodule_decomp hy
    have hr_not_F₀ : r ∉ F₀ := fun hrF ↦ by have := hF₀ r hrF; omega
    let F : Finset ℕ := insert r F₀
    let c : ℕ → ℂ := fun k ↦ if k = r then 1 else -c₀ k
    have hcr : c r = 1 := ite_eq_left rfl
    have hg_eq : ∑ k ∈ F, c k • lacunaryVec k =
        lacunaryVec r - ∑ k ∈ F₀, c₀ k • lacunaryVec k := by
      rw [Finset.sum_insert hr_not_F₀, hcr, one_smul]
      have hsub_sum : ∑ k ∈ F₀, c k • lacunaryVec k = -∑ k ∈ F₀, c₀ k • lacunaryVec k := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k hk ↦ by
          dsimp only [c]; rw [ite_eq_right (fun heq : k = r ↦ hr_not_F₀ (heq ▸ hk)), neg_smul]
      rw [hsub_sum, sub_eq_add_neg]
    have hge := half_le_norm_lacunary_sub_shifted (Finset.mem_insert_self r F₀) hcr hS hh
    rw [hg_eq, sub_sub] at hge
    rw [dist_eq_norm] at hdist
    linarith
  have hli := linearIndependent_proj_lacunaryVec r hclosed hinv
  let Wr : Submodule ℂ (DiskBergmanSpace 2) := shift.wanderingSubmodule (lacunarySubmodule r)
  let : CompleteSpace ↥Wr := (shift.isClosed_wanderingSubmodule hclosed).completeSpace_coe
  have hinf : ¬ FiniteDimensional ℂ ↥Wr := fun hfin ↦ by
    let : FiniteDimensional ℂ ↥Wr := hfin
    exact Infinite.not_finite hli.finite
  exact ⟨hclosed, hinv, lt_of_le_of_ne hmono (fun heq ↦ hfr_not_mem (heq ▸ hfr_mem)), hinf⟩

end DiskBergmanSpace

end Complex
