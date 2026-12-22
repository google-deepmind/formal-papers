module

public import PaperLib.Analysis.UnboundedOperator.PositiveSqrt
public import Mathlib.Analysis.InnerProductSpace.l2Space
import PaperLib.Analysis.UnboundedOperator.Friedrichs
import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Unbounded Real-Diagonal Operators on $\ell^2$ and Strict Domain Separation

This module develops bounded and unbounded real-diagonal multiplication operators on the Hilbert
space `lp (fun _ : ι ↦ 𝕜) 2` over any `[RCLike 𝕜]` scalar field under standard Lean axioms.

## Main declarations

* `LinearPMap.lpDiagCLM`: bounded diagonal multiplication operator on `lp (fun _ : ι ↦ 𝕜) 2`
  for a uniformly bounded real multiplier `w : ι → ℝ`, together with self-adjointness,
  Loewner nonnegativity, and composition identities.
* `LinearPMap.lpRealDiagOp`: unbounded diagonal multiplication operator `(A f)_i = d_i f_i` with
  maximal $\ell^2$ domain `{f | Memℓp (fun i ↦ (d i : 𝕜) * f i) 2}`.
* `LinearPMap.isSelfAdjoint_lpRealDiagOp`, `LinearPMap.hasLowerBound_lpRealDiagOp`:
  self-adjointness and lower-bound verification for real diagonals bounded below.
* `LinearPMap.posDefInv_lpRealDiagOp`, `LinearPMap.posDefInvSqrt_lpRealDiagOp`,
  `LinearPMap.mem_posDefSqrt_lpRealDiagOp_domain_iff`: explicit formulas for `A⁻¹`, `A^{-1/2}`,
  and `D(A^{1/2})`.
* `LinearPMap.lpRealDiagOp_strict_domain_separation`,
  `LinearPMap.nat_lpRealDiagOp_strict_domain_separation`,
  `LinearPMap.nat_succ_lpRealDiagOp_strict_domain_separation`: strict domain separation
  `D(A) < D(A^{1/2}) < ⊤` whenever `d` is bounded below by `α > 0` and unbounded above.

## References

* Nana Dikhaminjia, Jemal Rogava, Mikheil Tsiklauri, *Parallel Type Decomposition Scheme for
  Quasi-Linear Abstract Hyperbolic Equation*, arXiv:2202.12381 (2022) (source licensed under CC
  BY 4.0).
-/

public section

open scoped InnerProductSpace ENNReal

namespace LinearPMap

section LpDiagCLM

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*}

private lemma memℓp_ofReal_mul {w : ι → ℝ} {C : ℝ} (hw : ∀ i, |w i| ≤ C)
    (f : lp (fun _ : ι ↦ 𝕜) 2) :
    Memℓp (fun i ↦ (w i : 𝕜) * f i) 2 := by
  refine Memℓp.mono' (g := fun i ↦ ((max C 0 : ℝ) : 𝕜) * f i) ?_ ?_
  · have hsmul : (fun i ↦ ((max C 0 : ℝ) : 𝕜) * f i) =
        (((max C 0 : ℝ) : 𝕜) • (f : ∀ i, 𝕜)) := by
      ext i
      simp
    rw [hsmul]
    exact f.memℓp.const_smul ((max C 0 : ℝ) : 𝕜)
  · intro i
    rw [norm_mul, norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal,
      abs_of_nonneg (le_max_right C 0)]
    exact mul_le_mul_of_nonneg_right ((hw i).trans (le_max_left C 0)) (norm_nonneg (f i))

private lemma lp_norm_sq_eq_tsum (f : lp (fun _ : ι ↦ 𝕜) 2) :
    ‖f‖ ^ 2 = ∑' i, ‖f i‖ ^ 2 := by
  have h1 : ‖f‖ ^ 2 = RCLike.re ⟪f, f⟫_𝕜 := (inner_self_eq_norm_sq (𝕜 := 𝕜) f).symm
  rw [h1, lp.inner_eq_tsum]
  have hhas : HasSum (fun i ↦ ⟪f i, f i⟫_𝕜) (∑' i, ⟪f i, f i⟫_𝕜) :=
    (lp.summable_inner f f).hasSum
  have hre : HasSum (fun i ↦ RCLike.re ⟪f i, f i⟫_𝕜) (RCLike.re (∑' i, ⟪f i, f i⟫_𝕜)) :=
    hhas.map (RCLike.reLm (K := 𝕜)) (RCLike.continuous_re (K := 𝕜))
  rw [← hre.tsum_eq]
  refine tsum_congr fun i ↦ ?_
  exact inner_self_eq_norm_sq (𝕜 := 𝕜) (f i)

private lemma summable_norm_sq_lp (f : lp (fun _ : ι ↦ 𝕜) 2) :
    Summable fun i ↦ ‖f i‖ ^ 2 := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hs := (memℓp_gen_iff hp).mp f.memℓp
  simpa using hs

private noncomputable def lpDiagLinearMap (w : ι → ℝ) {C : ℝ} (hw : ∀ i, |w i| ≤ C) :
    lp (fun _ : ι ↦ 𝕜) 2 →ₗ[𝕜] lp (fun _ : ι ↦ 𝕜) 2 where
  toFun f := ⟨fun i ↦ (w i : 𝕜) * f i, memℓp_ofReal_mul hw f⟩
  map_add' f g := by
    ext i
    simp [mul_add]
  map_smul' c f := by
    ext i
    simp [mul_left_comm]

/-- Bounded diagonal multiplication operator `(lpDiagCLM w hw f) i = (w i : 𝕜) * f i` on
`lp (fun _ : ι ↦ 𝕜) 2` for a uniformly bounded multiplier `w : ι → ℝ`. -/
noncomputable def lpDiagCLM (w : ι → ℝ) {C : ℝ} (hw : ∀ i, |w i| ≤ C) :
    lp (fun _ : ι ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ι ↦ 𝕜) 2 :=
  (lpDiagLinearMap w hw).mkContinuous (max C 0) fun f ↦ by
    have hC : 0 ≤ max C 0 := le_max_right C 0
    have hsq : ‖lpDiagLinearMap w hw f‖ ^ 2 ≤ (max C 0 * ‖f‖) ^ 2 := by
      rw [lp_norm_sq_eq_tsum, mul_pow, lp_norm_sq_eq_tsum, ← tsum_mul_left]
      have hsL : Summable fun i ↦ ‖lpDiagLinearMap w hw f i‖ ^ 2 :=
        summable_norm_sq_lp (lpDiagLinearMap w hw f)
      have hsR : Summable fun i ↦ max C 0 ^ 2 * ‖f i‖ ^ 2 :=
        (summable_norm_sq_lp f).mul_left (max C 0 ^ 2)
      refine hsL.tsum_le_tsum (fun i ↦ ?_) hsR
      change ‖(w i : 𝕜) * f i‖ ^ 2 ≤ max C 0 ^ 2 * ‖f i‖ ^ 2
      rw [norm_mul, RCLike.norm_ofReal, mul_pow]
      have hw_sq : |w i| ^ 2 ≤ max C 0 ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) ((hw i).trans (le_max_left C 0)) 2
      exact mul_le_mul_of_nonneg_right hw_sq (sq_nonneg _)
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp hsq

@[simp]
theorem lpDiagCLM_apply (w : ι → ℝ) {C : ℝ} (hw : ∀ i, |w i| ≤ C)
    (f : lp (fun _ : ι ↦ 𝕜) 2) (i : ι) :
    lpDiagCLM w hw f i = (w i : 𝕜) * f i := by
  rfl

/-- `lpDiagCLM w hw` is self-adjoint for any bounded real multiplier `w`. -/
theorem isSelfAdjoint_lpDiagCLM (w : ι → ℝ) {C : ℝ} (hw : ∀ i, |w i| ≤ C) :
    IsSelfAdjoint (lpDiagCLM (𝕜 := 𝕜) w hw) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun i ↦ ?_
  change ⟪lpDiagCLM w hw f i, g i⟫_𝕜 = ⟪f i, lpDiagCLM w hw g i⟫_𝕜
  rw [lpDiagCLM_apply, lpDiagCLM_apply]
  change ⟪(w i : 𝕜) • f i, g i⟫_𝕜 = ⟪f i, (w i : 𝕜) • g i⟫_𝕜
  rw [inner_smul_left, inner_smul_right, RCLike.conj_ofReal]

/-- `lpDiagCLM w hw` is nonnegative in the Loewner order when `∀ i, 0 ≤ w i`. -/
theorem lpDiagCLM_nonneg {w : ι → ℝ} {C : ℝ} (hw : ∀ i, |w i| ≤ C) (hw0 : ∀ i, 0 ≤ w i) :
    0 ≤ lpDiagCLM (𝕜 := 𝕜) w hw := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def]
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (isSelfAdjoint_lpDiagCLM w hw), fun f ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, lp.inner_eq_tsum]
  have hhas : HasSum (fun i ↦ ⟪lpDiagCLM w hw f i, f i⟫_𝕜)
      (∑' i, ⟪lpDiagCLM w hw f i, f i⟫_𝕜) :=
    (lp.summable_inner (lpDiagCLM w hw f) f).hasSum
  have hre : HasSum (fun i ↦ RCLike.re ⟪lpDiagCLM w hw f i, f i⟫_𝕜)
      (RCLike.re (∑' i, ⟪lpDiagCLM w hw f i, f i⟫_𝕜)) :=
    hhas.map (RCLike.reLm (K := 𝕜)) (RCLike.continuous_re (K := 𝕜))
  rw [← hre.tsum_eq]
  refine tsum_nonneg fun i ↦ ?_
  have hlhs : lpDiagCLM w hw f i = (w i : 𝕜) * f i := rfl
  rw [hlhs]
  change 0 ≤ RCLike.re ⟪(w i : 𝕜) • f i, f i⟫_𝕜
  rw [inner_smul_left, RCLike.conj_ofReal, RCLike.re_ofReal_mul, inner_self_eq_norm_sq (𝕜 := 𝕜)]
  exact mul_nonneg (hw0 i) (sq_nonneg _)

/-- Composition of two diagonal multiplication operators multiplies their symbols pointwise. -/
theorem lpDiagCLM_comp_lpDiagCLM {u v : ι → ℝ} {C₁ C₂ : ℝ} (hu : ∀ i, |u i| ≤ C₁)
    (hv : ∀ i, |v i| ≤ C₂) :
    lpDiagCLM (𝕜 := 𝕜) u hu ∘L lpDiagCLM (𝕜 := 𝕜) v hv =
      lpDiagCLM (𝕜 := 𝕜) (fun i ↦ u i * v i) (C := max C₁ 0 * max C₂ 0)
        (fun i ↦ by
          rw [abs_mul]
          exact mul_le_mul ((hu i).trans (le_max_left C₁ 0))
            ((hv i).trans (le_max_left C₂ 0)) (abs_nonneg _) (le_max_right C₁ 0)) := by
  ext f i
  simp [ContinuousLinearMap.comp_apply, lpDiagCLM_apply, mul_assoc]

end LpDiagCLM

section LpRealDiagOp

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*}

/-- Unbounded real-diagonal multiplication operator `(A f)_i = (d i : 𝕜) * f i` on
`lp (fun _ : ι ↦ 𝕜) 2` with maximal domain `{f | Memℓp (fun i ↦ (d i : 𝕜) * f i) 2}`. -/
noncomputable def lpRealDiagOp (d : ι → ℝ) :
    lp (fun _ : ι ↦ 𝕜) 2 →ₗ.[𝕜] lp (fun _ : ι ↦ 𝕜) 2 where
  domain :=
    { carrier := {f | Memℓp (fun i ↦ (d i : 𝕜) * f i) 2}
      zero_mem' := by
        change Memℓp (fun i ↦ (d i : 𝕜) * (0 : lp (fun _ : ι ↦ 𝕜) 2) i) 2
        simpa using (zero_mem_ℓp' (α := ι) (E := fun _ ↦ 𝕜) (p := 2))
      add_mem' := fun {f g} hf hg ↦ by
        change Memℓp (fun i ↦ (d i : 𝕜) * (f + g) i) 2
        have hadd : (fun i ↦ (d i : 𝕜) * (f + g) i) =
            (fun i ↦ (d i : 𝕜) * f i) + (fun i ↦ (d i : 𝕜) * g i) := by
          ext i
          simp [mul_add]
        rw [hadd]
        exact hf.add hg
      smul_mem' := fun c {f} hf ↦ by
        change Memℓp (fun i ↦ (d i : 𝕜) * (c • f) i) 2
        have hsmul : (fun i ↦ (d i : 𝕜) * (c • f) i) = c • (fun i ↦ (d i : 𝕜) * f i) := by
          ext i
          simp [mul_left_comm]
        rw [hsmul]
        exact hf.const_smul c }
  toFun :=
    { toFun := fun u ↦ ⟨fun i ↦ (d i : 𝕜) * (u : lp (fun _ : ι ↦ 𝕜) 2) i, u.property⟩
      map_add' := fun u v ↦ by
        ext i
        change (d i : 𝕜) * (u + v : lp (fun _ : ι ↦ 𝕜) 2) i = _
        simp [mul_add]
      map_smul' := fun c u ↦ by
        ext i
        change (d i : 𝕜) * (c • (u : lp (fun _ : ι ↦ 𝕜) 2)) i =
          (c : 𝕜) * ((d i : 𝕜) * (u : lp (fun _ : ι ↦ 𝕜) 2) i)
        simp [mul_left_comm] }

@[simp]
theorem mem_lpRealDiagOp_domain_iff (d : ι → ℝ) (f : lp (fun _ : ι ↦ 𝕜) 2) :
    f ∈ (lpRealDiagOp (𝕜 := 𝕜) d).domain ↔ Memℓp (fun i ↦ (d i : 𝕜) * f i) 2 := by
  rfl

/-- Summability characterization of `(lpRealDiagOp d).domain`. -/
theorem mem_lpRealDiagOp_domain_iff_summable (d : ι → ℝ) (f : lp (fun _ : ι ↦ 𝕜) 2) :
    f ∈ (lpRealDiagOp (𝕜 := 𝕜) d).domain ↔ Summable fun i ↦ d i ^ 2 * ‖f i‖ ^ 2 := by
  rw [mem_lpRealDiagOp_domain_iff, memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa [norm_mul, RCLike.norm_ofReal, mul_pow, sq_abs] using h
  · simpa [norm_mul, RCLike.norm_ofReal, mul_pow, sq_abs] using h

@[simp]
theorem lpRealDiagOp_apply_coord (d : ι → ℝ) (u : (lpRealDiagOp (𝕜 := 𝕜) d).domain) (i : ι) :
    (lpRealDiagOp (𝕜 := 𝕜) d u : lp (fun _ : ι ↦ 𝕜) 2) i =
      (d i : 𝕜) * (u : lp (fun _ : ι ↦ 𝕜) 2) i := by
  rfl

/-- Coordinate basis vectors `lp.single 2 i a` belong to `(lpRealDiagOp d).domain`. -/
theorem lp_single_mem_lpRealDiagOp_domain [DecidableEq ι] (d : ι → ℝ) (i : ι) (a : 𝕜) :
    lp.single (E := fun _ : ι ↦ 𝕜) 2 i a ∈ (lpRealDiagOp (𝕜 := 𝕜) d).domain := by
  rw [mem_lpRealDiagOp_domain_iff_summable]
  refine summable_of_ne_finset_zero (s := {i}) fun j hj ↦ ?_
  have hne : j ≠ i := Finset.mem_singleton.not.mp hj
  simp [lp.single_apply, hne]

/-- Action of `lpRealDiagOp d` on coordinate vectors `lp.single 2 i a`. -/
theorem lpRealDiagOp_apply_single [DecidableEq ι] (d : ι → ℝ) (i : ι) (a : 𝕜) :
    lpRealDiagOp (𝕜 := 𝕜) d ⟨lp.single (E := fun _ : ι ↦ 𝕜) 2 i a,
        lp_single_mem_lpRealDiagOp_domain d i a⟩ =
      (d i : 𝕜) • lp.single (E := fun _ : ι ↦ 𝕜) 2 i a := by
  ext j
  rw [lpRealDiagOp_apply_coord, FunLike.coe_smul, Pi.smul_apply, lp.single_apply, Pi.single_apply]
  split_ifs with h
  · subst h
    simp
  · simp

/-- `lpRealDiagOp d` is formally symmetric on its domain. -/
theorem isFormalAdjoint_lpRealDiagOp (d : ι → ℝ) :
    (lpRealDiagOp (𝕜 := 𝕜) d).IsFormalAdjoint (lpRealDiagOp (𝕜 := 𝕜) d) := by
  intro u v
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun i ↦ ?_
  rw [lpRealDiagOp_apply_coord, lpRealDiagOp_apply_coord]
  change ⟪(d i : 𝕜) • (u : lp (fun _ : ι ↦ 𝕜) 2) i, (v : lp (fun _ : ι ↦ 𝕜) 2) i⟫_𝕜 =
    ⟪(u : lp (fun _ : ι ↦ 𝕜) 2) i, (d i : 𝕜) • (v : lp (fun _ : ι ↦ 𝕜) 2) i⟫_𝕜
  rw [inner_smul_left, inner_smul_right, RCLike.conj_ofReal]

/-- Lower bound verification for `lpRealDiagOp d` when `∀ i, α ≤ d i`. -/
theorem hasLowerBound_lpRealDiagOp (d : ι → ℝ) {α : ℝ} (hbd : ∀ i, α ≤ d i) :
    (lpRealDiagOp (𝕜 := 𝕜) d).HasLowerBound α := by
  intro u
  rw [lp.inner_eq_tsum]
  have hhas : HasSum
      (fun i ↦ ⟪(u : lp (fun _ : ι ↦ 𝕜) 2) i, lpRealDiagOp (𝕜 := 𝕜) d u i⟫_𝕜)
      (∑' i, ⟪(u : lp (fun _ : ι ↦ 𝕜) 2) i, lpRealDiagOp (𝕜 := 𝕜) d u i⟫_𝕜) :=
    (lp.summable_inner (u : lp (fun _ : ι ↦ 𝕜) 2) (lpRealDiagOp (𝕜 := 𝕜) d u)).hasSum
  have hre : HasSum
      (fun i ↦ RCLike.re ⟪(u : lp (fun _ : ι ↦ 𝕜) 2) i, lpRealDiagOp (𝕜 := 𝕜) d u i⟫_𝕜)
      (RCLike.re
        (∑' i, ⟪(u : lp (fun _ : ι ↦ 𝕜) 2) i, lpRealDiagOp (𝕜 := 𝕜) d u i⟫_𝕜)) :=
    hhas.map (RCLike.reLm (K := 𝕜)) (RCLike.continuous_re (K := 𝕜))
  rw [← hre.tsum_eq, lp_norm_sq_eq_tsum, ← tsum_mul_left]
  refine ((summable_norm_sq_lp (u : lp (fun _ : ι ↦ 𝕜) 2)).mul_left α).tsum_le_tsum
    (fun i ↦ ?_) hre.summable
  rw [lpRealDiagOp_apply_coord]
  change α * ‖(u : lp (fun _ : ι ↦ 𝕜) 2) i‖ ^ 2 ≤
    RCLike.re ⟪(u : lp (fun _ : ι ↦ 𝕜) 2) i, (d i : 𝕜) • (u : lp (fun _ : ι ↦ 𝕜) 2) i⟫_𝕜
  rw [inner_smul_right, RCLike.re_ofReal_mul, inner_self_eq_norm_sq (𝕜 := 𝕜)]
  exact mul_le_mul_of_nonneg_right (hbd i) (sq_nonneg _)

/-- `lpRealDiagOp d` is self-adjoint whenever `d` is bounded below (`∀ i, α ≤ d i`). -/
theorem isSelfAdjoint_lpRealDiagOp (d : ι → ℝ) {α : ℝ} (hbd : ∀ i, α ≤ d i) :
    IsSelfAdjoint (lpRealDiagOp (𝕜 := 𝕜) d) := by
  let μ : ℝ := min α 0 - 1
  have hdiff_ge : ∀ i, 1 ≤ d i - μ := fun i ↦ by
    have hi : α ≤ d i := hbd i
    have hm : μ ≤ α - 1 := by linarith [min_le_left α 0]
    linarith
  have hw_inv : ∀ i, |(d i - μ)⁻¹| ≤ 1 := fun i ↦ by
    have hp : 0 < d i - μ := by linarith [hdiff_ge i]
    rw [abs_of_pos (inv_pos.mpr hp)]
    exact inv_le_one_of_one_le₀ (hdiff_ge i)
  have hw_mul : ∀ i, |d i * (d i - μ)⁻¹| ≤ 1 + |μ| := fun i ↦ by
    have hp : d i - μ ≠ 0 := by linarith [hdiff_ge i]
    have heq : d i * (d i - μ)⁻¹ = 1 + μ * (d i - μ)⁻¹ := by
      field_simp [hp]
      ring
    rw [heq]
    calc |1 + μ * (d i - μ)⁻¹| ≤ |1| + |μ * (d i - μ)⁻¹| := abs_add_le _ _
      _ = 1 + |μ| * |(d i - μ)⁻¹| := by rw [abs_one, abs_mul]
      _ ≤ 1 + |μ| * 1 := by gcongr; exact hw_inv i
      _ = 1 + |μ| := by ring
  refine isSelfAdjoint_of_surjective_sub_smul (isFormalAdjoint_lpRealDiagOp d) (μ := μ) ?_
  intro y
  let x : lp (fun _ : ι ↦ 𝕜) 2 := lpDiagCLM (fun i ↦ (d i - μ)⁻¹) hw_inv y
  have hx_mem : x ∈ (lpRealDiagOp (𝕜 := 𝕜) d).domain := by
    rw [mem_lpRealDiagOp_domain_iff]
    have heq : (fun i ↦ (d i : 𝕜) * x i) =
        (fun i ↦ ((d i * (d i - μ)⁻¹ : ℝ) : 𝕜) * y i) := by
      ext i
      simp [x, lpDiagCLM_apply, mul_assoc]
    rw [heq]
    exact memℓp_ofReal_mul hw_mul y
  refine ⟨⟨x, hx_mem⟩, ?_⟩
  ext i
  rw [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul, Pi.smul_apply, lpRealDiagOp_apply_coord]
  change (d i : 𝕜) * x i - (μ : 𝕜) * x i = y i
  have hp : d i - μ ≠ 0 := by linarith [hdiff_ge i]
  have hid : (d i : 𝕜) * ((d i - μ)⁻¹ : ℝ) - (μ : 𝕜) * ((d i - μ)⁻¹ : ℝ) = 1 := by
    have hr : (d i - μ) * (d i - μ)⁻¹ = 1 := mul_inv_cancel₀ hp
    have hrk : (((d i - μ) * (d i - μ)⁻¹ : ℝ) : 𝕜) = 1 := by exact_mod_cast hr
    simpa [sub_mul, RCLike.ofReal_sub, RCLike.ofReal_mul] using hrk
  calc (d i : 𝕜) * x i - (μ : 𝕜) * x i
      = ((d i : 𝕜) * ((d i - μ)⁻¹ : ℝ) - (μ : 𝕜) * ((d i - μ)⁻¹ : ℝ)) * y i := by
          simp only [x, lpDiagCLM_apply]
          ring
    _ = 1 * y i := by rw [hid]
    _ = y i := one_mul _

/-- Bounded inverse of `lpRealDiagOp d` when `0 < α` and `∀ i, α ≤ d i`. -/
theorem posDefInv_lpRealDiagOp (d : ι → ℝ) {α : ℝ} (hα : 0 < α) (hbd : ∀ i, α ≤ d i) :
    posDefInv (lpRealDiagOp (𝕜 := 𝕜) d) =
      lpDiagCLM (fun i ↦ (d i)⁻¹) (C := α⁻¹)
        (fun i ↦ by
          have hp : 0 < d i := hα.trans_le (hbd i)
          rw [abs_of_pos (inv_pos.mpr hp)]
          exact inv_anti₀ hα (hbd i)) := by
  have hA := isSelfAdjoint_lpRealDiagOp (𝕜 := 𝕜) d hbd
  have hA_lb := hasLowerBound_lpRealDiagOp (𝕜 := 𝕜) d hbd
  let hw : ∀ i, |(d i)⁻¹| ≤ α⁻¹ := fun i ↦ by
    have hp : 0 < d i := hα.trans_le (hbd i)
    rw [abs_of_pos (inv_pos.mpr hp)]
    exact inv_anti₀ hα (hbd i)
  ext y i
  have hy_mem : lpDiagCLM (fun i ↦ (d i)⁻¹) hw y ∈ (lpRealDiagOp (𝕜 := 𝕜) d).domain := by
    rw [mem_lpRealDiagOp_domain_iff]
    have heq : (fun i ↦ (d i : 𝕜) * lpDiagCLM (fun i ↦ (d i)⁻¹) hw y i) = (y : ∀ i, 𝕜) := by
      ext j
      have hp : (d j : 𝕜) ≠ 0 := by exact_mod_cast (hα.trans_le (hbd j)).ne'
      simp [lpDiagCLM_apply, ← mul_assoc, mul_inv_cancel₀ hp]
    rw [heq]
    exact y.memℓp
  have happ : lpRealDiagOp (𝕜 := 𝕜) d ⟨lpDiagCLM (fun i ↦ (d i)⁻¹) hw y, hy_mem⟩ = y := by
    ext j
    have hp : (d j : 𝕜) ≠ 0 := by exact_mod_cast (hα.trans_le (hbd j)).ne'
    simp [lpRealDiagOp_apply_coord, lpDiagCLM_apply, ← mul_assoc, mul_inv_cancel₀ hp]
  have hleft := posDefInv_apply_self hA hA_lb hα ⟨lpDiagCLM (fun i ↦ (d i)⁻¹) hw y, hy_mem⟩
  rw [happ] at hleft
  exact congrArg (fun z : lp (fun _ : ι ↦ 𝕜) 2 ↦ z i) hleft

/-- Bounded inverse square root of `lpRealDiagOp d` when `0 < α` and `∀ i, α ≤ d i`. -/
theorem posDefInvSqrt_lpRealDiagOp (d : ι → ℝ) {α : ℝ} (hα : 0 < α) (hbd : ∀ i, α ≤ d i) :
    posDefInvSqrt (lpRealDiagOp (𝕜 := 𝕜) d) =
      lpDiagCLM (fun i ↦ (Real.sqrt (d i))⁻¹) (C := (Real.sqrt α)⁻¹)
        (fun i ↦ by
          rw [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
          exact inv_anti₀ (Real.sqrt_pos.mpr hα) (Real.sqrt_le_sqrt (hbd i))) := by
  have hA := isSelfAdjoint_lpRealDiagOp (𝕜 := 𝕜) d hbd
  have hA_lb := hasLowerBound_lpRealDiagOp (𝕜 := 𝕜) d hbd
  let hw : ∀ i, |(Real.sqrt (d i))⁻¹| ≤ (Real.sqrt α)⁻¹ := fun i ↦ by
    rw [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    exact inv_anti₀ (Real.sqrt_pos.mpr hα) (Real.sqrt_le_sqrt (hbd i))
  rw [posDefInvSqrt_def]
  refine ((ContinuousLinearMap.eq_cfcSqrt_iff (posDefInv_nonneg hA hA_lb hα)).mpr ⟨?_, ?_⟩).symm
  · exact lpDiagCLM_nonneg hw fun i ↦ inv_nonneg.mpr (Real.sqrt_nonneg _)
  · rw [lpDiagCLM_comp_lpDiagCLM, posDefInv_lpRealDiagOp d hα hbd]
    ext f i
    have hp : 0 ≤ d i := (hα.trans_le (hbd i)).le
    have hsq : (Real.sqrt (d i))⁻¹ * (Real.sqrt (d i))⁻¹ = (d i)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hp]
    simp [lpDiagCLM_apply, hsq]

/-- Exact characterization of `(posDefSqrt (lpRealDiagOp d)).domain`. -/
theorem mem_posDefSqrt_lpRealDiagOp_domain_iff (d : ι → ℝ) {α : ℝ}
    (hα : 0 < α) (hbd : ∀ i, α ≤ d i) (f : lp (fun _ : ι ↦ 𝕜) 2) :
    f ∈ (posDefSqrt (lpRealDiagOp (𝕜 := 𝕜) d)).domain ↔
      Summable fun i ↦ d i * ‖f i‖ ^ 2 := by
  rw [mem_posDefSqrt_domain_iff, posDefInvSqrt_lpRealDiagOp d hα hbd]
  constructor
  · rintro ⟨g, rfl⟩
    have hs := summable_norm_sq_lp g
    refine hs.congr fun i ↦ ?_
    have hp : 0 < d i := hα.trans_le (hbd i)
    have hsqrt_pos : 0 < Real.sqrt (d i) := Real.sqrt_pos.mpr hp
    simp only [lpDiagCLM_apply, norm_mul, RCLike.norm_ofReal,
      abs_of_pos (inv_pos.mpr hsqrt_pos), mul_pow, inv_pow, Real.sq_sqrt hp.le]
    field_simp [hp.ne']
  · intro hsum
    have hmem : Memℓp (fun i ↦ (Real.sqrt (d i) : 𝕜) * f i) 2 := by
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
      refine hsum.congr fun i ↦ ?_
      have hp : 0 ≤ d i := (hα.trans_le (hbd i)).le
      simp [norm_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hp]
    refine ⟨⟨fun i ↦ (Real.sqrt (d i) : 𝕜) * f i, hmem⟩, ?_⟩
    ext i
    have hsqrt_ne : (Real.sqrt (d i) : 𝕜) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (hα.trans_le (hbd i))).ne'
    simp [lpDiagCLM_apply, ← mul_assoc, inv_mul_cancel₀ hsqrt_ne]

private lemma exists_nat_subseq_unbounded {d : ι → ℝ} (hunb : ¬ BddAbove (Set.range d)) :
    ∃ k : ℕ → ι, Function.Injective k ∧ ∀ m : ℕ, (2 : ℝ) ^ (m + 1) < d (k m) := by
  have hchoose : ∀ R : ℝ, ∃ i : ι, R < d i := by
    intro R
    by_contra h
    push Not at h
    exact hunb ⟨R, fun y ⟨i, hi⟩ ↦ hi ▸ h i⟩
  choose pick hpick using hchoose
  let next : ℕ → ℝ × ι := Nat.rec
    (max (2 : ℝ) 1, pick (max (2 : ℝ) 1))
    (fun m p ↦ (max ((2 : ℝ) ^ (m + 2)) (d p.2), pick (max ((2 : ℝ) ^ (m + 2)) (d p.2))))
  let k : ℕ → ι := fun m ↦ (next m).2
  have hbound : ∀ m : ℕ, (2 : ℝ) ^ (m + 1) < d (k m) := by
    intro m
    induction m with
    | zero =>
      have h0 := hpick (max (2 : ℝ) 1)
      have hmax : (2 : ℝ) ^ 1 ≤ max (2 : ℝ) 1 := by simp
      exact lt_of_le_of_lt hmax h0
    | succ m _ =>
      have hm := hpick (max ((2 : ℝ) ^ (m + 2)) (d (next m).2))
      have hmax : (2 : ℝ) ^ (m + 2) ≤ max ((2 : ℝ) ^ (m + 2)) (d (next m).2) :=
        le_max_left _ _
      exact lt_of_le_of_lt hmax hm
  have hstep : ∀ m : ℕ, d (k m) < d (k (m + 1)) := fun m ↦ by
    have hm := hpick (max ((2 : ℝ) ^ (m + 2)) (d (next m).2))
    have hmax : d (k m) ≤ max ((2 : ℝ) ^ (m + 2)) (d (next m).2) := le_max_right _ _
    exact lt_of_le_of_lt hmax hm
  have hstrict : StrictMono (d ∘ k) := strictMono_nat_of_lt_succ hstep
  have hinj : Function.Injective k := by
    intro m n hmn
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (hstrict hlt).ne (congrArg d hmn)
    · exact (hstrict hlt).ne (congrArg d hmn.symm)
  exact ⟨k, hinj, hbound⟩

private lemma summable_extend_zero_of_comp {g : ℕ → ℝ} {k : ℕ → ι} (hk : Function.Injective k)
    (hg : Summable g) :
    Summable (Function.extend k g (0 : ι → ℝ)) := by
  let f : ι → ℝ := Function.extend k g (0 : ι → ℝ)
  have h1 : Summable (fun x : Set.range k ↦ f x) := by
    rw [← (Equiv.ofInjective k hk).summable_iff]
    refine hg.congr fun m ↦ ?_
    simp [f, Equiv.ofInjective_apply, hk.extend_apply]
  have h2 : Summable (fun x : ↑(Set.range k)ᶜ ↦ f x) := by
    have hzero : (fun x : ↑(Set.range k)ᶜ ↦ f x) = 0 := by
      ext x
      exact Function.extend_apply' g (0 : ι → ℝ) x.val x.property
    rw [hzero]
    exact summable_zero
  exact summable_subtype_and_compl.mp ⟨h1, h2⟩

/-- **Strict domain separation** on `lp (fun _ : ι ↦ 𝕜) 2`: whenever `d : ι → ℝ` has a strict
positive lower bound `0 < α` and is unbounded above, `D(A) < D(A^{1/2}) < ⊤`. -/
theorem lpRealDiagOp_strict_domain_separation (d : ι → ℝ) {α : ℝ}
    (hα : 0 < α) (hbd : ∀ i, α ≤ d i) (hunb : ¬ BddAbove (Set.range d)) :
    (lpRealDiagOp (𝕜 := 𝕜) d).domain <
        (posDefSqrt (lpRealDiagOp (𝕜 := 𝕜) d)).domain ∧
      (posDefSqrt (lpRealDiagOp (𝕜 := 𝕜) d)).domain < ⊤ := by
  classical
  have hA := isSelfAdjoint_lpRealDiagOp (𝕜 := 𝕜) d hbd
  have hA_lb := hasLowerBound_lpRealDiagOp (𝕜 := 𝕜) d hbd
  have hle_dom : (lpRealDiagOp (𝕜 := 𝕜) d).domain ≤
      (posDefSqrt (lpRealDiagOp (𝕜 := 𝕜) d)).domain :=
    domain_le_posDefSqrt_domain hA hA_lb hα
  obtain ⟨k, hk_inj, hk_gt⟩ := exists_nat_subseq_unbounded hunb
  have hk_pos : ∀ m, 0 < d (k m) := fun m ↦ hα.trans_le (hbd (k m))
  -- Witness `x₁ ∈ ℓ² \ D(A^{1/2})`: `(x₁)(k m) = (√(d(k m)))⁻¹`.
  let w₁ : ℕ → 𝕜 := fun m ↦ ((Real.sqrt (d (k m)))⁻¹ : 𝕜)
  let x₁Fun : ι → 𝕜 := Function.extend k w₁ (0 : ι → 𝕜)
  have hx₁_memℓp : Memℓp x₁Fun 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    have hnorm : (fun i ↦ ‖x₁Fun i‖ ^ 2) =
        Function.extend k (fun m ↦ (d (k m))⁻¹) (0 : ι → ℝ) := by
      ext i
      by_cases hi : i ∈ Set.range k
      · obtain ⟨m, rfl⟩ := hi
        dsimp only [x₁Fun]
        rw [hk_inj.extend_apply, hk_inj.extend_apply]
        simp only [w₁, norm_inv, RCLike.norm_ofReal,
          abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (hk_pos m).le]
      · simp [x₁Fun, Function.extend_apply' _ _ _ hi]
    rw [hnorm]
    refine summable_extend_zero_of_comp hk_inj ?_
    refine summable_geometric_two.of_nonneg_of_le (fun m ↦ inv_nonneg.mpr (hk_pos m).le)
      fun m ↦ ?_
    have hm_ge : (2 : ℝ) ^ m ≤ d (k m) := by
      have h1 : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + 1) := by
        calc (2 : ℝ) ^ m = (2 : ℝ) ^ m * 1 := (mul_one _).symm
          _ ≤ (2 : ℝ) ^ m * 2 := by gcongr; norm_num
          _ = (2 : ℝ) ^ (m + 1) := (pow_succ _ _).symm
      exact h1.trans (hk_gt m).le
    calc (d (k m))⁻¹ ≤ ((2 : ℝ) ^ m)⁻¹ := inv_anti₀ (by positivity) hm_ge
      _ = (1 / 2 : ℝ) ^ m := by rw [one_div, inv_pow]
  let x₁ : lp (fun _ : ι ↦ 𝕜) 2 := ⟨x₁Fun, hx₁_memℓp⟩
  have hx₁_not_mem : x₁ ∉ (posDefSqrt (lpRealDiagOp (𝕜 := 𝕜) d)).domain := by
    intro hmem
    rw [mem_posDefSqrt_lpRealDiagOp_domain_iff d hα hbd] at hmem
    have hcomp := hmem.comp_injective hk_inj
    have hone : (fun m ↦ d (k m) * ‖x₁ (k m)‖ ^ 2) = fun _ ↦ (1 : ℝ) := by
      ext m
      change d (k m) * ‖x₁Fun (k m)‖ ^ 2 = 1
      dsimp only [x₁Fun]
      rw [hk_inj.extend_apply]
      simp only [w₁, norm_inv, RCLike.norm_ofReal,
        abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (hk_pos m).le]
      exact mul_inv_cancel₀ (hk_pos m).ne'
    rw [Function.comp_def, hone] at hcomp
    have h10 : (1 : ℝ) = 0 := (summable_const_iff (β := ℕ) (1 : ℝ)).mp hcomp
    norm_num at h10
  -- Witness `x₂ ∈ D(A^{1/2}) \ D(A)`: `(x₂)(k m) = (d(k m))⁻¹`.
  let w₂ : ℕ → 𝕜 := fun m ↦ ((d (k m))⁻¹ : 𝕜)
  let x₂Fun : ι → 𝕜 := Function.extend k w₂ (0 : ι → 𝕜)
  have hx₂_memℓp : Memℓp x₂Fun 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    have hnorm : (fun i ↦ ‖x₂Fun i‖ ^ 2) =
        Function.extend k (fun m ↦ (d (k m))⁻¹ ^ 2) (0 : ι → ℝ) := by
      ext i
      by_cases hi : i ∈ Set.range k
      · obtain ⟨m, rfl⟩ := hi
        dsimp only [x₂Fun]
        rw [hk_inj.extend_apply, hk_inj.extend_apply]
        simp only [w₂, norm_inv, RCLike.norm_ofReal, abs_of_nonneg (hk_pos m).le]
      · simp [x₂Fun, Function.extend_apply' _ _ _ hi]
    rw [hnorm]
    refine summable_extend_zero_of_comp hk_inj ?_
    refine summable_geometric_two.of_nonneg_of_le (fun m ↦ sq_nonneg _) fun m ↦ ?_
    have hm_ge : (2 : ℝ) ^ m ≤ d (k m) := by
      have h1 : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + 1) := by
        calc (2 : ℝ) ^ m = (2 : ℝ) ^ m * 1 := (mul_one _).symm
          _ ≤ (2 : ℝ) ^ m * 2 := by gcongr; norm_num
          _ = (2 : ℝ) ^ (m + 1) := (pow_succ _ _).symm
      exact h1.trans (hk_gt m).le
    have hinv_le : (d (k m))⁻¹ ≤ (1 / 2 : ℝ) ^ m := by
      calc (d (k m))⁻¹ ≤ ((2 : ℝ) ^ m)⁻¹ := inv_anti₀ (by positivity) hm_ge
        _ = (1 / 2 : ℝ) ^ m := by rw [one_div, inv_pow]
    have hinv_le1 : (d (k m))⁻¹ ≤ 1 :=
      hinv_le.trans (pow_le_one₀ (by positivity) (by norm_num))
    calc (d (k m))⁻¹ ^ 2 = (d (k m))⁻¹ * (d (k m))⁻¹ := sq _
      _ ≤ (d (k m))⁻¹ * 1 := mul_le_mul_of_nonneg_left hinv_le1 (inv_nonneg.mpr (hk_pos m).le)
      _ = (d (k m))⁻¹ := mul_one _
      _ ≤ (1 / 2 : ℝ) ^ m := hinv_le
  let x₂ : lp (fun _ : ι ↦ 𝕜) 2 := ⟨x₂Fun, hx₂_memℓp⟩
  have hx₂_sqrt_mem : x₂ ∈ (posDefSqrt (lpRealDiagOp (𝕜 := 𝕜) d)).domain := by
    rw [mem_posDefSqrt_lpRealDiagOp_domain_iff d hα hbd]
    have heq : (fun i ↦ d i * ‖x₂ i‖ ^ 2) =
        Function.extend k (fun m ↦ (d (k m))⁻¹) (0 : ι → ℝ) := by
      ext i
      by_cases hi : i ∈ Set.range k
      · obtain ⟨m, rfl⟩ := hi
        change d (k m) * ‖x₂Fun (k m)‖ ^ 2 =
          Function.extend k (fun m ↦ (d (k m))⁻¹) (0 : ι → ℝ) (k m)
        dsimp only [x₂Fun]
        rw [hk_inj.extend_apply, hk_inj.extend_apply]
        simp only [w₂, norm_inv, RCLike.norm_ofReal, abs_of_nonneg (hk_pos m).le, inv_pow]
        field_simp [(hk_pos m).ne']
      · change d i * ‖x₂Fun i‖ ^ 2 =
          Function.extend k (fun m ↦ (d (k m))⁻¹) (0 : ι → ℝ) i
        simp [x₂Fun, Function.extend_apply' _ _ _ hi]
    rw [heq]
    refine summable_extend_zero_of_comp hk_inj ?_
    refine summable_geometric_two.of_nonneg_of_le (fun m ↦ inv_nonneg.mpr (hk_pos m).le)
      fun m ↦ ?_
    have hm_ge : (2 : ℝ) ^ m ≤ d (k m) := by
      have h1 : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + 1) := by
        calc (2 : ℝ) ^ m = (2 : ℝ) ^ m * 1 := (mul_one _).symm
          _ ≤ (2 : ℝ) ^ m * 2 := by gcongr; norm_num
          _ = (2 : ℝ) ^ (m + 1) := (pow_succ _ _).symm
      exact h1.trans (hk_gt m).le
    calc (d (k m))⁻¹ ≤ ((2 : ℝ) ^ m)⁻¹ := inv_anti₀ (by positivity) hm_ge
      _ = (1 / 2 : ℝ) ^ m := by rw [one_div, inv_pow]
  have hx₂_not_mem : x₂ ∉ (lpRealDiagOp (𝕜 := 𝕜) d).domain := by
    intro hmem
    rw [mem_lpRealDiagOp_domain_iff_summable] at hmem
    have hcomp := hmem.comp_injective hk_inj
    have hone : (fun m ↦ d (k m) ^ 2 * ‖x₂ (k m)‖ ^ 2) = fun _ ↦ (1 : ℝ) := by
      ext m
      change d (k m) ^ 2 * ‖x₂Fun (k m)‖ ^ 2 = 1
      dsimp only [x₂Fun]
      rw [hk_inj.extend_apply]
      simp only [w₂, norm_inv, RCLike.norm_ofReal, abs_of_nonneg (hk_pos m).le, inv_pow]
      field_simp [(hk_pos m).ne']
    rw [Function.comp_def, hone] at hcomp
    have h10 : (1 : ℝ) = 0 := (summable_const_iff (β := ℕ) (1 : ℝ)).mp hcomp
    norm_num at h10
  refine ⟨lt_of_le_of_ne hle_dom fun heq ↦ hx₂_not_mem (heq ▸ hx₂_sqrt_mem),
    lt_top_iff_ne_top.mpr fun heq ↦ hx₁_not_mem (heq ▸ Submodule.mem_top)⟩

/-- Strict domain separation on `lp (fun _ : ℕ ↦ 𝕜) 2` for any sequence `d : ℕ → ℝ` with
strict positive lower bound `0 < α` and `∀ R, ∃ n, R < d n`. -/
theorem nat_lpRealDiagOp_strict_domain_separation (d : ℕ → ℝ) {α : ℝ}
    (hα : 0 < α) (hbd : ∀ n, α ≤ d n) (hunb : ∀ R : ℝ, ∃ n : ℕ, R < d n) :
    (lpRealDiagOp (𝕜 := 𝕜) d).domain <
        (posDefSqrt (lpRealDiagOp (𝕜 := 𝕜) d)).domain ∧
      (posDefSqrt (lpRealDiagOp (𝕜 := 𝕜) d)).domain < ⊤ := by
  refine lpRealDiagOp_strict_domain_separation d hα hbd ?_
  rintro ⟨R, hR⟩
  obtain ⟨n, hn⟩ := hunb R
  exact hn.not_ge (hR ⟨n, rfl⟩)

/-- Canonical model example `d n = (n + 1 : ℝ)` on `lp (fun _ : ℕ ↦ 𝕜) 2`:
`D(A) < D(A^{1/2}) < ⊤`. -/
theorem nat_succ_lpRealDiagOp_strict_domain_separation :
    (lpRealDiagOp (𝕜 := 𝕜) (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ))).domain <
        (posDefSqrt (lpRealDiagOp (𝕜 := 𝕜) (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)))).domain ∧
      (posDefSqrt (lpRealDiagOp (𝕜 := 𝕜) (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)))).domain < ⊤ := by
  refine nat_lpRealDiagOp_strict_domain_separation (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ))
    (α := 1) one_pos (fun n ↦ by exact_mod_cast Nat.succ_pos n) fun R ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_gt R
  exact ⟨n, lt_of_lt_of_le hn (by exact_mod_cast Nat.le_succ n)⟩

end LpRealDiagOp

end LinearPMap
