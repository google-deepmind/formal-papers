module

public import PaperLib.Analysis.ParabolicCauchyRegularity.SchauderEstimate
public import PaperLib.Analysis.ParabolicEllipticSchauder.CauchyProblem.Backward
public import PaperLib.Analysis.ParabolicEllipticSchauder.CauchyProblem.Basic
public import PaperLib.Analysis.ParabolicEllipticSchauder.CauchyProblem.Forward
public import TauCeti.Analysis.PDE.Parabolic.Holder.Weight.Estimate
public import TauCeti.Analysis.PDE.Parabolic.Holder.Weight.Solvability

/-!
# Global Forward, Backward, and Exponentially Weighted Parabolic Cauchy Isomorphisms

Building on the coercive variable-coefficient parabolic Schauder estimates of
`PaperLib.Analysis.ParabolicCauchyRegularity.SchauderEstimate`, the forward and backward
Cauchy isomorphisms of `PaperLib.Analysis.ParabolicEllipticSchauder.CauchyProblem`, and
spatial weight conjugation
(`TauCeti.ParabolicC2HolderSpace.exp_mul_euclideanParabolicOperatorL_eq`), this module establishes
convex homotopy bounds, quantitative coefficient-and-data perturbation stability, and exponentially
weighted unique classical solvability for variable-coefficient parabolic equations on closed
space-time slabs `ℝⁿ × [t₀, t₁]`.

## Main declarations

* `TauCeti.ParabolicC2HolderSpace.isUniformlyParabolic_convex_homotopy`,
  `TauCeti.ParabolicC2HolderSpace.convex_homotopy_parabolic_bounds`: preservation of uniform
  parabolicity, coefficient Hölder bounds, and operator-homotopy identity along
  `(1 - θ) (∂ₜ - Δ) + θ P`.
* `TauCeti.ParabolicC2HolderSpace.euclideanCauchyDataL`,
  `TauCeti.ParabolicC2HolderSpace.euclideanCauchyDataCLE`
  (re-exported from `PaperLib.Analysis.ParabolicEllipticSchauder.CauchyProblem`): bundled
  forward variable-coefficient Cauchy data operator `u ↦ (P u, u(·, t₀))` and its continuous
  linear equivalence onto
  `HolderSpace α (slab t₀ t₁) ℝ × CkHolderSpace 2 α (EuclideanSpace ℝ ι) ℝ`.
* `TauCeti.ParabolicC2HolderSpace.euclideanCoeffDist`,
  `TauCeti.ParabolicC2HolderSpace.norm_euclideanParabolicOperatorL_sub_apply_le`,
  `TauCeti.ParabolicC2HolderSpace.norm_sub_le_norm_euclideanCauchyDataCLE_symm_mul`,
  `TauCeti.ParabolicC2HolderSpace.exists_norm_sub_le_of_euclideanCauchyDataL_eq`: parabolic
  `α`-Hölder coefficient discrepancy
  `max_{i,j} ‖a i j - a' i j‖ + max_i ‖b i - b' i‖ + ‖c - c'‖` controlling operator differences and
  quantitative solution perturbations.
* `TauCeti.ParabolicC2HolderSpace.euclideanTerminalDataL`,
  `TauCeti.ParabolicC2HolderSpace.euclideanTerminalDataCLE`
  (re-exported from `PaperLib.Analysis.ParabolicEllipticSchauder.CauchyProblem`): bundled
  backward parabolic terminal-data operator `u ↦ (P_back u, u(·, t₁))` and its continuous linear
  equivalence obtained by isometric time reversal `t ↦ t₀ + t₁ - t`.
* `TauCeti.ParabolicC2HolderSpace.existsUnique_exp_mul_eq_of_euclideanParabolicOperatorL`,
  `TauCeti.ParabolicC2HolderSpace.existsUnique_one_add_exp_coord_mul_eq`,
  `TauCeti.ParabolicC2HolderSpace.exists_nontrivial_cauchy_isomorphism_and_weighted_witness`:
  unique classical solvability and weighted Schauder estimates for exponentially growing Cauchy
  problems conjugated by general `C²` spatial log-weights `ℓ` with bounded `α`-Hölder first and
  second partial derivatives, specialized to the unbounded asymmetric weight
  `x ↦ 1 + exp (x i₀)`, together with a multi-dimensional (`[Nontrivial ι]`) non-vacuity and
  perturbation witness.
-/

public section
noncomputable section

open Set
open scoped NNReal BoundedContinuousFunction

namespace TauCeti.ParabolicC2HolderSpace

open ParabolicSpaceTime

section ForwardAndHomotopy

variable {α : ℝ≥0} {ι : Type*} [Fintype ι] [DecidableEq ι] {t₀ t₁ : ℝ} {ht : t₀ < t₁}

/-! ### Convex homotopy between the heat operator and variable-coefficient operators -/

/-- Along `θ ∈ [0, 1]`, convex interpolation `(1 - θ) δ^{ij} + θ a^{ij}` between the identity
matrix and a `(lam, Lam)`-uniformly parabolic matrix preserves uniform parabolicity with constants
`(min 1 lam, max 1 Lam)`. -/
theorem isUniformlyParabolic_convex_homotopy
    {a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ} {lam Lam θ : ℝ}
    (ha : IsUniformlyParabolic a lam Lam) (hθ : θ ∈ Icc (0 : ℝ) 1) :
    IsUniformlyParabolic
      (fun i j ↦ (1 - θ) • HolderSpace.const ((1 : Matrix ι ι ℝ) i j) + θ • a i j)
      (min 1 lam) (max 1 Lam) :=
  (isUniformlyParabolic_one.mono (lt_min one_pos ha.lam_pos)
    (min_le_left _ _) (le_max_left _ _)).convex_combination
    (ha.mono (lt_min one_pos ha.lam_pos) (min_le_right _ _) (le_max_right _ _)) hθ.1 hθ.2

/-- **Convex homotopy preservation of parabolicity and Hölder bounds.** For `θ ∈ [0, 1]` and
`(a, b, c)` in the `(α, lam, Lam, K)` uniformly parabolic Hölder class on `ℝⁿ × [t₀, t₁]`, the
convex homotopy coefficients `a_θ i j = (1 - θ) δ^{ij} + θ a i j`, `b_θ i = θ b i`, and
`c_θ = θ c` satisfy `(min 1 lam, max 1 Lam)`-uniform parabolicity, the Hölder norm bounds
`‖a_θ i j‖ ≤ max 1 K`, `‖b_θ i‖ ≤ K`, `‖c_θ‖ ≤ K`, and the operator homotopy identity
`AffineMap.lineMap L₀ L₁ θ = (euclideanParabolicOperatorL hα a_θ b_θ c_θ).prod (spatialTraceL t₀)`
connecting the heat operator `L₀` to `L₁`. -/
theorem convex_homotopy_parabolic_bounds (hα : α ≤ 1)
    {a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ}
    {b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ}
    {c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ}
    {lam Lam K θ : ℝ}
    (ha : IsUniformlyParabolic a lam Lam)
    (haK : ∀ i j, ‖a i j‖ ≤ K) (hbK : ∀ i, ‖b i‖ ≤ K) (hcK : ‖c‖ ≤ K)
    (hθ : θ ∈ Icc (0 : ℝ) 1) :
    let aθ : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ :=
      fun i j ↦ (1 - θ) • HolderSpace.const ((1 : Matrix ι ι ℝ) i j) + θ • a i j
    let bθ : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ := fun i ↦ θ • b i
    let cθ : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ := θ • c
    let L₀ := (euclideanParabolicOperatorL (ht := ht) hα
        (fun i j ↦ HolderSpace.const ((1 : Matrix ι ι ℝ) i j)) 0 0).prod
      (spatialTraceL ⟨t₀, left_mem_Icc.2 ht.le⟩)
    let L₁ := (euclideanParabolicOperatorL (ht := ht) hα a b c).prod
      (spatialTraceL ⟨t₀, left_mem_Icc.2 ht.le⟩)
    IsUniformlyParabolic aθ (min 1 lam) (max 1 Lam) ∧
      (∀ i j, ‖aθ i j‖ ≤ max 1 K) ∧
      (∀ i, ‖bθ i‖ ≤ K) ∧
      ‖cθ‖ ≤ K ∧
      AffineMap.lineMap L₀ L₁ θ =
        (euclideanParabolicOperatorL (ht := ht) hα aθ bθ cθ).prod
          (spatialTraceL ⟨t₀, left_mem_Icc.2 ht.le⟩) := by
  intro aθ bθ cθ L₀ L₁
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.2 hθ.2
  refine ⟨isUniformlyParabolic_convex_homotopy ha hθ, fun i j ↦ ?_, fun i ↦ ?_, ?_, ?_⟩
  · have hδ : ‖HolderSpace.const (α := α) (X := slab (E := EuclideanSpace ℝ ι) t₀ t₁)
        ((1 : Matrix ι ι ℝ) i j)‖ ≤ 1 := by
      refine (HolderSpace.norm_const_le _).trans ?_
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    calc ‖aθ i j‖
        ≤ ‖(1 - θ) • HolderSpace.const (α := α) (X := slab (E := EuclideanSpace ℝ ι) t₀ t₁)
            ((1 : Matrix ι ι ℝ) i j)‖ + ‖θ • a i j‖ := norm_add_le _ _
      _ = (1 - θ) * ‖HolderSpace.const (α := α) (X := slab (E := EuclideanSpace ℝ ι) t₀ t₁)
            ((1 : Matrix ι ι ℝ) i j)‖ + θ * ‖a i j‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg h1θ, Real.norm_of_nonneg hθ.1]
      _ ≤ (1 - θ) * max 1 K + θ * max 1 K :=
          add_le_add (mul_le_mul_of_nonneg_left (hδ.trans (le_max_left 1 K)) h1θ)
            (mul_le_mul_of_nonneg_left ((haK i j).trans (le_max_right 1 K)) hθ.1)
      _ = max 1 K := by ring
  · calc ‖bθ i‖ = θ * ‖b i‖ := by rw [norm_smul, Real.norm_of_nonneg hθ.1]
      _ ≤ 1 * K := mul_le_mul hθ.2 (hbK i) (norm_nonneg _) zero_le_one
      _ = K := one_mul K
  · calc ‖cθ‖ = θ * ‖c‖ := by rw [norm_smul, Real.norm_of_nonneg hθ.1]
      _ ≤ 1 * K := mul_le_mul hθ.2 hcK (norm_nonneg _) zero_le_one
      _ = K := one_mul K
  · have hline := lineMap_euclideanCauchyDataL (ht := ht) hα
      (fun i j ↦ HolderSpace.const ((1 : Matrix ι ι ℝ) i j)) a 0 b 0 c θ
    have ha_eq : (1 - θ) • (fun i j ↦ HolderSpace.const (α := α)
        (X := slab (E := EuclideanSpace ℝ ι) t₀ t₁) ((1 : Matrix ι ι ℝ) i j)) + θ • a = aθ := by
      ext i j p; simp [aθ]
    have hb_eq : (1 - θ) • (0 : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ) +
        θ • b = bθ := by
      ext i p; simp [bθ]
    have hc_eq : (1 - θ) • (0 : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ) +
        θ • c = cθ := by simp [cθ]
    simpa only [L₀, L₁, ← euclideanCauchyDataL_eq_prod, ha_eq, hb_eq, hc_eq] using hline

/-! ### Coefficient-and-data perturbation stability -/

/-- Parabolic `α`-Hölder coefficient discrepancy
`δ(P, P') = max_{i,j} ‖a i j - a' i j‖ + max_i ‖b i - b' i‖ + ‖c - c'‖` between two Euclidean
parabolic operators on `ℝⁿ × [t₀, t₁]`. -/
def euclideanCoeffDist
    (a a' : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (b b' : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (c c' : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ) : ℝ :=
  ((Finset.univ.sup fun ij : ι × ι ↦ ‖a ij.1 ij.2 - a' ij.1 ij.2‖₊ : ℝ≥0) : ℝ) +
    ((Finset.univ.sup fun i : ι ↦ ‖b i - b' i‖₊ : ℝ≥0) : ℝ) + ‖c - c'‖

omit [DecidableEq ι] in
/-- Unfolding lemma for the parabolic `α`-Hölder coefficient discrepancy `euclideanCoeffDist`. -/
theorem euclideanCoeffDist_def
    (a a' : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (b b' : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (c c' : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ) :
    euclideanCoeffDist a a' b b' c c' =
      ((Finset.univ.sup fun ij : ι × ι ↦ ‖a ij.1 ij.2 - a' ij.1 ij.2‖₊ : ℝ≥0) : ℝ) +
        ((Finset.univ.sup fun i : ι ↦ ‖b i - b' i‖₊ : ℝ≥0) : ℝ) + ‖c - c'‖ := by
  rfl

omit [DecidableEq ι] in
/-- The parabolic `α`-Hölder coefficient discrepancy `euclideanCoeffDist` vanishes on identical
operator coefficients. -/
@[simp]
theorem euclideanCoeffDist_self
    (a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ) :
    euclideanCoeffDist a a b b c c = 0 := by
  rw [euclideanCoeffDist_def]
  have h1 : (Finset.univ.sup fun ij : ι × ι ↦ ‖a ij.1 ij.2 - a ij.1 ij.2‖₊) = 0 := by simp
  have h2 : (Finset.univ.sup fun i : ι ↦ ‖b i - b i‖₊) = 0 := by simp
  rw [h1, h2]
  simp

omit [DecidableEq ι] in
/-- The parabolic `α`-Hölder coefficient discrepancy `euclideanCoeffDist` is nonnegative. -/
theorem euclideanCoeffDist_nonneg
    (a a' : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (b b' : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (c c' : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ) :
    0 ≤ euclideanCoeffDist a a' b b' c c' := by
  rw [euclideanCoeffDist_def]
  exact add_nonneg (add_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) (norm_nonneg _)

omit [DecidableEq ι] in
/-- The parabolic `α`-Hölder coefficient discrepancy `euclideanCoeffDist` is symmetric. -/
theorem euclideanCoeffDist_comm
    (a a' : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (b b' : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (c c' : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ) :
    euclideanCoeffDist a a' b b' c c' = euclideanCoeffDist a' a b' b c' c := by
  have h1 : (fun ij : ι × ι ↦ ‖a ij.1 ij.2 - a' ij.1 ij.2‖₊) =
      fun ij : ι × ι ↦ ‖a' ij.1 ij.2 - a ij.1 ij.2‖₊ :=
    funext fun ij ↦ NNReal.eq (norm_sub_rev _ _)
  have h2 : (fun i : ι ↦ ‖b i - b' i‖₊) = fun i : ι ↦ ‖b' i - b i‖₊ :=
    funext fun i ↦ NNReal.eq (norm_sub_rev _ _)
  rw [euclideanCoeffDist_def, euclideanCoeffDist_def, h1, h2, norm_sub_rev]

/-- Quantitative operator-difference bound in terms of `euclideanCoeffDist`:
`‖(P - P') u‖ ≤ (n^2 + 24 n + 24) * euclideanCoeffDist a a' b b' c c' * ‖u‖`. -/
theorem norm_euclideanParabolicOperatorL_sub_apply_le (hα : α ≤ 1)
    (a a' : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (b b' : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (c c' : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht) :
    ‖(euclideanParabolicOperatorL (ht := ht) hα a b c -
        euclideanParabolicOperatorL (ht := ht) hα a' b' c') u‖ ≤
      ((Fintype.card ι : ℝ) ^ 2 + 24 * Fintype.card ι + 24) *
        euclideanCoeffDist a a' b b' c c' * ‖u‖ := by
  set n : ℝ := (Fintype.card ι : ℝ)
  set δA : ℝ := ((Finset.univ.sup fun ij : ι × ι ↦ ‖a ij.1 ij.2 - a' ij.1 ij.2‖₊ : ℝ≥0) : ℝ)
  set δB : ℝ := ((Finset.univ.sup fun i : ι ↦ ‖b i - b' i‖₊ : ℝ≥0) : ℝ)
  set δC : ℝ := ‖c - c'‖
  have hA : ∑ i : ι, ∑ j : ι, ‖a i j - a' i j‖ ≤ n ^ 2 * δA := by
    calc ∑ i : ι, ∑ j : ι, ‖a i j - a' i j‖
        ≤ ∑ _ : ι, ∑ _ : ι, δA := Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
          exact_mod_cast Finset.le_sup (f := fun ij : ι × ι ↦ ‖a ij.1 ij.2 - a' ij.1 ij.2‖₊)
            (Finset.mem_univ (i, j))
      _ = n ^ 2 * δA := by simp [n]; ring
  have hB : ∑ i : ι, ‖b i - b' i‖ ≤ n * δB := by
    calc ∑ i : ι, ‖b i - b' i‖
        ≤ ∑ _ : ι, δB := Finset.sum_le_sum fun i _ ↦ by
          exact_mod_cast Finset.le_sup (f := fun i : ι ↦ ‖b i - b' i‖₊) (Finset.mem_univ i)
      _ = n * δB := by simp [n]
  have hop : ‖euclideanCauchyDataL (ht := ht) hα a b c -
        euclideanCauchyDataL (ht := ht) hα a' b' c'‖ ≤
      (n ^ 2 + 24 * n + 24) * euclideanCoeffDist a a' b b' c c' := by
    have hlip := norm_euclideanCauchyDataL_sub_le (ht := ht) hα (a := a) (a' := a')
      (b := b) (b' := b') (c := c) (c' := c')
    rw [euclideanCoeffDist_def]
    have hn : 0 ≤ n := Nat.cast_nonneg _
    have hδA : 0 ≤ δA := NNReal.coe_nonneg _
    have hδB : 0 ≤ δB := NNReal.coe_nonneg _
    have hδC : 0 ≤ δC := norm_nonneg _
    nlinarith [sq_nonneg n, mul_nonneg (sq_nonneg n) hδB, mul_nonneg (sq_nonneg n) hδC,
      mul_nonneg hn hδA, mul_nonneg hn hδC]
  have hfst : ‖(euclideanParabolicOperatorL (ht := ht) hα a b c -
        euclideanParabolicOperatorL (ht := ht) hα a' b' c') u‖ ≤
      ‖(euclideanCauchyDataL (ht := ht) hα a b c -
        euclideanCauchyDataL (ht := ht) hα a' b' c') u‖ := by
    simpa only [_root_.sub_apply, euclideanCauchyDataL_apply, Prod.mk_sub_mk, sub_self,
      Prod.norm_def, norm_zero] using
      le_max_left ‖euclideanParabolicOperatorL (ht := ht) hα a b c u -
          euclideanParabolicOperatorL (ht := ht) hα a' b' c' u‖ (0 : ℝ)
  exact hfst.trans ((euclideanCauchyDataL (ht := ht) hα a b c -
    euclideanCauchyDataL (ht := ht) hα a' b' c').le_of_opNorm_le hop u)

/-- **Perturbation stability via the inverse operator norm.** If `L_P u = (f, g)` and
`L_{P'} u' = (f', g')`, then
`‖u - u'‖ ≤ ‖(euclideanCauchyDataCLE ...).symm‖ * (‖f - f'‖ + ‖g - g'‖ + C_n * δ(P, P') * ‖u'‖)`
with `C_n = n^2 + 24 n + 24 > 0`. -/
theorem norm_sub_le_norm_euclideanCauchyDataCLE_symm_mul (hα₀ : 0 < α) (hα₁ : α < 1)
    (a a' : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (b b' : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (c c' : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    {lam : ℝ} (hlam : 0 < lam)
    (ha : ∀ (p : slab (E := EuclideanSpace ℝ ι) t₀ t₁) (ξ : EuclideanSpace ℝ ι),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ)
    {u u' : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht}
    {f f' : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ}
    {g g' : CkHolderSpace 2 α (EuclideanSpace ℝ ι) ℝ}
    (hu : euclideanCauchyDataL hα₁.le a b c u = (f, g))
    (hu' : euclideanCauchyDataL hα₁.le a' b' c' u' = (f', g')) :
    ‖u - u'‖ ≤
      ‖(euclideanCauchyDataCLE ht hα₀ hα₁ a b c hlam ha).symm.toContinuousLinearMap‖ *
        (‖f - f'‖ + ‖g - g'‖ +
          ((Fintype.card ι : ℝ) ^ 2 + 24 * Fintype.card ι + 24) *
            euclideanCoeffDist a a' b b' c c' * ‖u'‖) := by
  let e := euclideanCauchyDataCLE ht hα₀ hα₁ a b c hlam ha
  let S := e.symm.toContinuousLinearMap
  have hdiff : e (u - u') =
      ((f - f') - (euclideanParabolicOperatorL hα₁.le a b c -
        euclideanParabolicOperatorL hα₁.le a' b' c') u', g - g') := by
    rw [map_sub, euclideanCauchyDataCLE_apply, euclideanCauchyDataCLE_apply,
      euclideanCauchyDataL_apply, euclideanCauchyDataL_apply, Prod.mk_sub_mk]
    rw [euclideanCauchyDataL_apply, Prod.mk.injEq] at hu hu'
    apply Prod.ext
    · simp only [_root_.sub_apply, hu.1, hu'.1]
      abel
    · simp only [hu.2, hu'.2]
  have hu_eq : u - u' = S (e (u - u')) := (e.symm_apply_apply (u - u')).symm
  have hnorm_e : ‖e (u - u')‖ ≤
      ‖f - f'‖ + ‖g - g'‖ +
        ((Fintype.card ι : ℝ) ^ 2 + 24 * Fintype.card ι + 24) *
          euclideanCoeffDist a a' b b' c c' * ‖u'‖ := by
    rw [hdiff, Prod.norm_def]
    have hP_sub : ‖(f - f') - (euclideanParabolicOperatorL hα₁.le a b c -
        euclideanParabolicOperatorL hα₁.le a' b' c') u'‖ ≤
        ‖f - f'‖ + ((Fintype.card ι : ℝ) ^ 2 + 24 * Fintype.card ι + 24) *
          euclideanCoeffDist a a' b b' c c' * ‖u'‖ :=
      (norm_sub_le _ _).trans (add_le_add le_rfl
        (norm_euclideanParabolicOperatorL_sub_apply_le hα₁.le a a' b b' c c' u'))
    refine max_le ?_ ?_
    · linarith [norm_nonneg (g - g')]
    · have hδ0 : 0 ≤ ((Fintype.card ι : ℝ) ^ 2 + 24 * Fintype.card ι + 24) *
          euclideanCoeffDist a a' b b' c c' * ‖u'‖ :=
        mul_nonneg (mul_nonneg (by positivity) (euclideanCoeffDist_nonneg a a' b b' c c'))
          (norm_nonneg u')
      linarith [norm_nonneg (f - f')]
  have hop := S.le_of_opNorm_le (le_rfl : ‖S‖ ≤ ‖S‖) (e (u - u'))
  rw [← hu_eq] at hop
  exact hop.trans (mul_le_mul_of_nonneg_left hnorm_e (norm_nonneg S))

/-- **Uniform coefficient-and-data perturbation stability across `(lam, Lam, K, T_max)`.**
Whenever `(a, b, c)` belongs to the `(lam, Lam, K)` uniformly parabolic class with
`t₁ - t₀ ≤ T_max` and `(a', b', c')` are arbitrary `C_b^{α, α/2}` coefficients on `ℝⁿ × [t₀, t₁]`,
any solutions of `L_P u = (f, g)` and `L_{P'} u' = (f', g')` satisfy
`‖u - u'‖ ≤ C * (‖f - f'‖ + ‖g - g'‖ + C_n * euclideanCoeffDist a a' b b' c c' * ‖u'‖)`
with `C` depending only on `(ι, α, lam, Lam, K, T_max)` and `C_n = n^2 + 24 n + 24 > 0` depending
only on `n = Fintype.card ι`. -/
theorem exists_norm_sub_le_of_euclideanCauchyDataL_eq
    (hα₀ : 0 < α) (hα₁ : α < 1) {lam Lam K T_max : ℝ}
    (hlam : 0 < lam) (hK : 0 ≤ K) (hT_max : 0 ≤ T_max) :
    let C_n : ℝ := (Fintype.card ι : ℝ) ^ 2 + 24 * Fintype.card ι + 24
    0 < C_n ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ {t₀ t₁ : ℝ} (ht : t₀ < t₁), t₁ - t₀ ≤ T_max →
      ∀ (a a' : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
        (b b' : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
        (c c' : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ),
        IsUniformlyParabolic a lam Lam →
        (∀ i j, ‖a i j‖ ≤ K) →
        (∀ i, ‖b i‖ ≤ K) →
        ‖c‖ ≤ K →
        ∀ {u u' : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht}
          {f f' : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ}
          {g g' : CkHolderSpace 2 α (EuclideanSpace ℝ ι) ℝ},
          euclideanCauchyDataL hα₁.le a b c u = (f, g) →
          euclideanCauchyDataL hα₁.le a' b' c' u' = (f', g') →
          ‖u - u'‖ ≤ C * (‖f - f'‖ + ‖g - g'‖ +
            C_n * euclideanCoeffDist a a' b b' c c' * ‖u'‖) := by
  intro C_n
  refine ⟨by dsimp [C_n]; positivity, ?_⟩
  obtain ⟨C_par, hC_pos, hC⟩ :=
    exists_norm_euclideanCauchyDataCLE_symm_le (ι := ι) hα₀ hα₁ hlam Lam hK hT_max
  refine ⟨2 * C_par, by positivity, fun {t₀ t₁} ht hT_le a a' b b' c c' ha haK hbK hcK
    {u u' f f' g g'} hu hu' ↦ ?_⟩
  have hbound := (hC ht hT_le a b c ha.lower_bound ha.upper_bound haK hbK hcK).2
  have hδ0 : 0 ≤ ‖f - f'‖ + ‖g - g'‖ + C_n * euclideanCoeffDist a a' b b' c c' * ‖u'‖ := by
    have hcn : 0 ≤ C_n := by dsimp [C_n]; positivity
    have := euclideanCoeffDist_nonneg a a' b b' c c'
    positivity
  exact (norm_sub_le_norm_euclideanCauchyDataCLE_symm_mul hα₀ hα₁ a a' b b' c c'
    hlam ha.lower_bound hu hu').trans (mul_le_mul_of_nonneg_right hbound hδ0)

end ForwardAndHomotopy

/-! ### Exponentially weighted variable-coefficient Cauchy solvability -/

section WeightedCauchy

variable {α : ℝ≥0} {ι : Type*} [Fintype ι] [DecidableEq ι] {t₀ t₁ : ℝ} {ht : t₀ < t₁}

/-- **Exponentially weighted variable-coefficient Cauchy solvability (general `C²` log-weight).**
Let `0 < α < 1`, `t₀ < t₁`, let `a, b, c` satisfy the hypotheses of the forward parabolic Cauchy
isomorphism on `ℝⁿ × [t₀, t₁]`, and let `ℓ : ℝⁿ → ℝ` be a `C²` spatial log-weight (possibly
unbounded) whose partial derivatives `∂ᵢℓ = dℓ i` and `∂ᵢ∂ⱼℓ = d2ℓ i j` belong to
`HolderSpace α (EuclideanSpace ℝ ι) ℝ`. Then the conjugated operator `P_ℓ` with identical leading
matrix `a` and lower-order coefficients `euclideanWeightedFirstOrderCoeff a b dℓ` and
`euclideanWeightedZerothOrderCoeff a b c dℓ d2ℓ` induces a forward Cauchy isomorphism and there
exists `C_ℓ ≥ 0` such that for any `f : ℝⁿ → ℝ → ℝ` and `g : ℝⁿ → ℝ` whose weighted pullbacks
`f_w(x, t) = exp (-ℓ x) * f(x, t)` and `g_w(x) = exp (-ℓ x) * g(x)` belong to
`HolderSpace α (slab t₀ t₁) ℝ` and `CkHolderSpace 2 α (EuclideanSpace ℝ ι) ℝ`, there exists a
**unique** `v : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht` such that
`u(x, t) := exp (ℓ x) * v(x, t)` solves `P u = f` on `ℝⁿ × [t₀, t₁]` (including endpoint time
derivatives) and `u(·, t₀) = g` on `ℝⁿ`, with `‖v‖ ≤ C_ℓ * (‖f_w‖ + ‖g_w‖)`. -/
theorem existsUnique_exp_mul_eq_of_euclideanParabolicOperatorL
    (hα₀ : 0 < α) (hα₁ : α < 1)
    (a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    {lam : ℝ} (hlam : 0 < lam)
    (ha : ∀ (p : slab (E := EuclideanSpace ℝ ι) t₀ t₁) (ξ : EuclideanSpace ℝ ι),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ)
    {ℓ : EuclideanSpace ℝ ι → ℝ} (hℓ : ContDiff ℝ 2 ℓ)
    (dℓ : ι → HolderSpace α (EuclideanSpace ℝ ι) ℝ)
    (d2ℓ : ι → ι → HolderSpace α (EuclideanSpace ℝ ι) ℝ)
    (hdℓ : ∀ i x, fderiv ℝ ℓ x (EuclideanSpace.single i 1) = dℓ i x)
    (hd2ℓ : ∀ i j x, fderiv ℝ (fderiv ℝ ℓ) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) = d2ℓ i j x) :
    Function.Bijective (euclideanCauchyDataL (ht := ht) hα₁.le a
      (euclideanWeightedFirstOrderCoeff a b dℓ)
      (euclideanWeightedZerothOrderCoeff a b c dℓ d2ℓ)) ∧
    ∃ C_ℓ : ℝ, 0 ≤ C_ℓ ∧
      ∀ (f : EuclideanSpace ℝ ι → ℝ → ℝ) (g : EuclideanSpace ℝ ι → ℝ)
        (f_w : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
        (g_w : CkHolderSpace 2 α (EuclideanSpace ℝ ι) ℝ),
        (∀ x (t : Icc t₀ t₁), f_w (slabMk x t) = Real.exp (-ℓ x) * f x t) →
        (∀ x, g_w x = Real.exp (-ℓ x) * g x) →
        (∃! v : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht,
          let u : EuclideanSpace ℝ ι → ℝ → ℝ := fun x s ↦
            Real.exp (ℓ x) * v (slabMk x (projIcc t₀ t₁ ht.le s))
          (∀ x (t : Icc t₀ t₁),
            derivWithin (u x) (Icc t₀ t₁) t -
              (∑ i, ∑ j, a i j (slabMk x t) * fderiv ℝ (fderiv ℝ fun y ↦ u y t) x
                  (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
                ∑ i, b i (slabMk x t) * fderiv ℝ (fun y ↦ u y t) x (EuclideanSpace.single i 1) +
                c (slabMk x t) * u x t) = f x t) ∧
          (∀ x, u x t₀ = g x)) ∧
        ∀ v : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht,
          (let u : EuclideanSpace ℝ ι → ℝ → ℝ := fun x s ↦
            Real.exp (ℓ x) * v (slabMk x (projIcc t₀ t₁ ht.le s))
          (∀ x (t : Icc t₀ t₁),
            derivWithin (u x) (Icc t₀ t₁) t -
              (∑ i, ∑ j, a i j (slabMk x t) * fderiv ℝ (fderiv ℝ fun y ↦ u y t) x
                  (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
                ∑ i, b i (slabMk x t) * fderiv ℝ (fun y ↦ u y t) x (EuclideanSpace.single i 1) +
                c (slabMk x t) * u x t) = f x t) ∧
          (∀ x, u x t₀ = g x)) →
          ‖v‖ ≤ C_ℓ * (‖f_w‖ + ‖g_w‖) := by
  let b_w := euclideanWeightedFirstOrderCoeff a b dℓ
  let c_w := euclideanWeightedZerothOrderCoeff a b c dℓ d2ℓ
  refine ⟨bijective_euclideanCauchyDataL ht hα₀ hα₁ a b_w c_w hlam ha, ?_⟩
  obtain ⟨C_ℓ, hC_ℓ, hbound, -⟩ :=
    exists_norm_euclideanCauchyDataCLE_symm_le_single ht hα₀ hα₁ a b_w c_w hlam ha
  let e_w := euclideanCauchyDataCLE ht hα₀ hα₁ a b_w c_w hlam ha
  refine ⟨C_ℓ, hC_ℓ.le, fun f g f_w g_w hf_w hg_w ↦ ?_⟩
  have hf_eq : ∀ x (t : Icc t₀ t₁), f x t = Real.exp (ℓ x) * f_w (slabMk x t) := fun x t ↦ by
    rw [hf_w x t, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hg_eq : ∀ x, g x = Real.exp (ℓ x) * g_w x := fun x ↦ by
    rw [hg_w x, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hsol_iff : ∀ v : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht,
      (let u : EuclideanSpace ℝ ι → ℝ → ℝ := fun x s ↦
        Real.exp (ℓ x) * v (slabMk x (projIcc t₀ t₁ ht.le s))
      (∀ x (t : Icc t₀ t₁),
        derivWithin (u x) (Icc t₀ t₁) t -
          (∑ i, ∑ j, a i j (slabMk x t) * fderiv ℝ (fderiv ℝ fun y ↦ u y t) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
            ∑ i, b i (slabMk x t) * fderiv ℝ (fun y ↦ u y t) x (EuclideanSpace.single i 1) +
            c (slabMk x t) * u x t) = f x t) ∧
      (∀ x, u x t₀ = g x)) ↔ e_w.symm (f_w, g_w) = v := by
    intro v
    dsimp only
    let u : EuclideanSpace ℝ ι → ℝ → ℝ := fun x s ↦
      Real.exp (ℓ x) * v (slabMk x (projIcc t₀ t₁ ht.le s))
    have hu_slab : ∀ y (s : Icc t₀ t₁), u y s = Real.exp (ℓ y) * v (slabMk y s) := fun y s ↦ by
      simp [u, projIcc_val]
    have hconj := fun x (t : Icc t₀ t₁) ↦
      exp_mul_euclideanParabolicOperatorL_eq (a := a) (b := b) (c := c)
        hα₁.le hℓ hdℓ hd2ℓ v hu_slab x t
    rw [euclideanCauchyDataCLE_symm_eq_iff]
    constructor
    · rintro ⟨hP, hinit⟩
      refine ⟨HolderSpace.ext fun p ↦ ?_, CkHolderSpace.ext fun x ↦ ?_⟩
      · rw [← slabMk_space_slabTime p]
        have hp := hP (p : ParabolicSpaceTime _).space (slabTime p)
        rw [← hconj, hf_eq] at hp
        exact mul_left_cancel₀ (Real.exp_pos _).ne' hp
      · have hx := hinit x
        have ht0 : projIcc t₀ t₁ ht.le t₀ = ⟨t₀, left_mem_Icc.2 ht.le⟩ :=
          projIcc_of_mem ht.le (left_mem_Icc.2 ht.le)
        simp only [ht0, hg_eq x] at hx
        rw [spatialTraceL_apply]
        exact mul_left_cancel₀ (Real.exp_pos _).ne' hx
    · rintro ⟨hPv, htrv⟩
      refine ⟨fun x t ↦ ?_, fun x ↦ ?_⟩
      · rw [← hconj x t, hf_eq x t]
        exact congrArg (Real.exp (ℓ x) * ·) (congrArg (· (slabMk x t)) hPv)
      · have ht0 : projIcc t₀ t₁ ht.le t₀ = ⟨t₀, left_mem_Icc.2 ht.le⟩ :=
          projIcc_of_mem ht.le (left_mem_Icc.2 ht.le)
        simp only [ht0, hg_eq x, ← spatialTraceL_apply, htrv]
  refine ⟨⟨e_w.symm (f_w, g_w), (hsol_iff _).2 rfl, fun v hv ↦ ((hsol_iff v).1 hv).symm⟩,
    fun v hv ↦ ?_⟩
  rw [← (hsol_iff v).1 hv]
  dsimp only [e_w]
  exact hbound f_w g_w

private theorem contDiff_log_one_add_exp_coord_and_exists_fderiv_eq (hα : α ≤ 1) (i₀ : ι) :
    ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ ι ↦ Real.log (1 + Real.exp (x i₀))) ∧
    ∃ (dℓ : ι → HolderSpace α (EuclideanSpace ℝ ι) ℝ)
      (d2ℓ : ι → ι → HolderSpace α (EuclideanSpace ℝ ι) ℝ),
      (∀ i x, fderiv ℝ (fun x : EuclideanSpace ℝ ι ↦ Real.log (1 + Real.exp (x i₀))) x
        (EuclideanSpace.single i 1) = dℓ i x) ∧
      ∀ i j x, fderiv ℝ (fderiv ℝ fun x : EuclideanSpace ℝ ι ↦ Real.log (1 + Real.exp (x i₀))) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = d2ℓ i j x := by
  let P : EuclideanSpace ℝ ι →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := ι) i₀
  let S : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
      (EuclideanSpace.single (default : Fin 1) (1 : ℝ))
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ (Fin 1) := S.comp P
  obtain ⟨hCD1, dℓ₁, d2ℓ₁, hd1, hd2⟩ :=
    TauCeti.contDiff_log_one_add_exp_and_exists_fderiv_eq (α := α) (ι := Fin 1) hα
  let ℓ₁ : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ Real.log (1 + Real.exp (y default))
  have hcomp : (fun x : EuclideanSpace ℝ ι ↦ Real.log (1 + Real.exp (x i₀))) = ℓ₁ ∘ L := by
    ext x
    have hLx : (L x) default = x i₀ := by simp [L, S, P]
    simp only [Function.comp_apply, ℓ₁, hLx]
  refine ⟨hcomp ▸ hCD1.comp L.contDiff, ?_⟩
  let f₀ : HolderSpace α (EuclideanSpace ℝ ι) ℝ :=
    HolderSpace.compLipschitzL L L.lipschitzWith (dℓ₁ default)
  let f₁ : HolderSpace α (EuclideanSpace ℝ ι) ℝ :=
    HolderSpace.compLipschitzL L L.lipschitzWith (d2ℓ₁ default default)
  have hsingle_eq : ∀ u₁ u₂ : EuclideanSpace ℝ (Fin 1), u₁ default = u₂ default → u₁ = u₂ :=
    fun u₁ u₂ h ↦ by ext k; rwa [Subsingleton.elim k default]
  refine ⟨fun i ↦ if i = i₀ then f₀ else 0,
    fun i j ↦ if i = i₀ ∧ j = i₀ then f₁ else 0, fun i x ↦ ?_, fun i j x ↦ ?_⟩
  · have hfx : fderiv ℝ (ℓ₁ ∘ L) x = (fderiv ℝ ℓ₁ (L x)).comp L :=
      (((hCD1.differentiable (by simp) (L x)).hasFDerivAt).comp x L.hasFDerivAt).fderiv
    rw [hcomp, hfx, ContinuousLinearMap.comp_apply]
    by_cases hi : i = i₀
    · simp only [hi, ↓reduceIte]
      have harg : L (EuclideanSpace.single i₀ 1) =
          @EuclideanSpace.single (Fin 1) ℝ _ (fun a b ↦ decidableEq_of_subsingleton a b)
            default 1 :=
        hsingle_eq _ _ (by simp [L, S, P])
      rw [harg, hd1 default (L x)]
      exact (HolderSpace.compLipschitzL_apply L.lipschitzWith (dℓ₁ default) x).symm
    · have hL0 : L (EuclideanSpace.single i 1) = 0 :=
        hsingle_eq _ _ (by simp [L, S, P, hi])
      rw [hL0, map_zero]
      simp [hi]
  · let Rcomp : (EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) →L[ℝ] (EuclideanSpace ℝ ι →L[ℝ] ℝ) :=
      (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ (Fin 1)) ℝ).flip L
    have hf1_eq : fderiv ℝ (ℓ₁ ∘ L) = fun y ↦ Rcomp (fderiv ℝ ℓ₁ (L y)) := funext fun y ↦
      (((hCD1.differentiable (by simp) (L y)).hasFDerivAt).comp y L.hasFDerivAt).fderiv
    have hCD_d1 : ContDiff ℝ 1 (fderiv ℝ ℓ₁) := hCD1.fderiv_right (m := 1) (by simp)
    have hf2 : HasFDerivAt (fderiv ℝ (ℓ₁ ∘ L))
        (Rcomp.comp ((fderiv ℝ (fderiv ℝ ℓ₁) (L x)).comp L)) x := by
      rw [hf1_eq]
      exact Rcomp.hasFDerivAt.comp x
        (((hCD_d1.differentiable one_ne_zero (L x)).hasFDerivAt).comp x L.hasFDerivAt)
    rw [hcomp, hf2.fderiv]
    simp only [ContinuousLinearMap.comp_apply, Rcomp, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.compL_apply]
    by_cases h : i = i₀ ∧ j = i₀
    · rcases h with ⟨hi, hj⟩
      simp only [hi, hj, and_self, ↓reduceIte]
      have harg_eq : L (EuclideanSpace.single i₀ 1) =
          @EuclideanSpace.single (Fin 1) ℝ _ (fun a b ↦ decidableEq_of_subsingleton a b)
            default 1 :=
        hsingle_eq _ _ (by simp [L, S, P])
      rw [harg_eq, hd2 default default (L x)]
      exact (HolderSpace.compLipschitzL_apply L.lipschitzWith (d2ℓ₁ default default) x).symm
    · simp only [h, ↓reduceIte, HolderSpace.zero_apply]
      rcases not_and_or.mp h with hi | hj
      · rw [hsingle_eq (L (EuclideanSpace.single i 1)) 0 (by simp [L, S, P, hi]), map_zero,
          _root_.zero_apply]
      · rw [hsingle_eq (L (EuclideanSpace.single j 1)) 0 (by simp [L, S, P, hj]), map_zero]

omit [Fintype ι] [DecidableEq ι] in
private theorem not_bddAbove_range_one_add_exp_coord (i₀ : ι) :
    ¬ BddAbove (range fun x : EuclideanSpace ℝ ι ↦ 1 + Real.exp (x i₀)) := by
  classical
  rintro ⟨M, hM⟩
  have hmem : 1 + Real.exp (max M 0) ∈ range fun x : EuclideanSpace ℝ ι ↦ 1 + Real.exp (x i₀) :=
    ⟨EuclideanSpace.single i₀ (max M 0), by simp⟩
  have hle := hM hmem
  have hexp : max M 0 < Real.exp (max M 0) :=
    (lt_add_one (max M 0)).trans_le (Real.add_one_le_exp (max M 0))
  linarith [le_max_left M 0]

/-- **Asymmetric exponential spatial weight Cauchy solvability (`w(x) = 1 + exp (x i₀)`).**
Along any coordinate `i₀ : ι` on `ℝⁿ = EuclideanSpace ℝ ι`, the weight `w(x) = 1 + exp (x i₀)` is
unbounded above, yet for every uniformly parabolic operator `P` with `C_b^{α, α/2}` coefficients
(`0 < α < 1`) and every forcing `f` and initial datum `g` satisfying
`(1 + exp (x i₀))⁻¹ * f ∈ HolderSpace α (slab t₀ t₁) ℝ` and
`(1 + exp (x i₀))⁻¹ * g ∈ CkHolderSpace 2 α (EuclideanSpace ℝ ι) ℝ`, there exists a unique
`v ∈ ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht` such that
`u(x, t) = (1 + exp (x i₀)) * v(x, t)` solves `P u = f` on `ℝⁿ × [t₀, t₁]` and `u(·, t₀) = g` on
`ℝⁿ`, obeying the weighted Schauder estimate `‖v‖ ≤ C_w * (‖f_w‖ + ‖g_w‖)`. -/
theorem existsUnique_one_add_exp_coord_mul_eq
    (hα₀ : 0 < α) (hα₁ : α < 1) (i₀ : ι)
    (a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    {lam : ℝ} (hlam : 0 < lam)
    (ha : ∀ (p : slab (E := EuclideanSpace ℝ ι) t₀ t₁) (ξ : EuclideanSpace ℝ ι),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ) :
    ¬ BddAbove (range fun x : EuclideanSpace ℝ ι ↦ 1 + Real.exp (x i₀)) ∧
    ∃ C_w : ℝ, 0 ≤ C_w ∧
      ∀ (f : EuclideanSpace ℝ ι → ℝ → ℝ) (g : EuclideanSpace ℝ ι → ℝ)
        (f_w : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
        (g_w : CkHolderSpace 2 α (EuclideanSpace ℝ ι) ℝ),
        (∀ x (t : Icc t₀ t₁), f_w (slabMk x t) = (1 + Real.exp (x i₀))⁻¹ * f x t) →
        (∀ x, g_w x = (1 + Real.exp (x i₀))⁻¹ * g x) →
        (∃! v : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht,
          let u : EuclideanSpace ℝ ι → ℝ → ℝ := fun x s ↦
            (1 + Real.exp (x i₀)) * v (slabMk x (projIcc t₀ t₁ ht.le s))
          (∀ x (t : Icc t₀ t₁),
            derivWithin (u x) (Icc t₀ t₁) t -
              (∑ i, ∑ j, a i j (slabMk x t) * fderiv ℝ (fderiv ℝ fun y ↦ u y t) x
                  (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
                ∑ i, b i (slabMk x t) * fderiv ℝ (fun y ↦ u y t) x (EuclideanSpace.single i 1) +
                c (slabMk x t) * u x t) = f x t) ∧
          (∀ x, u x t₀ = g x)) ∧
        ∀ v : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht,
          (let u : EuclideanSpace ℝ ι → ℝ → ℝ := fun x s ↦
            (1 + Real.exp (x i₀)) * v (slabMk x (projIcc t₀ t₁ ht.le s))
          (∀ x (t : Icc t₀ t₁),
            derivWithin (u x) (Icc t₀ t₁) t -
              (∑ i, ∑ j, a i j (slabMk x t) * fderiv ℝ (fderiv ℝ fun y ↦ u y t) x
                  (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
                ∑ i, b i (slabMk x t) * fderiv ℝ (fun y ↦ u y t) x (EuclideanSpace.single i 1) +
                c (slabMk x t) * u x t) = f x t) ∧
          (∀ x, u x t₀ = g x)) →
          ‖v‖ ≤ C_w * (‖f_w‖ + ‖g_w‖) := by
  refine ⟨not_bddAbove_range_one_add_exp_coord i₀, ?_⟩
  obtain ⟨hCD, dℓ, d2ℓ, hdℓ, hd2ℓ⟩ :=
    contDiff_log_one_add_exp_coord_and_exists_fderiv_eq (α := α) hα₁.le i₀
  have hexp_ℓ : ∀ x : EuclideanSpace ℝ ι,
      Real.exp (Real.log (1 + Real.exp (x i₀))) = 1 + Real.exp (x i₀) :=
    fun x ↦ Real.exp_log (by positivity)
  have hexp_neg_ℓ : ∀ x : EuclideanSpace ℝ ι,
      Real.exp (-Real.log (1 + Real.exp (x i₀))) = (1 + Real.exp (x i₀))⁻¹ :=
    fun x ↦ by rw [Real.exp_neg, hexp_ℓ]
  obtain ⟨_, C_w, hC_w, hgen⟩ :=
    existsUnique_exp_mul_eq_of_euclideanParabolicOperatorL (ht := ht) hα₀ hα₁ a b c hlam ha
      (hCD.of_le (by simp)) dℓ d2ℓ hdℓ hd2ℓ
  refine ⟨C_w, hC_w, fun f g f_w g_w hf_w hg_w ↦ ?_⟩
  have h := hgen f g f_w g_w
    (fun x t ↦ by rw [hexp_neg_ℓ]; exact hf_w x t)
    (fun x ↦ by rw [hexp_neg_ℓ]; exact hg_w x)
  simpa only [hexp_ℓ] using h

/-- Multi-dimensional (`[Nontrivial ι]`) non-vacuity and perturbation witness on
`EuclideanSpace ℝ ι`: along distinct coordinate axes `i₀ ≠ i₁`, distinct uniformly parabolic
operators `(a, b, c)` and `(a', b', c')` with `0 < euclideanCoeffDist a a' b b' c c'` induce
forward and terminal-value backward Cauchy isomorphisms on `[0, 1]`, and the unbounded spatial
weight `x ↦ 1 + exp (x i₀)` yields unique weighted Cauchy solvability for the unbounded forcing
`(x, t) ↦ 1 + exp (x i₀)`. -/
theorem exists_nontrivial_cauchy_isomorphism_and_weighted_witness [Nontrivial ι] :
    let h01 : (0 : ℝ) < 1 := zero_lt_one
    let α₀ : ℝ≥0 := ⟨1 / 2, by norm_num⟩
    have hα₀_le : α₀ ≤ 1 := by change (1 / 2 : ℝ) ≤ 1; norm_num
    ∃ (a a' : ι → ι → HolderSpace α₀ (slab (E := EuclideanSpace ℝ ι) 0 1) ℝ)
      (b b' : ι → HolderSpace α₀ (slab (E := EuclideanSpace ℝ ι) 0 1) ℝ)
      (c c' : HolderSpace α₀ (slab (E := EuclideanSpace ℝ ι) 0 1) ℝ)
      (i₀ i₁ : ι) (C_w : ℝ),
      i₀ ≠ i₁ ∧ 0 ≤ C_w ∧
      IsUniformlyParabolic a 1 1 ∧ IsUniformlyParabolic a' 2 2 ∧
      0 < euclideanCoeffDist a a' b b' c c' ∧
      Function.Bijective (euclideanCauchyDataL (ht := h01) hα₀_le a b c) ∧
      Function.Bijective (euclideanCauchyDataL (ht := h01) hα₀_le a' b' c') ∧
      Function.Bijective (euclideanTerminalDataL (ht := h01) hα₀_le a b c) ∧
      ¬ BddAbove (range fun x : EuclideanSpace ℝ ι ↦ 1 + Real.exp (x i₀)) ∧
      (∃! v : ParabolicC2HolderSpace α₀ (EuclideanSpace ℝ ι) ℝ h01,
        let u : EuclideanSpace ℝ ι → ℝ → ℝ := fun x s ↦
          (1 + Real.exp (x i₀)) * v (slabMk x (projIcc 0 1 h01.le s))
        (∀ x (t : Icc (0 : ℝ) 1),
          derivWithin (u x) (Icc 0 1) t -
            (∑ i, ∑ j, a i j (slabMk x t) * fderiv ℝ (fderiv ℝ fun y ↦ u y t) x
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
              ∑ i, b i (slabMk x t) * fderiv ℝ (fun y ↦ u y t) x (EuclideanSpace.single i 1) +
              c (slabMk x t) * u x t) = 1 + Real.exp (x i₀)) ∧
        (∀ x, u x 0 = 0)) ∧
      ∀ v : ParabolicC2HolderSpace α₀ (EuclideanSpace ℝ ι) ℝ h01,
        (let u : EuclideanSpace ℝ ι → ℝ → ℝ := fun x s ↦
          (1 + Real.exp (x i₀)) * v (slabMk x (projIcc 0 1 h01.le s))
        (∀ x (t : Icc (0 : ℝ) 1),
          derivWithin (u x) (Icc 0 1) t -
            (∑ i, ∑ j, a i j (slabMk x t) * fderiv ℝ (fderiv ℝ fun y ↦ u y t) x
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
              ∑ i, b i (slabMk x t) * fderiv ℝ (fun y ↦ u y t) x (EuclideanSpace.single i 1) +
              c (slabMk x t) * u x t) = 1 + Real.exp (x i₀)) ∧
        (∀ x, u x 0 = 0)) →
        ‖v‖ ≤ C_w * ‖HolderSpace.const (α := α₀)
          (X := slab (E := EuclideanSpace ℝ ι) 0 1) (1 : ℝ)‖ := by
  intro h01 α₀ hα₀_le
  obtain ⟨i₀, i₁, hi₀₁⟩ := exists_pair_ne ι
  have hα₀ : (0 : ℝ≥0) < α₀ := by change (0 : ℝ) < 1 / 2; norm_num
  have hα₁ : α₀ < 1 := by change (1 / 2 : ℝ) < 1; norm_num
  let a : ι → ι → HolderSpace α₀ (slab (E := EuclideanSpace ℝ ι) 0 1) ℝ :=
    fun i j ↦ HolderSpace.const ((1 : Matrix ι ι ℝ) i j)
  let a' := fun i j ↦ (2 : ℝ) • a i j
  let c' : HolderSpace α₀ (slab (E := EuclideanSpace ℝ ι) 0 1) ℝ := HolderSpace.const 1
  have ha : IsUniformlyParabolic a 1 1 := isUniformlyParabolic_one
  have ha' : IsUniformlyParabolic a' 2 2 := by simpa [a'] using ha.smul (by norm_num : (0 : ℝ) < 2)
  have hdist : 0 < euclideanCoeffDist a a' 0 0 0 c' := by
    rw [euclideanCoeffDist_def]
    let p₀ : slab (E := EuclideanSpace ℝ ι) 0 1 := slabMk 0 ⟨0, left_mem_Icc.2 h01.le⟩
    have hc_le : 1 ≤ ‖(0 : HolderSpace α₀ (slab (E := EuclideanSpace ℝ ι) 0 1) ℝ) - c'‖ := by
      rw [zero_sub, norm_neg]
      simpa [c'] using HolderSpace.norm_apply_le c' p₀
    exact add_pos_of_nonneg_of_pos (add_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))
      (zero_lt_one.trans_le hc_le)
  obtain ⟨hbdd, C_w, hC_w, hsol⟩ :=
    existsUnique_one_add_exp_coord_mul_eq (ht := h01) hα₀ hα₁ i₀ a 0 0 ha.lam_pos ha.lower_bound
  have huniq := hsol (fun x _ ↦ 1 + Real.exp (x i₀)) (fun _ ↦ 0) (HolderSpace.const 1) 0
    (fun x _ ↦ by
      simp only [HolderSpace.const_apply]
      exact (inv_mul_cancel₀ (by positivity)).symm)
    (fun _ ↦ by simp)
  rw [norm_zero, add_zero] at huniq
  exact ⟨a, a', 0, 0, 0, c', i₀, i₁, C_w, hi₀₁, hC_w, ha, ha', hdist,
    bijective_euclideanCauchyDataL h01 hα₀ hα₁ a 0 0 ha.lam_pos ha.lower_bound,
    bijective_euclideanCauchyDataL h01 hα₀ hα₁ a' 0 c' ha'.lam_pos ha'.lower_bound,
    bijective_euclideanTerminalDataL h01 hα₀ hα₁ a 0 0 ha.lam_pos ha.lower_bound, hbdd, huniq⟩

end WeightedCauchy

end TauCeti.ParabolicC2HolderSpace
