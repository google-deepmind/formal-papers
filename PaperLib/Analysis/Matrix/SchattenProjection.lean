module

public import PaperLib.Analysis.Matrix.SchattenDuality
public import PaperLib.Optimization.GameTheory.VariationalInequality

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Frobenius Metric Projections onto Symmetric, PSD, and Shifted PSD Schatten Balls

Building on `PaperLib.Analysis.Matrix.SchattenDuality`, this module develops closed-form
Frobenius metric projections onto symmetric, positive-semidefinite, and shifted
positive-semidefinite Schatten `p`-balls across extended exponents `1 ≤ p ≤ ⊤`:

1. **Closed `ℓ_p` and matrix Schatten balls and Hilbert metric projections**: definitions,
   nonemptiness, closedness, compactness, convexity, distance-optimality, and obtuse-angle
   variational characterizations (`GameTheory.hilbertProjection`) for `Matrix.lpClosedBall`,
   `Matrix.symmSchattenBall`, `Matrix.psdSchattenBall`, and `Matrix.shiftedPsdSchattenBall`.
2. **Symmetric diagonal pinching and spectral reduction**: diagonal pinching
   `‖WithLp.toLp p (Matrix.diag M)‖ ≤ schattenLPNorm p M` via orthogonal diagonalization and
   Jensen's inequality on doubly stochastic squared-entry weights, and Beck's spectral reduction
   `projSymmSchattenBall p hp r hr (U * diagonal lam * Uᵀ) =`
   `U * diagonal (projLpClosedBall p hp r hr lam) * Uᵀ`.
3. **Orthant and positive-semidefinite cone preservation**: nonnegative-orthant invariance of
   `projLpClosedBall`, PSD cone preservation of `projSymmSchattenBall`, identity
   `projPsdSchattenBall = projSymmSchattenBall` on positive-semidefinite inputs, the shifted PSD
   projection formula `projShiftedPsdSchattenBall S₀ hS₀ p hp r hr X =`
   `S₀ + projSymmSchattenBall p hp r hr (X - S₀)` under `(X - S₀).PosSemidef`, and concrete
   `Fin 2` attainment and indefinite separation witnesses.

## Main declarations

- **`ℓ_p` ball & Euclidean projection**: `Matrix.lpClosedBall`, `Matrix.projLpClosedBall`
  (`_def`, `mem_lpClosedBall_iff`, `_nonempty`, `isClosed_`, `isCompact_`, `convex_`,
  `projLpClosedBall_mem`, `norm_sub_projLpClosedBall_le`, `isLeast_norm_sub_lpClosedBall`,
  `eq_projLpClosedBall_iff`, `eq_projLpClosedBall_iff_forall_norm_sub_le`,
  `projLpClosedBall_eq_self`, `projLpClosedBall_nonneg_of_nonneg`).
- **Matrix Schatten balls & Frobenius projections**: `Matrix.symmSchattenBall`,
  `Matrix.psdSchattenBall`, `Matrix.shiftedPsdSchattenBall`, `Matrix.projSymmSchattenBall`,
  `Matrix.projPsdSchattenBall`, `Matrix.projShiftedPsdSchattenBall` (with `_def`, `mem_*_iff`,
  `psdSchattenBall_subset_symmSchattenBall`, `_nonempty`, `isClosed_`, `isCompact_`, `convex_`,
  `proj*_mem`, `norm_sub_proj*_le`, `isLeast_norm_sub_*`, `eq_proj*_iff`,
  `eq_proj*_iff_forall_norm_sub_le`, `proj*_eq_self`).
- **Diagonal pinching, spectral reduction & PSD preservation**:
  `Matrix.norm_toLp_diag_le_schattenLPNorm`,
  `Matrix.projSymmSchattenBall_orthogonal_conj_diagonal`,
  `Matrix.posSemidef_projSymmSchattenBall_of_posSemidef`,
  `Matrix.projPsdSchattenBall_eq_projSymmSchattenBall_of_posSemidef`,
  `Matrix.projShiftedPsdSchattenBall_eq_add_projSymmSchattenBall`,
  `Matrix.posSemidef_projShiftedPsdSchattenBall_sub`,
  `Matrix.projPsdSchattenBall_eq_projSymmSchattenBall_fin_two`,
  `Matrix.projPsdSchattenBall_ne_projSymmSchattenBall_fin_two`.

## References

* Feras Al Taha, Eilyan Bitar, *Distributionally Robust Regret Optimal Control Under
  Moment-Based Ambiguity Sets*, arXiv:2512.10906 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ENNReal InnerProductSpace Matrix

namespace Matrix

/-! ### 1. Generic Hilbert-Projection Optimality Helpers -/

section HilbertProjectionHelpers

private lemma piLp_norm_zero_aux {ι : Type*} [Fintype ι] (p : ℝ≥0∞) :
    ‖WithLp.toLp p (0 : ι → ℝ)‖ = 0 := by
  rcases p.trichotomy with rfl | rfl | hp
  · simp [PiLp.norm_eq_card]
  · simp
  · rw [PiLp.norm_eq_sum hp]
    simp [Real.zero_rpow hp.ne', Real.zero_rpow (inv_pos.mpr hp).ne']

private lemma piLp_norm_abs_aux {ι : Type*} [Fintype ι] (p : ℝ≥0∞) (f : ι → ℝ) :
    ‖WithLp.toLp p (fun i ↦ |f i|)‖ = ‖WithLp.toLp p f‖ := by
  rcases p.trichotomy with rfl | rfl | hp
  · simp [PiLp.norm_eq_card]
  · simp [PiLp.norm_eq_ciSup]
  · simp [PiLp.norm_eq_sum hp]

private lemma hilbertProj_pythag_aux {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Set E) (hne : K.Nonempty) (hcpl : IsComplete K) (hconv : Convex ℝ K) (z : E) {y : E}
    (hy : y ∈ K) :
    ‖z - GameTheory.hilbertProjection K hne hcpl hconv z‖ ^ 2 +
      ‖y - GameTheory.hilbertProjection K hne hcpl hconv z‖ ^ 2 ≤ ‖z - y‖ ^ 2 := by
  set q := GameTheory.hilbertProjection K hne hcpl hconv z
  have hvi : ⟪z - q, y - q⟫_ℝ ≤ 0 := GameTheory.inner_hilbertProjection_le_zero hne hcpl hconv z hy
  have hsub : z - y = (z - q) - (y - q) := by abel
  have hexp := norm_sub_sq_real (z - q) (y - q)
  rw [← hsub] at hexp
  linarith

private lemma hilbertProj_norm_le_aux {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Set E) (hne : K.Nonempty) (hcpl : IsComplete K) (hconv : Convex ℝ K) (z : E) {y : E}
    (hy : y ∈ K) : ‖z - GameTheory.hilbertProjection K hne hcpl hconv z‖ ≤ ‖z - y‖ := by
  have hpy := hilbertProj_pythag_aux K hne hcpl hconv z hy
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
    (by linarith [sq_nonneg ‖y - GameTheory.hilbertProjection K hne hcpl hconv z‖])

private lemma hilbertProj_isLeast_aux {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Set E) (hne : K.Nonempty) (hcpl : IsComplete K) (hconv : Convex ℝ K) (z : E) :
    IsLeast ((fun y ↦ ‖z - y‖) '' K) ‖z - GameTheory.hilbertProjection K hne hcpl hconv z‖ :=
  ⟨⟨_, GameTheory.hilbertProjection_mem K hne hcpl hconv z, rfl⟩,
    by rintro _ ⟨y, hy, rfl⟩; exact hilbertProj_norm_le_aux K hne hcpl hconv z hy⟩

private lemma eq_hilbertProj_iff_norm_le_aux {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (K : Set E) (hne : K.Nonempty) (hcpl : IsComplete K)
    (hconv : Convex ℝ K) (z q : E) :
    q = GameTheory.hilbertProjection K hne hcpl hconv z ↔
      q ∈ K ∧ ∀ y ∈ K, ‖z - q‖ ≤ ‖z - y‖ := by
  set p := GameTheory.hilbertProjection K hne hcpl hconv z
  refine ⟨fun h ↦ h ▸ ⟨GameTheory.hilbertProjection_mem K hne hcpl hconv z,
    fun _ hy ↦ hilbertProj_norm_le_aux K hne hcpl hconv z hy⟩, fun ⟨hqK, hmin⟩ ↦ ?_⟩
  have hsq := pow_le_pow_left₀ (norm_nonneg _)
    (hmin p (GameTheory.hilbertProjection_mem K hne hcpl hconv z)) 2
  have hpy := hilbertProj_pythag_aux K hne hcpl hconv z hqK
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith [norm_nonneg (q - p)]))

end HilbertProjectionHelpers

/-! ### 2. Closed `ℓ_p` Ball and Euclidean Metric Projection -/

section LpClosedBallProjection

variable {n : Type*} [Fintype n]

/-- Closed `ℓ_p` ball `{v : EuclideanSpace ℝ n | ‖WithLp.toLp p v.ofLp‖ ≤ r}` inside
`EuclideanSpace ℝ n`. -/
def lpClosedBall (p : ℝ≥0∞) (r : ℝ) : Set (EuclideanSpace ℝ n) :=
  {v : EuclideanSpace ℝ n | ‖WithLp.toLp p v.ofLp‖ ≤ r}

/-- Definitional expansion of `Matrix.lpClosedBall`. -/
theorem lpClosedBall_def (p : ℝ≥0∞) (r : ℝ) :
    lpClosedBall (n := n) p r = {v : EuclideanSpace ℝ n | ‖WithLp.toLp p v.ofLp‖ ≤ r} := rfl

@[simp, grind =]
theorem mem_lpClosedBall_iff {p : ℝ≥0∞} {r : ℝ} {v : EuclideanSpace ℝ n} :
    v ∈ lpClosedBall p r ↔ ‖WithLp.toLp p v.ofLp‖ ≤ r := Iff.rfl

/-- `Matrix.lpClosedBall p r` is nonempty when `0 ≤ r`. -/
theorem lpClosedBall_nonempty (p : ℝ≥0∞) {r : ℝ} (hr : 0 ≤ r) :
    (lpClosedBall (n := n) p r).Nonempty :=
  ⟨0, by simpa only [mem_lpClosedBall_iff, WithLp.ofLp_zero] using
    (piLp_norm_zero_aux p).le.trans hr⟩

/-- `Matrix.lpClosedBall p r` is closed in `EuclideanSpace ℝ n` for `1 ≤ p`. -/
theorem isClosed_lpClosedBall {p : ℝ≥0∞} (hp : 1 ≤ p) (r : ℝ) :
    IsClosed (lpClosedBall (n := n) p r) := by
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  exact isClosed_le
    (continuous_norm.comp ((PiLp.continuous_toLp p _).comp (PiLp.continuous_ofLp 2 _)))
    continuous_const

/-- `Matrix.lpClosedBall p r` is compact in `EuclideanSpace ℝ n` for `1 ≤ p`. -/
theorem isCompact_lpClosedBall {p : ℝ≥0∞} (hp : 1 ≤ p) (r : ℝ) :
    IsCompact (lpClosedBall (n := n) p r) := by
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  set B := max r 0
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ n)
    (Real.sqrt (Fintype.card n : ℝ) * B)).of_isClosed_subset (isClosed_lpClosedBall hp r)
    fun v hv ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have hcoord (i : n) : ‖v i‖ ≤ B :=
    (PiLp.norm_apply_le (WithLp.toLp p v.ofLp) i).trans (hv.trans (le_max_left r 0))
  have hsq : ‖v‖ ^ 2 ≤ (Real.sqrt (Fintype.card n : ℝ) * B) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc ∑ i : n, ‖v i‖ ^ 2 ≤ ∑ _i : n, B ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hcoord i) 2
      _ = (Fintype.card n : ℝ) * B ^ 2 := by simp
  exact le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (Real.sqrt_nonneg _) (le_max_right r 0)) hsq

/-- `Matrix.lpClosedBall p r` is convex for `1 ≤ p`. -/
theorem convex_lpClosedBall {p : ℝ≥0∞} (hp : 1 ≤ p) (r : ℝ) :
    Convex ℝ (lpClosedBall (n := n) p r) := by
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  intro x hx y hy a b ha hb hab
  rw [mem_lpClosedBall_iff] at hx hy ⊢
  calc ‖WithLp.toLp p (a • x + b • y).ofLp‖
      = ‖a • WithLp.toLp p x.ofLp + b • WithLp.toLp p y.ofLp‖ := rfl
    _ ≤ ‖a • WithLp.toLp p x.ofLp‖ + ‖b • WithLp.toLp p y.ofLp‖ := norm_add_le _ _
    _ = a * ‖WithLp.toLp p x.ofLp‖ + b * ‖WithLp.toLp p y.ofLp‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * r + b * r := add_le_add (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_left hy hb)
    _ = r := by rw [← add_mul, hab, one_mul]

/-- Euclidean (`ℓ_2`) metric projection onto `Matrix.lpClosedBall p r`. -/
noncomputable def projLpClosedBall (p : ℝ≥0∞) (hp : 1 ≤ p) (r : ℝ) (hr : 0 ≤ r)
    (v : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  GameTheory.hilbertProjection (lpClosedBall (n := n) p r) (lpClosedBall_nonempty p hr)
    (isCompact_lpClosedBall hp r).isComplete (convex_lpClosedBall hp r) v

/-- Definitional expansion of `Matrix.projLpClosedBall`. -/
theorem projLpClosedBall_def (p : ℝ≥0∞) (hp : 1 ≤ p) (r : ℝ) (hr : 0 ≤ r)
    (v : EuclideanSpace ℝ n) :
    projLpClosedBall p hp r hr v =
      GameTheory.hilbertProjection (lpClosedBall (n := n) p r) (lpClosedBall_nonempty p hr)
        (isCompact_lpClosedBall hp r).isComplete (convex_lpClosedBall hp r) v := rfl

/-- Membership of `Matrix.projLpClosedBall` in `Matrix.lpClosedBall p r`. -/
theorem projLpClosedBall_mem (p : ℝ≥0∞) (hp : 1 ≤ p) (r : ℝ) (hr : 0 ≤ r)
    (v : EuclideanSpace ℝ n) : projLpClosedBall p hp r hr v ∈ lpClosedBall p r :=
  GameTheory.hilbertProjection_mem (lpClosedBall (n := n) p r) _ _ _ v

/-- Euclidean distance optimality of `Matrix.projLpClosedBall`. -/
theorem norm_sub_projLpClosedBall_le {p : ℝ≥0∞} (hp : 1 ≤ p) {r : ℝ} (hr : 0 ≤ r)
    (v : EuclideanSpace ℝ n) {y : EuclideanSpace ℝ n} (hy : y ∈ lpClosedBall p r) :
    ‖v - projLpClosedBall p hp r hr v‖ ≤ ‖v - y‖ :=
  hilbertProj_norm_le_aux (lpClosedBall (n := n) p r) (lpClosedBall_nonempty p hr)
    (isCompact_lpClosedBall hp r).isComplete (convex_lpClosedBall hp r) v hy

/-- `‖v - projLpClosedBall p hp r hr v‖` is the least distance from `v` to `lpClosedBall p r`. -/
theorem isLeast_norm_sub_lpClosedBall (p : ℝ≥0∞) (hp : 1 ≤ p) (r : ℝ) (hr : 0 ≤ r)
    (v : EuclideanSpace ℝ n) :
    IsLeast ((fun y ↦ ‖v - y‖) '' lpClosedBall p r) ‖v - projLpClosedBall p hp r hr v‖ :=
  hilbertProj_isLeast_aux (lpClosedBall (n := n) p r) (lpClosedBall_nonempty p hr)
    (isCompact_lpClosedBall hp r).isComplete (convex_lpClosedBall hp r) v

/-- Obtuse-angle variational characterization of `Matrix.projLpClosedBall`. -/
theorem eq_projLpClosedBall_iff {p : ℝ≥0∞} (hp : 1 ≤ p) {r : ℝ} (hr : 0 ≤ r)
    {v q : EuclideanSpace ℝ n} :
    q = projLpClosedBall p hp r hr v ↔
      q ∈ lpClosedBall p r ∧ ∀ y ∈ lpClosedBall p r, ⟪v - q, y - q⟫_ℝ ≤ 0 :=
  GameTheory.eq_hilbertProjection_iff (K := lpClosedBall (n := n) p r)
    (lpClosedBall_nonempty p hr) (isCompact_lpClosedBall hp r).isComplete
    (convex_lpClosedBall hp r)

/-- Distance-minimizer uniqueness characterization of `Matrix.projLpClosedBall`. -/
theorem eq_projLpClosedBall_iff_forall_norm_sub_le {p : ℝ≥0∞} (hp : 1 ≤ p) {r : ℝ} (hr : 0 ≤ r)
    {v q : EuclideanSpace ℝ n} :
    q = projLpClosedBall p hp r hr v ↔
      q ∈ lpClosedBall p r ∧ ∀ y ∈ lpClosedBall p r, ‖v - q‖ ≤ ‖v - y‖ :=
  eq_hilbertProj_iff_norm_le_aux (lpClosedBall (n := n) p r) (lpClosedBall_nonempty p hr)
    (isCompact_lpClosedBall hp r).isComplete (convex_lpClosedBall hp r) v q

@[simp]
theorem projLpClosedBall_eq_self {p : ℝ≥0∞} (hp : 1 ≤ p) {r : ℝ} (hr : 0 ≤ r)
    {v : EuclideanSpace ℝ n} (hv : v ∈ lpClosedBall p r) :
    projLpClosedBall p hp r hr v = v :=
  GameTheory.hilbertProjection_eq_self (K := lpClosedBall (n := n) p r)
    (lpClosedBall_nonempty p hr) (isCompact_lpClosedBall hp r).isComplete
    (convex_lpClosedBall hp r) hv

/-- **Orthant preservation for `Matrix.projLpClosedBall`.** If every coordinate of `lam` is
nonnegative, then every coordinate of `projLpClosedBall p hp r hr lam` is nonnegative. -/
theorem projLpClosedBall_nonneg_of_nonneg {p : ℝ≥0∞} (hp : 1 ≤ p) {r : ℝ} (hr : 0 ≤ r)
    {lam : EuclideanSpace ℝ n} (hlam : ∀ i, 0 ≤ lam i) (i : n) :
    0 ≤ projLpClosedBall p hp r hr lam i := by
  set μ := projLpClosedBall p hp r hr lam
  let μ_abs : EuclideanSpace ℝ n := WithLp.toLp 2 (fun j ↦ |μ j|)
  have hmem : μ_abs ∈ lpClosedBall p r := by
    rw [mem_lpClosedBall_iff]; change ‖WithLp.toLp p (fun j ↦ |μ j|)‖ ≤ r
    rw [piLp_norm_abs_aux]; exact projLpClosedBall_mem p hp r hr lam
  have hvi : ⟪lam - μ, μ_abs - μ⟫_ℝ ≤ 0 := ((eq_projLpClosedBall_iff hp hr).mp rfl).2 μ_abs hmem
  have hterm_nn (j : n) : (1 / 2 : ℝ) * (|μ j| - μ j) ^ 2 ≤ (|μ j| - μ j) * (lam j - μ j) := by
    have habs : 0 ≤ |μ j| - μ j := sub_nonneg.mpr (le_abs_self _)
    have hid : (1 / 2 : ℝ) * (|μ j| - μ j) ^ 2 = (|μ j| - μ j) * (-μ j) := by
      rcases le_or_gt 0 (μ j) with hμ | hμ
      · simp [abs_of_nonneg hμ]
      · rw [abs_of_neg hμ]; ring
    rw [hid]; exact mul_le_mul_of_nonneg_left (by linarith [hlam j]) habs
  have hsum_le : ∑ j : n, (1 / 2 : ℝ) * (|μ j| - μ j) ^ 2 ≤ 0 := by
    refine (Finset.sum_le_sum fun j _ ↦ hterm_nn j).trans ?_
    simpa only [μ_abs, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply,
      PiLp.toLp_apply] using hvi
  have hi0 : (1 / 2 : ℝ) * (|μ i| - μ i) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ by positivity).mp
      (le_antisymm hsum_le (Finset.sum_nonneg fun j _ ↦ by positivity)) i (Finset.mem_univ i)
  have heq : |μ i| = μ i := sub_eq_zero.mp (by nlinarith)
  linarith [abs_nonneg (μ i)]

end LpClosedBallProjection

/-! ### 3. Closed Matrix Schatten Balls and Frobenius Metric Projections -/

section ClosedMatrixTopologyHelpers

private lemma isClosed_setOf_isSymm {n : Type*} : IsClosed {Y : Matrix n n ℝ | Y.IsSymm} := by
  have heq : {Y : Matrix n n ℝ | Y.IsSymm} = ⋂ (i : n) (j : n), {Y | Y j i = Y i j} := by
    ext Y; simp [Matrix.IsSymm, ← Matrix.ext_iff]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
    isClosed_eq ((continuous_apply i).comp (continuous_apply j))
      ((continuous_apply j).comp (continuous_apply i))

private lemma isClosed_setOf_posSemidef {n : Type*} [Finite n] :
    IsClosed {Y : Matrix n n ℝ | Y.PosSemidef} := by
  cases nonempty_fintype n
  have heq : {Y : Matrix n n ℝ | Y.PosSemidef} =
      {Y : Matrix n n ℝ | Y.IsSymm} ∩ ⋂ x : n → ℝ, {Y | 0 ≤ x ⬝ᵥ Y *ᵥ x} := by
    ext Y; simp [Matrix.posSemidef_iff_dotProduct_mulVec, isHermitian_iff_isSymm]
  rw [heq]
  refine isClosed_setOf_isSymm.inter (isClosed_iInter fun x ↦ isClosed_le continuous_const ?_)
  simp only [dotProduct, mulVec]; fun_prop

private lemma isCompact_of_isClosed_entry_bounded {n : Type*}
    {S : Set (Matrix n n ℝ)} (hclosed : IsClosed S) {B : n → n → ℝ}
    (hbound : ∀ Y ∈ S, ∀ i j, |Y i j| ≤ B i j) : IsCompact S :=
  (isCompact_univ_pi fun i ↦ isCompact_univ_pi fun j ↦
    isCompact_Icc (a := -B i j) (b := B i j)).of_isClosed_subset hclosed fun Y hY i _ j _ ↦
      abs_le.mp (hbound Y hY i j)

end ClosedMatrixTopologyHelpers

section MatrixSchattenProjections

open scoped Matrix.Norms.Frobenius

/-- Scalar multiplication induced by `Matrix.frobeniusInnerProductSpace` on `Matrix n n ℝ`
(equal to the entrywise scalar multiplication `c • A`). -/
noncomputable abbrev frobSMul (n : Type*) [Fintype n] : SMul ℝ (Matrix n n ℝ) :=
  (@InnerProductSpace.toNormedSpace ℝ (Matrix n n ℝ) _ Matrix.frobeniusSeminormedAddCommGroup
    Matrix.frobeniusInnerProductSpace).toModule.toDistribMulAction.toDistribSMul.toSMul

private lemma frobSMul_eq {n : Type*} [Fintype n] (c : ℝ) (A : Matrix n n ℝ) :
    @SMul.smul ℝ (Matrix n n ℝ) (frobSMul n) c A = c • A :=
  ext_inner_right ℝ fun Y ↦
    (Matrix.frobeniusInnerProductSpace.smul_left A Y c).trans
      (Matrix.frobenius_inner_smul_left c A Y).symm

/-- Transfers standard `Convex ℝ K` on `Matrix n n ℝ` to the `SMul` projection of
`Matrix.frobeniusInnerProductSpace` required by `GameTheory.hilbertProjection`. -/
theorem convex_frob {n : Type*} [Fintype n] {K : Set (Matrix n n ℝ)} (hK : Convex ℝ K) :
    @Convex ℝ (Matrix n n ℝ) Real.semiring Real.partialOrder
      Matrix.frobeniusNormedAddCommGroup.toAddCommMonoid (frobSMul n) K := by
  intro X hX Y hY a b ha hb hab
  change @SMul.smul ℝ (Matrix n n ℝ) (frobSMul n) a X +
    @SMul.smul ℝ (Matrix n n ℝ) (frobSMul n) b Y ∈ K
  rw [frobSMul_eq, frobSMul_eq]; exact hK hX hY ha hb hab

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma mem_orthogonalGroup_transpose_aux {U : Matrix n n ℝ}
    (hU : U ∈ Matrix.orthogonalGroup n ℝ) : Uᵀ ∈ Matrix.orthogonalGroup n ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
  exact (Matrix.mem_orthogonalGroup_iff' n ℝ).mp hU

private lemma isHermitian_eq_orthogonal_conj_diagonal_aux {A : Matrix n n ℝ}
    (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix n n ℝ) * Matrix.diagonal hA.eigenvalues *
      (hA.eigenvectorUnitary : Matrix n n ℝ)ᵀ := by
  have h := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial] at h
  simpa only [Function.comp_def, RCLike.ofReal_real_eq_id, id_eq] using h

private lemma abs_entry_le_schattenLPNorm {p : ℝ≥0∞} (hp : 1 ≤ p) (Y : Matrix n n ℝ) (i j : n) :
    |Y i j| ≤ schattenLPNorm p Y := by
  calc |Y i j| ≤ schattenLPNorm ⊤ Y := by
        open scoped Matrix.Norms.L2Operator in
        rw [schattenLPNorm_top_eq_l2_opNorm]
        simpa only [Real.norm_eq_abs] using norm_apply_le_l2_opNorm Y i j
    _ ≤ schattenLPNorm p Y := schattenLPNorm_top_le_schattenLPNorm hp Y

/-- Closed symmetric Schatten `p`-ball `{Y : Matrix n n ℝ | Y.IsSymm ∧ schattenLPNorm p Y ≤ r}`. -/
def symmSchattenBall (p : ℝ≥0∞) (r : ℝ) : Set (Matrix n n ℝ) :=
  {Y : Matrix n n ℝ | Y.IsSymm ∧ schattenLPNorm p Y ≤ r}

/-- Definitional expansion of `Matrix.symmSchattenBall`. -/
theorem symmSchattenBall_def (p : ℝ≥0∞) (r : ℝ) :
    symmSchattenBall (n := n) p r = {Y : Matrix n n ℝ | Y.IsSymm ∧ schattenLPNorm p Y ≤ r} := rfl

@[simp, grind =]
theorem mem_symmSchattenBall_iff {p : ℝ≥0∞} {r : ℝ} {Y : Matrix n n ℝ} :
    Y ∈ symmSchattenBall p r ↔ Y.IsSymm ∧ schattenLPNorm p Y ≤ r := Iff.rfl

/-- Closed positive-semidefinite Schatten `p`-ball
`{Y : Matrix n n ℝ | Y.PosSemidef ∧ schattenLPNorm p Y ≤ r}`. -/
def psdSchattenBall (p : ℝ≥0∞) (r : ℝ) : Set (Matrix n n ℝ) :=
  {Y : Matrix n n ℝ | Y.PosSemidef ∧ schattenLPNorm p Y ≤ r}

/-- Definitional expansion of `Matrix.psdSchattenBall`. -/
theorem psdSchattenBall_def (p : ℝ≥0∞) (r : ℝ) :
    psdSchattenBall (n := n) p r =
      {Y : Matrix n n ℝ | Y.PosSemidef ∧ schattenLPNorm p Y ≤ r} := rfl

@[simp, grind =]
theorem mem_psdSchattenBall_iff {p : ℝ≥0∞} {r : ℝ} {Y : Matrix n n ℝ} :
    Y ∈ psdSchattenBall p r ↔ Y.PosSemidef ∧ schattenLPNorm p Y ≤ r := Iff.rfl

/-- Inclusion `psdSchattenBall p r ⊆ symmSchattenBall p r`. -/
theorem psdSchattenBall_subset_symmSchattenBall (p : ℝ≥0∞) (r : ℝ) :
    psdSchattenBall (n := n) p r ⊆ symmSchattenBall p r :=
  fun _ ⟨hY, hnorm⟩ ↦ ⟨isHermitian_iff_isSymm.mp hY.isHermitian, hnorm⟩

/-- Shifted positive-semidefinite Schatten `p`-ball
`{S : Matrix n n ℝ | S.PosSemidef ∧ schattenLPNorm p (S - S₀) ≤ r}`. -/
def shiftedPsdSchattenBall (S₀ : Matrix n n ℝ) (p : ℝ≥0∞) (r : ℝ) : Set (Matrix n n ℝ) :=
  {S : Matrix n n ℝ | S.PosSemidef ∧ schattenLPNorm p (S - S₀) ≤ r}

/-- Definitional expansion of `Matrix.shiftedPsdSchattenBall`. -/
theorem shiftedPsdSchattenBall_def (S₀ : Matrix n n ℝ) (p : ℝ≥0∞) (r : ℝ) :
    shiftedPsdSchattenBall S₀ p r =
      {S : Matrix n n ℝ | S.PosSemidef ∧ schattenLPNorm p (S - S₀) ≤ r} := rfl

@[simp, grind =]
theorem mem_shiftedPsdSchattenBall_iff {S₀ : Matrix n n ℝ} {p : ℝ≥0∞} {r : ℝ}
    {S : Matrix n n ℝ} :
    S ∈ shiftedPsdSchattenBall S₀ p r ↔ S.PosSemidef ∧ schattenLPNorm p (S - S₀) ≤ r := Iff.rfl

/-- `Matrix.symmSchattenBall p r` is nonempty when `0 ≤ r`. -/
theorem symmSchattenBall_nonempty (p : ℝ≥0∞) {r : ℝ} (hr : 0 ≤ r) :
    (symmSchattenBall (n := n) p r).Nonempty :=
  ⟨0, isSymm_zero, by simpa only [schattenLPNorm_zero] using hr⟩

/-- `Matrix.psdSchattenBall p r` is nonempty when `0 ≤ r`. -/
theorem psdSchattenBall_nonempty (p : ℝ≥0∞) {r : ℝ} (hr : 0 ≤ r) :
    (psdSchattenBall (n := n) p r).Nonempty :=
  ⟨0, PosSemidef.zero, by simpa only [schattenLPNorm_zero] using hr⟩

/-- `Matrix.shiftedPsdSchattenBall S₀ p r` is nonempty when `S₀.PosSemidef` and `0 ≤ r`. -/
theorem shiftedPsdSchattenBall_nonempty {S₀ : Matrix n n ℝ} (hS₀ : S₀.PosSemidef) (p : ℝ≥0∞)
    {r : ℝ} (hr : 0 ≤ r) : (shiftedPsdSchattenBall S₀ p r).Nonempty :=
  ⟨S₀, hS₀, by simpa only [sub_self, schattenLPNorm_zero] using hr⟩

/-- `Matrix.symmSchattenBall p r` is closed for `1 ≤ p`. -/
theorem isClosed_symmSchattenBall {p : ℝ≥0∞} (hp : 1 ≤ p) (r : ℝ) :
    IsClosed (symmSchattenBall (n := n) p r) :=
  isClosed_setOf_isSymm.inter (isClosed_le (continuous_schattenLPNorm hp) continuous_const)

/-- `Matrix.psdSchattenBall p r` is closed for `1 ≤ p`. -/
theorem isClosed_psdSchattenBall {p : ℝ≥0∞} (hp : 1 ≤ p) (r : ℝ) :
    IsClosed (psdSchattenBall (n := n) p r) :=
  isClosed_setOf_posSemidef.inter (isClosed_le (continuous_schattenLPNorm hp) continuous_const)

/-- `Matrix.shiftedPsdSchattenBall S₀ p r` is closed for `1 ≤ p`. -/
theorem isClosed_shiftedPsdSchattenBall (S₀ : Matrix n n ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p) (r : ℝ) :
    IsClosed (shiftedPsdSchattenBall S₀ p r) :=
  isClosed_setOf_posSemidef.inter
    (isClosed_le ((continuous_schattenLPNorm hp).comp (continuous_id.sub continuous_const))
      continuous_const)

/-- `Matrix.symmSchattenBall p r` is compact for `1 ≤ p`. -/
theorem isCompact_symmSchattenBall {p : ℝ≥0∞} (hp : 1 ≤ p) (r : ℝ) :
    IsCompact (symmSchattenBall (n := n) p r) :=
  isCompact_of_isClosed_entry_bounded (isClosed_symmSchattenBall hp r)
    (B := fun _ _ ↦ max r 0) fun Y ⟨_, hY⟩ i j ↦
      (abs_entry_le_schattenLPNorm hp Y i j).trans (hY.trans (le_max_left r 0))

/-- `Matrix.psdSchattenBall p r` is compact for `1 ≤ p`. -/
theorem isCompact_psdSchattenBall {p : ℝ≥0∞} (hp : 1 ≤ p) (r : ℝ) :
    IsCompact (psdSchattenBall (n := n) p r) :=
  (isCompact_symmSchattenBall hp r).of_isClosed_subset (isClosed_psdSchattenBall hp r)
    (psdSchattenBall_subset_symmSchattenBall p r)

/-- `Matrix.shiftedPsdSchattenBall S₀ p r` is compact for `1 ≤ p`. -/
theorem isCompact_shiftedPsdSchattenBall (S₀ : Matrix n n ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p) (r : ℝ) :
    IsCompact (shiftedPsdSchattenBall S₀ p r) :=
  isCompact_of_isClosed_entry_bounded (isClosed_shiftedPsdSchattenBall S₀ hp r)
    (B := fun i j ↦ |S₀ i j| + max r 0) fun S ⟨_, hS⟩ i j ↦ by
      have hsplit : S i j = S₀ i j + (S - S₀) i j := by rw [Matrix.sub_apply, add_sub_cancel]
      have hle : |(S - S₀) i j| ≤ max r 0 :=
        (abs_entry_le_schattenLPNorm hp (S - S₀) i j).trans (hS.trans (le_max_left r 0))
      calc |S i j| = |S₀ i j + (S - S₀) i j| := by rw [hsplit]
        _ ≤ |S₀ i j| + |(S - S₀) i j| := abs_add_le _ _
        _ ≤ |S₀ i j| + max r 0 := by gcongr

/-- `Matrix.symmSchattenBall p r` is convex for `1 ≤ p`. -/
theorem convex_symmSchattenBall {p : ℝ≥0∞} (hp : 1 ≤ p) (r : ℝ) :
    Convex ℝ (symmSchattenBall (n := n) p r) := by
  intro X ⟨hXs, hXn⟩ Y ⟨hYs, hYn⟩ a b ha hb hab
  refine ⟨(hXs.smul a).add (hYs.smul b), ?_⟩
  calc schattenLPNorm p (a • X + b • Y)
      ≤ schattenLPNorm p (a • X) + schattenLPNorm p (b • Y) := schattenLPNorm_add_le hp _ _
    _ = a * schattenLPNorm p X + b * schattenLPNorm p Y := by
        rw [schattenLPNorm_smul hp, schattenLPNorm_smul hp, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * r + b * r :=
        add_le_add (mul_le_mul_of_nonneg_left hXn ha) (mul_le_mul_of_nonneg_left hYn hb)
    _ = r := by rw [← add_mul, hab, one_mul]

/-- `Matrix.psdSchattenBall p r` is convex for `1 ≤ p`. -/
theorem convex_psdSchattenBall {p : ℝ≥0∞} (hp : 1 ≤ p) (r : ℝ) :
    Convex ℝ (psdSchattenBall (n := n) p r) := by
  intro X ⟨hXp, hXn⟩ Y ⟨hYp, hYn⟩ a b ha hb hab
  exact ⟨(hXp.smul ha).add (hYp.smul hb), (convex_symmSchattenBall hp r
    ⟨isHermitian_iff_isSymm.mp hXp.isHermitian, hXn⟩
    ⟨isHermitian_iff_isSymm.mp hYp.isHermitian, hYn⟩ ha hb hab).2⟩

/-- `Matrix.shiftedPsdSchattenBall S₀ p r` is convex for `1 ≤ p`. -/
theorem convex_shiftedPsdSchattenBall (S₀ : Matrix n n ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p) (r : ℝ) :
    Convex ℝ (shiftedPsdSchattenBall S₀ p r) := by
  intro X ⟨hXp, hXn⟩ Y ⟨hYp, hYn⟩ a b ha hb hab
  refine ⟨(hXp.smul ha).add (hYp.smul hb), ?_⟩
  have hsub : (a • X + b • Y) - S₀ = a • (X - S₀) + b • (Y - S₀) := by
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination S₀ i j * hab
  rw [hsub]
  calc schattenLPNorm p (a • (X - S₀) + b • (Y - S₀))
      ≤ schattenLPNorm p (a • (X - S₀)) + schattenLPNorm p (b • (Y - S₀)) :=
        schattenLPNorm_add_le hp _ _
    _ = a * schattenLPNorm p (X - S₀) + b * schattenLPNorm p (Y - S₀) := by
        rw [schattenLPNorm_smul hp, schattenLPNorm_smul hp, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * r + b * r :=
        add_le_add (mul_le_mul_of_nonneg_left hXn ha) (mul_le_mul_of_nonneg_left hYn hb)
    _ = r := by rw [← add_mul, hab, one_mul]

/-- Frobenius metric projection onto `symmSchattenBall p r`. -/
noncomputable def projSymmSchattenBall (p : ℝ≥0∞) (hp : 1 ≤ p) (r : ℝ) (hr : 0 ≤ r)
    (X : Matrix n n ℝ) : Matrix n n ℝ :=
  GameTheory.hilbertProjection (symmSchattenBall (n := n) p r) (symmSchattenBall_nonempty p hr)
    (isCompact_symmSchattenBall hp r).isComplete (convex_frob (convex_symmSchattenBall hp r)) X

/-- Definitional expansion of `Matrix.projSymmSchattenBall`. -/
theorem projSymmSchattenBall_def (p : ℝ≥0∞) (hp : 1 ≤ p) (r : ℝ) (hr : 0 ≤ r)
    (X : Matrix n n ℝ) :
    projSymmSchattenBall p hp r hr X =
      GameTheory.hilbertProjection (symmSchattenBall (n := n) p r) (symmSchattenBall_nonempty p hr)
        (isCompact_symmSchattenBall hp r).isComplete
        (convex_frob (convex_symmSchattenBall hp r)) X := rfl

/-- Membership of `projSymmSchattenBall` in `symmSchattenBall p r`. -/
theorem projSymmSchattenBall_mem (p : ℝ≥0∞) (hp : 1 ≤ p) (r : ℝ) (hr : 0 ≤ r)
    (X : Matrix n n ℝ) : projSymmSchattenBall p hp r hr X ∈ symmSchattenBall p r :=
  GameTheory.hilbertProjection_mem (symmSchattenBall (n := n) p r) _ _ _ X

/-- Frobenius distance optimality of `projSymmSchattenBall`. -/
theorem norm_sub_projSymmSchattenBall_le {p : ℝ≥0∞} (hp : 1 ≤ p) {r : ℝ} (hr : 0 ≤ r)
    (X : Matrix n n ℝ) {Y : Matrix n n ℝ} (hY : Y ∈ symmSchattenBall p r) :
    ‖X - projSymmSchattenBall p hp r hr X‖ ≤ ‖X - Y‖ :=
  hilbertProj_norm_le_aux (symmSchattenBall (n := n) p r) (symmSchattenBall_nonempty p hr)
    (isCompact_symmSchattenBall hp r).isComplete
    (convex_frob (convex_symmSchattenBall hp r)) X hY

/-- Least Frobenius distance characterization for `projSymmSchattenBall`. -/
theorem isLeast_norm_sub_symmSchattenBall (p : ℝ≥0∞) (hp : 1 ≤ p) (r : ℝ) (hr : 0 ≤ r)
    (X : Matrix n n ℝ) :
    IsLeast ((fun Y ↦ ‖X - Y‖) '' symmSchattenBall p r) ‖X - projSymmSchattenBall p hp r hr X‖ :=
  hilbertProj_isLeast_aux (symmSchattenBall (n := n) p r) (symmSchattenBall_nonempty p hr)
    (isCompact_symmSchattenBall hp r).isComplete (convex_frob (convex_symmSchattenBall hp r)) X

/-- Obtuse-angle variational characterization of `projSymmSchattenBall`. -/
theorem eq_projSymmSchattenBall_iff {p : ℝ≥0∞} (hp : 1 ≤ p) {r : ℝ} (hr : 0 ≤ r)
    {X Q : Matrix n n ℝ} :
    Q = projSymmSchattenBall p hp r hr X ↔
      Q ∈ symmSchattenBall p r ∧ ∀ Y ∈ symmSchattenBall p r, ⟪X - Q, Y - Q⟫_ℝ ≤ 0 :=
  GameTheory.eq_hilbertProjection_iff (K := symmSchattenBall (n := n) p r)
    (symmSchattenBall_nonempty p hr) (isCompact_symmSchattenBall hp r).isComplete
    (convex_frob (convex_symmSchattenBall hp r))

/-- Distance-minimizer uniqueness characterization of `projSymmSchattenBall`. -/
theorem eq_projSymmSchattenBall_iff_forall_norm_sub_le {p : ℝ≥0∞} (hp : 1 ≤ p) {r : ℝ}
    (hr : 0 ≤ r) {X Q : Matrix n n ℝ} :
    Q = projSymmSchattenBall p hp r hr X ↔
      Q ∈ symmSchattenBall p r ∧ ∀ Y ∈ symmSchattenBall p r, ‖X - Q‖ ≤ ‖X - Y‖ :=
  eq_hilbertProj_iff_norm_le_aux (symmSchattenBall (n := n) p r)
    (symmSchattenBall_nonempty p hr) (isCompact_symmSchattenBall hp r).isComplete
    (convex_frob (convex_symmSchattenBall hp r)) X Q

@[simp]
theorem projSymmSchattenBall_eq_self {p : ℝ≥0∞} (hp : 1 ≤ p) {r : ℝ} (hr : 0 ≤ r)
    {X : Matrix n n ℝ} (hX : X ∈ symmSchattenBall p r) :
    projSymmSchattenBall p hp r hr X = X :=
  GameTheory.hilbertProjection_eq_self (K := symmSchattenBall (n := n) p r)
    (symmSchattenBall_nonempty p hr) (isCompact_symmSchattenBall hp r).isComplete
    (convex_frob (convex_symmSchattenBall hp r)) hX

/-- Frobenius metric projection onto `psdSchattenBall p r`. -/
noncomputable def projPsdSchattenBall (p : ℝ≥0∞) (hp : 1 ≤ p) (r : ℝ) (hr : 0 ≤ r)
    (X : Matrix n n ℝ) : Matrix n n ℝ :=
  GameTheory.hilbertProjection (psdSchattenBall (n := n) p r) (psdSchattenBall_nonempty p hr)
    (isCompact_psdSchattenBall hp r).isComplete (convex_frob (convex_psdSchattenBall hp r)) X

/-- Definitional expansion of `Matrix.projPsdSchattenBall`. -/
theorem projPsdSchattenBall_def (p : ℝ≥0∞) (hp : 1 ≤ p) (r : ℝ) (hr : 0 ≤ r)
    (X : Matrix n n ℝ) :
    projPsdSchattenBall p hp r hr X =
      GameTheory.hilbertProjection (psdSchattenBall (n := n) p r) (psdSchattenBall_nonempty p hr)
        (isCompact_psdSchattenBall hp r).isComplete
        (convex_frob (convex_psdSchattenBall hp r)) X := rfl

/-- Membership of `projPsdSchattenBall` in `psdSchattenBall p r`. -/
theorem projPsdSchattenBall_mem (p : ℝ≥0∞) (hp : 1 ≤ p) (r : ℝ) (hr : 0 ≤ r)
    (X : Matrix n n ℝ) : projPsdSchattenBall p hp r hr X ∈ psdSchattenBall p r :=
  GameTheory.hilbertProjection_mem (psdSchattenBall (n := n) p r) _ _ _ X

/-- Frobenius distance optimality of `projPsdSchattenBall`. -/
theorem norm_sub_projPsdSchattenBall_le {p : ℝ≥0∞} (hp : 1 ≤ p) {r : ℝ} (hr : 0 ≤ r)
    (X : Matrix n n ℝ) {Y : Matrix n n ℝ} (hY : Y ∈ psdSchattenBall p r) :
    ‖X - projPsdSchattenBall p hp r hr X‖ ≤ ‖X - Y‖ :=
  hilbertProj_norm_le_aux (psdSchattenBall (n := n) p r) (psdSchattenBall_nonempty p hr)
    (isCompact_psdSchattenBall hp r).isComplete (convex_frob (convex_psdSchattenBall hp r)) X hY

/-- Least Frobenius distance characterization for `projPsdSchattenBall`. -/
theorem isLeast_norm_sub_psdSchattenBall (p : ℝ≥0∞) (hp : 1 ≤ p) (r : ℝ) (hr : 0 ≤ r)
    (X : Matrix n n ℝ) :
    IsLeast ((fun Y ↦ ‖X - Y‖) '' psdSchattenBall p r) ‖X - projPsdSchattenBall p hp r hr X‖ :=
  hilbertProj_isLeast_aux (psdSchattenBall (n := n) p r) (psdSchattenBall_nonempty p hr)
    (isCompact_psdSchattenBall hp r).isComplete (convex_frob (convex_psdSchattenBall hp r)) X

/-- Obtuse-angle variational characterization of `projPsdSchattenBall`. -/
theorem eq_projPsdSchattenBall_iff {p : ℝ≥0∞} (hp : 1 ≤ p) {r : ℝ} (hr : 0 ≤ r)
    {X Q : Matrix n n ℝ} :
    Q = projPsdSchattenBall p hp r hr X ↔
      Q ∈ psdSchattenBall p r ∧ ∀ Y ∈ psdSchattenBall p r, ⟪X - Q, Y - Q⟫_ℝ ≤ 0 :=
  GameTheory.eq_hilbertProjection_iff (K := psdSchattenBall (n := n) p r)
    (psdSchattenBall_nonempty p hr) (isCompact_psdSchattenBall hp r).isComplete
    (convex_frob (convex_psdSchattenBall hp r))

/-- Distance-minimizer uniqueness characterization of `projPsdSchattenBall`. -/
theorem eq_projPsdSchattenBall_iff_forall_norm_sub_le {p : ℝ≥0∞} (hp : 1 ≤ p) {r : ℝ}
    (hr : 0 ≤ r) {X Q : Matrix n n ℝ} :
    Q = projPsdSchattenBall p hp r hr X ↔
      Q ∈ psdSchattenBall p r ∧ ∀ Y ∈ psdSchattenBall p r, ‖X - Q‖ ≤ ‖X - Y‖ :=
  eq_hilbertProj_iff_norm_le_aux (psdSchattenBall (n := n) p r)
    (psdSchattenBall_nonempty p hr) (isCompact_psdSchattenBall hp r).isComplete
    (convex_frob (convex_psdSchattenBall hp r)) X Q

@[simp]
theorem projPsdSchattenBall_eq_self {p : ℝ≥0∞} (hp : 1 ≤ p) {r : ℝ} (hr : 0 ≤ r)
    {X : Matrix n n ℝ} (hX : X ∈ psdSchattenBall p r) :
    projPsdSchattenBall p hp r hr X = X :=
  GameTheory.hilbertProjection_eq_self (K := psdSchattenBall (n := n) p r)
    (psdSchattenBall_nonempty p hr) (isCompact_psdSchattenBall hp r).isComplete
    (convex_frob (convex_psdSchattenBall hp r)) hX

/-- Frobenius metric projection onto `shiftedPsdSchattenBall S₀ p r`. -/
noncomputable def projShiftedPsdSchattenBall (S₀ : Matrix n n ℝ) (hS₀ : S₀.PosSemidef)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (r : ℝ) (hr : 0 ≤ r) (X : Matrix n n ℝ) : Matrix n n ℝ :=
  GameTheory.hilbertProjection (shiftedPsdSchattenBall S₀ p r)
    (shiftedPsdSchattenBall_nonempty hS₀ p hr)
    (isCompact_shiftedPsdSchattenBall S₀ hp r).isComplete
    (convex_frob (convex_shiftedPsdSchattenBall S₀ hp r)) X

/-- Definitional expansion of `Matrix.projShiftedPsdSchattenBall`. -/
theorem projShiftedPsdSchattenBall_def (S₀ : Matrix n n ℝ) (hS₀ : S₀.PosSemidef)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (r : ℝ) (hr : 0 ≤ r) (X : Matrix n n ℝ) :
    projShiftedPsdSchattenBall S₀ hS₀ p hp r hr X =
      GameTheory.hilbertProjection (shiftedPsdSchattenBall S₀ p r)
        (shiftedPsdSchattenBall_nonempty hS₀ p hr)
        (isCompact_shiftedPsdSchattenBall S₀ hp r).isComplete
        (convex_frob (convex_shiftedPsdSchattenBall S₀ hp r)) X := rfl

/-- Membership of `projShiftedPsdSchattenBall` in `shiftedPsdSchattenBall S₀ p r`. -/
theorem projShiftedPsdSchattenBall_mem (S₀ : Matrix n n ℝ) (hS₀ : S₀.PosSemidef)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (r : ℝ) (hr : 0 ≤ r) (X : Matrix n n ℝ) :
    projShiftedPsdSchattenBall S₀ hS₀ p hp r hr X ∈ shiftedPsdSchattenBall S₀ p r :=
  GameTheory.hilbertProjection_mem (shiftedPsdSchattenBall S₀ p r) _ _ _ X

/-- Frobenius distance optimality of `projShiftedPsdSchattenBall`. -/
theorem norm_sub_projShiftedPsdSchattenBall_le (S₀ : Matrix n n ℝ) (hS₀ : S₀.PosSemidef)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {r : ℝ} (hr : 0 ≤ r) (X : Matrix n n ℝ) {Y : Matrix n n ℝ}
    (hY : Y ∈ shiftedPsdSchattenBall S₀ p r) :
    ‖X - projShiftedPsdSchattenBall S₀ hS₀ p hp r hr X‖ ≤ ‖X - Y‖ :=
  hilbertProj_norm_le_aux (shiftedPsdSchattenBall S₀ p r)
    (shiftedPsdSchattenBall_nonempty hS₀ p hr)
    (isCompact_shiftedPsdSchattenBall S₀ hp r).isComplete
    (convex_frob (convex_shiftedPsdSchattenBall S₀ hp r)) X hY

/-- Least Frobenius distance characterization for `projShiftedPsdSchattenBall`. -/
theorem isLeast_norm_sub_shiftedPsdSchattenBall (S₀ : Matrix n n ℝ) (hS₀ : S₀.PosSemidef)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (r : ℝ) (hr : 0 ≤ r) (X : Matrix n n ℝ) :
    IsLeast ((fun Y ↦ ‖X - Y‖) '' shiftedPsdSchattenBall S₀ p r)
      ‖X - projShiftedPsdSchattenBall S₀ hS₀ p hp r hr X‖ :=
  hilbertProj_isLeast_aux (shiftedPsdSchattenBall S₀ p r)
    (shiftedPsdSchattenBall_nonempty hS₀ p hr)
    (isCompact_shiftedPsdSchattenBall S₀ hp r).isComplete
    (convex_frob (convex_shiftedPsdSchattenBall S₀ hp r)) X

/-- Obtuse-angle variational characterization of `projShiftedPsdSchattenBall`. -/
theorem eq_projShiftedPsdSchattenBall_iff (S₀ : Matrix n n ℝ) (hS₀ : S₀.PosSemidef)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {r : ℝ} (hr : 0 ≤ r) {X Q : Matrix n n ℝ} :
    Q = projShiftedPsdSchattenBall S₀ hS₀ p hp r hr X ↔
      Q ∈ shiftedPsdSchattenBall S₀ p r ∧
        ∀ Y ∈ shiftedPsdSchattenBall S₀ p r, ⟪X - Q, Y - Q⟫_ℝ ≤ 0 :=
  GameTheory.eq_hilbertProjection_iff (K := shiftedPsdSchattenBall S₀ p r)
    (shiftedPsdSchattenBall_nonempty hS₀ p hr)
    (isCompact_shiftedPsdSchattenBall S₀ hp r).isComplete
    (convex_frob (convex_shiftedPsdSchattenBall S₀ hp r))

/-- Distance-minimizer uniqueness characterization of `projShiftedPsdSchattenBall`. -/
theorem eq_projShiftedPsdSchattenBall_iff_forall_norm_sub_le (S₀ : Matrix n n ℝ)
    (hS₀ : S₀.PosSemidef) {p : ℝ≥0∞} (hp : 1 ≤ p) {r : ℝ} (hr : 0 ≤ r) {X Q : Matrix n n ℝ} :
    Q = projShiftedPsdSchattenBall S₀ hS₀ p hp r hr X ↔
      Q ∈ shiftedPsdSchattenBall S₀ p r ∧
        ∀ Y ∈ shiftedPsdSchattenBall S₀ p r, ‖X - Q‖ ≤ ‖X - Y‖ :=
  eq_hilbertProj_iff_norm_le_aux (shiftedPsdSchattenBall S₀ p r)
    (shiftedPsdSchattenBall_nonempty hS₀ p hr)
    (isCompact_shiftedPsdSchattenBall S₀ hp r).isComplete
    (convex_frob (convex_shiftedPsdSchattenBall S₀ hp r)) X Q

@[simp]
theorem projShiftedPsdSchattenBall_eq_self (S₀ : Matrix n n ℝ) (hS₀ : S₀.PosSemidef)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {r : ℝ} (hr : 0 ≤ r) {X : Matrix n n ℝ}
    (hX : X ∈ shiftedPsdSchattenBall S₀ p r) :
    projShiftedPsdSchattenBall S₀ hS₀ p hp r hr X = X :=
  GameTheory.hilbertProjection_eq_self (K := shiftedPsdSchattenBall S₀ p r)
    (shiftedPsdSchattenBall_nonempty hS₀ p hr)
    (isCompact_shiftedPsdSchattenBall S₀ hp r).isComplete
    (convex_frob (convex_shiftedPsdSchattenBall S₀ hp r)) hX

/-! ### 4. Diagonal Pinching, Spectral Reduction, and PSD Cone Preservation -/

/-- **Symmetric Diagonal Pinching.** For real symmetric `M : Matrix n n ℝ` and `1 ≤ p ≤ ⊤`,
`‖WithLp.toLp p (Matrix.diag M)‖ ≤ schattenLPNorm p M`. -/
theorem norm_toLp_diag_le_schattenLPNorm {M : Matrix n n ℝ} (hM : M.IsSymm)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ‖WithLp.toLp p (Matrix.diag M)‖ ≤ schattenLPNorm p M := by
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  have hH : M.IsHermitian := isHermitian_iff_isSymm.mpr hM
  let V : Matrix n n ℝ := hH.eigenvectorUnitary
  have hV : V ∈ Matrix.orthogonalGroup n ℝ := hH.eigenvectorUnitary.property
  let ν : n → ℝ := hH.eigenvalues
  have hM_eq : M = V * Matrix.diagonal ν * Vᵀ := isHermitian_eq_orthogonal_conj_diagonal_aux hH
  have hschat : schattenLPNorm p M = ‖WithLp.toLp p ν‖ := by
    rw [hM_eq, schattenLPNorm_orthogonal_conj_diagonal hp hV]
  have hrow (i : n) : ∑ j : n, (V i j) ^ 2 = 1 := by
    have hii := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff n ℝ).mp hV) i) i
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, sq] using hii
  have hcol (j : n) : ∑ i : n, (V i j) ^ 2 = 1 := by
    have hjj := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' n ℝ).mp hV) j) j
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, sq] using hjj
  have hdiag_abs (i : n) : |M i i| ≤ ∑ j : n, (V i j) ^ 2 * |ν j| := by
    have hentry : M i i = ∑ j : n, (V i j) ^ 2 * ν j := by
      conv_lhs => rw [hM_eq]
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.mul_diagonal, Matrix.transpose_apply]; ring
    rw [hentry]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
  rw [hschat]
  obtain rfl | hpt := eq_or_ne p ⊤
  · rw [PiLp.norm_toLp, PiLp.norm_toLp]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg ν)).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs, Matrix.diag_apply]
    calc |M i i|
        ≤ ∑ j : n, (V i j) ^ 2 * |ν j| := hdiag_abs i
      _ ≤ ∑ j : n, (V i j) ^ 2 * ‖ν‖ := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left
            (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm ν j) (sq_nonneg _)
      _ = (∑ j : n, (V i j) ^ 2) * ‖ν‖ := (Finset.sum_mul _ _ _).symm
      _ = ‖ν‖ := by rw [hrow i, one_mul]
  · set P := p.toReal
    have hP1 : 1 ≤ P := by simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hpt hp
    have hP0 : 0 < P := zero_lt_one.trans_le hP1
    have hsum_le : ∑ i : n, |M i i| ^ P ≤ ∑ j : n, |ν j| ^ P := by
      calc ∑ i : n, |M i i| ^ P
          ≤ ∑ i : n, (∑ j : n, (V i j) ^ 2 * |ν j|) ^ P :=
            Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (abs_nonneg _) (hdiag_abs i) hP0.le
        _ ≤ ∑ i : n, ∑ j : n, (V i j) ^ 2 * |ν j| ^ P :=
            Finset.sum_le_sum fun i _ ↦ by
              simpa only [smul_eq_mul] using (convexOn_rpow hP1).map_sum_le
                (t := Finset.univ) (w := fun j ↦ (V i j) ^ 2) (p := fun j ↦ |ν j|)
                (fun j _ ↦ sq_nonneg _) (hrow i) (fun j _ ↦ abs_nonneg _)
        _ = ∑ j : n, (∑ i : n, (V i j) ^ 2) * |ν j| ^ P := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
        _ = ∑ j : n, |ν j| ^ P := Finset.sum_congr rfl fun j _ ↦ by rw [hcol j, one_mul]
    rw [PiLp.norm_eq_sum hP0, PiLp.norm_eq_sum hP0]
    simpa only [PiLp.toLp_apply, Real.norm_eq_abs, Matrix.diag_apply] using
      Real.rpow_le_rpow (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) P)
        hsum_le (one_div_pos.mpr hP0).le

/-- **Spectral reduction of symmetric Schatten-ball projection.** Projecting
`U * diagonal lam * Uᵀ` onto `symmSchattenBall p r` projects `lam` onto `lpClosedBall p r` in the
same eigenbasis `U`. -/
theorem projSymmSchattenBall_orthogonal_conj_diagonal {U : Matrix n n ℝ}
    (hU : U ∈ Matrix.orthogonalGroup n ℝ) (lam : EuclideanSpace ℝ n)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (r : ℝ) (hr : 0 ≤ r) :
    projSymmSchattenBall p hp r hr
        ((U : Matrix n n ℝ) * Matrix.diagonal lam.ofLp * (U : Matrix n n ℝ)ᵀ) =
      (U : Matrix n n ℝ) * Matrix.diagonal (projLpClosedBall p hp r hr lam).ofLp *
        (U : Matrix n n ℝ)ᵀ := by
  symm
  set μ := projLpClosedBall p hp r hr lam
  set X := U * Matrix.diagonal lam.ofLp * Uᵀ
  set Q := U * Matrix.diagonal μ.ofLp * Uᵀ
  have hQ_symm : Q.IsSymm := by
    simp only [Q, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hQ_norm : schattenLPNorm p Q ≤ r := by
    rw [show Q = U * Matrix.diagonal μ.ofLp * Uᵀ from rfl,
      schattenLPNorm_orthogonal_conj_diagonal hp hU]
    exact projLpClosedBall_mem p hp r hr lam
  refine (eq_projSymmSchattenBall_iff hp hr).mpr ⟨⟨hQ_symm, hQ_norm⟩, fun Y ⟨hYs, hYn⟩ ↦ ?_⟩
  let M : Matrix n n ℝ := Uᵀ * Y * U
  have hUt : Uᵀ ∈ Matrix.orthogonalGroup n ℝ := mem_orthogonalGroup_transpose_aux hU
  have hUl : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' n ℝ).mp hU
  have hMs : M.IsSymm := by
    change (Uᵀ * Y * U)ᵀ = Uᵀ * Y * U
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hYs.eq,
      Matrix.mul_assoc]
  let w : EuclideanSpace ℝ n := WithLp.toLp 2 (Matrix.diag M)
  have hw_mem : w ∈ lpClosedBall p r := by
    rw [mem_lpClosedBall_iff]
    calc ‖WithLp.toLp p w.ofLp‖ = ‖WithLp.toLp p (Matrix.diag M)‖ := rfl
      _ ≤ schattenLPNorm p M := norm_toLp_diag_le_schattenLPNorm hMs hp
      _ = schattenLPNorm p (Uᵀ * Y * (Uᵀ)ᵀ) := by simp only [M, Matrix.transpose_transpose]
      _ = schattenLPNorm p Y := schattenLPNorm_orthogonal_mul_transpose hp hUt Y
      _ ≤ r := hYn
  have hXq : X - Q = U * Matrix.diagonal (lam - μ).ofLp * Uᵀ := by
    dsimp only [X, Q]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have hinner_eq : ⟪X - Q, Y - Q⟫_ℝ = ⟪lam - μ, w - μ⟫_ℝ := by
    rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
      (by simp only [hXq, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.diagonal_transpose, Matrix.mul_assoc] : (X - Q)ᵀ = X - Q), hXq]
    have htr : ((U * Matrix.diagonal (lam - μ).ofLp * Uᵀ) * (Y - Q)).trace =
        (Matrix.diagonal (lam - μ).ofLp * (M - Matrix.diagonal μ.ofLp)).trace := by
      calc ((U * Matrix.diagonal (lam - μ).ofLp * Uᵀ) * (Y - Q)).trace
          = (U * (Matrix.diagonal (lam - μ).ofLp * (Uᵀ * (Y - Q)))).trace := by
            simp only [Matrix.mul_assoc]
        _ = ((Matrix.diagonal (lam - μ).ofLp * (Uᵀ * (Y - Q))) * U).trace :=
            Matrix.trace_mul_comm _ _
        _ = (Matrix.diagonal (lam - μ).ofLp * (Uᵀ * (Y - Q) * U)).trace := by
            simp only [Matrix.mul_assoc]
        _ = (Matrix.diagonal (lam - μ).ofLp * (M - Matrix.diagonal μ.ofLp)).trace := by
            congr 2
            simp only [M, Q, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, hUl,
              Matrix.one_mul]
            rw [Matrix.mul_assoc (Matrix.diagonal μ.ofLp) Uᵀ U, hUl, Matrix.mul_one]
    rw [htr, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.diagonal_mul, Matrix.sub_apply, Matrix.diagonal_apply_eq,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hinner_eq]
  exact ((eq_projLpClosedBall_iff hp hr).mp rfl).2 w hw_mem

/-- **PSD preservation for `Matrix.projSymmSchattenBall`.** If `X` is positive semidefinite, then
`projSymmSchattenBall p hp r hr X` is positive semidefinite. -/
theorem posSemidef_projSymmSchattenBall_of_posSemidef {p : ℝ≥0∞} (hp : 1 ≤ p) {r : ℝ} (hr : 0 ≤ r)
    {X : Matrix n n ℝ} (hX : X.PosSemidef) :
    (projSymmSchattenBall p hp r hr X).PosSemidef := by
  let U : Matrix n n ℝ := hX.isHermitian.eigenvectorUnitary
  have hU : U ∈ Matrix.orthogonalGroup n ℝ := hX.isHermitian.eigenvectorUnitary.property
  let lam : EuclideanSpace ℝ n := WithLp.toLp 2 hX.isHermitian.eigenvalues
  have hX_eq : X = U * Matrix.diagonal lam.ofLp * Uᵀ :=
    isHermitian_eq_orthogonal_conj_diagonal_aux hX.isHermitian
  rw [hX_eq, projSymmSchattenBall_orthogonal_conj_diagonal hU lam p hp r hr]
  have hμ_nn : ∀ i, 0 ≤ (projLpClosedBall p hp r hr lam).ofLp i :=
    projLpClosedBall_nonneg_of_nonneg hp hr hX.eigenvalues_nonneg
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (PosSemidef.diagonal hμ_nn).mul_mul_conjTranspose_same U

/-- **Equality of PSD and symmetric Schatten-ball projections on the PSD cone.** -/
theorem projPsdSchattenBall_eq_projSymmSchattenBall_of_posSemidef {p : ℝ≥0∞} (hp : 1 ≤ p)
    {r : ℝ} (hr : 0 ≤ r) {X : Matrix n n ℝ} (hX : X.PosSemidef) :
    projPsdSchattenBall p hp r hr X = projSymmSchattenBall p hp r hr X := by
  symm
  set P := projSymmSchattenBall p hp r hr X
  have hP_mem : P ∈ psdSchattenBall p r :=
    ⟨posSemidef_projSymmSchattenBall_of_posSemidef hp hr hX,
      (projSymmSchattenBall_mem p hp r hr X).2⟩
  refine (eq_projPsdSchattenBall_iff hp hr).mpr ⟨hP_mem, fun Y hY ↦ ?_⟩
  exact ((eq_projSymmSchattenBall_iff hp hr).mp rfl).2 Y
    (psdSchattenBall_subset_symmSchattenBall p r hY)

/-- **Shifted PSD Schatten-ball projection formula** when `S₀.PosSemidef` and
`(X - S₀).PosSemidef`. -/
theorem projShiftedPsdSchattenBall_eq_add_projSymmSchattenBall {S₀ X : Matrix n n ℝ}
    (hS₀ : S₀.PosSemidef) (hXS₀ : (X - S₀).PosSemidef)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (r : ℝ) (hr : 0 ≤ r) :
    projShiftedPsdSchattenBall S₀ hS₀ p hp r hr X =
      S₀ + projSymmSchattenBall p hp r hr (X - S₀) := by
  symm
  set Q := projSymmSchattenBall p hp r hr (X - S₀)
  have hQ_psd : Q.PosSemidef := posSemidef_projSymmSchattenBall_of_posSemidef hp hr hXS₀
  have hQ_mem : Q ∈ symmSchattenBall p r := projSymmSchattenBall_mem p hp r hr (X - S₀)
  have hsum_mem : S₀ + Q ∈ shiftedPsdSchattenBall S₀ p r :=
    ⟨hS₀.add hQ_psd, by simpa only [add_sub_cancel_left] using hQ_mem.2⟩
  refine (eq_projShiftedPsdSchattenBall_iff S₀ hS₀ hp hr).mpr ⟨hsum_mem, fun Y ⟨hYp, hYn⟩ ↦ ?_⟩
  have hY_symm : (Y - S₀).IsSymm :=
    (isHermitian_iff_isSymm.mp hYp.isHermitian).sub (isHermitian_iff_isSymm.mp hS₀.isHermitian)
  rw [show X - (S₀ + Q) = (X - S₀) - Q by abel, show Y - (S₀ + Q) = (Y - S₀) - Q by abel]
  exact ((eq_projSymmSchattenBall_iff hp hr).mp rfl).2 (Y - S₀) ⟨hY_symm, hYn⟩

/-- Under `S₀.PosSemidef` and `(X - S₀).PosSemidef`, the shifted projection satisfies
`(projShiftedPsdSchattenBall S₀ hS₀ p hp r hr X - S₀).PosSemidef`. -/
theorem posSemidef_projShiftedPsdSchattenBall_sub {S₀ X : Matrix n n ℝ}
    (hS₀ : S₀.PosSemidef) (hXS₀ : (X - S₀).PosSemidef)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (r : ℝ) (hr : 0 ≤ r) :
    (projShiftedPsdSchattenBall S₀ hS₀ p hp r hr X - S₀).PosSemidef := by
  rw [projShiftedPsdSchattenBall_eq_add_projSymmSchattenBall hS₀ hXS₀ p hp r hr,
    add_sub_cancel_left]
  exact posSemidef_projSymmSchattenBall_of_posSemidef hp hr hXS₀

end MatrixSchattenProjections

/-! ### 5. Concrete `Fin 2` Attainment and Indefinite Separation Witnesses -/

section Witnesses

open scoped Matrix.Norms.Frobenius

private lemma piLp_norm_one_eq_sum_abs_aux {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    ‖WithLp.toLp 1 f‖ = ∑ i : ι, |f i| := by
  rw [PiLp.norm_eq_sum (by simp : 0 < (1 : ℝ≥0∞).toReal)]
  simp

/-- **Non-vacuity PSD projection witness on `Fin 2`.** For `X = diagonal ![3, 1]`,
`projPsdSchattenBall ⊤ _ 2 _ X = projSymmSchattenBall ⊤ _ 2 _ X = diagonal ![2, 1]`. -/
theorem projPsdSchattenBall_eq_projSymmSchattenBall_fin_two :
    let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(3 : ℝ), 1]
    X.PosSemidef ∧ schattenLPNorm ⊤ X = 3 ∧ X ∉ psdSchattenBall ⊤ 2 ∧
      projPsdSchattenBall ⊤ le_top 2 (by norm_num) X = Matrix.diagonal ![(2 : ℝ), 1] ∧
      projSymmSchattenBall ⊤ le_top 2 (by norm_num) X = Matrix.diagonal ![(2 : ℝ), 1] := by
  dsimp only
  set X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(3 : ℝ), 1]
  have hX_psd : X.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hX_norm : schattenLPNorm ⊤ X = 3 := by
    rw [schattenLPNorm_diagonal le_top, PiLp.norm_toLp]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_) ?_
    · fin_cases i <;> norm_num
    · simpa using norm_le_pi_norm ![(3 : ℝ), 1] 0
  have hnot_mem : X ∉ psdSchattenBall ⊤ 2 := by rw [mem_psdSchattenBall_iff, hX_norm]; norm_num
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(3 : ℝ), 1]
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(2 : ℝ), 1]
  have hu_mem : u ∈ lpClosedBall ⊤ 2 := by
    rw [mem_lpClosedBall_iff, PiLp.norm_toLp]
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_
    fin_cases i <;> norm_num [u]
  have hproj_u : projLpClosedBall ⊤ le_top 2 (by norm_num) v = u := by
    symm
    refine (eq_projLpClosedBall_iff le_top (by norm_num)).mpr ⟨hu_mem, fun y hy ↦ ?_⟩
    have hy0 : y 0 ≤ 2 := (le_abs_self _).trans <| by
      simpa only [Real.norm_eq_abs] using
        (norm_le_pi_norm y.ofLp 0).trans (by simpa [mem_lpClosedBall_iff, PiLp.norm_toLp] using hy)
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, Fin.isValue,
      PiLp.sub_apply, v, u, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  have hsymm : projSymmSchattenBall ⊤ le_top 2 (by norm_num) X = Matrix.diagonal ![(2 : ℝ), 1] := by
    have h := projSymmSchattenBall_orthogonal_conj_diagonal
      (Submonoid.one_mem (Matrix.orthogonalGroup (Fin 2) ℝ)) v ⊤ le_top 2 (by norm_num)
    simpa only [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, hproj_u, v, u] using h
  have hpsd : projPsdSchattenBall ⊤ le_top 2 (by norm_num) X = Matrix.diagonal ![(2 : ℝ), 1] := by
    rw [projPsdSchattenBall_eq_projSymmSchattenBall_of_posSemidef le_top (by norm_num) hX_psd,
      hsymm]
  exact ⟨hX_psd, hX_norm, hnot_mem, hpsd, hsymm⟩

/-- **Indefinite sharpness counterexample on `Fin 2`.** For `X = diagonal ![-1, 1]`,
`projPsdSchattenBall 1 _ 2 _ X = diagonal ![0, 1] ≠ X = projSymmSchattenBall 1 _ 2 _ X`. -/
theorem projPsdSchattenBall_ne_projSymmSchattenBall_fin_two :
    let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(-1 : ℝ), 1]
    X.IsSymm ∧ ¬ X.PosSemidef ∧
      projSymmSchattenBall 1 le_rfl 2 (by norm_num) X = X ∧
      projPsdSchattenBall 1 le_rfl 2 (by norm_num) X = Matrix.diagonal ![(0 : ℝ), 1] ∧
      projPsdSchattenBall 1 le_rfl 2 (by norm_num) X ≠
        projSymmSchattenBall 1 le_rfl 2 (by norm_num) X := by
  dsimp only
  set X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(-1 : ℝ), 1]
  have hXs : X.IsSymm := isSymm_diagonal _
  have hnot_psd : ¬ X.PosSemidef := fun hpsd ↦ by
    have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 ![(1 : ℝ), 0]
    simp [X, dotProduct, mulVec, Fin.sum_univ_two] at h; linarith
  have hX_norm : schattenLPNorm 1 X = 2 := by
    rw [schattenLPNorm_diagonal le_rfl, piLp_norm_one_eq_sum_abs_aux]
    simp [Fin.sum_univ_two]; norm_num
  have hsymm : projSymmSchattenBall 1 le_rfl 2 (by norm_num) X = X :=
    projSymmSchattenBall_eq_self le_rfl (by norm_num) ⟨hXs, hX_norm.le⟩
  set P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(0 : ℝ), 1]
  have hP_psd : P.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hP_norm : schattenLPNorm 1 P = 1 := by
    rw [schattenLPNorm_diagonal le_rfl, piLp_norm_one_eq_sum_abs_aux]; simp [Fin.sum_univ_two]
  have hpsd : projPsdSchattenBall 1 le_rfl 2 (by norm_num) X = P := by
    symm
    refine (eq_projPsdSchattenBall_iff le_rfl (by norm_num)).mpr
      ⟨⟨hP_psd, by linarith⟩, fun Y ⟨hYp, _⟩ ↦ ?_⟩
    have hY00 : 0 ≤ Y 0 0 := by
      have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hYp).2 ![(1 : ℝ), 0]
      simpa [dotProduct, mulVec, Fin.sum_univ_two] using h
    rw [frobenius_real_inner_eq_sum_mul]
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.sub_apply, X, P, Matrix.diagonal_apply,
      ↓reduceIte, one_ne_zero, zero_ne_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  refine ⟨hXs, hnot_psd, hsymm, hpsd, ?_⟩
  rw [hpsd, hsymm]
  intro heq
  have h00 := congrFun (congrFun heq 0) 0
  simp [P, X] at h00

end Witnesses

end Matrix
