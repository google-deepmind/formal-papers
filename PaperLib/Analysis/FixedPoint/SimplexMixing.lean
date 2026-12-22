module

public import PaperLib.Analysis.FixedPoint.Basic
public import PaperLib.Probability.ProbabilityMassFunction.Basic

/-!
# Simplex-Constrained Mixing (EDIIS) and Closed-Form Depth-One Weights

This module develops the simplex-constrained Anderson acceleration (EDIIS) least-squares theory and
the closed-form unconstrained (Anderson(1)) and clamped (EDIIS(1)) depth-one mixing weights:

- `IsSimplexAndersonMinimizer`, `exists_isSimplexAndersonMinimizer`,
  `simplexAndersonMinimizer`, `IsSimplexAndersonTrajectory`: simplex-constrained least-squares
  residual minimization over `ProbabilityTheory.IsProbDist` (the weight vectors of
  `Convexity.StdSimplex`), unconditional compactness existence, first-order variational inequality
  characterization, uniqueness under linearly independent residual differences, and full EDIIS
  trajectories.
- `andersonOneWeight`, `ediisOneWeight`: explicit depth-one unconstrained (Anderson(1)) and
  `Set.projIcc`-clamped (EDIIS(1)) tail weights, together with closed-form optimality, uniqueness
  when $w_0 \ne w_1$, and residual-ratio bounds on $|\alpha_1|$ and $|1 - \alpha_1|$.

## Main declarations

- `IsSimplexAndersonMinimizer`, `isSimplexAndersonMinimizer_iff_forall_apply_sub_nonneg`,
  `exists_isSimplexAndersonMinimizer`, `simplexAndersonMinimizer`, `IsSimplexAndersonTrajectory`
- `andersonOneWeight`, `isAndersonMinimizer_andersonOneWeight`,
  `eq_andersonOneWeight_of_isAndersonMinimizer`,
  `eq_one_sub_andersonOneWeight_of_isAndersonMinimizer`, `ediisOneWeight`,
  `ediisOneWeight_eq_max_min`, `isSimplexAndersonMinimizer_ediisOneWeight`,
  `eq_ediisOneWeight_of_isSimplexAndersonMinimizer`,
  `eq_one_sub_ediisOneWeight_of_isSimplexAndersonMinimizer`

## References

* Sara Pollock, Leo Rebholz, Xuemin Tu, Mengying Xiao, *Analysis of the Picard-Newton iteration
  for the Navier-Stokes equations: global stability and quadratic convergence*, arXiv:2402.12304
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

section SimplexAndersonMinimizer

open ProbabilityTheory

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Simplex-constrained Anderson least-squares optimality (EDIIS): $\alpha$ belongs to the
probability simplex ($\alpha_j \ge 0$ and $\sum_{j=0}^{m} \alpha_j = 1$) and minimizes
$\|\sum_{j=0}^{m} \alpha_j w_j\|_B$ over all probability weights $\alpha' \in \Delta_m$. -/
def IsSimplexAndersonMinimizer (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) {m : ℕ} (w : Fin (m + 1) → E)
    (α : Fin (m + 1) → ℝ) : Prop :=
  IsProbDist α ∧
    ∀ α' : Fin (m + 1) → ℝ, IsProbDist α' →
      formNorm B (affineComb w α) ≤ formNorm B (affineComb w α')

/-- Defining equivalence unfolding `IsSimplexAndersonMinimizer` into `ProbabilityTheory.IsProbDist`
and minimal `formNorm` over probability weights. -/
@[simp, grind =]
lemma isSimplexAndersonMinimizer_iff {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {m : ℕ} {w : Fin (m + 1) → E}
    {α : Fin (m + 1) → ℝ} :
    IsSimplexAndersonMinimizer B w α ↔
      IsProbDist α ∧
        ∀ α' : Fin (m + 1) → ℝ, IsProbDist α' →
          formNorm B (affineComb w α) ≤ formNorm B (affineComb w α') :=
  Iff.rfl

namespace IsSimplexAndersonMinimizer

/-- Every simplex Anderson minimizer is a probability distribution on $\mathrm{Fin}(m + 1)$. -/
lemma isProbDist {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {m : ℕ} {w : Fin (m + 1) → E}
    {α : Fin (m + 1) → ℝ} (hα : IsSimplexAndersonMinimizer B w α) : IsProbDist α :=
  hα.1

/-- Every simplex Anderson minimizer belongs to the range of weight vectors of
`Convexity.StdSimplex ℝ (Fin (m + 1))`. -/
lemma mem_stdSimplex {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {m : ℕ} {w : Fin (m + 1) → E}
    {α : Fin (m + 1) → ℝ} (hα : IsSimplexAndersonMinimizer B w α) :
    α ∈ Set.range fun t : Convexity.StdSimplex ℝ (Fin (m + 1)) ↦ ⇑t.weights :=
  isProbDist_iff_mem_stdSimplex.mp hα.1

/-- Every simplex Anderson minimizer satisfies the unit-sum condition `IsAffineWeight`. -/
lemma isAffineWeight {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {m : ℕ} {w : Fin (m + 1) → E}
    {α : Fin (m + 1) → ℝ} (hα : IsSimplexAndersonMinimizer B w α) : IsAffineWeight α :=
  isAffineWeight_iff.mpr hα.1.sum_eq_one

/-- Every coordinate of a simplex Anderson minimizer is nonnegative. -/
lemma nonneg {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {m : ℕ} {w : Fin (m + 1) → E}
    {α : Fin (m + 1) → ℝ} (hα : IsSimplexAndersonMinimizer B w α) (j : Fin (m + 1)) :
    0 ≤ α j :=
  hα.1.nonneg j

/-- Every coordinate of a simplex Anderson minimizer is at most $1$. -/
lemma le_one {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {m : ℕ} {w : Fin (m + 1) → E}
    {α : Fin (m + 1) → ℝ} (hα : IsSimplexAndersonMinimizer B w α) (j : Fin (m + 1)) :
    α j ≤ 1 :=
  hα.1.le_one j

/-- Optimality of a simplex Anderson minimizer against any probability weight $\alpha'$. -/
lemma formNorm_le {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {m : ℕ} {w : Fin (m + 1) → E}
    {α α' : Fin (m + 1) → ℝ} (hα : IsSimplexAndersonMinimizer B w α) (hα' : IsProbDist α') :
    formNorm B (affineComb w α) ≤ formNorm B (affineComb w α') :=
  hα.2 α' hα'

/-- A simplex Anderson minimizer has norm at most $\|w_j\|_B$ for every index $j$. -/
lemma formNorm_affineComb_le_apply {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {m : ℕ} {w : Fin (m + 1) → E}
    {α : Fin (m + 1) → ℝ} (hα : IsSimplexAndersonMinimizer B w α) (j : Fin (m + 1)) :
    formNorm B (affineComb w α) ≤ formNorm B (w j) := by
  have hle := hα.formNorm_le (isProbDist_pi_single j)
  rwa [affineComb_single] at hle

/-- A simplex Anderson minimizer does no worse than the latest residual $w_0$:
$\|\sum_j \alpha_j w_j\|_B \le \|w_0\|_B$. -/
lemma formNorm_affineComb_le_zero {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {m : ℕ} {w : Fin (m + 1) → E}
    {α : Fin (m + 1) → ℝ} (hα : IsSimplexAndersonMinimizer B w α) :
    formNorm B (affineComb w α) ≤ formNorm B (w 0) :=
  hα.formNorm_affineComb_le_apply 0

/-- For any simplex Anderson minimizer $\alpha$, the optimization gain satisfies
$\mathrm{andersonGain}(B, w, \alpha) \le 1$. -/
lemma andersonGain_le_one {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {m : ℕ} {w : Fin (m + 1) → E}
    {α : Fin (m + 1) → ℝ} (hα : IsSimplexAndersonMinimizer B w α) :
    andersonGain B w α ≤ 1 :=
  andersonGain_le_one_of_le hα.formNorm_affineComb_le_zero

end IsSimplexAndersonMinimizer

/-- Any unconstrained Anderson minimizer with nonnegative coordinates is also a simplex Anderson
minimizer. -/
lemma IsAndersonMinimizer.isSimplexAndersonMinimizer_of_nonneg {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    {m : ℕ} {w : Fin (m + 1) → E} {α : Fin (m + 1) → ℝ}
    (hα : IsAndersonMinimizer B w α) (hnonneg : ∀ j, 0 ≤ α j) :
    IsSimplexAndersonMinimizer B w α :=
  ⟨isProbDist_iff.mpr ⟨hnonneg, isAffineWeight_iff.mp hα.isAffineWeight⟩,
    fun _ hα' ↦ hα.formNorm_le (isAffineWeight_iff.mpr hα'.sum_eq_one)⟩

/-- On $\mathbb{R}$ with $B(x, y) = x y$, the weight $(0, 1)$ is a simplex Anderson minimizer for
$w = (1, 0)$. -/
lemma isSimplexAndersonMinimizer_real_pair :
    IsSimplexAndersonMinimizer (LinearMap.mul ℝ ℝ) ![(1 : ℝ), 0] ![0, 1] :=
  isAndersonMinimizer_real_pair.isSimplexAndersonMinimizer_of_nonneg fun j ↦ by
    fin_cases j <;> norm_num

/-- Positive non-vacuity witness for `IsSimplexAndersonMinimizer` on $\mathbb{R}$. -/
lemma exists_isSimplexAndersonMinimizer_real :
    ∃ α : Fin 2 → ℝ, IsSimplexAndersonMinimizer (LinearMap.mul ℝ ℝ) ![(1 : ℝ), 0] α :=
  ⟨![0, 1], isSimplexAndersonMinimizer_real_pair⟩

/-- Non-tautology witness: on $\mathbb{R}$, the probability weight $(1, 0)$ fails
`IsSimplexAndersonMinimizer` for $w = (1, 0)$. -/
lemma not_isSimplexAndersonMinimizer_real_pair :
    ¬ IsSimplexAndersonMinimizer (LinearMap.mul ℝ ℝ) ![(1 : ℝ), 0] ![1, 0] := by
  intro h
  have hle := h.formNorm_le isSimplexAndersonMinimizer_real_pair.isProbDist
  have h1 : affineComb ![(1 : ℝ), 0] ![1, 0] = 1 := by simp [affineComb_def, Fin.sum_univ_two]
  have h0 : affineComb ![(1 : ℝ), 0] ![0, 1] = 0 := by simp [affineComb_def, Fin.sum_univ_two]
  rw [h1, h0, formNorm_zero, formNorm_def] at hle
  norm_num at hle

/-- Negative non-tautology witness for `IsSimplexAndersonMinimizer`. -/
lemma exists_not_isSimplexAndersonMinimizer :
    ∃ α : Fin 2 → ℝ, ¬ IsSimplexAndersonMinimizer (LinearMap.mul ℝ ℝ) ![(1 : ℝ), 0] α :=
  ⟨![1, 0], not_isSimplexAndersonMinimizer_real_pair⟩

/-- First-order variational inequality characterization of simplex Anderson minimizers under an
inner-product form $B$: $\alpha \in \Delta_m$ minimizes $\|\sum_j \alpha_j w_j\|_B$ over
$\Delta_m$ if and only if $B(\sum_j \alpha_j w_j, \sum_j \alpha'_j w_j - \sum_j \alpha_j w_j) \ge 0$
for all $\alpha' \in \Delta_m$. -/
theorem isSimplexAndersonMinimizer_iff_forall_apply_sub_nonneg {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    (hB : IsInnerProductForm B) {m : ℕ} {w : Fin (m + 1) → E} {α : Fin (m + 1) → ℝ} :
    IsSimplexAndersonMinimizer B w α ↔
      IsProbDist α ∧
        ∀ α' : Fin (m + 1) → ℝ, IsProbDist α' →
          0 ≤ B (affineComb w α) (affineComb w α' - affineComb w α) := by
  constructor
  · rintro ⟨hα, hmin⟩
    refine ⟨hα, fun α' hα' ↦ ?_⟩
    set r := affineComb w α
    set d := affineComb w α' - affineComb w α
    by_contra hneg
    push Not at hneg
    have hd_ne : d ≠ 0 := by intro hd0; rw [hd0, map_zero] at hneg; exact lt_irrefl 0 hneg
    have hdd_pos : 0 < B d d := hB.apply_self_pos hd_ne
    let t : ℝ := min 1 (-B r d / B d d)
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.mpr hneg) hdd_pos)
    have ht_le_one : t ≤ 1 := min_le_left _ _
    have ht_le_ratio : t ≤ -B r d / B d d := min_le_right _ _
    let αt : Fin (m + 1) → ℝ := (1 - t) • α + t • α'
    have hαt_prob : IsProbDist αt := by
      refine isProbDist_iff.mpr ⟨fun j ↦ add_nonneg
        (mul_nonneg (sub_nonneg.mpr ht_le_one) (hα.nonneg j))
        (mul_nonneg ht_pos.le (hα'.nonneg j)), ?_⟩
      simp only [αt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hα.sum_eq_one, hα'.sum_eq_one]
      ring
    have hcomb : affineComb w αt = r + t • d := by
      simp only [affineComb_def, αt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul,
        Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
      dsimp only [r, d]
      simp only [affineComb_def, sub_smul, one_smul, smul_sub]
      abel
    have hle_sq : formNorm B r ^ 2 ≤ formNorm B (r + t • d) ^ 2 :=
      pow_le_pow_left₀ (formNorm_nonneg B r) (by simpa [hcomb] using hmin αt hαt_prob) 2
    rw [formNorm_add_sq hB, formNorm_smul, mul_pow, sq_abs, formNorm_sq hB d] at hle_sq
    simp only [map_smul, smul_eq_mul] at hle_sq
    have htd : t * B d d ≤ -B r d := (le_div_iff₀ hdd_pos).mp ht_le_ratio
    have hquad_neg : 2 * (t * B r d) + t ^ 2 * B d d < 0 := by
      have h1 : t * (2 * B r d + t * B d d) < 0 := mul_neg_of_pos_of_neg ht_pos (by linarith)
      linarith [show 2 * (t * B r d) + t ^ 2 * B d d = t * (2 * B r d + t * B d d) by ring]
    linarith
  · rintro ⟨hα, hvi⟩
    refine ⟨hα, fun α' hα' ↦ ?_⟩
    have hdecomp : affineComb w α' = affineComb w α + (affineComb w α' - affineComb w α) := by abel
    have hsq : formNorm B (affineComb w α) ^ 2 ≤ formNorm B (affineComb w α') ^ 2 := by
      conv_rhs => rw [hdecomp]
      rw [formNorm_add_sq hB]
      linarith [hvi α' hα', sq_nonneg (formNorm B (affineComb w α' - affineComb w α))]
    exact nonneg_le_nonneg_of_sq_le_sq (formNorm_nonneg B _) (by simpa [sq] using hsq)

/-- Characterization of when the vertex weight $e_0$ is a simplex Anderson minimizer under an
inner-product form $B$: $e_0$ minimizes $\|\sum_j \alpha_j w_j\|_B$ over $\Delta_m$ if and only
if $B(w_0, w_j - w_0) \ge 0$ for all $j$. -/
lemma isSimplexAndersonMinimizer_single_zero_iff {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    (hB : IsInnerProductForm B) {m : ℕ} {w : Fin (m + 1) → E} :
    IsSimplexAndersonMinimizer B w (Pi.single (0 : Fin (m + 1)) (1 : ℝ)) ↔
      ∀ j : Fin (m + 1), 0 ≤ B (w 0) (w j - w 0) := by
  rw [isSimplexAndersonMinimizer_iff_forall_apply_sub_nonneg hB]
  constructor
  · rintro ⟨_, hvi⟩ j
    have h := hvi (Pi.single j 1) (isProbDist_pi_single j)
    rwa [affineComb_single_zero, affineComb_single] at h
  · refine fun h ↦ ⟨isProbDist_pi_single 0, fun α' hα' ↦ ?_⟩
    rw [affineComb_single_zero]
    have hdiff : affineComb w α' - w 0 = ∑ j : Fin (m + 1), α' j • (w j - w 0) := by
      simp only [affineComb_def, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
        hα'.sum_eq_one, one_smul]
    rw [hdiff, map_sum]
    exact Finset.sum_nonneg fun j _ ↦ by
      rw [map_smul, smul_eq_mul]
      exact mul_nonneg (hα'.nonneg j) (h j)

end SimplexAndersonMinimizer

section SimplexAndersonExistence

open ProbabilityTheory

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Unconditional existence of a simplex Anderson minimizer (EDIIS weight) for every
inner-product form $B$, depth $m \in \mathbb{N}$, and vector window $w : \mathrm{Fin}(m + 1) \to E$,
proved via continuity of the quadratic form $\alpha \mapsto B(\sum_j \alpha_j w_j,
\sum_j \alpha_j w_j)$ on the compact standard simplex $\Delta_m$. -/
theorem exists_isSimplexAndersonMinimizer {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB : IsInnerProductForm B)
    {m : ℕ} (w : Fin (m + 1) → E) :
    ∃ α : Fin (m + 1) → ℝ, IsSimplexAndersonMinimizer B w α := by
  let S : Set (Fin (m + 1) → ℝ) :=
    Set.range fun t : Convexity.StdSimplex ℝ (Fin (m + 1)) ↦ ⇑t.weights
  have hS_compact : IsCompact S :=
    isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (m + 1))).continuous
  have hS_nonempty : S.Nonempty :=
    ⟨Pi.single 0 1, isProbDist_iff_mem_stdSimplex.mp (isProbDist_pi_single 0)⟩
  let q : (Fin (m + 1) → ℝ) → ℝ := fun α ↦ B (affineComb w α) (affineComb w α)
  have hq_eq : ∀ α, q α = ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), α i * α j * B (w i) (w j) := by
    intro α
    simp only [q, affineComb_def, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [hB.symm (w j) (w i)]; ring
  have hq_cont : Continuous q := by
    rw [funext hq_eq]
    refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
    exact ((continuous_apply i).mul (continuous_apply j)).mul continuous_const
  obtain ⟨α, hαS, hmin⟩ := hS_compact.exists_isMinOn hS_nonempty hq_cont.continuousOn
  refine ⟨α, isProbDist_iff_mem_stdSimplex.mpr hαS, fun α' hα' ↦ ?_⟩
  have hsq : formNorm B (affineComb w α) ^ 2 ≤ formNorm B (affineComb w α') ^ 2 := by
    rw [formNorm_sq hB, formNorm_sq hB]
    exact hmin (isProbDist_iff_mem_stdSimplex.mp hα')
  exact nonneg_le_nonneg_of_sq_le_sq (formNorm_nonneg B _) (by simpa [sq] using hsq)

/-- Canonical choice of a simplex-constrained Anderson minimizer (EDIIS weight) associated to an
inner-product form $B$ and residual window $w$. -/
noncomputable def simplexAndersonMinimizer {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB : IsInnerProductForm B)
    {m : ℕ} (w : Fin (m + 1) → E) : Fin (m + 1) → ℝ :=
  Classical.choose (exists_isSimplexAndersonMinimizer hB w)

/-- Explicit formula unfolding `simplexAndersonMinimizer` to `Classical.choose` applied to
`exists_isSimplexAndersonMinimizer`. -/
lemma simplexAndersonMinimizer_def {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB : IsInnerProductForm B)
    {m : ℕ} (w : Fin (m + 1) → E) :
    simplexAndersonMinimizer hB w = Classical.choose (exists_isSimplexAndersonMinimizer hB w) :=
  rfl

/-- `simplexAndersonMinimizer` satisfies `IsSimplexAndersonMinimizer`. -/
lemma simplexAndersonMinimizer_spec {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB : IsInnerProductForm B)
    {m : ℕ} (w : Fin (m + 1) → E) :
    IsSimplexAndersonMinimizer B w (simplexAndersonMinimizer hB w) :=
  Classical.choose_spec (exists_isSimplexAndersonMinimizer hB w)

/-- Every coordinate of `simplexAndersonMinimizer` is nonnegative. -/
@[simp]
lemma simplexAndersonMinimizer_nonneg {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB : IsInnerProductForm B)
    {m : ℕ} (w : Fin (m + 1) → E) (j : Fin (m + 1)) :
    0 ≤ simplexAndersonMinimizer hB w j :=
  (simplexAndersonMinimizer_spec hB w).nonneg j

/-- Every coordinate of `simplexAndersonMinimizer` is at most $1$. -/
lemma simplexAndersonMinimizer_le_one {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB : IsInnerProductForm B)
    {m : ℕ} (w : Fin (m + 1) → E) (j : Fin (m + 1)) :
    simplexAndersonMinimizer hB w j ≤ 1 :=
  (simplexAndersonMinimizer_spec hB w).le_one j

/-- `simplexAndersonMinimizer` satisfies `ProbabilityTheory.IsProbDist`. -/
lemma isProbDist_simplexAndersonMinimizer {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB : IsInnerProductForm B)
    {m : ℕ} (w : Fin (m + 1) → E) :
    IsProbDist (simplexAndersonMinimizer hB w) :=
  (simplexAndersonMinimizer_spec hB w).isProbDist

/-- `simplexAndersonMinimizer` belongs to the range of weight vectors of `Convexity.StdSimplex`. -/
lemma mem_stdSimplex_simplexAndersonMinimizer {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    (hB : IsInnerProductForm B) {m : ℕ} (w : Fin (m + 1) → E) :
    simplexAndersonMinimizer hB w ∈
      Set.range fun t : Convexity.StdSimplex ℝ (Fin (m + 1)) ↦ ⇑t.weights :=
  (simplexAndersonMinimizer_spec hB w).mem_stdSimplex

/-- `simplexAndersonMinimizer` is a unit-sum affine weight. -/
lemma isAffineWeight_simplexAndersonMinimizer {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    (hB : IsInnerProductForm B) {m : ℕ} (w : Fin (m + 1) → E) :
    IsAffineWeight (simplexAndersonMinimizer hB w) :=
  (simplexAndersonMinimizer_spec hB w).isAffineWeight

/-- The coordinates of `simplexAndersonMinimizer` sum to $1$. -/
@[simp, grind =]
lemma sum_simplexAndersonMinimizer_eq_one {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    (hB : IsInnerProductForm B) {m : ℕ} (w : Fin (m + 1) → E) :
    ∑ j : Fin (m + 1), simplexAndersonMinimizer hB w j = 1 :=
  (isProbDist_simplexAndersonMinimizer hB w).sum_eq_one

/-- Uniqueness of the simplex Anderson minimizer when the residual differences
$i \mapsto w_0 - w_{i+1}$ are linearly independent over $\mathbb{R}$. -/
theorem IsSimplexAndersonMinimizer.eq_of_linearIndependent {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    (hB : IsInnerProductForm B) {m : ℕ} {w : Fin (m + 1) → E}
    (hli : LinearIndependent ℝ (fun i : Fin m ↦ w 0 - w i.succ))
    {α₁ α₂ : Fin (m + 1) → ℝ} (hα₁ : IsSimplexAndersonMinimizer B w α₁)
    (hα₂ : IsSimplexAndersonMinimizer B w α₂) : α₁ = α₂ := by
  obtain ⟨hp₁, hvi₁⟩ := (isSimplexAndersonMinimizer_iff_forall_apply_sub_nonneg hB).mp hα₁
  obtain ⟨hp₂, hvi₂⟩ := (isSimplexAndersonMinimizer_iff_forall_apply_sub_nonneg hB).mp hα₂
  set v₁ := affineComb w α₁
  set v₂ := affineComb w α₂
  have hself_nonpos : B (v₁ - v₂) (v₁ - v₂) ≤ 0 := by
    have hcalc : B (v₁ - v₂) (v₁ - v₂) = -B v₁ (v₂ - v₁) - B v₂ (v₁ - v₂) := by
      simp only [map_sub, LinearMap.sub_apply]; ring
    linarith [hvi₁ α₂ hp₂, hvi₂ α₁ hp₁]
  have hcomb_eq : affineComb w α₁ = affineComb w α₂ :=
    sub_eq_zero.mp <| hB.apply_self_eq_zero_iff.mp
      (le_antisymm hself_nonpos (hB.apply_self_nonneg _))
  exact eq_of_affineComb_eq_of_linearIndependent hα₁.isAffineWeight hα₂.isAffineWeight
    hcomb_eq hli

/-- Existence and uniqueness of the simplex Anderson minimizer when the residual differences
$i \mapsto w_0 - w_{i+1}$ are linearly independent over $\mathbb{R}$. -/
theorem existsUnique_isSimplexAndersonMinimizer_of_linearIndependent {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    (hB : IsInnerProductForm B) {m : ℕ} {w : Fin (m + 1) → E}
    (hli : LinearIndependent ℝ (fun i : Fin m ↦ w 0 - w i.succ)) :
    ∃! α : Fin (m + 1) → ℝ, IsSimplexAndersonMinimizer B w α :=
  ⟨simplexAndersonMinimizer hB w, simplexAndersonMinimizer_spec hB w,
    fun _ hα ↦ hα.eq_of_linearIndependent hB hli (simplexAndersonMinimizer_spec hB w)⟩

/-- Full depth-$m$ simplex-constrained Anderson acceleration (EDIIS) trajectory predicate for an
operator $G : E \to E$, optimization bilinear form $B$, damping sequence $\beta : \mathbb{N} \to
\mathbb{R}$, iterates $u : \mathbb{N} \to E$, and simplex weights $\alpha_k \in \Delta_{\min(k,m)}$:
$u_1 = G(u_0)$, and for every $k \ge 1$, $\alpha_k$ satisfies `IsSimplexAndersonMinimizer` on the
windowed residuals and $u_{k+1}$ is updated by `andersonStep`. -/
def IsSimplexAndersonTrajectory (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (G : E → E) (m : ℕ) (β : ℕ → ℝ)
    (u : ℕ → E) (α : ∀ k : ℕ, Fin (min k m + 1) → ℝ) : Prop :=
  u 1 = G (u 0) ∧
    ∀ k : ℕ, 1 ≤ k →
      IsSimplexAndersonMinimizer B
          (fun j ↦ andersonResidual G (andersonWindow u m k j)) (α k) ∧
        u (k + 1) = andersonStep G (andersonWindow u m k) (α k) (β k)

/-- Defining equivalence unfolding `IsSimplexAndersonTrajectory` into the Picard initial step and
stepwise simplex least-squares `andersonStep` updates. -/
@[simp, grind =]
lemma isSimplexAndersonTrajectory_iff {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {G : E → E} {m : ℕ} {β : ℕ → ℝ}
    {u : ℕ → E} {α : ∀ k : ℕ, Fin (min k m + 1) → ℝ} :
    IsSimplexAndersonTrajectory B G m β u α ↔
      u 1 = G (u 0) ∧
        ∀ k : ℕ, 1 ≤ k →
          IsSimplexAndersonMinimizer B
              (fun j ↦ andersonResidual G (andersonWindow u m k j)) (α k) ∧
            u (k + 1) = andersonStep G (andersonWindow u m k) (α k) (β k) :=
  Iff.rfl

private noncomputable def simplexHalvingTrajectorySeq : ℕ → ℝ
  | 0 => 2
  | 1 => -1
  | _ + 2 => 0

private noncomputable def simplexHalvingTrajectoryWeights : ∀ k : ℕ, Fin (min k 1 + 1) → ℝ
  | 0 => Pi.single 0 1
  | 1 => ![2 / 3, 1 / 3]
  | _ + 2 => Pi.single 0 1

private lemma isSimplexAndersonTrajectory_halving :
    IsSimplexAndersonTrajectory (LinearMap.mul ℝ ℝ) (fun x : ℝ ↦ -x / 2) 1 (fun _ ↦ 1)
      simplexHalvingTrajectorySeq simplexHalvingTrajectoryWeights := by
  refine ⟨by norm_num [simplexHalvingTrajectorySeq], fun k _ ↦ ?_⟩
  match k with
  | 1 =>
    have hm : 2 = min 1 1 + 1 := by simp
    have hf0 : finCongr hm 0 = 0 := rfl
    have hf1 : finCongr hm 1 = 1 := rfl
    constructor
    · refine ⟨(isProbDist_comp_equiv_iff (finCongr hm)).mp
          (isProbDist_iff.mpr ⟨fun i ↦ by
            fin_cases i <;> norm_num [simplexHalvingTrajectoryWeights, hf0, hf1],
            by rw [Fin.sum_univ_two]; norm_num [simplexHalvingTrajectoryWeights, hf0, hf1]⟩),
        fun _ _ ↦ ?_⟩
      · have h0 :
            affineComb
              (fun j : Fin (min 1 1 + 1) ↦
                andersonResidual (fun x : ℝ ↦ -x / 2)
                  (andersonWindow simplexHalvingTrajectorySeq 1 1 j))
              (simplexHalvingTrajectoryWeights 1) = 0 := by
          rw [affineComb_def, ← (finCongr hm).sum_comp, Fin.sum_univ_two, hf0, hf1]
          norm_num [simplexHalvingTrajectoryWeights, andersonWindow_apply,
            simplexHalvingTrajectorySeq, andersonResidual_apply]
        rw [h0, formNorm_zero]
        exact formNorm_nonneg _ _
    · rw [andersonStep_one, ← (finCongr hm).sum_comp, Fin.sum_univ_two, hf0, hf1]
      norm_num [simplexHalvingTrajectoryWeights, andersonWindow_apply, simplexHalvingTrajectorySeq]
  | n + 2 =>
    constructor
    · refine ⟨by rw [simplexHalvingTrajectoryWeights]; exact isProbDist_pi_single 0,
        fun _ _ ↦ ?_⟩
      have h0 :
          affineComb
            (fun j ↦ andersonResidual (fun x : ℝ ↦ -x / 2)
              (andersonWindow simplexHalvingTrajectorySeq 1 (n + 2) j))
            (simplexHalvingTrajectoryWeights (n + 2)) = 0 := by
        rw [simplexHalvingTrajectoryWeights, affineComb_single_zero]
        norm_num [andersonWindow_apply, simplexHalvingTrajectorySeq, andersonResidual_apply]
      rw [h0, formNorm_zero]
      exact formNorm_nonneg _ _
    · rw [simplexHalvingTrajectoryWeights, andersonStep_single_zero_one]
      norm_num [andersonWindow_apply, simplexHalvingTrajectorySeq]

/-- Positive non-vacuity witness for `IsSimplexAndersonTrajectory` on a nontrivial module. -/
lemma exists_isSimplexAndersonTrajectory :
    ∃ (u : ℕ → ℝ) (α : ∀ k : ℕ, Fin (min k 1 + 1) → ℝ),
      IsSimplexAndersonTrajectory (LinearMap.mul ℝ ℝ) (fun x : ℝ ↦ -x / 2) 1 (fun _ ↦ 1) u α :=
  ⟨simplexHalvingTrajectorySeq, simplexHalvingTrajectoryWeights,
    isSimplexAndersonTrajectory_halving⟩

private lemma not_isSimplexAndersonTrajectory_const_two :
    ¬ IsSimplexAndersonTrajectory (LinearMap.mul ℝ ℝ) (fun x : ℝ ↦ -x / 2) 1 (fun _ ↦ 1)
      (fun _ : ℕ ↦ (2 : ℝ)) simplexHalvingTrajectoryWeights := by
  intro h; have h1 := h.1; norm_num at h1

/-- Negative non-tautology witness for `IsSimplexAndersonTrajectory`. -/
lemma exists_not_isSimplexAndersonTrajectory :
    ∃ (u : ℕ → ℝ) (α : ∀ k : ℕ, Fin (min k 1 + 1) → ℝ),
      ¬ IsSimplexAndersonTrajectory (LinearMap.mul ℝ ℝ) (fun x : ℝ ↦ -x / 2) 1 (fun _ ↦ 1) u α :=
  ⟨fun _ ↦ 2, simplexHalvingTrajectoryWeights, not_isSimplexAndersonTrajectory_const_two⟩

end SimplexAndersonExistence

section DepthOneUnconstrainedWeights

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Closed-form depth-$1$ unconstrained Anderson tail weight
$\alpha_1 = B(w_0, w_0 - w_1) / \|w_0 - w_1\|_B^2$ (returning $0$ when $\|w_0 - w_1\|_B = 0$). -/
noncomputable def andersonOneWeight (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (w₀ w₁ : E) : ℝ :=
  B w₀ (w₀ - w₁) / formNorm B (w₀ - w₁) ^ 2

/-- Explicit formula unfolding `andersonOneWeight`. -/
lemma andersonOneWeight_def (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (w₀ w₁ : E) :
    andersonOneWeight B w₀ w₁ = B w₀ (w₀ - w₁) / formNorm B (w₀ - w₁) ^ 2 :=
  rfl

/-- At equal residuals $w_0 = w_1$, `andersonOneWeight` evaluates to $0$. -/
@[simp, grind =]
lemma andersonOneWeight_self (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (w₀ : E) :
    andersonOneWeight B w₀ w₀ = 0 := by
  simp [andersonOneWeight]

/-- For every inner-product form $B$ and pair $(w_0, w_1)$, the explicit pair
$(1 - \mathrm{andersonOneWeight}(B, w_0, w_1), \mathrm{andersonOneWeight}(B, w_0, w_1))$ is an
Anderson minimizer. -/
theorem isAndersonMinimizer_andersonOneWeight {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    (hB : IsInnerProductForm B) (w₀ w₁ : E) :
    IsAndersonMinimizer B ![w₀, w₁]
      ![1 - andersonOneWeight B w₀ w₁, andersonOneWeight B w₀ w₁] := by
  set α₁ := andersonOneWeight B w₀ w₁
  have hw : IsAffineWeight ![1 - α₁, α₁] := by simp [isAffineWeight_iff, Fin.sum_univ_two]
  refine (isAndersonMinimizer_iff_forall_apply_sub_eq_zero hB).mpr ⟨hw, fun i ↦ ?_⟩
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  have hd : (![w₀, w₁] 0 : E) - ![w₀, w₁] ((0 : Fin 1).succ) = w₀ - w₁ := rfl
  have hcomb : affineComb ![w₀, w₁] ![1 - α₁, α₁] = w₀ - α₁ • (w₀ - w₁) := by
    simpa using affineComb_eq_sub_sum_sub ![w₀, w₁] hw
  rw [hd, hcomb, map_sub B, LinearMap.sub_apply, map_smul B, LinearMap.smul_apply,
    smul_eq_mul, ← formNorm_sq hB]
  by_cases hsub : w₀ - w₁ = 0
  · rw [hsub, formNorm_zero]; simp
  · have hpos : 0 < formNorm B (w₀ - w₁) ^ 2 := sq_pos_of_pos ((formNorm_pos_iff hB).mpr hsub)
    dsimp only [α₁]
    rw [andersonOneWeight_def, div_mul_cancel₀ _ hpos.ne', sub_self]

/-- Uniqueness of the closed-form depth-$1$ tail weight: whenever $w_0 \ne w_1$, any depth-$1$
Anderson minimizer $(\alpha_0, \alpha_1)$ satisfies
$\alpha_1 = \mathrm{andersonOneWeight}(B, w_0, w_1)$. -/
theorem eq_andersonOneWeight_of_isAndersonMinimizer {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    (hB : IsInnerProductForm B) {w₀ w₁ : E} (hne : w₀ ≠ w₁) {α₀ α₁ : ℝ}
    (hα : IsAndersonMinimizer B ![w₀, w₁] ![α₀, α₁]) :
    α₁ = andersonOneWeight B w₀ w₁ := by
  have hpos : 0 < formNorm B (w₀ - w₁) ^ 2 :=
    sq_pos_of_pos ((formNorm_pos_iff hB).mpr (sub_ne_zero.mpr hne))
  rw [andersonOneWeight_def, eq_div_iff hpos.ne']
  exact hα.mul_formNorm_sub_sq_eq hB

/-- Uniqueness of the closed-form depth-$1$ leading weight: whenever $w_0 \ne w_1$, any depth-$1$
Anderson minimizer $(\alpha_0, \alpha_1)$ satisfies
$\alpha_0 = 1 - \mathrm{andersonOneWeight}(B, w_0, w_1)$. -/
theorem eq_one_sub_andersonOneWeight_of_isAndersonMinimizer {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    (hB : IsInnerProductForm B) {w₀ w₁ : E} (hne : w₀ ≠ w₁) {α₀ α₁ : ℝ}
    (hα : IsAndersonMinimizer B ![w₀, w₁] ![α₀, α₁]) :
    α₀ = 1 - andersonOneWeight B w₀ w₁ := by
  linarith [hα.add_eq_one_of_fin_two, eq_andersonOneWeight_of_isAndersonMinimizer hB hne hα]

/-- Cauchy–Schwarz product bound $|\alpha_1| \|w_0 - w_1\|_B \le \|w_0\|_B$ for
`andersonOneWeight`. -/
lemma abs_andersonOneWeight_mul_formNorm_sub_le {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    (hB : IsInnerProductForm B) (w₀ w₁ : E) :
    |andersonOneWeight B w₀ w₁| * formNorm B (w₀ - w₁) ≤ formNorm B w₀ :=
  (isAndersonMinimizer_andersonOneWeight hB w₀ w₁).abs_mul_formNorm_sub_le hB

/-- Symmetric Cauchy–Schwarz product bound $|1 - \alpha_1| \|w_0 - w_1\|_B \le \|w_1\|_B$ for
`andersonOneWeight`. -/
lemma abs_one_sub_andersonOneWeight_mul_formNorm_sub_le {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    (hB : IsInnerProductForm B) (w₀ w₁ : E) :
    |1 - andersonOneWeight B w₀ w₁| * formNorm B (w₀ - w₁) ≤ formNorm B w₁ := by
  by_cases hsub : w₀ - w₁ = 0
  · rw [hsub, formNorm_zero, mul_zero]; exact formNorm_nonneg B w₁
  · have hpos : 0 < formNorm B (w₀ - w₁) := (formNorm_pos_iff hB).mpr hsub
    have hid : 1 - andersonOneWeight B w₀ w₁ =
        -B w₁ (w₀ - w₁) / formNorm B (w₀ - w₁) ^ 2 := by
      rw [andersonOneWeight_def, one_sub_div (sq_pos_of_pos hpos).ne', formNorm_sq hB]
      congr 1; simp only [map_sub, LinearMap.sub_apply]; ring
    rw [hid, abs_div, abs_neg, abs_pow, abs_of_nonneg (formNorm_nonneg B _),
      div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hpos), sq]
    calc
      |B w₁ (w₀ - w₁)| * formNorm B (w₀ - w₁) ≤
          (formNorm B w₁ * formNorm B (w₀ - w₁)) * formNorm B (w₀ - w₁) :=
        mul_le_mul_of_nonneg_right (abs_apply_le_formNorm_mul hB w₁ (w₀ - w₁)) hpos.le
      _ = formNorm B w₁ * (formNorm B (w₀ - w₁) * formNorm B (w₀ - w₁)) := by ring

/-- Residual-ratio bound $|\alpha_1| \le \|w_0\|_B / \|w_0 - w_1\|_B$ for `andersonOneWeight`
(unconditional via real division $x / 0 = 0$ when $w_0 = w_1$). -/
lemma abs_andersonOneWeight_le_div {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB : IsInnerProductForm B)
    (w₀ w₁ : E) :
    |andersonOneWeight B w₀ w₁| ≤ formNorm B w₀ / formNorm B (w₀ - w₁) := by
  by_cases hsub : w₀ - w₁ = 0
  · simp [andersonOneWeight_def, hsub]
  · exact (le_div_iff₀ ((formNorm_pos_iff hB).mpr hsub)).mpr
      (abs_andersonOneWeight_mul_formNorm_sub_le hB w₀ w₁)

/-- Complementary weight bound $|1 - \alpha_1| \le \|w_1\|_B / \|w_0 - w_1\|_B$ when
$w_0 \ne w_1$. -/
lemma abs_one_sub_andersonOneWeight_le_div {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB : IsInnerProductForm B)
    {w₀ w₁ : E} (hne : w₀ ≠ w₁) :
    |1 - andersonOneWeight B w₀ w₁| ≤ formNorm B w₁ / formNorm B (w₀ - w₁) :=
  (le_div_iff₀ ((formNorm_pos_iff hB).mpr (sub_ne_zero.mpr hne))).mpr
    (abs_one_sub_andersonOneWeight_mul_formNorm_sub_le hB w₀ w₁)

end DepthOneUnconstrainedWeights

section DepthOneSimplexWeights

open ProbabilityTheory

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Closed-form depth-$1$ simplex-constrained (EDIIS(1)) tail weight obtained by clamping
`andersonOneWeight` onto $[0, 1]$ via `Set.projIcc`. -/
noncomputable def ediisOneWeight (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (w₀ w₁ : E) : ℝ :=
  (Set.projIcc (0 : ℝ) 1 zero_le_one (andersonOneWeight B w₀ w₁) : ℝ)

/-- Explicit formula unfolding `ediisOneWeight` via `Set.projIcc` onto $[0, 1]$. -/
lemma ediisOneWeight_def (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (w₀ w₁ : E) :
    ediisOneWeight B w₀ w₁ =
      (Set.projIcc (0 : ℝ) 1 zero_le_one (andersonOneWeight B w₀ w₁) : ℝ) :=
  rfl

/-- Clamping formula $\mathrm{ediisOneWeight}(B, w_0, w_1) =
\max(0, \min(1, \mathrm{andersonOneWeight}(B, w_0, w_1)))$. -/
lemma ediisOneWeight_eq_max_min (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (w₀ w₁ : E) :
    ediisOneWeight B w₀ w₁ = max 0 (min 1 (andersonOneWeight B w₀ w₁)) :=
  Set.coe_projIcc 0 1 zero_le_one (andersonOneWeight B w₀ w₁)

/-- `ediisOneWeight` always lies in $[0, 1]$. -/
lemma ediisOneWeight_mem_Icc (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (w₀ w₁ : E) :
    ediisOneWeight B w₀ w₁ ∈ Set.Icc 0 1 :=
  (Set.projIcc (0 : ℝ) 1 zero_le_one (andersonOneWeight B w₀ w₁)).property

/-- Nonnegativity $0 \le \mathrm{ediisOneWeight}(B, w_0, w_1)$. -/
lemma ediisOneWeight_nonneg (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (w₀ w₁ : E) :
    0 ≤ ediisOneWeight B w₀ w₁ :=
  (ediisOneWeight_mem_Icc B w₀ w₁).1

/-- Upper bound $\mathrm{ediisOneWeight}(B, w_0, w_1) \le 1$. -/
lemma ediisOneWeight_le_one (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (w₀ w₁ : E) :
    ediisOneWeight B w₀ w₁ ≤ 1 :=
  (ediisOneWeight_mem_Icc B w₀ w₁).2

/-- At equal residuals $w_0 = w_1$, `ediisOneWeight` evaluates to $0$. -/
@[simp, grind =]
lemma ediisOneWeight_self (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (w₀ : E) :
    ediisOneWeight B w₀ w₀ = 0 := by
  simp [ediisOneWeight_eq_max_min]

/-- Clamping onto $[0, 1]$ shrinks magnitude:
$|\mathrm{ediisOneWeight}(B, w_0, w_1)| \le |\mathrm{andersonOneWeight}(B, w_0, w_1)|$. -/
lemma abs_ediisOneWeight_le_abs_andersonOneWeight (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (w₀ w₁ : E) :
    |ediisOneWeight B w₀ w₁| ≤ |andersonOneWeight B w₀ w₁| := by
  rw [abs_of_nonneg (ediisOneWeight_nonneg B w₀ w₁), ediisOneWeight_eq_max_min]
  exact max_le (abs_nonneg _) ((min_le_right 1 _).trans (le_abs_self _))

/-- Clamping onto $[0, 1]$ also shrinks $|1 - \cdot|$:
$|1 - \mathrm{ediisOneWeight}(B, w_0, w_1)| \le |1 - \mathrm{andersonOneWeight}(B, w_0, w_1)|$. -/
lemma abs_one_sub_ediisOneWeight_le_abs_one_sub_andersonOneWeight
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (w₀ w₁ : E) :
    |1 - ediisOneWeight B w₀ w₁| ≤ |1 - andersonOneWeight B w₀ w₁| := by
  have hmem := ediisOneWeight_mem_Icc B w₀ w₁
  rw [abs_of_nonneg (sub_nonneg.mpr hmem.2), ediisOneWeight_def]
  rcases le_total (andersonOneWeight B w₀ w₁) 0 with hle | hge
  · rw [Set.projIcc_of_le_left zero_le_one hle]
    change 1 - 0 ≤ |1 - andersonOneWeight B w₀ w₁|
    rw [sub_zero, abs_of_nonneg (by linarith : 0 ≤ 1 - andersonOneWeight B w₀ w₁)]
    linarith
  · rcases le_total 1 (andersonOneWeight B w₀ w₁) with hge1 | hle1
    · rw [Set.projIcc_of_right_le zero_le_one hge1]
      change 1 - 1 ≤ |1 - andersonOneWeight B w₀ w₁|
      rw [sub_self]
      exact abs_nonneg _
    · rw [Set.projIcc_of_mem zero_le_one ⟨hge, hle1⟩]
      exact le_abs_self _

/-- For every inner-product form $B$ and pair $(w_0, w_1)$, the clamped pair
$(1 - \mathrm{ediisOneWeight}(B, w_0, w_1), \mathrm{ediisOneWeight}(B, w_0, w_1))$ is a simplex
Anderson minimizer (EDIIS(1) weight). -/
theorem isSimplexAndersonMinimizer_ediisOneWeight {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    (hB : IsInnerProductForm B) (w₀ w₁ : E) :
    IsSimplexAndersonMinimizer B ![w₀, w₁]
      ![1 - ediisOneWeight B w₀ w₁, ediisOneWeight B w₀ w₁] := by
  set αs := andersonOneWeight B w₀ w₁
  set γ := ediisOneWeight B w₀ w₁
  have hmem := ediisOneWeight_mem_Icc B w₀ w₁
  have hprob : IsProbDist ![1 - γ, γ] := by
    refine isProbDist_iff.mpr ⟨fun j ↦ ?_, by simp [Fin.sum_univ_two]⟩
    fin_cases j
    · exact sub_nonneg.mpr hmem.2
    · exact hmem.1
  refine (isSimplexAndersonMinimizer_iff_forall_apply_sub_nonneg hB).mpr ⟨hprob, fun α' hα' ↦ ?_⟩
  have hcomb_γ : affineComb ![w₀, w₁] ![1 - γ, γ] = w₀ - γ • (w₀ - w₁) := by
    simpa using affineComb_eq_sub_sum_sub ![w₀, w₁] (isAffineWeight_iff.mpr hprob.sum_eq_one)
  have hcomb_α' : affineComb ![w₀, w₁] α' = w₀ - α' 1 • (w₀ - w₁) := by
    simpa using affineComb_eq_sub_sum_sub ![w₀, w₁] (isAffineWeight_iff.mpr hα'.sum_eq_one)
  have hdiff : affineComb ![w₀, w₁] α' - affineComb ![w₀, w₁] ![1 - γ, γ] =
      (γ - α' 1) • (w₀ - w₁) := by
    rw [hcomb_α', hcomb_γ]; simp only [sub_smul]; abel
  rw [hdiff, hcomb_γ, map_smul, smul_eq_mul, map_sub B, LinearMap.sub_apply,
    map_smul B, LinearMap.smul_apply, smul_eq_mul, ← formNorm_sq hB]
  by_cases hsub : w₀ - w₁ = 0
  · simp [hsub]
  · have hpos : 0 < formNorm B (w₀ - w₁) ^ 2 := sq_pos_of_pos ((formNorm_pos_iff hB).mpr hsub)
    have hrel : B w₀ (w₀ - w₁) = αs * formNorm B (w₀ - w₁) ^ 2 := by
      dsimp only [αs]; rw [andersonOneWeight_def, div_mul_cancel₀ _ hpos.ne']
    rw [hrel, show (γ - α' 1) * (αs * formNorm B (w₀ - w₁) ^ 2 - γ * formNorm B (w₀ - w₁) ^ 2) =
      ((γ - α' 1) * (αs - γ)) * formNorm B (w₀ - w₁) ^ 2 by ring]
    refine mul_nonneg ?_ hpos.le
    have hγ_def : γ = (Set.projIcc (0 : ℝ) 1 zero_le_one αs : ℝ) := rfl
    rcases le_total αs 0 with hle0 | hge0
    · rw [hγ_def, Set.projIcc_of_le_left zero_le_one hle0]
      change 0 ≤ (0 - α' 1) * (αs - 0)
      nlinarith [hα'.nonneg 1]
    · rcases le_or_gt αs 1 with hle1 | hgt1
      · rw [hγ_def, Set.projIcc_of_mem zero_le_one ⟨hge0, hle1⟩]
        change 0 ≤ (αs - α' 1) * (αs - αs)
        rw [sub_self, mul_zero]
      · rw [hγ_def, Set.projIcc_of_right_le zero_le_one hgt1.le]
        change 0 ≤ (1 - α' 1) * (αs - 1)
        nlinarith [hα'.le_one 1]

/-- Uniqueness of the closed-form EDIIS(1) tail weight: whenever $w_0 \ne w_1$, any depth-$1$
simplex Anderson minimizer $(\alpha_0, \alpha_1)$ satisfies
$\alpha_1 = \mathrm{ediisOneWeight}(B, w_0, w_1)$. -/
theorem eq_ediisOneWeight_of_isSimplexAndersonMinimizer {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    (hB : IsInnerProductForm B) {w₀ w₁ : E} (hne : w₀ ≠ w₁) {α₀ α₁ : ℝ}
    (hα : IsSimplexAndersonMinimizer B ![w₀, w₁] ![α₀, α₁]) :
    α₁ = ediisOneWeight B w₀ w₁ := by
  have hli : LinearIndependent ℝ (fun i : Fin 1 ↦ (![w₀, w₁] 0 : E) - ![w₀, w₁] i.succ) := by
    refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    exact (smul_eq_zero.mp (by simpa using hg : g 0 • (w₀ - w₁) = 0)).resolve_right
      (sub_ne_zero.mpr hne)
  simpa using congrFun (hα.eq_of_linearIndependent hB hli
    (isSimplexAndersonMinimizer_ediisOneWeight hB w₀ w₁)) 1

/-- Uniqueness of the closed-form EDIIS(1) leading weight: whenever $w_0 \ne w_1$, any depth-$1$
simplex Anderson minimizer $(\alpha_0, \alpha_1)$ satisfies
$\alpha_0 = 1 - \mathrm{ediisOneWeight}(B, w_0, w_1)$. -/
theorem eq_one_sub_ediisOneWeight_of_isSimplexAndersonMinimizer {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    (hB : IsInnerProductForm B) {w₀ w₁ : E} (hne : w₀ ≠ w₁) {α₀ α₁ : ℝ}
    (hα : IsSimplexAndersonMinimizer B ![w₀, w₁] ![α₀, α₁]) :
    α₀ = 1 - ediisOneWeight B w₀ w₁ := by
  have hsum : α₀ + α₁ = 1 := by simpa [Fin.sum_univ_two] using hα.isProbDist.sum_eq_one
  linarith [eq_ediisOneWeight_of_isSimplexAndersonMinimizer hB hne hα]

/-- Product bound $|\mathrm{ediisOneWeight}(B, w_0, w_1)| \|w_0 - w_1\|_B \le \|w_0\|_B$. -/
lemma abs_ediisOneWeight_mul_formNorm_sub_le {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    (hB : IsInnerProductForm B) (w₀ w₁ : E) :
    |ediisOneWeight B w₀ w₁| * formNorm B (w₀ - w₁) ≤ formNorm B w₀ :=
  (mul_le_mul_of_nonneg_right (abs_ediisOneWeight_le_abs_andersonOneWeight B w₀ w₁)
    (formNorm_nonneg B _)).trans (abs_andersonOneWeight_mul_formNorm_sub_le hB w₀ w₁)

/-- Complementary product bound
$|1 - \mathrm{ediisOneWeight}(B, w_0, w_1)| \|w_0 - w_1\|_B \le \|w_1\|_B$. -/
lemma abs_one_sub_ediisOneWeight_mul_formNorm_sub_le {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    (hB : IsInnerProductForm B) (w₀ w₁ : E) :
    |1 - ediisOneWeight B w₀ w₁| * formNorm B (w₀ - w₁) ≤ formNorm B w₁ :=
  (mul_le_mul_of_nonneg_right
    (abs_one_sub_ediisOneWeight_le_abs_one_sub_andersonOneWeight B w₀ w₁)
    (formNorm_nonneg B _)).trans (abs_one_sub_andersonOneWeight_mul_formNorm_sub_le hB w₀ w₁)

/-- Ratio bound $|\mathrm{ediisOneWeight}(B, w_0, w_1)| \le \|w_0\|_B / \|w_0 - w_1\|_B$. -/
lemma abs_ediisOneWeight_le_div {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB : IsInnerProductForm B)
    (w₀ w₁ : E) :
    |ediisOneWeight B w₀ w₁| ≤ formNorm B w₀ / formNorm B (w₀ - w₁) :=
  (abs_ediisOneWeight_le_abs_andersonOneWeight B w₀ w₁).trans
    (abs_andersonOneWeight_le_div hB w₀ w₁)

/-- Complementary residual-ratio bound
$|1 - \mathrm{ediisOneWeight}(B, w_0, w_1)| \le \|w_1\|_B / \|w_0 - w_1\|_B$ when $w_0 \ne w_1$. -/
lemma abs_one_sub_ediisOneWeight_le_div {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB : IsInnerProductForm B)
    {w₀ w₁ : E} (hne : w₀ ≠ w₁) :
    |1 - ediisOneWeight B w₀ w₁| ≤ formNorm B w₁ / formNorm B (w₀ - w₁) :=
  (abs_one_sub_ediisOneWeight_le_abs_one_sub_andersonOneWeight B w₀ w₁).trans
    (abs_one_sub_andersonOneWeight_le_div hB hne)

end DepthOneSimplexWeights
