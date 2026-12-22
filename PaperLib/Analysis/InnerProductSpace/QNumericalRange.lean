module

public import PaperLib.Analysis.InnerProductSpace.NumericalRange
public import Mathlib.Algebra.Group.Pointwise.Set.Basic

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Push

/-!
# Operator $q$-Numerical Range and $q$-Numerical Radius

This module develops the single-operator $q$-numerical range
$W_q(T) = \{\langle y, T x \rangle : (x, y) \in \mathbb{S}_q(E)\}$ and $q$-numerical radius
$w_q(T) = \sup\{|z| : z \in W_q(T)\}$ for bounded linear operators $T \in \mathcal{B}(E)$ on real
and complex inner product spaces (`RCLike 𝕜`):

1. **Constrained unit-sphere pairs $\mathbb{S}_q(E)$ (`InnerProductSpace.qPairs`)**: membership,
   vanishing for $|q| > 1$, reduction to the diagonal sphere at $q = 1$, nonemptiness for
   $\dim_{\mathbb{C}}(E) \ge 2$ and $|q| \le 1$ (and for nontrivial $E$ when $|q| = 1$), and
   finite-dimensional compactness (`isCompact_qPairs`).
2. **$q$-numerical range and radius (`ContinuousLinearMap.qNumericalRange`,
   `ContinuousLinearMap.qNumericalRadius`)**: boundedness by $\|T\|$, reduction $W_1(T) = W(T)$,
   finite-dimensional compactness (`isCompact_qNumericalRange`), phase rotation
   $W_{u q}(T) = u W_q(T)$, affine covariance, unitary/isometric conjugation invariance, adjoint
   conjugation, and seminorm bundle `qNumericalRadiusSeminorm`.
3. **Li--Mehta--Rodman norm equivalence and scalar characterization**: on complex normed inner
   product spaces with `(2 : Cardinal) ≤ Module.rank ℂ E` and `‖q‖ ≤ 1`,
   `‖q‖ * T.numericalRadius ≤ T.qNumericalRadius q` and
   `‖q‖ / 2 * ‖T‖ ≤ T.qNumericalRadius q ≤ ‖T‖`, yielding the norm criterion
   `T.qNumericalRadius q = 0 ↔ T = 0` and singleton characterization
   `T.qNumericalRange q = {q * c} ↔ T = c • 1` for $q \ne 0$.
4. **Two-dimensional concrete and $q = 0$ sharpness witnesses** on `EuclideanSpace ℂ (Fin 2)`.

## Main declarations

- `InnerProductSpace.qPairs`, `InnerProductSpace.qPairs_def`,
  `InnerProductSpace.mem_qPairs_iff`,
  `InnerProductSpace.exists_norm_eq_one_inner_eq_zero_of_two_le_rank`,
  `InnerProductSpace.qPairs_nonempty`, `InnerProductSpace.isCompact_qPairs`: constrained unit pairs.
- `ContinuousLinearMap.qNumericalRange`, `ContinuousLinearMap.qNumericalRange_def`,
  `ContinuousLinearMap.mem_qNumericalRange_iff`, `ContinuousLinearMap.qNumericalRadius`,
  `ContinuousLinearMap.qNumericalRadius_def`, `ContinuousLinearMap.qNumericalRange_nonempty`,
  `ContinuousLinearMap.qNumericalRange_one_eq_numericalRange`,
  `ContinuousLinearMap.qNumericalRadius_one_eq_numericalRadius`,
  `ContinuousLinearMap.isCompact_qNumericalRange`,
  `ContinuousLinearMap.qNumericalRadiusSeminorm`: core $q$-numerical range and radius API.
- `ContinuousLinearMap.qNumericalRange_smul_q_of_norm_eq_one`,
  `ContinuousLinearMap.qNumericalRange_adjoint`,
  `ContinuousLinearMap.qNumericalRange_linearIsometryEquiv_conj`: symmetry and invariance laws.
- `ContinuousLinearMap.norm_mul_numericalRadius_le_qNumericalRadius`,
  `ContinuousLinearMap.half_norm_mul_opNorm_le_qNumericalRadius`,
  `ContinuousLinearMap.qNumericalRadius_eq_zero_iff`,
  `ContinuousLinearMap.qNumericalRange_eq_singleton_iff`: Li--Mehta--Rodman inequalities, norm
  criterion, and scalar characterization.
- `ContinuousLinearMap.qNumericalRange_one_finTwo`,
  `ContinuousLinearMap.qNumericalRadius_one_half_finTwo`,
  `ContinuousLinearMap.qNumericalRadius_one_zero_finTwo`: concrete and sharpness witnesses.

## References

* Amin Azadi, *Joint q-Numerical Ranges of Continuous Operator-Valued Functions*,
  arXiv:2610.32504 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate Pointwise

namespace InnerProductSpace

section Seminormed

variable (E : Type*) {𝕜 : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The set of constrained unit-sphere pairs `{(x, y) | ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ⟪y, x⟫_𝕜 = q}` on
an inner product space `E` over `𝕜`. -/
def qPairs (q : 𝕜) : Set (E × E) :=
  {p | ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ ⟪p.2, p.1⟫_𝕜 = q}

variable {E}

lemma qPairs_def (q : 𝕜) : qPairs E q = {p | ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ ⟪p.2, p.1⟫_𝕜 = q} := rfl

@[simp, grind =]
lemma mem_qPairs_iff {q : 𝕜} {p : E × E} :
    p ∈ qPairs E q ↔ ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ ⟪p.2, p.1⟫_𝕜 = q :=
  Iff.rfl

/-- If `1 < ‖q‖`, then `qPairs E q = ∅` by the Cauchy--Schwarz inequality. -/
lemma qPairs_eq_empty_of_one_lt_norm {q : 𝕜} (hq : 1 < ‖q‖) : qPairs E q = ∅ := by
  ext ⟨x, y⟩
  simp only [mem_qPairs_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hx hy hqxy
  have hle : ‖q‖ ≤ 1 := by
    calc ‖q‖ = ‖⟪y, x⟫_𝕜‖ := by rw [hqxy]
      _ ≤ ‖y‖ * ‖x‖ := norm_inner_le_norm y x
      _ = 1 := by rw [hx, hy, mul_one]
  exact not_lt_of_ge hle hq

/-- Swapping coordinates conjugates `q` in `qPairs E q`. -/
lemma swap_mem_qPairs_iff {q : 𝕜} {x y : E} :
    (y, x) ∈ qPairs E (star q) ↔ (x, y) ∈ qPairs E q := by
  simp only [mem_qPairs_iff]
  constructor
  · rintro ⟨hy, hx, hxy⟩
    refine ⟨hx, hy, ?_⟩
    rw [← inner_conj_symm, hxy, ← RCLike.star_def, star_star]
  · rintro ⟨hx, hy, hyx⟩
    refine ⟨hy, hx, ?_⟩
    rw [← inner_conj_symm, hyx, RCLike.star_def]

/-- Multiplying the first coordinate by a unimodular scalar `u` scales `q` by `u`. -/
lemma smul_fst_mem_qPairs_iff {u q : 𝕜} (hu : ‖u‖ = 1) {x y : E} :
    (u • x, y) ∈ qPairs E (u * q) ↔ (x, y) ∈ qPairs E q := by
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  simp only [mem_qPairs_iff, norm_smul, hu, one_mul, inner_smul_right, mul_right_inj' hu0]

/-- `qPairs E q` is closed in `E × E`. -/
lemma isClosed_qPairs (q : 𝕜) : IsClosed (qPairs E q) := by
  have h1 : IsClosed {p : E × E | ‖p.1‖ = 1} :=
    isClosed_eq (continuous_norm.comp continuous_fst) continuous_const
  have h2 : IsClosed {p : E × E | ‖p.2‖ = 1} :=
    isClosed_eq (continuous_norm.comp continuous_snd) continuous_const
  have h3 : IsClosed {p : E × E | ⟪p.2, p.1⟫_𝕜 = q} :=
    isClosed_eq (Continuous.inner continuous_snd continuous_fst) continuous_const
  simpa [qPairs_def, Set.ofPred_and] using h1.inter (h2.inter h3)

end Seminormed

section IsometricPairs

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [SeminormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- Linear isometric equivalences preserve `qPairs`. -/
lemma linearIsometryEquiv_mem_qPairs_iff (U : F ≃ₗᵢ[𝕜] E) {q : 𝕜} {x y : F} :
    (U x, U y) ∈ qPairs E q ↔ (x, y) ∈ qPairs F q := by
  simp only [mem_qPairs_iff, U.norm_map, U.inner_map_map]

end IsometricPairs

section NormedPairs

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- When `q = 1`, `qPairs E 1` consists of the diagonal pairs `(x, x)` on the unit sphere. -/
theorem qPairs_one_eq_diag :
    qPairs E (1 : 𝕜) = (fun x : E ↦ (x, x)) '' Metric.sphere (0 : E) 1 := by
  ext ⟨x, y⟩
  simp only [mem_qPairs_iff, Set.mem_image, Metric.mem_sphere, dist_zero_right, Prod.mk.injEq]
  constructor
  · rintro ⟨hx, hy, hyx⟩
    have hdiff : ‖y - x‖ ^ 2 = 0 := by
      rw [norm_sub_sq (𝕜 := 𝕜), hx, hy, hyx, RCLike.one_re]
      ring
    have hyx_eq : y = x := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))
    exact ⟨x, hx, rfl, hyx_eq.symm⟩
  · rintro ⟨z, hz, rfl, rfl⟩
    refine ⟨hz, hz, ?_⟩
    rw [inner_self_eq_norm_sq_to_K, hz, RCLike.ofReal_one, one_pow]

/-- If `E` is nontrivial and `‖q‖ = 1`, then `qPairs E q` is nonempty. -/
theorem qPairs_nonempty_of_norm_eq_one [Nontrivial E] {q : 𝕜} (hq : ‖q‖ = 1) :
    (qPairs E q).Nonempty := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let x : E := ((‖v‖ : 𝕜)⁻¹) • v
  have hx : ‖x‖ = 1 := by
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  refine ⟨(x, star q • x), ?_⟩
  rw [mem_qPairs_iff]
  dsimp only
  refine ⟨hx, ?_, ?_⟩
  · rw [norm_smul, norm_star, hq, one_mul, hx]
  · rw [inner_smul_left, ← RCLike.star_def, star_star, inner_self_eq_norm_sq_to_K, hx,
      RCLike.ofReal_one, one_pow, mul_one]

/-- When `2 ≤ Module.rank 𝕜 E`, every unit vector `x` admits an orthogonal unit vector `z`. -/
theorem exists_norm_eq_one_inner_eq_zero_of_two_le_rank
    (hE : (2 : Cardinal) ≤ Module.rank 𝕜 E) {x : E} (hx : ‖x‖ = 1) :
    ∃ z : E, ‖z‖ = 1 ∧ ⟪x, z⟫_𝕜 = 0 := by
  have hne_top : Submodule.span 𝕜 ({x} : Set E) ≠ ⊤ := by
    intro htop
    have hrank_le : Module.rank 𝕜 E ≤ 1 := by
      calc Module.rank 𝕜 E = Module.rank 𝕜 (⊤ : Submodule 𝕜 E) := (rank_top 𝕜 E).symm
        _ = Module.rank 𝕜 (Submodule.span 𝕜 ({x} : Set E)) := by rw [htop]
        _ ≤ Cardinal.mk ({x} : Set E) := rank_span_le _
        _ = 1 := by simp
    have hlt : (2 : Cardinal) ≤ 1 := hE.trans hrank_le
    norm_num at hlt
  have hex : ∃ w : E, w ∉ Submodule.span 𝕜 ({x} : Set E) := by
    by_contra! h
    exact hne_top (top_unique fun w _ ↦ h w)
  obtain ⟨w, hw⟩ := hex
  let v : E := w - ⟪x, w⟫_𝕜 • x
  have hv0 : v ≠ 0 := by
    intro hvz
    have hw_eq : w = ⟪x, w⟫_𝕜 • x := sub_eq_zero.mp hvz
    apply hw
    rw [hw_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  let z : E := ((‖v‖ : 𝕜)⁻¹) • v
  refine ⟨z, ?_, ?_⟩
  · rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
  · rw [inner_smul_right, show ⟪x, v⟫_𝕜 = 0 from ?_, mul_zero]
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hx, RCLike.ofReal_one,
      one_pow, mul_one, sub_self]

/-- On a finite-dimensional inner product space, `qPairs E q` is compact. -/
theorem isCompact_qPairs [FiniteDimensional 𝕜 E] (q : 𝕜) : IsCompact (qPairs E q) := by
  have : ProperSpace E := FiniteDimensional.proper 𝕜 E
  refine ((isCompact_sphere (0 : E) 1).prod (isCompact_sphere (0 : E) 1)).of_isClosed_subset
    (isClosed_qPairs q) fun p hp ↦ ?_
  rw [mem_qPairs_iff] at hp
  exact ⟨by simpa using hp.1, by simpa using hp.2.1⟩

end NormedPairs

section ComplexPairs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- On a complex normed inner product space with `2 ≤ Module.rank ℂ E` and `‖q‖ ≤ 1`,
`qPairs E q` is nonempty. -/
theorem qPairs_nonempty (hE : (2 : Cardinal) ≤ Module.rank ℂ E) {q : ℂ} (hq : ‖q‖ ≤ 1) :
    (qPairs E q).Nonempty := by
  have hnt : Nontrivial E := by
    rw [← rank_pos_iff_nontrivial (R := ℂ)]
    exact lt_of_lt_of_le (by norm_num) hE
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let x : E := ((‖v‖ : ℂ)⁻¹) • v
  have hx : ‖x‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  obtain ⟨z, hz, hxz⟩ := exists_norm_eq_one_inner_eq_zero_of_two_le_rank hE hx
  let r : ℝ := Real.sqrt (1 - ‖q‖ ^ 2)
  let y : E := star q • x + (r : ℂ) • z
  have hr2 : r ^ 2 = 1 - ‖q‖ ^ 2 :=
    Real.sq_sqrt (sub_nonneg.mpr (by nlinarith [norm_nonneg q]))
  have hx_norm : ‖star q • x‖ = ‖q‖ := by
    rw [norm_smul, norm_star, hx, mul_one]
  have hz_norm : ‖(r : ℂ) • z‖ = |r| := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, hz, mul_one]
  have hy_norm : ‖y‖ = 1 := by
    have hy_sq : ‖y‖ ^ 2 = 1 := by
      have hre_xz : RCLike.re ⟪star q • x, (r : ℂ) • z⟫_ℂ = 0 := by
        rw [inner_smul_left, inner_smul_right, hxz, mul_zero, mul_zero, map_zero]
      rw [norm_add_sq (𝕜 := ℂ), hre_xz, mul_zero, add_zero, hx_norm, hz_norm, sq_abs, hr2]
      ring
    have h1 : ‖y‖ = 1 ∨ ‖y‖ = -1 := sq_eq_one_iff.mp hy_sq
    rcases h1 with h | h
    · exact h
    · linarith [norm_nonneg y]
  have hyx : ⟪y, x⟫_ℂ = q := by
    have hzx : ⟪z, x⟫_ℂ = 0 := by rw [← inner_conj_symm, hxz, map_zero]
    have hyx1 : ⟪star q • x, x⟫_ℂ = q := by
      rw [inner_smul_left, ← RCLike.star_def, star_star, inner_self_eq_norm_sq_to_K, hx,
        RCLike.ofReal_one, one_pow, mul_one]
    have hyx2 : ⟪(r : ℂ) • z, x⟫_ℂ = 0 := by
      rw [inner_smul_left, hzx, mul_zero]
    rw [inner_add_left, hyx1, hyx2, add_zero]
  exact ⟨(x, y), hx, hy_norm, hyx⟩

end ComplexPairs

end InnerProductSpace

namespace ContinuousLinearMap

open InnerProductSpace

section Seminormed

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The *$q$-numerical range* of `T : E →L[𝕜] E`, defined as
`{⟪y, T x⟫_𝕜 | (x, y) ∈ qPairs E q}`. -/
def qNumericalRange (T : E →L[𝕜] E) (q : 𝕜) : Set 𝕜 :=
  (fun p : E × E ↦ ⟪p.2, T p.1⟫_𝕜) '' qPairs E q

lemma qNumericalRange_def (T : E →L[𝕜] E) (q : 𝕜) :
    T.qNumericalRange q = (fun p : E × E ↦ ⟪p.2, T p.1⟫_𝕜) '' qPairs E q := rfl

@[simp, grind =]
lemma mem_qNumericalRange_iff {T : E →L[𝕜] E} {q z : 𝕜} :
    z ∈ T.qNumericalRange q ↔ ∃ x y : E, (x, y) ∈ qPairs E q ∧ ⟪y, T x⟫_𝕜 = z := by
  simp only [qNumericalRange_def, Set.mem_image, Prod.exists]

/-- The *$q$-numerical radius* of `T : E →L[𝕜] E`, defined as
`sSup (norm '' T.qNumericalRange q)` (defaulting to `0` when `qPairs E q = ∅`). -/
noncomputable def qNumericalRadius (T : E →L[𝕜] E) (q : 𝕜) : ℝ :=
  sSup (norm '' T.qNumericalRange q)

lemma qNumericalRadius_def (T : E →L[𝕜] E) (q : 𝕜) :
    T.qNumericalRadius q = sSup (norm '' T.qNumericalRange q) := rfl

/-- Every element of `T.qNumericalRange q` has norm bounded above by `‖T‖`. -/
lemma norm_le_opNorm_of_mem_qNumericalRange {T : E →L[𝕜] E} {q z : 𝕜}
    (hz : z ∈ T.qNumericalRange q) : ‖z‖ ≤ ‖T‖ := by
  obtain ⟨x, y, hxy, rfl⟩ := mem_qNumericalRange_iff.mp hz
  rw [mem_qPairs_iff] at hxy
  calc ‖⟪y, T x⟫_𝕜‖ ≤ ‖y‖ * ‖T x‖ := norm_inner_le_norm y (T x)
    _ ≤ ‖y‖ * (‖T‖ * ‖x‖) := mul_le_mul_of_nonneg_left (T.le_opNorm x) (norm_nonneg y)
    _ = ‖T‖ := by rw [hxy.1, hxy.2.1, one_mul, mul_one]

/-- `{‖z‖ | z ∈ T.qNumericalRange q}` is bounded above by `‖T‖`. -/
lemma bddAbove_norm_image_qNumericalRange (T : E →L[𝕜] E) (q : 𝕜) :
    BddAbove (norm '' T.qNumericalRange q) :=
  ⟨‖T‖, by rintro _ ⟨z, hz, rfl⟩; exact norm_le_opNorm_of_mem_qNumericalRange hz⟩

/-- `T.qNumericalRange q` is contained in the closed ball of radius `‖T‖`. -/
lemma qNumericalRange_subset_closedBall (T : E →L[𝕜] E) (q : 𝕜) :
    T.qNumericalRange q ⊆ Metric.closedBall (0 : 𝕜) ‖T‖ :=
  fun _ hz ↦ Metric.mem_closedBall.mpr (by simpa using norm_le_opNorm_of_mem_qNumericalRange hz)

/-- The $q$-numerical range of any bounded operator is metrically bounded. -/
lemma isBounded_qNumericalRange (T : E →L[𝕜] E) (q : 𝕜) :
    Bornology.IsBounded (T.qNumericalRange q) :=
  Metric.isBounded_closedBall.subset (T.qNumericalRange_subset_closedBall q)

/-- Whenever `1 < ‖q‖`, `T.qNumericalRange q = ∅`. -/
lemma qNumericalRange_eq_empty_of_one_lt_norm (T : E →L[𝕜] E) {q : 𝕜} (hq : 1 < ‖q‖) :
    T.qNumericalRange q = ∅ := by
  simp [qNumericalRange_def, qPairs_eq_empty_of_one_lt_norm hq]

/-- Scaling an operator scales its $q$-numerical range. -/
lemma qNumericalRange_smul (c : 𝕜) (T : E →L[𝕜] E) (q : 𝕜) :
    (c • T).qNumericalRange q = (c * ·) '' T.qNumericalRange q := by
  ext z
  simp only [mem_qNumericalRange_iff, smul_apply, inner_smul_right, Set.mem_image]
  exact ⟨fun ⟨x, y, hxy, hz⟩ ↦ ⟨⟪y, T x⟫_𝕜, ⟨x, y, hxy, rfl⟩, hz⟩,
    fun ⟨_, ⟨x, y, hxy, rfl⟩, hz⟩ ↦ ⟨x, y, hxy, hz⟩⟩

/-- Negating an operator negates its $q$-numerical range. -/
@[simp]
lemma qNumericalRange_neg (T : E →L[𝕜] E) (q : 𝕜) :
    (-T).qNumericalRange q = -T.qNumericalRange q := by
  ext z
  simp only [mem_qNumericalRange_iff, neg_apply, inner_neg_right, Set.mem_neg, neg_eq_iff_eq_neg]

/-- Adding a scalar multiple `c • 1` translates the $q$-numerical range by `q * c`. -/
lemma qNumericalRange_add_smul_one (T : E →L[𝕜] E) (q c : 𝕜) :
    (T + c • (1 : E →L[𝕜] E)).qNumericalRange q = (· + q * c) '' T.qNumericalRange q := by
  ext z
  simp only [mem_qNumericalRange_iff, add_apply, smul_apply, one_def, id_apply, inner_add_right,
    inner_smul_right, Set.mem_image]
  constructor
  · rintro ⟨x, y, hxy, hz⟩
    have hq : ⟪y, x⟫_𝕜 = q := (mem_qPairs_iff.mp hxy).2.2
    exact ⟨⟪y, T x⟫_𝕜, ⟨x, y, hxy, rfl⟩, by rw [← hz, hq, mul_comm c q]⟩
  · rintro ⟨_, ⟨x, y, hxy, rfl⟩, hz⟩
    have hq : ⟪y, x⟫_𝕜 = q := (mem_qPairs_iff.mp hxy).2.2
    exact ⟨x, y, hxy, by rw [← hz, hq, mul_comm c q]⟩

/-- Subtracting `c • 1` translates the $q$-numerical range by `-(q * c)`. -/
lemma qNumericalRange_sub_smul_one (T : E →L[𝕜] E) (q c : 𝕜) :
    (T - c • (1 : E →L[𝕜] E)).qNumericalRange q = (· - q * c) '' T.qNumericalRange q := by
  simpa [sub_eq_add_neg, neg_smul, mul_neg] using T.qNumericalRange_add_smul_one q (-c)

/-- Rotating `q` by a unimodular scalar `u` (`‖u‖ = 1`) scales the $q$-numerical range by `u`. -/
lemma qNumericalRange_smul_q_of_norm_eq_one (T : E →L[𝕜] E) {u : 𝕜} (hu : ‖u‖ = 1) (q : 𝕜) :
    T.qNumericalRange (u * q) = (u * ·) '' T.qNumericalRange q := by
  ext z
  simp only [mem_qNumericalRange_iff, Set.mem_image]
  constructor
  · rintro ⟨x, y, hxy, rfl⟩
    have hinv : ‖u⁻¹‖ = 1 := by rw [norm_inv, hu, inv_one]
    have hmem : (u⁻¹ • x, y) ∈ qPairs E q := by
      have h := (smul_fst_mem_qPairs_iff hinv (x := x) (y := y) (q := u * q)).mpr hxy
      simpa [inv_mul_cancel_left₀ (norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero))] using h
    refine ⟨⟪y, T (u⁻¹ • x)⟫_𝕜, ⟨u⁻¹ • x, y, hmem, rfl⟩, ?_⟩
    rw [map_smul, inner_smul_right, ← mul_assoc,
      mul_inv_cancel₀ (norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)), one_mul]
  · rintro ⟨_, ⟨x, y, hxy, rfl⟩, rfl⟩
    refine ⟨u • x, y, (smul_fst_mem_qPairs_iff hu).mpr hxy, ?_⟩
    rw [map_smul, inner_smul_right]

/-- The $q$-numerical radius is nonnegative. -/
theorem qNumericalRadius_nonneg (T : E →L[𝕜] E) (q : 𝕜) : 0 ≤ T.qNumericalRadius q :=
  Real.sSup_nonneg (by rintro _ ⟨z, -, rfl⟩; exact norm_nonneg z)

/-- For `0 ≤ c`, `T.qNumericalRadius q ≤ c` iff `‖⟪y, T x⟫_𝕜‖ ≤ c` for all `(x, y) ∈ qPairs E q`.
-/
theorem qNumericalRadius_le_iff {T : E →L[𝕜] E} {q : 𝕜} {c : ℝ} (hc : 0 ≤ c) :
    T.qNumericalRadius q ≤ c ↔ ∀ x y : E, (x, y) ∈ qPairs E q → ‖⟪y, T x⟫_𝕜‖ ≤ c := by
  refine ⟨fun h x y hxy ↦ ?_, fun h ↦ Real.sSup_le ?_ hc⟩
  · exact (le_csSup (T.bddAbove_norm_image_qNumericalRange q)
      ⟨⟪y, T x⟫_𝕜, mem_qNumericalRange_iff.mpr ⟨x, y, hxy, rfl⟩, rfl⟩).trans h
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨x, y, hxy, rfl⟩ := mem_qNumericalRange_iff.mp hz
    exact h x y hxy

/-- `T.qNumericalRadius q ≤ ‖T‖` for every operator `T` and scalar `q`. -/
theorem qNumericalRadius_le_opNorm (T : E →L[𝕜] E) (q : 𝕜) : T.qNumericalRadius q ≤ ‖T‖ :=
  Real.sSup_le (by rintro _ ⟨z, hz, rfl⟩; exact norm_le_opNorm_of_mem_qNumericalRange hz)
    (opNorm_nonneg T)

/-- The zero operator has $q$-numerical radius `0`. -/
@[simp]
theorem qNumericalRadius_zero (q : 𝕜) : (0 : E →L[𝕜] E).qNumericalRadius q = 0 :=
  le_antisymm ((qNumericalRadius_le_opNorm 0 q).trans (by simp)) (qNumericalRadius_nonneg 0 q)

/-- Absolute homogeneity: `(c • T).qNumericalRadius q = ‖c‖ * T.qNumericalRadius q`. -/
theorem qNumericalRadius_smul (c : 𝕜) (T : E →L[𝕜] E) (q : 𝕜) :
    (c • T).qNumericalRadius q = ‖c‖ * T.qNumericalRadius q := by
  have hle : ∀ (a : 𝕜) (S : E →L[𝕜] E),
      (a • S).qNumericalRadius q ≤ ‖a‖ * S.qNumericalRadius q := by
    intro a S
    rw [qNumericalRadius_le_iff (mul_nonneg (norm_nonneg a) (S.qNumericalRadius_nonneg q))]
    intro x y hxy
    rw [smul_apply, inner_smul_right, norm_mul]
    exact mul_le_mul_of_nonneg_left
      ((S.qNumericalRadius_le_iff (S.qNumericalRadius_nonneg q)).mp le_rfl x y hxy)
      (norm_nonneg a)
  refine le_antisymm (hle c T) ?_
  by_cases hc : c = 0
  · simp [hc]
  · have hinv := hle c⁻¹ (c • T)
    rw [inv_smul_smul₀ hc, norm_inv] at hinv
    exact (le_inv_mul_iff₀ (norm_pos_iff.mpr hc)).mp hinv

/-- Negation preserves the $q$-numerical radius. -/
@[simp]
theorem qNumericalRadius_neg (T : E →L[𝕜] E) (q : 𝕜) :
    (-T).qNumericalRadius q = T.qNumericalRadius q := by
  rw [← neg_one_smul 𝕜 T, qNumericalRadius_smul, norm_neg, norm_one, one_mul]

/-- Subadditivity of the $q$-numerical radius. -/
theorem qNumericalRadius_add_le (S T : E →L[𝕜] E) (q : 𝕜) :
    (S + T).qNumericalRadius q ≤ S.qNumericalRadius q + T.qNumericalRadius q := by
  rw [qNumericalRadius_le_iff
    (add_nonneg (S.qNumericalRadius_nonneg q) (T.qNumericalRadius_nonneg q))]
  intro x y hxy
  rw [add_apply, inner_add_right]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (S.qNumericalRadius_le_iff (S.qNumericalRadius_nonneg q)).mp le_rfl x y hxy
  · exact (T.qNumericalRadius_le_iff (T.qNumericalRadius_nonneg q)).mp le_rfl x y hxy

variable (E) in
/-- The $q$-numerical radius bundled as a `Seminorm 𝕜 (E →L[𝕜] E)`. -/
noncomputable def qNumericalRadiusSeminorm (q : 𝕜) : Seminorm 𝕜 (E →L[𝕜] E) :=
  Seminorm.of (fun T : E →L[𝕜] E ↦ T.qNumericalRadius q)
    (fun S T ↦ qNumericalRadius_add_le S T q)
    (fun c T ↦ qNumericalRadius_smul c T q)

lemma qNumericalRadiusSeminorm_def (q : 𝕜) :
    (qNumericalRadiusSeminorm E q : (E →L[𝕜] E) → ℝ) = fun T ↦ T.qNumericalRadius q := rfl

@[simp, grind =]
lemma qNumericalRadiusSeminorm_apply (q : 𝕜) (T : E →L[𝕜] E) :
    qNumericalRadiusSeminorm E q T = T.qNumericalRadius q := rfl

end Seminormed

section IsometricInvariance

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [SeminormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- Conjugating by a linear isometric equivalence preserves the $q$-numerical range. -/
@[simp]
lemma qNumericalRange_toContinuousLinearEquiv_conj (U : F ≃ₗᵢ[𝕜] E) (T : E →L[𝕜] E) (q : 𝕜) :
    (((U.toContinuousLinearEquiv.symm : E →L[𝕜] F) ∘L T ∘L (U : F →L[𝕜] E))).qNumericalRange q =
      T.qNumericalRange q := by
  ext z
  simp only [mem_qNumericalRange_iff, comp_apply,
    ← LinearIsometryEquiv.toContinuousLinearEquiv_symm, LinearIsometryEquiv.coe_coe'']
  constructor
  · rintro ⟨x, y, hxy, hz⟩
    refine ⟨U x, U y, (linearIsometryEquiv_mem_qPairs_iff U).mpr hxy, ?_⟩
    simp only [← hz, ← U.inner_map_map, U.apply_symm_apply]
  · rintro ⟨x, y, hxy, hz⟩
    refine ⟨U.symm x, U.symm y,
      (linearIsometryEquiv_mem_qPairs_iff U).mp (by simpa using hxy), ?_⟩
    simp only [← hz, ← U.inner_map_map, U.apply_symm_apply]

/-- Conjugating by `U : F ≃ₗᵢ[𝕜] E` preserves `qNumericalRange`. -/
lemma qNumericalRange_linearIsometryEquiv_conj (U : F ≃ₗᵢ[𝕜] E) (T : E →L[𝕜] E) (q : 𝕜) :
    ((U.symm : E →L[𝕜] F) ∘L T ∘L (U : F →L[𝕜] E)).qNumericalRange q = T.qNumericalRange q := by
  simp

/-- Conjugating by a linear isometric equivalence preserves `qNumericalRadius`. -/
@[simp]
lemma qNumericalRadius_toContinuousLinearEquiv_conj (U : F ≃ₗᵢ[𝕜] E) (T : E →L[𝕜] E) (q : 𝕜) :
    (((U.toContinuousLinearEquiv.symm : E →L[𝕜] F) ∘L T ∘L (U : F →L[𝕜] E))).qNumericalRadius q =
      T.qNumericalRadius q := by
  rw [qNumericalRadius_def, qNumericalRange_toContinuousLinearEquiv_conj, ← qNumericalRadius_def]

/-- Conjugating by `U : F ≃ₗᵢ[𝕜] E` preserves `qNumericalRadius`. -/
lemma qNumericalRadius_linearIsometryEquiv_conj (U : F ≃ₗᵢ[𝕜] E) (T : E →L[𝕜] E) (q : 𝕜) :
    ((U.symm : E →L[𝕜] F) ∘L T ∘L (U : F →L[𝕜] E)).qNumericalRadius q = T.qNumericalRadius q := by
  simp

end IsometricInvariance

section Normed

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- When `qPairs E q` is nonempty, `(0 : E →L[𝕜] E).qNumericalRange q = {0}`. -/
@[simp]
lemma qNumericalRange_zero {q : 𝕜} (hq : (qPairs E q).Nonempty) :
    (0 : E →L[𝕜] E).qNumericalRange q = {0} :=
  Set.eq_singleton_iff_nonempty_unique_mem.mpr
    ⟨let ⟨⟨x, y⟩, hxy⟩ := hq; ⟨0, mem_qNumericalRange_iff.mpr ⟨x, y, hxy, by simp⟩⟩,
      by rintro _ hz; obtain ⟨x, y, -, rfl⟩ := mem_qNumericalRange_iff.mp hz; simp⟩

/-- When `qPairs E q` is nonempty, `(1 : E →L[𝕜] E).qNumericalRange q = {q}`. -/
@[simp]
lemma qNumericalRange_one {q : 𝕜} (hq : (qPairs E q).Nonempty) :
    (1 : E →L[𝕜] E).qNumericalRange q = {q} :=
  Set.eq_singleton_iff_nonempty_unique_mem.mpr
    ⟨let ⟨⟨x, y⟩, hxy⟩ := hq; ⟨q, mem_qNumericalRange_iff.mpr
      ⟨x, y, hxy, by simpa using (mem_qPairs_iff.mp hxy).2.2⟩⟩,
      fun _ hz ↦ by
        obtain ⟨x, y, hxy, rfl⟩ := mem_qNumericalRange_iff.mp hz
        exact (mem_qPairs_iff.mp hxy).2.2⟩

/-- At `q = 1`, `T.qNumericalRange 1` coincides with the classical numerical range
`T.numericalRange`. -/
@[simp]
theorem qNumericalRange_one_eq_numericalRange (T : E →L[𝕜] E) :
    T.qNumericalRange 1 = T.numericalRange := by
  rw [qNumericalRange_def, qPairs_one_eq_diag, Set.image_image, numericalRange_def]

/-- At `q = 1`, `T.qNumericalRadius 1` coincides with `T.numericalRadius`. -/
@[simp]
theorem qNumericalRadius_one_eq_numericalRadius (T : E →L[𝕜] E) :
    T.qNumericalRadius 1 = T.numericalRadius := by
  rw [qNumericalRadius_def, qNumericalRange_one_eq_numericalRange, numericalRadius_def]

/-- Adjoint identity: `T.adjoint.qNumericalRange (conj q) = star '' T.qNumericalRange q`. -/
@[simp]
theorem qNumericalRange_adjoint [CompleteSpace E] (T : E →L[𝕜] E) (q : 𝕜) :
    T.adjoint.qNumericalRange (conj q) = star '' T.qNumericalRange q := by
  ext z
  simp only [mem_qNumericalRange_iff, Set.mem_image]
  constructor
  · rintro ⟨x, y, hxy, hz⟩
    rw [← RCLike.star_def] at hxy
    refine ⟨⟪x, T y⟫_𝕜, ⟨y, x, (swap_mem_qPairs_iff.mp hxy), rfl⟩, ?_⟩
    rw [← hz, RCLike.star_def, inner_conj_symm, adjoint_inner_right]
  · rintro ⟨_, ⟨x, y, hxy, rfl⟩, hz⟩
    refine ⟨y, x, ?_, ?_⟩
    · rw [← RCLike.star_def]
      exact swap_mem_qPairs_iff.mpr hxy
    · rw [← hz, RCLike.star_def, inner_conj_symm, adjoint_inner_right]

/-- Taking the Hilbert-space adjoint conjugates `q` in the $q$-numerical radius. -/
@[simp]
theorem qNumericalRadius_adjoint [CompleteSpace E] (T : E →L[𝕜] E) (q : 𝕜) :
    T.adjoint.qNumericalRadius (conj q) = T.qNumericalRadius q := by
  rw [qNumericalRadius_def, qNumericalRange_adjoint, Set.image_image]
  simp only [norm_star, ← qNumericalRadius_def]

/-- On a finite-dimensional inner product space, `T.qNumericalRange q` is compact. -/
theorem isCompact_qNumericalRange [FiniteDimensional 𝕜 E] (T : E →L[𝕜] E) (q : 𝕜) :
    IsCompact (T.qNumericalRange q) := by
  have hcont : Continuous (fun p : E × E ↦ ⟪p.2, T p.1⟫_𝕜) :=
    Continuous.inner continuous_snd (T.continuous.comp continuous_fst)
  exact (isCompact_qPairs (E := E) q).image hcont

end Normed

section ComplexNormEquivalence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- When `2 ≤ Module.rank ℂ E` and `‖q‖ ≤ 1`, `T.qNumericalRange q` is nonempty. -/
theorem qNumericalRange_nonempty (hE : (2 : Cardinal) ≤ Module.rank ℂ E) {q : ℂ} (hq : ‖q‖ ≤ 1)
    (T : E →L[ℂ] E) : (T.qNumericalRange q).Nonempty := by
  obtain ⟨⟨x, y⟩, hxy⟩ := qPairs_nonempty hE hq
  exact ⟨⟪y, T x⟫_ℂ, mem_qNumericalRange_iff.mpr ⟨x, y, hxy, rfl⟩⟩

/-- When `E` is nontrivial and `‖q‖ = 1`, `T.qNumericalRange q` is nonempty. -/
theorem qNumericalRange_nonempty_of_norm_eq_one [Nontrivial E] {q : ℂ} (hq : ‖q‖ = 1)
    (T : E →L[ℂ] E) : (T.qNumericalRange q).Nonempty := by
  obtain ⟨⟨x, y⟩, hxy⟩ := qPairs_nonempty_of_norm_eq_one (E := E) hq
  exact ⟨⟪y, T x⟫_ℂ, mem_qNumericalRange_iff.mpr ⟨x, y, hxy, rfl⟩⟩

/-- Comparison between the $q$-numerical radius and the classical numerical radius:
`‖q‖ * T.numericalRadius ≤ T.qNumericalRadius q`. -/
theorem norm_mul_numericalRadius_le_qNumericalRadius
    (hE : (2 : Cardinal) ≤ Module.rank ℂ E) {q : ℂ} (hq : ‖q‖ ≤ 1) (T : E →L[ℂ] E) :
    ‖q‖ * T.numericalRadius ≤ T.qNumericalRadius q := by
  by_cases hq0 : q = 0
  · simp [hq0, T.qNumericalRadius_nonneg 0]
  · have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
    rw [← le_div_iff₀' hqpos]
    refine (T.numericalRadius_le_iff (div_nonneg (T.qNumericalRadius_nonneg q) hqpos.le)).mpr
      fun x hx ↦ ?_
    obtain ⟨z, hz, hxz⟩ := exists_norm_eq_one_inner_eq_zero_of_two_le_rank hE hx
    let r : ℝ := Real.sqrt (1 - ‖q‖ ^ 2)
    have hr2 : r ^ 2 = 1 - ‖q‖ ^ 2 := Real.sq_sqrt (sub_nonneg.mpr (by nlinarith [norm_nonneg q]))
    have hzx : ⟪z, x⟫_ℂ = 0 := by rw [← inner_conj_symm, hxz, map_zero]
    have hnorm_pm : ∀ ε : ℝ, ε ^ 2 = 1 → ‖star q • x + ((ε * r : ℝ) : ℂ) • z‖ = 1 := by
      intro ε hε
      have hre : RCLike.re ⟪star q • x, ((ε * r : ℝ) : ℂ) • z⟫_ℂ = 0 := by
        rw [inner_smul_left, inner_smul_right, hxz, mul_zero, mul_zero, map_zero]
      have hsq : ‖star q • x + ((ε * r : ℝ) : ℂ) • z‖ ^ 2 = 1 := by
        rw [norm_add_sq (𝕜 := ℂ), hre, mul_zero, add_zero, norm_smul, norm_smul, norm_star,
          hx, hz, mul_one, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
          hε, one_mul, hr2]
        ring
      rcases sq_eq_one_iff.mp hsq with h | h
      · exact h
      · linarith [norm_nonneg (star q • x + ((ε * r : ℝ) : ℂ) • z)]
    let yp : E := star q • x + ((1 * r : ℝ) : ℂ) • z
    let ym : E := star q • x + ((-1 * r : ℝ) : ℂ) • z
    have hyp : (x, yp) ∈ qPairs E q := by
      refine ⟨hx, hnorm_pm 1 (one_pow 2), ?_⟩
      rw [inner_add_left, inner_smul_left, inner_smul_left, hzx, mul_zero, add_zero,
        ← RCLike.star_def, star_star, inner_self_eq_norm_sq_to_K, hx, RCLike.ofReal_one, one_pow,
        mul_one]
    have hym : (x, ym) ∈ qPairs E q := by
      refine ⟨hx, hnorm_pm (-1) (by norm_num), ?_⟩
      rw [inner_add_left, inner_smul_left, inner_smul_left, hzx, mul_zero, add_zero,
        ← RCLike.star_def, star_star, inner_self_eq_norm_sq_to_K, hx, RCLike.ofReal_one, one_pow,
        mul_one]
    have hsum : ⟪yp, T x⟫_ℂ + ⟪ym, T x⟫_ℂ = 2 * q * ⟪x, T x⟫_ℂ := by
      simp only [yp, ym, inner_add_left, inner_smul_left, ← RCLike.star_def, star_star]
      simp [Complex.conj_ofReal]
      ring
    have hbp := (T.qNumericalRadius_le_iff (T.qNumericalRadius_nonneg q)).mp le_rfl x yp hyp
    have hbm := (T.qNumericalRadius_le_iff (T.qNumericalRadius_nonneg q)).mp le_rfl x ym hym
    have hle : 2 * ‖q‖ * ‖⟪x, T x⟫_ℂ‖ ≤ 2 * T.qNumericalRadius q := by
      calc 2 * ‖q‖ * ‖⟪x, T x⟫_ℂ‖
          = ‖(2 : ℂ) * q * ⟪x, T x⟫_ℂ‖ := by
            rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
        _ = ‖⟪yp, T x⟫_ℂ + ⟪ym, T x⟫_ℂ‖ := by rw [hsum]
        _ ≤ ‖⟪yp, T x⟫_ℂ‖ + ‖⟪ym, T x⟫_ℂ‖ := norm_add_le _ _
        _ ≤ T.qNumericalRadius q + T.qNumericalRadius q := add_le_add hbp hbm
        _ = 2 * T.qNumericalRadius q := (two_mul _).symm
    rw [le_div_iff₀' hqpos]
    linarith

/-- **Li--Mehta--Rodman two-sided bound**: for `(2 : Cardinal) ≤ Module.rank ℂ E` and `‖q‖ ≤ 1`,
`‖q‖ / 2 * ‖T‖ ≤ T.qNumericalRadius q`. -/
theorem half_norm_mul_opNorm_le_qNumericalRadius
    (hE : (2 : Cardinal) ≤ Module.rank ℂ E) {q : ℂ} (hq : ‖q‖ ≤ 1) (T : E →L[ℂ] E) :
    ‖q‖ / 2 * ‖T‖ ≤ T.qNumericalRadius q := by
  calc ‖q‖ / 2 * ‖T‖ = ‖q‖ * (‖T‖ / 2) := by ring
    _ ≤ ‖q‖ * T.numericalRadius :=
      mul_le_mul_of_nonneg_left T.half_opNorm_le_numericalRadius (norm_nonneg q)
    _ ≤ T.qNumericalRadius q := T.norm_mul_numericalRadius_le_qNumericalRadius hE hq

/-- **Norm criterion**: when `2 ≤ Module.rank ℂ E` and `0 < ‖q‖ ≤ 1`, `T.qNumericalRadius q = 0`
if and only if `T = 0`. -/
theorem qNumericalRadius_eq_zero_iff
    (hE : (2 : Cardinal) ≤ Module.rank ℂ E) {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ ≤ 1)
    (T : E →L[ℂ] E) :
    T.qNumericalRadius q = 0 ↔ T = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hle := T.half_norm_mul_opNorm_le_qNumericalRadius hE hq
  rw [h] at hle
  have hqpos : 0 < ‖q‖ / 2 := half_pos (norm_pos_iff.mpr hq0)
  have hnorm0 : ‖T‖ ≤ 0 := nonpos_of_mul_nonpos_right hle hqpos
  exact norm_le_zero_iff.mp hnorm0

/-- **Scalar characterization**: when `2 ≤ Module.rank ℂ E`, `q ≠ 0`, and `‖q‖ ≤ 1`,
`T.qNumericalRange q = {q * c}` if and only if `T = c • 1`. -/
theorem qNumericalRange_eq_singleton_iff
    (hE : (2 : Cardinal) ≤ Module.rank ℂ E) {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ ≤ 1)
    (T : E →L[ℂ] E) (c : ℂ) :
    T.qNumericalRange q = {q * c} ↔ T = c • (1 : E →L[ℂ] E) := by
  constructor
  · intro hrange
    have hsub : (T - c • (1 : E →L[ℂ] E)).qNumericalRange q = {0} := by
      rw [qNumericalRange_sub_smul_one, hrange, Set.image_singleton, sub_self]
    have hrad : (T - c • (1 : E →L[ℂ] E)).qNumericalRadius q = 0 := by
      rw [qNumericalRadius_def, hsub, Set.image_singleton, norm_zero, csSup_singleton]
    exact sub_eq_zero.mp ((qNumericalRadius_eq_zero_iff hE hq0 hq _).mp hrad)
  · rintro rfl
    rw [qNumericalRange_smul, qNumericalRange_one (qPairs_nonempty hE hq), Set.image_singleton,
      mul_comm]

end ComplexNormEquivalence

section Witnesses

private lemma rank_euclidean_fin_two :
    (2 : Cardinal) ≤ Module.rank ℂ (EuclideanSpace ℂ (Fin 2)) := by
  rw [rank_eq_card_basis (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis]
  simp

/-- On `EuclideanSpace ℂ (Fin 2)`, the identity operator has $q$-numerical range `{q}` for every
`‖q‖ ≤ 1`. -/
theorem qNumericalRange_one_finTwo {q : ℂ} (hq : ‖q‖ ≤ 1) :
    (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).qNumericalRange q = {q} :=
  qNumericalRange_one (qPairs_nonempty rank_euclidean_fin_two hq)

/-- Positive two-sided norm evaluation witness at `q = 1 / 2`: on `EuclideanSpace ℂ (Fin 2)`,
`1` has `(1 : H →L[ℂ] H).qNumericalRadius (1 / 2) = 1 / 2`, strictly inside `[1/4, 1]`. -/
theorem qNumericalRadius_one_half_finTwo :
    (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).qNumericalRadius (1 / 2) =
      1 / 2 := by
  have hle : ‖(1 / 2 : ℂ)‖ ≤ 1 := by norm_num
  rw [qNumericalRadius_def, qNumericalRange_one_finTwo hle, Set.image_singleton]
  norm_num

/-- Sharpness witness for `q ≠ 0`: at `q = 0`, the nonzero identity operator on
`EuclideanSpace ℂ (Fin 2)` satisfies `qNumericalRange 0 = {0}` and `qNumericalRadius 0 = 0`,
showing that `q ≠ 0` is sharp in both `qNumericalRadius_eq_zero_iff` and
`qNumericalRange_eq_singleton_iff`. -/
theorem qNumericalRadius_one_zero_finTwo :
    (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ≠ 0 ∧
      (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).qNumericalRange 0 = {0} ∧
      (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).qNumericalRadius 0 = 0 := by
  refine ⟨one_ne_zero, qNumericalRange_one_finTwo (by norm_num), ?_⟩
  rw [qNumericalRadius_def, qNumericalRange_one_finTwo (by norm_num), Set.image_singleton,
    norm_zero, csSup_singleton]

end Witnesses

end ContinuousLinearMap
