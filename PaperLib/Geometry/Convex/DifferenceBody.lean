module

public import Mathlib.Analysis.Convex.Body
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Real.Pi.Wallis
import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Section

/-!
# Difference Bodies, Asymmetric Volume Bounds, and the Rogers–Shephard Inequality

Full-dimensional convex bodies (`Convex.IsConvexBody`), the symmetric unit cube
`Convex.symmUnitCube`, the convex difference-join `Convex.differenceJoin`, the asymmetric
difference-body inequality (Rogers–Shephard 1958), the Brunn–Minkowski lower bound, and the
Rogers–Shephard upper bound on `volume.real (K - K)`, together with the exact Beta integral and
the Wallis central binomial bound.

## Main declarations

- **Full-dimensional convex bodies**: `Convex.IsConvexBody`, `Convex.isConvexBody_def`,
  `Convex.isConvexBody_iff`, projections (`convex`, `isCompact`, `nonempty_interior`, `nonempty`,
  `isClosed`, `isBounded`, `measurableSet`, `nullMeasurableSet`), `IsConvexBody.toConvexBody`
  interop bridge, closure under `vadd`, `neg`, `smul`, `image_affineEquiv`,
  `add_of_convex_isCompact_nonempty`, `add`, `sub_smul`, `differenceBody`, and
  `exists_mem_interior_zero_mem`.
- **Measure & central symmetry**: `IsConvexBody.volume_pos`, `volume_ne_zero`, `volume_ne_top`,
  `volumeReal_pos`, `Convex.volumeReal_smul_nonneg`, `Convex.volumeReal_neg`,
  `Convex.volumeReal_sub_self_eq_two_pow_mul_of_centrally_symmetric`,
  `Convex.volumeReal_sub_self_eq_two_pow_mul_of_neg_eq`.
- **Symmetric unit cube & witnesses**: `Convex.symmUnitCube`, `Convex.symmUnitCube_def`,
  `Convex.mem_symmUnitCube_iff`, `Convex.zero_mem_symmUnitCube`, `Convex.neg_symmUnitCube`,
  `Convex.closedBall_subset_symmUnitCube`, `Convex.symmUnitCube_subset_closedBall`,
  `Convex.isConvexBody_symmUnitCube`, `Convex.volume_symmUnitCube`,
  `Convex.volumeReal_symmUnitCube`, `Convex.isConvexBody_closedBall`,
  `Convex.not_isConvexBody_empty`, `Convex.not_isConvexBody_singleton`,
  `Convex.not_isConvexBody_singleton_zero_euclideanSpace`.
- **Difference-join & asymmetric bound**: `Convex.differenceJoin`, `Convex.differenceJoin_def`,
  `Convex.convex_differenceJoin`, `Convex.mem_differenceJoin_iff`,
  `Convex.differenceJoin_inter_snd_eq`, `Convex.differenceJoin_inter_snd_one_sub_eq`,
  `Convex.volumeReal_smul_sub_one_sub_smul_symm`,
  `Convex.volumeReal_smul_sub_one_sub_smul_le_half`,
  `Convex.isGreatest_volumeReal_smul_sub_one_sub_smul_half`,
  `Convex.sSup_volumeReal_smul_sub_one_sub_smul_eq_half`, `Convex.volumeReal_sub_smul_le`.
- **Brunn–Minkowski & Rogers–Shephard**: `Convex.two_pow_mul_volumeReal_le_sub_self`,
  `Convex.integral_one_sub_rpow_inv_pow`, `Convex.lintegral_volume_inter_vadd_eq_mul`,
  `Convex.volume_sub_self_le_choose_mul`, `Convex.volumeReal_sub_self_le_choose_mul`,
  `Convex.choose_two_mul_le_four_pow_div_sqrt_pi_mul`,
  `Convex.volumeReal_sub_self_le_four_pow_div_sqrt_mul`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Pointwise Topology

namespace Convex

private theorem nonempty_interior_homeomorph_image {E F : Type*} [TopologicalSpace E]
    [TopologicalSpace F] (h : E ≃ₜ F) {K : Set E} (hne : (interior K).Nonempty) :
    (interior (h '' K)).Nonempty :=
  let ⟨p, hp⟩ := hne; ⟨h p, h.image_interior K ▸ ⟨p, hp, rfl⟩⟩

private theorem neg_eq_neg_one_smul_set {E : Type*} [AddCommGroup E] [Module ℝ E] (s : Set E) :
    -s = (-1 : ℝ) • s := by ext x; simp

private theorem add_self_eq_two_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : Set E} (hK : Convex ℝ K) : K + K = (2 : ℝ) • K := by
  ext z; simp only [mem_add, mem_smul_set]
  exact ⟨fun ⟨x, hx, y, hy, h⟩ ↦ ⟨(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y,
      hK hx hy (by norm_num) (by norm_num) (by norm_num),
      by rw [smul_add, smul_smul, smul_smul]; norm_num; exact h⟩,
    fun ⟨x, hx, h⟩ ↦ ⟨x, hx, x, hx, by rw [← h]; module⟩⟩

private theorem half_smul_sub_half_smul {E : Type*} [AddCommGroup E] [Module ℝ E] (K : Set E) :
    (1 / 2 : ℝ) • K - (1 / 2 : ℝ) • K = (1 / 2 : ℝ) • (K - K) := by
  ext x; simp only [mem_sub, mem_smul_set]
  exact ⟨fun ⟨_, ⟨a, ha, h1⟩, _, ⟨b, hb, h2⟩, h3⟩ ↦
      ⟨a - b, ⟨a, ha, b, hb, rfl⟩, by rw [smul_sub, h1, h2, h3]⟩,
    fun ⟨_, ⟨a, ha, b, hb, h1⟩, h2⟩ ↦
      ⟨(1 / 2 : ℝ) • a, ⟨a, ha, rfl⟩, (1 / 2 : ℝ) • b, ⟨b, hb, rfl⟩,
        by rw [← h2, ← h1, smul_sub]⟩⟩

/-! ### Full-dimensional convex bodies (`IsConvexBody`) -/

section Basic

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- A subset `K` of a real topological vector space is a full-dimensional convex body if it is
convex, compact, and has nonempty interior. -/
def IsConvexBody (K : Set E) : Prop :=
  Convex ℝ K ∧ IsCompact K ∧ (interior K).Nonempty

theorem isConvexBody_def (K : Set E) :
    IsConvexBody K = (Convex ℝ K ∧ IsCompact K ∧ (interior K).Nonempty) := rfl

@[simp, grind =]
theorem isConvexBody_iff {K : Set E} :
    IsConvexBody K ↔ Convex ℝ K ∧ IsCompact K ∧ (interior K).Nonempty := Iff.rfl

theorem IsConvexBody.convex {K : Set E} (hK : IsConvexBody K) : Convex ℝ K := hK.1

theorem IsConvexBody.isCompact {K : Set E} (hK : IsConvexBody K) : IsCompact K := hK.2.1

theorem IsConvexBody.nonempty_interior {K : Set E} (hK : IsConvexBody K) :
    (interior K).Nonempty := hK.2.2

theorem IsConvexBody.nonempty {K : Set E} (hK : IsConvexBody K) : K.Nonempty :=
  hK.nonempty_interior.mono interior_subset

theorem IsConvexBody.isClosed [T2Space E] {K : Set E} (hK : IsConvexBody K) : IsClosed K :=
  hK.isCompact.isClosed

theorem IsConvexBody.measurableSet [T2Space E] [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK : IsConvexBody K) : MeasurableSet K := hK.isClosed.measurableSet

theorem IsConvexBody.nullMeasurableSet [T2Space E] [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK : IsConvexBody K) {μ : Measure E} : NullMeasurableSet K μ :=
  hK.measurableSet.nullMeasurableSet

/-- Convert a full-dimensional convex body to a bundled `ConvexBody E`. -/
def IsConvexBody.toConvexBody {K : Set E} (hK : IsConvexBody K) : ConvexBody E :=
  ⟨K, hK.convex, hK.isCompact, hK.nonempty⟩

theorem IsConvexBody.toConvexBody_def {K : Set E} (hK : IsConvexBody K) :
    hK.toConvexBody = ⟨K, hK.convex, hK.isCompact, hK.nonempty⟩ := rfl

@[simp, grind =]
theorem IsConvexBody.coe_toConvexBody {K : Set E} (hK : IsConvexBody K) :
    (hK.toConvexBody : Set E) = K := rfl

@[simp, grind =]
theorem IsConvexBody.mem_toConvexBody_iff {K : Set E} (hK : IsConvexBody K) {x : E} :
    x ∈ hK.toConvexBody ↔ x ∈ K := Iff.rfl

/-- The empty set is never a full-dimensional convex body. -/
theorem not_isConvexBody_empty : ¬ IsConvexBody (∅ : Set E) := fun h ↦ by simpa using h.nonempty

/-- Translation preserves full-dimensional convex bodies. -/
theorem IsConvexBody.vadd [ContinuousAdd E] {K : Set E} (hK : IsConvexBody K) (x : E) :
    IsConvexBody (x +ᵥ K) :=
  ⟨hK.convex.vadd x, by simpa [← image_vadd] using hK.isCompact.image (continuous_const_vadd x),
    by simpa [← image_vadd] using
      nonempty_interior_homeomorph_image (Homeomorph.addLeft x) hK.nonempty_interior⟩

/-- Negation preserves full-dimensional convex bodies. -/
theorem IsConvexBody.neg [ContinuousNeg E] {K : Set E} (hK : IsConvexBody K) :
    IsConvexBody (-K) :=
  ⟨hK.convex.neg, hK.isCompact.neg, by
    simpa [← image_neg_eq_neg] using
      nonempty_interior_homeomorph_image (Homeomorph.neg E) hK.nonempty_interior⟩

/-- Nonzero scalar dilation preserves full-dimensional convex bodies. -/
theorem IsConvexBody.smul [ContinuousSMul ℝ E] {K : Set E} (hK : IsConvexBody K)
    {r : ℝ} (hr : r ≠ 0) : IsConvexBody (r • K) :=
  ⟨hK.convex.smul r, hK.isCompact.smul r, by
    simpa [← image_smul] using
      nonempty_interior_homeomorph_image (Homeomorph.smulOfNeZero r hr) hK.nonempty_interior⟩

/-- The Minkowski sum of a full-dimensional convex body with any nonempty compact convex set is a
full-dimensional convex body. -/
theorem IsConvexBody.add_of_convex_isCompact_nonempty [ContinuousAdd E] {K L : Set E}
    (hK : IsConvexBody K) (hLc : Convex ℝ L) (hLcp : IsCompact L) (hLne : L.Nonempty) :
    IsConvexBody (K + L) := by
  refine ⟨hK.convex.add hLc, hK.isCompact.add hLcp, ?_⟩
  obtain ⟨y, hy⟩ := hLne
  have hsub : y +ᵥ K ⊆ K + L := by rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hx, y, hy, add_comm x y⟩
  exact (hK.vadd y).nonempty_interior.mono (interior_mono hsub)

/-- The Minkowski sum of two full-dimensional convex bodies is a full-dimensional convex body. -/
theorem IsConvexBody.add [ContinuousAdd E] {K L : Set E}
    (hK : IsConvexBody K) (hL : IsConvexBody L) : IsConvexBody (K + L) :=
  hK.add_of_convex_isCompact_nonempty hL.convex hL.isCompact hL.nonempty

/-- For any real scalar `r`, `K - r • K` of a full-dimensional convex body is a full-dimensional
convex body. -/
theorem IsConvexBody.sub_smul [ContinuousAdd E] [ContinuousSMul ℝ E]
    {K : Set E} (hK : IsConvexBody K) (r : ℝ) : IsConvexBody (K - r • K) := by
  rw [sub_eq_add_neg, ← neg_smul_set]
  exact hK.add_of_convex_isCompact_nonempty (hK.convex.smul (-r)) (hK.isCompact.smul (-r))
    hK.nonempty.smul_set

/-- The difference body `K - K` of a full-dimensional convex body is a full-dimensional convex
body. -/
theorem IsConvexBody.differenceBody [ContinuousAdd E] [ContinuousSMul ℝ E]
    {K : Set E} (hK : IsConvexBody K) : IsConvexBody (K - K) := by simpa using hK.sub_smul 1

/-- Every full-dimensional convex body admits a translate containing `0` in its interior. -/
theorem IsConvexBody.exists_mem_interior_zero_mem [ContinuousAdd E] {K : Set E}
    (hK : IsConvexBody K) :
    ∃ p₀ ∈ interior K, 0 ∈ interior (-p₀ +ᵥ K) ∧ IsConvexBody (-p₀ +ᵥ K) := by
  obtain ⟨p₀, hp₀⟩ := hK.nonempty_interior
  refine ⟨p₀, hp₀, ?_, hK.vadd (-p₀)⟩
  have hmem : (0 : E) ∈ (Homeomorph.addLeft (-p₀)) '' interior K := ⟨p₀, hp₀, by simp⟩
  rw [Homeomorph.image_interior] at hmem; simpa [← image_vadd] using hmem

end Basic

section Normed

theorem IsConvexBody.isBounded {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    {K : Set E} (hK : IsConvexBody K) : Bornology.IsBounded K := hK.isCompact.isBounded

/-- An affine equivalence between finite-dimensional real normed spaces preserves full-dimensional
convex bodies. -/
theorem IsConvexBody.image_affineEquiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set E} (hK : IsConvexBody K) (e : E ≃ᵃ[ℝ] F) : IsConvexBody (e '' K) :=
  let h : E ≃ₜ F := e.toContinuousAffineEquiv.toHomeomorph
  ⟨hK.convex.affine_image e.toAffineMap, hK.isCompact.image h.continuous,
    nonempty_interior_homeomorph_image h hK.nonempty_interior⟩

/-- A closed ball of positive radius in a finite-dimensional real normed space is a
full-dimensional convex body. -/
theorem isConvexBody_closedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (x : E) {r : ℝ} (hr : 0 < r) :
    IsConvexBody (Metric.closedBall x r) :=
  ⟨convex_closedBall x r, isCompact_closedBall x r, ⟨x, mem_interior.mpr
    ⟨Metric.ball x r, Metric.ball_subset_closedBall, Metric.isOpen_ball, Metric.mem_ball_self hr⟩⟩⟩

/-- A singleton in a nontrivial real normed space has empty interior and is not a
full-dimensional convex body. -/
theorem not_isConvexBody_singleton {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] (x : E) : ¬ IsConvexBody ({x} : Set E) := by
  intro h
  obtain ⟨y, hy⟩ := h.nonempty_interior
  obtain rfl : y = x := by simpa using interior_subset hy
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have h1 : y + (ε / (2 * ‖v‖)) • v ∈ Metric.ball y ε := by
    rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg (by positivity)]
    linarith [show ε / (2 * ‖v‖) * ‖v‖ = ε / 2 by field_simp]
  have h2 : (ε / (2 * ‖v‖)) • v = 0 := by simpa using interior_subset (hball h1)
  exact (smul_eq_zero.mp h2).elim (div_pos hε (by positivity)).ne' hv

end Normed

/-! ### Measure lemmas and central symmetry -/

section Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A full-dimensional convex body has strictly positive Lebesgue measure. -/
theorem IsConvexBody.volume_pos {K : Set E} (hK : IsConvexBody K) : 0 < volume K :=
  lt_of_lt_of_le (isOpen_interior.measure_pos volume hK.nonempty_interior)
    (measure_mono interior_subset)

theorem IsConvexBody.volume_ne_zero {K : Set E} (hK : IsConvexBody K) : volume K ≠ 0 :=
  hK.volume_pos.ne'

theorem IsConvexBody.volume_ne_top {K : Set E} (hK : IsConvexBody K) : volume K ≠ ∞ :=
  hK.isCompact.measure_lt_top.ne

/-- A full-dimensional convex body has strictly positive real Lebesgue volume. -/
theorem IsConvexBody.volumeReal_pos {K : Set E} (hK : IsConvexBody K) : 0 < volume.real K :=
  ENNReal.toReal_pos hK.volume_ne_zero hK.volume_ne_top

/-- Scaling a set by a nonnegative factor `r` scales its real Lebesgue volume by
`r ^ finrank ℝ E`. -/
theorem volumeReal_smul_nonneg {r : ℝ} (hr : 0 ≤ r) (s : Set E) :
    volume.real (r • s) = r ^ Module.finrank ℝ E * volume.real s := by
  rw [measureReal_def, Measure.addHaar_smul_of_nonneg volume hr s, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr _), measureReal_def]

private theorem volume_neg_set (s : Set E) : volume (-s) = volume s := by
  rw [neg_eq_neg_one_smul_set, Measure.addHaar_smul, abs_pow, abs_neg, abs_one,
    one_pow, ENNReal.ofReal_one, one_mul]

/-- Real Lebesgue volume is invariant under negation. -/
theorem volumeReal_neg (s : Set E) : volume.real (-s) = volume.real s := by
  rw [measureReal_def, volume_neg_set, measureReal_def]

/-- For a centrally symmetric convex set `K` (`∃ c, c +ᵥ (-K) = K`), the real volume of its
difference body `K - K` equals `2 ^ finrank ℝ E * volume.real K`. -/
theorem volumeReal_sub_self_eq_two_pow_mul_of_centrally_symmetric {K : Set E}
    (hK : Convex ℝ K) (hsym : ∃ c : E, c +ᵥ (-K) = K) :
    volume.real (K - K) = 2 ^ Module.finrank ℝ E * volume.real K := by
  obtain ⟨c, hc⟩ := hsym
  have hneg : -K = (-c) +ᵥ K := by
    calc -K = (-c + c) +ᵥ (-K) := by rw [neg_add_cancel, zero_vadd]
      _ = (-c) +ᵥ (c +ᵥ (-K)) := (vadd_vadd _ _ _).symm
      _ = (-c) +ᵥ K := by rw [hc]
  rw [show K - K = (-c) +ᵥ ((2 : ℝ) • K) by
      rw [sub_eq_add_neg, hneg, add_comm, vadd_add_assoc, add_self_eq_two_smul hK],
    measureReal_def, measure_vadd, ← measureReal_def,
    volumeReal_smul_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

/-- For an origin-symmetric convex set (`-K = K`), `volume.real (K - K) = 2 ^ n * volume.real K`. -/
theorem volumeReal_sub_self_eq_two_pow_mul_of_neg_eq {K : Set E}
    (hK : Convex ℝ K) (hsym : -K = K) :
    volume.real (K - K) = 2 ^ Module.finrank ℝ E * volume.real K :=
  volumeReal_sub_self_eq_two_pow_mul_of_centrally_symmetric hK ⟨0, by simpa using hsym⟩

end Measure

/-! ### Symmetric unit cube `[-1, 1]^n` -/

section UnitCube

/-- The symmetric unit cube `[-1, 1]^n` in `EuclideanSpace ℝ (Fin n)`. -/
def symmUnitCube (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i, |x i| ≤ 1}

theorem symmUnitCube_def (n : ℕ) :
    symmUnitCube n = {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i| ≤ 1} := rfl

@[simp, grind =]
theorem mem_symmUnitCube_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ symmUnitCube n ↔ ∀ i, |x i| ≤ 1 := Iff.rfl

theorem zero_mem_symmUnitCube (n : ℕ) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ symmUnitCube n := fun _ ↦ by simp

theorem neg_symmUnitCube (n : ℕ) : -symmUnitCube n = symmUnitCube n := by
  ext x; simp [mem_symmUnitCube_iff]

/-- The closed Euclidean unit ball lies inside the symmetric unit cube `[-1, 1]^n`. -/
theorem closedBall_subset_symmUnitCube (n : ℕ) :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ symmUnitCube n := fun x hx i ↦
  (Real.norm_eq_abs (x i) ▸ PiLp.norm_apply_le x i).trans (by simpa using hx)

/-- The symmetric unit cube `[-1, 1]^n` lies inside the closed Euclidean ball of radius `√n`. -/
theorem symmUnitCube_subset_closedBall (n : ℕ) :
    symmUnitCube n ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt n) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  refine Real.le_sqrt_of_sq_le ?_
  rw [EuclideanSpace.norm_sq_eq]
  calc ∑ i : Fin n, ‖x i‖ ^ 2 ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
        rw [Real.norm_eq_abs, sq_le_one_iff_abs_le_one, abs_abs]; exact hx i
    _ = n := by simp

/-- The symmetric unit cube `[-1, 1]^n` is a full-dimensional convex body for every `n`. -/
theorem isConvexBody_symmUnitCube (n : ℕ) : IsConvexBody (symmUnitCube n) := by
  refine ⟨fun x hx y hy a b ha hb hab i ↦ ?_, ?_, ⟨0, mem_interior.mpr ⟨Metric.ball 0 1,
    Metric.ball_subset_closedBall.trans (closedBall_subset_symmUnitCube n),
    Metric.isOpen_ball, Metric.mem_ball_self zero_lt_one⟩⟩⟩
  · calc |(a • x + b • y) i| = |a * x i + b * y i| := rfl
      _ ≤ |a * x i| + |b * y i| := abs_add_le _ _
      _ = a * |x i| + b * |y i| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := by gcongr; exacts [hx i, hy i]
      _ = 1 := by linarith
  · have hclosed : IsClosed (symmUnitCube n) := by
      rw [show symmUnitCube n = ⋂ i : Fin n, {x : EuclideanSpace ℝ (Fin n) | |x i| ≤ 1} from
        by ext x; simp [symmUnitCube]]
      exact isClosed_iInter fun i ↦
        isClosed_le (continuous_abs.comp (EuclideanSpace.proj i).continuous) continuous_const
    exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt n)).of_isClosed_subset
      hclosed (symmUnitCube_subset_closedBall n)

/-- The Lebesgue measure of the symmetric unit cube `[-1, 1]^n` is `2 ^ n`. -/
theorem volume_symmUnitCube (n : ℕ) : volume (symmUnitCube n) = (2 : ℝ≥0∞) ^ n := by
  have hpre : symmUnitCube n = (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm ⁻¹'
      Set.univ.pi (fun _ : Fin n ↦ Set.Icc (-1 : ℝ) 1) := by
    ext x; simp only [mem_symmUnitCube_iff, mem_preimage, mem_univ_pi, abs_le]; rfl
  rw [hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet, volume_pi, Measure.pi_pi]
  simp only [Real.volume_Icc, sub_neg_eq_add, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  norm_num

/-- The real Lebesgue volume of the symmetric unit cube `[-1, 1]^n` is `2 ^ n`. -/
theorem volumeReal_symmUnitCube (n : ℕ) : volume.real (symmUnitCube n) = (2 : ℝ) ^ n := by
  rw [measureReal_def, volume_symmUnitCube, ENNReal.toReal_pow]; norm_num

/-- In nontrivial Euclidean space (`[NeZero n]`), `{0}` is not a full-dimensional convex body. -/
theorem not_isConvexBody_singleton_zero_euclideanSpace (n : ℕ) [NeZero n] :
    ¬ IsConvexBody ({(0 : EuclideanSpace ℝ (Fin n))} : Set (EuclideanSpace ℝ (Fin n))) :=
  not_isConvexBody_singleton (0 : EuclideanSpace ℝ (Fin n))

end UnitCube

/-! ### Difference-join and asymmetric difference-body inequality -/

section DifferenceJoin

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The difference-join of a set `K ⊆ E`: the convex hull of `(K × {0}) ∪ ((-K) × {1})` in
`E × ℝ`. Its horizontal slice at height `ν ∈ [0, 1]` is `(1 - ν) • K - ν • K`. -/
def differenceJoin (K : Set E) : Set (E × ℝ) :=
  convexHull ℝ ((K ×ˢ {(0 : ℝ)}) ∪ ((-K) ×ˢ {(1 : ℝ)}))

theorem differenceJoin_def (K : Set E) :
    differenceJoin K = convexHull ℝ ((K ×ˢ {(0 : ℝ)}) ∪ ((-K) ×ˢ {(1 : ℝ)})) := rfl

theorem convex_differenceJoin (K : Set E) : Convex ℝ (differenceJoin K) :=
  convex_convexHull ℝ _

/-- Membership characterization of `differenceJoin K` when `K` is convex. -/
theorem mem_differenceJoin_iff {K : Set E} (hK : Convex ℝ K) {x : E} {ν : ℝ} :
    (x, ν) ∈ differenceJoin K ↔ ν ∈ Set.Icc (0 : ℝ) 1 ∧ x ∈ (1 - ν) • K - ν • K := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp [differenceJoin]
  have h1 : Convex ℝ (K ×ˢ {(0 : ℝ)}) := hK.prod (convex_singleton 0)
  have h2 : Convex ℝ ((-K) ×ˢ {(1 : ℝ)}) := hK.neg.prod (convex_singleton 1)
  rw [differenceJoin, h1.convexHull_union h2 (hKne.prod (singleton_nonempty 0))
    (hKne.neg.prod (singleton_nonempty 1)), mem_convexJoin]
  constructor
  · rintro ⟨p, ⟨hp1, hp2⟩, q, ⟨hq1, hq2⟩, a, b, ha, hb, hab, hcomb⟩
    simp only [mem_singleton_iff] at hp2 hq2
    obtain rfl : b = ν := by simpa [hp2, hq2] using congr_arg Prod.snd hcomb
    have hx : (1 - b) • p.1 + b • q.1 = x := by
      rw [show 1 - b = a by linarith]; exact congr_arg Prod.fst hcomb
    refine ⟨⟨hb, by linarith⟩, (1 - b) • p.1, smul_mem_smul_set hp1, b • (-q.1),
      smul_mem_smul_set (by simpa using hq1), ?_⟩
    dsimp only; rw [smul_neg, sub_neg_eq_add, hx]
  · rintro ⟨⟨hν0, hν1⟩, _, ⟨u', hu', rfl⟩, _, ⟨v', hv', rfl⟩, rfl⟩
    refine ⟨(u', 0), ⟨hu', rfl⟩, (-v', 1), ⟨neg_mem_neg.mpr hv', rfl⟩,
      1 - ν, ν, sub_nonneg.mpr hν1, hν0, sub_add_cancel 1 ν, ?_⟩
    ext <;> simp [sub_eq_add_neg]

/-- Exact horizontal slice of `differenceJoin K` at height `ν ∈ [0, 1]`. -/
theorem differenceJoin_inter_snd_eq {K : Set E} (hK : Convex ℝ K)
    {ν : ℝ} (hν : ν ∈ Set.Icc (0 : ℝ) 1) :
    differenceJoin K ∩ (Set.univ ×ˢ {ν}) = ((1 - ν) • K - ν • K) ×ˢ {ν} := by
  ext ⟨x, t⟩
  constructor
  · rintro ⟨hmem, -, ht⟩
    obtain rfl : t = ν := by simpa using ht
    exact ⟨((mem_differenceJoin_iff hK).mp hmem).2, rfl⟩
  · rintro ⟨hx, ht⟩
    obtain rfl : t = ν := by simpa using ht
    exact ⟨(mem_differenceJoin_iff hK).mpr ⟨hν, hx⟩, trivial, rfl⟩

/-- Exact horizontal slice of `differenceJoin K` at height `1 - ν` for `ν ∈ [0, 1]`. -/
theorem differenceJoin_inter_snd_one_sub_eq {K : Set E} (hK : Convex ℝ K)
    {ν : ℝ} (hν : ν ∈ Set.Icc (0 : ℝ) 1) :
    differenceJoin K ∩ (Set.univ ×ˢ {1 - ν}) = (ν • K - (1 - ν) • K) ×ˢ {1 - ν} := by
  simpa [sub_sub_cancel] using differenceJoin_inter_snd_eq hK
    ⟨sub_nonneg.mpr hν.2, by linarith [hν.1]⟩

end DifferenceJoin

section AsymmetricInequality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Reflection symmetry of slice volumes: `volume.real ((1 - ν) • K - ν • K)` equals
`volume.real (ν • K - (1 - ν) • K)`. -/
theorem volumeReal_smul_sub_one_sub_smul_symm (K : Set E) (ν : ℝ) :
    volume.real ((1 - ν) • K - ν • K) = volume.real (ν • K - (1 - ν) • K) := by
  rw [← volumeReal_neg]; congr 1; ext x; simp only [mem_neg, mem_sub, mem_smul_set]
  exact ⟨fun ⟨_, ⟨a, ha, h1⟩, _, ⟨b, hb, h2⟩, h3⟩ ↦
      ⟨ν • b, ⟨b, hb, rfl⟩, (1 - ν) • a, ⟨a, ha, rfl⟩,
        by rw [← h1, ← h2] at h3; simpa [neg_sub] using congr_arg Neg.neg h3⟩,
    fun ⟨_, ⟨b, hb, h1⟩, _, ⟨a, ha, h2⟩, h3⟩ ↦
      ⟨(1 - ν) • a, ⟨a, ha, rfl⟩, ν • b, ⟨b, hb, rfl⟩, by rw [← h3, ← h1, ← h2]; abel⟩⟩

/-- For a compact convex set `K` in a finite-dimensional real inner product space, the slice volume
`ν ↦ volume.real (ν • K - (1 - ν) • K)` on `[0, 1]` is maximized at `ν = 1 / 2`, where it attains
`volume.real (K - K) / 2 ^ finrank ℝ E`. -/
theorem volumeReal_smul_sub_one_sub_smul_le_half {K : Set E} (hK : Convex ℝ K)
    (hKc : IsCompact K) {ν : ℝ} (hν : ν ∈ Set.Icc (0 : ℝ) 1) :
    volume.real (ν • K - (1 - ν) • K) ≤
      volume.real (K - K) / 2 ^ Module.finrank ℝ E := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp
  set n := Module.finrank ℝ E
  have hhalf_eq : volume.real ((1 / 2 : ℝ) • K - (1 / 2 : ℝ) • K) =
      volume.real (K - K) / 2 ^ n := by
    rw [half_smul_sub_half_smul, volumeReal_smul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      one_div, inv_pow, div_eq_inv_mul]
  rcases eq_or_ne n 0 with hn | hn
  · have : Subsingleton E := Module.finrank_zero_iff.mp hn
    rw [Subsingleton.eq_univ_of_nonempty (hKne.smul_set.sub hKne.smul_set),
      Subsingleton.eq_univ_of_nonempty (hKne.sub hKne), hn, pow_zero, div_one]
  let S : Set (ℝ × E) := (LinearEquiv.prodComm ℝ ℝ E) ⁻¹' differenceJoin K
  have hfib (t : ℝ) :
      Prod.mk t ⁻¹' S = if t ∈ Set.Icc (0 : ℝ) 1 then (1 - t) • K - t • K else ∅ := by
    ext x; by_cases ht : t ∈ Set.Icc (0 : ℝ) 1 <;> simp only [ht, ↓reduceIte]
    · exact (mem_differenceJoin_iff hK).trans ⟨And.right, fun hx ↦ ⟨ht, hx⟩⟩
    · change (x, t) ∈ differenceJoin K ↔ x ∈ (∅ : Set E)
      rw [mem_differenceJoin_iff hK]; simp [ht]
  have hfin (t : ℝ) : volume (Prod.mk t ⁻¹' S) ≠ ∞ := by
    rw [hfib t]; split_ifs
    · rw [sub_eq_add_neg]; exact ((hKc.smul (1 - t)).add (hKc.smul t).neg).measure_lt_top.ne
    · simp
  have hproj : Prod.fst '' S = Set.Icc (0 : ℝ) 1 := by
    ext t; exact ⟨fun ⟨_, hx, h⟩ ↦ h ▸ ((mem_differenceJoin_iff hK).mp hx).1, fun ht ↦
      let ⟨k, hk⟩ := hKne
      ⟨(t, (1 - t) • k - t • k), (mem_differenceJoin_iff hK).mpr
        ⟨ht, sub_mem_sub (smul_mem_smul_set hk) (smul_mem_smul_set hk)⟩, rfl⟩⟩
  have hS_conv : Convex ℝ S :=
    (convex_differenceJoin K).linear_preimage (LinearEquiv.prodComm ℝ ℝ E).toLinearMap
  have hconc := hS_conv.concaveOn_volume_real_preimage_prodMk_rpow hfin
  rw [hproj] at hconc
  have hν' : 1 - ν ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hν.2, by linarith [hν.1]⟩
  have hineq := hconc.2 hν hν' (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [show (1 / 2 : ℝ) • ν + (1 / 2 : ℝ) • (1 - ν) = 1 / 2 by ring] at hineq
  have hhalf_mem : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  simp only [hfib ν, hfib (1 - ν), hfib (1 / 2), hν, hν', hhalf_mem, ↓reduceIte,
    sub_sub_cancel, smul_eq_mul] at hineq
  rw [volumeReal_smul_sub_one_sub_smul_symm K ν] at hineq
  have hpow := pow_le_pow_left₀ (by positivity)
    (by linarith : volume.real (ν • K - (1 - ν) • K) ^ (n : ℝ)⁻¹ ≤
      volume.real ((1 - 1 / 2 : ℝ) • K - (1 / 2 : ℝ) • K) ^ (n : ℝ)⁻¹) n
  rwa [Real.rpow_inv_natCast_pow measureReal_nonneg hn,
    Real.rpow_inv_natCast_pow measureReal_nonneg hn,
    show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, hhalf_eq] at hpow

/-- The maximum of `ν ↦ volume.real (ν • K - (1 - ν) • K)` over `ν ∈ [0, 1]` is attained at
`ν = 1 / 2` and equals `volume.real (K - K) / 2 ^ finrank ℝ E`. -/
theorem isGreatest_volumeReal_smul_sub_one_sub_smul_half {K : Set E} (hK : Convex ℝ K)
    (hKc : IsCompact K) :
    IsGreatest ((fun ν : ℝ ↦ volume.real (ν • K - (1 - ν) • K)) '' Set.Icc (0 : ℝ) 1)
      (volume.real (K - K) / 2 ^ Module.finrank ℝ E) := by
  refine ⟨⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩, fun _ ⟨ν, hν, h⟩ ↦
    h ▸ volumeReal_smul_sub_one_sub_smul_le_half hK hKc hν⟩
  dsimp only
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, half_smul_sub_half_smul,
    volumeReal_smul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), one_div, inv_pow, div_eq_inv_mul]

/-- The supremum of `ν ↦ volume.real (ν • K - (1 - ν) • K)` over `ν ∈ [0, 1]` equals
`volume.real (K - K) / 2 ^ finrank ℝ E`. -/
theorem sSup_volumeReal_smul_sub_one_sub_smul_eq_half {K : Set E} (hK : Convex ℝ K)
    (hKc : IsCompact K) :
    sSup ((fun ν : ℝ ↦ volume.real (ν • K - (1 - ν) • K)) '' Set.Icc (0 : ℝ) 1) =
      volume.real (K - K) / 2 ^ Module.finrank ℝ E :=
  (isGreatest_volumeReal_smul_sub_one_sub_smul_half hK hKc).csSup_eq

/-- **Asymmetric difference-body inequality** (Rogers–Shephard 1958): for any compact convex set `K`
in a finite-dimensional real inner product space and any `0 ≤ lam`,
`volume.real (K - lam • K) ≤ (1 + lam) ^ n * (volume.real (K - K) / 2 ^ n)`. -/
theorem volumeReal_sub_smul_le {K : Set E} (hK : Convex ℝ K) (hKc : IsCompact K)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    volume.real (K - lam • K) ≤
      (1 + lam) ^ Module.finrank ℝ E * (volume.real (K - K) / 2 ^ Module.finrank ℝ E) := by
  have hpos : 0 < 1 + lam := by linarith
  let ν : ℝ := (1 + lam)⁻¹
  have h1ν : 1 - ν = lam / (1 + lam) := by dsimp [ν]; field_simp [hpos.ne']; ring
  have hident (a b : E) : (1 + lam) • (ν • a - (1 - ν) • b) = a - lam • b := by
    rw [smul_sub, smul_smul, smul_smul, h1ν, mul_inv_cancel₀ hpos.ne',
      mul_div_cancel₀ lam hpos.ne', one_smul]
  have hscale : K - lam • K = (1 + lam) • (ν • K - (1 - ν) • K) := by
    ext x; simp only [mem_sub, mem_smul_set]
    exact ⟨fun ⟨a, ha, _, ⟨b, hb, h1⟩, h2⟩ ↦
        ⟨ν • a - (1 - ν) • b, ⟨ν • a, ⟨a, ha, rfl⟩, (1 - ν) • b, ⟨b, hb, rfl⟩, rfl⟩,
          by rw [hident, h1, h2]⟩,
      fun ⟨_, ⟨_, ⟨a, ha, h1⟩, _, ⟨b, hb, h2⟩, h3⟩, h4⟩ ↦
        ⟨a, ha, lam • b, ⟨b, hb, rfl⟩, by rw [← h4, ← h3, ← h1, ← h2, hident]⟩⟩
  rw [hscale, volumeReal_smul_nonneg hpos.le]
  exact mul_le_mul_of_nonneg_left (volumeReal_smul_sub_one_sub_smul_le_half hK hKc
    ⟨inv_nonneg.mpr hpos.le, inv_le_one_of_one_le₀ (by linarith)⟩) (pow_nonneg hpos.le _)

end AsymmetricInequality

/-! ### Brunn–Minkowski lower bound -/

section BrunnMinkowskiLower

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Brunn–Minkowski lower bound** for the difference body: for any null-measurable set `K` whose
difference body `K - K` has finite volume,
`2 ^ finrank ℝ E * volume.real K ≤ volume.real (K - K)`. -/
theorem two_pow_mul_volumeReal_le_sub_self {K : Set E}
    (hK : NullMeasurableSet K volume) (hfin : volume (K - K) ≠ ∞) :
    2 ^ Module.finrank ℝ E * volume.real K ≤ volume.real (K - K) := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp
  set n := Module.finrank ℝ E
  rcases eq_or_ne n 0 with hn | hn
  · have : Subsingleton E := Module.finrank_zero_iff.mp hn
    rw [Subsingleton.eq_univ_of_nonempty (hKne.sub hKne), Subsingleton.eq_univ_of_nonempty hKne,
      hn, pow_zero, one_mul]
  have hKneg : NullMeasurableSet (-K) volume := by
    rw [neg_eq_neg_one_smul_set]; exact NullMeasurableSet.const_smul hK (-1)
  have hbm := TauCeti.volume_real_rpow_add_volume_real_rpow_le hn hKne hKne.neg hKneg
    (by rwa [← sub_eq_add_neg])
  rw [← sub_eq_add_neg, volumeReal_neg] at hbm
  have hpow := pow_le_pow_left₀ (by positivity)
    (by linarith : 2 * volume.real K ^ (n : ℝ)⁻¹ ≤ volume.real (K - K) ^ (n : ℝ)⁻¹) n
  rwa [mul_pow, Real.rpow_inv_natCast_pow measureReal_nonneg hn,
    Real.rpow_inv_natCast_pow measureReal_nonneg hn] at hpow

end BrunnMinkowskiLower

/-! ### Beta integral, Wallis bound, and the Rogers–Shephard inequality -/

section BetaAndWallis

open scoped Nat

private theorem centralBinom_mul_factorial_sq (n : ℕ) :
    (Nat.choose (2 * n) n : ℝ) * (n ! : ℝ) * (n ! : ℝ) = ((2 * n)! : ℝ) := by
  have hnat := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
  rw [show 2 * n - n = n by omega] at hnat; exact_mod_cast hnat

private theorem integral_pow_mul_one_sub_pow (a b : ℕ) :
    ∫ t in (0 : ℝ)..1, t ^ a * (1 - t) ^ b =
      ((a ! : ℝ) * (b ! : ℝ)) / ((a + b + 1)! : ℝ) := by
  induction b generalizing a with
  | zero =>
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, add_zero]
    rw [integral_pow, show ((a + 1)! : ℝ) = (a + 1 : ℝ) * (a ! : ℝ) by
      rw [Nat.factorial_succ]; push_cast; ring]
    have ha : (a ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
    have ha1 : (a + 1 : ℝ) ≠ 0 := by positivity
    simp only [one_pow, zero_pow (Nat.succ_ne_zero a), sub_zero]; field_simp [ha, ha1]
  | succ b ih =>
    have hu : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ ↦ (1 - x) ^ (b + 1))
        (-((b + 1 : ℝ) * (1 - t) ^ b)) t := fun t _ ↦
      (show ((b + 1 : ℕ) : ℝ) * (1 - t) ^ (b + 1 - 1) * (-1) = -((b + 1 : ℝ) * (1 - t) ^ b) by
        simp only [Nat.add_sub_cancel]; push_cast; ring) ▸
        ((hasDerivAt_id' t).const_sub (1 : ℝ)).pow (b + 1)
    have hv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ ↦ x ^ (a + 1) / (a + 1 : ℝ)) (t ^ a) t := fun t _ ↦ by
      have ha1 : (a + 1 : ℝ) ≠ 0 := by positivity
      exact (show ((a + 1 : ℕ) : ℝ) * t ^ a / (a + 1 : ℝ) = t ^ a by
        push_cast; field_simp [ha1]) ▸ (hasDerivAt_pow (a + 1) t).div_const (a + 1 : ℝ)
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
    rw [show (∫ t in (0 : ℝ)..1, t ^ a * (1 - t) ^ (b + 1)) =
        ∫ t in (0 : ℝ)..1, (1 - t) ^ (b + 1) * t ^ a from
        intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _, hibp,
      show (1 - (1 : ℝ)) ^ (b + 1) * ((1 : ℝ) ^ (a + 1) / (a + 1 : ℝ)) -
        (1 - (0 : ℝ)) ^ (b + 1) * ((0 : ℝ) ^ (a + 1) / (a + 1 : ℝ)) = 0 by
        simp [zero_pow (Nat.succ_ne_zero a)], zero_sub,
      show -(∫ t in (0 : ℝ)..1, -((b + 1 : ℝ) * (1 - t) ^ b) * (t ^ (a + 1) / (a + 1 : ℝ))) =
          ((b + 1 : ℝ) / (a + 1 : ℝ)) * ∫ t in (0 : ℝ)..1, t ^ (a + 1) * (1 - t) ^ b by
        rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun _ _ ↦ by ring,
      ih (a + 1), show a + 1 + b + 1 = a + (b + 1) + 1 by omega,
      show ((a + 1)! : ℝ) = (a + 1 : ℝ) * (a ! : ℝ) by rw [Nat.factorial_succ]; push_cast; ring,
      show ((b + 1)! : ℝ) = (b + 1 : ℝ) * (b ! : ℝ) by rw [Nat.factorial_succ]; push_cast; ring]
    have ha1 : (a + 1 : ℝ) ≠ 0 := by positivity
    have hden : (((a + (b + 1) + 1)! : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [ha1, hden]

/-- Exact Beta integral appearing in the Rogers–Shephard inequality:
`∫ u in (0 : ℝ)..1, (1 - u ^ (n : ℝ)⁻¹) ^ n = (Nat.choose (2 * n) n : ℝ)⁻¹`. -/
theorem integral_one_sub_rpow_inv_pow (n : ℕ) :
    ∫ u in (0 : ℝ)..1, (1 - u ^ (n : ℝ)⁻¹) ^ n = ((Nat.choose (2 * n) n : ℝ))⁻¹ := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hpos : (0 : ℝ) < (n : ℝ)⁻¹ := by positivity
  have hg : Continuous (fun u : ℝ ↦ (1 - u ^ (n : ℝ)⁻¹) ^ n) :=
    (continuous_const.sub (continuous_id.rpow_const fun _ ↦ Or.inr hpos.le)).pow n
  have hsub := intervalIntegral.integral_comp_mul_deriv
    (fun t _ ↦ by simpa using hasDerivAt_pow n t)
    (by fun_prop : ContinuousOn (fun t : ℝ ↦ (n : ℝ) * t ^ (n - 1)) (Set.uIcc 0 1)) hg
  simp only [zero_pow hn, one_pow, Function.comp_apply] at hsub
  rw [← hsub, show ∫ t in (0 : ℝ)..1, (1 - (t ^ n) ^ (n : ℝ)⁻¹) ^ n * ((n : ℝ) * t ^ (n - 1)) =
      (n : ℝ) * ∫ t in (0 : ℝ)..1, t ^ (n - 1) * (1 - t) ^ n by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le (zero_le_one' ℝ)] at ht; rw [Real.pow_rpow_inv_natCast ht.1 hn]; ring,
    integral_pow_mul_one_sub_pow (n - 1) n, show n - 1 + n + 1 = 2 * n by omega]
  have hfac_n : (n : ℝ) * ((n - 1)! : ℝ) = (n ! : ℝ) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [Nat.succ_sub_one, Nat.factorial_succ]; push_cast; ring
  have h2nfac : ((2 * n)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * n))
  have hch_ne : (Nat.choose (2 * n) n : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  rw [← mul_div_assoc, ← mul_assoc, hfac_n, div_eq_iff h2nfac]
  field_simp [hch_ne]; linarith [centralBinom_mul_factorial_sq n]

/-- Wallis/Stirling upper bound for the central binomial coefficient: for every positive integer
`n`, `(Nat.choose (2 * n) n : ℝ) ≤ 4 ^ n / Real.sqrt (Real.pi * n)`. -/
theorem choose_two_mul_le_four_pow_div_sqrt_pi_mul {n : ℕ} (hn : n ≠ 0) :
    (Nat.choose (2 * n) n : ℝ) ≤ 4 ^ n / Real.sqrt (Real.pi * n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hsqrt_pos : 0 < Real.sqrt (Real.pi * n) := Real.sqrt_pos.mpr (mul_pos Real.pi_pos hn_pos)
  rw [le_div_iff₀ hsqrt_pos]
  set c : ℝ := (Nat.choose (2 * n) n : ℝ)
  have hc_pos : 0 < c := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hW : Real.Wallis.W n = (4 ^ n : ℝ) ^ 2 / (c ^ 2 * (2 * n + 1)) := by
    rw [Real.Wallis.W_eq_factorial_ratio n, show (2 : ℝ) ^ (4 * n) = (4 ^ n : ℝ) ^ 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul]; congr 1; ring,
      div_eq_div_iff (by positivity) (by positivity), ← centralBinom_mul_factorial_sq n]; ring
  have hmul : ((2 : ℝ) * n + 1) / (2 * n + 2) * (Real.pi / 2) * (c ^ 2 * (2 * n + 1)) ≤
      (4 ^ n : ℝ) ^ 2 := (le_div_iff₀ (by positivity)).mp (hW ▸ Real.Wallis.le_W n)
  have h4n1 : (0 : ℝ) < 4 * (n + 1) := by positivity
  rw [show ((2 : ℝ) * n + 1) / (2 * n + 2) * (Real.pi / 2) * (c ^ 2 * (2 * n + 1)) =
      c ^ 2 * Real.pi * (2 * n + 1) ^ 2 / (4 * (n + 1)) by
    rw [show (2 : ℝ) * n + 2 = 2 * (n + 1) by ring]; field_simp; ring, div_le_iff₀ h4n1] at hmul
  have h1 : c ^ 2 * Real.pi * (4 * n * (n + 1)) ≤ c ^ 2 * Real.pi * (2 * n + 1) ^ 2 := by
    have : (4 : ℝ) * n * (n + 1) ≤ (2 * n + 1) ^ 2 := by nlinarith
    gcongr
  have hsq : (c * Real.sqrt (Real.pi * n)) ^ 2 ≤ (4 ^ n : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; exact le_of_mul_le_mul_right (by linarith) h4n1
  nlinarith [mul_nonneg hc_pos.le hsqrt_pos.le, pow_nonneg (show (0 : ℝ) ≤ 4 by norm_num) n]

end BetaAndWallis

section RogersShephard

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private def overlapRegion {F : Type*} [AddCommGroup F] (K : Set F) : Set (F × F) :=
  {p | p.2 ∈ K ∧ p.2 - p.1 ∈ K}

private theorem overlapRegion_fiber {F : Type*} [AddCommGroup F] (K : Set F) (x : F) :
    Prod.mk x ⁻¹' overlapRegion K = K ∩ (x +ᵥ K) := by
  ext y; exact ⟨fun ⟨hy, hyx⟩ ↦ ⟨hy, y - x, hyx, add_sub_cancel x y⟩,
    fun ⟨hy, k, hk, h⟩ ↦ ⟨hy, by rw [← h]; simpa using hk⟩⟩

private theorem overlapRegion_proj {F : Type*} [AddCommGroup F] (K : Set F) :
    Prod.fst '' overlapRegion K = K - K := by
  ext w; exact ⟨fun ⟨⟨w', y⟩, ⟨hy, hyw⟩, h⟩ ↦ by
      subst h; exact ⟨y, hy, y - w', hyw, sub_sub_cancel y w'⟩,
    fun ⟨y, hy, z, hz, h⟩ ↦ ⟨(w, y), ⟨hy, by rw [← h]; simpa using hz⟩, rfl⟩⟩

/-- Fubini identity for overlap volumes: for a closed set `K`, the integral over `E` (supported on
`K - K`) of `volume (K ∩ (x +ᵥ K))` equals `volume K * volume K`. -/
theorem lintegral_volume_inter_vadd_eq_mul {K : Set E} (hKc : IsClosed K) :
    ∫⁻ x : E, volume (K ∩ (x +ᵥ K)) = volume K * volume K := by
  have hC_meas : MeasurableSet (overlapRegion K) :=
    ((hKc.preimage continuous_snd).inter
      (hKc.preimage (continuous_snd.sub continuous_fst))).measurableSet
  have hleft : (volume.prod volume) (overlapRegion K) = ∫⁻ x : E, volume (K ∩ (x +ᵥ K)) := by
    rw [Measure.prod_apply hC_meas]
    exact lintegral_congr fun x ↦ congr_arg volume (overlapRegion_fiber K x)
  rw [← hleft, Measure.prod_apply_symm hC_meas]
  have heq : (fun y : E ↦ volume ((fun x ↦ (x, y)) ⁻¹' overlapRegion K)) =
      K.indicator (fun _ ↦ volume K) := by
    ext y; by_cases hy : y ∈ K
    · simp only [indicator_of_mem hy]
      have hset : (fun x ↦ (x, y)) ⁻¹' overlapRegion K = y +ᵥ (-K) := by
        ext x; simp only [overlapRegion, mem_preimage, mem_ofPred_eq, hy, true_and, mem_vadd_set,
          mem_neg, vadd_eq_add]
        exact ⟨fun h ↦ ⟨x - y, by simpa [neg_sub] using h, by abel⟩,
          fun ⟨z, hz, h⟩ ↦ by rw [← h, show y - (y + z) = -z by abel]; exact hz⟩
      rw [hset, measure_vadd, volume_neg_set]
    · simp only [indicator_of_notMem hy]
      have : (fun x ↦ (x, y)) ⁻¹' overlapRegion K = ∅ := by ext x; simp [overlapRegion, hy]
      simp [this]
  rw [heq, lintegral_indicator_const hKc.measurableSet]

private theorem volume_sub_self_eq_zero_of_interior_empty {K : Set E} (hK : Convex ℝ K)
    (hempty : ¬ (interior K).Nonempty) : volume (K - K) = 0 := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp
  have hspan_ne : affineSpan ℝ K ≠ ⊤ := fun htop ↦
    hempty (hK.interior_nonempty_iff_affineSpan_eq_top.mpr htop)
  have hdir_ne : (vectorSpan ℝ K : Submodule ℝ E) ≠ ⊤ := fun htop ↦
    hspan_ne ((AffineSubspace.direction_eq_top_iff_of_nonempty
      (hKne.mono (subset_affineSpan ℝ K))).mp (by rwa [direction_affineSpan]))
  exact measure_mono_null (fun _ ⟨_, ha, _, hb, h⟩ ↦ h ▸ vsub_mem_vectorSpan ℝ ha hb)
    (Measure.addHaar_submodule volume (vectorSpan ℝ K) hdir_ne)

private theorem overlap_volumeReal_ge_of_mem_smul {K : Set E} (hK : IsConvexBody K)
    (hn : Module.finrank ℝ E ≠ 0) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) {x : E}
    (hx : x ∈ (1 - u ^ (Module.finrank ℝ E : ℝ)⁻¹) • (K - K)) :
    u * volume.real K ≤ volume.real (K ∩ (x +ᵥ K)) := by
  set n := Module.finrank ℝ E
  have hC_conv : Convex ℝ (overlapRegion K) := by
    rw [show overlapRegion K = (LinearMap.snd ℝ E E ⁻¹' K) ∩
      ((LinearMap.snd ℝ E E - LinearMap.fst ℝ E E) ⁻¹' K) from by ext p; simp [overlapRegion]]
    exact (hK.convex.linear_preimage _).inter (hK.convex.linear_preimage _)
  have hconc := hC_conv.concaveOn_volume_real_preimage_prodMk_rpow fun w ↦ by
    rw [overlapRegion_fiber]
    exact ne_top_of_le_ne_top hK.volume_ne_top (measure_mono inter_subset_left)
  rw [overlapRegion_proj] at hconc
  obtain ⟨k, hk⟩ := hK.nonempty; obtain ⟨z, hz, rfl⟩ := hx
  set t : ℝ := u ^ (n : ℝ)⁻¹
  have ht0 : 0 ≤ t := Real.rpow_nonneg hu.1 _
  have ht1 : t ≤ 1 := Real.rpow_le_one hu.1 hu.2 (by positivity)
  have hcomb := hconc.2 ⟨k, hk, k, hk, sub_self k⟩ hz ht0 (sub_nonneg.mpr ht1) (add_sub_cancel _ _)
  dsimp only at hcomb
  rw [show t • (0 : E) + (1 - t) • z = (1 - t) • z by simp] at hcomb
  simp_rw [overlapRegion_fiber] at hcomb; rw [zero_vadd, inter_self] at hcomb
  have hgez : 0 ≤ (1 - t) * volume.real (K ∩ (z +ᵥ K)) ^ (n : ℝ)⁻¹ :=
    mul_nonneg (sub_nonneg.mpr ht1) (by positivity)
  have hpow := pow_le_pow_left₀ (by positivity)
    (by simp only [smul_eq_mul] at hcomb; linarith : t * volume.real K ^ (n : ℝ)⁻¹ ≤
      volume.real (K ∩ (((1 - t) • z) +ᵥ K)) ^ (n : ℝ)⁻¹) n
  rw [mul_pow, Real.rpow_inv_natCast_pow hu.1 hn,
    Real.rpow_inv_natCast_pow measureReal_nonneg hn,
    Real.rpow_inv_natCast_pow measureReal_nonneg hn] at hpow
  simpa only [t] using hpow

private theorem lintegral_one_sub_rpow_inv_pow_eq (n : ℕ) (hn : n ≠ 0) :
    ∫⁻ u in Set.Icc (0 : ℝ) 1, ENNReal.ofReal ((1 - u ^ (n : ℝ)⁻¹) ^ n) =
      ENNReal.ofReal ((Nat.choose (2 * n) n : ℝ)⁻¹) := by
  have hpos : (0 : ℝ) < (n : ℝ)⁻¹ := by positivity
  have hcont : Continuous (fun u : ℝ ↦ (1 - u ^ (n : ℝ)⁻¹) ^ n) :=
    (continuous_const.sub (continuous_id.rpow_const fun _ ↦ Or.inr hpos.le)).pow n
  have hnn : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (1 - u ^ (n : ℝ)⁻¹) ^ n := fun u hu ↦
    pow_nonneg (sub_nonneg.mpr (Real.rpow_le_one hu.1 hu.2 hpos.le)) n
  rw [← ofReal_integral_eq_lintegral_ofReal hcont.continuousOn.integrableOn_Icc
    ((ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ hnn)),
    ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
    ← intervalIntegral.integral_of_le (zero_le_one' ℝ), integral_one_sub_rpow_inv_pow n]

private theorem volume_sub_self_le_choose_mul_of_body {K : Set E} (hbody : IsConvexBody K)
    (hn : Module.finrank ℝ E ≠ 0) :
    volume (K - K) ≤
      ENNReal.ofReal (Nat.choose (2 * Module.finrank ℝ E) (Module.finrank ℝ E) : ℝ) *
        volume K := by
  set n := Module.finrank ℝ E
  have hKpos := hbody.volume_pos; have hKfin := hbody.volume_ne_top
  have hD_cpt : IsCompact (K - K) := by
    rw [sub_eq_add_neg]; exact hbody.isCompact.add hbody.isCompact.neg
  have hpos : (0 : ℝ) < (n : ℝ)⁻¹ := by positivity
  let scaleMap : ℝ × E → ℝ × E := fun p ↦ (p.1, (1 - p.1 ^ (n : ℝ)⁻¹) • p.2)
  have hcont : Continuous scaleMap := continuous_fst.prodMk
    ((continuous_const.sub (continuous_fst.rpow_const fun _ ↦ Or.inr hpos.le)).smul continuous_snd)
  let A : Set (ℝ × E) := scaleMap '' (Set.Icc (0 : ℝ) 1 ×ˢ (K - K))
  have hA_meas : MeasurableSet A := ((isCompact_Icc.prod hD_cpt).image hcont).isClosed.measurableSet
  have hA_left : (volume.prod volume) A =
      (∫⁻ u in Set.Icc (0 : ℝ) 1, ENNReal.ofReal ((1 - u ^ (n : ℝ)⁻¹) ^ n)) * volume (K - K) := by
    rw [Measure.prod_apply hA_meas]
    have hslice (u : ℝ) : volume (Prod.mk u ⁻¹' A) = (Set.Icc (0 : ℝ) 1).indicator
        (fun t ↦ ENNReal.ofReal ((1 - t ^ (n : ℝ)⁻¹) ^ n) * volume (K - K)) u := by
      by_cases hu : u ∈ Set.Icc (0 : ℝ) 1
      · simp only [indicator_of_mem hu]
        have hset : Prod.mk u ⁻¹' A = (1 - u ^ (n : ℝ)⁻¹) • (K - K) := by
          ext x; exact ⟨fun ⟨⟨u', z⟩, ⟨_, hz⟩, h⟩ ↦ by
              obtain rfl : u' = u := congr_arg Prod.fst h; exact ⟨z, hz, congr_arg Prod.snd h⟩,
            fun ⟨z, hz, h⟩ ↦ ⟨(u, z), ⟨hu, hz⟩, Prod.ext rfl h⟩⟩
        rw [hset, Measure.addHaar_smul_of_nonneg volume
          (sub_nonneg.mpr (Real.rpow_le_one hu.1 hu.2 hpos.le))]
      · simp only [indicator_of_notMem hu]
        have hset : Prod.mk u ⁻¹' A = ∅ := by
          ext x; simp only [mem_preimage, mem_empty_iff_false, iff_false]
          rintro ⟨⟨u', _⟩, ⟨hu', -⟩, h⟩; obtain rfl : u' = u := congr_arg Prod.fst h; exact hu hu'
        simp [hset]
    simp_rw [hslice]
    rw [lintegral_indicator measurableSet_Icc, lintegral_mul_const' _ _ hD_cpt.measure_lt_top.ne]
  have hA_right : (volume.prod volume) A ≤ volume K := by
    rw [Measure.prod_apply_symm hA_meas]
    calc ∫⁻ x : E, volume ((fun u : ℝ ↦ (u, x)) ⁻¹' A)
        ≤ ∫⁻ x : E, volume (K ∩ (x +ᵥ K)) * (volume K)⁻¹ := lintegral_mono fun x ↦ by
          have hsub : (fun u : ℝ ↦ (u, x)) ⁻¹' A ⊆
              Set.Icc 0 (volume.real (K ∩ (x +ᵥ K)) / volume.real K) := fun u ⟨⟨u', z⟩,
              ⟨hu', hz⟩, h⟩ ↦ by
            obtain rfl : u' = u := congr_arg Prod.fst h
            exact ⟨hu'.1, (le_div_iff₀ hbody.volumeReal_pos).mpr
              (overlap_volumeReal_ge_of_mem_smul hbody hn hu' ⟨z, hz, congr_arg Prod.snd h⟩)⟩
          calc volume ((fun u : ℝ ↦ (u, x)) ⁻¹' A)
              ≤ volume (Set.Icc (0 : ℝ) (volume.real (K ∩ (x +ᵥ K)) / volume.real K)) :=
                measure_mono hsub
            _ = ENNReal.ofReal (volume.real (K ∩ (x +ᵥ K)) / volume.real K) := by
                rw [Real.volume_Icc, sub_zero]
            _ = volume (K ∩ (x +ᵥ K)) * (volume K)⁻¹ := by
                have hne : volume (K ∩ (x +ᵥ K)) ≠ ∞ :=
                  ne_top_of_le_ne_top hKfin (measure_mono inter_subset_left)
                rw [div_eq_mul_inv, ENNReal.ofReal_mul measureReal_nonneg, measureReal_def,
                  measureReal_def, ENNReal.ofReal_toReal hne,
                  ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hKpos.ne' hKfin),
                  ENNReal.ofReal_toReal hKfin]
      _ = (∫⁻ x : E, volume (K ∩ (x +ᵥ K))) * (volume K)⁻¹ :=
          lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr hKpos.ne')
      _ = (volume K * volume K) * (volume K)⁻¹ := by
          rw [lintegral_volume_inter_vadd_eq_mul hbody.isClosed]
      _ = volume K := by rw [mul_assoc, ENNReal.mul_inv_cancel hKpos.ne' hKfin, mul_one]
  have hprod_le : ENNReal.ofReal ((Nat.choose (2 * n) n : ℝ)⁻¹) * volume (K - K) ≤ volume K := by
    rwa [← lintegral_one_sub_rpow_inv_pow_eq n hn, ← hA_left]
  have hch_pos : (0 : ℝ) < (Nat.choose (2 * n) n : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  calc volume (K - K) = ENNReal.ofReal (Nat.choose (2 * n) n : ℝ) *
          (ENNReal.ofReal ((Nat.choose (2 * n) n : ℝ)⁻¹) * volume (K - K)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hch_pos.le, mul_inv_cancel₀ hch_pos.ne',
          ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal (Nat.choose (2 * n) n : ℝ) * volume K := by gcongr

/-- **Rogers–Shephard inequality** (extended nonnegative measure form): for any compact convex set
`K` in an `n`-dimensional real inner product space,
`volume (K - K) ≤ ENNReal.ofReal (Nat.choose (2 * n) n) * volume K`. -/
theorem volume_sub_self_le_choose_mul {K : Set E} (hK : Convex ℝ K) (hKc : IsCompact K) :
    volume (K - K) ≤
      ENNReal.ofReal (Nat.choose (2 * Module.finrank ℝ E) (Module.finrank ℝ E) : ℝ) *
        volume K := by
  rcases eq_or_ne (Module.finrank ℝ E) 0 with hn | hn
  · have : Subsingleton E := Module.finrank_zero_iff.mp hn
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · simp
    rw [Subsingleton.eq_univ_of_nonempty (hKne.sub hKne), Subsingleton.eq_univ_of_nonempty hKne,
      hn]; simp
  by_cases hint : (interior K).Nonempty
  · exact volume_sub_self_le_choose_mul_of_body ⟨hK, hKc, hint⟩ hn
  · rw [volume_sub_self_eq_zero_of_interior_empty hK hint]; exact bot_le

/-- **Rogers–Shephard inequality**: for any compact convex set `K` in an `n`-dimensional real inner
product space, `volume.real (K - K) ≤ (Nat.choose (2 * n) n : ℝ) * volume.real K`. -/
theorem volumeReal_sub_self_le_choose_mul {K : Set E} (hK : Convex ℝ K) (hKc : IsCompact K) :
    volume.real (K - K) ≤
      (Nat.choose (2 * Module.finrank ℝ E) (Module.finrank ℝ E) : ℝ) * volume.real K := by
  have h := volume_sub_self_le_choose_mul hK hKc
  have htop : ENNReal.ofReal (Nat.choose (2 * Module.finrank ℝ E) (Module.finrank ℝ E) : ℝ) *
      volume K ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hKc.measure_lt_top.ne
  have hreal := ENNReal.toReal_mono htop h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Nat.cast_nonneg _)] at hreal
  simpa only [measureReal_def] using hreal

/-- Asymptotic **Rogers–Shephard inequality** via Wallis' central binomial bound: for any compact
convex set `K` in a positive-dimensional real inner product space of dimension `n = finrank ℝ E`,
`volume.real (K - K) ≤ (4 ^ n / √(π * n)) * volume.real K`. -/
theorem volumeReal_sub_self_le_four_pow_div_sqrt_mul (hn : Module.finrank ℝ E ≠ 0)
    {K : Set E} (hK : Convex ℝ K) (hKc : IsCompact K) :
    volume.real (K - K) ≤
      (4 ^ Module.finrank ℝ E / Real.sqrt (Real.pi * Module.finrank ℝ E)) * volume.real K :=
  (volumeReal_sub_self_le_choose_mul hK hKc).trans
    (mul_le_mul_of_nonneg_right (choose_two_mul_le_four_pow_div_sqrt_pi_mul hn) measureReal_nonneg)

end RogersShephard

end Convex
