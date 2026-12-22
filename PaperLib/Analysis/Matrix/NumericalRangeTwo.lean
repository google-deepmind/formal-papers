module

public import PaperLib.Analysis.Matrix.NumericalRange
public import Mathlib.LinearAlgebra.Projectivization.Basic

import PaperLib.Analysis.Matrix.SchurTriangular
import Mathlib.Analysis.Real.Cardinality
import TauCeti.Analysis.Matrix.Normal

/-!
# Geometry and Projective Fibers of the $2 \times 2$ Complex Numerical Range

This module develops the exact geometric classification of the numerical range $W(A)$ and its
projective fibers on $\mathbb{P}(\mathbb{C}^2)$ for $A \in M_2(\mathbb{C})$ via the Bloch–Hopf
bijection $\mathbb{P}(\mathbb{C}^2) \simeq S^2 \subset \mathbb{R}^3$.

## Main declarations

- `Matrix.numericalRangeProjFiber`, `Matrix.projectivization_mk_eq_mk_iff_exists_norm_one`,
  `Matrix.mk_mem_numericalRangeProjFiber_iff`, `Matrix.mem_numericalRange_iff_nonempty_projFiber`,
  `Matrix.encard_numericalRangeProjFiber_conj_unitary`,
  `Matrix.countable_numericalRangeProjFiber_conj_unitary`: projective fibers on
  $\mathbb{P}(\mathbb{C}^2)$, unit-scalar collinearity, and unitary equivariance.
- `Matrix.blochMap`, `Matrix.blochProjEquiv`, `Matrix.blochLinear`,
  `Matrix.inner_fin_two_eq_trace_div_two_add_blochLinear`,
  `Matrix.encard_numericalRangeProjFiber_eq_bloch_fiber`: the Bloch–Hopf bijection
  $\mathbb{P}(\mathbb{C}^2) \simeq S^2$ and affine-linear representation of the quadratic form.
- `Matrix.blochLinear_eq_zero_iff`, `Matrix.numericalRange_eq_singleton_iff`,
  `Matrix.numericalRange_diagonal_fin_two`,
  `Matrix.exists_distinct_numericalRange_eq_segment_of_isStarNormal`: scalar and non-scalar normal
  $2 \times 2$ classification (singleton vs. closed segment with unique eigenvector endpoint fibers
  and uncountable open-segment fibers).
- `Matrix.numericalRange_eq_image_affine_closedBall_of_not_isStarNormal`,
  `Matrix.blochLinear_surjective_of_not_isStarNormal`,
  `Matrix.finrank_ker_blochLinear_of_not_isStarNormal`,
  `Matrix.interior_numericalRange_nonempty_of_not_isStarNormal`,
  `Matrix.frontier_numericalRange_nonempty_of_not_isStarNormal`: the Elliptical Range Theorem for
  non-normal $2 \times 2$ complex matrices.
- `Matrix.encard_numericalRangeProjFiber_eq_one_of_mem_frontier`,
  `Matrix.exists_norm_one_smul_eq_of_mem_frontier`,
  `Matrix.encard_numericalRangeProjFiber_eq_two_of_mem_interior`,
  `Matrix.exists_linearIndependent_unit_of_mem_interior`: Tsing's Preimage Cardinality Theorem
  (unique ray on the boundary, exactly two linearly independent rays in the interior).
- `Matrix.isStarNormal_of_factorsThrough_isStarNormal_fin_two`,
  `Matrix.commute_of_factorsThrough_isStarNormal_fin_two`,
  `Matrix.exists_unitary_not_factorsThrough_fin_two`: rigidity for quadratic-form factorization and
  unitary separation for non-normal matrices.

## Source correspondence

- `Matrix.numericalRangeProjFiber`,
  `Matrix.projectivization_mk_eq_mk_iff_exists_norm_one`,
  `Matrix.mk_mem_numericalRangeProjFiber_iff`, `Matrix.mem_numericalRange_iff_nonempty_projFiber`,
  `Matrix.encard_numericalRangeProjFiber_conj_unitary`,
  `Matrix.countable_numericalRangeProjFiber_conj_unitary`.
- `Matrix.blochMap`, `Matrix.blochMap_eq_iff_exists_norm_one`,
  `Matrix.blochProjEquiv`, `Matrix.blochLinear`,
  `Matrix.inner_fin_two_eq_trace_div_two_add_blochLinear`,
  `Matrix.encard_numericalRangeProjFiber_eq_bloch_fiber`.
- `Matrix.blochLinear_eq_zero_iff`,
  `Matrix.numericalRange_eq_singleton_iff`, `Matrix.numericalRange_diagonal_fin_two`,
  `Matrix.exists_distinct_numericalRange_eq_segment_of_isStarNormal`.
-
  `Matrix.numericalRange_eq_image_affine_closedBall_of_not_isStarNormal`,
  `Matrix.blochLinear_surjective_of_not_isStarNormal`,
  `Matrix.finrank_ker_blochLinear_of_not_isStarNormal`,
  `Matrix.interior_numericalRange_nonempty_of_not_isStarNormal`,
  `Matrix.frontier_numericalRange_nonempty_of_not_isStarNormal`.
-
  `Matrix.encard_numericalRangeProjFiber_eq_one_of_mem_frontier`,
  `Matrix.exists_norm_one_smul_eq_of_mem_frontier`,
  `Matrix.encard_numericalRangeProjFiber_eq_two_of_mem_interior`,
  `Matrix.exists_linearIndependent_unit_of_mem_interior`.
-
  `Matrix.isStarNormal_of_factorsThrough_isStarNormal_fin_two`,
  `Matrix.commute_of_factorsThrough_isStarNormal_fin_two`,
  `Matrix.exists_unitary_not_factorsThrough_fin_two`.

## References

* Joseph Samuel, *Born-Oppenheimer and the Geometry of Ray Space*, arXiv:2208.03001 (2022)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Set
open scoped InnerProductSpace

namespace Matrix

/-! ### Private Algebraic and Unitary Helpers -/

private lemma ne_zero_of_norm_eq_one {E : Type*} [SeminormedAddCommGroup E] {u : E}
    (hu : ‖u‖ = 1) : u ≠ 0 := fun h ↦ by simp [h] at hu

private lemma norm_eq_one_of_sq {E : Type*} [SeminormedAddCommGroup E] {x : E} (h : ‖x‖ ^ 2 = 1) :
    ‖x‖ = 1 := by nlinarith [norm_nonneg x]

private lemma complex_re_sq_add_im_sq (z : ℂ) : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

private lemma star_mul_self_eq_norm_sq (w : ℂ) : star w * w = (‖w‖ : ℂ) ^ 2 := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

private lemma star_mul_self_of_norm_eq_one {c : ℂ} (hc : ‖c‖ = 1) : star c * c = 1 := by
  rw [star_mul_self_eq_norm_sq, hc]; norm_num

private lemma norm_inv_smul_eq_one {u : EuclideanSpace ℂ (Fin 2)} (hu : u ≠ 0) :
    ‖(‖u‖ : ℂ)⁻¹ • u‖ = 1 := by
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg u),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]

private lemma norm_sq_add_norm_sq_of_norm_eq_one {u : EuclideanSpace ℂ (Fin 2)} (hu : ‖u‖ = 1) :
    ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 = 1 := by
  have h := EuclideanSpace.norm_sq_eq u
  rw [hu, one_pow, Fin.sum_univ_two] at h; exact h.symm

private lemma inner_toEuclideanLin_eq_dotProduct {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (x y : EuclideanSpace ℂ n) :
    ⟪x, A.toEuclideanLin y⟫_ℂ = star x.ofLp ⬝ᵥ A *ᵥ y.ofLp := by
  simp only [PiLp.inner_apply, toLpLin_apply, RCLike.inner_apply, ← RCLike.star_def, dotProduct,
    Pi.star_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma norm_toEuclideanLin_unitary {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) (x : EuclideanSpace ℂ n) :
    ‖U.toEuclideanLin x‖ = ‖x‖ := by
  have h1 : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  have hinner : ⟪U.toEuclideanLin x, U.toEuclideanLin x⟫_ℂ = ⟪x, x⟫_ℂ := by
    simpa [h1] using U.inner_toEuclideanLin_toEuclideanLin (1 : Matrix n n ℂ) x
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hinner
  have hsq : ‖U.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast hinner
  nlinarith [norm_nonneg (U.toEuclideanLin x), norm_nonneg x]

private lemma unitary_star_mul_toEuclideanLin {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ unitaryGroup (Fin 2) ℂ) (v : EuclideanSpace ℂ (Fin 2)) :
    (star U).toEuclideanLin (U.toEuclideanLin v) = v := by
  have hlin : (star U * U).toEuclideanLin v = v := by simp [mem_unitaryGroup_iff'.mp hU]
  simpa [toEuclideanLin, toLpLin_mul_same] using hlin

private lemma unitary_mul_star_toEuclideanLin {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ unitaryGroup (Fin 2) ℂ) (v : EuclideanSpace ℂ (Fin 2)) :
    U.toEuclideanLin ((star U).toEuclideanLin v) = v := by
  have hlin : (U * star U).toEuclideanLin v = v := by simp [mem_unitaryGroup_iff.mp hU]
  simpa [toEuclideanLin, toLpLin_mul_same] using hlin

private lemma inner_conj_unitary_apply {n : Type*} [Fintype n] [DecidableEq n]
    (A U : Matrix n n ℂ) (x : EuclideanSpace ℂ n) :
    ⟪x, (star U * A * U).toEuclideanLin x⟫_ℂ =
      ⟪U.toEuclideanLin x, A.toEuclideanLin (U.toEuclideanLin x)⟫_ℂ := by
  rw [star_eq_conjTranspose, U.inner_toEuclideanLin_toEuclideanLin A x]

private lemma conj_unitary_eq_iff {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) {X Y : Matrix n n ℂ} :
    star U * X * U = star U * Y * U ↔ X = Y := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hU_mul : U * star U = 1 := mem_unitaryGroup_iff.mp hU
  calc X = (U * star U) * X * (U * star U) := by rw [hU_mul, Matrix.one_mul, Matrix.mul_one]
    _ = U * (star U * X * U) * star U := by simp only [Matrix.mul_assoc]
    _ = U * (star U * Y * U) * star U := by rw [h]
    _ = (U * star U) * Y * (U * star U) := by simp only [Matrix.mul_assoc]
    _ = Y := by rw [hU_mul, Matrix.one_mul, Matrix.mul_one]

private lemma isStarNormal_conj_unitary_iff {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    IsStarNormal (star U * A * U) ↔ IsStarNormal A := by
  rw [← selfCommutator_eq_zero_iff_isStarNormal, ← selfCommutator_eq_zero_iff_isStarNormal,
    selfCommutator_conj_unitary hU]
  simpa only [Matrix.mul_zero, Matrix.zero_mul] using
    (conj_unitary_eq_iff hU (X := A.selfCommutator) (Y := 0))

private lemma diagonal_ne_of_not_scalar {A U : Matrix (Fin 2) (Fin 2) ℂ} {d : Fin 2 → ℂ}
    (hU : U ∈ unitaryGroup (Fin 2) ℂ) (hd : star U * A * U = diagonal d)
    (hns : ∀ c : ℂ, A ≠ c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) : d 0 ≠ d 1 := by
  intro heq; apply hns (d 0)
  refine (conj_unitary_eq_iff hU).mp ?_
  rw [hd]
  have hsmul : star U * (d 0 • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * U = d 0 • 1 := by
    simp [mem_unitaryGroup_iff'.mp hU]
  rw [hsmul]; ext i j; fin_cases i <;> fin_cases j <;> simp [heq]

private def unitaryProjEquiv {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ unitaryGroup (Fin 2) ℂ) :
    Projectivization ℂ (EuclideanSpace ℂ (Fin 2)) ≃
      Projectivization ℂ (EuclideanSpace ℂ (Fin 2)) where
  toFun := Projectivization.lift
    (fun v ↦ Projectivization.mk ℂ (U.toEuclideanLin v.val) fun h ↦ v.property <| by
      rw [← norm_eq_zero, ← norm_toEuclideanLin_unitary hU, h, norm_zero])
    (fun _ _ t ht ↦ (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨t, by rw [← map_smul, ← ht]⟩)
  invFun := Projectivization.lift
    (fun v ↦ Projectivization.mk ℂ ((star U).toEuclideanLin v.val) fun h ↦ v.property <| by
      rw [← norm_eq_zero, ← norm_toEuclideanLin_unitary (Unitary.star_mem hU), h, norm_zero])
    (fun _ _ t ht ↦ (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨t, by rw [← map_smul, ← ht]⟩)
  left_inv p := by
    induction p using Projectivization.ind with | h v hv =>
    change Projectivization.mk ℂ ((star U).toEuclideanLin (U.toEuclideanLin v)) _ = _
    simp_rw [unitary_star_mul_toEuclideanLin hU]
  right_inv p := by
    induction p using Projectivization.ind with | h v hv =>
    change Projectivization.mk ℂ (U.toEuclideanLin ((star U).toEuclideanLin v)) _ = _
    simp_rw [unitary_mul_star_toEuclideanLin hU]

/-! ### Projective Fibers and Unit-Scalar Collinearity -/

section ProjectiveFiber

/-- The projective fiber of `A : Matrix (Fin 2) (Fin 2) ℂ` over `z : ℂ`: the set of complex rays
`[u] ∈ ℙ ℂ (EuclideanSpace ℂ (Fin 2))` represented by unit vectors `u` satisfying
`⟪u, A.toEuclideanLin u⟫_ℂ = z`. -/
def numericalRangeProjFiber (A : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) :
    Set (Projectivization ℂ (EuclideanSpace ℂ (Fin 2))) :=
  {p | ∃ (u : EuclideanSpace ℂ (Fin 2)) (hu : u ≠ 0),
    ‖u‖ = 1 ∧ Projectivization.mk ℂ u hu = p ∧ ⟪u, A.toEuclideanLin u⟫_ℂ = z}

/-- Definitional expansion of `Matrix.numericalRangeProjFiber`. -/
theorem numericalRangeProjFiber_def (A : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) :
    A.numericalRangeProjFiber z =
      {p | ∃ (u : EuclideanSpace ℂ (Fin 2)) (hu : u ≠ 0),
        ‖u‖ = 1 ∧ Projectivization.mk ℂ u hu = p ∧ ⟪u, A.toEuclideanLin u⟫_ℂ = z} := by rfl

/-- Membership characterization for `Matrix.numericalRangeProjFiber`. -/
@[simp, grind =]
theorem mem_numericalRangeProjFiber_iff {A : Matrix (Fin 2) (Fin 2) ℂ} {z : ℂ}
    {p : Projectivization ℂ (EuclideanSpace ℂ (Fin 2))} :
    p ∈ A.numericalRangeProjFiber z ↔
      ∃ (u : EuclideanSpace ℂ (Fin 2)) (hu : u ≠ 0),
        ‖u‖ = 1 ∧ Projectivization.mk ℂ u hu = p ∧ ⟪u, A.toEuclideanLin u⟫_ℂ = z := by rfl

/-- Two unit vectors in `EuclideanSpace ℂ (Fin 2)` represent the same point of
`Projectivization ℂ (EuclideanSpace ℂ (Fin 2))` if and only if they differ by a unimodular
complex scalar. -/
theorem projectivization_mk_eq_mk_iff_exists_norm_one {u v : EuclideanSpace ℂ (Fin 2)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hu0 : u ≠ 0) (hv0 : v ≠ 0) :
    Projectivization.mk ℂ u hu0 = Projectivization.mk ℂ v hv0 ↔
      ∃ c : ℂ, ‖c‖ = 1 ∧ v = c • u := by
  rw [eq_comm, Projectivization.mk_eq_mk_iff' ℂ v u hv0 hu0]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, ?_, hc.symm⟩, fun ⟨c, _, hc⟩ ↦ ⟨c, hc.symm⟩⟩
  have h := congrArg norm hc; rwa [norm_smul, hu, hv, mul_one] at h

/-- Membership of a unit ray `[u]` in `A.numericalRangeProjFiber z` is equivalent to
`⟪u, A.toEuclideanLin u⟫_ℂ = z`. -/
theorem mk_mem_numericalRangeProjFiber_iff {A : Matrix (Fin 2) (Fin 2) ℂ} {z : ℂ}
    {u : EuclideanSpace ℂ (Fin 2)} (hu : ‖u‖ = 1) (hu0 : u ≠ 0) :
    Projectivization.mk ℂ u hu0 ∈ A.numericalRangeProjFiber z ↔
      ⟪u, A.toEuclideanLin u⟫_ℂ = z := by
  refine ⟨fun ⟨v, hv0, hv, hmk, hval⟩ ↦ ?_, fun h ↦ ⟨u, hu0, hu, rfl, h⟩⟩
  obtain ⟨c, hc, rfl⟩ := (projectivization_mk_eq_mk_iff_exists_norm_one hu hv hu0 hv0).mp hmk.symm
  rw [map_smul, inner_smul_left, inner_smul_right, ← RCLike.star_def, ← mul_assoc,
    star_mul_self_of_norm_eq_one hc, one_mul] at hval
  exact hval

/-- A complex number `z` belongs to `A.numericalRange` if and only if its projective fiber
`A.numericalRangeProjFiber z` is nonempty. -/
theorem mem_numericalRange_iff_nonempty_projFiber {A : Matrix (Fin 2) (Fin 2) ℂ} {z : ℂ} :
    z ∈ A.numericalRange ↔ (A.numericalRangeProjFiber z).Nonempty := by
  rw [mem_numericalRange_iff]
  exact ⟨fun ⟨u, hu, hval⟩ ↦ ⟨Projectivization.mk ℂ u (ne_zero_of_norm_eq_one hu),
      u, ne_zero_of_norm_eq_one hu, hu, rfl, hval⟩,
    fun ⟨_, u, _, hu, _, hval⟩ ↦ ⟨u, hu, hval⟩⟩

private lemma image_unitaryProjEquiv_numericalRangeProjFiber
    {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ unitaryGroup (Fin 2) ℂ)
    (A : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) :
    unitaryProjEquiv hU '' (star U * A * U).numericalRangeProjFiber z =
      A.numericalRangeProjFiber z := by
  ext p; constructor
  · rintro ⟨_, ⟨u, hu0, hu, rfl, hval⟩, rfl⟩
    have hu' : ‖U.toEuclideanLin u‖ = 1 := by rw [norm_toEuclideanLin_unitary hU, hu]
    exact ⟨U.toEuclideanLin u, ne_zero_of_norm_eq_one hu', hu', rfl,
      by rwa [← inner_conj_unitary_apply]⟩
  · rintro ⟨v, hv0, hv, rfl, hval⟩
    let u := (star U).toEuclideanLin v
    have hu : ‖u‖ = 1 := by rw [norm_toEuclideanLin_unitary (Unitary.star_mem hU), hv]
    have hu0 : u ≠ 0 := ne_zero_of_norm_eq_one hu
    refine ⟨Projectivization.mk ℂ u hu0, ⟨u, hu0, hu, rfl, ?_⟩, ?_⟩
    · rw [inner_conj_unitary_apply, unitary_mul_star_toEuclideanLin hU]; exact hval
    · change Projectivization.mk ℂ (U.toEuclideanLin u) _ = Projectivization.mk ℂ v hv0
      dsimp only [u]; simp_rw [unitary_mul_star_toEuclideanLin hU]

/-- Unitary similarity preserves the cardinality (`Set.encard`) of every projective fiber of a
`2 × 2` complex matrix. -/
theorem encard_numericalRangeProjFiber_conj_unitary {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ unitaryGroup (Fin 2) ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) :
    ((star U * A * U).numericalRangeProjFiber z).encard = (A.numericalRangeProjFiber z).encard := by
  rw [← image_unitaryProjEquiv_numericalRangeProjFiber hU A z,
    (unitaryProjEquiv hU).injective.encard_image]

/-- Unitary similarity preserves countability of every projective fiber of a `2 × 2` complex
matrix. -/
theorem countable_numericalRangeProjFiber_conj_unitary {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ unitaryGroup (Fin 2) ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) :
    ((star U * A * U).numericalRangeProjFiber z).Countable ↔
      (A.numericalRangeProjFiber z).Countable := by
  rw [← image_unitaryProjEquiv_numericalRangeProjFiber hU A z]
  exact ⟨fun h ↦ h.image _, fun h ↦
    (h.preimage (unitaryProjEquiv hU).injective).mono (subset_preimage_image _ _)⟩

end ProjectiveFiber

/-! ### Bloch–Hopf Bijection $\mathbb{P}(\mathbb{C}^2) \simeq S^2$ -/

section BlochHopf

/-- The Bloch–Hopf map `u ↦ (|u₀|² - |u₁|², 2 Re(u₀* u₁), 2 Im(u₀* u₁))` from `ℂ²` to `ℝ³`. -/
def blochMap (u : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[‖u 0‖ ^ 2 - ‖u 1‖ ^ 2, 2 * (star (u 0) * u 1).re, 2 * (star (u 0) * u 1).im]

/-- Definitional expansion of `Matrix.blochMap`. -/
theorem blochMap_def (u : EuclideanSpace ℂ (Fin 2)) :
    blochMap u =
      !₂[‖u 0‖ ^ 2 - ‖u 1‖ ^ 2, 2 * (star (u 0) * u 1).re, 2 * (star (u 0) * u 1).im] := by rfl

/-- Squared Euclidean norm of the Bloch–Hopf map: `‖blochMap u‖ ^ 2 = ‖u‖ ^ 4`. -/
theorem norm_sq_blochMap (u : EuclideanSpace ℂ (Fin 2)) : ‖blochMap u‖ ^ 2 = ‖u‖ ^ 4 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have hu : ‖u‖ ^ 2 = ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have hw : (star (u 0) * u 1).re ^ 2 + (star (u 0) * u 1).im ^ 2 = ‖u 0‖ ^ 2 * ‖u 1‖ ^ 2 := by
    rw [complex_re_sq_add_im_sq, norm_mul, norm_star, mul_pow]
  change ‖‖u 0‖ ^ 2 - ‖u 1‖ ^ 2‖ ^ 2 + ‖2 * (star (u 0) * u 1).re‖ ^ 2 +
      ‖2 * (star (u 0) * u 1).im‖ ^ 2 = ‖u‖ ^ 4
  simp only [Real.norm_eq_abs, sq_abs]; nlinarith [hu, hw]

/-- `blochMap` maps unit vectors in `ℂ²` into the unit sphere `S² ⊂ ℝ³`. -/
theorem norm_blochMap_of_norm_eq_one {u : EuclideanSpace ℂ (Fin 2)} (hu : ‖u‖ = 1) :
    ‖blochMap u‖ = 1 :=
  norm_eq_one_of_sq (by rw [norm_sq_blochMap, hu, one_pow])

/-- `blochMap` is invariant under unimodular scalar multiplication. -/
theorem blochMap_smul_of_norm_eq_one {c : ℂ} (hc : ‖c‖ = 1) (u : EuclideanSpace ℂ (Fin 2)) :
    blochMap (c • u) = blochMap u := by
  have hprod : star (c * u 0) * (c * u 1) = star (u 0) * u 1 := by
    rw [star_mul]; linear_combination (star (u 0) * u 1) * star_mul_self_of_norm_eq_one hc
  ext i; fin_cases i
  · change ‖c * u 0‖ ^ 2 - ‖c * u 1‖ ^ 2 = ‖u 0‖ ^ 2 - ‖u 1‖ ^ 2; simp [hc]
  · change 2 * (star (c * u 0) * (c * u 1)).re = 2 * (star (u 0) * u 1).re; rw [hprod]
  · change 2 * (star (c * u 0) * (c * u 1)).im = 2 * (star (u 0) * u 1).im; rw [hprod]

/-- Two unit vectors in `ℂ²` have the same Bloch vector if and only if they differ by a
unimodular complex scalar (i.e., represent the same point of `ℙ(ℂ²)`). -/
theorem blochMap_eq_iff_exists_norm_one {u v : EuclideanSpace ℂ (Fin 2)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    blochMap u = blochMap v ↔ ∃ c : ℂ, ‖c‖ = 1 ∧ v = c • u := by
  refine ⟨fun h ↦ ?_, fun ⟨c, hc, hvc⟩ ↦ by rw [hvc, blochMap_smul_of_norm_eq_one hc]⟩
  have h0 : ‖u 0‖ ^ 2 - ‖u 1‖ ^ 2 = ‖v 0‖ ^ 2 - ‖v 1‖ ^ 2 := congrArg (fun r ↦ r 0) h
  have h1 : 2 * (star (u 0) * u 1).re = 2 * (star (v 0) * v 1).re := congrArg (fun r ↦ r 1) h
  have h2 : 2 * (star (u 0) * u 1).im = 2 * (star (v 0) * v 1).im := congrArg (fun r ↦ r 2) h
  have hu_sq := norm_sq_add_norm_sq_of_norm_eq_one hu
  have hv_sq := norm_sq_add_norm_sq_of_norm_eq_one hv
  have hn0 : ‖u 0‖ = ‖v 0‖ := by nlinarith [norm_nonneg (u 0), norm_nonneg (v 0)]
  have hn1 : ‖u 1‖ = ‖v 1‖ := by nlinarith [norm_nonneg (u 1), norm_nonneg (v 1)]
  have hprod : star (u 0) * u 1 = star (v 0) * v 1 := Complex.ext (by linarith) (by linarith)
  by_cases hu0 : u 0 = 0
  · have hv0 : v 0 = 0 := norm_eq_zero.mp (by rw [← hn0, hu0, norm_zero])
    have hu1_norm : ‖u 1‖ = 1 := by
      rw [hu0, norm_zero, zero_pow two_ne_zero, zero_add] at hu_sq; nlinarith [norm_nonneg (u 1)]
    have hu1_ne : u 1 ≠ 0 := norm_ne_zero_iff.mp (by rw [hu1_norm]; exact one_ne_zero)
    refine ⟨v 1 / u 1, by rw [norm_div, ← hn1, div_self (by rw [hu1_norm]; exact one_ne_zero)], ?_⟩
    ext i; fin_cases i <;> simp [hu0, hv0, div_mul_cancel₀ _ hu1_ne]
  · let c : ℂ := v 0 / u 0
    have hc : ‖c‖ = 1 := by rw [norm_div, ← hn0, div_self (norm_ne_zero_iff.mpr hu0)]
    have hv0 : v 0 = c * u 0 := (div_mul_cancel₀ (v 0) hu0).symm
    have hv1 : v 1 = c * u 1 := by
      rw [hv0, star_mul] at hprod
      have hcancel : u 1 = star c * v 1 :=
        mul_left_cancel₀ (star_ne_zero.mpr hu0) (by linear_combination hprod)
      have hcc : c * star c = 1 := by rw [mul_comm]; exact star_mul_self_of_norm_eq_one hc
      calc v 1 = (c * star c) * v 1 := by rw [hcc, one_mul]
        _ = c * (star c * v 1) := by ring
        _ = c * u 1 := by rw [← hcancel]
    exact ⟨c, hc, by ext i; fin_cases i <;> [exact hv0; exact hv1]⟩

private lemma blochMap_surjective_sphere {r : EuclideanSpace ℝ (Fin 3)} (hr : ‖r‖ = 1) :
    ∃ u : EuclideanSpace ℂ (Fin 2), ‖u‖ = 1 ∧ blochMap u = r := by
  have hr_sq : r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq r
    rw [hr, one_pow, Fin.sum_univ_three] at h; simp only [Real.norm_eq_abs, sq_abs] at h; linarith
  by_cases h0 : r 0 = -1
  · have hr1 : r 1 = 0 := by nlinarith [sq_nonneg (r 1), sq_nonneg (r 2)]
    have hr2 : r 2 = 0 := by nlinarith [sq_nonneg (r 1), sq_nonneg (r 2)]
    refine ⟨!₂[0, 1], norm_eq_one_of_sq (by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp),
      ?_⟩
    ext i; fin_cases i
    · change ‖(0 : ℂ)‖ ^ 2 - ‖(1 : ℂ)‖ ^ 2 = r 0; simp [h0]
    · change 2 * (star (0 : ℂ) * 1).re = r 1; simp [hr1]
    · change 2 * (star (0 : ℂ) * 1).im = r 2; simp [hr2]
  · have hpos : 0 < 1 + r 0 := lt_of_le_of_ne
      (by nlinarith [sq_nonneg (r 1), sq_nonneg (r 2), sq_nonneg (r 0 + 1)])
      fun h ↦ h0 (by linarith)
    set d : ℝ := Real.sqrt (2 * (1 + r 0))
    have hd_ne : d ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hd_sq : d ^ 2 = 2 * (1 + r 0) := Real.sq_sqrt (by positivity)
    let u0 : ℂ := ((d / 2 : ℝ) : ℂ); let u1 : ℂ := ⟨r 1 / d, r 2 / d⟩
    have hu0_sq : ‖u0‖ ^ 2 = (1 + r 0) / 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, hd_sq]; ring
    have hu1_sq : ‖u1‖ ^ 2 = (1 - r 0) / 2 := by
      rw [← complex_re_sq_add_im_sq u1, div_pow, div_pow, ← add_div, hd_sq]
      have h12 : r 1 ^ 2 + r 2 ^ 2 = (1 - r 0) * (1 + r 0) := by linarith [hr_sq]
      rw [h12]; field_simp [hpos.ne']
    refine ⟨!₂[u0, u1], norm_eq_one_of_sq ?_, ?_⟩
    · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      change ‖u0‖ ^ 2 + ‖u1‖ ^ 2 = 1; linarith [hu0_sq, hu1_sq]
    · have hprod : star u0 * u1 = ⟨r 1 / 2, r 2 / 2⟩ := by
        apply Complex.ext <;> simp [u0, u1] <;> field_simp [hd_ne]
      ext i; fin_cases i
      · change ‖u0‖ ^ 2 - ‖u1‖ ^ 2 = r 0; linarith [hu0_sq, hu1_sq]
      · change 2 * (star u0 * u1).re = r 1; rw [hprod]; ring
      · change 2 * (star u0 * u1).im = r 2; rw [hprod]; ring

private def blochProjFun :
    Projectivization ℂ (EuclideanSpace ℂ (Fin 2)) →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  Projectivization.lift
    (fun v ↦ ⟨blochMap ((‖v.val‖ : ℂ)⁻¹ • v.val), by
      rw [Metric.mem_sphere, dist_zero_right]
      exact norm_blochMap_of_norm_eq_one (norm_inv_smul_eq_one v.property)⟩)
    (fun a b t ht ↦ Subtype.ext <| by
      change blochMap ((‖a.val‖ : ℂ)⁻¹ • a.val) = blochMap ((‖b.val‖ : ℂ)⁻¹ • b.val)
      have ht_ne : t ≠ 0 := fun h0 ↦ a.property (by rw [ht, h0, zero_smul])
      let c : ℂ := ((‖t‖ : ℂ)⁻¹ * t)
      have hc : ‖c‖ = 1 := by
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg t),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr ht_ne)]
      have hvec : (‖a.val‖ : ℂ)⁻¹ • a.val = c • ((‖b.val‖ : ℂ)⁻¹ • b.val) := by
        rw [show ‖a.val‖ = ‖t‖ * ‖b.val‖ by rw [ht, norm_smul], ht, Complex.ofReal_mul, mul_inv,
          smul_smul, smul_smul]; congr 1; simp only [c]; ring
      rw [hvec, blochMap_smul_of_norm_eq_one hc])

private lemma blochProjFun_bijective : Function.Bijective blochProjFun := by
  constructor
  · intro p q hpq
    induction p using Projectivization.ind with | h u hu =>
    induction q using Projectivization.ind with | h v hv =>
    obtain ⟨c, _, hvc⟩ := (blochMap_eq_iff_exists_norm_one (norm_inv_smul_eq_one hu)
      (norm_inv_smul_eq_one hv)).mp (congrArg Subtype.val hpq)
    have hc_ne : c ≠ 0 := fun hc0 ↦
      ne_zero_of_norm_eq_one (norm_inv_smul_eq_one hv) (by simpa [hc0] using hvc)
    refine (Projectivization.mk_eq_mk_iff' ℂ u v hu hv).mpr ⟨(‖u‖ : ℂ) * c⁻¹ * (‖v‖ : ℂ)⁻¹, ?_⟩
    have h1 : (‖u‖ : ℂ) • (c⁻¹ • ((‖v‖ : ℂ)⁻¹ • v)) = u := by
      rw [hvc, inv_smul_smul₀ hc_ne]
      exact smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu)) u
    simpa only [smul_smul, mul_assoc] using h1
  · rintro ⟨r, hr⟩
    rw [Metric.mem_sphere, dist_zero_right] at hr
    obtain ⟨u, hu, hru⟩ := blochMap_surjective_sphere hr
    refine ⟨Projectivization.mk ℂ u (ne_zero_of_norm_eq_one hu), Subtype.ext ?_⟩
    change blochMap ((‖u‖ : ℂ)⁻¹ • u) = r
    rw [hu, Complex.ofReal_one, inv_one, one_smul, hru]

/-- The **Bloch–Hopf bijection** `ℙ(ℂ²) ≃ S² ⊂ ℝ³`. -/
def blochProjEquiv :
    Projectivization ℂ (EuclideanSpace ℂ (Fin 2)) ≃
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  Equiv.ofBijective blochProjFun blochProjFun_bijective

/-- Evaluation of `Matrix.blochProjEquiv` on a unit ray `[u]`: its underlying vector in `ℝ³` is
`blochMap u`. -/
@[simp]
theorem blochProjEquiv_mk {u : EuclideanSpace ℂ (Fin 2)} (hu : ‖u‖ = 1) (hu0 : u ≠ 0) :
    (blochProjEquiv (Projectivization.mk ℂ u hu0) : EuclideanSpace ℝ (Fin 3)) = blochMap u := by
  change blochMap ((‖u‖ : ℂ)⁻¹ • u) = blochMap u
  rw [hu, Complex.ofReal_one, inv_one, one_smul]

/-- The `ℝ`-linear Bloch map `ℝ³ →ₗ[ℝ] ℂ` associated to `A : Matrix (Fin 2) (Fin 2) ℂ`. -/
def blochLinear (A : Matrix (Fin 2) (Fin 2) ℂ) : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℂ where
  toFun r := (r 0 : ℂ) * ((A 0 0 - A 1 1) / 2) + (r 1 : ℂ) * ((A 0 1 + A 1 0) / 2) +
    (r 2 : ℂ) * (Complex.I * (A 0 1 - A 1 0) / 2)
  map_add' r s := by simp only [PiLp.add_apply, Complex.ofReal_add]; ring
  map_smul' c r := by
    simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, RingHom.id_apply,
      Complex.real_smul]; ring

/-- Definitional expansion of `Matrix.blochLinear`. -/
theorem blochLinear_def (A : Matrix (Fin 2) (Fin 2) ℂ) (r : EuclideanSpace ℝ (Fin 3)) :
    blochLinear A r = (r 0 : ℂ) * ((A 0 0 - A 1 1) / 2) + (r 1 : ℂ) * ((A 0 1 + A 1 0) / 2) +
      (r 2 : ℂ) * (Complex.I * (A 0 1 - A 1 0) / 2) := by rfl

/-- Evaluation formula for `Matrix.blochLinear`. -/
@[simp, grind =]
theorem blochLinear_apply (A : Matrix (Fin 2) (Fin 2) ℂ) (r : EuclideanSpace ℝ (Fin 3)) :
    blochLinear A r = (r 0 : ℂ) * ((A 0 0 - A 1 1) / 2) + (r 1 : ℂ) * ((A 0 1 + A 1 0) / 2) +
      (r 2 : ℂ) * (Complex.I * (A 0 1 - A 1 0) / 2) := by rfl

/-- Bloch–Hopf formula for the quadratic form of a `2 × 2` complex matrix on the unit sphere:
`⟪u, A u⟫_ℂ = trace A / 2 + blochLinear A (blochMap u)`. -/
theorem inner_fin_two_eq_trace_div_two_add_blochLinear (A : Matrix (Fin 2) (Fin 2) ℂ)
    {u : EuclideanSpace ℂ (Fin 2)} (hu : ‖u‖ = 1) :
    ⟪u, A.toEuclideanLin u⟫_ℂ = A.trace / 2 + blochLinear A (blochMap u) := by
  have htr : A.trace = A 0 0 + A 1 1 := by simp [Matrix.trace, Fin.sum_univ_two]
  have hu_sq : (‖u 0‖ : ℂ) ^ 2 + (‖u 1‖ : ℂ) ^ 2 = 1 := by
    exact_mod_cast norm_sq_add_norm_sq_of_norm_eq_one hu
  rw [htr, inner_toEuclideanLin_eq_dotProduct, ← one_mul ((A 0 0 + A 1 1) / 2), ← hu_sq]
  simp only [dotProduct, mulVec, Fin.sum_univ_two, Pi.star_apply, blochLinear_apply, blochMap,
    cons_val_zero, cons_val_one, cons_val_two, ← Complex.ofReal_pow, ← complex_re_sq_add_im_sq]
  apply Complex.ext <;> simp [sq] <;> ring

/-- The numerical range of a `2 × 2` complex matrix is the affine image of the Bloch unit sphere
`S² ⊂ ℝ³` under `r ↦ trace A / 2 + blochLinear A r`. -/
theorem numericalRange_eq_image_blochLinear_sphere (A : Matrix (Fin 2) (Fin 2) ℂ) :
    A.numericalRange =
      (fun r : EuclideanSpace ℝ (Fin 3) ↦ A.trace / 2 + blochLinear A r) ''
        Metric.sphere 0 1 := by
  ext z; simp only [mem_numericalRange_iff, Set.mem_image, Metric.mem_sphere, dist_zero_right]
  refine ⟨fun ⟨u, hu, h⟩ ↦ ⟨blochMap u, norm_blochMap_of_norm_eq_one hu,
      (inner_fin_two_eq_trace_div_two_add_blochLinear A hu).symm.trans h⟩,
    fun ⟨r, hr, h⟩ ↦ ?_⟩
  obtain ⟨u, hu, rfl⟩ := blochMap_surjective_sphere hr
  exact ⟨u, hu, (inner_fin_two_eq_trace_div_two_add_blochLinear A hu).trans h⟩

/-- The Bloch–Hopf bijection identifies `A.numericalRangeProjFiber z` with the spherical fiber
`{r ∈ S² | trace A / 2 + blochLinear A r = z}`. -/
theorem encard_numericalRangeProjFiber_eq_bloch_fiber (A : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) :
    (A.numericalRangeProjFiber z).encard =
      {r : EuclideanSpace ℝ (Fin 3) | ‖r‖ = 1 ∧ A.trace / 2 + blochLinear A r = z}.encard := by
  let f : Projectivization ℂ (EuclideanSpace ℂ (Fin 2)) → EuclideanSpace ℝ (Fin 3) :=
    fun p ↦ (blochProjEquiv p : EuclideanSpace ℝ (Fin 3))
  rw [← (Subtype.val_injective.comp blochProjEquiv.injective).encard_image]
  congr 1; ext r
  simp only [Set.mem_image, mem_numericalRangeProjFiber_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨u, hu0, hu, rfl, hval⟩, rfl⟩
    dsimp only [Function.comp_apply]
    rw [blochProjEquiv_mk hu hu0]
    exact ⟨norm_blochMap_of_norm_eq_one hu,
      (inner_fin_two_eq_trace_div_two_add_blochLinear A hu).symm.trans hval⟩
  · rintro ⟨hr, hval⟩
    obtain ⟨u, hu, rfl⟩ := blochMap_surjective_sphere hr
    have hu0 := ne_zero_of_norm_eq_one hu
    exact ⟨Projectivization.mk ℂ u hu0,
      ⟨u, hu0, hu, rfl, (inner_fin_two_eq_trace_div_two_add_blochLinear A hu).trans hval⟩,
      blochProjEquiv_mk hu hu0⟩

end BlochHopf

/-! ### Scalar and Non-Scalar Normal $2 \times 2$ Classification -/

section NormalClassification

/-- `blochLinear A = 0` if and only if `A` is a complex scalar multiple of the identity matrix. -/
theorem blochLinear_eq_zero_iff {A : Matrix (Fin 2) (Fin 2) ℂ} :
    blochLinear A = 0 ↔ ∃ c : ℂ, A = c • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  constructor
  · intro h
    have h0 : (A 0 0 - A 1 1) / 2 = 0 := by
      simpa [blochLinear_apply] using DFunLike.congr_fun h !₂[1, 0, 0]
    have h1 : (A 0 1 + A 1 0) / 2 = 0 := by
      simpa [blochLinear_apply] using DFunLike.congr_fun h !₂[0, 1, 0]
    have h2 : Complex.I * (A 0 1 - A 1 0) / 2 = 0 := by
      simpa [blochLinear_apply] using DFunLike.congr_fun h !₂[0, 0, 1]
    have hdiag : A 0 0 = A 1 1 := by linear_combination 2 * h0
    have hsum : A 0 1 + A 1 0 = 0 := by linear_combination 2 * h1
    have hdiff : A 0 1 - A 1 0 = 0 :=
      (mul_eq_zero.mp (by linear_combination 2 * h2 : Complex.I * (A 0 1 - A 1 0) = 0)).resolve_left
        Complex.I_ne_zero
    refine ⟨A 0 0, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [hdiag, show A 0 1 = 0 by linear_combination (hsum + hdiff) / 2,
        show A 1 0 = 0 by linear_combination (hsum - hdiff) / 2]
  · rintro ⟨c, rfl⟩; ext r; simp [blochLinear_apply]

/-- The numerical range of `A : Matrix (Fin 2) (Fin 2) ℂ` is a singleton `{c}` if and only if
`A = c • 1`. -/
theorem numericalRange_eq_singleton_iff {A : Matrix (Fin 2) (Fin 2) ℂ} {c : ℂ} :
    A.numericalRange = {c} ↔ A = c • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  constructor
  · intro h
    have hrad : (A - c • (1 : Matrix (Fin 2) (Fin 2) ℂ)).numericalRadius = 0 := by
      refine le_antisymm ((numericalRadius_le_iff le_rfl).mpr fun z hz ↦ ?_)
        (numericalRadius_nonneg _)
      obtain ⟨u, hu, rfl⟩ := mem_numericalRange_iff.mp hz
      have hAu : ⟪u, A.toEuclideanLin u⟫_ℂ = c :=
        Set.mem_singleton_iff.mp (h ▸ mem_numericalRange_iff.mpr ⟨u, hu, rfl⟩)
      have huu : ⟪u, u⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hu, RCLike.ofReal_one, one_pow]
      have hsub : ⟪u, (A - c • (1 : Matrix (Fin 2) (Fin 2) ℂ)).toEuclideanLin u⟫_ℂ = 0 := by
        rw [map_sub, map_smul, toEuclideanLin, toLpLin_one, LinearMap.sub_apply,
          LinearMap.smul_apply, LinearMap.id_apply, inner_sub_right, inner_smul_right, huu,
          mul_one, hAu, sub_self]
      rw [hsub, norm_zero]
    exact sub_eq_zero.mp (numericalRadius_eq_zero_iff.mp hrad)
  · rintro rfl
    rw [numericalRange_eq_image_blochLinear_sphere, blochLinear_eq_zero_iff.mpr ⟨c, rfl⟩]
    have htr : (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)).trace / 2 = c := by
      simp [Matrix.trace]
    ext z
    simp only [Set.mem_image, Metric.mem_sphere, dist_zero_right, LinearMap.zero_apply, add_zero,
      htr, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, hz⟩ ↦ hz.symm, fun hz ↦ ⟨!₂[1, 0, 0],
      norm_eq_one_of_sq (by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp), hz.symm⟩⟩

private lemma inner_diagonal_fin_two (d : Fin 2 → ℂ) (u : EuclideanSpace ℂ (Fin 2)) :
    ⟪u, (diagonal d).toEuclideanLin u⟫_ℂ =
      (‖u 0‖ ^ 2 : ℝ) • d 0 + (‖u 1‖ ^ 2 : ℝ) • d 1 := by
  rw [inner_toEuclideanLin_eq_dotProduct]
  simp only [dotProduct, mulVec_diagonal, Fin.sum_univ_two, Pi.star_apply, Complex.real_smul,
    Complex.ofReal_pow]
  linear_combination d 0 * star_mul_self_eq_norm_sq (u 0) + d 1 * star_mul_self_eq_norm_sq (u 1)

/-- The numerical range of a `2 × 2` complex diagonal matrix `diagonal d` is the closed real line
segment `segment ℝ (d 0) (d 1)`. -/
theorem numericalRange_diagonal_fin_two (d : Fin 2 → ℂ) :
    (diagonal d).numericalRange = segment ℝ (d 0) (d 1) := by
  ext z; rw [mem_numericalRange_iff, segment_eq_image']
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hu_sq := norm_sq_add_norm_sq_of_norm_eq_one hu
    refine ⟨‖u 1‖ ^ 2, ⟨sq_nonneg _, by linarith [sq_nonneg ‖u 0‖]⟩, ?_⟩
    rw [inner_diagonal_fin_two, show ‖u 0‖ ^ 2 = 1 - ‖u 1‖ ^ 2 by linarith]
    simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]; ring
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    let u : EuclideanSpace ℂ (Fin 2) := !₂[(Real.sqrt (1 - t) : ℂ), (Real.sqrt t : ℂ)]
    have hu : ‖u‖ = 1 := norm_eq_one_of_sq <| by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      change ‖(Real.sqrt (1 - t) : ℂ)‖ ^ 2 + ‖(Real.sqrt t : ℂ)‖ ^ 2 = 1
      simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (sub_nonneg.mpr ht1),
        Real.sq_sqrt ht0]; ring
    refine ⟨u, hu, ?_⟩
    rw [inner_diagonal_fin_two]
    change (‖(Real.sqrt (1 - t) : ℂ)‖ ^ 2 : ℝ) • d 0 + (‖(Real.sqrt t : ℂ)‖ ^ 2 : ℝ) • d 1 =
      d 0 + t • (d 1 - d 0)
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (sub_nonneg.mpr ht1),
      Real.sq_sqrt ht0, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]; ring

private lemma diagonal_endpoint_fiber {d : Fin 2 → ℂ} (hd : d 0 ≠ d 1) (i : Fin 2) :
    ((diagonal d).numericalRangeProjFiber (d i)).encard = 1 ∧
      ∀ u : EuclideanSpace ℂ (Fin 2), ‖u‖ = 1 →
        ⟪u, (diagonal d).toEuclideanLin u⟫_ℂ = d i → (diagonal d) *ᵥ u.ofLp = d i • u.ofLp := by
  have hchar (u : EuclideanSpace ℂ (Fin 2)) (hu : ‖u‖ = 1)
      (hval : ⟪u, (diagonal d).toEuclideanLin u⟫_ℂ = d i) : u (1 - i) = 0 := by
    have hu_sq_c : (‖u 0‖ ^ 2 : ℂ) + (‖u 1‖ ^ 2 : ℂ) = 1 := by
      exact_mod_cast norm_sq_add_norm_sq_of_norm_eq_one hu
    rw [inner_diagonal_fin_two] at hval
    simp only [Complex.real_smul, Complex.ofReal_pow] at hval
    fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] at hval ⊢
    · have hsub : (‖u 1‖ ^ 2 : ℂ) * (d 1 - d 0) = 0 := by
        linear_combination hval - hu_sq_c * d 0
      have h1 : (‖u 1‖ ^ 2 : ℂ) = 0 := (mul_eq_zero.mp hsub).resolve_right (sub_ne_zero.mpr hd.symm)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by exact_mod_cast h1))
    · have hsub : (‖u 0‖ ^ 2 : ℂ) * (d 0 - d 1) = 0 := by
        linear_combination hval - hu_sq_c * d 1
      have h0 : (‖u 0‖ ^ 2 : ℂ) = 0 := (mul_eq_zero.mp hsub).resolve_right (sub_ne_zero.mpr hd)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by exact_mod_cast h0))
  let ei : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single i 1
  have hei : ‖ei‖ = 1 := by simp [ei]
  have hei0 : ei ≠ 0 := ne_zero_of_norm_eq_one hei
  have hfib : (diagonal d).numericalRangeProjFiber (d i) = {Projectivization.mk ℂ ei hei0} := by
    ext p; simp only [mem_numericalRangeProjFiber_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨u, hu0, hu, rfl, hval⟩
      have hzero := hchar u hu hval
      refine (Projectivization.mk_eq_mk_iff' ℂ u ei hu0 hei0).mpr ⟨u i, ?_⟩
      ext j; fin_cases i <;> fin_cases j <;>
        dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] at hzero ⊢
      · simp [ei]
      · simp only [sub_zero] at hzero; simp [ei, hzero]
      · simp only [sub_self] at hzero; simp [ei, hzero]
      · simp [ei]
    · rintro rfl
      refine ⟨ei, hei0, hei, rfl, ?_⟩
      rw [inner_diagonal_fin_two]; fin_cases i <;> simp [ei]
  refine ⟨by rw [hfib, Set.encard_singleton], fun u hu hval ↦ ?_⟩
  have hzero := hchar u hu hval
  ext j; fin_cases i <;> fin_cases j <;>
    dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] at hzero ⊢
  · simp [mulVec_diagonal]
  · simp only [sub_zero] at hzero; simp [mulVec_diagonal, hzero]
  · simp only [sub_self] at hzero; simp [mulVec_diagonal, hzero]
  · simp [mulVec_diagonal]

private lemma not_countable_diagonal_openSegment_fiber {d : Fin 2 → ℂ} {z : ℂ}
    (hz : z ∈ openSegment ℝ (d 0) (d 1)) :
    ¬ ((diagonal d).numericalRangeProjFiber z).Countable := by
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hz
  have hsb_ne : (Real.sqrt b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hb).ne'
  have hsa_ne : (Real.sqrt a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ha).ne'
  let f : ℝ → Projectivization ℂ (EuclideanSpace ℂ (Fin 2)) := fun θ ↦
    Projectivization.mk ℂ !₂[Complex.exp (Complex.I * θ) * (Real.sqrt a : ℂ), (Real.sqrt b : ℂ)]
      fun h0 ↦ hsb_ne (congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) h0)
  have hf_mem : Set.MapsTo f (Set.Ioo (0 : ℝ) Real.pi)
      ((diagonal d).numericalRangeProjFiber z) := by
    intro θ _
    let u : EuclideanSpace ℂ (Fin 2) :=
      !₂[Complex.exp (Complex.I * θ) * (Real.sqrt a : ℂ), (Real.sqrt b : ℂ)]
    have hexp : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
      rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
    have hu : ‖u‖ = 1 := norm_eq_one_of_sq <| by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      change ‖Complex.exp (Complex.I * θ) * (Real.sqrt a : ℂ)‖ ^ 2 + ‖(Real.sqrt b : ℂ)‖ ^ 2 = 1
      rw [norm_mul, hexp, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, sq_abs, sq_abs, Real.sq_sqrt ha.le, Real.sq_sqrt hb.le, hab]
    refine ⟨u, ne_zero_of_norm_eq_one hu, hu, rfl, ?_⟩
    rw [inner_diagonal_fin_two]
    change (‖Complex.exp (Complex.I * θ) * (Real.sqrt a : ℂ)‖ ^ 2 : ℝ) • d 0 +
      (‖(Real.sqrt b : ℂ)‖ ^ 2 : ℝ) • d 1 = z
    rw [norm_mul, hexp, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs, Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
    exact hcomb
  have hf_inj : Set.InjOn f (Set.Ioo (0 : ℝ) Real.pi) := by
    intro θ₁ hθ₁ θ₂ hθ₂ hfeq
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp hfeq
    have hc1 : c * (Real.sqrt b : ℂ) = (Real.sqrt b : ℂ) :=
      congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) hc
    have hc_one : c = 1 := mul_right_cancel₀ hsb_ne (hc1.trans (one_mul _).symm)
    have hc0 : Complex.exp (Complex.I * θ₂) * (Real.sqrt a : ℂ) =
        Complex.exp (Complex.I * θ₁) * (Real.sqrt a : ℂ) := by
      simpa [hc_one] using congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) hc
    have hcos : Real.cos θ₂ = Real.cos θ₁ := by
      have hre := congrArg Complex.re (mul_right_cancel₀ hsa_ne hc0)
      simpa [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re] using hre
    exact (Real.strictAntiOn_cos.injOn (Ioo_subset_Icc_self hθ₂)
      (Ioo_subset_Icc_self hθ₁) hcos).symm
  intro hcount
  have hinj : Function.Injective fun x : Set.Ioo (0 : ℝ) Real.pi ↦
      (⟨f x.val, hf_mem x.property⟩ : (diagonal d).numericalRangeProjFiber z) :=
    fun x y h ↦ Subtype.ext (hf_inj x.property y.property (congrArg Subtype.val h))
  have : Countable ((diagonal d).numericalRangeProjFiber z) := hcount.to_subtype
  have hIoo : (Set.Ioo (0 : ℝ) Real.pi).Countable := Set.countable_coe_iff.mp hinj.countable
  rw [Cardinal.Real.Ioo_countable_iff] at hIoo
  linarith [Real.pi_pos]

/-- **Normal $2 \times 2$ Classification**: if `A : Matrix (Fin 2) (Fin 2) ℂ` is normal and not a
scalar multiple of the identity, then there exist distinct eigenvalues `μ₀ ≠ μ₁` such that:
1. `A.numericalRange = segment ℝ μ₀ μ₁`;
2. each endpoint `μᵢ` has a unique projective preimage (`encard = 1`), whose unit representatives
   are eigenvectors of `A`;
3. every point `z ∈ openSegment ℝ μ₀ μ₁` has an uncountable projective fiber. -/
theorem exists_distinct_numericalRange_eq_segment_of_isStarNormal
    {A : Matrix (Fin 2) (Fin 2) ℂ} [IsStarNormal A]
    (hns : ∀ c : ℂ, A ≠ c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :
    ∃ μ₀ μ₁ : ℂ, μ₀ ≠ μ₁ ∧
      A.numericalRange = segment ℝ μ₀ μ₁ ∧
      (A.numericalRangeProjFiber μ₀).encard = 1 ∧
      (A.numericalRangeProjFiber μ₁).encard = 1 ∧
      (∀ u : EuclideanSpace ℂ (Fin 2), ‖u‖ = 1 →
        ⟪u, A.toEuclideanLin u⟫_ℂ = μ₀ → A *ᵥ u.ofLp = μ₀ • u.ofLp) ∧
      (∀ u : EuclideanSpace ℂ (Fin 2), ‖u‖ = 1 →
        ⟪u, A.toEuclideanLin u⟫_ℂ = μ₁ → A *ᵥ u.ofLp = μ₁ • u.ofLp) ∧
      ∀ z ∈ openSegment ℝ μ₀ μ₁, ¬ (A.numericalRangeProjFiber z).Countable := by
  obtain ⟨U, hU, d, hd⟩ := exists_mem_unitaryGroup_star_mul_mul_eq_diagonal A
  have hd_ne : d 0 ≠ d 1 := diagonal_ne_of_not_scalar hU hd hns
  have hW : A.numericalRange = segment ℝ (d 0) (d 1) := by
    rw [← numericalRange_conjTranspose_mul_mul_unitary hU A, ← star_eq_conjTranspose, hd,
      numericalRange_diagonal_fin_two]
  have heig (i : Fin 2) (u : EuclideanSpace ℂ (Fin 2)) (hu : ‖u‖ = 1)
      (hval : ⟪u, A.toEuclideanLin u⟫_ℂ = d i) : A *ᵥ u.ofLp = d i • u.ofLp := by
    let v := (star U).toEuclideanLin u
    have hv : ‖v‖ = 1 := by rw [norm_toEuclideanLin_unitary (Unitary.star_mem hU), hu]
    have hUv : U.toEuclideanLin v = u := unitary_mul_star_toEuclideanLin hU u
    have hDv : diagonal d *ᵥ v.ofLp = d i • v.ofLp :=
      (diagonal_endpoint_fiber hd_ne i).2 v hv
        (by rw [← hd, inner_conj_unitary_apply, hUv]; exact hval)
    have hAU : A * U = U * diagonal d := by
      calc A * U = (U * star U) * (A * U) := by rw [mem_unitaryGroup_iff.mp hU, Matrix.one_mul]
        _ = U * diagonal d := by simp only [Matrix.mul_assoc, ← hd]
    have hUv_of : U *ᵥ v.ofLp = u.ofLp := congrArg WithLp.ofLp hUv
    calc A *ᵥ u.ofLp = (A * U) *ᵥ v.ofLp := by rw [← hUv_of, mulVec_mulVec]
      _ = U *ᵥ (diagonal d *ᵥ v.ofLp) := by rw [hAU, ← mulVec_mulVec]
      _ = d i • u.ofLp := by rw [hDv, mulVec_smul, hUv_of]
  refine ⟨d 0, d 1, hd_ne, hW, ?_, ?_, heig 0, heig 1, fun z hz ↦ ?_⟩
  · rw [← encard_numericalRangeProjFiber_conj_unitary hU A, hd]
    exact (diagonal_endpoint_fiber hd_ne 0).1
  · rw [← encard_numericalRangeProjFiber_conj_unitary hU A, hd]
    exact (diagonal_endpoint_fiber hd_ne 1).1
  · rw [← countable_numericalRangeProjFiber_conj_unitary hU A, hd]
    exact not_countable_diagonal_openSegment_fiber hz

end NormalClassification

/-! ### Non-Normal $2 \times 2$ Matrices: Elliptical Range and Tsing's Preimage Theorem -/

section NonNormalGeometry

private lemma blochLinear_surjective_of_upperTriangular {T : Matrix (Fin 2) (Fin 2) ℂ}
    (hT : T.IsUpperTriangular) (h01 : T 0 1 ≠ 0) :
    Function.Surjective (blochLinear T) := by
  have h10 : T 1 0 = 0 := hT (show (0 : Fin 2) < 1 by decide)
  intro w
  let q : ℂ := 2 * w / T 0 1
  refine ⟨!₂[0, q.re, q.im], ?_⟩
  rw [blochLinear_apply]
  change (0 : ℂ) * _ + (q.re : ℂ) * ((T 0 1 + T 1 0) / 2) +
    (q.im : ℂ) * (Complex.I * (T 0 1 - T 1 0) / 2) = w
  rw [h10, zero_mul, zero_add, add_zero, sub_zero]
  calc (q.re : ℂ) * (T 0 1 / 2) + (q.im : ℂ) * (Complex.I * T 0 1 / 2)
      = ((q.re : ℂ) + (q.im : ℂ) * Complex.I) * (T 0 1 / 2) := by ring
    _ = q * (T 0 1 / 2) := by rw [Complex.re_add_im q]
    _ = w := by simp only [q]; field_simp [h01]

private lemma affineEquiv_toHomeomorph (e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] ℂ) :
    ∃ h : EuclideanSpace ℝ (Fin 2) ≃ₜ ℂ, ∀ x, h x = e x := by
  refine ⟨e.linear.toContinuousLinearEquiv.toHomeomorph.trans (Homeomorph.addLeft (e 0)),
    fun x ↦ ?_⟩
  change e 0 + e.linear x = e x
  simpa [vadd_eq_add, add_comm] using (e.map_vadd (0 : EuclideanSpace ℝ (Fin 2)) x).symm

private lemma affine_sphere_model_of_surjective {L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℂ}
    (hL : Function.Surjective L) (c₀ : ℂ) :
    ∃ e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] ℂ,
      (fun r : EuclideanSpace ℝ (Fin 3) ↦ c₀ + L r) '' Metric.sphere 0 1 =
        e '' Metric.closedBall 0 1 ∧
      ∀ z : ℂ,
        {r : EuclideanSpace ℝ (Fin 3) | ‖r‖ = 1 ∧ c₀ + L r = z}.encard =
          {t : ℝ | t ^ 2 = 1 - ‖e.symm z‖ ^ 2}.encard := by
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := LinearMap.ker L
  have hfin3 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp [finrank_euclideanSpace]
  have hfinC : Module.finrank ℝ ℂ = 2 := by
    simpa using Module.finrank_eq_card_basis Complex.basisOneI
  have hfinK : Module.finrank ℝ K = 1 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker L
    rw [LinearMap.range_eq_top.mpr hL, finrank_top ℝ ℂ, hfinC, hfin3] at hrk
    change Module.finrank ℝ (LinearMap.ker L) = 1; omega
  have hfinKp : Module.finrank ℝ Kᗮ = 2 := by
    have hsum := K.finrank_add_finrank_orthogonal; rw [hfinK, hfin3] at hsum; omega
  let bK : OrthonormalBasis (Fin 1) ℝ K :=
    (stdOrthonormalBasis ℝ K).reindex (Fintype.equivFinOfCardEq (by simp [hfinK]))
  let bKp : OrthonormalBasis (Fin 2) ℝ Kᗮ :=
    (stdOrthonormalBasis ℝ Kᗮ).reindex (Fintype.equivFinOfCardEq (by simp [hfinKp]))
  let w : EuclideanSpace ℝ (Fin 3) := (bK 0 : EuclideanSpace ℝ (Fin 3))
  have hw_mem : w ∈ K := (bK 0).property
  have hw_L : L w = 0 := LinearMap.mem_ker.mp hw_mem
  have hw_norm : ‖w‖ = 1 := bK.norm_eq_one 0
  let ι : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] Kᗮ := bKp.repr.symm
  let M : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℂ :=
    L.comp (Kᗮ.subtype.comp ι.toLinearEquiv.toLinearMap)
  have hM_inj : Function.Injective M := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    have hmem : (ι x : EuclideanSpace ℝ (Fin 3)) ∈ (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) :=
      K.inf_orthogonal_eq_bot ▸ ⟨LinearMap.mem_ker.mpr hx, (ι x).property⟩
    have h0 : (ι x : EuclideanSpace ℝ (Fin 3)) = 0 := (Submodule.mem_bot ℝ).mp hmem
    exact ι.injective (Subtype.ext (by simpa using h0))
  have hM_bij : Function.Bijective M :=
    ⟨hM_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [finrank_euclideanSpace, hfinC])).mp hM_inj⟩
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] ℂ :=
    (LinearEquiv.ofBijective M hM_bij).toAffineEquiv.trans (AffineEquiv.vaddConst ℝ c₀)
  have he_apply (x : EuclideanSpace ℝ (Fin 2)) : e x = c₀ + L (ι x : EuclideanSpace ℝ (Fin 3)) := by
    simp [e, M, vadd_eq_add, add_comm]
  have h_norm_sq (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
      ‖(ι x : EuclideanSpace ℝ (Fin 3)) + t • w‖ ^ 2 = ‖x‖ ^ 2 + t ^ 2 := by
    have horth : ⟪(ι x : EuclideanSpace ℝ (Fin 3)), w⟫_ℝ = 0 :=
      Submodule.inner_left_of_mem_orthogonal hw_mem (ι x).property
    rw [norm_add_sq_real, inner_smul_right, horth, mul_zero, mul_zero, add_zero, norm_smul,
      hw_norm, mul_one, Real.norm_eq_abs, sq_abs, show ‖(ι x : EuclideanSpace ℝ (Fin 3))‖ = ‖x‖ from
        ι.norm_map x]
  have h_decomp (r : EuclideanSpace ℝ (Fin 3)) :
      ∃ x : EuclideanSpace ℝ (Fin 2), ∃ t : ℝ, r = (ι x : EuclideanSpace ℝ (Fin 3)) + t • w := by
    have hmem : r - ⟪w, r⟫_ℝ • w ∈ Kᗮ := by
      rw [Submodule.mem_orthogonal]; intro u hu
      have heq : Submodule.span ℝ {w} = K := Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw_mem))
        (by rw [finrank_span_singleton (ne_zero_of_norm_eq_one hw_norm), hfinK])
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (heq ▸ hu)
      rw [inner_sub_right, inner_smul_left, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, hw_norm, one_pow, mul_one]; simp
    exact ⟨ι.symm ⟨r - ⟪w, r⟫_ℝ • w, hmem⟩, ⟪w, r⟫_ℝ, by simp⟩
  have h_encard (z : ℂ) :
      {r : EuclideanSpace ℝ (Fin 3) | ‖r‖ = 1 ∧ c₀ + L r = z}.encard =
        {t : ℝ | t ^ 2 = 1 - ‖e.symm z‖ ^ 2}.encard := by
    let g : ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun t ↦ (ι (e.symm z) : EuclideanSpace ℝ (Fin 3)) + t • w
    have hg_inj : Function.Injective g := fun t₁ t₂ h ↦ sub_eq_zero.mp <|
      (smul_eq_zero.mp (by rw [sub_smul]; exact sub_eq_zero.mpr (add_left_cancel h))).resolve_right
        (ne_zero_of_norm_eq_one hw_norm)
    rw [← hg_inj.encard_image]; congr 1; ext r
    simp only [Set.mem_ofPred_eq, Set.mem_image, g]
    constructor
    · rintro ⟨hr, hval⟩
      obtain ⟨x, t, rfl⟩ := h_decomp r
      have hLx : c₀ + L (ι x : EuclideanSpace ℝ (Fin 3)) = z := by
        simpa [map_add, map_smul, hw_L] using hval
      have hx : x = e.symm z := e.injective (by rw [he_apply, hLx, e.apply_symm_apply])
      subst hx
      exact ⟨t, by have hsq := h_norm_sq (e.symm z) t; rw [hr, one_pow] at hsq; linarith, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨norm_eq_one_of_sq (by rw [h_norm_sq, ht]; ring),
        by rw [map_add, map_smul, hw_L, smul_zero, add_zero, ← he_apply, e.apply_symm_apply]⟩
  refine ⟨e, ?_, h_encard⟩
  ext z; simp only [Set.mem_image, Metric.mem_sphere, Metric.mem_closedBall, dist_zero_right]
  constructor
  · rintro ⟨r, hr, hval⟩
    have hne : {t : ℝ | t ^ 2 = 1 - ‖e.symm z‖ ^ 2}.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have h0 : ({r : EuclideanSpace ℝ (Fin 3) | ‖r‖ = 1 ∧ c₀ + L r = z}).encard = 0 := by
        rw [h_encard z, hempty, Set.encard_empty]
      exact (Set.encard_ne_zero.mpr ⟨r, by simp [hr, hval]⟩) h0
    obtain ⟨t, ht⟩ := hne
    rw [Set.mem_ofPred_eq] at ht
    exact ⟨e.symm z, by nlinarith [sq_nonneg t, norm_nonneg (e.symm z)], e.apply_symm_apply z⟩
  · rintro ⟨x, hx, rfl⟩
    have hnn : 0 ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
    exact ⟨(ι x : EuclideanSpace ℝ (Fin 3)) + Real.sqrt (1 - ‖x‖ ^ 2) • w,
      norm_eq_one_of_sq (by rw [h_norm_sq, Real.sq_sqrt hnn]; ring),
      by rw [map_add, map_smul, hw_L, smul_zero, add_zero, he_apply]⟩

private lemma exists_nonnormal_bloch_model {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : ¬ IsStarNormal A) :
    ∃ e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] ℂ,
      A.numericalRange = e '' Metric.closedBall 0 1 ∧
      interior A.numericalRange = e '' Metric.ball 0 1 ∧
      frontier A.numericalRange = e '' Metric.sphere 0 1 ∧
      ∀ z : ℂ, (A.numericalRangeProjFiber z).encard =
        {t : ℝ | t ^ 2 = 1 - ‖e.symm z‖ ^ 2}.encard := by
  obtain ⟨U, hU, hT_tri⟩ := exists_mem_unitaryGroup_isUpperTriangular A
  let T : Matrix (Fin 2) (Fin 2) ℂ := star U * A * U
  have hT_nn : ¬ IsStarNormal T := fun h ↦ hA ((isStarNormal_conj_unitary_iff hU A).mp h)
  have h01 : T 0 1 ≠ 0 := fun h01 ↦ hT_nn <| by
    have h10 : T 1 0 = 0 := hT_tri (show (0 : Fin 2) < 1 by decide)
    have hdiag : T = diagonal (fun i ↦ T i i) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h10]
    rw [hdiag, isStarNormal_iff, commute_iff_eq, star_eq_conjTranspose]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  obtain ⟨e, hW_T, hcard_T⟩ :=
    affine_sphere_model_of_surjective (blochLinear_surjective_of_upperTriangular hT_tri h01)
      (T.trace / 2)
  have hW_A : A.numericalRange = e '' Metric.closedBall 0 1 := by
    rw [← numericalRange_conjTranspose_mul_mul_unitary hU A, ← star_eq_conjTranspose,
      numericalRange_eq_image_blochLinear_sphere T, hW_T]
  obtain ⟨h, hh⟩ := affineEquiv_toHomeomorph e
  have himg (s : Set (EuclideanSpace ℝ (Fin 2))) : h '' s = e '' s := by ext z; simp [hh]
  refine ⟨e, hW_A, ?_, ?_, fun z ↦ ?_⟩
  · rw [hW_A, ← himg, ← h.image_interior, interior_closedBall (0 : EuclideanSpace ℝ (Fin 2))
      one_ne_zero, himg]
  · rw [hW_A, ← himg, ← h.image_frontier, frontier_closedBall (0 : EuclideanSpace ℝ (Fin 2))
      one_ne_zero, himg]
  · rw [← encard_numericalRangeProjFiber_conj_unitary hU A z,
      encard_numericalRangeProjFiber_eq_bloch_fiber T z]
    exact hcard_T z

/-- **Elliptical Range Theorem**: if `A : Matrix (Fin 2) (Fin 2) ℂ` is not normal, then there
exists an invertible real affine equivalence `e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] ℂ` mapping the
closed unit disk `closedBall 0 1`, open unit disk `ball 0 1`, and unit circle `sphere 0 1` onto
`A.numericalRange`, `interior A.numericalRange`, and `frontier A.numericalRange`, respectively. -/
theorem numericalRange_eq_image_affine_closedBall_of_not_isStarNormal
    {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : ¬ IsStarNormal A) :
    ∃ e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] ℂ,
      A.numericalRange = e '' Metric.closedBall 0 1 ∧
      interior A.numericalRange = e '' Metric.ball 0 1 ∧
      frontier A.numericalRange = e '' Metric.sphere 0 1 := by
  obtain ⟨e, hW, hint, hfr, _⟩ := exists_nonnormal_bloch_model hA; exact ⟨e, hW, hint, hfr⟩

/-- For any non-normal `2 × 2` complex matrix `A`, the `ℝ`-linear map `blochLinear A` is
surjective onto `ℂ`. -/
theorem blochLinear_surjective_of_not_isStarNormal {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : ¬ IsStarNormal A) : Function.Surjective (blochLinear A) := by
  obtain ⟨e, hW, _, _⟩ := numericalRange_eq_image_affine_closedBall_of_not_isStarNormal hA
  intro w
  let v : EuclideanSpace ℝ (Fin 2) := e.linear.symm w
  let s : ℝ := (1 + ‖v‖)⁻¹
  have hs_pos : 0 < s := inv_pos.mpr (by linarith [norm_nonneg v])
  have h0_mem : e 0 ∈ A.numericalRange := hW ▸ ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩
  have hsv_mem : e (s • v) ∈ A.numericalRange := hW ▸ ⟨s • v, by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hs_pos.le,
      inv_mul_le_iff₀ (by linarith [norm_nonneg v]), mul_one]; linarith, rfl⟩
  rw [numericalRange_eq_image_blochLinear_sphere] at h0_mem hsv_mem
  obtain ⟨r₁, _, hr₁⟩ := h0_mem; obtain ⟨r₂, _, hr₂⟩ := hsv_mem
  have he_sv : e (s • v) - e 0 = s • w := by
    have h := e.map_vadd (0 : EuclideanSpace ℝ (Fin 2)) (s • v)
    simp only [vadd_eq_add, add_zero, map_smul] at h
    rw [h, add_sub_cancel_right]; simp [v]
  refine ⟨s⁻¹ • (r₂ - r₁), ?_⟩
  rw [map_smul, map_sub, show blochLinear A r₂ - blochLinear A r₁ = s • w by
    rw [← he_sv, ← hr₁, ← hr₂]; ring, inv_smul_smul₀ hs_pos.ne']

/-- For any non-normal `2 × 2` complex matrix `A`, the kernel of `blochLinear A` is
one-dimensional over `ℝ`. -/
theorem finrank_ker_blochLinear_of_not_isStarNormal {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : ¬ IsStarNormal A) : Module.finrank ℝ (LinearMap.ker (blochLinear A)) = 1 := by
  have hrk := LinearMap.finrank_range_add_finrank_ker (blochLinear A)
  have hfin3 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp [finrank_euclideanSpace]
  have hfinC : Module.finrank ℝ ℂ = 2 := by
    simpa using Module.finrank_eq_card_basis Complex.basisOneI
  rw [LinearMap.range_eq_top.mpr (blochLinear_surjective_of_not_isStarNormal hA), finrank_top ℝ ℂ,
    hfinC, hfin3] at hrk; omega

/-- The numerical range of a non-normal `2 × 2` complex matrix has nonempty interior. -/
theorem interior_numericalRange_nonempty_of_not_isStarNormal {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : ¬ IsStarNormal A) : (interior A.numericalRange).Nonempty := by
  obtain ⟨e, _, hint, _⟩ := numericalRange_eq_image_affine_closedBall_of_not_isStarNormal hA
  exact hint ▸ ⟨e 0, 0, Metric.mem_ball_self zero_lt_one, rfl⟩

/-- The numerical range of a non-normal `2 × 2` complex matrix has nonempty frontier. -/
theorem frontier_numericalRange_nonempty_of_not_isStarNormal {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : ¬ IsStarNormal A) : (frontier A.numericalRange).Nonempty := by
  obtain ⟨e, _, _, hfr⟩ := numericalRange_eq_image_affine_closedBall_of_not_isStarNormal hA
  refine hfr ▸ ⟨e !₂[1, 0], !₂[1, 0], ?_, rfl⟩
  rw [Metric.mem_sphere, dist_zero_right]
  exact norm_eq_one_of_sq (by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp)

/-- **Tsing's Preimage Cardinality Theorem (boundary case)**: for a non-normal `2 × 2` complex
matrix `A` and any boundary point `z ∈ frontier A.numericalRange`, the projective fiber
`A.numericalRangeProjFiber z` has cardinality `1`. -/
theorem encard_numericalRangeProjFiber_eq_one_of_mem_frontier {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : ¬ IsStarNormal A) {z : ℂ} (hz : z ∈ frontier A.numericalRange) :
    (A.numericalRangeProjFiber z).encard = 1 := by
  obtain ⟨e, _, _, hfr, hcard⟩ := exists_nonnormal_bloch_model hA
  obtain ⟨x, hx, rfl⟩ := hfr ▸ hz
  rw [Metric.mem_sphere, dist_zero_right] at hx
  rw [hcard, e.symm_apply_apply, hx, one_pow, sub_self,
    show {t : ℝ | t ^ 2 = 0} = {0} by ext t; simp, Set.encard_singleton]

/-- For a non-normal `2 × 2` complex matrix `A` and any boundary point
`z ∈ frontier A.numericalRange`, any two unit vectors with quadratic form value `z` are unimodular
scalar multiples of one another. -/
theorem exists_norm_one_smul_eq_of_mem_frontier {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : ¬ IsStarNormal A) {z : ℂ} (hz : z ∈ frontier A.numericalRange)
    {u v : EuclideanSpace ℂ (Fin 2)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hAu : ⟪u, A.toEuclideanLin u⟫_ℂ = z) (hAv : ⟪v, A.toEuclideanLin v⟫_ℂ = z) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ v = c • u := by
  have hsub := Set.encard_le_one_iff_subsingleton.mp
    (encard_numericalRangeProjFiber_eq_one_of_mem_frontier hA hz).le
  have hu0 := ne_zero_of_norm_eq_one hu; have hv0 := ne_zero_of_norm_eq_one hv
  exact (projectivization_mk_eq_mk_iff_exists_norm_one hu hv hu0 hv0).mp <|
    hsub ((mk_mem_numericalRangeProjFiber_iff hu hu0).mpr hAu)
      ((mk_mem_numericalRangeProjFiber_iff hv hv0).mpr hAv)

/-- **Tsing's Preimage Cardinality Theorem (interior case)**: for a non-normal `2 × 2` complex
matrix `A` and any interior point `z ∈ interior A.numericalRange`, the projective fiber
`A.numericalRangeProjFiber z` has cardinality `2`. -/
theorem encard_numericalRangeProjFiber_eq_two_of_mem_interior {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : ¬ IsStarNormal A) {z : ℂ} (hz : z ∈ interior A.numericalRange) :
    (A.numericalRangeProjFiber z).encard = 2 := by
  obtain ⟨e, _, hint, _, hcard⟩ := exists_nonnormal_bloch_model hA
  obtain ⟨x, hx, rfl⟩ := hint ▸ hz
  rw [Metric.mem_ball, dist_zero_right] at hx
  rw [hcard, e.symm_apply_apply]
  have hpos : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  let s : ℝ := Real.sqrt (1 - ‖x‖ ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
  have hset : {t : ℝ | t ^ 2 = 1 - ‖x‖ ^ 2} = {s, -s} := by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [← Real.sq_sqrt hpos.le, sq_eq_sq_iff_eq_or_eq_neg]
  rw [hset, Set.encard_pair (by linarith)]

/-- For a non-normal `2 × 2` complex matrix `A` and any interior point
`z ∈ interior A.numericalRange`, there exist two linearly independent unit vectors `u, v` with
`⟪u, A u⟫_ℂ = ⟪v, A v⟫_ℂ = z`. -/
theorem exists_linearIndependent_unit_of_mem_interior {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : ¬ IsStarNormal A) {z : ℂ} (hz : z ∈ interior A.numericalRange) :
    ∃ u v : EuclideanSpace ℂ (Fin 2),
      ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
      ⟪u, A.toEuclideanLin u⟫_ℂ = z ∧ ⟪v, A.toEuclideanLin v⟫_ℂ = z ∧
      LinearIndependent ℂ ![u, v] := by
  have hnt : (A.numericalRangeProjFiber z).Nontrivial :=
    Set.one_lt_encard_iff_nontrivial.mp
      (by rw [encard_numericalRangeProjFiber_eq_two_of_mem_interior hA hz]; decide)
  obtain ⟨_, ⟨u, hu0, hu, rfl, hAu⟩, _, ⟨v, hv0, hv, rfl, hAv⟩, hpq⟩ := hnt
  refine ⟨u, v, hu, hv, hAu, hAv, Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_⟩
  have hsum : g 0 • u + g 1 • v = 0 := by simpa [Fin.sum_univ_two] using hg
  have h1 : g 1 = 0 := by
    by_contra hg1
    apply hpq
    refine ((Projectivization.mk_eq_mk_iff' ℂ v u hv0 hu0).mpr ⟨-(g 1)⁻¹ * g 0, ?_⟩).symm
    have hsub : g 1 • v = -(g 0 • u) := eq_neg_of_add_eq_zero_right hsum
    calc (-(g 1)⁻¹ * g 0) • u = (g 1)⁻¹ • (-(g 0 • u)) := by
          rw [smul_neg, smul_smul, neg_mul, neg_smul]
      _ = (g 1)⁻¹ • (g 1 • v) := by rw [hsub]
      _ = v := inv_smul_smul₀ hg1 v
  have h0 : g 0 = 0 := by
    rw [h1, zero_smul, add_zero] at hsum; exact (smul_eq_zero.mp hsum).resolve_right hu0
  intro i; fin_cases i <;> assumption

end NonNormalGeometry

/-! ### Rigidity and Non-Normality Corollaries -/

section RigidityCorollaries

private lemma countable_projFiber_of_not_isStarNormal {B : Matrix (Fin 2) (Fin 2) ℂ}
    (hB : ¬ IsStarNormal B) (w : ℂ) : (B.numericalRangeProjFiber w).Countable := by
  by_cases hw : w ∈ B.numericalRange
  · by_cases hi : w ∈ interior B.numericalRange
    · exact (Set.finite_of_encard_eq_coe
        (encard_numericalRangeProjFiber_eq_two_of_mem_interior hB hi)).countable
    · have hfr : w ∈ frontier B.numericalRange := ⟨subset_closure hw, hi⟩
      exact (Set.finite_of_encard_eq_coe
        (encard_numericalRangeProjFiber_eq_one_of_mem_frontier hB hfr)).countable
  · have hemp : B.numericalRangeProjFiber w = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦
        hw (mem_numericalRange_iff_nonempty_projFiber.mpr ⟨p, hp⟩)
    rw [hemp]; exact Set.countable_empty

private lemma projFiber_subset_of_factorsThrough {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hAB : ∀ u v : EuclideanSpace ℂ (Fin 2), ‖u‖ = 1 → ‖v‖ = 1 →
      ⟪u, A.toEuclideanLin u⟫_ℂ = ⟪v, A.toEuclideanLin v⟫_ℂ →
      ⟪u, B.toEuclideanLin u⟫_ℂ = ⟪v, B.toEuclideanLin v⟫_ℂ)
    {u₀ : EuclideanSpace ℂ (Fin 2)} (hu₀ : ‖u₀‖ = 1) :
    A.numericalRangeProjFiber ⟪u₀, A.toEuclideanLin u₀⟫_ℂ ⊆
      B.numericalRangeProjFiber ⟪u₀, B.toEuclideanLin u₀⟫_ℂ := by
  rintro _ ⟨u, hu0, hu, rfl, hAu⟩; exact ⟨u, hu0, hu, rfl, hAB u u₀ hu hu₀ hAu⟩

/-- **Normality preservation under quadratic-form factorization**: if `A : Matrix (Fin 2) (Fin 2) ℂ`
is normal and the quadratic form of `B` factors through that of `A` on the unit sphere, then `B`
is also normal. -/
theorem isStarNormal_of_factorsThrough_isStarNormal_fin_two
    {A B : Matrix (Fin 2) (Fin 2) ℂ} [IsStarNormal A]
    (hAB : ∀ u v : EuclideanSpace ℂ (Fin 2), ‖u‖ = 1 → ‖v‖ = 1 →
      ⟪u, A.toEuclideanLin u⟫_ℂ = ⟪v, A.toEuclideanLin v⟫_ℂ →
      ⟪u, B.toEuclideanLin u⟫_ℂ = ⟪v, B.toEuclideanLin v⟫_ℂ) :
    IsStarNormal B := by
  by_cases hsc : ∃ c : ℂ, A = c • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  · obtain ⟨c, hc⟩ := hsc
    let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    have hAc : A.numericalRange = {c} := numericalRange_eq_singleton_iff.mpr hc
    have hB_eq : B = ⟪e₀, B.toEuclideanLin e₀⟫_ℂ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      refine numericalRange_eq_singleton_iff.mp ?_
      ext w; simp only [mem_numericalRange_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨u, hu, hwu⟩ ↦ ?_, fun hw ↦ ⟨e₀, he₀, hw.symm⟩⟩
      have hAu : ⟪u, A.toEuclideanLin u⟫_ℂ = c :=
        Set.mem_singleton_iff.mp (hAc ▸ mem_numericalRange_iff.mpr ⟨u, hu, rfl⟩)
      have hAe : ⟪e₀, A.toEuclideanLin e₀⟫_ℂ = c :=
        Set.mem_singleton_iff.mp (hAc ▸ mem_numericalRange_iff.mpr ⟨e₀, he₀, rfl⟩)
      exact hwu.symm.trans (hAB u e₀ hu he₀ (hAu.trans hAe.symm))
    rw [hB_eq, isStarNormal_iff, commute_iff_eq, star_eq_conjTranspose]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  · push Not at hsc
    by_contra hBn
    obtain ⟨μ₀, μ₁, _, hWA, _, _, _, _, hunc⟩ :=
      exists_distinct_numericalRange_eq_segment_of_isStarNormal hsc
    let z : ℂ := (1 / 2 : ℝ) • μ₀ + (1 / 2 : ℝ) • μ₁
    have hz_open : z ∈ openSegment ℝ μ₀ μ₁ :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    obtain ⟨u₀, hu₀, hAu₀⟩ := mem_numericalRange_iff.mp
      (hWA.symm ▸ openSegment_subset_segment ℝ μ₀ μ₁ hz_open)
    have hsub : A.numericalRangeProjFiber z ⊆
        B.numericalRangeProjFiber ⟪u₀, B.toEuclideanLin u₀⟫_ℂ :=
      hAu₀ ▸ projFiber_subset_of_factorsThrough hAB hu₀
    exact hunc z hz_open ((countable_projFiber_of_not_isStarNormal hBn _).mono hsub)

/-- **Commutativity rigidity under quadratic-form factorization**: if `A : Matrix (Fin 2) (Fin 2) ℂ`
is normal and the quadratic form of `B` factors through that of `A` on the unit sphere, then `A`
and `B` commute (and hence are simultaneously unitarily diagonalizable). -/
theorem commute_of_factorsThrough_isStarNormal_fin_two
    {A B : Matrix (Fin 2) (Fin 2) ℂ} [IsStarNormal A]
    (hAB : ∀ u v : EuclideanSpace ℂ (Fin 2), ‖u‖ = 1 → ‖v‖ = 1 →
      ⟪u, A.toEuclideanLin u⟫_ℂ = ⟪v, A.toEuclideanLin v⟫_ℂ →
      ⟪u, B.toEuclideanLin u⟫_ℂ = ⟪v, B.toEuclideanLin v⟫_ℂ) :
    Commute A B := by
  by_cases hscA : ∃ c : ℂ, A = c • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  · obtain ⟨c, rfl⟩ := hscA; rw [commute_iff_eq]; simp
  · push Not at hscA
    have hBn : IsStarNormal B := isStarNormal_of_factorsThrough_isStarNormal_fin_two hAB
    by_cases hscB : ∃ τ : ℂ, B = τ • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    · obtain ⟨τ, rfl⟩ := hscB; rw [commute_iff_eq]; simp
    · push Not at hscB
      obtain ⟨μ₀, μ₁, _, hWA, _, _, heig0, heig1, huncA⟩ :=
        exists_distinct_numericalRange_eq_segment_of_isStarNormal hscA
      obtain ⟨V, hV, μ, hVB⟩ := exists_mem_unitaryGroup_star_mul_mul_eq_diagonal B
      have hμ_ne : μ 0 ≠ μ 1 := diagonal_ne_of_not_scalar hV hVB hscB
      have hA_col_eig (k : Fin 2) :
          let vk := V.toEuclideanLin (EuclideanSpace.single k 1)
          A *ᵥ vk.ofLp = ⟪vk, A.toEuclideanLin vk⟫_ℂ • vk.ofLp := by
        intro vk
        have hvk : ‖vk‖ = 1 := by rw [norm_toEuclideanLin_unitary hV]; simp
        have hBvk : ⟪vk, B.toEuclideanLin vk⟫_ℂ = μ k := by
          rw [← inner_conj_unitary_apply B V (EuclideanSpace.single k 1), hVB,
            inner_diagonal_fin_two]
          fin_cases k <;> simp
        set zk := ⟪vk, A.toEuclideanLin vk⟫_ℂ
        have hzk_not_open : zk ∉ openSegment ℝ μ₀ μ₁ := fun hopen ↦ by
          have hsub : A.numericalRangeProjFiber zk ⊆ B.numericalRangeProjFiber (μ k) :=
            hBvk ▸ projFiber_subset_of_factorsThrough hAB hvk
          have hB_one : (B.numericalRangeProjFiber (μ k)).encard = 1 := by
            rw [← encard_numericalRangeProjFiber_conj_unitary hV B, hVB]
            exact (diagonal_endpoint_fiber hμ_ne k).1
          exact huncA zk hopen ((Set.finite_of_encard_eq_coe hB_one).countable.mono hsub)
        obtain ⟨a, b, ha, hb, hab, hcomb⟩ : zk ∈ segment ℝ μ₀ μ₁ :=
          hWA ▸ mem_numericalRange_iff.mpr ⟨vk, hvk, rfl⟩
        have hend : zk = μ₀ ∨ zk = μ₁ := by
          by_cases ha0 : a = 0
          · right; rw [← hcomb, ha0, zero_smul, zero_add, show b = 1 by linarith, one_smul]
          · by_cases hb0 : b = 0
            · left; rw [← hcomb, hb0, zero_smul, add_zero, show a = 1 by linarith, one_smul]
            · exact absurd ⟨a, b, lt_of_le_of_ne ha (Ne.symm ha0),
                lt_of_le_of_ne hb (Ne.symm hb0), hab, hcomb⟩ hzk_not_open
        rcases hend with h0 | h1
        · rw [h0]; exact heig0 vk hvk h0
        · rw [h1]; exact heig1 vk hvk h1
      have hVA_diag : (star V * A * V).IsDiag := fun j k hjk ↦ by
        let vj := V.toEuclideanLin (EuclideanSpace.single j 1)
        let vk := V.toEuclideanLin (EuclideanSpace.single k 1)
        have hentry : (star V * A * V) j k = ⟪vj, A.toEuclideanLin vk⟫_ℂ := by
          have he : ⟪EuclideanSpace.single j (1 : ℂ),
              (star V * A * V).toEuclideanLin (EuclideanSpace.single k 1)⟫_ℂ =
              (star V * A * V) j k := by
            rw [inner_toEuclideanLin_eq_dotProduct]
            simp [EuclideanSpace.single, PiLp.ofLp_single, mulVec_single]
          rw [← he, star_eq_conjTranspose, Matrix.mul_assoc, toEuclideanLin, toLpLin_mul_same,
            ← toEuclideanLin, LinearMap.comp_apply, toEuclideanLin_conjTranspose_eq_adjoint,
            LinearMap.adjoint_inner_right]
          simp [vj, vk, toEuclideanLin, toLpLin_mul_same]
        have horth : ⟪vj, vk⟫_ℂ = 0 := by
          have h1 : Vᴴ * V = 1 := by
            simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hV
          have hinner : ⟪vj, vk⟫_ℂ = ⟪EuclideanSpace.single j (1 : ℂ),
              (Vᴴ * V).toEuclideanLin (EuclideanSpace.single k 1)⟫_ℂ := by
            rw [Matrix.toEuclideanLin, toLpLin_mul_same, ← Matrix.toEuclideanLin,
              LinearMap.comp_apply, toEuclideanLin_conjTranspose_eq_adjoint,
              LinearMap.adjoint_inner_right]
          rw [hinner, h1]
          simp [EuclideanSpace.single, PiLp.inner_apply, hjk]
        have hAvk : A.toEuclideanLin vk = ⟪vk, A.toEuclideanLin vk⟫_ℂ • vk :=
          WithLp.ofLp_injective 2 (hA_col_eig k)
        change (star V * A * V) j k = 0
        rw [hentry, hAvk, inner_smul_right, horth, mul_zero]
      have hcomm_conj :
          (star V * A * V) * (star V * B * V) = (star V * B * V) * (star V * A * V) := by
        rw [hVB]; ext i j; rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
        by_cases hij : i = j
        · subst hij; ring
        · simp [hVA_diag hij]
      have hconj_mul (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
          (star V * X * V) * (star V * Y * V) = star V * (X * Y) * V := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc V (star V), mem_unitaryGroup_iff.mp hV, Matrix.one_mul]
      rw [commute_iff_eq, ← conj_unitary_eq_iff hV, ← hconj_mul, ← hconj_mul, hcomm_conj]

private def unitaryOfUnitVec (x : EuclideanSpace ℂ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![x 0, -star (x 1)], ![x 1, star (x 0)]]

private lemma unitaryOfUnitVec_mem {x : EuclideanSpace ℂ (Fin 2)} (hx : ‖x‖ = 1) :
    unitaryOfUnitVec x ∈ unitaryGroup (Fin 2) ℂ := by
  have hx_sq : (‖x 0‖ : ℂ) ^ 2 + (‖x 1‖ : ℂ) ^ 2 = 1 := by
    exact_mod_cast norm_sq_add_norm_sq_of_norm_eq_one hx
  have hc (w : ℂ) : (starRingEnd ℂ) w * w = (‖w‖ : ℂ) ^ 2 := by
    rw [← Complex.star_def]; exact star_mul_self_eq_norm_sq w
  rw [mem_unitaryGroup_iff']
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [unitaryOfUnitVec, star_eq_conjTranspose, conjTranspose_apply, Matrix.mul_apply,
      Fin.sum_univ_two, of_apply, cons_val_zero, cons_val_one, Fin.zero_eta, Fin.mk_one,
      Fin.isValue, one_apply_eq, Complex.star_def, map_neg, RingHomCompTriple.comp_apply,
      RingHom.id_apply]
  · linear_combination hc (x 0) + hc (x 1) + hx_sq
  · change _ = (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1
    rw [one_apply_ne (by decide)]; ring
  · change _ = (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0
    rw [one_apply_ne (by decide)]; ring
  · linear_combination hc (x 0) + hc (x 1) + hx_sq

private lemma unitaryOfUnitVec_e0 (x : EuclideanSpace ℂ (Fin 2)) :
    (unitaryOfUnitVec x).toEuclideanLin (EuclideanSpace.single 0 1) = x := by
  ext i; fin_cases i <;> simp [unitaryOfUnitVec, toLpLin_apply, EuclideanSpace.single]

/-- **Unitary separation for non-normal $2 \times 2$ matrices**: if `A : Matrix (Fin 2) (Fin 2) ℂ`
is not normal, there exist a unitary matrix `U ∈ unitaryGroup (Fin 2) ℂ` and unit vectors `x, y`
with `⟪x, A x⟫_ℂ = ⟪y, A y⟫_ℂ` and `⟪x, (star U * A * U) x⟫_ℂ ≠ ⟪y, (star U * A * U) y⟫_ℂ`. -/
theorem exists_unitary_not_factorsThrough_fin_two {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : ¬ IsStarNormal A) :
    ∃ U ∈ unitaryGroup (Fin 2) ℂ, ∃ x y : EuclideanSpace ℂ (Fin 2),
      ‖x‖ = 1 ∧ ‖y‖ = 1 ∧
      ⟪x, A.toEuclideanLin x⟫_ℂ = ⟪y, A.toEuclideanLin y⟫_ℂ ∧
      ⟪x, (star U * A * U).toEuclideanLin x⟫_ℂ ≠ ⟪y, (star U * A * U).toEuclideanLin y⟫_ℂ := by
  obtain ⟨u, hu⟩ := interior_numericalRange_nonempty_of_not_isStarNormal hA
  obtain ⟨v, hv⟩ := frontier_numericalRange_nonempty_of_not_isStarNormal hA
  obtain ⟨x, y, hx, hy, hAx, hAy, hli⟩ := exists_linearIndependent_unit_of_mem_interior hA hu
  have hv_mem : v ∈ A.numericalRange :=
    (A.isCompact_numericalRange.isClosed.closure_eq ▸ frontier_subset_closure) hv
  obtain ⟨z, hz, hAz⟩ := mem_numericalRange_iff.mp hv_mem
  let Ux := unitaryOfUnitVec x; let Uz := unitaryOfUnitVec z
  have hUx : Ux ∈ unitaryGroup (Fin 2) ℂ := unitaryOfUnitVec_mem hx
  have hUz : Uz ∈ unitaryGroup (Fin 2) ℂ := unitaryOfUnitVec_mem hz
  let U : Matrix (Fin 2) (Fin 2) ℂ := Uz * star Ux
  have hU : U ∈ unitaryGroup (Fin 2) ℂ := Submonoid.mul_mem _ hUz (Unitary.star_mem hUx)
  have hU_x : U.toEuclideanLin x = z := by
    have hcomp : U.toEuclideanLin x = Uz.toEuclideanLin ((star Ux).toEuclideanLin x) := by
      simp [U, toEuclideanLin, toLpLin_mul_same]
    rw [hcomp, ← unitaryOfUnitVec_e0 x, unitary_star_mul_toEuclideanLin hUx, unitaryOfUnitVec_e0]
  refine ⟨U, hU, x, y, hx, hy, hAx.trans hAy.symm, fun heq ↦ ?_⟩
  let B : Matrix (Fin 2) (Fin 2) ℂ := star U * A * U
  have hB_nn : ¬ IsStarNormal B := fun h ↦ hA ((isStarNormal_conj_unitary_iff hU A).mp h)
  have hB_x : ⟪x, B.toEuclideanLin x⟫_ℂ = v := by rw [inner_conj_unitary_apply, hU_x, hAz]
  have hv_B : v ∈ frontier B.numericalRange := by
    rwa [show B.numericalRange = A.numericalRange from by
      simpa [B, star_eq_conjTranspose] using numericalRange_conjTranspose_mul_mul_unitary hU A]
  obtain ⟨c, _, hy_eq⟩ :=
    exists_norm_one_smul_eq_of_mem_frontier hB_nn hv_B hx hy hB_x (heq.symm.trans hB_x)
  have h1 := Fintype.linearIndependent_iff.mp hli ![c, -1] (by simp [Fin.sum_univ_two, hy_eq]) 1
  simp at h1

end RigidityCorollaries

/-! ### Concrete $2 \times 2$ Regime Witnesses -/

section Witnesses

/-- Concrete witness for the non-normal $2 \times 2$ regime: the nilpotent shift
`Matrix.single 0 1 (1 : ℂ)` is not normal, has interior fiber cardinality `2` at `0`, and has
boundary fiber cardinality `1` at `1 / 2`. -/
theorem not_isStarNormal_single_zero_one_fin_two :
    let N : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1
    ¬ IsStarNormal N ∧
      (N.numericalRangeProjFiber 0).encard = 2 ∧
      (N.numericalRangeProjFiber (1 / 2)).encard = 1 := by
  intro N
  have hnn : ¬ IsStarNormal N := fun h ↦ by
    have hcomm := congrFun (congrFun (star_comm_self' N) 0) 0
    simp [N, star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two] at hcomm
  have h0 : (0 : ℂ) ∈ interior N.numericalRange := by
    rw [numericalRange_single_zero_one_fin_two, interior_closedBall (0 : ℂ) (by norm_num)]; simp
  have hhalf : (1 / 2 : ℂ) ∈ frontier N.numericalRange := by
    rw [numericalRange_single_zero_one_fin_two, frontier_closedBall (0 : ℂ) (by norm_num),
      Metric.mem_sphere, dist_zero_right]; norm_num
  exact ⟨hnn, encard_numericalRangeProjFiber_eq_two_of_mem_interior hnn h0,
    encard_numericalRangeProjFiber_eq_one_of_mem_frontier hnn hhalf⟩

/-- Concrete witness for the non-scalar normal $2 \times 2$ regime: `diagonal ![0, 1]` is normal,
not a scalar multiple of the identity, and has an uncountable projective fiber at `1 / 2`. -/
theorem isStarNormal_not_scalar_diagonal_fin_two :
    let D : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![0, 1]
    IsStarNormal D ∧ (∀ c : ℂ, D ≠ c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      ¬ (D.numericalRangeProjFiber (1 / 2)).Countable := by
  intro D
  have hnorm : IsStarNormal D := by
    rw [isStarNormal_iff, commute_iff_eq, star_eq_conjTranspose]
    ext i j; fin_cases i <;> fin_cases j <;> simp [D, Matrix.mul_apply, Fin.sum_univ_two]
  have hns : ∀ c : ℂ, D ≠ c • (1 : Matrix (Fin 2) (Fin 2) ℂ) := fun c hc ↦ by
    have h0 : (0 : ℂ) = c := by simpa [D] using congrFun (congrFun hc 0) 0
    have h1 : (1 : ℂ) = c := by simpa [D] using congrFun (congrFun hc 1) 1
    exact zero_ne_one (h0.trans h1.symm)
  have hopen : (1 / 2 : ℂ) ∈ openSegment ℝ (0 : ℂ) 1 :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by simp [Complex.real_smul]⟩
  exact ⟨hnorm, hns, not_countable_diagonal_openSegment_fiber hopen⟩

end Witnesses

end Matrix
