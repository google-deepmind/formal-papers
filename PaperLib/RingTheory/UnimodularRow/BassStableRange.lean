module

public import PaperLib.RingTheory.UnimodularRow.RowCompletion
public import PaperLib.RingTheory.UnimodularRow.TransvectionOrbit

import PaperLib.RingTheory.UnimodularRow.SwanTowberSuslin
import Mathlib.RingTheory.Bezout
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Bass Stable Range, Kaplansky Hermite Rings, and Transitive Elementary Actions

For an associative semiring or ring $R$ and an integer $d \ge 0$, Bass's stable range condition
$\mathrm{sr}(R) \le d$ (`Ring.HasStableRange d R`) requires that whenever
$\sum_{k=0}^{d-1} x_k a_k + z b = 1$ in $R$, there exist scalars $y_0, \dots, y_{d-1} \in R$ and
$u_0, \dots, u_{d-1} \in R$ such that $\sum_{k=0}^{d-1} u_k (a_k + y_k b) = 1$. Over a commutative
ring $R$ (or over any ring whose opposite ring $R^{\mathrm{op}}$ has stable range at most $d$ with
$d \ge 1$), this condition governs elementary row reduction of unimodular rows of length
$m \ge d + 1$ into the standard basis orbit and forces every commutative ring of stable range at
most $2$ to be an Hermite ring.

This module develops four themes inside `namespace Matrix` and `namespace Ring`:

1. **Cross-module bridges for elementary orbits, zero stabilization, and Swan–Towber squaring**:
   elementary row-orbit invariance of `Matrix.IsCompletableRowAt` and `Matrix.IsCompletableRow`,
   elementary completion of the zero-padded $2$-sphere row `Fin.snoc Ring.sphereTwoRow 0` in
   `TauCeti.elementarySubgroup (Fin 4) Ring.SphereTwoCoordRing`, and $\mathrm{SL}_3$-completion and
   rank-$2$ free syzygy basis of `Ring.sphereTwoSqFirstRow = ![(sphereTwoRow 0)^2, sphereTwoRow 1,
   sphereTwoRow 2]`.
2. **Bass stable range $\mathrm{sr}(R) \le d$ and Kaplansky Hermite rings**:
   the semiring mixin `Ring.HasStableRange d R`, its boundary characterization
   `Ring.hasStableRange_zero_iff` ($\mathrm{sr}(R) \le 0 \iff \mathrm{Subsingleton}\,R$), and
   Kaplansky's divisibility-factorization class `Ring.IsKaplanskyHermiteRing R` over commutative
   rings.
3. **Permanence, Dedekind-finiteness, and Jacobson lifting for `Ring.HasStableRange`**:
   the normalized $z = 1$ criterion `Ring.hasStableRange_iff_normalized`, automatic
   Dedekind-finiteness at $d = 1$ over rings (`Ring.HasStableRange.isDedekindFiniteMonoid_of_one`)
   and equivalence with `Ring.HasStableRangeOne` (`Ring.hasStableRange_one_iff`), upward
   monotonicity in $d$ with zero-padded shear coefficients
   (`Ring.HasStableRange.exists_unimodular_add_mul_of_le`, `Ring.HasStableRange.mono`), preservation
   along surjective ring homomorphisms (`Ring.HasStableRange.of_surjective`), semiring
   isomorphisms (`Ring.hasStableRange_congr`), binary and indexed products
   (`Ring.hasStableRange_prod_iff`, `Ring.hasStableRange_pi_iff`), and lifting across the Jacobson
   radical (`Ring.hasStableRange_quotient_jacobson_iff`).
4. **Kaplansky Hermite rings, Bézout domains, Bass row reduction, and Lam Hermite rings**:
   Kaplansky Hermite structure on every Bézout integral domain
   (`Ring.IsKaplanskyHermiteRing.of_isBezout_isDomain`), the implications from
   `Ring.IsKaplanskyHermiteRing` to `IsBezout` and `Ring.HasStableRange 2`, separation of
   $\mathrm{sr}(\mathbb{Z}) \le 2$ from $\mathrm{sr}(\mathbb{Z}) \le 1$
   (`Ring.hasStableRange_two_and_not_one_int`), Bass's elementary row-reduction theorem over rings
   with $\mathrm{sr}(R^{\mathrm{op}}) \le d$ and commutative rings with $\mathrm{sr}(R) \le d$ for
   $m \ge d + 1$ (`Matrix.elementaryRowEquiv_single_of_hasStableRange_mulOpposite`,
   `Matrix.elementaryRowEquiv_single_of_hasStableRange`), sharpness on the real $2$-sphere algebra
   (`Ring.not_elementaryRowEquiv_sphereTwoRow`, `Ring.not_hasStableRange_two_sphereTwoCoordRing`),
   and the theorem `Ring.IsHermiteRing.of_hasStableRange_two` that every commutative ring of stable
   range at most $2$ (hence every Kaplansky Hermite ring, Bézout domain, and PID) is an Hermite
   ring.

## Main declarations

- `Matrix.ElementaryRowEquiv.isCompletableRowAt_iff`,
  `Matrix.ElementaryRowEquiv.isCompletableRow_iff`,
  `Matrix.IsCompletableRowAt.of_elementaryRowEquiv_single`,
  `Matrix.IsCompletableRow.of_elementaryRowEquiv_single`.
- `Ring.elementaryRowEquiv_snoc_zero_sphereTwoRow`,
  `Ring.isCompletableRow_snoc_zero_sphereTwoRow`, `Ring.sphereTwoSqFirstRow`,
  `Ring.exists_sl3_sphereTwoSqFirstRow`, `Ring.isCompletableRow_sphereTwoSqFirstRow`,
  `Ring.nonempty_ker_sphereTwoSqFirstRow_equiv`.
- `Ring.HasStableRange`, `Ring.hasStableRange_iff`, `Ring.hasStableRange_zero_iff`,
  `Ring.IsKaplanskyHermiteRing`, `Ring.isKaplanskyHermiteRing_iff`.
- `Ring.hasStableRange_iff_normalized`, `Ring.HasStableRange.isDedekindFiniteMonoid_of_one`,
  `Ring.hasStableRange_one_iff_of_isDedekindFiniteMonoid`, `Ring.hasStableRange_one_iff`,
  `Ring.HasStableRange.of_hasStableRangeOne`,
  `Ring.HasStableRange.exists_unimodular_add_mul_of_le`, `Ring.HasStableRange.mono`,
  `Ring.HasStableRange.of_surjective`, `Ring.HasStableRange.of_ringEquiv`,
  `Ring.hasStableRange_congr`, `Ring.hasStableRange_prod_iff`, `Ring.instHasStableRangeProd`,
  `Ring.hasStableRange_pi_iff`, `Ring.instHasStableRangePi`,
  `Ring.hasStableRange_quotient_jacobson_iff`, `Ring.hasStableRange_mulOpposite_of_commSemiring`.
- `Ring.IsKaplanskyHermiteRing.of_isBezout_isDomain`, `Ring.IsKaplanskyHermiteRing.isBezout`,
  `Ring.IsKaplanskyHermiteRing.hasStableRange_two`, `Ring.hasStableRange_two_of_isBezout_isDomain`,
  `Ring.hasStableRange_two_of_isPrincipalIdealRing_isDomain`, `Ring.hasStableRange_two_int`,
  `Ring.hasStableRange_two_and_not_one_int`.
- `Matrix.elementaryRowEquiv_single_of_hasStableRange_mulOpposite`,
  `Matrix.elementaryRowEquiv_of_hasStableRange_mulOpposite`,
  `Matrix.elementaryRowEquiv_single_of_hasStableRange`,
  `Matrix.elementaryRowEquiv_of_hasStableRange`,
  `Ring.not_elementaryRowEquiv_sphereTwoRow`, `Ring.not_hasStableRange_two_sphereTwoCoordRing`,
  `Ring.not_isKaplanskyHermiteRing_sphereTwoCoordRing`.
- `Ring.IsHermiteRing.of_hasStableRange_two`, `Ring.IsHermiteRing.of_isKaplanskyHermiteRing`,
  `Ring.isHermiteRing_of_isBezout_isDomain`, `Ring.isHermiteRing_of_isPrincipalIdealRing_isDomain`,
  `Ring.isHermiteRing_int`.
-/

public section

universe u v

namespace Matrix

/-! ### Elementary row-orbit invariance of matrix completability -/

section CompletionInvariance

variable {R : Type*} [CommRing R]

/-- Over a commutative ring $R$, elementary row equivalence $u \sim_{\mathrm{E}} v$ preserves and
reflects row completability at index $i$. -/
theorem ElementaryRowEquiv.isCompletableRowAt_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i : ι} {u v : ι → R} (h : ElementaryRowEquiv R u v) :
    IsCompletableRowAt i u ↔ IsCompletableRowAt i v := by
  rw [Matrix.isCompletableRowAt_iff, Matrix.isCompletableRowAt_iff]
  exact h.exists_gl_row_eq_iff i

/-- Over a commutative ring $R$, elementary row equivalence $u \sim_{\mathrm{E}} v$ in $R^n$
($n \ge 1$) preserves and reflects row completability. -/
theorem ElementaryRowEquiv.isCompletableRow_iff {n : ℕ} [NeZero n] {u v : Fin n → R}
    (h : ElementaryRowEquiv R u v) :
    IsCompletableRow u ↔ IsCompletableRow v := by
  rw [isCompletableRow_def, isCompletableRow_def]
  exact h.isCompletableRowAt_iff

/-- Over a commutative ring $R$, any row $v : \iota \to R$ in the right elementary orbit of the
$i$-th standard basis vector `Pi.single i 1` is completable at row index $i$. -/
theorem IsCompletableRowAt.of_elementaryRowEquiv_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i : ι} {v : ι → R} (h : ElementaryRowEquiv R (Pi.single i 1) v) :
    IsCompletableRowAt i v := by
  refine (h.isCompletableRowAt_iff (i := i)).mp (isCompletableRowAt_iff.mpr ⟨1, ?_⟩)
  ext j
  simp [Matrix.one_apply, Pi.single_apply, eq_comm]

/-- Over a commutative ring $R$, any row $v : \mathrm{Fin}\,n \to R$ ($n \ge 1$) in the right
elementary orbit of `Pi.single 0 1` is completable in $\mathrm{GL}_n(R)$. -/
theorem IsCompletableRow.of_elementaryRowEquiv_single {n : ℕ} [NeZero n] {v : Fin n → R}
    (h : ElementaryRowEquiv R (Pi.single 0 1) v) :
    IsCompletableRow v := by
  rw [isCompletableRow_def]
  exact IsCompletableRowAt.of_elementaryRowEquiv_single h

end CompletionInvariance

end Matrix

namespace Ring

/-! ### Stabilization and Swan–Towber squaring on the real $2$-sphere algebra -/

section SphereBridges

/-- Over `Ring.SphereTwoCoordRing`, padding the non-completable row
`Ring.sphereTwoRow = (\bar{X}, \bar{Y}, \bar{Z})` with a trailing zero produces a length-$4$ row
elementarily equivalent to `(1, 0, 0, 0)`. -/
theorem elementaryRowEquiv_snoc_zero_sphereTwoRow :
    Matrix.ElementaryRowEquiv SphereTwoCoordRing (Fin.snoc sphereTwoRow 0) (Pi.single 0 1) :=
  Matrix.elementaryRowEquiv_snoc_zero_single
    (Matrix.isRightUnimodularRow_iff_isUnimodular.mpr isUnimodular_sphereTwoRow)

/-- Over `Ring.SphereTwoCoordRing`, the zero-padded row $(\bar{X}, \bar{Y}, \bar{Z}, 0)$ is
completable in $\mathrm{GL}_4$, even though $(\bar{X}, \bar{Y}, \bar{Z})$ is not completable in
$\mathrm{GL}_3$. -/
theorem isCompletableRow_snoc_zero_sphereTwoRow :
    Matrix.IsCompletableRow (Fin.snoc sphereTwoRow 0) :=
  Matrix.IsCompletableRow.of_elementaryRowEquiv_single
    elementaryRowEquiv_snoc_zero_sphereTwoRow.symm

/-- The Swan–Towber squared-first-entry row $(\bar{X}^2, \bar{Y}, \bar{Z})$ over
`Ring.SphereTwoCoordRing`. -/
@[expose] noncomputable def sphereTwoSqFirstRow : Fin 3 → SphereTwoCoordRing :=
  ![sphereTwoRow 0 ^ 2, sphereTwoRow 1, sphereTwoRow 2]

/-- Definitional equality for `Ring.sphereTwoSqFirstRow`. -/
theorem sphereTwoSqFirstRow_def :
    sphereTwoSqFirstRow = ![sphereTwoRow 0 ^ 2, sphereTwoRow 1, sphereTwoRow 2] := by rfl

/-- The zeroth entry of `Ring.sphereTwoSqFirstRow` is `sphereTwoRow 0 ^ 2`. -/
@[simp, grind =]
theorem sphereTwoSqFirstRow_zero : sphereTwoSqFirstRow 0 = sphereTwoRow 0 ^ 2 := by rfl

/-- The first entry of `Ring.sphereTwoSqFirstRow` is `sphereTwoRow 1`. -/
@[simp, grind =]
theorem sphereTwoSqFirstRow_one : sphereTwoSqFirstRow 1 = sphereTwoRow 1 := by rfl

/-- The second entry of `Ring.sphereTwoSqFirstRow` is `sphereTwoRow 2`. -/
@[simp, grind =]
theorem sphereTwoSqFirstRow_two : sphereTwoSqFirstRow 2 = sphereTwoRow 2 := by rfl

/-- Over `Ring.SphereTwoCoordRing`, squaring the first coordinate of `Ring.sphereTwoRow` eliminates
the hairy-ball obstruction: `Ring.sphereTwoSqFirstRow` completes to an explicit matrix in
$\mathrm{SL}_3$. -/
theorem exists_sl3_sphereTwoSqFirstRow :
    ∃ s : Matrix.SpecialLinearGroup (Fin 3) SphereTwoCoordRing,
      (s : Matrix (Fin 3) (Fin 3) SphereTwoCoordRing) 0 = sphereTwoSqFirstRow := by
  have hsum : sphereTwoRow 0 ^ 2 + sphereTwoRow 1 ^ 2 + sphereTwoRow 2 ^ 2 = 1 := by
    simpa [Fin.sum_univ_three, add_assoc] using sum_sq_sphereTwoRow
  exact ⟨Matrix.swanTowberSL3OfSqSumEqOne (sphereTwoRow 0) (sphereTwoRow 1) (sphereTwoRow 2) hsum,
    Matrix.swanTowberSL3OfSqSumEqOne_row_zero _ _ _ hsum⟩

/-- Over `Ring.SphereTwoCoordRing`, `Ring.sphereTwoSqFirstRow = (\bar{X}^2, \bar{Y}, \bar{Z})` is
completable in $\mathrm{GL}_3$, contrasting with `Ring.not_isCompletableRow_sphereTwoRow`. -/
theorem isCompletableRow_sphereTwoSqFirstRow :
    Matrix.IsCompletableRow sphereTwoSqFirstRow :=
  (Matrix.isCompletableRow_iff_exists_sl (by decide)).mpr exists_sl3_sphereTwoSqFirstRow

/-- The syzygy module $\ker(\varphi_{(\bar{X}^2, \bar{Y}, \bar{Z})})$ over
`Ring.SphereTwoCoordRing` is free of rank $2$, contrasting with `Ring.not_free_ker_sphereTwoRow`. -/
theorem nonempty_ker_sphereTwoSqFirstRow_equiv :
    Nonempty
      (LinearMap.ker (Matrix.rowLinearMap sphereTwoSqFirstRow) ≃ₗ[SphereTwoCoordRing]
        (Fin 2 → SphereTwoCoordRing)) := by
  have hc : Matrix.IsCompletableRowAt (0 : Fin 3) sphereTwoSqFirstRow := by
    rw [← Matrix.isCompletableRow_def]
    exact isCompletableRow_sphereTwoSqFirstRow
  obtain ⟨_, ⟨eKer⟩⟩ := Matrix.isCompletableRowAt_iff_isUnimodular_and_ker_equiv.mp hc
  let eSub : ({j : Fin 3 // j ≠ 0} → SphereTwoCoordRing) ≃ₗ[SphereTwoCoordRing]
      (Fin 2 → SphereTwoCoordRing) :=
    LinearEquiv.funCongrLeft SphereTwoCoordRing SphereTwoCoordRing
      { toFun := fun l ↦ ⟨l.succ, Fin.succ_ne_zero l⟩
        invFun := fun j ↦ j.val.pred j.property
        left_inv := fun l ↦ Fin.pred_succ l
        right_inv := fun ⟨j, hj⟩ ↦ Subtype.ext (Fin.succ_pred j hj) }
  exact ⟨eKer.trans eSub⟩

end SphereBridges

/-! ### Bass stable range $\mathrm{sr}(R) \le d$ and Kaplansky Hermite rings -/

section Defs

/-- A semiring $R$ has **Bass stable range at most $d$** ($\mathrm{sr}(R) \le d$) if whenever
$\sum_{k=0}^{d-1} x_k a_k + z b = 1$ in $R$, there exist $y, u : \mathrm{Fin}\,d \to R$ such that
$\sum_{k=0}^{d-1} u_k (a_k + y_k b) = 1$. -/
class HasStableRange (d : ℕ) (R : Type u) [Semiring R] : Prop where
  /-- Every left unimodular $(d + 1)$-relation $x \cdot a + z b = 1$ can be shortened to a left
  unimodular $d$-tuple $a_k + y_k b$. -/
  exists_unimodular_add_mul :
    ∀ (a x : Fin d → R) (b z : R),
      x ⬝ᵥ a + z * b = 1 → ∃ y u : Fin d → R, u ⬝ᵥ (fun k ↦ a k + y k * b) = 1

/-- Characterization of `Ring.HasStableRange`: a semiring $R$ has Bass stable range at most $d$ if
and only if every left unimodular $(d + 1)$-relation $x \cdot a + z b = 1$ shortens to a left
unimodular $d$-tuple $a_k + y_k b$. -/
@[simp, grind =]
theorem hasStableRange_iff {d : ℕ} {R : Type u} [Semiring R] :
    HasStableRange d R ↔
      ∀ (a x : Fin d → R) (b z : R),
        x ⬝ᵥ a + z * b = 1 → ∃ y u : Fin d → R, u ⬝ᵥ (fun k ↦ a k + y k * b) = 1 :=
  ⟨fun h ↦ h.exists_unimodular_add_mul, fun h ↦ ⟨h⟩⟩

/-- Boundary characterization at $d = 0$: a semiring $R$ satisfies `Ring.HasStableRange 0 R` if and
only if $R$ is trivial (`Subsingleton R`). -/
theorem hasStableRange_zero_iff {R : Type u} [Semiring R] :
    HasStableRange 0 R ↔ Subsingleton R := by
  rw [hasStableRange_iff]
  constructor
  · intro h
    obtain ⟨_, _, hu⟩ := h 0 0 1 1 (by simp)
    exact subsingleton_of_zero_eq_one (by simpa using hu)
  · exact fun _ _ _ _ _ _ ↦ ⟨0, 0, Subsingleton.elim _ _⟩

/-- A commutative ring $R$ is a **Kaplansky Hermite ring** if every pair $(a_0, a_1) \in R^2$
admits a common factor $g \in R$ and a unimodular pair $(c_0, c_1) \in R^2$
($s_0 c_0 + s_1 c_1 = 1$) such that $a_0 = c_0 g$ and $a_1 = c_1 g$. -/
class IsKaplanskyHermiteRing (R : Type u) [CommRing R] : Prop where
  /-- Every pair $a_0, a_1 \in R$ factors as $a_0 = c_0 g$, $a_1 = c_1 g$ with
  $s_0 c_0 + s_1 c_1 = 1$. -/
  exists_mul_factor_unimodular :
    ∀ a₀ a₁ : R, ∃ g c₀ c₁ s₀ s₁ : R,
      a₀ = c₀ * g ∧ a₁ = c₁ * g ∧ s₀ * c₀ + s₁ * c₁ = 1

/-- Characterization of `Ring.IsKaplanskyHermiteRing`: a commutative ring $R$ is Kaplansky Hermite
if and only if every pair $(a_0, a_1) \in R^2$ factors through a common multiple of a unimodular
pair $(c_0, c_1)$. -/
@[simp, grind =]
theorem isKaplanskyHermiteRing_iff {R : Type u} [CommRing R] :
    IsKaplanskyHermiteRing R ↔
      ∀ a₀ a₁ : R, ∃ g c₀ c₁ s₀ s₁ : R,
        a₀ = c₀ * g ∧ a₁ = c₁ * g ∧ s₀ * c₀ + s₁ * c₁ = 1 :=
  ⟨fun h ↦ h.exists_mul_factor_unimodular, fun h ↦ ⟨h⟩⟩

end Defs

/-! ### Permanence properties, Dedekind-finiteness, and Jacobson lifting -/

section Permanence

/-- Normalized last-coefficient criterion: `Ring.HasStableRange d R` holds over a semiring $R$ if
and only if every normalized relation $x \cdot a + b = 1$ ($z = 1$) admits
$y, u : \mathrm{Fin}\,d \to R$ with $u \cdot (a + y b) = 1$. -/
theorem hasStableRange_iff_normalized {d : ℕ} {R : Type u} [Semiring R] :
    HasStableRange d R ↔
      ∀ (a x : Fin d → R) (b : R),
        x ⬝ᵥ a + b = 1 → ∃ y u : Fin d → R, u ⬝ᵥ (fun k ↦ a k + y k * b) = 1 := by
  rw [hasStableRange_iff]
  constructor
  · exact fun h a x b hab ↦ h a x b 1 (by simpa only [one_mul] using hab)
  · intro h a x b z hab
    obtain ⟨y', u, hu⟩ := h a x (z * b) hab
    exact ⟨fun k ↦ y' k * z, u, by simpa only [mul_assoc] using hu⟩

/-- **Kaplansky–Vaserstein Dedekind-finiteness**: every ring $R$ satisfying
`Ring.HasStableRange 1 R` is Dedekind-finite ($L S = 1 \implies S L = 1$). -/
instance HasStableRange.isDedekindFiniteMonoid_of_one {R : Type u} [Ring R]
    [HasStableRange 1 R] : IsDedekindFiniteMonoid R where
  mul_eq_one_symm {L S} hLS := by
    let e : R := 1 - S * L
    have heS : e * S = 0 := by simp [e, sub_mul, mul_assoc, hLS]
    have hLe : L * e = 0 := by simp [e, mul_sub, ← mul_assoc, hLS]
    have hnorm : (![S] : Fin 1 → R) ⬝ᵥ ![L] + e = 1 := by simp [dotProduct, e]
    obtain ⟨y, u, hu⟩ :=
      (hasStableRange_iff_normalized.mp ‹HasStableRange 1 R›) ![L] ![S] e hnorm
    have hu1 : u 0 * (L + y 0 * e) = 1 := by simpa [dotProduct] using hu
    have huS : u 0 = S := by
      calc u 0 = u 0 * (L * S + y 0 * (e * S)) := by rw [hLS, heS, mul_zero, add_zero, mul_one]
        _ = u 0 * (L + y 0 * e) * S := by noncomm_ring
        _ = S := by rw [hu1, one_mul]
    have hSye : S * (y 0 * e) = e := by
      have h1 : S * L + S * (y 0 * e) = 1 := by rw [← mul_add, ← huS, hu1]
      calc S * (y 0 * e) = (S * L + S * (y 0 * e)) - S * L := by abel
        _ = e := by rw [h1]
    have hye : y 0 * e = 0 := by
      calc y 0 * e = L * (S * (y 0 * e)) := by rw [← mul_assoc, hLS, one_mul]
        _ = 0 := by rw [hSye, hLe]
    have he0 : 1 - S * L = 0 := by change e = 0; rw [← hSye, hye, mul_zero]
    exact (sub_eq_zero.mp he0).symm

/-- Over any Dedekind-finite semiring $R$, `Ring.HasStableRange 1 R` is equivalent to
`Ring.HasStableRangeOne R`. -/
theorem hasStableRange_one_iff_of_isDedekindFiniteMonoid {R : Type u} [Semiring R]
    [IsDedekindFiniteMonoid R] :
    HasStableRange 1 R ↔ HasStableRangeOne R := by
  rw [hasStableRange_iff_normalized, hasStableRangeOne_iff]
  constructor
  · intro h a b x hab
    obtain ⟨y, u, hu⟩ := h ![a] ![x] b (by simpa [dotProduct] using hab)
    have hu1 : u 0 * (a + y 0 * b) = 1 := by simpa [dotProduct] using hu
    exact ⟨y 0, isUnit_iff_exists.mpr ⟨u 0, mul_eq_one_symm hu1, hu1⟩⟩
  · intro h a x b hab
    obtain ⟨y, ⟨u, hu⟩⟩ := h (show x 0 * a 0 + b = 1 by simpa [dotProduct] using hab)
    exact ⟨![y], ![↑u⁻¹], by simp [dotProduct, ← hu]⟩

/-- Every semiring with `Ring.HasStableRangeOne` has Bass stable range at most $1$. -/
instance HasStableRange.of_hasStableRangeOne {R : Type u} [Semiring R] [HasStableRangeOne R] :
    HasStableRange 1 R :=
  hasStableRange_one_iff_of_isDedekindFiniteMonoid.mpr inferInstance

/-- Over any ring $R$, `Ring.HasStableRange 1 R` coincides unconditionally with
`Ring.HasStableRangeOne R`. -/
theorem hasStableRange_one_iff {R : Type u} [Ring R] :
    HasStableRange 1 R ↔ HasStableRangeOne R :=
  ⟨fun _ ↦ hasStableRange_one_iff_of_isDedekindFiniteMonoid.mp inferInstance,
    fun _ ↦ inferInstance⟩

private lemma fin_sum_lt_add_ge {M : Type*} [AddCommMonoid M] {d m : ℕ} (hdm : d ≤ m)
    (f : Fin m → M) :
    ∑ k : Fin m, f k =
      (∑ i : Fin d, f (Fin.castLE hdm i)) + ∑ k : Fin m, if d ≤ (k : ℕ) then f k else 0 := by
  classical
  have h1 : ∑ k : Fin m, f k =
      (∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ (k : ℕ) < d), f k) +
        ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ ¬ (k : ℕ) < d), f k :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin m ↦ (k : ℕ) < d) f).symm
  rw [h1]
  congr 1
  · refine Finset.sum_bij (fun k hk ↦ ⟨k.val, (Finset.mem_filter.mp hk).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun k₁ _ k₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun i _ ↦ ⟨Fin.castLE hdm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  · simp [Finset.sum_filter]

/-- Quantitative upward monotonicity of Bass stable range: if $\mathrm{sr}(R) \le d$, $d \le m$, and
$x \cdot a + z b = 1$ with $a, x : \mathrm{Fin}\,m \to R$, then $a$ can be shortened to a left
unimodular row $a_k + y_k b$ using shear scalars satisfying $y_k = 0$ for all $k \ge d$. -/
theorem HasStableRange.exists_unimodular_add_mul_of_le {R : Type u} [Semiring R] {d m : ℕ}
    (hdm : d ≤ m) [HasStableRange d R] {a x : Fin m → R} {b z : R}
    (hab : x ⬝ᵥ a + z * b = 1) :
    ∃ y u : Fin m → R,
      (∀ k : Fin m, d ≤ (k : ℕ) → y k = 0) ∧
        u ⬝ᵥ (fun k ↦ a k + y k * b) = 1 := by
  let a₀ : Fin d → R := fun i ↦ a (Fin.castLE hdm i)
  let x₀ : Fin d → R := fun i ↦ x (Fin.castLE hdm i)
  let tailSum : R := ∑ j : Fin m, if d ≤ (j : ℕ) then x j * a j else 0
  have hsplit : x ⬝ᵥ a = x₀ ⬝ᵥ a₀ + tailSum := fin_sum_lt_add_ge hdm fun j ↦ x j * a j
  let b' : R := tailSum + z * b
  have hb' : x₀ ⬝ᵥ a₀ + 1 * b' = 1 := by
    rw [one_mul, ← add_assoc, ← hsplit]
    exact hab
  obtain ⟨y', v, hv⟩ := HasStableRange.exists_unimodular_add_mul a₀ x₀ b' 1 hb'
  let y : Fin m → R := fun k ↦ if hk : (k : ℕ) < d then y' ⟨k, hk⟩ * z else 0
  let u : Fin m → R := fun k ↦
    if hk : (k : ℕ) < d then v ⟨k, hk⟩ else (∑ i : Fin d, v i * y' i) * x k
  refine ⟨y, u, fun k hk ↦ dite_eq_right_iff.mpr fun hlt ↦ absurd hlt (Nat.not_lt.mpr hk), ?_⟩
  have hsplit_u := fin_sum_lt_add_ge hdm fun k ↦ u k * (a k + y k * b)
  have hu1 :
      ∑ i : Fin d, u (Fin.castLE hdm i) * (a (Fin.castLE hdm i) + y (Fin.castLE hdm i) * b) =
        ∑ i : Fin d, v i * (a₀ i + y' i * (z * b)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [u, y, i.isLt, a₀, mul_assoc]
  have hu2 : (∑ k : Fin m, if d ≤ (k : ℕ) then u k * (a k + y k * b) else 0) =
      (∑ i : Fin d, v i * y' i) * tailSum := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : d ≤ (k : ℕ)
    · have hnlt : ¬ (k : ℕ) < d := Nat.not_lt.mpr hk
      simp [hk, hnlt, u, y, mul_assoc]
    · simp [hk]
  calc u ⬝ᵥ (fun k ↦ a k + y k * b)
      = (∑ i : Fin d, v i * (a₀ i + y' i * (z * b))) + (∑ i : Fin d, v i * y' i) * tailSum := by
        rw [dotProduct, hsplit_u, hu1, hu2]
    _ = v ⬝ᵥ (fun i ↦ a₀ i + y' i * b') := by
        rw [dotProduct, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [b', mul_add, mul_assoc, add_assoc]
        congr 1
        rw [add_comm]
    _ = 1 := hv

/-- Upward monotonicity of Bass stable range in $d$: if $d \le d'$ and $\mathrm{sr}(R) \le d$, then
$\mathrm{sr}(R) \le d'$. -/
theorem HasStableRange.mono {R : Type u} [Semiring R] {d d' : ℕ} (hdd' : d ≤ d')
    [HasStableRange d R] : HasStableRange d' R where
  exists_unimodular_add_mul _ _ _ _ hab := by
    obtain ⟨y, u, _, hu⟩ := HasStableRange.exists_unimodular_add_mul_of_le hdd' hab
    exact ⟨y, u, hu⟩

/-- Surjective ring homomorphisms preserve Bass stable range: if $f : R \to+* S$ is surjective and
$\mathrm{sr}(R) \le d$, then $\mathrm{sr}(S) \le d$. -/
theorem HasStableRange.of_surjective {R : Type u} {S : Type v} [Ring R] [Ring S] {d : ℕ}
    [HasStableRange d R] (f : R →+* S) (hf : Function.Surjective f) :
    HasStableRange d S := by
  refine hasStableRange_iff_normalized.mpr fun a' x' b' hab' ↦ ?_
  choose a ha using fun k ↦ hf (a' k)
  choose x hx using fun k ↦ hf (x' k)
  let b : R := 1 - x ⬝ᵥ a
  have hb : f b = b' := by
    have hmap : f (x ⬝ᵥ a) = x' ⬝ᵥ a' := by
      rw [dotProduct, dotProduct, map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [map_mul, ha k, hx k]
    rw [show f b = 1 - f (x ⬝ᵥ a) by simp [b], hmap, ← hab', add_sub_cancel_left]
  obtain ⟨y, u, hu⟩ := (hasStableRange_iff_normalized.mp ‹HasStableRange d R›) a x b
    (add_sub_cancel _ _)
  refine ⟨f ∘ y, f ∘ u, ?_⟩
  calc (f ∘ u) ⬝ᵥ (fun k ↦ a' k + (f ∘ y) k * b')
      = ∑ k : Fin d, f (u k) * (f (a k) + f (y k) * f b) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [Function.comp_apply, ha k, hb]
    _ = f (u ⬝ᵥ fun k ↦ a k + y k * b) := by simp [dotProduct, map_sum]
    _ = 1 := by rw [hu, map_one]

/-- Bass stable range transfers along any semiring isomorphism $e : R \simeq+* S$. -/
theorem HasStableRange.of_ringEquiv {R : Type u} {S : Type v} [Semiring R] [Semiring S] {d : ℕ}
    [HasStableRange d R] (e : R ≃+* S) : HasStableRange d S := by
  refine hasStableRange_iff_normalized.mpr fun a x b hab ↦ ?_
  have hab' : (e.symm ∘ x) ⬝ᵥ (e.symm ∘ a) + e.symm b = 1 := by
    simpa [dotProduct, map_sum] using congrArg e.symm hab
  obtain ⟨y, u, hu⟩ :=
    (hasStableRange_iff_normalized.mp ‹HasStableRange d R›) (e.symm ∘ a) (e.symm ∘ x) (e.symm b)
      hab'
  exact ⟨e ∘ y, e ∘ u, by simpa [dotProduct, map_sum] using congrArg e hu⟩

/-- Semiring-isomorphic semirings simultaneously satisfy or fail `Ring.HasStableRange d`. -/
theorem hasStableRange_congr {R : Type u} {S : Type v} [Semiring R] [Semiring S] (d : ℕ)
    (e : R ≃+* S) : HasStableRange d R ↔ HasStableRange d S :=
  ⟨fun _ ↦ HasStableRange.of_ringEquiv e, fun _ ↦ HasStableRange.of_ringEquiv e.symm⟩

/-- Over a commutative semiring $R$, the opposite semiring $R^{\mathrm{op}}$ has Bass stable range
at most $d$ if and only if $R$ does. -/
theorem hasStableRange_mulOpposite_of_commSemiring {R : Type u} [CommSemiring R] (d : ℕ) :
    HasStableRange d Rᵐᵒᵖ ↔ HasStableRange d R :=
  hasStableRange_congr d (RingEquiv.toOpposite R).symm

/-- A binary product $R_1 \times R_2$ of semirings has Bass stable range at most $d$ if and only if
both $R_1$ and $R_2$ have Bass stable range at most $d$. -/
theorem hasStableRange_prod_iff {R₁ : Type u} {R₂ : Type v} [Semiring R₁] [Semiring R₂] (d : ℕ) :
    HasStableRange d (R₁ × R₂) ↔ HasStableRange d R₁ ∧ HasStableRange d R₂ := by
  simp only [hasStableRange_iff_normalized]
  refine ⟨fun h ↦ ⟨fun a₁ x₁ b₁ hab₁ ↦ ?_, fun a₂ x₂ b₂ hab₂ ↦ ?_⟩,
    fun ⟨h₁, h₂⟩ a x b hab ↦ ?_⟩
  · have hab :
        (fun k ↦ (x₁ k, (0 : R₂))) ⬝ᵥ (fun k ↦ (a₁ k, (0 : R₂))) + (b₁, (1 : R₂)) = 1 := by
      ext
      · simpa [dotProduct, Prod.fst_sum] using hab₁
      · simp [dotProduct, Prod.snd_sum]
    obtain ⟨y, u, hu⟩ := h _ _ _ hab
    exact ⟨Prod.fst ∘ y, Prod.fst ∘ u,
      by simpa [dotProduct, Prod.fst_sum] using congrArg Prod.fst hu⟩
  · have hab :
        (fun k ↦ ((0 : R₁), x₂ k)) ⬝ᵥ (fun k ↦ ((0 : R₁), a₂ k)) + ((1 : R₁), b₂) = 1 := by
      ext
      · simp [dotProduct, Prod.fst_sum]
      · simpa [dotProduct, Prod.snd_sum] using hab₂
    obtain ⟨y, u, hu⟩ := h _ _ _ hab
    exact ⟨Prod.snd ∘ y, Prod.snd ∘ u,
      by simpa [dotProduct, Prod.snd_sum] using congrArg Prod.snd hu⟩
  · have hab₁ : (Prod.fst ∘ x) ⬝ᵥ (Prod.fst ∘ a) + b.1 = 1 := by
      simpa [dotProduct, Prod.fst_sum] using congrArg Prod.fst hab
    have hab₂ : (Prod.snd ∘ x) ⬝ᵥ (Prod.snd ∘ a) + b.2 = 1 := by
      simpa [dotProduct, Prod.snd_sum] using congrArg Prod.snd hab
    obtain ⟨y₁, u₁, hu₁⟩ := h₁ _ _ _ hab₁
    obtain ⟨y₂, u₂, hu₂⟩ := h₂ _ _ _ hab₂
    refine ⟨fun k ↦ (y₁ k, y₂ k), fun k ↦ (u₁ k, u₂ k), ?_⟩
    ext
    · simpa [dotProduct, Prod.fst_sum] using hu₁
    · simpa [dotProduct, Prod.snd_sum] using hu₂

/-- A binary product of semirings with Bass stable range at most $d$ has Bass stable range at most
$d$. -/
instance instHasStableRangeProd {R₁ : Type u} {R₂ : Type v} [Semiring R₁] [Semiring R₂] {d : ℕ}
    [HasStableRange d R₁] [HasStableRange d R₂] : HasStableRange d (R₁ × R₂) :=
  (hasStableRange_prod_iff d).mpr ⟨inferInstance, inferInstance⟩

/-- An arbitrary indexed product $\prod_i R_i$ of semirings has Bass stable range at most $d$ if and
only if every factor $R_i$ has Bass stable range at most $d$. -/
theorem hasStableRange_pi_iff {ι : Type u} {R : ι → Type v} [∀ i, Semiring (R i)] (d : ℕ) :
    HasStableRange d (∀ i, R i) ↔ ∀ i, HasStableRange d (R i) := by
  classical
  simp only [hasStableRange_iff_normalized]
  refine ⟨fun h i aᵢ xᵢ bᵢ habᵢ ↦ ?_, fun h a x b hab ↦ ?_⟩
  · let a' : Fin d → ∀ j, R j := fun k ↦ Function.update 0 i (aᵢ k)
    let x' : Fin d → ∀ j, R j := fun k ↦ Function.update 0 i (xᵢ k)
    let b' : ∀ j, R j := Function.update 1 i bᵢ
    have hab' : x' ⬝ᵥ a' + b' = 1 := by
      ext j
      obtain rfl | hji := eq_or_ne j i
      · simpa [dotProduct, Fintype.sum_apply, a', x', b'] using habᵢ
      · simp [dotProduct, a', x', b', hji]
    obtain ⟨y, u, hu⟩ := h a' x' b' hab'
    refine ⟨fun k ↦ y k i, fun k ↦ u k i, ?_⟩
    simpa [dotProduct, Fintype.sum_apply, a', b'] using congrFun hu i
  · choose y u hu using fun i ↦ h i (fun k ↦ a k i) (fun k ↦ x k i) (b i)
      (by simpa [dotProduct, Fintype.sum_apply] using congrFun hab i)
    refine ⟨fun k i ↦ y i k, fun k i ↦ u i k, ?_⟩
    ext i
    simpa [dotProduct, Fintype.sum_apply] using hu i

/-- An indexed product of semirings with Bass stable range at most $d$ has Bass stable range at most
$d$. -/
instance instHasStableRangePi {ι : Type u} {R : ι → Type v} [∀ i, Semiring (R i)] {d : ℕ}
    [∀ i, HasStableRange d (R i)] : HasStableRange d (∀ i, R i) :=
  (hasStableRange_pi_iff d).mpr inferInstance

/-- **Jacobson radical lifting for Bass stable range**: for any ring $R$ and any $d \ge 0$, the
quotient ring `R ⧸ Ring.jacobson R` has Bass stable range at most $d$ if and only if $R$ has Bass
stable range at most $d$. -/
theorem hasStableRange_quotient_jacobson_iff {R : Type u} [Ring R] (d : ℕ) :
    HasStableRange d (R ⧸ Ring.jacobson R) ↔ HasStableRange d R := by
  refine ⟨fun h ↦ ?_, fun _ ↦
    HasStableRange.of_surjective (Ideal.Quotient.mk (Ring.jacobson R))
      Ideal.Quotient.mk_surjective⟩
  refine hasStableRange_iff_normalized.mpr fun a x b hab ↦ ?_
  have hab' : (Ideal.Quotient.mk (Ring.jacobson R) ∘ x) ⬝ᵥ
      (Ideal.Quotient.mk (Ring.jacobson R) ∘ a) + Ideal.Quotient.mk (Ring.jacobson R) b = 1 := by
    simpa [dotProduct, map_sum] using congrArg (Ideal.Quotient.mk (Ring.jacobson R)) hab
  obtain ⟨y', v', hv'⟩ := (hasStableRange_iff_normalized.mp h) _ _ _ hab'
  choose y hy using fun k ↦ Ideal.Quotient.mk_surjective (y' k)
  choose v hv using fun k ↦ Ideal.Quotient.mk_surjective (v' k)
  let w : R := v ⬝ᵥ fun k ↦ a k + y k * b
  have hqw : Ideal.Quotient.mk (Ring.jacobson R) w = 1 := by
    calc Ideal.Quotient.mk (Ring.jacobson R) w
        = ∑ k : Fin d, Ideal.Quotient.mk (Ring.jacobson R) (v k) *
            (Ideal.Quotient.mk (Ring.jacobson R) (a k) +
              Ideal.Quotient.mk (Ring.jacobson R) (y k) *
                Ideal.Quotient.mk (Ring.jacobson R) b) := by
          simp [w, dotProduct, map_sum]
      _ = ∑ k : Fin d, v' k * (Ideal.Quotient.mk (Ring.jacobson R) (a k) +
            y' k * Ideal.Quotient.mk (Ring.jacobson R) b) := by
          refine Finset.sum_congr rfl fun k _ ↦ by rw [hy k, hv k]
      _ = 1 := hv'
  obtain ⟨u₀, hu₀⟩ :=
    isUnit_of_map_unit (Ideal.Quotient.mk (Ring.jacobson R)) w (hqw.symm ▸ isUnit_one)
  refine ⟨y, fun k ↦ ↑u₀⁻¹ * v k, ?_⟩
  calc (fun k ↦ (↑u₀⁻¹ : R) * v k) ⬝ᵥ (fun k ↦ a k + y k * b)
      = ↑u₀⁻¹ * w := by simp [w, dotProduct, Finset.mul_sum, mul_assoc]
    _ = 1 := by rw [← hu₀]; exact u₀.inv_mul

end Permanence

/-! ### Kaplansky Hermite rings, Bézout domains, and stable range two -/

section KaplanskyHermite

/-- Every Bézout integral domain is a Kaplansky Hermite ring. -/
instance IsKaplanskyHermiteRing.of_isBezout_isDomain {D : Type u} [CommRing D] [IsDomain D]
    [IsBezout D] : IsKaplanskyHermiteRing D where
  exists_mul_factor_unimodular a₀ a₁ := by
    obtain ⟨g, hg⟩ := IsBezout.span_pair_isPrincipal a₀ a₁
    have hspan : Ideal.span {a₀, a₁} = Ideal.span {g} := hg
    by_cases hg0 : g = 0
    · have ha₀ : a₀ = 0 := by
        have hmem : a₀ ∈ Ideal.span {(0 : D)} := hg0 ▸ hspan ▸ Ideal.subset_span (by simp)
        simpa using Ideal.mem_span_singleton.mp hmem
      have ha₁ : a₁ = 0 := by
        have hmem : a₁ ∈ Ideal.span {(0 : D)} := hg0 ▸ hspan ▸ Ideal.subset_span (by simp)
        simpa using Ideal.mem_span_singleton.mp hmem
      exact ⟨0, 1, 0, 1, 0, by simp [ha₀], by simp [ha₁], by ring⟩
    · have ha₀_mem : a₀ ∈ Ideal.span {g} := hspan ▸ Ideal.subset_span (by simp)
      have ha₁_mem : a₁ ∈ Ideal.span {g} := hspan ▸ Ideal.subset_span (by simp)
      have hg_mem : g ∈ Ideal.span {a₀, a₁} := hspan ▸ Ideal.mem_span_singleton_self g
      obtain ⟨c₀, hc₀⟩ := Ideal.mem_span_singleton.mp ha₀_mem
      obtain ⟨c₁, hc₁⟩ := Ideal.mem_span_singleton.mp ha₁_mem
      obtain ⟨s₀, s₁, hs⟩ := Ideal.mem_span_pair.mp hg_mem
      refine ⟨g, c₀, c₁, s₀, s₁, by rw [hc₀, mul_comm], by rw [hc₁, mul_comm], ?_⟩
      apply mul_right_cancel₀ hg0
      calc (s₀ * c₀ + s₁ * c₁) * g = s₀ * (g * c₀) + s₁ * (g * c₁) := by ring
        _ = s₀ * a₀ + s₁ * a₁ := by rw [← hc₀, ← hc₁]
        _ = 1 * g := by rw [hs, one_mul]

/-- Every Kaplansky Hermite ring is a commutative Bézout ring (`IsBezout`). -/
instance IsKaplanskyHermiteRing.isBezout {R : Type u} [CommRing R] [IsKaplanskyHermiteRing R] :
    IsBezout R := by
  rw [IsBezout.iff_span_pair_isPrincipal]
  intro a₀ a₁
  obtain ⟨g, c₀, c₁, s₀, s₁, ha₀, ha₁, hs⟩ :=
    IsKaplanskyHermiteRing.exists_mul_factor_unimodular a₀ a₁
  have hspan : Ideal.span {a₀, a₁} = Ideal.span {g} := by
    refine le_antisymm ?_ ?_
    · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨Ideal.mem_span_singleton.mpr ⟨c₀, by rw [ha₀, mul_comm]⟩,
        Ideal.mem_span_singleton.mpr ⟨c₁, by rw [ha₁, mul_comm]⟩⟩
    · rw [Ideal.span_singleton_le_iff_mem]
      have hg : s₀ * a₀ + s₁ * a₁ = g := by
        calc s₀ * a₀ + s₁ * a₁ = (s₀ * c₀ + s₁ * c₁) * g := by rw [ha₀, ha₁]; ring
          _ = g := by rw [hs, one_mul]
      rw [← hg]
      exact Ideal.add_mem _
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
  rw [hspan]
  infer_instance

/-- Every Kaplansky Hermite ring has Bass stable range at most $2$. -/
instance IsKaplanskyHermiteRing.hasStableRange_two {R : Type u} [CommRing R]
    [IsKaplanskyHermiteRing R] : HasStableRange 2 R where
  exists_unimodular_add_mul a x b z hab := by
    obtain ⟨g, c₀, c₁, s₀, s₁, ha₀, ha₁, hs⟩ :=
      IsKaplanskyHermiteRing.exists_mul_factor_unimodular (a 0) (a 1)
    let w : R := x 0 * c₀ + x 1 * c₁
    have hwg : w * g + z * b = 1 := by
      have hdot : x ⬝ᵥ a = x 0 * a 0 + x 1 * a 1 := by simp [dotProduct, Fin.sum_univ_two]
      calc w * g + z * b = x 0 * (c₀ * g) + x 1 * (c₁ * g) + z * b := by simp [w]; ring
        _ = x 0 * a 0 + x 1 * a 1 + z * b := by rw [← ha₀, ← ha₁]
        _ = x ⬝ᵥ a + z * b := by rw [hdot]
        _ = 1 := hab
    refine ⟨![-s₁ * z, s₀ * z], ![w * s₀ - c₁, w * s₁ + c₀], ?_⟩
    rw [dotProduct, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    calc (w * s₀ - c₁) * (a 0 + -s₁ * z * b) + (w * s₁ + c₀) * (a 1 + s₀ * z * b)
        = (w * s₀ - c₁) * (c₀ * g + -s₁ * z * b) + (w * s₁ + c₀) * (c₁ * g + s₀ * z * b) := by
          rw [ha₀, ha₁]
      _ = w * ((s₀ * c₀ + s₁ * c₁) * g) + (s₀ * c₀ + s₁ * c₁) * (z * b) := by ring
      _ = w * g + z * b := by rw [hs, one_mul, one_mul]
      _ = 1 := hwg

/-- Every Bézout integral domain has Bass stable range at most $2$. -/
theorem hasStableRange_two_of_isBezout_isDomain (D : Type u) [CommRing D] [IsDomain D]
    [IsBezout D] : HasStableRange 2 D :=
  inferInstance

/-- Every principal ideal domain (and hence every Euclidean domain) has Bass stable range at most
$2$. -/
theorem hasStableRange_two_of_isPrincipalIdealRing_isDomain (D : Type u) [CommRing D] [IsDomain D]
    [IsPrincipalIdealRing D] : HasStableRange 2 D :=
  inferInstance

/-- The ring of integers $\mathbb{Z}$ has Bass stable range at most $2$. -/
theorem hasStableRange_two_int : HasStableRange 2 ℤ :=
  inferInstance

/-- Concrete `[Nontrivial]` separation witness: $\mathbb{Z}$ satisfies
$\mathrm{sr}(\mathbb{Z}) \le 2$ while failing $\mathrm{sr}(\mathbb{Z}) \le 1$, strictly separating
stable range two from stable range one. -/
theorem hasStableRange_two_and_not_one_int : HasStableRange 2 ℤ ∧ ¬ HasStableRange 1 ℤ :=
  ⟨hasStableRange_two_int, fun h ↦ not_hasStableRangeOne_int (hasStableRange_one_iff.mp h)⟩

end KaplanskyHermite

end Ring

namespace Matrix

/-! ### Bass's elementary row-reduction theorem -/

section BassRowReduction

/-- **Bass's elementary row-reduction theorem (noncommutative opposite-ring form)**: let $R$ be a
ring whose opposite ring $R^{\mathrm{op}}$ satisfies `Ring.HasStableRange d Rᵐᵒᵖ` for an integer
$d \ge 1$. For every $m \ge d + 1$ and every right-unimodular row $v : \mathrm{Fin}\,m \to R$, $v$
is elementarily equivalent to `Pi.single 0 1`. -/
theorem elementaryRowEquiv_single_of_hasStableRange_mulOpposite {R : Type u} [Ring R] {d m : ℕ}
    [NeZero m] (hd : 1 ≤ d) [Ring.HasStableRange d Rᵐᵒᵖ] (hdm : d + 1 ≤ m) {v : Fin m → R}
    (hv : IsRightUnimodularRow R v) :
    ElementaryRowEquiv R v (Pi.single 0 1) := by
  obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
  have hdp : d ≤ p := by omega
  have : Nontrivial (Fin (p + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨w, hw⟩ := isRightUnimodularRow_iff.mp hv
  let a_op : Fin p → Rᵐᵒᵖ := fun k ↦ MulOpposite.op (v k.castSucc)
  let x_op : Fin p → Rᵐᵒᵖ := fun k ↦ MulOpposite.op (w k.castSucc)
  let b_op : Rᵐᵒᵖ := MulOpposite.op (v (Fin.last p))
  let z_op : Rᵐᵒᵖ := MulOpposite.op (w (Fin.last p))
  have hop : x_op ⬝ᵥ a_op + z_op * b_op = 1 := by
    apply MulOpposite.unop_injective
    rw [MulOpposite.unop_add, MulOpposite.unop_mul, MulOpposite.unop_one]
    have hsum : MulOpposite.unop (x_op ⬝ᵥ a_op) = ∑ k : Fin p, v k.castSucc * w k.castSucc := by
      simp [dotProduct, a_op, x_op]
    rw [hsum]
    simpa [dotProduct, Fin.sum_univ_castSucc, b_op, z_op] using hw
  obtain ⟨y_op, u_op, _, hu_op⟩ :=
    Ring.HasStableRange.exists_unimodular_add_mul_of_le hdp hop
  let y : Fin p → R := fun k ↦ MulOpposite.unop (y_op k)
  let u : Fin p → R := fun k ↦ MulOpposite.unop (u_op k)
  have hu : ∑ k : Fin p, (v k.castSucc + v (Fin.last p) * y k) * u k = 1 := by
    simpa [dotProduct, a_op, b_op, y, u] using congrArg MulOpposite.unop hu_op
  have hstep1 : ∀ F : Finset (Fin p),
      ElementaryRowEquiv R v (fun l : Fin (p + 1) ↦
        if hl : l = Fin.last p then v (Fin.last p)
        else
          let k : Fin p := l.castPred hl
          if k ∈ F then v k.castSucc + v (Fin.last p) * y k else v k.castSucc) := by
    intro F
    classical
    induction F using Finset.induction_on with
    | empty =>
      have heq : (fun l : Fin (p + 1) ↦
          if hl : l = Fin.last p then v (Fin.last p)
          else
            let k : Fin p := l.castPred hl
            if k ∈ (∅ : Finset (Fin p)) then v k.castSucc + v (Fin.last p) * y k
            else v k.castSucc) = v := by
        ext l
        by_cases hl : l = Fin.last p
        · subst hl; simp
        · simp [hl, Fin.castSucc_castPred]
      rw [heq]
    | @insert j F hjF ih =>
      set vF : Fin (p + 1) → R := fun l ↦
        if hl : l = Fin.last p then v (Fin.last p)
        else
          let k : Fin p := l.castPred hl
          if k ∈ F then v k.castSucc + v (Fin.last p) * y k else v k.castSucc
      have hjlast : Fin.last p ≠ j.castSucc := (Fin.castSucc_lt_last j).ne.symm
      refine ih.trans ?_
      have htr := elementaryRowEquiv_update_add_mul vF hjlast (y j)
      have hupd : Function.update vF j.castSucc (vF j.castSucc + vF (Fin.last p) * y j) =
          fun l : Fin (p + 1) ↦
            if hl : l = Fin.last p then v (Fin.last p)
            else
              let k : Fin p := l.castPred hl
              if k ∈ insert j F then v k.castSucc + v (Fin.last p) * y k else v k.castSucc := by
        ext l
        by_cases hl : l = Fin.last p
        · subst hl
          rw [Function.update_of_ne hjlast]
          simp [vF]
        · by_cases hlj : l = j.castSucc
          · subst hlj
            have hcast : (j.castSucc).castPred hjlast.symm = j := Fin.castPred_castSucc
            simp [vF, hjlast.symm, hcast, hjF]
          · have hkj : l.castPred hl ≠ j := fun h ↦ hlj (by rw [← h, Fin.castSucc_castPred])
            simp [vF, hl, hlj, hkj]
      rwa [hupd] at htr
  let v' : Fin (p + 1) → R := fun l ↦
    if hl : l = Fin.last p then v (Fin.last p)
    else v l + v (Fin.last p) * y (l.castPred hl)
  have hv_v' : ElementaryRowEquiv R v v' := by
    have h := hstep1 Finset.univ
    have heq : (fun l : Fin (p + 1) ↦
        if hl : l = Fin.last p then v (Fin.last p)
        else
          let k : Fin p := l.castPred hl
          if k ∈ (Finset.univ : Finset (Fin p)) then v k.castSucc + v (Fin.last p) * y k
          else v k.castSucc) = v' := by
      ext l
      by_cases hl : l = Fin.last p
      · subst hl; simp [v']
      · simp [v', hl, Fin.castSucc_castPred]
    rwa [heq] at h
  let c : Fin (p + 1) → R := fun l ↦
    if hl : l = Fin.last p then 0 else -u (l.castPred hl) * v (Fin.last p)
  have hv'_v'' := elementaryRowEquiv_update_add_sum v' (Fin.last p) c
  set v'' := Function.update v' (Fin.last p)
    (v' (Fin.last p) + ∑ l ∈ Finset.univ.erase (Fin.last p), v' l * c l)
  have hv''_last : v'' (Fin.last p) = 0 := by
    simp only [v'', Function.update_self]
    have hv'last : v' (Fin.last p) = v (Fin.last p) := by simp [v']
    have herase : ∑ l ∈ Finset.univ.erase (Fin.last p), v' l * c l =
        -(∑ k : Fin p, (v k.castSucc + v (Fin.last p) * y k) * u k) * v (Fin.last p) := by
      rw [_root_.neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun l hl ↦ l.castPred (Finset.mem_erase.mp hl).1)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun l₁ _ l₂ _ h ↦ by
          have := congrArg Fin.castSucc h
          rwa [Fin.castSucc_castPred, Fin.castSucc_castPred] at this)
        (fun k _ ↦ ⟨k.castSucc, Finset.mem_erase.mpr ⟨(Fin.castSucc_lt_last k).ne,
          Finset.mem_univ _⟩, Fin.castPred_castSucc⟩)
        (fun l hl ↦ ?_)
      have hne : l ≠ Fin.last p := (Finset.mem_erase.mp hl).1
      simp only [v', c, hne, ↓reduceDIte, Fin.castSucc_castPred]
      noncomm_ring
    rw [hv'last, herase, hu, neg_one_mul, add_neg_cancel]
  have hv''_unimod : IsRightUnimodularRow R v'' :=
    (hv_v'.trans hv'_v'').isRightUnimodularRow_iff.mp hv
  exact (hv_v'.trans hv'_v'').trans (elementaryRowEquiv_single_of_eq_zero 0 hv''_unimod hv''_last)

/-- Transitivity of the elementary subgroup $\mathrm{E}_m(R)$ on right-unimodular rows of length
$m \ge d + 1$ over any ring $R$ with `Ring.HasStableRange d Rᵐᵒᵖ` ($d \ge 1$). -/
theorem elementaryRowEquiv_of_hasStableRange_mulOpposite {R : Type u} [Ring R] {d m : ℕ}
    (hd : 1 ≤ d) [Ring.HasStableRange d Rᵐᵒᵖ] (hdm : d + 1 ≤ m) {u v : Fin m → R}
    (hu : IsRightUnimodularRow R u) (hv : IsRightUnimodularRow R v) :
    ElementaryRowEquiv R u v := by
  have : NeZero m := ⟨by omega⟩
  exact (elementaryRowEquiv_single_of_hasStableRange_mulOpposite hd hdm hu).trans
    (elementaryRowEquiv_single_of_hasStableRange_mulOpposite hd hdm hv).symm

/-- **Bass's elementary row-reduction theorem (commutative form)**: over a commutative ring $R$ with
`Ring.HasStableRange d R` ($d \ge 1$), every unimodular row $v : \mathrm{Fin}\,m \to R$ of length
$m \ge d + 1$ satisfies $v \sim_{\mathrm{E}} e_0$. -/
theorem elementaryRowEquiv_single_of_hasStableRange {R : Type u} [CommRing R] {d m : ℕ} [NeZero m]
    (hd : 1 ≤ d) [Ring.HasStableRange d R] (hdm : d + 1 ≤ m) {v : Fin m → R}
    (hv : Module.IsUnimodular R v) :
    ElementaryRowEquiv R v (Pi.single 0 1) := by
  have : Ring.HasStableRange d Rᵐᵒᵖ :=
    (Ring.hasStableRange_mulOpposite_of_commSemiring d).mpr inferInstance
  exact elementaryRowEquiv_single_of_hasStableRange_mulOpposite hd hdm
    (isRightUnimodularRow_iff_isUnimodular.mpr hv)

/-- Over a commutative ring $R$ with `Ring.HasStableRange d R` ($d \ge 1$), the elementary subgroup
$\mathrm{E}_m(R)$ acts transitively on unimodular rows of length $m \ge d + 1$. -/
theorem elementaryRowEquiv_of_hasStableRange {R : Type u} [CommRing R] {d m : ℕ}
    (hd : 1 ≤ d) [Ring.HasStableRange d R] (hdm : d + 1 ≤ m) {u v : Fin m → R}
    (hu : Module.IsUnimodular R u) (hv : Module.IsUnimodular R v) :
    ElementaryRowEquiv R u v := by
  have : NeZero m := ⟨by omega⟩
  exact (elementaryRowEquiv_single_of_hasStableRange hd hdm hu).trans
    (elementaryRowEquiv_single_of_hasStableRange hd hdm hv).symm

end BassRowReduction

end Matrix

namespace Ring

/-! ### Sharpness on the $2$-sphere and universal Hermite theorem for $\mathrm{sr}(R) \le 2$ -/

section StableRangeTwoHermite

/-- Sharpness of $m \ge d + 1$ on the real $2$-sphere: `Ring.sphereTwoRow` is not elementarily
equivalent to `(1, 0, 0)` over `Ring.SphereTwoCoordRing`. -/
theorem not_elementaryRowEquiv_sphereTwoRow :
    ¬ Matrix.ElementaryRowEquiv SphereTwoCoordRing sphereTwoRow (Pi.single 0 1) := fun h ↦
  not_isCompletableRow_sphereTwoRow (Matrix.IsCompletableRow.of_elementaryRowEquiv_single h.symm)

/-- The real $2$-sphere coordinate algebra `Ring.SphereTwoCoordRing` does **not** have Bass stable
range at most $2$. -/
theorem not_hasStableRange_two_sphereTwoCoordRing : ¬ HasStableRange 2 SphereTwoCoordRing :=
  fun h ↦
    not_elementaryRowEquiv_sphereTwoRow
      (@Matrix.elementaryRowEquiv_single_of_hasStableRange SphereTwoCoordRing _ 2 3 inferInstance
        (by decide) h (by decide) sphereTwoRow isUnimodular_sphereTwoRow)

/-- The real $2$-sphere coordinate algebra `Ring.SphereTwoCoordRing` is **not** a Kaplansky Hermite
ring. -/
theorem not_isKaplanskyHermiteRing_sphereTwoCoordRing :
    ¬ IsKaplanskyHermiteRing SphereTwoCoordRing := fun _ ↦
  not_hasStableRange_two_sphereTwoCoordRing inferInstance

/-- **Stable range two implies Hermite**: every commutative ring $R$ with `Ring.HasStableRange 2 R`
is an Hermite ring (every unimodular row of length $n \ge 1$ is completable, and every finitely
generated stably free $R$-module is free). -/
instance IsHermiteRing.of_hasStableRange_two {R : Type u} [CommRing R] [HasStableRange 2 R] :
    IsHermiteRing R := by
  rw [isHermiteRing_iff_forall_isCompletableRow]
  intro n
  match n with
  | 0 => intro hn; exact absurd rfl (NeZero.ne 0)
  | 1 => intro _ v hv; exact Matrix.isCompletableRow_fin_one_of_isUnimodular hv
  | 2 => intro _ v hv; exact Matrix.isCompletableRow_fin_two_of_isUnimodular hv
  | m + 3 =>
    intro _ v hv
    exact Matrix.IsCompletableRow.of_elementaryRowEquiv_single
      (Matrix.elementaryRowEquiv_single_of_hasStableRange (d := 2) (by decide) (by omega) hv).symm

/-- Every Kaplansky Hermite ring is an Hermite ring in the sense of Lam (`Ring.IsHermiteRing`). -/
theorem IsHermiteRing.of_isKaplanskyHermiteRing (R : Type u) [CommRing R]
    [IsKaplanskyHermiteRing R] : IsHermiteRing R :=
  inferInstance

/-- Every Bézout integral domain is an Hermite ring (`Ring.IsHermiteRing`). -/
theorem isHermiteRing_of_isBezout_isDomain (D : Type u) [CommRing D] [IsDomain D] [IsBezout D] :
    IsHermiteRing D :=
  inferInstance

/-- Every principal ideal domain is an Hermite ring (`Ring.IsHermiteRing`). -/
theorem isHermiteRing_of_isPrincipalIdealRing_isDomain (D : Type u) [CommRing D] [IsDomain D]
    [IsPrincipalIdealRing D] : IsHermiteRing D :=
  inferInstance

/-- Concrete `[Nontrivial]` witness: $\mathbb{Z}$ is an Hermite ring despite failing Bass stable
range one. -/
theorem isHermiteRing_int : IsHermiteRing ℤ :=
  inferInstance

end StableRangeTwoHermite

end Ring
