module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Eigenspace.Zero
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Algebra.Star.Basic
public import TauCeti.LinearAlgebra.Complex.Module
public import TauCeti.LinearAlgebra.SesquilinearForm.Balance

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
import TauCeti.LinearAlgebra.Complex.Orientation
import TauCeti.LinearAlgebra.Trace.Semilinear

/-!
# Conjugate-Linear Quaternionic Structures, Symplectic Pairings, and Even Complex Dimension

Whereas a conjugation on a complex vector space `V` is a conjugate-linear involution
`K : V →ₛₗ[starRingEnd ℂ] V` (`K (K v) = v`) cutting out a real form, its sign-flipped counterpart
`j (j v) = -v` cuts out no nonzero fixed vectors and endows `V` with a quaternionic (symplectic and
Kramers-doublet) pairing geometry:

1. **Star-ring foundations**: `PaperLib.LinearMap.IsQuaternionicMap j` (`j (j v) = -v`) bundles `j`
   into `hj.toLinearEquiv` with inverse `-j` and restricts to `j`-invariant submodules
   (`hj.restrict`); `PaperLib.LinearMap.IsConjugateCompatible H j` expresses
   `H (j v) (j w) = starRingEnd R (H v w)` (built via `LinearMap.balance H j`), and
   `PaperLib.LinearMap.twistedBilinForm H j := H.comp j` sets `Ω(v, w) = H(j(v), w)`.
2. **Kramers planes and symplectic forms over `ℂ`**: `j v = c • v ↔ v = 0`, `![v, j v]` is
   `ℂ`-linearly independent for `v ≠ 0` (`PaperLib.LinearMap.kramersPlane j v` has dimension `2`),
   and no complex line is `j`-invariant; Hermitian `j`-compatible `H` makes
   `PaperLib.LinearMap.twistedBilinForm H j` alternating and (when diagonally anisotropic)
   nondegenerate, with finite-dimensional positive definite existence.
3. **Even dimension and spectral symmetry**: `Module.finrank ℂ V` is even, `4 ∣ Module.finrank ℝ V`,
   `LinearMap.det (hj.toLinearEquiv.restrictScalarsₛₗ ℝ : V →ₗ[ℝ] V) = 1`, and any `j`-commuting
   `f : V →ₗ[ℂ] V` has `j`-paired (generalized) eigenspaces, real characteristic polynomial and
   trace, and `0 ≤ f.det.re` (`0 < f.det.re` when `IsUnit f.det` or `Function.Bijective f`).

## Main declarations

- `PaperLib.LinearMap.IsQuaternionicMap`, `PaperLib.LinearMap.IsQuaternionicMap.toLinearEquiv`,
  `PaperLib.LinearMap.IsQuaternionicMap.restrict`, `PaperLib.LinearMap.IsConjugateCompatible`,
  `PaperLib.LinearMap.IsQuaternionicMap.isConjugateCompatible_balance`,
  `PaperLib.LinearMap.twistedBilinForm`.
- `PaperLib.LinearMap.kramersPlane`, `PaperLib.LinearMap.IsQuaternionicMap.linearIndependent_pair`,
  `PaperLib.LinearMap.IsQuaternionicMap.finrank_kramersPlane`,
  `PaperLib.LinearMap.IsQuaternionicMap.finrank_ne_one_of_invariant`,
  `PaperLib.LinearMap.IsConjugateCompatible.isAlt_twistedBilinForm`,
  `PaperLib.LinearMap.IsConjugateCompatible.nondegenerate_twistedBilinForm`,
  `PaperLib.LinearMap.IsQuaternionicMap.orthogonalBilin_eq_orthogonal_twistedBilinForm`,
  `PaperLib.LinearMap.IsQuaternionicMap.exists_isConjugateCompatible_posDef`,
  `PaperLib.LinearMap.IsQuaternionicMap.exists_isAlt_nondegenerate`.
- `PaperLib.LinearMap.IsQuaternionicMap.even_finrank`,
  `PaperLib.LinearMap.IsQuaternionicMap.even_finrank_of_invariant`,
  `PaperLib.LinearMap.IsQuaternionicMap.four_dvd_finrank_real`,
  `PaperLib.LinearMap.IsQuaternionicMap.det_toRealLinearEquiv`,
  `PaperLib.LinearMap.IsQuaternionicMap.eigenspaceEquiv`,
  `PaperLib.LinearMap.IsQuaternionicMap.maxGenEigenspaceEquiv`,
  `PaperLib.LinearMap.IsQuaternionicMap.map_conj_charpoly`,
  `PaperLib.LinearMap.IsQuaternionicMap.trace_im_eq_zero`,
  `PaperLib.LinearMap.IsQuaternionicMap.det_im_eq_zero`,
  `PaperLib.LinearMap.IsQuaternionicMap.det_re_nonneg`,
  `PaperLib.LinearMap.IsQuaternionicMap.det_re_pos_of_bijective`,
  `PaperLib.LinearMap.stdQuaternionicMap`, `PaperLib.LinearMap.stdConjInvolution`,
  `PaperLib.LinearMap.stdQuaternionicEnd`.

## References

- Daniel Huybrechts, *Complex Geometry: An Introduction*, Springer, 2005
  (DOI: `10.1007/b137952`).
- Nicolas Bourbaki, *Algebra. I. Chapters 1–3*, Springer, 1989 (ISBN: `3-540-64243-9`).
- Roger A. Horn and Charles R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press,
  2013 (DOI: `10.1017/cbo9781139020411`).
- Fuzhen Zhang, *Quaternions and matrices of quaternions*, Linear Algebra and its Applications
  **251** (1997), 21–57 (DOI: `10.1016/0024-3795(95)00543-9`).
-/

public section

namespace PaperLib

namespace LinearMap

/-! ### Quaternionic maps, conjugate-compatible sesquilinear forms, and twisted bilinear forms -/

section StarRing

variable {R V : Type*} [CommRing R] [StarRing R] [AddCommGroup V] [Module R V]

/-- A `starRingEnd R`-semilinear endomorphism `j : V →ₛₗ[starRingEnd R] V` is a **quaternionic map**
(or **anti-involution**) if `j (j v) = -v` for all `v : V`. -/
@[expose] def IsQuaternionicMap (j : V →ₛₗ[starRingEnd R] V) : Prop := ∀ v : V, j (j v) = -v

/-- Characterization of quaternionic maps as `∀ v, j (j v) = -v`. -/
@[grind =] theorem isQuaternionicMap_iff {j : V →ₛₗ[starRingEnd R] V} :
    IsQuaternionicMap j ↔ ∀ v : V, j (j v) = -v := Iff.rfl

namespace IsQuaternionicMap

/-- Applying a quaternionic map twice negates the vector. -/
theorem apply_apply {j : V →ₛₗ[starRingEnd R] V} (hj : IsQuaternionicMap j) (v : V) :
    j (j v) = -v := hj v

/-- The negation `-j` of a quaternionic map `j` is again a quaternionic map. -/
theorem neg {j : V →ₛₗ[starRingEnd R] V} (hj : IsQuaternionicMap j) :
    IsQuaternionicMap (-j) := fun v ↦ by simp [hj.apply_apply]

/-- A quaternionic map is bijective, with two-sided inverse `-j`. -/
theorem bijective {j : V →ₛₗ[starRingEnd R] V} (hj : IsQuaternionicMap j) :
    Function.Bijective j :=
  Function.bijective_iff_has_inverse.mpr
    ⟨fun v ↦ -j v, fun v ↦ by simp [hj.apply_apply], fun v ↦ by simp [hj.apply_apply]⟩

/-- Every quaternionic map is injective. -/
theorem injective {j : V →ₛₗ[starRingEnd R] V} (hj : IsQuaternionicMap j) :
    Function.Injective j := hj.bijective.1

/-- Every quaternionic map is surjective. -/
theorem surjective {j : V →ₛₗ[starRingEnd R] V} (hj : IsQuaternionicMap j) :
    Function.Surjective j := hj.bijective.2

/-- A quaternionic map sends nonzero vectors to nonzero vectors. -/
theorem map_ne_zero {j : V →ₛₗ[starRingEnd R] V} (hj : IsQuaternionicMap j) {v : V}
    (hv : v ≠ 0) : j v ≠ 0 := fun h0 ↦ hv (hj.injective (h0.trans (map_zero j).symm))

/-- A quaternionic map `j` bundled as a `starRingEnd R`-semilinear automorphism
`V ≃ₛₗ[starRingEnd R] V`, with explicit inverse `-j`. -/
@[expose] def toLinearEquiv {j : V →ₛₗ[starRingEnd R] V} (hj : IsQuaternionicMap j) :
    V ≃ₛₗ[starRingEnd R] V where
  toLinearMap := j
  invFun v := -j v
  left_inv v := by simp [hj.apply_apply]
  right_inv v := by simp [hj.apply_apply]

/-- Definitional expansion of `IsQuaternionicMap.toLinearEquiv`. -/
theorem toLinearEquiv_def {j : V →ₛₗ[starRingEnd R] V} (hj : IsQuaternionicMap j) :
    hj.toLinearEquiv = ⟨j, fun v ↦ -j v, fun v ↦ by simp [hj.apply_apply],
      fun v ↦ by simp [hj.apply_apply]⟩ := rfl

/-- Forward application of `hj.toLinearEquiv` equals `j`. -/
@[simp, grind =] theorem toLinearEquiv_apply {j : V →ₛₗ[starRingEnd R] V}
    (hj : IsQuaternionicMap j) (v : V) : hj.toLinearEquiv v = j v := rfl

/-- Inverse application of `hj.toLinearEquiv` equals `-j`. -/
@[simp, grind =] theorem toLinearEquiv_symm_apply {j : V →ₛₗ[starRingEnd R] V}
    (hj : IsQuaternionicMap j) (v : V) : hj.toLinearEquiv.symm v = -j v := rfl

/-- The underlying semilinear map of `hj.toLinearEquiv` is `j`. -/
@[simp] theorem toLinearEquiv_toLinearMap {j : V →ₛₗ[starRingEnd R] V} (hj : IsQuaternionicMap j) :
    (hj.toLinearEquiv : V →ₛₗ[starRingEnd R] V) = j := rfl

/-- Restricting a `starRingEnd R`-semilinear map `j` to a `j`-invariant submodule `U`. -/
@[expose] def restrictSubmodule (j : V →ₛₗ[starRingEnd R] V) (U : Submodule R V)
    (hU : ∀ u ∈ U, j u ∈ U) : U →ₛₗ[starRingEnd R] U where
  toFun u := ⟨j u.val, hU u.val u.property⟩
  map_add' u w := Subtype.ext (map_add j u.val w.val)
  map_smul' c u := Subtype.ext (map_smulₛₗ j c u.val)

/-- Coercion of `restrictSubmodule j U hU u` to `V` equals `j u`. -/
@[simp, grind =]
theorem coe_restrictSubmodule_apply (j : V →ₛₗ[starRingEnd R] V) (U : Submodule R V)
    (hU : ∀ u ∈ U, j u ∈ U) (u : U) : (restrictSubmodule j U hU u : V) = j u := rfl

/-- The restriction of a quaternionic map `j` to a `j`-invariant `R`-submodule `U` is again a
quaternionic map on `U`. -/
theorem restrict {j : V →ₛₗ[starRingEnd R] V} (hj : IsQuaternionicMap j) {U : Submodule R V}
    (hU : ∀ u ∈ U, j u ∈ U) : IsQuaternionicMap (restrictSubmodule j U hU) :=
  fun u ↦ Subtype.ext (hj.apply_apply u.val)

/-- Transporting a quaternionic map along an `R`-linear equivalence `e : V ≃ₗ[R] W` yields a
quaternionic map on `W`. -/
theorem conjLinearEquiv {W : Type*} [AddCommGroup W] [Module R W] {j : V →ₛₗ[starRingEnd R] V}
    (hj : IsQuaternionicMap j) (e : V ≃ₗ[R] W) :
    IsQuaternionicMap ((e : V →ₗ[R] W) ∘ₛₗ j ∘ₛₗ (e.symm : W →ₗ[R] V)) :=
  fun w ↦ by simp [hj.apply_apply]

end IsQuaternionicMap

/-- Negating a `starRingEnd R`-semilinear endomorphism preserves `IsQuaternionicMap`. -/
theorem isQuaternionicMap_neg_iff {j : V →ₛₗ[starRingEnd R] V} :
    IsQuaternionicMap (-j) ↔ IsQuaternionicMap j :=
  ⟨fun h ↦ neg_neg j ▸ h.neg, IsQuaternionicMap.neg⟩

/-- A sesquilinear form `H : V →ₗ⋆[R] V →ₗ[R] R` is **conjugate-compatible** (`j`-compatible) with
`j : V →ₛₗ[starRingEnd R] V` if `H (j v) (j w) = starRingEnd R (H v w)` for all `v, w : V`. -/
@[expose] def IsConjugateCompatible (H : V →ₗ⋆[R] V →ₗ[R] R) (j : V →ₛₗ[starRingEnd R] V) : Prop :=
  ∀ v w : V, H (j v) (j w) = starRingEnd R (H v w)

/-- Characterization of conjugate-compatibility as
`∀ v w, H (j v) (j w) = starRingEnd R (H v w)`. -/
@[grind =] theorem isConjugateCompatible_iff {H : V →ₗ⋆[R] V →ₗ[R] R}
    {j : V →ₛₗ[starRingEnd R] V} :
    IsConjugateCompatible H j ↔ ∀ v w : V, H (j v) (j w) = starRingEnd R (H v w) := Iff.rfl

/-- Evaluation law `H (j v) (j w) = starRingEnd R (H v w)` for `j`-compatible `H`. -/
theorem IsConjugateCompatible.apply {H : V →ₗ⋆[R] V →ₗ[R] R} {j : V →ₛₗ[starRingEnd R] V}
    (h : IsConjugateCompatible H j) (v w : V) :
    H (j v) (j w) = starRingEnd R (H v w) := h v w

/-- The zero sesquilinear form is conjugate-compatible with any `j`. -/
theorem isConjugateCompatible_zero (j : V →ₛₗ[starRingEnd R] V) :
    IsConjugateCompatible (0 : V →ₗ⋆[R] V →ₗ[R] R) j := fun _ _ ↦ by simp

/-- The sum of two `j`-compatible sesquilinear forms is `j`-compatible. -/
theorem IsConjugateCompatible.add {H₁ H₂ : V →ₗ⋆[R] V →ₗ[R] R} {j : V →ₛₗ[starRingEnd R] V}
    (h₁ : IsConjugateCompatible H₁ j) (h₂ : IsConjugateCompatible H₂ j) :
    IsConjugateCompatible (H₁ + H₂) j := fun v w ↦ by simp [h₁.apply, h₂.apply]

/-- The negation of a `j`-compatible sesquilinear form is `j`-compatible. -/
theorem IsConjugateCompatible.neg {H : V →ₗ⋆[R] V →ₗ[R] R} {j : V →ₛₗ[starRingEnd R] V}
    (h : IsConjugateCompatible H j) :
    IsConjugateCompatible (-H) j := fun v w ↦ by simp [h.apply]

/-- The difference of two `j`-compatible sesquilinear forms is `j`-compatible. -/
theorem IsConjugateCompatible.sub {H₁ H₂ : V →ₗ⋆[R] V →ₗ[R] R} {j : V →ₛₗ[starRingEnd R] V}
    (h₁ : IsConjugateCompatible H₁ j) (h₂ : IsConjugateCompatible H₂ j) :
    IsConjugateCompatible (H₁ - H₂) j := fun v w ↦ by simp [h₁.apply, h₂.apply]

/-- Balancing any sesquilinear form `H` against a quaternionic map `j` via `LinearMap.balance H j`
produces a `j`-compatible sesquilinear form. -/
theorem IsQuaternionicMap.isConjugateCompatible_balance {j : V →ₛₗ[starRingEnd R] V}
    (hj : IsQuaternionicMap j) (H : V →ₗ⋆[R] V →ₗ[R] R) :
    IsConjugateCompatible (_root_.LinearMap.balance H j) j :=
  _root_.LinearMap.balance_map_map (ε := (-1 : R)) (by simp)
    (fun x ↦ by simpa using hj.apply_apply x)

/-- The **`j`-twisted bilinear form** `Ω_{H, j} : LinearMap.BilinForm R V` attached to a
sesquilinear form `H : V →ₗ⋆[R] V →ₗ[R] R` and `j : V →ₛₗ[starRingEnd R] V`, defined by
`Ω_{H, j}(v, w) = H(j(v), w)`. -/
@[expose] def twistedBilinForm (H : V →ₗ⋆[R] V →ₗ[R] R) (j : V →ₛₗ[starRingEnd R] V) :
    _root_.LinearMap.BilinForm R V := H.comp j

/-- Definitional expansion of `PaperLib.LinearMap.twistedBilinForm`. -/
theorem twistedBilinForm_def (H : V →ₗ⋆[R] V →ₗ[R] R) (j : V →ₛₗ[starRingEnd R] V) :
    twistedBilinForm H j = H.comp j := rfl

/-- Pointwise evaluation formula for `PaperLib.LinearMap.twistedBilinForm`. -/
@[simp, grind =] theorem twistedBilinForm_apply (H : V →ₗ⋆[R] V →ₗ[R] R)
    (j : V →ₛₗ[starRingEnd R] V) (v w : V) : twistedBilinForm H j v w = H (j v) w := rfl

/-- Evaluating `twistedBilinForm H j` on `(v, j v)` gives `H (j v) (j v)`. -/
theorem twistedBilinForm_apply_self_right (H : V →ₗ⋆[R] V →ₗ[R] R) (j : V →ₛₗ[starRingEnd R] V)
    (v : V) : twistedBilinForm H j v (j v) = H (j v) (j v) := rfl

/-- If `j` is a quaternionic map and `H` is `j`-compatible, then `twistedBilinForm H j` satisfies
`Ω(j v, j w) = starRingEnd R (Ω(v, w))`. -/
theorem IsConjugateCompatible.twistedBilinForm_map_map {H : V →ₗ⋆[R] V →ₗ[R] R}
    {j : V →ₛₗ[starRingEnd R] V} (hcomp : IsConjugateCompatible H j) (hj : IsQuaternionicMap j)
    (v w : V) :
    twistedBilinForm H j (j v) (j w) = starRingEnd R (twistedBilinForm H j v w) := by
  calc twistedBilinForm H j (j v) (j w)
      = -H v (j w) := by
          rw [twistedBilinForm_apply, hj.apply_apply, map_neg, _root_.LinearMap.neg_apply]
    _ = -starRingEnd R (H (j v) (j (j w))) := by rw [hcomp.apply v (j w), starRingEnd_self_apply]
    _ = starRingEnd R (twistedBilinForm H j v w) := by
          rw [hj.apply_apply, map_neg, map_neg, neg_neg, twistedBilinForm_apply]

/-- If `j` is a quaternionic map and `H` is Hermitian (`H.IsSymm`) and `j`-compatible, then
`twistedBilinForm H j` is skew-symmetric: `Ω(v, w) = -Ω(w, v)`. -/
theorem IsConjugateCompatible.twistedBilinForm_skew {H : V →ₗ⋆[R] V →ₗ[R] R}
    {j : V →ₛₗ[starRingEnd R] V} (hH : H.IsSymm) (hcomp : IsConjugateCompatible H j)
    (hj : IsQuaternionicMap j) (v w : V) :
    twistedBilinForm H j v w = -twistedBilinForm H j w v := by
  calc twistedBilinForm H j v w
      = starRingEnd R (H (j (j v)) (j w)) := by
          rw [twistedBilinForm_apply, hcomp.apply (j v) w, starRingEnd_self_apply]
    _ = -starRingEnd R (H v (j w)) := by
          rw [hj.apply_apply, map_neg, _root_.LinearMap.neg_apply, map_neg]
    _ = -twistedBilinForm H j w v := by rw [hH.eq v (j w), twistedBilinForm_apply]

/-- Under diagonal anisotropy `∀ v, H v v = 0 → v = 0` and `hj : IsQuaternionicMap j`, the twisted
bilinear form `twistedBilinForm H j` is left-separating. -/
theorem IsQuaternionicMap.separatingLeft_twistedBilinForm {H : V →ₗ⋆[R] V →ₗ[R] R}
    {j : V →ₛₗ[starRingEnd R] V} (hj : IsQuaternionicMap j) (haniso : ∀ v : V, H v v = 0 → v = 0) :
    (twistedBilinForm H j).SeparatingLeft := fun v hv ↦
  hj.injective ((haniso (j v) (hv (j v))).trans (map_zero j).symm)

/-- Under diagonal anisotropy `∀ v, H v v = 0 → v = 0` of a `j`-compatible form `H`, the twisted
bilinear form `twistedBilinForm H j` is left-separating. -/
theorem IsConjugateCompatible.separatingLeft_twistedBilinForm {H : V →ₗ⋆[R] V →ₗ[R] R}
    {j : V →ₛₗ[starRingEnd R] V} (hcomp : IsConjugateCompatible H j)
    (haniso : ∀ v : V, H v v = 0 → v = 0) :
    (twistedBilinForm H j).SeparatingLeft := fun v hv ↦ by
  have hvv : starRingEnd R (H v v) = 0 := by rw [← hcomp.apply v v]; exact hv (j v)
  exact haniso v (by simpa [starRingEnd_self_apply] using congrArg (starRingEnd R) hvv)

/-- For any `j`-invariant `R`-submodule `U`, its `H`-orthogonal complement `U.orthogonalBilin H`
coincides with its `Ω_{H, j}`-orthogonal complement `(twistedBilinForm H j).orthogonal U`. -/
theorem IsQuaternionicMap.orthogonalBilin_eq_orthogonal_twistedBilinForm
    {j : V →ₛₗ[starRingEnd R] V} (hj : IsQuaternionicMap j) (H : V →ₗ⋆[R] V →ₗ[R] R)
    {U : Submodule R V} (hU : ∀ u ∈ U, j u ∈ U) :
    U.orthogonalBilin H = (twistedBilinForm H j).orthogonal U := by
  ext w
  simp only [Submodule.mem_orthogonalBilin, _root_.LinearMap.BilinForm.mem_orthogonal_iff,
    twistedBilinForm_apply]
  refine ⟨fun hw u hu ↦ hw (j u) (hU u hu), fun hw u hu ↦ ?_⟩
  simpa [hj.apply_apply] using hw (-j u) (neg_mem (hU u hu))

/-- For any `j`-compatible sesquilinear form `H` and `j`-invariant `R`-submodule `U`, the
`H`-orthogonal complement `U.orthogonalBilin H` is again `j`-invariant. -/
theorem IsConjugateCompatible.mapsTo_orthogonalBilin {H : V →ₗ⋆[R] V →ₗ[R] R}
    {j : V →ₛₗ[starRingEnd R] V} (hcomp : IsConjugateCompatible H j) (hj : IsQuaternionicMap j)
    {U : Submodule R V} (hU : ∀ u ∈ U, j u ∈ U) :
    ∀ w ∈ U.orthogonalBilin H, j w ∈ U.orthogonalBilin H := by
  intro w hw
  rw [Submodule.mem_orthogonalBilin] at hw ⊢
  intro u hu
  have h1 : starRingEnd R (H u (j w)) = 0 := by
    rw [← hcomp.apply u (j w), hj.apply_apply, map_neg, hw (j u) (hU u hu), neg_zero]
  simpa [starRingEnd_self_apply] using congrArg (starRingEnd R) h1

end StarRing

/-! ### Kramers doublets and symplectic form correspondence over `ℂ` -/

section Complex

open scoped ComplexOrder

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The **Kramers plane** `P_j(v) := span_ℂ {v, j(v)}` spanned by `v` and `j v`. -/
@[expose] def kramersPlane (j : V →ₛₗ[starRingEnd ℂ] V) (v : V) : Submodule ℂ V :=
  Submodule.span ℂ ({v, j v} : Set V)

/-- Definitional expansion of `PaperLib.LinearMap.kramersPlane`. -/
theorem kramersPlane_def (j : V →ₛₗ[starRingEnd ℂ] V) (v : V) :
    kramersPlane j v = Submodule.span ℂ ({v, j v} : Set V) := rfl

/-- The Kramers plane at `0` is `⊥`. -/
@[simp] theorem kramersPlane_zero (j : V →ₛₗ[starRingEnd ℂ] V) : kramersPlane j 0 = ⊥ := by
  simp [kramersPlane]

/-- Every vector `v` lies in its Kramers plane `kramersPlane j v`. -/
theorem self_mem_kramersPlane (j : V →ₛₗ[starRingEnd ℂ] V) (v : V) : v ∈ kramersPlane j v :=
  Submodule.subset_span (Set.mem_insert v {j v})

/-- The image `j v` lies in the Kramers plane `kramersPlane j v`. -/
theorem map_self_mem_kramersPlane (j : V →ₛₗ[starRingEnd ℂ] V) (v : V) :
    j v ∈ kramersPlane j v := Submodule.subset_span (Set.mem_insert_of_mem v rfl)

namespace IsQuaternionicMap

/-- Over `ℂ`, a quaternionic structure fixes only `0`: `j v = v ↔ v = 0`. -/
theorem apply_eq_self_iff {j : V →ₛₗ[starRingEnd ℂ] V} (hj : IsQuaternionicMap j) {v : V} :
    j v = v ↔ v = 0 := by
  refine ⟨fun hv ↦ ?_, fun hv ↦ by simp [hv]⟩
  have hneg : v = -v := by simpa [hv] using hj.apply_apply v
  have htwo : (2 : ℂ) • v = 0 := by rw [two_smul]; nth_rw 2 [hneg]; exact add_neg_cancel v
  exact (smul_eq_zero.mp htwo).resolve_left two_ne_zero

/-- Over `ℂ`, a quaternionic structure scales no nonzero vector: `j v = c • v ↔ v = 0`. -/
theorem apply_eq_smul_iff {j : V →ₛₗ[starRingEnd ℂ] V} (hj : IsQuaternionicMap j) (c : ℂ)
    {v : V} : j v = c • v ↔ v = 0 := by
  refine ⟨fun hv ↦ ?_, fun hv ↦ by simp [hv]⟩
  have hsq : j (j v) = (Complex.normSq c : ℂ) • v := by
    rw [hv, map_smulₛₗ, hv, smul_smul, mul_comm, Complex.mul_conj]
  rw [hj.apply_apply] at hsq
  have hsum : ((Complex.normSq c + 1 : ℝ) : ℂ) • v = 0 := by
    rw [Complex.ofReal_add, Complex.ofReal_one, add_smul, one_smul, ← hsq, neg_add_cancel]
  have hne : ((Complex.normSq c + 1 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (add_pos_of_nonneg_of_pos (Complex.normSq_nonneg c) one_pos).ne'
  exact (smul_eq_zero.mp hsum).resolve_left hne

/-- **Kramers linear independence**: for every nonzero vector `v ≠ 0`, the pair `![v, j v]` is
`ℂ`-linearly independent. -/
theorem linearIndependent_pair {j : V →ₛₗ[starRingEnd ℂ] V} (hj : IsQuaternionicMap j) {v : V}
    (hv : v ≠ 0) : LinearIndependent ℂ ![v, j v] := by
  rw [LinearIndependent.pair_iff]
  intro a b hab
  have hjab : starRingEnd ℂ a • j v - starRingEnd ℂ b • v = 0 := by
    have h1 := congrArg j hab
    rw [map_add, map_smulₛₗ, map_smulₛₗ, hj.apply_apply, smul_neg, map_zero, ← sub_eq_add_neg] at h1
    exact h1
  have hcomb : ((Complex.normSq a + Complex.normSq b : ℝ) : ℂ) • v = 0 := by
    calc ((Complex.normSq a + Complex.normSq b : ℝ) : ℂ) • v
        = (starRingEnd ℂ a * a + b * starRingEnd ℂ b) • v := by
            rw [Complex.ofReal_add, ← Complex.mul_conj a, mul_comm a, ← Complex.mul_conj b]
      _ = starRingEnd ℂ a • (a • v + b • j v) -
            b • (starRingEnd ℂ a • j v - starRingEnd ℂ b • v) := by
            simp only [add_smul, smul_add, smul_sub, smul_smul]
            rw [mul_comm b (starRingEnd ℂ a)]
            abel
      _ = 0 := by rw [hab, hjab, smul_zero, smul_zero, sub_zero]
  have hnorm : Complex.normSq a + Complex.normSq b = 0 :=
    Complex.ofReal_eq_zero.mp ((smul_eq_zero.mp hcomb).resolve_right hv)
  have ha0 : Complex.normSq a = 0 :=
    le_antisymm (by linarith [Complex.normSq_nonneg b]) (Complex.normSq_nonneg a)
  have hb0 : Complex.normSq b = 0 :=
    le_antisymm (by linarith [Complex.normSq_nonneg a]) (Complex.normSq_nonneg b)
  exact ⟨Complex.normSq_eq_zero.mp ha0, Complex.normSq_eq_zero.mp hb0⟩

/-- For any quaternionic structure `j`, the Kramers plane `kramersPlane j v` is `j`-invariant. -/
theorem mapsTo_kramersPlane {j : V →ₛₗ[starRingEnd ℂ] V} (hj : IsQuaternionicMap j) (v : V) :
    ∀ x ∈ kramersPlane j v, j x ∈ kramersPlane j v := by
  intro x hx
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hx
  rw [map_add, map_smulₛₗ, map_smulₛₗ, hj.apply_apply, smul_neg]
  exact add_mem (Submodule.smul_mem _ _ (map_self_mem_kramersPlane j v))
    (neg_mem (Submodule.smul_mem _ _ (self_mem_kramersPlane j v)))

/-- For every nonzero vector `v ≠ 0`, `kramersPlane j v` has complex dimension `2`. -/
theorem finrank_kramersPlane {j : V →ₛₗ[starRingEnd ℂ] V} (hj : IsQuaternionicMap j) {v : V}
    (hv : v ≠ 0) : Module.finrank ℂ (kramersPlane j v) = 2 := by
  rw [kramersPlane_def, ← Matrix.range_cons_cons_empty v (j v) ![],
    finrank_span_eq_card (hj.linearIndependent_pair hv), Fintype.card_fin]

/-- **Absence of `j`-invariant complex lines**: no `1`-dimensional `ℂ`-subspace of `V` is
`j`-invariant. -/
theorem finrank_ne_one_of_invariant {j : V →ₛₗ[starRingEnd ℂ] V} (hj : IsQuaternionicMap j)
    {U : Submodule ℂ V} (hU : ∀ u ∈ U, j u ∈ U) : Module.finrank ℂ U ≠ 1 := by
  intro h1
  obtain ⟨u, hu0, hspan⟩ := finrank_eq_one_iff'.mp h1
  obtain ⟨c, hc⟩ := hspan ⟨j u.val, hU u.val u.property⟩
  have hcu : j u.val = c • u.val := by simpa using congrArg Subtype.val hc.symm
  exact hu0 (Subtype.ext ((hj.apply_eq_smul_iff c).mp hcu))

end IsQuaternionicMap

namespace IsConjugateCompatible

/-- Over `ℂ`, if `j` is a quaternionic structure and `H` is Hermitian and `j`-compatible, then the
twisted bilinear form `twistedBilinForm H j` is alternating: `Ω(v, v) = 0` for all `v : V`. -/
theorem isAlt_twistedBilinForm {H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} {j : V →ₛₗ[starRingEnd ℂ] V}
    (hH : H.IsSymm) (hcomp : IsConjugateCompatible H j) (hj : IsQuaternionicMap j) :
    (twistedBilinForm H j).IsAlt := fun v ↦ by
  have hskew := hcomp.twistedBilinForm_skew hH hj v v
  linear_combination hskew / 2

/-- Every vector `v` is `H`-orthogonal to `j v` (`H v (j v) = 0`) for any Hermitian `j`-compatible
sesquilinear form `H`. -/
theorem sesq_apply_self_apply_eq_zero {H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} {j : V →ₛₗ[starRingEnd ℂ] V}
    (hH : H.IsSymm) (hcomp : IsConjugateCompatible H j) (hj : IsQuaternionicMap j) (v : V) :
    H v (j v) = 0 := by
  have halt : H (j v) v = 0 := hcomp.isAlt_twistedBilinForm hH hj v
  rw [← hH.eq (j v) v, halt, map_zero]

/-- Under diagonal anisotropy `∀ v, H v v = 0 → v = 0` of a Hermitian `j`-compatible form `H`, the
twisted bilinear form `twistedBilinForm H j` is right-separating. -/
theorem separatingRight_twistedBilinForm {H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} {j : V →ₛₗ[starRingEnd ℂ] V}
    (hH : H.IsSymm) (hcomp : IsConjugateCompatible H j) (hj : IsQuaternionicMap j)
    (haniso : ∀ v : V, H v v = 0 → v = 0) :
    (twistedBilinForm H j).SeparatingRight := fun w hw ↦
  hj.separatingLeft_twistedBilinForm haniso w fun v ↦
    (hcomp.isAlt_twistedBilinForm hH hj).isRefl v w (hw v)

/-- Under diagonal anisotropy `∀ v, H v v = 0 → v = 0` of a Hermitian `j`-compatible form `H`, the
twisted bilinear form `twistedBilinForm H j` is nondegenerate. -/
theorem nondegenerate_twistedBilinForm {H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} {j : V →ₛₗ[starRingEnd ℂ] V}
    (hH : H.IsSymm) (hcomp : IsConjugateCompatible H j) (hj : IsQuaternionicMap j)
    (haniso : ∀ v : V, H v v = 0 → v = 0) :
    (twistedBilinForm H j).Nondegenerate :=
  ⟨hcomp.separatingLeft_twistedBilinForm haniso,
    hcomp.separatingRight_twistedBilinForm hH hj haniso⟩

end IsConjugateCompatible

namespace IsQuaternionicMap

/-- **Existence of `j`-compatible positive definite Hermitian forms**: every finite-dimensional
complex vector space `V` equipped with a quaternionic structure `j` admits a Hermitian,
`j`-compatible sesquilinear form `H` satisfying `0 < (H v v).re` for `v ≠ 0`, `(H v v).im = 0`,
and `H v v = 0 → v = 0`. -/
theorem exists_isConjugateCompatible_posDef [FiniteDimensional ℂ V]
    {j : V →ₛₗ[starRingEnd ℂ] V} (hj : IsQuaternionicMap j) :
    ∃ H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ,
      H.IsSymm ∧ IsConjugateCompatible H j ∧
        (∀ v ≠ 0, 0 < (H v v).re) ∧ (∀ v, (H v v).im = 0) ∧ (∀ v, H v v = 0 → v = 0) := by
  classical
  let b := Module.finBasis ℂ V
  let H₀ : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ :=
    { toFun := fun x ↦
        { toFun := fun y ↦ ∑ i, starRingEnd ℂ (b.repr x i) * b.repr y i
          map_add' := fun y z ↦ by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun c y ↦ by simp [mul_left_comm, Finset.mul_sum] }
      map_add' := fun x y ↦ by ext z; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by ext z; simp [mul_assoc, Finset.mul_sum] }
  have hH₀symm : H₀.IsSymm := ⟨fun x y ↦ by
    simp only [H₀, _root_.LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_mul, Complex.conj_conj]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _⟩
  have hH₀nonneg : H₀.IsNonneg :=
    ⟨fun x ↦ Finset.sum_nonneg fun i _ ↦ star_mul_self_nonneg (b.repr x i)⟩
  have hH₀def : ∀ x : V, H₀ x x = 0 → x = 0 := fun x hx ↦ by
    refine b.repr.map_eq_zero_iff.mp (Finsupp.ext fun i ↦ ?_)
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun k (_ : k ∈ Finset.univ) ↦ star_mul_self_nonneg (b.repr x k))).mp hx i
      (Finset.mem_univ i)
    simpa [mul_eq_zero, or_self] using hi
  let H := _root_.LinearMap.balance H₀ j
  have hHnonneg : H.IsNonneg := _root_.LinearMap.isNonneg_balance hH₀nonneg j
  have hHaniso : ∀ v : V, H v v = 0 → v = 0 := fun v hv ↦ by
    by_contra hv0
    exact _root_.LinearMap.balance_apply_self_ne_zero hH₀nonneg j (mt (hH₀def v) hv0) hv
  refine ⟨H, _root_.LinearMap.isSymm_balance hH₀symm j, hj.isConjugateCompatible_balance H₀,
    fun v hv0 ↦ ?_, fun v ↦ (Complex.nonneg_iff.mp (hHnonneg.nonneg v)).2.symm, hHaniso⟩
  obtain ⟨hre0, him0⟩ := Complex.nonneg_iff.mp (hHnonneg.nonneg v)
  exact lt_of_le_of_ne hre0 fun hre_eq ↦ hv0 (hHaniso v (Complex.ext hre_eq.symm him0.symm))

/-- Every finite-dimensional complex vector space admitting a quaternionic structure carries a
nondegenerate alternating `ℂ`-bilinear form. -/
theorem exists_isAlt_nondegenerate [FiniteDimensional ℂ V] {j : V →ₛₗ[starRingEnd ℂ] V}
    (hj : IsQuaternionicMap j) :
    ∃ Ω : _root_.LinearMap.BilinForm ℂ V, Ω.IsAlt ∧ Ω.Nondegenerate := by
  obtain ⟨H, hHsymm, hHcomp, -, -, hHaniso⟩ := hj.exists_isConjugateCompatible_posDef
  exact ⟨twistedBilinForm H j, hHcomp.isAlt_twistedBilinForm hHsymm hj,
    hHcomp.nondegenerate_twistedBilinForm hHsymm hj hHaniso⟩

end IsQuaternionicMap

end Complex

/-! ### Even complex dimension and spectral symmetry of quaternionic endomorphisms -/

section Spectrum

open Polynomial

private theorem eval_zero_re_nonneg_of_factor {p f q : ℂ[X]} (hpq : p = f * q)
    (hmon : p.Monic) (hconj : p.map (starRingEnd ℂ) = p)
    (hfmon : f.Monic) (hfconj : f.map (starRingEnd ℂ) = f)
    (hq_ih : q.Monic → q.map (starRingEnd ℂ) = q → 0 ≤ (q.eval 0).re ∧ (q.eval 0).im = 0)
    (hf0_re : 0 ≤ (f.eval 0).re) (hf0_im : (f.eval 0).im = 0) :
    0 ≤ (p.eval 0).re ∧ (p.eval 0).im = 0 := by
  have hqmon : q.Monic := hfmon.of_mul_monic_left (hpq ▸ hmon)
  have hqconj : q.map (starRingEnd ℂ) = q := mul_left_cancel₀ hfmon.ne_zero <| by
    calc f * q.map (starRingEnd ℂ)
        = f.map (starRingEnd ℂ) * q.map (starRingEnd ℂ) := by rw [hfconj]
      _ = p.map (starRingEnd ℂ) := by rw [← Polynomial.map_mul, ← hpq]
      _ = f * q := by rw [hconj, hpq]
  obtain ⟨hqre, hqim⟩ := hq_ih hqmon hqconj
  rw [hpq, eval_mul]
  refine ⟨?_, by simp only [Complex.mul_im, hf0_im, hqim, mul_zero, zero_mul, add_zero]⟩
  simp only [Complex.mul_re, hf0_im, hqim, mul_zero, sub_zero]
  exact mul_nonneg hf0_re hqre

private theorem eval_zero_re_nonneg_of_map_conj_aux {n : ℕ} :
    ∀ {p : ℂ[X]}, p.natDegree = n → p.Monic → p.map (starRingEnd ℂ) = p →
      (∀ r : ℝ, Even (p.rootMultiplicity (r : ℂ))) → 0 ≤ (p.eval 0).re ∧ (p.eval 0).im = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p hn hmon hconj heven
    by_cases hn0 : n = 0
    · subst hn0; rw [hmon.natDegree_eq_zero.mp hn]; simp
    · have hdeg : p.degree ≠ 0 := by
        rw [degree_eq_natDegree hmon.ne_zero, hn]; exact mod_cast hn0
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_root p hdeg
      by_cases hzim : z.im = 0
      · have hzR : z = (z.re : ℂ) := Complex.ext rfl (by simpa using hzim)
        rw [hzR] at hz
        have hpos : 0 < p.rootMultiplicity (z.re : ℂ) :=
          (rootMultiplicity_pos hmon.ne_zero).mpr hz
        obtain ⟨k, hk⟩ := heven z.re
        obtain ⟨q, hpq⟩ := dvd_trans (pow_dvd_pow _ (by omega : 2 ≤ k + k))
          (hk ▸ pow_rootMultiplicity_dvd p (z.re : ℂ))
        let f := (X - C (z.re : ℂ)) ^ 2
        have hfmon : f.Monic := (monic_X_sub_C _).pow 2
        have hqmon : q.Monic := hfmon.of_mul_monic_left (hpq ▸ hmon)
        have hqdeg : q.natDegree < n := by
          have h1 := natDegree_mul hfmon.ne_zero hqmon.ne_zero
          rw [← hpq, hn, natDegree_pow, natDegree_X_sub_C] at h1; omega
        have hqeven : ∀ r : ℝ, Even (q.rootMultiplicity (r : ℂ)) := fun r ↦ by
          have hm := rootMultiplicity_mul (hpq ▸ hmon.ne_zero) (x := (r : ℂ))
          rw [← hpq] at hm
          by_cases hr : r = z.re
          · rw [hr] at hm ⊢
            have hfr : rootMultiplicity (z.re : ℂ) f = 2 := by
              simpa using rootMultiplicity_X_sub_C_pow (z.re : ℂ) 2
            rw [hfr] at hm
            obtain ⟨m, hm'⟩ := heven z.re
            exact ⟨m - 1, by omega⟩
          · have hfr : rootMultiplicity (r : ℂ) f = 0 :=
              rootMultiplicity_eq_zero (by simp [f, IsRoot, sub_eq_zero, Complex.ofReal_inj, hr])
            rw [hfr, zero_add] at hm; exact hm ▸ heven r
        exact eval_zero_re_nonneg_of_factor hpq hmon hconj hfmon
          (by simp [Polynomial.map_pow, Polynomial.map_sub])
          (fun hqm hqc ↦ ih q.natDegree hqdeg rfl hqm hqc hqeven)
          (by simp [sq, mul_self_nonneg]) (by simp [sq])
      · have hzbar_ne : z - starRingEnd ℂ z ≠ 0 := fun hsub ↦ hzim (by
          have him := congrArg Complex.im (sub_eq_zero.mp hsub)
          simp only [Complex.conj_im] at him; linarith)
        have hzbar_root : p.IsRoot (starRingEnd ℂ z) := by
          rw [IsRoot.def, ← hconj, eval_map]
          have hev := (hom_eval₂ p (RingHom.id ℂ) (starRingEnd ℂ) z).symm
          rw [RingHom.comp_id, eval₂_id, hz.eq_zero, map_zero] at hev; exact hev
        obtain ⟨q, hpq⟩ := (isCoprime_X_sub_C_of_isUnit_sub hzbar_ne.isUnit).mul_dvd
          (dvd_iff_isRoot.mpr hz) (dvd_iff_isRoot.mpr hzbar_root)
        let f := (X - C z) * (X - C (starRingEnd ℂ z))
        have hfmon : f.Monic := (monic_X_sub_C z).mul (monic_X_sub_C _)
        have hqmon : q.Monic := hfmon.of_mul_monic_left (hpq ▸ hmon)
        have hqdeg : q.natDegree < n := by
          have h1 := natDegree_mul hfmon.ne_zero hqmon.ne_zero
          have hfdeg : f.natDegree = 2 := by
            rw [natDegree_mul (X_sub_C_ne_zero z) (X_sub_C_ne_zero _),
              natDegree_X_sub_C, natDegree_X_sub_C]
          rw [← hpq, hn, hfdeg] at h1; omega
        have hqeven : ∀ r : ℝ, Even (q.rootMultiplicity (r : ℂ)) := fun r ↦ by
          have hm := rootMultiplicity_mul (hpq ▸ hmon.ne_zero) (x := (r : ℂ))
          rw [← hpq] at hm
          have hfr : rootMultiplicity (r : ℂ) f = 0 := rootMultiplicity_eq_zero (by
            simp only [f, IsRoot.def, eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero]
            rintro (hr | hr)
            · exact hzim (by rw [← hr, Complex.ofReal_im])
            · have him := congrArg Complex.im hr
              simp only [Complex.ofReal_im, Complex.conj_im, zero_eq_neg] at him
              exact hzim him)
          rw [hfr, zero_add] at hm; exact hm ▸ heven r
        exact eval_zero_re_nonneg_of_factor hpq hmon hconj hfmon
          (by simp [Polynomial.map_mul, Polynomial.map_sub, mul_comm])
          (fun hqm hqc ↦ ih q.natDegree hqdeg rfl hqm hqc hqeven)
          (by simp [Complex.mul_conj, Complex.normSq_nonneg]) (by simp [Complex.mul_conj])

namespace IsQuaternionicMap

section GeneralSpectrum

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- If `f : V →ₗ[ℂ] V` commutes with `j`, then `j` intertwines `(f - μ • 1) ^ k` with
`(f - starRingEnd ℂ μ • 1) ^ k`. -/
theorem pow_sub_smul_apply_map {j : V →ₛₗ[starRingEnd ℂ] V} {f : Module.End ℂ V}
    (hfj : ∀ v, f (j v) = j (f v)) (μ : ℂ) (k : ℕ) (v : V) :
    ((f - starRingEnd ℂ μ • (1 : Module.End ℂ V)) ^ k) (j v) =
      j (((f - μ • (1 : Module.End ℂ V)) ^ k) v) := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_apply_eq_comp]
    set w := ((f - μ • (1 : Module.End ℂ V)) ^ k) v
    calc (f - starRingEnd ℂ μ • (1 : Module.End ℂ V)) (j w)
        = f (j w) - starRingEnd ℂ μ • j w := by simp
      _ = j (f w) - j (μ • w) := by rw [hfj, map_smulₛₗ]
      _ = j ((f - μ • (1 : Module.End ℂ V)) w) := by simp

/-- **Kramers eigenspace equivalence**: for any `ℂ`-linear endomorphism `f` commuting with `j`,
`j` restricts to a conjugate-linear isomorphism from `Module.End.eigenspace f μ` onto
`Module.End.eigenspace f (starRingEnd ℂ μ)` with inverse `-j`. -/
@[expose] def eigenspaceEquiv {j : V →ₛₗ[starRingEnd ℂ] V} (hj : IsQuaternionicMap j)
    {f : Module.End ℂ V} (hfj : ∀ v, f (j v) = j (f v)) (μ : ℂ) :
    Module.End.eigenspace f μ ≃ₛₗ[starRingEnd ℂ] Module.End.eigenspace f (starRingEnd ℂ μ) where
  toFun v := ⟨j v.val, by
    rw [Module.End.mem_eigenspace_iff, hfj, Module.End.mem_eigenspace_iff.mp v.property,
      map_smulₛₗ]⟩
  invFun w := ⟨-j w.val, by
    rw [Module.End.mem_eigenspace_iff, map_neg, hfj, Module.End.mem_eigenspace_iff.mp w.property,
      map_smulₛₗ, Complex.conj_conj, smul_neg]⟩
  map_add' u v := Subtype.ext (map_add j u.val v.val)
  map_smul' c v := Subtype.ext (map_smulₛₗ j c v.val)
  left_inv v := Subtype.ext (by simp [hj.apply_apply])
  right_inv w := Subtype.ext (by simp [hj.apply_apply])

/-- Coercion of `hj.eigenspaceEquiv hfj μ v` to `V` equals `j v`. -/
@[simp, grind =] theorem coe_eigenspaceEquiv_apply {j : V →ₛₗ[starRingEnd ℂ] V}
    (hj : IsQuaternionicMap j) {f : Module.End ℂ V} (hfj : ∀ v, f (j v) = j (f v)) (μ : ℂ)
    (v : Module.End.eigenspace f μ) : (hj.eigenspaceEquiv hfj μ v : V) = j v := rfl

/-- Coercion of `(hj.eigenspaceEquiv hfj μ).symm w` to `V` equals `-j w`. -/
@[simp, grind =] theorem coe_eigenspaceEquiv_symm_apply {j : V →ₛₗ[starRingEnd ℂ] V}
    (hj : IsQuaternionicMap j) {f : Module.End ℂ V} (hfj : ∀ v, f (j v) = j (f v)) (μ : ℂ)
    (w : Module.End.eigenspace f (starRingEnd ℂ μ)) :
    ((hj.eigenspaceEquiv hfj μ).symm w : V) = -j w := rfl

/-- **Kramers maximal generalized eigenspace equivalence**: for any `ℂ`-linear endomorphism `f`
commuting with `j`, `j` restricts to a conjugate-linear isomorphism from `f.maxGenEigenspace μ`
onto `f.maxGenEigenspace (starRingEnd ℂ μ)` with inverse `-j`. -/
@[expose] def maxGenEigenspaceEquiv {j : V →ₛₗ[starRingEnd ℂ] V} (hj : IsQuaternionicMap j)
    {f : Module.End ℂ V} (hfj : ∀ v, f (j v) = j (f v)) (μ : ℂ) :
    f.maxGenEigenspace μ ≃ₛₗ[starRingEnd ℂ] f.maxGenEigenspace (starRingEnd ℂ μ) where
  toFun v := ⟨j v.val, by
    obtain ⟨k, hk⟩ := (f.mem_maxGenEigenspace μ v.val).mp v.property
    exact (f.mem_maxGenEigenspace _ _).mpr ⟨k, by
      rw [pow_sub_smul_apply_map hfj μ k v.val, hk, map_zero]⟩⟩
  invFun w := ⟨-j w.val, by
    obtain ⟨k, hk⟩ := (f.mem_maxGenEigenspace (starRingEnd ℂ μ) w.val).mp w.property
    refine (f.mem_maxGenEigenspace _ _).mpr ⟨k, ?_⟩
    have hpow := pow_sub_smul_apply_map hfj (starRingEnd ℂ μ) k w.val
    rw [Complex.conj_conj] at hpow
    rw [map_neg, hpow, hk, map_zero, neg_zero]⟩
  map_add' u v := Subtype.ext (map_add j u.val v.val)
  map_smul' c v := Subtype.ext (map_smulₛₗ j c v.val)
  left_inv v := Subtype.ext (by simp [hj.apply_apply])
  right_inv w := Subtype.ext (by simp [hj.apply_apply])

/-- Coercion of `hj.maxGenEigenspaceEquiv hfj μ v` to `V` equals `j v`. -/
@[simp, grind =] theorem coe_maxGenEigenspaceEquiv_apply {j : V →ₛₗ[starRingEnd ℂ] V}
    (hj : IsQuaternionicMap j) {f : Module.End ℂ V} (hfj : ∀ v, f (j v) = j (f v)) (μ : ℂ)
    (v : f.maxGenEigenspace μ) : (hj.maxGenEigenspaceEquiv hfj μ v : V) = j v := rfl

/-- Coercion of `(hj.maxGenEigenspaceEquiv hfj μ).symm w` to `V` equals `-j w`. -/
@[simp, grind =] theorem coe_maxGenEigenspaceEquiv_symm_apply {j : V →ₛₗ[starRingEnd ℂ] V}
    (hj : IsQuaternionicMap j) {f : Module.End ℂ V} (hfj : ∀ v, f (j v) = j (f v)) (μ : ℂ)
    (w : f.maxGenEigenspace (starRingEnd ℂ μ)) :
    ((hj.maxGenEigenspaceEquiv hfj μ).symm w : V) = -j w := rfl

/-- Conjugate eigenvalues of a `j`-commuting endomorphism have equal geometric multiplicity. -/
theorem finrank_eigenspace_conj {j : V →ₛₗ[starRingEnd ℂ] V} (hj : IsQuaternionicMap j)
    {f : Module.End ℂ V} (hfj : ∀ v, f (j v) = j (f v)) (μ : ℂ) :
    Module.finrank ℂ (Module.End.eigenspace f μ) =
      Module.finrank ℂ (Module.End.eigenspace f (starRingEnd ℂ μ)) :=
  (hj.eigenspaceEquiv hfj μ).finrank_eqₛₗ

/-- Conjugate eigenvalues of a `j`-commuting endomorphism have equal generalized-eigenspace
dimension. -/
theorem finrank_maxGenEigenspace_conj {j : V →ₛₗ[starRingEnd ℂ] V} (hj : IsQuaternionicMap j)
    {f : Module.End ℂ V} (hfj : ∀ v, f (j v) = j (f v)) (μ : ℂ) :
    Module.finrank ℂ (f.maxGenEigenspace μ) =
      Module.finrank ℂ (f.maxGenEigenspace (starRingEnd ℂ μ)) :=
  (hj.maxGenEigenspaceEquiv hfj μ).finrank_eqₛₗ

end GeneralSpectrum

section FiniteDimensionalSpectrum

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- **Even complex dimension**: every finite-dimensional complex vector space admitting a
quaternionic structure has even complex dimension. -/
theorem even_finrank {j : V →ₛₗ[starRingEnd ℂ] V} (hj : IsQuaternionicMap j) :
    Even (Module.finrank ℂ V) := by
  obtain ⟨Ω, hAlt, hNd⟩ := hj.exists_isAlt_nondegenerate
  exact hAlt.even_finrank hNd

/-- Every `j`-invariant `ℂ`-subspace `U` of a finite-dimensional complex vector space with
quaternionic structure `j` has even complex dimension. -/
theorem even_finrank_of_invariant {j : V →ₛₗ[starRingEnd ℂ] V} (hj : IsQuaternionicMap j)
    {U : Submodule ℂ V} (hU : ∀ u ∈ U, j u ∈ U) : Even (Module.finrank ℂ U) :=
  (hj.restrict hU).even_finrank

/-- The real dimension of any finite-dimensional complex vector space admitting a quaternionic
structure (for any compatible real scalar action `[Module ℝ V] [IsScalarTower ℝ ℂ V]`) is divisible
by `4`. -/
theorem four_dvd_finrank_real [Module ℝ V] [IsScalarTower ℝ ℂ V] {j : V →ₛₗ[starRingEnd ℂ] V}
    (hj : IsQuaternionicMap j) : 4 ∣ Module.finrank ℝ V := by
  obtain ⟨m, hm⟩ := hj.even_finrank
  rw [TauCeti.finrank_real_eq_two_mul_finrank_complex, hm]
  exact ⟨m, by omega⟩

/-- Viewed as an `ℝ`-linear automorphism, a quaternionic structure on a finite-dimensional complex
vector space has unit real determinant `1`. -/
theorem det_toRealLinearEquiv [Module ℝ V] [IsScalarTower ℝ ℂ V] {j : V →ₛₗ[starRingEnd ℂ] V}
    (hj : IsQuaternionicMap j) :
    _root_.LinearMap.det (hj.toLinearEquiv.restrictScalarsₛₗ ℝ : V →ₗ[ℝ] V) = 1 := by
  have : FiniteDimensional ℝ V := Module.Finite.trans ℂ V
  let L : V →ₗ[ℝ] V := (hj.toLinearEquiv.restrictScalarsₛₗ ℝ).toLinearMap
  have hpos : 0 < L.det := by
    have hp := hj.toLinearEquiv.neg_one_pow_mul_det_restrictScalarsₛₗ_pos
    rwa [hj.even_finrank.neg_one_pow, one_mul] at hp
  have hsq : L.comp L = -_root_.LinearMap.id := by ext v; simp [L, hj.apply_apply]
  have hdet2 : L.det * L.det = 1 := by
    let b := Module.finBasis ℝ V
    rw [← _root_.LinearMap.det_comp, hsq, ← _root_.LinearMap.det_toMatrix b, map_neg,
      _root_.LinearMap.toMatrix_id, Matrix.det_neg, Matrix.det_one, mul_one, Fintype.card_fin,
      TauCeti.finrank_real_eq_two_mul_finrank_complex,
      (even_two_mul (Module.finrank ℂ V)).neg_one_pow]
  exact (mul_self_eq_one_iff.mp hdet2).resolve_right (by linarith)

/-- For every real scalar `r : ℝ`, `Module.End.eigenspace f (r : ℂ)` has even complex dimension
whenever `f` commutes with `j`. -/
theorem even_finrank_eigenspace_ofReal {j : V →ₛₗ[starRingEnd ℂ] V} (hj : IsQuaternionicMap j)
    {f : Module.End ℂ V} (hfj : ∀ v, f (j v) = j (f v)) (r : ℝ) :
    Even (Module.finrank ℂ (Module.End.eigenspace f (r : ℂ))) := by
  refine hj.even_finrank_of_invariant fun v hv ↦ ?_
  rw [Module.End.mem_eigenspace_iff] at hv ⊢
  rw [hfj, hv, map_smulₛₗ, Complex.conj_ofReal]

/-- For every real scalar `r : ℝ`, `f.maxGenEigenspace (r : ℂ)` has even complex dimension
whenever `f` commutes with `j`. -/
theorem even_finrank_maxGenEigenspace_ofReal {j : V →ₛₗ[starRingEnd ℂ] V}
    (hj : IsQuaternionicMap j) {f : Module.End ℂ V} (hfj : ∀ v, f (j v) = j (f v)) (r : ℝ) :
    Even (Module.finrank ℂ (f.maxGenEigenspace (r : ℂ))) := by
  refine hj.even_finrank_of_invariant fun v hv ↦ ?_
  obtain ⟨k, hk⟩ := (f.mem_maxGenEigenspace (r : ℂ) v).mp hv
  refine (f.mem_maxGenEigenspace (r : ℂ) (j v)).mpr ⟨k, ?_⟩
  have hpow := pow_sub_smul_apply_map hfj (r : ℂ) k v
  rw [Complex.conj_ofReal] at hpow
  rw [hpow, hk, map_zero]

/-- **Real characteristic polynomial**: the characteristic polynomial of any `j`-commuting
endomorphism `f : V →ₗ[ℂ] V` is invariant under coefficientwise complex conjugation. -/
theorem map_conj_charpoly {j : V →ₛₗ[starRingEnd ℂ] V} (hj : IsQuaternionicMap j)
    {f : V →ₗ[ℂ] V} (hfj : ∀ v, f (j v) = j (f v)) :
    Polynomial.map (starRingEnd ℂ) f.charpoly = f.charpoly := by
  classical
  let b := Module.finBasis ℂ V
  let b' := b.mapₛₗ hj.toLinearEquiv
  have hmat : _root_.LinearMap.toMatrix b' b' f =
      (_root_.LinearMap.toMatrix b b f).map (starRingEnd ℂ) := by
    ext k l
    have hfb : f (b' l) = ∑ i, starRingEnd ℂ (b.repr (f (b l)) i) • b' i := by
      rw [Module.Basis.mapₛₗ_apply, toLinearEquiv_apply, hfj, ← b.sum_repr (f (b l)), map_sum]
      simp [b', map_smulₛₗ]
    simp only [_root_.LinearMap.toMatrix_apply, Matrix.map_apply, hfb, b'.repr_sum_self]
  calc Polynomial.map (starRingEnd ℂ) f.charpoly
      = Polynomial.map (starRingEnd ℂ) (_root_.LinearMap.toMatrix b b f).charpoly := by
          rw [f.charpoly_toMatrix b]
    _ = ((_root_.LinearMap.toMatrix b b f).map (starRingEnd ℂ)).charpoly :=
          (Matrix.charpoly_map _ _).symm
    _ = (_root_.LinearMap.toMatrix b' b' f).charpoly := by rw [hmat]
    _ = f.charpoly := f.charpoly_toMatrix b'

/-- **Real complex trace**: any `j`-commuting endomorphism `f : V →ₗ[ℂ] V` satisfies
`starRingEnd ℂ (LinearMap.trace ℂ V f) = LinearMap.trace ℂ V f`. -/
theorem conj_trace_eq_self {j : V →ₛₗ[starRingEnd ℂ] V} (hj : IsQuaternionicMap j)
    {f : V →ₗ[ℂ] V} (hfj : ∀ v, f (j v) = j (f v)) :
    starRingEnd ℂ (_root_.LinearMap.trace ℂ V f) = _root_.LinearMap.trace ℂ V f :=
  (hj.toLinearEquiv.trace_eq_map_trace hfj).symm

/-- The complex trace of any `j`-commuting endomorphism `f : V →ₗ[ℂ] V` has zero imaginary part. -/
theorem trace_im_eq_zero {j : V →ₛₗ[starRingEnd ℂ] V} (hj : IsQuaternionicMap j)
    {f : V →ₗ[ℂ] V} (hfj : ∀ v, f (j v) = j (f v)) :
    (_root_.LinearMap.trace ℂ V f).im = 0 :=
  Complex.conj_eq_iff_im.mp (hj.conj_trace_eq_self hfj)

/-- For any endomorphism `f : V →ₗ[ℂ] V` on a space carrying a quaternionic structure `j`, its
complex determinant equals `f.charpoly.eval 0` (since `Even (Module.finrank ℂ V)`). -/
theorem det_eq_charpoly_eval_zero {j : V →ₛₗ[starRingEnd ℂ] V} (hj : IsQuaternionicMap j)
    (f : V →ₗ[ℂ] V) : f.det = f.charpoly.eval 0 := by
  rw [f.det_eq_sign_charpoly_coeff, hj.even_finrank.neg_one_pow, one_mul, coeff_zero_eq_eval_zero]

/-- The complex determinant of any `j`-commuting endomorphism `f : V →ₗ[ℂ] V` has nonnegative real
part and zero imaginary part. -/
theorem det_re_nonneg_and_im_eq_zero {j : V →ₛₗ[starRingEnd ℂ] V} (hj : IsQuaternionicMap j)
    {f : V →ₗ[ℂ] V} (hfj : ∀ v, f (j v) = j (f v)) : 0 ≤ f.det.re ∧ f.det.im = 0 := by
  have heven : ∀ r : ℝ, Even (f.charpoly.rootMultiplicity (r : ℂ)) := fun r ↦
    f.finrank_maxGenEigenspace_eq (r : ℂ) ▸ hj.even_finrank_maxGenEigenspace_ofReal hfj r
  rw [hj.det_eq_charpoly_eval_zero f]
  exact eval_zero_re_nonneg_of_map_conj_aux rfl f.charpoly_monic (hj.map_conj_charpoly hfj) heven

/-- **Real complex determinant**: the complex determinant of any `j`-commuting endomorphism
`f : V →ₗ[ℂ] V` has zero imaginary part. -/
theorem det_im_eq_zero {j : V →ₛₗ[starRingEnd ℂ] V} (hj : IsQuaternionicMap j)
    {f : V →ₗ[ℂ] V} (hfj : ∀ v, f (j v) = j (f v)) : f.det.im = 0 :=
  (hj.det_re_nonneg_and_im_eq_zero hfj).2

/-- **Nonnegative complex determinant**: the complex determinant of any `j`-commuting endomorphism
`f : V →ₗ[ℂ] V` has nonnegative real part `0 ≤ f.det.re`. -/
theorem det_re_nonneg {j : V →ₛₗ[starRingEnd ℂ] V} (hj : IsQuaternionicMap j)
    {f : V →ₗ[ℂ] V} (hfj : ∀ v, f (j v) = j (f v)) : 0 ≤ f.det.re :=
  (hj.det_re_nonneg_and_im_eq_zero hfj).1

/-- For any `j`-commuting endomorphism `f : V →ₗ[ℂ] V`, `f.det = (f.det.re : ℂ)`. -/
theorem det_eq_ofReal_re {j : V →ₛₗ[starRingEnd ℂ] V} (hj : IsQuaternionicMap j)
    {f : V →ₗ[ℂ] V} (hfj : ∀ v, f (j v) = j (f v)) : f.det = (f.det.re : ℂ) :=
  Complex.ext rfl (by simp [hj.det_im_eq_zero hfj])

/-- A `j`-commuting endomorphism `f : V →ₗ[ℂ] V` with unit determinant has strictly positive
complex determinant real part `0 < f.det.re`. -/
theorem det_re_pos_of_isUnit_det {j : V →ₛₗ[starRingEnd ℂ] V} (hj : IsQuaternionicMap j)
    {f : V →ₗ[ℂ] V} (hfj : ∀ v, f (j v) = j (f v)) (hunit : IsUnit f.det) : 0 < f.det.re :=
  lt_of_le_of_ne (hj.det_re_nonneg hfj) fun h0 ↦
    hunit.ne_zero (by rw [hj.det_eq_ofReal_re hfj, ← h0, Complex.ofReal_zero])

/-- A bijective `j`-commuting endomorphism `f : V →ₗ[ℂ] V` has strictly positive complex
determinant real part `0 < f.det.re`. -/
theorem det_re_pos_of_bijective {j : V →ₛₗ[starRingEnd ℂ] V} (hj : IsQuaternionicMap j)
    {f : V →ₗ[ℂ] V} (hfj : ∀ v, f (j v) = j (f v)) (hbij : Function.Bijective f) :
    0 < f.det.re :=
  hj.det_re_pos_of_isUnit_det hfj (LinearEquiv.ofBijective f hbij).isUnit_det'

end FiniteDimensionalSpectrum

end IsQuaternionicMap

end Spectrum

/-! ### Canonical nontrivial witnesses on `ℂ × ℂ` -/

section Witnesses

/-- The **standard quaternionic structure** `(z, w) ↦ (-star w, star z)` on `ℂ × ℂ`, modeling right
multiplication by the quaternion unit `j` under `ℍ ≃ ℂ × ℂ`. -/
@[expose] def stdQuaternionicMap : (ℂ × ℂ) →ₛₗ[starRingEnd ℂ] (ℂ × ℂ) where
  toFun v := (-star v.2, star v.1)
  map_add' u v := by ext <;> simp [add_comm]
  map_smul' c v := by ext <;> simp

/-- Definitional expansion of `PaperLib.LinearMap.stdQuaternionicMap`. -/
theorem stdQuaternionicMap_def :
    stdQuaternionicMap = ⟨⟨fun v : ℂ × ℂ ↦ (-star v.2, star v.1),
      fun u v ↦ by ext <;> simp [add_comm]⟩, fun c v ↦ by ext <;> simp⟩ := rfl

/-- Pointwise evaluation formula for `PaperLib.LinearMap.stdQuaternionicMap`. -/
@[simp, grind =] theorem stdQuaternionicMap_apply (v : ℂ × ℂ) :
    stdQuaternionicMap v = (-star v.2, star v.1) := rfl

/-- `stdQuaternionicMap` is a quaternionic structure on the nontrivial carrier `ℂ × ℂ`. -/
theorem isQuaternionicMap_stdQuaternionicMap : IsQuaternionicMap stdQuaternionicMap :=
  fun v ↦ by ext <;> simp

/-- The **standard componentwise complex conjugation** `(z, w) ↦ (star z, star w)` on `ℂ × ℂ`,
which is a conjugate-linear involution (`K^2 = id`) rather than a quaternionic structure. -/
@[expose] def stdConjInvolution : (ℂ × ℂ) →ₛₗ[starRingEnd ℂ] (ℂ × ℂ) where
  toFun v := (star v.1, star v.2)
  map_add' u v := by ext <;> simp
  map_smul' c v := by ext <;> simp

/-- Definitional expansion of `PaperLib.LinearMap.stdConjInvolution`. -/
theorem stdConjInvolution_def :
    stdConjInvolution = ⟨⟨fun v : ℂ × ℂ ↦ (star v.1, star v.2), fun u v ↦ by ext <;> simp⟩,
      fun c v ↦ by ext <;> simp⟩ := rfl

/-- Pointwise evaluation formula for `PaperLib.LinearMap.stdConjInvolution`. -/
@[simp, grind =] theorem stdConjInvolution_apply (v : ℂ × ℂ) :
    stdConjInvolution v = (star v.1, star v.2) := rfl

/-- `stdConjInvolution` is a conjugate-linear involution on `ℂ × ℂ`. -/
theorem involutive_stdConjInvolution : Function.Involutive stdConjInvolution :=
  fun v ↦ by ext <;> simp

/-- `stdConjInvolution` is **not** a quaternionic structure on `ℂ × ℂ` (non-tautology witness for
`IsQuaternionicMap`). -/
theorem not_isQuaternionicMap_stdConjInvolution : ¬ IsQuaternionicMap stdConjInvolution := by
  intro hj
  have h1 : (1 : ℂ) = -1 := by simpa using congrArg Prod.fst (hj (1, 0))
  exact two_ne_zero (by linear_combination h1 : (2 : ℂ) = 0)

/-- The `ℂ`-linear endomorphism `(z, w) ↦ (a * z - star b * w, b * z + star a * w)` of `ℂ × ℂ`,
representing left multiplication by the quaternion `a + b j`. -/
@[expose] def stdQuaternionicEnd (a b : ℂ) : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ) where
  toFun v := (a * v.1 - star b * v.2, b * v.1 + star a * v.2)
  map_add' u v := by ext <;> simp <;> ring
  map_smul' c v := by ext <;> simp <;> ring

/-- Definitional expansion of `PaperLib.LinearMap.stdQuaternionicEnd`. -/
theorem stdQuaternionicEnd_def (a b : ℂ) :
    stdQuaternionicEnd a b = ⟨⟨fun v : ℂ × ℂ ↦ (a * v.1 - star b * v.2, b * v.1 + star a * v.2),
      fun u v ↦ by ext <;> simp <;> ring⟩, fun c v ↦ by ext <;> simp <;> ring⟩ := rfl

/-- Pointwise evaluation formula for `PaperLib.LinearMap.stdQuaternionicEnd`. -/
@[simp, grind =] theorem stdQuaternionicEnd_apply (a b : ℂ) (v : ℂ × ℂ) :
    stdQuaternionicEnd a b v = (a * v.1 - star b * v.2, b * v.1 + star a * v.2) := rfl

/-- Every `stdQuaternionicEnd a b` commutes with `stdQuaternionicMap`. -/
theorem stdQuaternionicEnd_comm_stdQuaternionicMap (a b : ℂ) (v : ℂ × ℂ) :
    stdQuaternionicEnd a b (stdQuaternionicMap v) =
      stdQuaternionicMap (stdQuaternionicEnd a b v) := by ext <;> simp <;> ring

private def prodFinTwoEquiv : (Fin 2 → ℂ) ≃ₗ[ℂ] (ℂ × ℂ) where
  toFun f := (f 0, f 1)
  invFun v i := if i = 0 then v.1 else v.2
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  left_inv f := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl

private noncomputable def prodBasisTwo : Module.Basis (Fin 2) ℂ (ℂ × ℂ) :=
  (Pi.basisFun ℂ (Fin 2)).map prodFinTwoEquiv

/-- The complex trace of `stdQuaternionicEnd a b` is `a + star a = 2 * a.re`. -/
theorem trace_stdQuaternionicEnd (a b : ℂ) :
    _root_.LinearMap.trace ℂ (ℂ × ℂ) (stdQuaternionicEnd a b) = a + star a := by
  rw [_root_.LinearMap.trace_eq_matrix_trace ℂ prodBasisTwo, Matrix.trace_fin_two]
  have hb0 : -(star b * (0 : ℂ)) = 0 := by simp
  rw [← add_zero (a + star a), ← hb0]
  simp [prodBasisTwo, prodFinTwoEquiv, stdQuaternionicEnd, _root_.LinearMap.toMatrix_apply]

/-- The complex determinant of `stdQuaternionicEnd a b` is the nonnegative real scalar
`Complex.normSq a + Complex.normSq b`. -/
theorem det_stdQuaternionicEnd (a b : ℂ) :
    (stdQuaternionicEnd a b).det = ((Complex.normSq a + Complex.normSq b : ℝ) : ℂ) := by
  rw [← _root_.LinearMap.det_toMatrix prodBasisTwo, Matrix.det_fin_two]
  simp [prodBasisTwo, prodFinTwoEquiv, stdQuaternionicEnd, _root_.LinearMap.toMatrix_apply,
    ← starRingEnd_apply, mul_comm (starRingEnd ℂ b) b, Complex.mul_conj]

/-- Positive and negative witnesses for `PaperLib.LinearMap.IsConjugateCompatible` on `ℂ × ℂ`
relative to `stdQuaternionicMap`: the standard inner product
`(v, w) ↦ star v.1 * w.1 + star v.2 * w.2` is Hermitian and `stdQuaternionicMap`-compatible,
whereas the degenerate Hermitian form `(v, w) ↦ star v.1 * w.1` is Hermitian yet not
`stdQuaternionicMap`-compatible. -/
private theorem exists_isConjugateCompatible_and_not_isConjugateCompatible_std :
    ∃ H₁ H₂ : (ℂ × ℂ) →ₗ⋆[ℂ] (ℂ × ℂ) →ₗ[ℂ] ℂ,
      H₁.IsSymm ∧ IsConjugateCompatible H₁ stdQuaternionicMap ∧
      H₂.IsSymm ∧ ¬ IsConjugateCompatible H₂ stdQuaternionicMap := by
  let H₁ : (ℂ × ℂ) →ₗ⋆[ℂ] (ℂ × ℂ) →ₗ[ℂ] ℂ :=
    _root_.LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
      (fun v w ↦ starRingEnd ℂ v.1 * w.1 + starRingEnd ℂ v.2 * w.2)
      (fun u v w ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring)
      (fun c v w ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, map_mul]; ring)
      (fun u v w ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
      (fun c v w ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring)
  let H₂ : (ℂ × ℂ) →ₗ⋆[ℂ] (ℂ × ℂ) →ₗ[ℂ] ℂ :=
    _root_.LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
      (fun v w ↦ starRingEnd ℂ v.1 * w.1)
      (fun u v w ↦ by simp only [Prod.fst_add, map_add]; ring)
      (fun c v w ↦ by simp only [Prod.smul_fst, smul_eq_mul, map_mul]; ring)
      (fun u v w ↦ by simp only [Prod.fst_add]; ring)
      (fun c v w ↦ by simp only [Prod.smul_fst, smul_eq_mul, RingHom.id_apply]; ring)
  refine ⟨H₁, H₂, ⟨fun v w ↦ by
    change starRingEnd ℂ (starRingEnd ℂ v.1 * w.1 + starRingEnd ℂ v.2 * w.2) =
      starRingEnd ℂ w.1 * v.1 + starRingEnd ℂ w.2 * v.2
    simp [mul_comm]⟩, fun v w ↦ ?_, ⟨fun v w ↦ by
    change starRingEnd ℂ (starRingEnd ℂ v.1 * w.1) = starRingEnd ℂ w.1 * v.1
    simp [mul_comm]⟩, fun hcomp ↦ ?_⟩
  · change starRingEnd ℂ (-star v.2) * (-star w.2) + starRingEnd ℂ (star v.1) * star w.1 =
      starRingEnd ℂ (starRingEnd ℂ v.1 * w.1 + starRingEnd ℂ v.2 * w.2)
    simp [← starRingEnd_apply]; ring
  · have h := hcomp (1, 0) (1, 0)
    change starRingEnd ℂ (-(star (0 : ℂ))) * (-(star (0 : ℂ))) =
      starRingEnd ℂ (starRingEnd ℂ (1 : ℂ) * 1) at h
    simp at h

end Witnesses

end LinearMap

end PaperLib
