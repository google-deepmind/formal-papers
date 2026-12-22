module

public import PaperLib.LinearAlgebra.BilinearForm.Metabolic
public import TauCeti.LinearAlgebra.QuadraticForm.Hyperbolic

import TauCeti.LinearAlgebra.BilinearForm.Basic
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
import TauCeti.LinearAlgebra.QuadraticForm.Witt.TotallyIsotropic

/-!
# Polar-Regular Quadratic Spaces, Neutral Decomposition, and Neutral Cancellation

Over a field `K` of characteristic `2` (or a general commutative ring `R`), `[Invertible (2 : K)]`
fails and nonsingular quadratic spaces are not diagonalizable. Following Baeza (*Quadratic Forms
over Semilocal Rings*, 1978) and Elman–Karpenko–Merkurjev (*The Algebraic and Geometric Theory of
Quadratic Forms*, 2008, Chapter II, §§7–8), this module introduces polar-regular quadratic forms
(`QuadraticMap.IsPolarRegular`), quadratic Lagrangians (`QuadraticMap.IsQuadraticLagrangian`),
neutral quadratic spaces (`QuadraticMap.IsNeutral`), and the characteristic-free hyperbolic plane
(`QuadraticForm.polarHyperbolicPlane`), and proves characteristic-free hyperbolic plane splitting,
Witt decomposition into an anisotropic core plus a neutral complement, neutral cancellation, and
uniqueness of the anisotropic core.

## Main declarations

- `QuadraticMap.IsPolarRegular`, `QuadraticMap.IsQuadraticLagrangian`,
  `QuadraticMap.HasQuadraticLagrangian`, `QuadraticMap.IsNeutral`,
  `QuadraticForm.polarHyperbolicPlane`: polar regularity, quadratic Lagrangians
  (`Q.IsTotallyIsotropic L ∧ PaperLib.LinearMap.BilinForm.IsLagrangian Q.polarBilin L`), neutral
  (hyperbolic) quadratic spaces, and the characteristic-free hyperbolic plane `x 0 * x 1`.
- `QuadraticForm.exists_polarHyperbolicPlane_orthogonal_of_isotropic`,
  `QuadraticForm.exists_anisotropic_prod_neutral`,
  `QuadraticForm.isNeutral_iff_exists_pi_polarHyperbolicPlane`,
  `QuadraticMap.isNeutral_prod_neg`: characteristic-free hyperbolic plane splitting, Witt
  decomposition, finite-sum `polarHyperbolicPlane` characterization of neutral spaces, and
  neutrality of `Q.prod (-Q)`.
- `QuadraticForm.isNeutral_prod_iff_of_isNeutral_right`,
  `QuadraticForm.isNeutral_prod_iff_of_isNeutral_left`,
  `QuadraticForm.isNeutral_prod_neg_iff_equivalent_of_anisotropic`,
  `QuadraticForm.equivalent_of_anisotropic_of_prod_isNeutral`: neutral cancellation and uniqueness
  of the anisotropic core in arbitrary characteristic.

## References

* Alexis Marin, *Une remarque sur l'invariant de Arf*, arXiv:2507.00890 (2025) (source licensed
  under CC0 1.0).
-/

@[expose] public section

noncomputable section

open QuadraticMap

namespace QuadraticMap

section PolarHelpers

variable {R M M₁ M₂ M₃ P : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
  [AddCommGroup M₃] [Module R M₃] [AddCommGroup P] [Module R P]

/-- The polar bilinear form of `-Q` is `-Q.polarBilin`. -/
theorem polarBilin_neg (Q : QuadraticMap R M P) : (-Q).polarBilin = -Q.polarBilin := by
  ext x y
  simp only [polarBilin_apply_apply, LinearMap.neg_apply, polar, neg_apply]
  abel

/-- Negating an orthogonal direct sum negates each summand. -/
theorem neg_prod (Q₁ : QuadraticMap R M₁ P) (Q₂ : QuadraticMap R M₂ P) :
    -(Q₁.prod Q₂) = (-Q₁).prod (-Q₂) := by
  ext p
  simp only [neg_apply, prod_apply]
  abel

/-- Negating both quadratic maps transports any isometric equivalence between them. -/
def IsometryEquiv.neg {Q₁ : QuadraticMap R M₁ P} {Q₂ : QuadraticMap R M₂ P}
    (e : Q₁.IsometryEquiv Q₂) : (-Q₁).IsometryEquiv (-Q₂) where
  toLinearEquiv := e.toLinearEquiv
  map_app' x := by simp [e.map_app x]

/-- Deleting a right orthogonal summand on a `Subsingleton` module is an isometric equivalence. -/
def IsometryEquiv.prodSubsingletonRight [Subsingleton M₂]
    (Q₁ : QuadraticMap R M₁ P) (Q₂ : QuadraticMap R M₂ P) :
    (Q₁.prod Q₂).IsometryEquiv Q₁ where
  toLinearEquiv :=
    { toFun := Prod.fst
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun m ↦ (m, 0)
      left_inv := fun x ↦ Prod.ext rfl (Subsingleton.elim 0 x.2)
      right_inv := fun _ ↦ rfl }
  map_app' x := by simp [Subsingleton.elim x.2 0]

/-- Deleting a left orthogonal summand on a `Subsingleton` module is an isometric equivalence. -/
def IsometryEquiv.prodSubsingletonLeft [Subsingleton M₁]
    (Q₁ : QuadraticMap R M₁ P) (Q₂ : QuadraticMap R M₂ P) :
    (Q₁.prod Q₂).IsometryEquiv Q₂ :=
  (IsometryEquiv.prodComm Q₁ Q₂).trans (IsometryEquiv.prodSubsingletonRight Q₂ Q₁)

/-- For scalar quadratic forms, `(Q₁.prod Q₂).polarBilin` coincides with
`LinearMap.BilinForm.prod Q₁.polarBilin Q₂.polarBilin`. -/
theorem polarBilin_prod_eq_bilinProd (Q₁ : QuadraticForm R M₁) (Q₂ : QuadraticForm R M₂) :
    (Q₁.prod Q₂).polarBilin = LinearMap.BilinForm.prod Q₁.polarBilin Q₂.polarBilin := by
  apply LinearMap.ext₂; intro x y
  simp [LinearMap.BilinForm.prod_apply]

/-- A quadratic isometric equivalence induces a bilinear isometric equivalence on polar forms. -/
def IsometryEquiv.toPolarBilin {Q₁ : QuadraticForm R M₁} {Q₂ : QuadraticForm R M₂}
    (e : Q₁.IsometryEquiv Q₂) :
    LinearMap.BilinForm.IsometryEquiv Q₁.polarBilin Q₂.polarBilin where
  toLinearEquiv := e.toLinearEquiv
  map_app' x y := by
    have hadd : e (x + y) = e x + e y := map_add e x y
    change polar Q₂ (e.toLinearEquiv x) (e.toLinearEquiv y) = polar Q₁ x y
    dsimp only [polar]
    change Q₂ (e x + e y) - Q₂ (e x) - Q₂ (e y) = Q₁ (x + y) - Q₁ x - Q₁ y
    rw [← hadd, e.map_app, e.map_app, e.map_app]

/-- A scalar quadratic form `Q : QuadraticForm R M` is *polar-regular* (nonsingular) if its polar
bilinear form `Q.polarBilin` is nondegenerate (`Q.polarBilin.Nondegenerate`). -/
def IsPolarRegular (Q : QuadraticForm R M) : Prop :=
  Q.polarBilin.Nondegenerate

theorem isPolarRegular_def (Q : QuadraticForm R M) :
    Q.IsPolarRegular = Q.polarBilin.Nondegenerate := rfl

@[grind =]
theorem isPolarRegular_iff {Q : QuadraticForm R M} :
    Q.IsPolarRegular ↔ Q.polarBilin.Nondegenerate := Iff.rfl

/-- Every polar-regular quadratic form satisfies `QuadraticMap.Nondegenerate`. -/
theorem IsPolarRegular.nondegenerate {Q : QuadraticForm R M} (hQ : Q.IsPolarRegular) :
    Q.Nondegenerate := by
  have hker : Q.polarBilin.ker = ⊥ := LinearMap.separatingLeft_iff_ker_eq_bot.mp hQ.1
  refine ⟨le_bot_iff.mp (Q.radical_le_ker_polarBilin.trans hker.le), ?_⟩
  rw [hker]
  nontriviality R
  simp only [rank_subsingleton', zero_le]

/-- When `2` is invertible in `R`, `Q.IsPolarRegular` is equivalent to `Q.Nondegenerate`. -/
theorem isPolarRegular_iff_nondegenerate [Invertible (2 : R)] {Q : QuadraticForm R M} :
    Q.IsPolarRegular ↔ Q.Nondegenerate :=
  QuadraticMap.nondegenerate_polar_iff

/-- Polar regularity is invariant under isometric equivalence. -/
theorem IsometryEquiv.isPolarRegular_iff {Q₁ : QuadraticForm R M₁} {Q₂ : QuadraticForm R M₂}
    (e : Q₁.IsometryEquiv Q₂) : Q₁.IsPolarRegular ↔ Q₂.IsPolarRegular :=
  (IsometryEquiv.toPolarBilin e).nondegenerate_iff

/-- Polar regularity is invariant under `QuadraticMap.Equivalent`. -/
theorem Equivalent.isPolarRegular_iff {Q₁ : QuadraticForm R M₁} {Q₂ : QuadraticForm R M₂}
    (h : Q₁.Equivalent Q₂) : Q₁.IsPolarRegular ↔ Q₂.IsPolarRegular :=
  let ⟨e⟩ := h; e.isPolarRegular_iff

/-- Orthogonal direct sum preserves and reflects polar regularity. -/
@[simp]
theorem isPolarRegular_prod_iff {Q₁ : QuadraticForm R M₁} {Q₂ : QuadraticForm R M₂} :
    (Q₁.prod Q₂).IsPolarRegular ↔ Q₁.IsPolarRegular ∧ Q₂.IsPolarRegular := by
  rw [isPolarRegular_iff, polarBilin_prod_eq_bilinProd]
  exact LinearMap.BilinForm.nondegenerate_prod_iff

theorem IsPolarRegular.prod {Q₁ : QuadraticForm R M₁} {Q₂ : QuadraticForm R M₂}
    (h₁ : Q₁.IsPolarRegular) (h₂ : Q₂.IsPolarRegular) : (Q₁.prod Q₂).IsPolarRegular :=
  isPolarRegular_prod_iff.mpr ⟨h₁, h₂⟩

/-- Negating a quadratic form preserves and reflects polar regularity. -/
@[simp]
theorem isPolarRegular_neg_iff {Q : QuadraticForm R M} :
    (-Q).IsPolarRegular ↔ Q.IsPolarRegular := by
  rw [isPolarRegular_iff, polarBilin_neg]
  exact TauCeti.BilinForm.nondegenerate_neg_iff

theorem IsPolarRegular.neg {Q : QuadraticForm R M} (h : Q.IsPolarRegular) :
    (-Q).IsPolarRegular := isPolarRegular_neg_iff.mpr h

/-- Scaling by a unit preserves and reflects polar regularity. -/
@[simp]
theorem isPolarRegular_units_smul_iff (u : Rˣ) {Q : QuadraticForm R M} :
    ((u : R) • Q).IsPolarRegular ↔ Q.IsPolarRegular := by
  rw [isPolarRegular_iff, polarBilin_smul]
  exact TauCeti.BilinForm.nondegenerate_smul_iff u.isRegular

/-- On a subsingleton module, every quadratic form is polar-regular. -/
theorem isPolarRegular_of_subsingleton [Subsingleton M] (Q : QuadraticForm R M) :
    Q.IsPolarRegular :=
  ⟨fun x _ ↦ Subsingleton.elim x 0, fun x _ ↦ Subsingleton.elim x 0⟩

/-- A submodule `L ≤ M` is a *quadratic Lagrangian* for `Q : QuadraticForm R M` if `Q` vanishes
identically on `L` and `L` equals its polar orthogonal complement
(`PaperLib.LinearMap.BilinForm.IsLagrangian Q.polarBilin L`). -/
def IsQuadraticLagrangian (Q : QuadraticForm R M) (L : Submodule R M) : Prop :=
  Q.IsTotallyIsotropic L ∧ PaperLib.LinearMap.BilinForm.IsLagrangian Q.polarBilin L

theorem isQuadraticLagrangian_def (Q : QuadraticForm R M) (L : Submodule R M) :
    Q.IsQuadraticLagrangian L =
      (Q.IsTotallyIsotropic L ∧ PaperLib.LinearMap.BilinForm.IsLagrangian Q.polarBilin L) := rfl

@[grind =]
theorem isQuadraticLagrangian_iff {Q : QuadraticForm R M} {L : Submodule R M} :
    Q.IsQuadraticLagrangian L ↔
      Q.IsTotallyIsotropic L ∧ PaperLib.LinearMap.BilinForm.IsLagrangian Q.polarBilin L := Iff.rfl

theorem IsQuadraticLagrangian.isTotallyIsotropic {Q : QuadraticForm R M} {L : Submodule R M}
    (h : Q.IsQuadraticLagrangian L) : Q.IsTotallyIsotropic L := h.1

theorem IsQuadraticLagrangian.isLagrangian_polarBilin {Q : QuadraticForm R M} {L : Submodule R M}
    (h : Q.IsQuadraticLagrangian L) :
    PaperLib.LinearMap.BilinForm.IsLagrangian Q.polarBilin L := h.2

/-- When `2` is invertible in `R`, any polar Lagrangian `L` is automatically totally isotropic for
`Q`, hence a quadratic Lagrangian. -/
theorem isQuadraticLagrangian_iff_isLagrangian_polarBilin [Invertible (2 : R)]
    {Q : QuadraticForm R M} {L : Submodule R M} :
    Q.IsQuadraticLagrangian L ↔ PaperLib.LinearMap.BilinForm.IsLagrangian Q.polarBilin L := by
  refine ⟨IsQuadraticLagrangian.isLagrangian_polarBilin,
    fun hL ↦ ⟨isTotallyIsotropic_iff.mpr fun x hx ↦ ?_, hL⟩⟩
  have hpol : Q.polarBilin x x = 0 := hL.apply_eq_zero hx hx
  rw [polarBilin_apply_apply, polar_self, ← Nat.cast_smul_eq_nsmul R, Nat.cast_ofNat] at hpol
  exact (isUnit_of_invertible (2 : R)).smul_eq_zero.mp hpol

/-- A quadratic form `Q` *admits a quadratic Lagrangian* if some submodule `L` satisfies
`Q.IsQuadraticLagrangian L`. -/
def HasQuadraticLagrangian (Q : QuadraticForm R M) : Prop :=
  ∃ L : Submodule R M, Q.IsQuadraticLagrangian L

theorem hasQuadraticLagrangian_def (Q : QuadraticForm R M) :
    Q.HasQuadraticLagrangian = ∃ L : Submodule R M, Q.IsQuadraticLagrangian L := rfl

@[grind =]
theorem hasQuadraticLagrangian_iff {Q : QuadraticForm R M} :
    Q.HasQuadraticLagrangian ↔ ∃ L : Submodule R M, Q.IsQuadraticLagrangian L := Iff.rfl

/-- A quadratic space `(M, Q)` is *neutral* (or *hyperbolic* in the sense of Baeza / EKM) if it is
polar-regular and admits a quadratic Lagrangian submodule. -/
def IsNeutral (Q : QuadraticForm R M) : Prop :=
  Q.IsPolarRegular ∧ Q.HasQuadraticLagrangian

theorem isNeutral_def (Q : QuadraticForm R M) :
    Q.IsNeutral = (Q.IsPolarRegular ∧ Q.HasQuadraticLagrangian) := rfl

@[grind =]
theorem isNeutral_iff {Q : QuadraticForm R M} :
    Q.IsNeutral ↔ Q.IsPolarRegular ∧ Q.HasQuadraticLagrangian := Iff.rfl

theorem IsNeutral.isPolarRegular {Q : QuadraticForm R M} (h : Q.IsNeutral) :
    Q.IsPolarRegular := h.1

theorem IsNeutral.hasQuadraticLagrangian {Q : QuadraticForm R M} (h : Q.IsNeutral) :
    Q.HasQuadraticLagrangian := h.2

/-- Isometric equivalences transport quadratic Lagrangians. -/
theorem IsometryEquiv.isQuadraticLagrangian_map_iff
    {Q₁ : QuadraticForm R M₁} {Q₂ : QuadraticForm R M₂}
    (e : Q₁.IsometryEquiv Q₂) {L : Submodule R M₁} :
    Q₂.IsQuadraticLagrangian (L.map e.toLinearEquiv.toLinearMap) ↔ Q₁.IsQuadraticLagrangian L := by
  refine and_congr ?_ (PaperLib.LinearMap.BilinForm.IsometryEquiv.isLagrangian_map_iff
    (IsometryEquiv.toPolarBilin e))
  simp only [QuadraticMap.isTotallyIsotropic_iff, Submodule.mem_map, LinearEquiv.coe_toLinearMap]
  exact ⟨fun h x hx ↦ (e.map_app x).symm.trans (h (e x) ⟨x, hx, rfl⟩),
    fun h _ ⟨x, hx, he⟩ ↦ he ▸ (e.map_app x).trans (h x hx)⟩

theorem IsometryEquiv.hasQuadraticLagrangian_iff
    {Q₁ : QuadraticForm R M₁} {Q₂ : QuadraticForm R M₂}
    (e : Q₁.IsometryEquiv Q₂) : Q₁.HasQuadraticLagrangian ↔ Q₂.HasQuadraticLagrangian :=
  ⟨fun ⟨L, hL⟩ ↦ ⟨L.map e.toLinearEquiv.toLinearMap, e.isQuadraticLagrangian_map_iff.mpr hL⟩,
    fun ⟨L, hL⟩ ↦ ⟨L.map e.symm.toLinearEquiv.toLinearMap,
      e.symm.isQuadraticLagrangian_map_iff.mpr hL⟩⟩

theorem IsometryEquiv.isNeutral_iff
    {Q₁ : QuadraticForm R M₁} {Q₂ : QuadraticForm R M₂}
    (e : Q₁.IsometryEquiv Q₂) : Q₁.IsNeutral ↔ Q₂.IsNeutral :=
  and_congr e.isPolarRegular_iff e.hasQuadraticLagrangian_iff

theorem Equivalent.isNeutral_iff
    {Q₁ : QuadraticForm R M₁} {Q₂ : QuadraticForm R M₂}
    (h : Q₁.Equivalent Q₂) : Q₁.IsNeutral ↔ Q₂.IsNeutral :=
  let ⟨e⟩ := h; e.isNeutral_iff

/-- Product of quadratic Lagrangians is a quadratic Lagrangian for `Q₁.prod Q₂`. -/
theorem IsQuadraticLagrangian.prod
    {Q₁ : QuadraticForm R M₁} {Q₂ : QuadraticForm R M₂}
    {L₁ : Submodule R M₁} {L₂ : Submodule R M₂}
    (h₁ : Q₁.IsQuadraticLagrangian L₁) (h₂ : Q₂.IsQuadraticLagrangian L₂) :
    (Q₁.prod Q₂).IsQuadraticLagrangian (L₁.prod L₂) := by
  refine ⟨isTotallyIsotropic_iff.mpr fun p hp ↦ ?_, ?_⟩
  · rw [QuadraticMap.prod_apply, h₁.1.apply_eq_zero hp.1, h₂.1.apply_eq_zero hp.2, add_zero]
  · rw [polarBilin_prod_eq_bilinProd]
    exact h₁.2.prod h₂.2

/-- Orthogonal direct sum of neutral spaces is neutral. -/
theorem IsNeutral.prod
    {Q₁ : QuadraticForm R M₁} {Q₂ : QuadraticForm R M₂}
    (h₁ : Q₁.IsNeutral) (h₂ : Q₂.IsNeutral) : (Q₁.prod Q₂).IsNeutral := by
  obtain ⟨L₁, hL₁⟩ := h₁.2
  obtain ⟨L₂, hL₂⟩ := h₂.2
  exact ⟨h₁.1.prod h₂.1, ⟨L₁.prod L₂, hL₁.prod hL₂⟩⟩

/-- Negating `Q` preserves quadratic Lagrangians. -/
theorem isQuadraticLagrangian_neg_iff {Q : QuadraticForm R M} {L : Submodule R M} :
    (-Q).IsQuadraticLagrangian L ↔ Q.IsQuadraticLagrangian L := by
  refine and_congr ?_ ?_
  · simp [QuadraticMap.isTotallyIsotropic_iff]
  · rw [polarBilin_neg, LinearMap.BilinForm.isLagrangian_neg_iff]

/-- Negating `Q` preserves and reflects `IsNeutral`. -/
@[simp]
theorem isNeutral_neg_iff {Q : QuadraticForm R M} : (-Q).IsNeutral ↔ Q.IsNeutral :=
  and_congr isPolarRegular_neg_iff (exists_congr fun _ ↦ isQuadraticLagrangian_neg_iff)

theorem IsNeutral.neg {Q : QuadraticForm R M} (h : Q.IsNeutral) : (-Q).IsNeutral :=
  isNeutral_neg_iff.mpr h

/-- Scaling by a unit preserves quadratic Lagrangians. -/
theorem isQuadraticLagrangian_units_smul_iff (u : Rˣ) {Q : QuadraticForm R M}
    {L : Submodule R M} :
    ((u : R) • Q).IsQuadraticLagrangian L ↔ Q.IsQuadraticLagrangian L := by
  refine and_congr ?_ ?_
  · simp [QuadraticMap.isTotallyIsotropic_iff]
  · rw [polarBilin_smul, ← Units.smul_def, LinearMap.BilinForm.isLagrangian_units_smul_iff]

/-- Scaling by a unit preserves and reflects `IsNeutral`. -/
@[simp]
theorem isNeutral_units_smul_iff (u : Rˣ) {Q : QuadraticForm R M} :
    ((u : R) • Q).IsNeutral ↔ Q.IsNeutral :=
  and_congr (isPolarRegular_units_smul_iff u)
    (exists_congr fun _ ↦ isQuadraticLagrangian_units_smul_iff u)

/-- On a subsingleton module, every quadratic form is neutral (with `⊥` as Lagrangian). -/
theorem isNeutral_of_subsingleton [Subsingleton M] (Q : QuadraticForm R M) : Q.IsNeutral :=
  ⟨isPolarRegular_of_subsingleton Q, ⟨(⊥ : Submodule R M), QuadraticMap.isTotallyIsotropic_bot,
    Subsingleton.elim _ _⟩⟩

/-- **Opposite-form diagonal Lagrangian**: for any polar-regular `(M, Q)` over a commutative ring
`R`, `LinearMap.BilinForm.diagonalSubmodule R M` is a quadratic Lagrangian of `Q.prod (-Q)`, so
`Q.prod (-Q)` is neutral in every characteristic. -/
theorem isQuadraticLagrangian_diagonalSubmodule_prod_neg (Q : QuadraticForm R M)
    (hQ : Q.IsPolarRegular) :
    (Q.prod (-Q)).IsQuadraticLagrangian (LinearMap.BilinForm.diagonalSubmodule R M) := by
  refine ⟨isTotallyIsotropic_iff.mpr fun p hp ↦ ?_, ?_⟩
  · have hp' := LinearMap.BilinForm.mem_diagonalSubmodule_iff.mp hp
    simp [QuadraticMap.prod_apply, hp']
  · rw [polarBilin_prod_eq_bilinProd, polarBilin_neg]
    exact LinearMap.BilinForm.isLagrangian_diagonalSubmodule_prod_neg_of_separatingRight hQ.2

theorem isNeutral_prod_neg {Q : QuadraticForm R M} (hQ : Q.IsPolarRegular) :
    (Q.prod (-Q)).IsNeutral :=
  ⟨hQ.prod hQ.neg,
    ⟨LinearMap.BilinForm.diagonalSubmodule R M,
      isQuadraticLagrangian_diagonalSubmodule_prod_neg Q hQ⟩⟩

end PolarHelpers

end QuadraticMap

namespace QuadraticForm

/-! ### 2. Characteristic-Free Hyperbolic Plane and Witt Decomposition -/

section HyperbolicAndDecomposition

/-- The characteristic-free hyperbolic plane `ℍ_R` on `Fin 2 → R` given by `Q(x) = x 0 * x 1`. -/
def polarHyperbolicPlane (R : Type*) [CommSemiring R] : QuadraticForm R (Fin 2 → R) :=
  QuadraticMap.proj (R := R) (A := R) (0 : Fin 2) (1 : Fin 2)

theorem polarHyperbolicPlane_def (R : Type*) [CommSemiring R] :
    polarHyperbolicPlane R = QuadraticMap.proj (R := R) (A := R) (0 : Fin 2) (1 : Fin 2) := rfl

@[simp, grind =]
theorem polarHyperbolicPlane_apply {R : Type*} [CommSemiring R] (x : Fin 2 → R) :
    polarHyperbolicPlane R x = x 0 * x 1 := rfl

@[simp, grind =]
theorem polar_polarHyperbolicPlane {R : Type*} [CommRing R] (x y : Fin 2 → R) :
    polar (polarHyperbolicPlane R) x y = x 0 * y 1 + y 0 * x 1 := by
  simp only [polar, polarHyperbolicPlane_apply, Pi.add_apply]
  ring

/-- Over any commutative ring `R`, `polarHyperbolicPlane R` is polar-regular. -/
theorem isPolarRegular_polarHyperbolicPlane (R : Type*) [CommRing R] :
    (polarHyperbolicPlane R).IsPolarRegular := by
  have hsep : (polarHyperbolicPlane R).polarBilin.SeparatingLeft := by
    intro x hx
    have h0 : x 0 = 0 := by simpa using hx ![0, 1]
    have h1 : x 1 = 0 := by simpa using hx ![1, 0]
    ext i; fin_cases i <;> assumption
  exact (LinearMap.IsRefl.nondegenerate_iff_separatingLeft
    (polarHyperbolicPlane R).isSymm_polarBilin.isRefl).mpr hsep

/-- Over any commutative ring `R`, `R ∙ ![1, 0]` is a quadratic Lagrangian of
`polarHyperbolicPlane R`. -/
theorem isQuadraticLagrangian_polarHyperbolicPlane_e0 (R : Type*) [CommRing R] :
    (polarHyperbolicPlane R).IsQuadraticLagrangian (R ∙ (![1, 0] : Fin 2 → R)) := by
  refine ⟨QuadraticMap.isTotallyIsotropic_span_singleton_iff.mpr (by simp), ?_⟩
  rw [PaperLib.LinearMap.BilinForm.isLagrangian_iff_orthogonal_eq]
  ext x
  rw [LinearMap.BilinForm.mem_orthogonal_iff, Submodule.mem_span_singleton]
  constructor
  · intro hx
    have hx1 : x 1 = 0 := by
      simpa using hx ![1, 0] (Submodule.mem_span_singleton_self _)
    refine ⟨x 0, ?_⟩
    ext i; fin_cases i <;> simp [hx1]
  · rintro ⟨c, rfl⟩ y hy
    obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hy
    simp

/-- Over any commutative ring `R`, `polarHyperbolicPlane R` is neutral. -/
theorem isNeutral_polarHyperbolicPlane (R : Type*) [CommRing R] :
    (polarHyperbolicPlane R).IsNeutral :=
  ⟨isPolarRegular_polarHyperbolicPlane R,
    ⟨R ∙ ![1, 0], isQuadraticLagrangian_polarHyperbolicPlane_e0 R⟩⟩

/-- When `2` is invertible in `K`, `polarHyperbolicPlane K` is isometric to
`TauCeti.hyperbolicPlane K`. -/
theorem equivalent_polarHyperbolicPlane_hyperbolicPlane {K : Type*} [Field K]
    [Invertible (2 : K)] :
    (polarHyperbolicPlane K).Equivalent (TauCeti.hyperbolicPlane K) := by
  have hspan : Submodule.span K ({![1, 0], ![0, 1]} : Set (Fin 2 → K)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x = x 0 • ![1, 0] + x 1 • ![0, 1] := by ext i; fin_cases i <;> simp
    rw [hx]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have heq := (polarHyperbolicPlane K).equivalent_restrict_span_pair_hyperbolicPlane
    (x := ![1, 0]) (y := ![0, 1]) (by simp) (by simp) (by simp)
  refine QuadraticMap.Equivalent.trans ⟨{
    toLinearEquiv := (LinearEquiv.ofTop _ hspan).symm
    map_app' := fun _ ↦ rfl
  }⟩ heq

end HyperbolicAndDecomposition

section FieldDecomposition

universe u v

variable {K : Type u} [Field K]

/-- Two isotropic vectors `x, y : V` with `polar Q x y = 1` span an isometric copy of
`polarHyperbolicPlane K` in arbitrary characteristic (no `[Invertible (2 : K)]` needed). -/
def polarHyperbolicPairIsometryEquiv {V : Type v} [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) {x y : V} (hxQ : Q x = 0) (hyQ : Q y = 0) (hxy : polar Q x y = 1) :
    (polarHyperbolicPlane K).IsometryEquiv (Q.restrict (Submodule.span K ({x, y} : Set V))) := by
  let f : (Fin 2 → K) →ₗ[K] Submodule.span K ({x, y} : Set V) :=
    { toFun := fun c ↦ ⟨c 0 • x + c 1 • y,
        add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))⟩
      map_add' := fun a b ↦ Subtype.ext <| by simp [add_smul]; abel
      map_smul' := fun r a ↦ Subtype.ext <| by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, SetLike.val_smul,
          smul_add] }
  have hf_bij : Function.Bijective f :=
    ⟨fun c d hcd ↦ by
      have hsub : (c 0 - d 0) • x + (c 1 - d 1) • y = 0 := by
        have hval : c 0 • x + c 1 • y = d 0 • x + d 1 • y := congrArg Subtype.val hcd
        rw [← sub_eq_zero] at hval
        simpa [sub_smul, add_sub_add_comm] using hval
      have h1 := congrArg (polar Q y) hsub
      have h0 := congrArg (polar Q x) hsub
      have hyx : polar Q y x = 1 := by rw [polar_comm, hxy]
      simp only [polar_add_right, polar_smul_right, polar_self, hxQ, hyQ, hxy, hyx,
        polar_zero_right, nsmul_zero, smul_eq_mul, mul_zero, mul_one, add_zero, zero_add] at h0 h1
      ext i; fin_cases i
      · exact sub_eq_zero.mp h1
      · exact sub_eq_zero.mp h0,
    fun ⟨w, hw⟩ ↦ by
      rw [Submodule.mem_span_pair] at hw
      obtain ⟨a, b, rfl⟩ := hw
      exact ⟨![a, b], Subtype.ext (by simp [f])⟩⟩
  refine { toLinearEquiv := LinearEquiv.ofBijective f hf_bij, map_app' := fun c ↦ ?_ }
  change Q (c 0 • x + c 1 • y) = c 0 * c 1
  rw [QuadraticMap.map_add Q, Q.map_smul, Q.map_smul, polar_smul_left,
    polar_smul_right, hxQ, hyQ, hxy]
  simp [smul_eq_mul]

@[simp]
theorem coe_polarHyperbolicPairIsometryEquiv {V : Type v} [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) {x y : V} (hxQ : Q x = 0) (hyQ : Q y = 0) (hxy : polar Q x y = 1)
    (c : Fin 2 → K) :
    (polarHyperbolicPairIsometryEquiv Q hxQ hyQ hxy c : V) = c 0 • x + c 1 • y := rfl

/-- **Characteristic-free hyperbolic plane splitting**: for a polar-regular quadratic form `Q` over
an arbitrary field `K` (including `char K = 2`), every nonzero isotropic vector `x` (`Q x = 0`)
admits an isotropic partner `y` (`Q y = 0`, `polar Q x y = 1`) such that `P = span {x, y}` is
isometric to `polarHyperbolicPlane K`, polar-regular of dimension `2`, has `K ∙ x` as a quadratic
Lagrangian, and splits `V = P ⊕ P^⊥` orthogonally with `(Q.restrict P^⊥)` polar-regular. -/
theorem exists_polarHyperbolicPlane_orthogonal_of_isotropic {V : Type v} [AddCommGroup V]
    [Module K V] {Q : QuadraticForm K V} (hQ : Q.IsPolarRegular) {x : V} (hx0 : x ≠ 0)
    (hxQ : Q x = 0) :
    ∃ y : V, Q y = 0 ∧ polar Q x y = 1 ∧
      let P := Submodule.span K ({x, y} : Set V)
      Module.finrank K P = 2 ∧
        (Q.restrict P).IsPolarRegular ∧
        (Q.restrict P).IsQuadraticLagrangian ((K ∙ x).comap P.subtype) ∧
        Nonempty ((polarHyperbolicPlane K).IsometryEquiv (Q.restrict P)) ∧
        IsCompl P (LinearMap.BilinForm.orthogonal Q.polarBilin P) ∧
        (Q.restrict (LinearMap.BilinForm.orthogonal Q.polarBilin P)).IsPolarRegular ∧
        Q.Equivalent
          ((polarHyperbolicPlane K).prod
            (Q.restrict (LinearMap.BilinForm.orthogonal Q.polarBilin P))) := by
  obtain ⟨z, hxz⟩ : ∃ z : V, Q.polarBilin x z ≠ 0 := by
    by_contra! hcon; exact hx0 (hQ.1 x hcon)
  set z' : V := (Q.polarBilin x z)⁻¹ • z with hz'_def
  have hxz' : polar Q x z' = 1 := by
    change Q.polarBilin x ((Q.polarBilin x z)⁻¹ • z) = 1
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hxz]
  set c : K := Q z'
  set y : V := z' - c • x with hy_def
  have hyQ : Q y = 0 := by
    have hy_eq : y = z' + -(c • x) := sub_eq_add_neg z' (c • x)
    rw [hy_eq, QuadraticMap.map_add Q, Q.map_neg, Q.map_smul c x, hxQ, smul_zero,
      add_zero, polar_neg_right, polar_smul_right, polar_comm Q z' x, hxz']
    simp [c, smul_eq_mul]
  have hxy : polar Q x y = 1 := by
    rw [hy_def, polar_sub_right Q x z' (c • x), hxz', polar_smul_right, polar_self, hxQ,
      nsmul_zero, smul_zero, sub_zero]
  let P := Submodule.span K ({x, y} : Set V)
  let eP := polarHyperbolicPairIsometryEquiv Q hxQ hyQ hxy
  have hdimP : Module.finrank K P = 2 := by
    simpa using eP.toLinearEquiv.finrank_eq.symm
  have hregP : (Q.restrict P).IsPolarRegular :=
    eP.isPolarRegular_iff.mp (isPolarRegular_polarHyperbolicPlane K)
  have hLagP : (Q.restrict P).IsQuadraticLagrangian ((K ∙ x).comap P.subtype) := by
    have hmap : (K ∙ (![1, 0] : Fin 2 → K)).map eP.toLinearEquiv.toLinearMap =
        (K ∙ x).comap P.subtype := by
      ext ⟨u, hu⟩
      simp only [Submodule.mem_map, Submodule.mem_span_singleton, LinearEquiv.coe_toLinearMap,
        Submodule.mem_comap, Submodule.coe_subtype]
      constructor
      · rintro ⟨_, ⟨c, rfl⟩, hcu⟩
        refine ⟨c, ?_⟩
        have hval : (eP (c • ![1, 0]) : V) = u := congrArg Subtype.val hcu
        simpa [eP] using hval
      · rintro ⟨c, rfl⟩
        refine ⟨c • ![1, 0], ⟨c, rfl⟩, Subtype.ext ?_⟩
        simp [eP]
    rw [← hmap]
    exact eP.isQuadraticLagrangian_map_iff.mpr (isQuadraticLagrangian_polarHyperbolicPlane_e0 K)
  have : FiniteDimensional K P := Module.finite_of_finrank_pos (by omega)
  have hPB : (LinearMap.BilinForm.restrict Q.polarBilin P).Nondegenerate := by
    have h := hregP
    rw [isPolarRegular_iff, QuadraticMap.polarBilin_restrict] at h
    exact h
  have hbijP : Function.Bijective (LinearMap.BilinForm.restrict Q.polarBilin P) := by
    have hinj := LinearMap.ker_eq_bot.mp (LinearMap.BilinForm.Nondegenerate.ker_eq_bot hPB)
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp hinj⟩
  have hCompl : IsCompl P (LinearMap.BilinForm.orthogonal Q.polarBilin P) :=
    LinearMap.BilinForm.isCompl_orthogonal_of_restrict_bijective Q.polarBilin P
      (Q.isSymm_polarBilin.restrict P) hbijP
  have hregOrth : (Q.restrict (LinearMap.BilinForm.orthogonal Q.polarBilin P)).IsPolarRegular := by
    rw [isPolarRegular_iff, QuadraticMap.polarBilin_restrict]
    exact LinearMap.BilinForm.nondegenerate_restrict_orthogonal_of_sup_eq_top
      Q.isSymm_polarBilin.isRefl hQ.2 hCompl.sup_eq_top
  have hEquiv : Q.Equivalent
      ((polarHyperbolicPlane K).prod
        (Q.restrict (LinearMap.BilinForm.orthogonal Q.polarBilin P))) :=
    QuadraticMap.Equivalent.trans
      ⟨(QuadraticMap.IsometryEquiv.prodRestrictOrthogonal Q P hCompl).symm⟩
      (QuadraticMap.Equivalent.prod ⟨eP.symm⟩ (QuadraticMap.Equivalent.refl _))
  exact ⟨y, hyQ, hxy, hdimP, hregP, hLagP, ⟨eP⟩, hCompl, hregOrth, hEquiv⟩

/-- Every neutral finite-dimensional quadratic space has even dimension `2 * dim L`. -/
theorem IsNeutral.even_finrank {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {Q : QuadraticForm K V} (hN : Q.IsNeutral) : Even (Module.finrank K V) := by
  obtain ⟨L, hL⟩ := hN.2
  exact ⟨Module.finrank K L, by linarith [hL.2.two_mul_finrank hN.1]⟩

/-- An anisotropic neutral finite-dimensional quadratic space has dimension `0`. -/
theorem finrank_eq_zero_of_anisotropic_of_isNeutral {V : Type v} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {Q : QuadraticForm K V} (hAni : Q.Anisotropic) (hN : Q.IsNeutral) :
    Module.finrank K V = 0 := by
  obtain ⟨L, hTI, hLag⟩ := hN.2
  have hdim := hLag.two_mul_finrank hN.1
  have hbot : L = ⊥ := (Submodule.eq_bot_iff L).mpr fun x hx ↦ hAni x (hTI.apply_eq_zero hx)
  rw [hbot, finrank_bot] at hdim
  omega

/-- Direct sum of two polar-orthogonal subspaces inside `V` is isometric to `Q.restrict (S ⊔ T)`
whenever `Disjoint S T`. -/
private def restrictSupIsometryEquiv {V : Type v} [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) {S T : Submodule K V} (hdisj : Disjoint S T)
    (horth : ∀ s ∈ S, ∀ t ∈ T, Q.polarBilin s t = 0) :
    ((Q.restrict S).prod (Q.restrict T)).IsometryEquiv (Q.restrict (S ⊔ T)) := by
  let f : (S × T) →ₗ[K] (S ⊔ T : Submodule K V) :=
    { toFun := fun p ↦ ⟨(p.1 : V) + (p.2 : V), Submodule.add_mem_sup p.1.property p.2.property⟩
      map_add' := fun a b ↦ Subtype.ext <| by simp; abel
      map_smul' := fun r a ↦ Subtype.ext <| by
        simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, RingHom.id_apply, smul_add] }
  have hf_bij : Function.Bijective f :=
    ⟨fun a b hab ↦ by
      have hval : (a.1 : V) + (a.2 : V) = (b.1 : V) + (b.2 : V) := congrArg Subtype.val hab
      have hsub : (a.1 : V) - (b.1 : V) = (b.2 : V) - (a.2 : V) := by
        calc (a.1 : V) - (b.1 : V) = ((a.1 : V) + (a.2 : V)) - (b.1 : V) - (a.2 : V) := by abel
          _ = ((b.1 : V) + (b.2 : V)) - (b.1 : V) - (a.2 : V) := by rw [hval]
          _ = (b.2 : V) - (a.2 : V) := by abel
      have h0 : (a.1 : V) - (b.1 : V) = 0 :=
        Submodule.disjoint_def.mp hdisj _ (sub_mem a.1.property b.1.property)
            (hsub ▸ sub_mem b.2.property a.2.property)
      exact Prod.ext (Subtype.ext (sub_eq_zero.mp h0))
        (Subtype.ext (sub_eq_zero.mp (hsub.symm.trans h0)).symm),
    fun ⟨w, hw⟩ ↦ by
      obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.mp hw
      exact ⟨(⟨s, hs⟩, ⟨t, ht⟩), rfl⟩⟩
  refine { toLinearEquiv := LinearEquiv.ofBijective f hf_bij, map_app' := fun p ↦ ?_ }
  change Q ((p.1 : V) + (p.2 : V)) = Q p.1 + Q p.2
  rw [QuadraticMap.map_add Q, ← polarBilin_apply_apply, horth p.1 p.1.property p.2 p.2.property,
      add_zero]

private theorem exists_aniso_neutral_aux (n : ℕ) :
    ∀ {W : Type v} [AddCommGroup W] [Module K W] [FiniteDimensional K W],
      Module.finrank K W = n →
      ∀ (Q : QuadraticForm K W), Q.IsPolarRegular →
        ∃ A N : Submodule K W, IsCompl A N ∧
          (∀ a ∈ A, ∀ m ∈ N, Q.polarBilin a m = 0) ∧
          (Q.restrict A).IsPolarRegular ∧ (Q.restrict A).Anisotropic ∧
          (Q.restrict N).IsNeutral ∧
          Q.Equivalent ((Q.restrict A).prod (Q.restrict N)) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro W _ _ _ hdim Q hQ
    by_cases hAni : Q.Anisotropic
    · refine ⟨⊤, ⊥, isCompl_top_bot, fun _ _ m hm ↦ ?_, ?_, ?_, isNeutral_of_subsingleton _, ?_⟩
      · rw [(Submodule.mem_bot K).mp hm, map_zero]
      · have eTop : (Q.restrict (⊤ : Submodule K W)).IsometryEquiv Q :=
          { toLinearEquiv := Submodule.topEquiv
            map_app' := fun _ ↦ rfl }
        exact eTop.isPolarRegular_iff.mpr hQ
      · intro x hx; exact Subtype.ext (hAni x.val hx)
      · have eTop : Q.IsometryEquiv (Q.restrict (⊤ : Submodule K W)) :=
          { toLinearEquiv := Submodule.topEquiv.symm
            map_app' := fun _ ↦ rfl }
        exact ⟨eTop.trans (QuadraticMap.IsometryEquiv.prodSubsingletonRight _ _).symm⟩
    · rw [QuadraticMap.not_anisotropic_iff_exists] at hAni
      obtain ⟨x, hx0, hxQ⟩ := hAni
      obtain ⟨y, _, _, hdimP, hregP, hLagP, _, hComplP, hregU, _⟩ :=
        exists_polarHyperbolicPlane_orthogonal_of_isotropic hQ hx0 hxQ
      set P := Submodule.span K ({x, y} : Set W)
      set U := LinearMap.BilinForm.orthogonal Q.polarBilin P
      have hdimPU := Submodule.finrank_add_eq_of_isCompl hComplP
      obtain ⟨A₀, N₀, hCompl₀, horth₀, hregA₀, hAniA₀, hNeutN₀, _⟩ :=
        ih (Module.finrank K U) (by omega) rfl (Q.restrict U) hregU
      let A : Submodule K W := A₀.map U.subtype
      let N : Submodule K W := P ⊔ N₀.map U.subtype
      have hComplAN : IsCompl A N := by
        refine ⟨Submodule.disjoint_def.mpr fun w hwA hwN ↦ ?_, codisjoint_iff.mpr ?_⟩
        · obtain ⟨a, haA₀, rfl⟩ := Submodule.mem_map.mp hwA
          obtain ⟨p, hpP, u', hu', hp_eq⟩ := Submodule.mem_sup.mp hwN
          obtain ⟨n₀, hnN₀, rfl⟩ := Submodule.mem_map.mp hu'
          have hp0 : p = 0 := Submodule.disjoint_def.mp hComplP.disjoint p hpP <| by
            have heq : p = (a : W) - (n₀ : W) := eq_sub_of_add_eq hp_eq
            rw [heq]; exact sub_mem a.property n₀.property
          have han_eq : a = n₀ := Subtype.ext (by simpa [hp0] using hp_eq.symm)
          have ha0 : a = 0 := Submodule.disjoint_def.mp hCompl₀.disjoint a haA₀ (han_eq ▸ hnN₀)
          simp [ha0]
        · rw [eq_top_iff]
          intro w _
          have hwPU : w ∈ P ⊔ U := hComplP.sup_eq_top ▸ Submodule.mem_top
          obtain ⟨p, hpP, u, huU, rfl⟩ := Submodule.mem_sup.mp hwPU
          have huAN : (⟨u, huU⟩ : U) ∈ A₀ ⊔ N₀ := hCompl₀.sup_eq_top ▸ Submodule.mem_top
          obtain ⟨a, haA₀, n₀, hnN₀, han⟩ := Submodule.mem_sup.mp huAN
          have hu_eq : u = (a : W) + (n₀ : W) := by
            simpa using congrArg Subtype.val han.symm
          rw [hu_eq, show p + ((a : W) + (n₀ : W)) = (a : W) + (p + (n₀ : W)) by abel]
          exact Submodule.add_mem_sup (Submodule.mem_map_of_mem haA₀)
            (Submodule.add_mem_sup hpP (Submodule.mem_map_of_mem hnN₀))
      have horthAN : ∀ a ∈ A, ∀ m ∈ N, Q.polarBilin a m = 0 := by
        rintro _ ⟨a, haA₀, rfl⟩ m hmN
        obtain ⟨p, hpP, _, ⟨n₀, hnN₀, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hmN
        have hap : Q.polarBilin (a : W) p = 0 :=
            Q.isSymm_polarBilin.isRefl p (a : W) (a.property p hpP)
        change Q.polarBilin (a : W) (p + (n₀ : W)) = 0
        rw [map_add, hap, zero_add]
        exact horth₀ a haA₀ n₀ hnN₀
      have hInjA : Function.Injective (U.subtype.domRestrict A₀) :=
        fun _ _ h ↦ A₀.injective_subtype (U.injective_subtype h)
      have eA : ((Q.restrict U).restrict A₀).IsometryEquiv (Q.restrict A) :=
        { toLinearEquiv := (LinearEquiv.ofInjective (U.subtype.domRestrict A₀) hInjA).trans
            (LinearEquiv.ofEq _ _ (by ext; simp [A]))
          map_app' := fun _ ↦ rfl }
      have hInjN₀ : Function.Injective (U.subtype.domRestrict N₀) :=
        fun _ _ h ↦ N₀.injective_subtype (U.injective_subtype h)
      have eN₀ : ((Q.restrict U).restrict N₀).IsometryEquiv (Q.restrict (N₀.map U.subtype)) :=
        { toLinearEquiv := (LinearEquiv.ofInjective (U.subtype.domRestrict N₀) hInjN₀).trans
            (LinearEquiv.ofEq _ _ (by ext; simp))
          map_app' := fun _ ↦ rfl }
      have hDisjPN₀ : Disjoint P (N₀.map U.subtype) :=
        hComplP.disjoint.mono_right (by rintro _ ⟨u, _, rfl⟩; exact u.property)
      have horthPN₀ : ∀ p ∈ P, ∀ m ∈ N₀.map U.subtype, Q.polarBilin p m = 0 := by
        rintro p hpP _ ⟨u, _, rfl⟩
        exact u.property p hpP
      have ePN := restrictSupIsometryEquiv Q hDisjPN₀ horthPN₀
      have hNeutP : (Q.restrict P).IsNeutral := ⟨hregP, ⟨_, hLagP⟩⟩
      have hNeutN : (Q.restrict N).IsNeutral :=
        ePN.isNeutral_iff.mp (hNeutP.prod (eN₀.isNeutral_iff.mp hNeutN₀))
      have hAniA : (Q.restrict A).Anisotropic :=
        (QuadraticMap.Equivalent.anisotropic_iff ⟨eA⟩).mp hAniA₀
      have hregA : (Q.restrict A).IsPolarRegular := eA.isPolarRegular_iff.mp hregA₀
      have eFull := restrictSupIsometryEquiv Q hComplAN.disjoint horthAN
      have eTop : (Q.restrict (A ⊔ N)).IsometryEquiv Q :=
        { toLinearEquiv := (LinearEquiv.ofEq _ _ hComplAN.sup_eq_top).trans Submodule.topEquiv
          map_app' := fun _ ↦ rfl }
      exact ⟨A, N, hComplAN, horthAN, hregA, hAniA, hNeutN, ⟨(eFull.trans eTop).symm⟩⟩

/-- **Characteristic-free Witt decomposition**: every finite-dimensional polar-regular quadratic
space `(V, Q)` over a field `K` (of arbitrary characteristic, including `char K = 2`) decomposes
as an orthogonal direct sum `V = A ⊕ N` of a polar-regular anisotropic core `(A, Q|_A)` and a
neutral complement `(N, Q|_N)`. -/
theorem exists_anisotropic_prod_neutral {V : Type v} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {Q : QuadraticForm K V} (hQ : Q.IsPolarRegular) :
    ∃ A N : Submodule K V, IsCompl A N ∧
      (∀ a ∈ A, ∀ m ∈ N, Q.polarBilin a m = 0) ∧
      (Q.restrict A).IsPolarRegular ∧ (Q.restrict A).Anisotropic ∧
      (Q.restrict N).IsNeutral ∧
      Q.Equivalent ((Q.restrict A).prod (Q.restrict N)) :=
  exists_aniso_neutral_aux (Module.finrank K V) rfl Q hQ

private theorem isNeutral_of_prod_polarHyperbolicPlane
    {A : Type*} [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    {Q_A : QuadraticForm K A} (hRegA : Q_A.IsPolarRegular)
    (hNeut : (Q_A.prod (polarHyperbolicPlane K)).IsNeutral) : Q_A.IsNeutral := by
  let x : Fin 2 → K := ![1, 0]
  have hx0 : x ≠ 0 := by intro h; exact one_ne_zero (congrFun h 0)
  have hLagX : (polarHyperbolicPlane K).IsQuadraticLagrangian (K ∙ x) :=
    isQuadraticLagrangian_polarHyperbolicPlane_e0 K
  have hRegP : (polarHyperbolicPlane K).IsPolarRegular := isPolarRegular_polarHyperbolicPlane K
  have hdimP : Module.finrank K (Fin 2 → K) = 2 := Module.finrank_fin_fun K
  obtain ⟨L, hTI, hL⟩ := hNeut.2
  have hndAP : (Q_A.prod (polarHyperbolicPlane K)).polarBilin.Nondegenerate := hRegA.prod hRegP
  have hdimL : 2 * Module.finrank K L = Module.finrank K A + 2 := by
    have h := hL.two_mul_finrank hndAP
    rwa [Module.finrank_prod, hdimP] at h
  let l₀ : A × (Fin 2 → K) := (0, x)
  have hl₀_ne : l₀ ≠ 0 := fun h ↦ hx0 (congrArg Prod.snd h)
  have horth_l₀ :
      LinearMap.BilinForm.orthogonal (Q_A.prod (polarHyperbolicPlane K)).polarBilin (K ∙ l₀) =
        (⊤ : Submodule K A).prod (K ∙ x) := by
    have hspan_eq : (K ∙ l₀) = (⊥ : Submodule K A).prod (K ∙ x) := by
      ext ⟨a, p⟩
      simp only [l₀, Submodule.mem_span_singleton, Submodule.mem_prod, Submodule.mem_bot,
        Prod.smul_mk, smul_zero, Prod.mk.injEq]
      exact ⟨fun ⟨c, h1, h2⟩ ↦ ⟨h1.symm, c, h2⟩, fun ⟨ha, c, hp⟩ ↦ ⟨c, ha.symm, hp⟩⟩
    rw [hspan_eq, polarBilin_prod_eq_bilinProd, PaperLib.LinearMap.BilinForm.orthogonal_prod,
      LinearMap.BilinForm.orthogonal_bot, hLagX.2.orthogonal_eq]
  by_cases hxL : l₀ ∈ L
  · let L_A : Submodule K A := L.comap (LinearMap.inl K A (Fin 2 → K))
    have hspan_le : (K ∙ l₀) ≤ L := by rw [Submodule.span_le]; rintro _ rfl; exact hxL
    have hL_le : L ≤
        LinearMap.BilinForm.orthogonal (Q_A.prod (polarHyperbolicPlane K)).polarBilin (K ∙ l₀) :=
      hL.orthogonal_eq ▸ LinearMap.BilinForm.orthogonal_le hspan_le
    rw [horth_l₀] at hL_le
    have hsup : L_A.map (LinearMap.inl K A (Fin 2 → K)) ⊔ (K ∙ l₀) = L := by
      refine le_antisymm (sup_le (by rintro _ ⟨a, ha, rfl⟩; exact ha) hspan_le) fun u hu ↦ ?_
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hL_le hu).2
      have hu1_mem : (u.1, (0 : Fin 2 → K)) ∈ L := by
        have heq : (u.1, (0 : Fin 2 → K)) = u - c • l₀ := by ext <;> simp [l₀, hc]
        exact heq ▸ sub_mem hu (Submodule.smul_mem L c hxL)
      refine Submodule.mem_sup.mpr ⟨(u.1, 0), ⟨u.1, hu1_mem, rfl⟩, c • l₀,
        Submodule.mem_span_singleton.mpr ⟨c, rfl⟩, ?_⟩
      ext <;> simp [l₀, hc]
    have hdisj : Disjoint (L_A.map (LinearMap.inl K A (Fin 2 → K))) (K ∙ l₀) := by
      rw [Submodule.disjoint_def]
      rintro _ ⟨a, _, rfl⟩ hsp
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hsp
      obtain rfl : a = 0 := by simpa [l₀] using (congrArg Prod.fst hc).symm
      rfl
    have hinj_inl : Function.Injective (LinearMap.inl K A (Fin 2 → K)) :=
      fun _ _ h ↦ congrArg Prod.fst h
    have hinj_dom : Function.Injective ((LinearMap.inl K A (Fin 2 → K)).domRestrict L_A) :=
      hinj_inl.comp L_A.injective_subtype
    have hmap_range : L_A.map (LinearMap.inl K A (Fin 2 → K)) =
        LinearMap.range ((LinearMap.inl K A (Fin 2 → K)).domRestrict L_A) := by ext; simp
    have hdim_sum := Submodule.finrank_sup_add_finrank_inf_eq
      (L_A.map (LinearMap.inl K A (Fin 2 → K))) (K ∙ l₀)
    rw [hsup, hdisj.eq_bot, finrank_bot, add_zero, hmap_range,
      LinearMap.finrank_range_of_inj hinj_dom, finrank_span_singleton hl₀_ne] at hdim_sum
    have hTI_LA : Q_A.IsTotallyIsotropic L_A := isTotallyIsotropic_iff.mpr fun a ha ↦ by
      simpa [QuadraticMap.prod_apply] using hTI.apply_eq_zero ha
    have hiso_LA : PaperLib.LinearMap.BilinForm.IsIsotropic Q_A.polarBilin L_A :=
      PaperLib.LinearMap.BilinForm.isIsotropic_iff_forall.mpr fun _ ha₁ _ ha₂ ↦
        hTI_LA.polar_eq_zero ha₁ ha₂
    exact ⟨hRegA, ⟨L_A, hTI_LA, hiso_LA.isLagrangian_of_two_mul_finrank_eq hRegA (by omega)⟩⟩
  · have hSymmAP := (Q_A.prod (polarHyperbolicPlane K)).isSymm_polarBilin
    have hnot_le :
        ¬ L ≤ LinearMap.BilinForm.orthogonal
          (Q_A.prod (polarHyperbolicPlane K)).polarBilin (K ∙ l₀) := fun hle ↦ by
      have hl₀_orth : l₀ ∈ LinearMap.BilinForm.orthogonal
          (Q_A.prod (polarHyperbolicPlane K)).polarBilin L :=
        LinearMap.BilinForm.mem_orthogonal_iff.mpr fun u hu ↦
          hSymmAP.isRefl l₀ u
            (LinearMap.BilinForm.mem_orthogonal_iff.mp (hle hu) l₀
              (Submodule.mem_span_singleton_self l₀))
      rw [hL.orthogonal_eq] at hl₀_orth
      exact hxL hl₀_orth
    let U : Submodule K (A × (Fin 2 → K)) :=
      L ⊓ LinearMap.BilinForm.orthogonal (Q_A.prod (polarHyperbolicPlane K)).polarBilin (K ∙ l₀)
    have hsup_orth :
        L ⊔ LinearMap.BilinForm.orthogonal
          (Q_A.prod (polarHyperbolicPlane K)).polarBilin (K ∙ l₀) = ⊤ := by
      have hcodim :
          Module.finrank K (LinearMap.BilinForm.orthogonal
            (Q_A.prod (polarHyperbolicPlane K)).polarBilin (K ∙ l₀)) + 1 =
            Module.finrank K (A × (Fin 2 → K)) := by
        rw [LinearMap.BilinForm.finrank_orthogonal hndAP,
          finrank_span_singleton hl₀_ne, Module.finrank_prod, hdimP]; omega
      obtain ⟨u, huL, hu_not⟩ := not_le_iff_exists_mem_notMem.mp hnot_le
      have hlt :
          LinearMap.BilinForm.orthogonal (Q_A.prod (polarHyperbolicPlane K)).polarBilin (K ∙ l₀) <
            L ⊔ LinearMap.BilinForm.orthogonal
              (Q_A.prod (polarHyperbolicPlane K)).polarBilin (K ∙ l₀) :=
        lt_of_le_of_ne le_sup_right fun heq ↦ hu_not (heq ▸ Submodule.mem_sup_left huL)
      have hlt_dim := Submodule.finrank_lt_finrank_of_lt hlt
      have hle_dim := Submodule.finrank_le
        (L ⊔ LinearMap.BilinForm.orthogonal
          (Q_A.prod (polarHyperbolicPlane K)).polarBilin (K ∙ l₀))
      exact Submodule.eq_top_of_finrank_eq (by omega)
    have hdimU : 2 * Module.finrank K U = Module.finrank K A := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq L
        (LinearMap.BilinForm.orthogonal (Q_A.prod (polarHyperbolicPlane K)).polarBilin (K ∙ l₀))
      change Module.finrank K
          ↥(L ⊔ LinearMap.BilinForm.orthogonal
            (Q_A.prod (polarHyperbolicPlane K)).polarBilin (K ∙ l₀)) +
        Module.finrank K U = _ at h
      rw [hsup_orth, finrank_top, LinearMap.BilinForm.finrank_orthogonal hndAP,
        finrank_span_singleton hl₀_ne, Module.finrank_prod, hdimP] at h; omega
    let prA : A × (Fin 2 → K) →ₗ[K] A := LinearMap.fst K A (Fin 2 → K)
    let L_A : Submodule K A := U.map prA
    have hinj_U : Function.Injective (prA.domRestrict U) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      rintro ⟨u, huL, huOrth⟩ hker; apply Subtype.ext
      have hu1 : u.1 = 0 := LinearMap.mem_ker.mp hker
      rw [horth_l₀] at huOrth
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp huOrth.2
      have hu_eq : u = c • l₀ := Prod.ext (by simp [hu1, l₀]) (by simp [hc, l₀])
      by_cases hc0 : c = 0
      · simp [hu_eq, hc0]
      · exact False.elim <| hxL (by
          have hmem : c⁻¹ • u ∈ L := Submodule.smul_mem L c⁻¹ huL
          rwa [hu_eq, inv_smul_smul₀ hc0] at hmem)
    have hrange_eq : L_A = LinearMap.range (prA.domRestrict U) := by ext; simp [L_A, prA]
    have hdim_LA : 2 * Module.finrank K L_A = Module.finrank K A := by
      rw [hrange_eq, LinearMap.finrank_range_of_inj hinj_U, hdimU]
    have hTI_LA : Q_A.IsTotallyIsotropic L_A := isTotallyIsotropic_iff.mpr (by
      rintro _ ⟨u, ⟨huL, huOrth⟩, rfl⟩
      rw [horth_l₀] at huOrth
      have hQP0 : polarHyperbolicPlane K u.2 = 0 := hLagX.1.apply_eq_zero huOrth.2
      have htot : Q_A u.1 + polarHyperbolicPlane K u.2 = 0 := hTI.apply_eq_zero huL
      rwa [hQP0, add_zero] at htot)
    have hiso_LA : PaperLib.LinearMap.BilinForm.IsIsotropic Q_A.polarBilin L_A :=
      PaperLib.LinearMap.BilinForm.isIsotropic_iff_forall.mpr fun _ ha₁ _ ha₂ ↦
        hTI_LA.polar_eq_zero ha₁ ha₂
    exact ⟨hRegA, ⟨L_A, hTI_LA, hiso_LA.isLagrangian_of_two_mul_finrank_eq hRegA hdim_LA⟩⟩

/-- **Characterization of neutral quadratic spaces**: a finite-dimensional quadratic space `(V, Q)`
over an arbitrary field `K` is neutral if and only if it is isometric to a finite orthogonal sum
`QuadraticMap.pi (fun _ : Fin m ↦ polarHyperbolicPlane K)` of characteristic-free hyperbolic
planes. -/
theorem isNeutral_iff_exists_pi_polarHyperbolicPlane {V : Type v} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {Q : QuadraticForm K V} :
    Q.IsNeutral ↔
      ∃ m : ℕ, Q.Equivalent (QuadraticMap.pi fun _ : Fin m ↦ polarHyperbolicPlane K) := by
  have hPiNeut : ∀ m : ℕ, (QuadraticMap.pi fun _ : Fin m ↦ polarHyperbolicPlane K).IsNeutral := by
    intro m
    induction m with
    | zero => exact isNeutral_of_subsingleton _
    | succ m ihm =>
      exact (QuadraticMap.IsometryEquiv.consPi
        (fun _ : Fin (m + 1) ↦ polarHyperbolicPlane K)).isNeutral_iff.mp
        ((isNeutral_polarHyperbolicPlane K).prod ihm)
  constructor
  · intro hN
    suffices ∀ (d : ℕ) {W : Type v} [AddCommGroup W] [Module K W] [FiniteDimensional K W],
        Module.finrank K W = d → ∀ (Q' : QuadraticForm K W), Q'.IsNeutral →
        ∃ m : ℕ, Q'.Equivalent (QuadraticMap.pi fun _ : Fin m ↦ polarHyperbolicPlane K) from
      this (Module.finrank K V) rfl Q hN
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro W _ _ _ hdim Q' hN'
      by_cases hd0 : d = 0
      · have : Subsingleton W := Module.finrank_zero_iff.mp (hdim.trans hd0)
        refine ⟨0, ⟨{
          toLinearEquiv :=
            { toFun := fun _ ↦ Fin.elim0
              map_add' := fun _ _ ↦ funext fun i ↦ Fin.elim0 i
              map_smul' := fun _ _ ↦ funext fun i ↦ Fin.elim0 i
              invFun := fun _ ↦ 0
              left_inv := fun _ ↦ Subsingleton.elim _ _
              right_inv := fun _ ↦ funext fun i ↦ Fin.elim0 i }
          map_app' := fun w ↦ by simp [Subsingleton.elim w 0] }⟩⟩
      · have hNotAni : ¬ Q'.Anisotropic := fun hAni ↦
          hd0 (hdim.symm.trans (finrank_eq_zero_of_anisotropic_of_isNeutral hAni hN'))
        rw [QuadraticMap.not_anisotropic_iff_exists] at hNotAni
        obtain ⟨x, hx0, hxQ⟩ := hNotAni
        obtain ⟨y, _, _, hdimP, _, _, _, hComplP, hregU, hEquivP⟩ :=
          exists_polarHyperbolicPlane_orthogonal_of_isotropic hN'.1 hx0 hxQ
        set P := Submodule.span K ({x, y} : Set W)
        set U := LinearMap.BilinForm.orthogonal Q'.polarBilin P
        have hdimPU := Submodule.finrank_add_eq_of_isCompl hComplP
        have hNeutUP : ((Q'.restrict U).prod (polarHyperbolicPlane K)).IsNeutral :=
          (hEquivP.trans ⟨QuadraticMap.IsometryEquiv.prodComm _ _⟩).isNeutral_iff.mp hN'
        have hNeutU : (Q'.restrict U).IsNeutral :=
          isNeutral_of_prod_polarHyperbolicPlane hregU hNeutUP
        obtain ⟨m₀, hm₀⟩ := ih (Module.finrank K U) (by omega) rfl (Q'.restrict U) hNeutU
        refine ⟨m₀ + 1, ?_⟩
        exact hEquivP.trans
          ((QuadraticMap.Equivalent.prod (QuadraticMap.Equivalent.refl _) hm₀).trans
            ⟨QuadraticMap.IsometryEquiv.consPi (fun _ : Fin (m₀ + 1) ↦ polarHyperbolicPlane K)⟩)
  · rintro ⟨m, hEq⟩
    exact hEq.isNeutral_iff.mpr (hPiNeut m)

/-- **Neutral cancellation (right summand)**: for any finite-dimensional polar-regular quadratic
space `(A, Q_A)` and neutral space `(N, Q_N)` over a field `K` (of arbitrary characteristic),
`(Q_A.prod Q_N).IsNeutral ↔ Q_A.IsNeutral`. -/
theorem isNeutral_prod_iff_of_isNeutral_right
    {A : Type*} {N : Type v} [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    {Q_A : QuadraticForm K A} {Q_N : QuadraticForm K N}
    (hRegA : Q_A.IsPolarRegular) (hNeutN : Q_N.IsNeutral) :
    (Q_A.prod Q_N).IsNeutral ↔ Q_A.IsNeutral := by
  refine ⟨fun hNeut ↦ ?_, fun hA ↦ hA.prod hNeutN⟩
  obtain ⟨m, hm⟩ := isNeutral_iff_exists_pi_polarHyperbolicPlane.mp hNeutN
  suffices ∀ k : ℕ,
      (Q_A.prod (QuadraticMap.pi fun _ : Fin k ↦ polarHyperbolicPlane K)).IsNeutral →
      Q_A.IsNeutral from
    this m ((QuadraticMap.Equivalent.prod (QuadraticMap.Equivalent.refl Q_A) hm).isNeutral_iff.mp
      hNeut)
  intro k
  induction k with
  | zero =>
    intro hPi
    exact (QuadraticMap.IsometryEquiv.prodSubsingletonRight Q_A _).isNeutral_iff.mp hPi
  | succ k ihk =>
    intro hPi
    let H := polarHyperbolicPlane K
    let PiK := QuadraticMap.pi fun _ : Fin k ↦ H
    have eCons : (H.prod PiK).IsometryEquiv (QuadraticMap.pi fun _ : Fin (k + 1) ↦ H) :=
      QuadraticMap.IsometryEquiv.consPi (fun _ : Fin (k + 1) ↦ H)
    have eReassoc :
        ((Q_A.prod PiK).prod H).IsometryEquiv
          (Q_A.prod (QuadraticMap.pi fun _ : Fin (k + 1) ↦ H)) :=
      (QuadraticMap.IsometryEquiv.prodAssoc Q_A PiK H).trans
        (((QuadraticMap.IsometryEquiv.refl Q_A).prod
          (QuadraticMap.IsometryEquiv.prodComm PiK H)).trans
          ((QuadraticMap.IsometryEquiv.refl Q_A).prod eCons))
    have hRegPiK : PiK.IsPolarRegular :=
      (isNeutral_iff_exists_pi_polarHyperbolicPlane.mpr ⟨k, QuadraticMap.Equivalent.refl _⟩).1
    exact ihk (isNeutral_of_prod_polarHyperbolicPlane (hRegA.prod hRegPiK)
      (eReassoc.isNeutral_iff.mpr hPi))

/-- **Neutral cancellation (left summand)**: if `(N, Q_N)` is neutral and `(A, Q_A)` is
finite-dimensional polar-regular, `(Q_N.prod Q_A).IsNeutral ↔ Q_A.IsNeutral`. -/
theorem isNeutral_prod_iff_of_isNeutral_left
    {A : Type*} {N : Type v} [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    {Q_A : QuadraticForm K A} {Q_N : QuadraticForm K N}
    (hNeutN : Q_N.IsNeutral) (hRegA : Q_A.IsPolarRegular) :
    (Q_N.prod Q_A).IsNeutral ↔ Q_A.IsNeutral :=
  (QuadraticMap.IsometryEquiv.prodComm Q_N Q_A).isNeutral_iff.trans
    (isNeutral_prod_iff_of_isNeutral_right hRegA hNeutN)

/-- **Opposite-form uniqueness of the anisotropic core**: for finite-dimensional polar-regular
anisotropic quadratic spaces `(A₁, Q₁)` and `(A₂, Q₂)` over an arbitrary field `K`,
`(Q₁.prod (-Q₂)).IsNeutral ↔ Q₁.Equivalent Q₂`. -/
theorem isNeutral_prod_neg_iff_equivalent_of_anisotropic
    {A₁ A₂ : Type*} [AddCommGroup A₁] [Module K A₁] [FiniteDimensional K A₁]
    [AddCommGroup A₂] [Module K A₂] [FiniteDimensional K A₂]
    {Q₁ : QuadraticForm K A₁} {Q₂ : QuadraticForm K A₂}
    (hReg₂ : Q₂.IsPolarRegular) (hAni₁ : Q₁.Anisotropic) (hAni₂ : Q₂.Anisotropic) :
    (Q₁.prod (-Q₂)).IsNeutral ↔ Q₁.Equivalent Q₂ := by
  refine ⟨fun hNeut ↦ ?_, fun ⟨e⟩ ↦
    (e.prod (QuadraticMap.IsometryEquiv.refl (-Q₂))).isNeutral_iff.mpr (isNeutral_prod_neg hReg₂)⟩
  obtain ⟨L, hTI, hL⟩ := hNeut.2
  have hdimL : 2 * Module.finrank K L = Module.finrank K A₁ + Module.finrank K A₂ := by
    rw [← Module.finrank_prod]; exact hL.two_mul_finrank hNeut.1
  let p₁ : L →ₗ[K] A₁ := (LinearMap.fst K A₁ A₂).domRestrict L
  let p₂ : L →ₗ[K] A₂ := (LinearMap.snd K A₁ A₂).domRestrict L
  have hp₁_inj : Function.Injective p₁ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨⟨a₁, a₂⟩, hmem⟩ hker
    have ha₁ : a₁ = 0 := LinearMap.mem_ker.mp hker
    have ha₂ : a₂ = 0 := hAni₂ a₂
      (neg_eq_zero.mp (by simpa [ha₁] using hTI.apply_eq_zero hmem))
    exact Subtype.ext (Prod.ext ha₁ ha₂)
  have hp₂_inj : Function.Injective p₂ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨⟨a₁, a₂⟩, hmem⟩ hker
    have ha₂ : a₂ = 0 := LinearMap.mem_ker.mp hker
    have ha₁ : a₁ = 0 := hAni₁ a₁ (by simpa [ha₂] using hTI.apply_eq_zero hmem)
    exact Subtype.ext (Prod.ext ha₁ ha₂)
  have hle₁ := LinearMap.finrank_le_finrank_of_injective hp₁_inj
  have hle₂ := LinearMap.finrank_le_finrank_of_injective hp₂_inj
  let e₁ : L ≃ₗ[K] A₁ := p₁.linearEquivOfInjective hp₁_inj (by omega)
  let e₂ : L ≃ₗ[K] A₂ := p₂.linearEquivOfInjective hp₂_inj (by omega)
  refine ⟨{
    toLinearEquiv := e₁.symm.trans e₂
    map_app' := fun x ↦ by
      let u := e₁.symm x
      have hu : (Q₁.prod (-Q₂)) u = 0 := hTI.apply_eq_zero u.property
      have hu1 : (u : A₁ × A₂).1 = x := e₁.apply_symm_apply x
      have hu2 : (u : A₁ × A₂).2 = e₂ u := rfl
      simp only [QuadraticMap.prod_apply, neg_apply, hu1, hu2] at hu
      exact (add_neg_eq_zero.mp hu).symm }⟩

/-- **Uniqueness of the anisotropic core under neutral stabilization**: if `(A₁, Q₁)` and
`(A₂, Q₂)` are finite-dimensional polar-regular anisotropic spaces over `K` and `(N₁, H₁)`,
`(N₂, H₂)` are neutral with `(Q₁.prod H₁).Equivalent (Q₂.prod H₂)`, then `Q₁.Equivalent Q₂`. -/
theorem equivalent_of_anisotropic_of_prod_isNeutral
    {A₁ A₂ N₁ N₂ : Type*} [AddCommGroup A₁] [Module K A₁] [FiniteDimensional K A₁]
    [AddCommGroup A₂] [Module K A₂] [FiniteDimensional K A₂]
    [AddCommGroup N₁] [Module K N₁] [FiniteDimensional K N₁]
    [AddCommGroup N₂] [Module K N₂]
    {Q₁ : QuadraticForm K A₁} {Q₂ : QuadraticForm K A₂}
    {H₁ : QuadraticForm K N₁} {H₂ : QuadraticForm K N₂}
    (hReg₁ : Q₁.IsPolarRegular) (hAni₁ : Q₁.Anisotropic)
    (hReg₂ : Q₂.IsPolarRegular) (hAni₂ : Q₂.Anisotropic)
    (hH₁ : H₁.IsNeutral) (hH₂ : H₂.IsNeutral)
    (hEq : (Q₁.prod H₁).Equivalent (Q₂.prod H₂)) :
    Q₁.Equivalent Q₂ := by
  obtain ⟨e⟩ := hEq
  have hRHS_reassoc :
      (((Q₂.prod H₂).prod ((-Q₂).prod (-H₁)))).Equivalent
        ((Q₂.prod (-Q₂)).prod (H₂.prod (-H₁))) :=
    ⟨((QuadraticMap.IsometryEquiv.prodAssoc Q₂ H₂ ((-Q₂).prod (-H₁))).trans
        ((QuadraticMap.IsometryEquiv.refl Q₂).prod
          (QuadraticMap.IsometryEquiv.prodLeftComm H₂ (-Q₂) (-H₁)))).trans
      (QuadraticMap.IsometryEquiv.prodAssoc Q₂ (-Q₂) (H₂.prod (-H₁))).symm⟩
  have hLHS_reassoc :
      ((Q₁.prod (-Q₂)).prod (H₁.prod (-H₁))).Equivalent
        ((Q₁.prod H₁).prod ((-Q₂).prod (-H₁))) :=
    ⟨((QuadraticMap.IsometryEquiv.prodAssoc Q₁ (-Q₂) (H₁.prod (-H₁))).trans
        ((QuadraticMap.IsometryEquiv.refl Q₁).prod
          (QuadraticMap.IsometryEquiv.prodLeftComm (-Q₂) H₁ (-H₁)))).trans
      (QuadraticMap.IsometryEquiv.prodAssoc Q₁ H₁ ((-Q₂).prod (-H₁))).symm⟩
  have hAdd_equiv :
      ((Q₁.prod H₁).prod ((-Q₂).prod (-H₁))).Equivalent
        ((Q₂.prod H₂).prod ((-Q₂).prod (-H₁))) :=
    ⟨e.prod (QuadraticMap.IsometryEquiv.refl ((-Q₂).prod (-H₁)))⟩
  have hLHS_neut : ((Q₁.prod (-Q₂)).prod (H₁.prod (-H₁))).IsNeutral :=
    (hLHS_reassoc.trans (hAdd_equiv.trans hRHS_reassoc)).isNeutral_iff.mpr
      ((isNeutral_prod_neg hReg₂).prod (hH₂.prod hH₁.neg))
  have hCore_neut : (Q₁.prod (-Q₂)).IsNeutral :=
    (isNeutral_prod_iff_of_isNeutral_right (hReg₁.prod hReg₂.neg)
      (isNeutral_prod_neg hH₁.1)).mp hLHS_neut
  exact (isNeutral_prod_neg_iff_equivalent_of_anisotropic hReg₂ hAni₁ hAni₂).mp hCore_neut

end FieldDecomposition

end QuadraticForm
