module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Univariate Theory of Functional Connections on Vector Spaces

This module develops the algebraic and linear-functional core of the univariate Theory of
Functional Connections (TFC) for functions `g : A → V` from an arbitrary domain `A` into a
module or vector space `V` over a scalar ring or field `F`.

In the TFC construction, a linear constraint system `C_i(u) = κ_i` is satisfied by adding to an
arbitrary free function `g : A → V` a finite linear combination of scalar-valued switching
functions `φ_i : A → F` against vector-valued projection residuals `ρ_i(g) = κ_i - C_i(g)`.
Crucially, multiplicative inversion in `F` is used solely to invert the scalar support matrix
`S_{i j} = C_{F, i}(s_j)`; once an inverse matrix `α` with `S * α = 1` is available,
`FunctionalConnections.univariateWith` operates over any commutative ring `F` and `F`-module `V`.

## Main declarations

- Projection residuals: `FunctionalConnections.projection`,
  `FunctionalConnections.projection_def`, `FunctionalConnections.projection_apply`,
  `FunctionalConnections.projection_eq_zero_of_apply_eq`.
- Support matrix and switching functions: `FunctionalConnections.supportMatrix`,
  `FunctionalConnections.supportMatrix_def`, `FunctionalConnections.supportMatrix_apply`,
  `FunctionalConnections.switchingFun`, `FunctionalConnections.switchingFun_def`,
  `FunctionalConnections.switchingFun_apply`, `FunctionalConnections.apply_switchingFun`,
  `FunctionalConnections.apply_switchingFun_inv`.
- Constrained expressions: `FunctionalConnections.constrainedExpr`,
  `FunctionalConnections.constrainedExpr_def`, `FunctionalConnections.constrainedExpr_apply`,
  `FunctionalConnections.constrainedExpr_zero_right`,
  `FunctionalConnections.map_constrainedExpr`.
- Ring-level univariate TFC operator: `FunctionalConnections.univariateWith`,
  `FunctionalConnections.univariateWith_def`, `FunctionalConnections.univariateWith_apply`,
  `FunctionalConnections.apply_univariateWith`, `FunctionalConnections.univariateWith_eq_self`,
  `FunctionalConnections.univariateWith_idempotent`,
  `FunctionalConnections.range_univariateWith_eq`, `FunctionalConnections.map_univariateWith`.
- Field-level univariate TFC operator: `FunctionalConnections.univariate`,
  `FunctionalConnections.univariate_def`, `FunctionalConnections.univariate_apply`,
  `FunctionalConnections.apply_univariate`, `FunctionalConnections.univariate_eq_self`,
  `FunctionalConnections.univariate_idempotent`, `FunctionalConnections.range_univariate_eq`,
  `FunctionalConnections.map_univariate`.

## References

* Carl Leake, *The Theory of Functional Connections on Vector Spaces*, arXiv:2302.10223 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace FunctionalConnections

section Projection

variable {ι A F V : Type*} [Semiring F] [AddCommGroup V] [Module F V]

/-- The projection functional `ρ_i(g) = κ_i - C_i(g)` measuring the residual of a free function
`g : A → V` against linear constraint operators `C : ι → (A → V) →ₗ[F] V` and target values
`κ : ι → V`. -/
def projection (C : ι → (A → V) →ₗ[F] V) (κ : ι → V) (g : A → V) (i : ι) : V :=
  κ i - C i g

/-- Definitional unfolding of `FunctionalConnections.projection` as a function of the constraint
index. -/
theorem projection_def (C : ι → (A → V) →ₗ[F] V) (κ : ι → V) (g : A → V) :
    projection C κ g = fun i ↦ κ i - C i g :=
  rfl

/-- Pointwise evaluation of `FunctionalConnections.projection`. -/
@[simp, grind =]
theorem projection_apply (C : ι → (A → V) →ₗ[F] V) (κ : ι → V) (g : A → V) (i : ι) :
    projection C κ g i = κ i - C i g :=
  rfl

/-- If `g` satisfies the `i`-th constraint `C i g = κ i`, then `projection C κ g i = 0`. -/
theorem projection_eq_zero_of_apply_eq {C : ι → (A → V) →ₗ[F] V} {κ : ι → V} {g : A → V}
    {i : ι} (h : C i g = κ i) : projection C κ g i = 0 := by
  rw [projection_apply, h, sub_self]

end Projection

section SupportMatrix

variable {ι A F : Type*} [Semiring F]

/-- The scalar support matrix `S_{i j} = C_{F, i}(s_j)` obtained by applying each scalar
constraint functional `C_F i : (A → F) →ₗ[F] F` to each support function `s j : A → F`. -/
def supportMatrix (C_F : ι → (A → F) →ₗ[F] F) (s : ι → A → F) : Matrix ι ι F :=
  Matrix.of fun i j ↦ C_F i (s j)

/-- Definitional unfolding of `FunctionalConnections.supportMatrix`. -/
theorem supportMatrix_def (C_F : ι → (A → F) →ₗ[F] F) (s : ι → A → F) :
    supportMatrix C_F s = Matrix.of fun i j ↦ C_F i (s j) :=
  rfl

/-- Entrywise evaluation of `FunctionalConnections.supportMatrix`. -/
@[simp, grind =]
theorem supportMatrix_apply (C_F : ι → (A → F) →ₗ[F] F) (s : ι → A → F) (i j : ι) :
    supportMatrix C_F s i j = C_F i (s j) :=
  rfl

end SupportMatrix

section SwitchingFun

section Semiring

variable {ι A F : Type*} [Fintype ι] [Semiring F]

/-- The `i`-th switching function `φ_i(x) = ∑ j, s_j(x) * α_{j i}` formed from scalar support
functions `s : ι → A → F` and coefficient matrix `α : Matrix ι ι F`. -/
def switchingFun (s : ι → A → F) (α : Matrix ι ι F) (i : ι) (x : A) : F :=
  ∑ j : ι, s j x * α j i

/-- Definitional unfolding of `FunctionalConnections.switchingFun`. -/
theorem switchingFun_def (s : ι → A → F) (α : Matrix ι ι F) (i : ι) :
    switchingFun s α i = fun x ↦ ∑ j : ι, s j x * α j i :=
  rfl

/-- Pointwise evaluation of `FunctionalConnections.switchingFun`. -/
@[simp, grind =]
theorem switchingFun_apply (s : ι → A → F) (α : Matrix ι ι F) (i : ι) (x : A) :
    switchingFun s α i x = ∑ j : ι, s j x * α j i :=
  rfl

end Semiring

section CommRing

variable {ι A F : Type*} [Fintype ι] [DecidableEq ι] [CommRing F]

/-- **Kronecker delta property of switching functions**: if `supportMatrix C_F s * α = 1`, then
`C_F l (switchingFun s α i) = if l = i then 1 else 0`. -/
theorem apply_switchingFun {C_F : ι → (A → F) →ₗ[F] F} {s : ι → A → F} {α : Matrix ι ι F}
    (hα : supportMatrix C_F s * α = 1) (l i : ι) :
    C_F l (switchingFun s α i) = if l = i then 1 else 0 := by
  have hfun : switchingFun s α i = ∑ j : ι, α j i • s j := by
    ext x
    simp [switchingFun_apply, Finset.sum_apply, mul_comm]
  rw [hfun, map_sum]
  calc ∑ j : ι, C_F l (α j i • s j)
      = ∑ j : ι, C_F l (s j) * α j i := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_smul, smul_eq_mul, mul_comm]
    _ = (supportMatrix C_F s * α) l i := by
          rw [Matrix.mul_apply]
          simp [supportMatrix_apply]
    _ = (1 : Matrix ι ι F) l i := by rw [hα]
    _ = if l = i then 1 else 0 := Matrix.one_apply

end CommRing

section Field

variable {ι A F : Type*} [Fintype ι] [DecidableEq ι] [Field F]

/-- Over a field `F`, if `(supportMatrix C_F s).det ≠ 0`, then the switching functions defined
using `(supportMatrix C_F s)⁻¹` satisfy the Kronecker delta property
`C_F l (switchingFun s (supportMatrix C_F s)⁻¹ i) = if l = i then 1 else 0`. -/
theorem apply_switchingFun_inv {C_F : ι → (A → F) →ₗ[F] F} {s : ι → A → F}
    (hdet : (supportMatrix C_F s).det ≠ 0) (l i : ι) :
    C_F l (switchingFun s (supportMatrix C_F s)⁻¹ i) = if l = i then 1 else 0 :=
  apply_switchingFun (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)) l i

end Field

end SwitchingFun

section ConstrainedExpr

section Basic

variable {ι A F V : Type*} [Fintype ι] [Semiring F] [AddCommMonoid V] [Module F V]

/-- The generic constrained expression `u(x) = g(x) + ∑ i, φ_i(x) • ρ_i` built from scalar
switching functions `φ : ι → A → F`, vector residuals `ρ : ι → V`, and a free function
`g : A → V`. -/
def constrainedExpr (φ : ι → A → F) (ρ : ι → V) (g : A → V) (x : A) : V :=
  g x + ∑ i : ι, φ i x • ρ i

/-- Definitional unfolding of `FunctionalConnections.constrainedExpr`. -/
theorem constrainedExpr_def (φ : ι → A → F) (ρ : ι → V) (g : A → V) :
    constrainedExpr φ ρ g = fun x ↦ g x + ∑ i : ι, φ i x • ρ i :=
  rfl

/-- Pointwise evaluation of `FunctionalConnections.constrainedExpr`. -/
@[simp, grind =]
theorem constrainedExpr_apply (φ : ι → A → F) (ρ : ι → V) (g : A → V) (x : A) :
    constrainedExpr φ ρ g x = g x + ∑ i : ι, φ i x • ρ i :=
  rfl

/-- When the residual vector family `ρ` is `0`, `FunctionalConnections.constrainedExpr` reduces
to the free function `g`. -/
@[simp, grind =]
theorem constrainedExpr_zero_right (φ : ι → A → F) (g : A → V) :
    constrainedExpr φ 0 g = g := by
  ext x
  simp [constrainedExpr_apply]

end Basic

section Map

variable {ι A F V W : Type*} [Fintype ι] [Semiring F]
variable [AddCommMonoid V] [Module F V] [AddCommMonoid W] [Module F W]

/-- An `F`-linear map `L : V →ₗ[F] W` commutes pointwise with
`FunctionalConnections.constrainedExpr` by mapping both the residual family and the free
function. -/
theorem map_constrainedExpr (L : V →ₗ[F] W) (φ : ι → A → F) (ρ : ι → V) (g : A → V) (x : A) :
    L (constrainedExpr φ ρ g x) = constrainedExpr φ (L ∘ ρ) (L ∘ g) x := by
  simp [constrainedExpr_apply, map_add, map_sum, map_smul]

end Map

end ConstrainedExpr

section UnivariateWith

section CommRing

variable {ι A F V : Type*} [Fintype ι] [CommRing F] [AddCommGroup V] [Module F V]

/-- The univariate TFC constrained expression over a commutative ring `F` and `F`-module `V`
using an explicit right inverse `α : Matrix ι ι F` of the scalar support matrix. -/
def univariateWith (C : ι → (A → V) →ₗ[F] V) (κ : ι → V) (s : ι → A → F)
    (α : Matrix ι ι F) (g : A → V) (x : A) : V :=
  constrainedExpr (switchingFun s α) (projection C κ g) g x

/-- Definitional unfolding of `FunctionalConnections.univariateWith`. -/
theorem univariateWith_def (C : ι → (A → V) →ₗ[F] V) (κ : ι → V) (s : ι → A → F)
    (α : Matrix ι ι F) (g : A → V) :
    univariateWith C κ s α g = constrainedExpr (switchingFun s α) (projection C κ g) g :=
  rfl

/-- Pointwise evaluation of `FunctionalConnections.univariateWith`. -/
@[simp, grind =]
theorem univariateWith_apply (C : ι → (A → V) →ₗ[F] V) (κ : ι → V) (s : ι → A → F)
    (α : Matrix ι ι F) (g : A → V) (x : A) :
    univariateWith C κ s α g x = g x + ∑ i : ι, switchingFun s α i x • projection C κ g i :=
  rfl

/-- If the free function `g` already satisfies every constraint `C i g = κ i`, then
`FunctionalConnections.univariateWith` returns `g` unchanged. -/
theorem univariateWith_eq_self {C : ι → (A → V) →ₗ[F] V} {κ : ι → V} {s : ι → A → F}
    {α : Matrix ι ι F} {g : A → V} (hg : ∀ i, C i g = κ i) :
    univariateWith C κ s α g = g := by
  have hproj : projection C κ g = 0 := funext fun i ↦ projection_eq_zero_of_apply_eq (hg i)
  rw [univariateWith_def, hproj, constrainedExpr_zero_right]

end CommRing

section Decidable

variable {ι A F V : Type*} [Fintype ι] [DecidableEq ι] [CommRing F] [AddCommGroup V] [Module F V]

/-- **Constraint satisfaction for `FunctionalConnections.univariateWith`**: if `C` acts
compatibly on scalar multiples `f x • v` via `C_F` and `supportMatrix C_F s * α = 1`, then
`C l (univariateWith C κ s α g) = κ l` for every free function `g : A → V`. -/
theorem apply_univariateWith {C : ι → (A → V) →ₗ[F] V} {C_F : ι → (A → F) →ₗ[F] F} {κ : ι → V}
    {s : ι → A → F} {α : Matrix ι ι F}
    (hcompat : ∀ i (f : A → F) (v : V), C i (fun x ↦ f x • v) = C_F i f • v)
    (hα : supportMatrix C_F s * α = 1) (g : A → V) (l : ι) :
    C l (univariateWith C κ s α g) = κ l := by
  have hfun : univariateWith C κ s α g =
      g + ∑ i : ι, fun x ↦ switchingFun s α i x • projection C κ g i := by
    ext x
    simp [univariateWith_apply, Finset.sum_apply]
  rw [hfun, map_add, map_sum]
  calc C l g + ∑ i : ι, C l (fun x ↦ switchingFun s α i x • projection C κ g i)
      = C l g + ∑ i : ι, C_F l (switchingFun s α i) • projection C κ g i := by
          congr 1
          exact Finset.sum_congr rfl fun i _ ↦ hcompat l (switchingFun s α i) (projection C κ g i)
    _ = C l g + ∑ i : ι, (if l = i then (1 : F) else 0) • projection C κ g i := by
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [apply_switchingFun hα l i]
    _ = C l g + projection C κ g l := by
          congr 1
          simp [ite_smul]
    _ = κ l := by
          rw [projection_apply, add_sub_cancel]

/-- **Idempotence of `FunctionalConnections.univariateWith`**: under compatibility `hcompat` and
`supportMatrix C_F s * α = 1`, re-applying `univariateWith C κ s α` leaves its output
invariant. -/
theorem univariateWith_idempotent {C : ι → (A → V) →ₗ[F] V} {C_F : ι → (A → F) →ₗ[F] F}
    {κ : ι → V} {s : ι → A → F} {α : Matrix ι ι F}
    (hcompat : ∀ i (f : A → F) (v : V), C i (fun x ↦ f x • v) = C_F i f • v)
    (hα : supportMatrix C_F s * α = 1) (g : A → V) :
    univariateWith C κ s α (univariateWith C κ s α g) = univariateWith C κ s α g :=
  univariateWith_eq_self (apply_univariateWith hcompat hα g)

/-- **Surjectivity onto the constrained subspace**: under compatibility `hcompat` and
`supportMatrix C_F s * α = 1`, the range of `univariateWith C κ s α` equals the set of all
functions `u : A → V` satisfying `∀ i, C i u = κ i`. -/
theorem range_univariateWith_eq {C : ι → (A → V) →ₗ[F] V} {C_F : ι → (A → F) →ₗ[F] F}
    {κ : ι → V} {s : ι → A → F} {α : Matrix ι ι F}
    (hcompat : ∀ i (f : A → F) (v : V), C i (fun x ↦ f x • v) = C_F i f • v)
    (hα : supportMatrix C_F s * α = 1) :
    Set.range (univariateWith C κ s α) = {u : A → V | ∀ i, C i u = κ i} := by
  ext u
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  exact ⟨by rintro ⟨g, rfl⟩ i; exact apply_univariateWith hcompat hα g i,
    fun hu ↦ ⟨u, univariateWith_eq_self hu⟩⟩

end Decidable

section Map

variable {ι A F V W : Type*} [Fintype ι] [CommRing F]
variable [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

/-- **Naturality under linear maps**: if `L : V →ₗ[F] W` intertwines `C` and `C'`, then `L`
commutes pointwise with `FunctionalConnections.univariateWith`. -/
theorem map_univariateWith (L : V →ₗ[F] W) {C : ι → (A → V) →ₗ[F] V}
    (C' : ι → (A → W) →ₗ[F] W) (hL : ∀ i u, L (C i u) = C' i (L ∘ u))
    (κ : ι → V) (s : ι → A → F) (α : Matrix ι ι F) (g : A → V) (x : A) :
    L (univariateWith C κ s α g x) = univariateWith C' (L ∘ κ) s α (L ∘ g) x := by
  have hproj : L ∘ projection C κ g = projection C' (L ∘ κ) (L ∘ g) := by
    ext i
    simp [projection_apply, map_sub, hL i g]
  rw [univariateWith_def, map_constrainedExpr, hproj, univariateWith_def]

end Map

end UnivariateWith

section Univariate

section Field

variable {ι A F V : Type*} [Fintype ι] [DecidableEq ι] [Field F] [AddCommGroup V] [Module F V]

/-- The univariate TFC constrained expression over a field `F`, defined by inverting the scalar
support matrix `supportMatrix C_F s`. -/
noncomputable def univariate (C : ι → (A → V) →ₗ[F] V) (C_F : ι → (A → F) →ₗ[F] F)
    (κ : ι → V) (s : ι → A → F) (g : A → V) (x : A) : V :=
  univariateWith C κ s (supportMatrix C_F s)⁻¹ g x

/-- Definitional unfolding of `FunctionalConnections.univariate` in terms of
`FunctionalConnections.univariateWith`. -/
theorem univariate_def (C : ι → (A → V) →ₗ[F] V) (C_F : ι → (A → F) →ₗ[F] F) (κ : ι → V)
    (s : ι → A → F) (g : A → V) :
    univariate C C_F κ s g = univariateWith C κ s (supportMatrix C_F s)⁻¹ g :=
  rfl

/-- Pointwise evaluation of `FunctionalConnections.univariate` in terms of
`FunctionalConnections.univariateWith`. -/
theorem univariate_apply (C : ι → (A → V) →ₗ[F] V) (C_F : ι → (A → F) →ₗ[F] F) (κ : ι → V)
    (s : ι → A → F) (g : A → V) (x : A) :
    univariate C C_F κ s g x = univariateWith C κ s (supportMatrix C_F s)⁻¹ g x :=
  rfl

/-- **Constraint satisfaction for `FunctionalConnections.univariate`**: if `C` satisfies the
scalar compatibility condition `hcompat` with respect to `C_F` and `(supportMatrix C_F s).det ≠ 0`,
then `C l (univariate C C_F κ s g) = κ l` for every free function `g : A → V`. -/
theorem apply_univariate {C : ι → (A → V) →ₗ[F] V} {C_F : ι → (A → F) →ₗ[F] F} {κ : ι → V}
    {s : ι → A → F}
    (hcompat : ∀ i (f : A → F) (v : V), C i (fun x ↦ f x • v) = C_F i f • v)
    (hdet : (supportMatrix C_F s).det ≠ 0) (g : A → V) (l : ι) :
    C l (univariate C C_F κ s g) = κ l :=
  apply_univariateWith hcompat (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)) g l

/-- If `g` already satisfies `∀ i, C i g = κ i`, then `FunctionalConnections.univariate` returns
`g` unchanged. -/
theorem univariate_eq_self {C : ι → (A → V) →ₗ[F] V} {C_F : ι → (A → F) →ₗ[F] F} {κ : ι → V}
    {s : ι → A → F} {g : A → V} (hg : ∀ i, C i g = κ i) :
    univariate C C_F κ s g = g :=
  univariateWith_eq_self hg

/-- **Idempotence of `FunctionalConnections.univariate`**: under compatibility `hcompat` and
nonsingularity `hdet`, `univariate C C_F κ s` is idempotent. -/
theorem univariate_idempotent {C : ι → (A → V) →ₗ[F] V} {C_F : ι → (A → F) →ₗ[F] F} {κ : ι → V}
    {s : ι → A → F}
    (hcompat : ∀ i (f : A → F) (v : V), C i (fun x ↦ f x • v) = C_F i f • v)
    (hdet : (supportMatrix C_F s).det ≠ 0) (g : A → V) :
    univariate C C_F κ s (univariate C C_F κ s g) = univariate C C_F κ s g :=
  univariateWith_idempotent hcompat (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)) g

/-- **Range characterization of `FunctionalConnections.univariate`**: under compatibility `hcompat`
and nonsingularity `hdet`, the image of `univariate C C_F κ s` equals the affine subspace
`{u : A → V | ∀ i, C i u = κ i}`. -/
theorem range_univariate_eq {C : ι → (A → V) →ₗ[F] V} {C_F : ι → (A → F) →ₗ[F] F} {κ : ι → V}
    {s : ι → A → F}
    (hcompat : ∀ i (f : A → F) (v : V), C i (fun x ↦ f x • v) = C_F i f • v)
    (hdet : (supportMatrix C_F s).det ≠ 0) :
    Set.range (univariate C C_F κ s) = {u : A → V | ∀ i, C i u = κ i} :=
  range_univariateWith_eq hcompat (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet))

end Field

section Map

variable {ι A F V W : Type*} [Fintype ι] [DecidableEq ι] [Field F]
variable [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

/-- **Naturality of `FunctionalConnections.univariate` under linear maps**: if `L : V →ₗ[F] W`
intertwines `C` and `C'`, then `L` commutes pointwise with `univariate`. -/
theorem map_univariate (L : V →ₗ[F] W) {C : ι → (A → V) →ₗ[F] V}
    (C' : ι → (A → W) →ₗ[F] W) (hL : ∀ i u, L (C i u) = C' i (L ∘ u))
    (C_F : ι → (A → F) →ₗ[F] F) (κ : ι → V) (s : ι → A → F) (g : A → V) (x : A) :
    L (univariate C C_F κ s g x) = univariate C' C_F (L ∘ κ) s (L ∘ g) x :=
  map_univariateWith L C' hL κ s (supportMatrix C_F s)⁻¹ g x

end Map

end Univariate

end FunctionalConnections

end
