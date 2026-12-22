module

public import PaperLib.NumericalAnalysis.Approximation.FunctionalConnections.Basic

/-!
# Two-Coordinate Theory of Functional Connections on Product Domains

This module develops the two-coordinate Theory of Functional Connections (TFC) on arbitrary
product domains `A₁ × A₂` over a commutative ring or field `F` and an `F`-module or vector
space `V`.

Given univariate constraint operators `C₁ : ι₁ → (A₁ → V) →ₗ[F] V` and
`C₂ : ι₂ → (A₂ → V) →ₗ[F] V` with target slice functions `κ₁ : ι₁ → A₂ → V` and
`κ₂ : ι₂ → A₁ → V`, the induced slice operators `FunctionalConnections.sliceOne` and
`FunctionalConnections.sliceTwo` evaluate `C₁` along the first coordinate and `C₂` along the
second coordinate. Composing the partial constrained expressions
`FunctionalConnections.twoCoordLeftWith` and `FunctionalConnections.twoCoordRightWith` produces
`FunctionalConnections.twoCoordWith` (and field-level `FunctionalConnections.twoCoord`), which
admits an explicit tensor-sum expansion, commutes in composition order under Fubini commutation and
boundary compatibility, and simultaneously satisfies all constraints in both coordinates.

## Main declarations

- Two-coordinate slice operators: `FunctionalConnections.sliceOne`,
  `FunctionalConnections.sliceOne_def`, `FunctionalConnections.sliceOne_apply`,
  `FunctionalConnections.sliceTwo`, `FunctionalConnections.sliceTwo_def`,
  `FunctionalConnections.sliceTwo_apply`.
- Ring-level two-coordinate TFC operators: `FunctionalConnections.twoCoordLeftWith`,
  `FunctionalConnections.twoCoordLeftWith_def`, `FunctionalConnections.twoCoordLeftWith_apply`,
  `FunctionalConnections.twoCoordRightWith`, `FunctionalConnections.twoCoordRightWith_def`,
  `FunctionalConnections.twoCoordRightWith_apply`, `FunctionalConnections.twoCoordWith`,
  `FunctionalConnections.twoCoordWith_def`, `FunctionalConnections.twoCoordWith_apply`,
  `FunctionalConnections.twoCoordWith_eq_expanded`, `FunctionalConnections.twoCoordWith_comm`,
  `FunctionalConnections.twoCoordWith_eq_self`, `FunctionalConnections.apply_twoCoordLeftWith`,
  `FunctionalConnections.apply_twoCoordRightWith`, `FunctionalConnections.apply_twoCoordWith_left`,
  `FunctionalConnections.apply_twoCoordWith_right`, `FunctionalConnections.twoCoordWith_idempotent`,
  `FunctionalConnections.range_twoCoordWith_eq`.
- Field-level two-coordinate TFC operators: `FunctionalConnections.twoCoordLeft`,
  `FunctionalConnections.twoCoordLeft_def`, `FunctionalConnections.twoCoordLeft_apply`,
  `FunctionalConnections.twoCoordRight`, `FunctionalConnections.twoCoordRight_def`,
  `FunctionalConnections.twoCoordRight_apply`, `FunctionalConnections.twoCoord`,
  `FunctionalConnections.twoCoord_def`, `FunctionalConnections.twoCoord_apply`,
  `FunctionalConnections.apply_twoCoord_left`, `FunctionalConnections.apply_twoCoord_right`,
  `FunctionalConnections.twoCoord_eq_self`, `FunctionalConnections.twoCoord_idempotent`,
  `FunctionalConnections.range_twoCoord_eq`.

## References

* Carl Leake, *The Theory of Functional Connections on Vector Spaces*, arXiv:2302.10223 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace FunctionalConnections

section TwoCoord

section Slice

variable {A₁ A₂ F V : Type*} [Semiring F] [AddCommMonoid V] [Module F V]

/-- First-coordinate slice operator `(A₁ × A₂ → V) →ₗ[F] (A₂ → V)` mapping `u` to
`fun y ↦ C₁ (fun x ↦ u (x, y))`. -/
def sliceOne (C₁ : (A₁ → V) →ₗ[F] V) : (A₁ × A₂ → V) →ₗ[F] (A₂ → V) where
  toFun u y := C₁ (fun x ↦ u (x, y))
  map_add' u₁ u₂ := by ext y; exact map_add C₁ (fun x ↦ u₁ (x, y)) (fun x ↦ u₂ (x, y))
  map_smul' c u := by ext y; exact map_smul C₁ c (fun x ↦ u (x, y))

/-- Definitional unfolding of `FunctionalConnections.sliceOne` as a function. -/
theorem sliceOne_def (C₁ : (A₁ → V) →ₗ[F] V) :
    (sliceOne C₁ : (A₁ × A₂ → V) → A₂ → V) = fun u y ↦ C₁ (fun x ↦ u (x, y)) :=
  rfl

/-- Pointwise evaluation of `FunctionalConnections.sliceOne`. -/
@[simp, grind =]
theorem sliceOne_apply (C₁ : (A₁ → V) →ₗ[F] V) (u : A₁ × A₂ → V) (y : A₂) :
    sliceOne C₁ u y = C₁ (fun x ↦ u (x, y)) :=
  rfl

/-- Second-coordinate slice operator `(A₁ × A₂ → V) →ₗ[F] (A₁ → V)` mapping `u` to
`fun x ↦ C₂ (fun y ↦ u (x, y))`. -/
def sliceTwo (C₂ : (A₂ → V) →ₗ[F] V) : (A₁ × A₂ → V) →ₗ[F] (A₁ → V) where
  toFun u x := C₂ (fun y ↦ u (x, y))
  map_add' u₁ u₂ := by ext x; exact map_add C₂ (fun y ↦ u₁ (x, y)) (fun y ↦ u₂ (x, y))
  map_smul' c u := by ext x; exact map_smul C₂ c (fun y ↦ u (x, y))

/-- Definitional unfolding of `FunctionalConnections.sliceTwo` as a function. -/
theorem sliceTwo_def (C₂ : (A₂ → V) →ₗ[F] V) :
    (sliceTwo C₂ : (A₁ × A₂ → V) → A₁ → V) = fun u x ↦ C₂ (fun y ↦ u (x, y)) :=
  rfl

/-- Pointwise evaluation of `FunctionalConnections.sliceTwo`. -/
@[simp, grind =]
theorem sliceTwo_apply (C₂ : (A₂ → V) →ₗ[F] V) (u : A₁ × A₂ → V) (x : A₁) :
    sliceTwo C₂ u x = C₂ (fun y ↦ u (x, y)) :=
  rfl

end Slice

section CommRing

variable {ι₁ ι₂ A₁ A₂ F V : Type*} [CommRing F] [AddCommGroup V] [Module F V]

/-- First-coordinate partial constrained expression `${}^{(1)}u(x, y, g)` on `A₁ × A₂` over a
commutative ring `F`. -/
def twoCoordLeftWith [Fintype ι₁] (C₁ : ι₁ → (A₁ → V) →ₗ[F] V) (κ₁ : ι₁ → A₂ → V)
    (s₁ : ι₁ → A₁ → F) (α₁ : Matrix ι₁ ι₁ F) (g : A₁ × A₂ → V) (p : A₁ × A₂) : V :=
  univariateWith C₁ (fun i ↦ κ₁ i p.2) s₁ α₁ (fun x ↦ g (x, p.2)) p.1

/-- Definitional unfolding of `FunctionalConnections.twoCoordLeftWith`. -/
theorem twoCoordLeftWith_def [Fintype ι₁] (C₁ : ι₁ → (A₁ → V) →ₗ[F] V) (κ₁ : ι₁ → A₂ → V)
    (s₁ : ι₁ → A₁ → F) (α₁ : Matrix ι₁ ι₁ F) (g : A₁ × A₂ → V) :
    twoCoordLeftWith C₁ κ₁ s₁ α₁ g =
      fun p ↦ univariateWith C₁ (fun i ↦ κ₁ i p.2) s₁ α₁ (fun x ↦ g (x, p.2)) p.1 :=
  rfl

/-- Pointwise evaluation of `FunctionalConnections.twoCoordLeftWith`. -/
@[simp, grind =]
theorem twoCoordLeftWith_apply [Fintype ι₁] (C₁ : ι₁ → (A₁ → V) →ₗ[F] V) (κ₁ : ι₁ → A₂ → V)
    (s₁ : ι₁ → A₁ → F) (α₁ : Matrix ι₁ ι₁ F) (g : A₁ × A₂ → V) (p : A₁ × A₂) :
    twoCoordLeftWith C₁ κ₁ s₁ α₁ g p =
      univariateWith C₁ (fun i ↦ κ₁ i p.2) s₁ α₁ (fun x ↦ g (x, p.2)) p.1 :=
  rfl

/-- Second-coordinate partial constrained expression `${}^{(2)}u(x, y, h)` on `A₁ × A₂` over a
commutative ring `F`. -/
def twoCoordRightWith [Fintype ι₂] (C₂ : ι₂ → (A₂ → V) →ₗ[F] V) (κ₂ : ι₂ → A₁ → V)
    (s₂ : ι₂ → A₂ → F) (α₂ : Matrix ι₂ ι₂ F) (h : A₁ × A₂ → V) (p : A₁ × A₂) : V :=
  univariateWith C₂ (fun j ↦ κ₂ j p.1) s₂ α₂ (fun y ↦ h (p.1, y)) p.2

/-- Definitional unfolding of `FunctionalConnections.twoCoordRightWith`. -/
theorem twoCoordRightWith_def [Fintype ι₂] (C₂ : ι₂ → (A₂ → V) →ₗ[F] V) (κ₂ : ι₂ → A₁ → V)
    (s₂ : ι₂ → A₂ → F) (α₂ : Matrix ι₂ ι₂ F) (h : A₁ × A₂ → V) :
    twoCoordRightWith C₂ κ₂ s₂ α₂ h =
      fun p ↦ univariateWith C₂ (fun j ↦ κ₂ j p.1) s₂ α₂ (fun y ↦ h (p.1, y)) p.2 :=
  rfl

/-- Pointwise evaluation of `FunctionalConnections.twoCoordRightWith`. -/
@[simp, grind =]
theorem twoCoordRightWith_apply [Fintype ι₂] (C₂ : ι₂ → (A₂ → V) →ₗ[F] V) (κ₂ : ι₂ → A₁ → V)
    (s₂ : ι₂ → A₂ → F) (α₂ : Matrix ι₂ ι₂ F) (h : A₁ × A₂ → V) (p : A₁ × A₂) :
    twoCoordRightWith C₂ κ₂ s₂ α₂ h p =
      univariateWith C₂ (fun j ↦ κ₂ j p.1) s₂ α₂ (fun y ↦ h (p.1, y)) p.2 :=
  rfl

/-- Recursive two-coordinate TFC operator `${}^{(2)}u(x, y, {}^{(1)}u(\cdot, \cdot, g))` on
`A₁ × A₂` over a commutative ring `F`. -/
def twoCoordWith [Fintype ι₁] [Fintype ι₂] (C₁ : ι₁ → (A₁ → V) →ₗ[F] V) (κ₁ : ι₁ → A₂ → V)
    (s₁ : ι₁ → A₁ → F) (α₁ : Matrix ι₁ ι₁ F) (C₂ : ι₂ → (A₂ → V) →ₗ[F] V) (κ₂ : ι₂ → A₁ → V)
    (s₂ : ι₂ → A₂ → F) (α₂ : Matrix ι₂ ι₂ F) (g : A₁ × A₂ → V) : A₁ × A₂ → V :=
  twoCoordRightWith C₂ κ₂ s₂ α₂ (twoCoordLeftWith C₁ κ₁ s₁ α₁ g)

/-- Definitional unfolding of `FunctionalConnections.twoCoordWith`. -/
theorem twoCoordWith_def [Fintype ι₁] [Fintype ι₂]
    (C₁ : ι₁ → (A₁ → V) →ₗ[F] V) (κ₁ : ι₁ → A₂ → V) (s₁ : ι₁ → A₁ → F) (α₁ : Matrix ι₁ ι₁ F)
    (C₂ : ι₂ → (A₂ → V) →ₗ[F] V) (κ₂ : ι₂ → A₁ → V) (s₂ : ι₂ → A₂ → F) (α₂ : Matrix ι₂ ι₂ F)
    (g : A₁ × A₂ → V) :
    twoCoordWith C₁ κ₁ s₁ α₁ C₂ κ₂ s₂ α₂ g =
      twoCoordRightWith C₂ κ₂ s₂ α₂ (twoCoordLeftWith C₁ κ₁ s₁ α₁ g) :=
  rfl

/-- Pointwise evaluation of `FunctionalConnections.twoCoordWith`. -/
@[simp, grind =]
theorem twoCoordWith_apply [Fintype ι₁] [Fintype ι₂]
    (C₁ : ι₁ → (A₁ → V) →ₗ[F] V) (κ₁ : ι₁ → A₂ → V) (s₁ : ι₁ → A₁ → F) (α₁ : Matrix ι₁ ι₁ F)
    (C₂ : ι₂ → (A₂ → V) →ₗ[F] V) (κ₂ : ι₂ → A₁ → V) (s₂ : ι₂ → A₂ → F) (α₂ : Matrix ι₂ ι₂ F)
    (g : A₁ × A₂ → V) (p : A₁ × A₂) :
    twoCoordWith C₁ κ₁ s₁ α₁ C₂ κ₂ s₂ α₂ g p =
      twoCoordRightWith C₂ κ₂ s₂ α₂ (twoCoordLeftWith C₁ κ₁ s₁ α₁ g) p :=
  rfl

/-- **Explicit tensor-sum expansion of `FunctionalConnections.twoCoordWith`**: expands
`${}^{(2)}u(x, y, {}^{(1)}u(\cdot, \cdot, g))` into `g(x, y)` plus the two univariate defect sums
minus the mixed cross-term double sum. -/
theorem twoCoordWith_eq_expanded [Fintype ι₁] [Fintype ι₂]
    (C₁ : ι₁ → (A₁ → V) →ₗ[F] V) (κ₁ : ι₁ → A₂ → V) (s₁ : ι₁ → A₁ → F) (α₁ : Matrix ι₁ ι₁ F)
    (C₂ : ι₂ → (A₂ → V) →ₗ[F] V) (κ₂ : ι₂ → A₁ → V) (s₂ : ι₂ → A₂ → F) (α₂ : Matrix ι₂ ι₂ F)
    (g : A₁ × A₂ → V) (x : A₁) (y : A₂) :
    twoCoordWith C₁ κ₁ s₁ α₁ C₂ κ₂ s₂ α₂ g (x, y) =
      g (x, y) +
        (∑ i : ι₁, switchingFun s₁ α₁ i x • (κ₁ i y - C₁ i (fun s ↦ g (s, y)))) +
        (∑ j : ι₂, switchingFun s₂ α₂ j y • (κ₂ j x - C₂ j (fun t ↦ g (x, t)))) -
        ∑ i : ι₁, ∑ j : ι₂, (switchingFun s₁ α₁ i x * switchingFun s₂ α₂ j y) •
          (C₂ j (κ₁ i) - C₂ j (fun t ↦ C₁ i (fun s ↦ g (s, t)))) := by
  rw [twoCoordWith_apply, twoCoordRightWith_apply]
  dsimp only
  rw [univariateWith_apply, twoCoordLeftWith_apply]
  dsimp only
  rw [univariateWith_apply]
  have hfun : ∀ j : ι₂,
      C₂ j (fun t ↦ twoCoordLeftWith C₁ κ₁ s₁ α₁ g (x, t)) =
        C₂ j (fun t ↦ g (x, t)) +
          ∑ i : ι₁, switchingFun s₁ α₁ i x •
            (C₂ j (κ₁ i) - C₂ j (fun t ↦ C₁ i (fun s ↦ g (s, t)))) := by
    intro j
    have hslice : (fun t ↦ twoCoordLeftWith C₁ κ₁ s₁ α₁ g (x, t)) =
        (fun t ↦ g (x, t)) +
          ∑ i : ι₁, switchingFun s₁ α₁ i x • (κ₁ i - fun t ↦ C₁ i (fun s ↦ g (s, t))) := by
      ext t
      simp only [twoCoordLeftWith_apply, univariateWith_apply, projection_apply, Pi.add_apply,
        Finset.sum_apply, Pi.smul_apply, Pi.sub_apply]
    rw [hslice, map_add, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, map_sub]
  have hsum : ∑ j : ι₂, switchingFun s₂ α₂ j y •
        projection C₂ (fun j ↦ κ₂ j x) (fun t ↦ twoCoordLeftWith C₁ κ₁ s₁ α₁ g (x, t)) j =
      (∑ j : ι₂, switchingFun s₂ α₂ j y • (κ₂ j x - C₂ j (fun t ↦ g (x, t)))) -
        ∑ i : ι₁, ∑ j : ι₂, (switchingFun s₁ α₁ i x * switchingFun s₂ α₂ j y) •
          (C₂ j (κ₁ i) - C₂ j (fun t ↦ C₁ i (fun s ↦ g (s, t)))) := by
    have hterm : ∀ j : ι₂,
        switchingFun s₂ α₂ j y •
            projection C₂ (fun j ↦ κ₂ j x) (fun t ↦ twoCoordLeftWith C₁ κ₁ s₁ α₁ g (x, t)) j =
          switchingFun s₂ α₂ j y • (κ₂ j x - C₂ j (fun t ↦ g (x, t))) -
            ∑ i : ι₁, (switchingFun s₁ α₁ i x * switchingFun s₂ α₂ j y) •
              (C₂ j (κ₁ i) - C₂ j (fun t ↦ C₁ i (fun s ↦ g (s, t)))) := by
      intro j
      rw [projection_apply, hfun j, sub_add_eq_sub_sub, smul_sub, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul, mul_comm]
    simp_rw [hterm, Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
  simp only [projection_apply] at hsum ⊢
  rw [hsum, add_sub_assoc]

/-- **Order-independence of two-coordinate TFC composition**: under Fubini commutation on `g` and
boundary compatibility, composing `twoCoordRightWith` after `twoCoordLeftWith` agrees with
composing `twoCoordLeftWith` after `twoCoordRightWith`. -/
theorem twoCoordWith_comm [Fintype ι₁] [Fintype ι₂]
    {C₁ : ι₁ → (A₁ → V) →ₗ[F] V} {κ₁ : ι₁ → A₂ → V} {s₁ : ι₁ → A₁ → F} {α₁ : Matrix ι₁ ι₁ F}
    {C₂ : ι₂ → (A₂ → V) →ₗ[F] V} {κ₂ : ι₂ → A₁ → V} {s₂ : ι₂ → A₂ → F} {α₂ : Matrix ι₂ ι₂ F}
    {g : A₁ × A₂ → V}
    (hcomm : ∀ i j, C₂ j (fun y ↦ C₁ i (fun x ↦ g (x, y))) =
      C₁ i (fun x ↦ C₂ j (fun y ↦ g (x, y))))
    (hbdry : ∀ i j, C₂ j (κ₁ i) = C₁ i (κ₂ j)) :
    twoCoordRightWith C₂ κ₂ s₂ α₂ (twoCoordLeftWith C₁ κ₁ s₁ α₁ g) =
      twoCoordLeftWith C₁ κ₁ s₁ α₁ (twoCoordRightWith C₂ κ₂ s₂ α₂ g) := by
  ext ⟨x, y⟩
  have hlhs := twoCoordWith_eq_expanded C₁ κ₁ s₁ α₁ C₂ κ₂ s₂ α₂ g x y
  rw [twoCoordWith_apply] at hlhs
  have hrhs :=
    twoCoordWith_eq_expanded C₂ κ₂ s₂ α₂ C₁ κ₁ s₁ α₁ (fun q : A₂ × A₁ ↦ g (q.2, q.1)) y x
  have hswap : twoCoordWith C₂ κ₂ s₂ α₂ C₁ κ₁ s₁ α₁ (fun q : A₂ × A₁ ↦ g (q.2, q.1)) (y, x) =
      twoCoordLeftWith C₁ κ₁ s₁ α₁ (twoCoordRightWith C₂ κ₂ s₂ α₂ g) (x, y) := rfl
  rw [hswap] at hrhs
  dsimp only at hrhs
  rw [hlhs, hrhs]
  have hdouble :
      ∑ i : ι₁, ∑ j : ι₂, (switchingFun s₁ α₁ i x * switchingFun s₂ α₂ j y) •
          (C₂ j (κ₁ i) - C₂ j (fun t ↦ C₁ i (fun s ↦ g (s, t)))) =
        ∑ j : ι₂, ∑ i : ι₁, (switchingFun s₂ α₂ j y * switchingFun s₁ α₁ i x) •
          (C₁ i (κ₂ j) - C₁ i (fun s ↦ C₂ j (fun t ↦ g (s, t)))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm, hbdry i j, hcomm i j]
  rw [hdouble]
  abel

/-- If `g` already satisfies all coordinate-1 and coordinate-2 constraints, then
`FunctionalConnections.twoCoordWith` returns `g` unchanged. -/
theorem twoCoordWith_eq_self [Fintype ι₁] [Fintype ι₂]
    {C₁ : ι₁ → (A₁ → V) →ₗ[F] V} {κ₁ : ι₁ → A₂ → V} {s₁ : ι₁ → A₁ → F} {α₁ : Matrix ι₁ ι₁ F}
    {C₂ : ι₂ → (A₂ → V) →ₗ[F] V} {κ₂ : ι₂ → A₁ → V} {s₂ : ι₂ → A₂ → F} {α₂ : Matrix ι₂ ι₂ F}
    {g : A₁ × A₂ → V}
    (hg₁ : ∀ i, sliceOne (C₁ i) g = κ₁ i) (hg₂ : ∀ j, sliceTwo (C₂ j) g = κ₂ j) :
    twoCoordWith C₁ κ₁ s₁ α₁ C₂ κ₂ s₂ α₂ g = g := by
  have hleft : twoCoordLeftWith C₁ κ₁ s₁ α₁ g = g := by
    ext ⟨x, y⟩
    rw [twoCoordLeftWith_apply]
    exact congrFun (univariateWith_eq_self fun i ↦ congrFun (hg₁ i) y) x
  rw [twoCoordWith_def, hleft]
  ext ⟨x, y⟩
  rw [twoCoordRightWith_apply]
  exact congrFun (univariateWith_eq_self fun j ↦ congrFun (hg₂ j) x) y

end CommRing

section Decidable

variable {ι₁ ι₂ A₁ A₂ F V : Type*} [CommRing F] [AddCommGroup V] [Module F V]
variable {C₁ : ι₁ → (A₁ → V) →ₗ[F] V} {C_F₁ : ι₁ → (A₁ → F) →ₗ[F] F}
variable {κ₁ : ι₁ → A₂ → V} {s₁ : ι₁ → A₁ → F} {α₁ : Matrix ι₁ ι₁ F}
variable {C₂ : ι₂ → (A₂ → V) →ₗ[F] V} {C_F₂ : ι₂ → (A₂ → F) →ₗ[F] F}
variable {κ₂ : ι₂ → A₁ → V} {s₂ : ι₂ → A₂ → F} {α₂ : Matrix ι₂ ι₂ F}

/-- **First-coordinate constraint satisfaction for `FunctionalConnections.twoCoordLeftWith`**. -/
theorem apply_twoCoordLeftWith [Fintype ι₁] [DecidableEq ι₁]
    (hcompat₁ : ∀ i (f : A₁ → F) (v : V), C₁ i (fun x ↦ f x • v) = C_F₁ i f • v)
    (hα₁ : supportMatrix C_F₁ s₁ * α₁ = 1) (g : A₁ × A₂ → V) (l : ι₁) :
    sliceOne (C₁ l) (twoCoordLeftWith C₁ κ₁ s₁ α₁ g) = κ₁ l := by
  ext y
  rw [sliceOne_apply]
  exact apply_univariateWith (κ := fun i ↦ κ₁ i y) hcompat₁ hα₁ (fun x ↦ g (x, y)) l

/-- **Second-coordinate constraint satisfaction for `FunctionalConnections.twoCoordRightWith`**. -/
theorem apply_twoCoordRightWith [Fintype ι₂] [DecidableEq ι₂]
    (hcompat₂ : ∀ j (f : A₂ → F) (v : V), C₂ j (fun y ↦ f y • v) = C_F₂ j f • v)
    (hα₂ : supportMatrix C_F₂ s₂ * α₂ = 1) (h : A₁ × A₂ → V) (l : ι₂) :
    sliceTwo (C₂ l) (twoCoordRightWith C₂ κ₂ s₂ α₂ h) = κ₂ l := by
  ext x
  rw [sliceTwo_apply]
  exact apply_univariateWith (κ := fun j ↦ κ₂ j x) hcompat₂ hα₂ (fun y ↦ h (x, y)) l

/-- **First-coordinate constraint satisfaction for `FunctionalConnections.twoCoordWith`**. -/
theorem apply_twoCoordWith_left [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] {g : A₁ × A₂ → V}
    (hcompat₁ : ∀ i (f : A₁ → F) (v : V), C₁ i (fun x ↦ f x • v) = C_F₁ i f • v)
    (hα₁ : supportMatrix C_F₁ s₁ * α₁ = 1)
    (hcomm : ∀ i j, C₂ j (fun y ↦ C₁ i (fun x ↦ g (x, y))) =
      C₁ i (fun x ↦ C₂ j (fun y ↦ g (x, y))))
    (hbdry : ∀ i j, C₂ j (κ₁ i) = C₁ i (κ₂ j)) (l : ι₁) :
    sliceOne (C₁ l) (twoCoordWith C₁ κ₁ s₁ α₁ C₂ κ₂ s₂ α₂ g) = κ₁ l := by
  rw [twoCoordWith_def, twoCoordWith_comm hcomm hbdry]
  exact apply_twoCoordLeftWith hcompat₁ hα₁ (twoCoordRightWith C₂ κ₂ s₂ α₂ g) l

/-- **Second-coordinate constraint satisfaction for `FunctionalConnections.twoCoordWith`**. -/
theorem apply_twoCoordWith_right [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (C₁ : ι₁ → (A₁ → V) →ₗ[F] V) (κ₁ : ι₁ → A₂ → V) (s₁ : ι₁ → A₁ → F) (α₁ : Matrix ι₁ ι₁ F)
    (hcompat₂ : ∀ j (f : A₂ → F) (v : V), C₂ j (fun y ↦ f y • v) = C_F₂ j f • v)
    (hα₂ : supportMatrix C_F₂ s₂ * α₂ = 1) (g : A₁ × A₂ → V) (l : ι₂) :
    sliceTwo (C₂ l) (twoCoordWith C₁ κ₁ s₁ α₁ C₂ κ₂ s₂ α₂ g) = κ₂ l :=
  apply_twoCoordRightWith hcompat₂ hα₂ (twoCoordLeftWith C₁ κ₁ s₁ α₁ g) l

/-- **Idempotence of `FunctionalConnections.twoCoordWith`**. -/
theorem twoCoordWith_idempotent [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (hcompat₁ : ∀ i (f : A₁ → F) (v : V), C₁ i (fun x ↦ f x • v) = C_F₁ i f • v)
    (hα₁ : supportMatrix C_F₁ s₁ * α₁ = 1)
    (hcompat₂ : ∀ j (f : A₂ → F) (v : V), C₂ j (fun y ↦ f y • v) = C_F₂ j f • v)
    (hα₂ : supportMatrix C_F₂ s₂ * α₂ = 1) {g : A₁ × A₂ → V}
    (hcomm : ∀ i j, C₂ j (fun y ↦ C₁ i (fun x ↦ g (x, y))) =
      C₁ i (fun x ↦ C₂ j (fun y ↦ g (x, y))))
    (hbdry : ∀ i j, C₂ j (κ₁ i) = C₁ i (κ₂ j)) :
    twoCoordWith C₁ κ₁ s₁ α₁ C₂ κ₂ s₂ α₂ (twoCoordWith C₁ κ₁ s₁ α₁ C₂ κ₂ s₂ α₂ g) =
      twoCoordWith C₁ κ₁ s₁ α₁ C₂ κ₂ s₂ α₂ g :=
  twoCoordWith_eq_self (apply_twoCoordWith_left hcompat₁ hα₁ hcomm hbdry)
    (apply_twoCoordWith_right C₁ κ₁ s₁ α₁ hcompat₂ hα₂ g)

/-- **Surjectivity of `FunctionalConnections.twoCoordWith` onto the joint constrained
subspace**. -/
theorem range_twoCoordWith_eq [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (hcompat₁ : ∀ i (f : A₁ → F) (v : V), C₁ i (fun x ↦ f x • v) = C_F₁ i f • v)
    (hα₁ : supportMatrix C_F₁ s₁ * α₁ = 1)
    (hcompat₂ : ∀ j (f : A₂ → F) (v : V), C₂ j (fun y ↦ f y • v) = C_F₂ j f • v)
    (hα₂ : supportMatrix C_F₂ s₂ * α₂ = 1)
    (hcomm : ∀ (g : A₁ × A₂ → V) i j, C₂ j (fun y ↦ C₁ i (fun x ↦ g (x, y))) =
      C₁ i (fun x ↦ C₂ j (fun y ↦ g (x, y))))
    (hbdry : ∀ i j, C₂ j (κ₁ i) = C₁ i (κ₂ j)) :
    Set.range (twoCoordWith C₁ κ₁ s₁ α₁ C₂ κ₂ s₂ α₂) =
      {u : A₁ × A₂ → V |
        (∀ i, sliceOne (C₁ i) u = κ₁ i) ∧ (∀ j, sliceTwo (C₂ j) u = κ₂ j)} := by
  ext u
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  exact ⟨by
      rintro ⟨g, rfl⟩
      exact ⟨apply_twoCoordWith_left hcompat₁ hα₁ (hcomm g) hbdry,
        apply_twoCoordWith_right C₁ κ₁ s₁ α₁ hcompat₂ hα₂ g⟩,
    fun ⟨hu₁, hu₂⟩ ↦ ⟨u, twoCoordWith_eq_self hu₁ hu₂⟩⟩

end Decidable

section Field

variable {ι₁ ι₂ A₁ A₂ F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- First-coordinate partial constrained expression on `A₁ × A₂` over a field `F`, inverting
`supportMatrix C_F₁ s₁`. -/
noncomputable def twoCoordLeft [Fintype ι₁] [DecidableEq ι₁]
    (C₁ : ι₁ → (A₁ → V) →ₗ[F] V) (C_F₁ : ι₁ → (A₁ → F) →ₗ[F] F)
    (κ₁ : ι₁ → A₂ → V) (s₁ : ι₁ → A₁ → F) (g : A₁ × A₂ → V) : A₁ × A₂ → V :=
  twoCoordLeftWith C₁ κ₁ s₁ (supportMatrix C_F₁ s₁)⁻¹ g

/-- Definitional unfolding of `FunctionalConnections.twoCoordLeft`. -/
theorem twoCoordLeft_def [Fintype ι₁] [DecidableEq ι₁]
    (C₁ : ι₁ → (A₁ → V) →ₗ[F] V) (C_F₁ : ι₁ → (A₁ → F) →ₗ[F] F)
    (κ₁ : ι₁ → A₂ → V) (s₁ : ι₁ → A₁ → F) (g : A₁ × A₂ → V) :
    twoCoordLeft C₁ C_F₁ κ₁ s₁ g = twoCoordLeftWith C₁ κ₁ s₁ (supportMatrix C_F₁ s₁)⁻¹ g :=
  rfl

/-- Pointwise evaluation of `FunctionalConnections.twoCoordLeft`. -/
theorem twoCoordLeft_apply [Fintype ι₁] [DecidableEq ι₁]
    (C₁ : ι₁ → (A₁ → V) →ₗ[F] V) (C_F₁ : ι₁ → (A₁ → F) →ₗ[F] F)
    (κ₁ : ι₁ → A₂ → V) (s₁ : ι₁ → A₁ → F) (g : A₁ × A₂ → V) (p : A₁ × A₂) :
    twoCoordLeft C₁ C_F₁ κ₁ s₁ g p = twoCoordLeftWith C₁ κ₁ s₁ (supportMatrix C_F₁ s₁)⁻¹ g p :=
  rfl

/-- Second-coordinate partial constrained expression on `A₁ × A₂` over a field `F`, inverting
`supportMatrix C_F₂ s₂`. -/
noncomputable def twoCoordRight [Fintype ι₂] [DecidableEq ι₂]
    (C₂ : ι₂ → (A₂ → V) →ₗ[F] V) (C_F₂ : ι₂ → (A₂ → F) →ₗ[F] F)
    (κ₂ : ι₂ → A₁ → V) (s₂ : ι₂ → A₂ → F) (h : A₁ × A₂ → V) : A₁ × A₂ → V :=
  twoCoordRightWith C₂ κ₂ s₂ (supportMatrix C_F₂ s₂)⁻¹ h

/-- Definitional unfolding of `FunctionalConnections.twoCoordRight`. -/
theorem twoCoordRight_def [Fintype ι₂] [DecidableEq ι₂]
    (C₂ : ι₂ → (A₂ → V) →ₗ[F] V) (C_F₂ : ι₂ → (A₂ → F) →ₗ[F] F)
    (κ₂ : ι₂ → A₁ → V) (s₂ : ι₂ → A₂ → F) (h : A₁ × A₂ → V) :
    twoCoordRight C₂ C_F₂ κ₂ s₂ h = twoCoordRightWith C₂ κ₂ s₂ (supportMatrix C_F₂ s₂)⁻¹ h :=
  rfl

/-- Pointwise evaluation of `FunctionalConnections.twoCoordRight`. -/
theorem twoCoordRight_apply [Fintype ι₂] [DecidableEq ι₂]
    (C₂ : ι₂ → (A₂ → V) →ₗ[F] V) (C_F₂ : ι₂ → (A₂ → F) →ₗ[F] F)
    (κ₂ : ι₂ → A₁ → V) (s₂ : ι₂ → A₂ → F) (h : A₁ × A₂ → V) (p : A₁ × A₂) :
    twoCoordRight C₂ C_F₂ κ₂ s₂ h p = twoCoordRightWith C₂ κ₂ s₂ (supportMatrix C_F₂ s₂)⁻¹ h p :=
  rfl

/-- Full two-coordinate TFC operator on `A₁ × A₂` over a field `F`, inverting both scalar support
matrices. -/
noncomputable def twoCoord [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (C₁ : ι₁ → (A₁ → V) →ₗ[F] V) (C_F₁ : ι₁ → (A₁ → F) →ₗ[F] F)
    (κ₁ : ι₁ → A₂ → V) (s₁ : ι₁ → A₁ → F)
    (C₂ : ι₂ → (A₂ → V) →ₗ[F] V) (C_F₂ : ι₂ → (A₂ → F) →ₗ[F] F)
    (κ₂ : ι₂ → A₁ → V) (s₂ : ι₂ → A₂ → F) (g : A₁ × A₂ → V) : A₁ × A₂ → V :=
  twoCoordWith C₁ κ₁ s₁ (supportMatrix C_F₁ s₁)⁻¹ C₂ κ₂ s₂ (supportMatrix C_F₂ s₂)⁻¹ g

/-- Definitional unfolding of `FunctionalConnections.twoCoord`. -/
theorem twoCoord_def [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (C₁ : ι₁ → (A₁ → V) →ₗ[F] V) (C_F₁ : ι₁ → (A₁ → F) →ₗ[F] F)
    (κ₁ : ι₁ → A₂ → V) (s₁ : ι₁ → A₁ → F)
    (C₂ : ι₂ → (A₂ → V) →ₗ[F] V) (C_F₂ : ι₂ → (A₂ → F) →ₗ[F] F)
    (κ₂ : ι₂ → A₁ → V) (s₂ : ι₂ → A₂ → F) (g : A₁ × A₂ → V) :
    twoCoord C₁ C_F₁ κ₁ s₁ C₂ C_F₂ κ₂ s₂ g =
      twoCoordWith C₁ κ₁ s₁ (supportMatrix C_F₁ s₁)⁻¹ C₂ κ₂ s₂ (supportMatrix C_F₂ s₂)⁻¹ g :=
  rfl

/-- Pointwise evaluation of `FunctionalConnections.twoCoord`. -/
theorem twoCoord_apply [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (C₁ : ι₁ → (A₁ → V) →ₗ[F] V) (C_F₁ : ι₁ → (A₁ → F) →ₗ[F] F)
    (κ₁ : ι₁ → A₂ → V) (s₁ : ι₁ → A₁ → F)
    (C₂ : ι₂ → (A₂ → V) →ₗ[F] V) (C_F₂ : ι₂ → (A₂ → F) →ₗ[F] F)
    (κ₂ : ι₂ → A₁ → V) (s₂ : ι₂ → A₂ → F) (g : A₁ × A₂ → V) (p : A₁ × A₂) :
    twoCoord C₁ C_F₁ κ₁ s₁ C₂ C_F₂ κ₂ s₂ g p =
      twoCoordWith C₁ κ₁ s₁ (supportMatrix C_F₁ s₁)⁻¹ C₂ κ₂ s₂ (supportMatrix C_F₂ s₂)⁻¹ g p :=
  rfl

variable {C₁ : ι₁ → (A₁ → V) →ₗ[F] V} {C_F₁ : ι₁ → (A₁ → F) →ₗ[F] F}
variable {κ₁ : ι₁ → A₂ → V} {s₁ : ι₁ → A₁ → F}
variable {C₂ : ι₂ → (A₂ → V) →ₗ[F] V} {C_F₂ : ι₂ → (A₂ → F) →ₗ[F] F}
variable {κ₂ : ι₂ → A₁ → V} {s₂ : ι₂ → A₂ → F}

/-- **First-coordinate constraint satisfaction for `FunctionalConnections.twoCoord`** over a
field `F`. -/
theorem apply_twoCoord_left [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {g : A₁ × A₂ → V}
    (hcompat₁ : ∀ i (f : A₁ → F) (v : V), C₁ i (fun x ↦ f x • v) = C_F₁ i f • v)
    (hdet₁ : (supportMatrix C_F₁ s₁).det ≠ 0)
    (hcomm : ∀ i j, C₂ j (fun y ↦ C₁ i (fun x ↦ g (x, y))) =
      C₁ i (fun x ↦ C₂ j (fun y ↦ g (x, y))))
    (hbdry : ∀ i j, C₂ j (κ₁ i) = C₁ i (κ₂ j)) (l : ι₁) :
    sliceOne (C₁ l) (twoCoord C₁ C_F₁ κ₁ s₁ C₂ C_F₂ κ₂ s₂ g) = κ₁ l :=
  apply_twoCoordWith_left hcompat₁
    (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet₁)) hcomm hbdry l

/-- **Second-coordinate constraint satisfaction for `FunctionalConnections.twoCoord`** over a
field `F`. -/
theorem apply_twoCoord_right [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (C₁ : ι₁ → (A₁ → V) →ₗ[F] V) (C_F₁ : ι₁ → (A₁ → F) →ₗ[F] F)
    (κ₁ : ι₁ → A₂ → V) (s₁ : ι₁ → A₁ → F)
    (hcompat₂ : ∀ j (f : A₂ → F) (v : V), C₂ j (fun y ↦ f y • v) = C_F₂ j f • v)
    (hdet₂ : (supportMatrix C_F₂ s₂).det ≠ 0) (g : A₁ × A₂ → V) (l : ι₂) :
    sliceTwo (C₂ l) (twoCoord C₁ C_F₁ κ₁ s₁ C₂ C_F₂ κ₂ s₂ g) = κ₂ l :=
  apply_twoCoordWith_right C₁ κ₁ s₁ (supportMatrix C_F₁ s₁)⁻¹ hcompat₂
    (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet₂)) g l

/-- If `g` already satisfies all coordinate-1 and coordinate-2 constraints, then
`FunctionalConnections.twoCoord` returns `g` unchanged. -/
theorem twoCoord_eq_self [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {g : A₁ × A₂ → V} (hg₁ : ∀ i, sliceOne (C₁ i) g = κ₁ i) (hg₂ : ∀ j, sliceTwo (C₂ j) g = κ₂ j) :
    twoCoord C₁ C_F₁ κ₁ s₁ C₂ C_F₂ κ₂ s₂ g = g :=
  twoCoordWith_eq_self hg₁ hg₂

/-- **Idempotence of `FunctionalConnections.twoCoord`** over a field `F`. -/
theorem twoCoord_idempotent [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (hcompat₁ : ∀ i (f : A₁ → F) (v : V), C₁ i (fun x ↦ f x • v) = C_F₁ i f • v)
    (hdet₁ : (supportMatrix C_F₁ s₁).det ≠ 0)
    (hcompat₂ : ∀ j (f : A₂ → F) (v : V), C₂ j (fun y ↦ f y • v) = C_F₂ j f • v)
    (hdet₂ : (supportMatrix C_F₂ s₂).det ≠ 0) {g : A₁ × A₂ → V}
    (hcomm : ∀ i j, C₂ j (fun y ↦ C₁ i (fun x ↦ g (x, y))) =
      C₁ i (fun x ↦ C₂ j (fun y ↦ g (x, y))))
    (hbdry : ∀ i j, C₂ j (κ₁ i) = C₁ i (κ₂ j)) :
    twoCoord C₁ C_F₁ κ₁ s₁ C₂ C_F₂ κ₂ s₂ (twoCoord C₁ C_F₁ κ₁ s₁ C₂ C_F₂ κ₂ s₂ g) =
      twoCoord C₁ C_F₁ κ₁ s₁ C₂ C_F₂ κ₂ s₂ g :=
  twoCoordWith_idempotent hcompat₁
    (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet₁)) hcompat₂
    (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet₂)) hcomm hbdry

/-- **Range characterization of `FunctionalConnections.twoCoord`** over a field `F`. -/
theorem range_twoCoord_eq [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (hcompat₁ : ∀ i (f : A₁ → F) (v : V), C₁ i (fun x ↦ f x • v) = C_F₁ i f • v)
    (hdet₁ : (supportMatrix C_F₁ s₁).det ≠ 0)
    (hcompat₂ : ∀ j (f : A₂ → F) (v : V), C₂ j (fun y ↦ f y • v) = C_F₂ j f • v)
    (hdet₂ : (supportMatrix C_F₂ s₂).det ≠ 0)
    (hcomm : ∀ (g : A₁ × A₂ → V) i j, C₂ j (fun y ↦ C₁ i (fun x ↦ g (x, y))) =
      C₁ i (fun x ↦ C₂ j (fun y ↦ g (x, y))))
    (hbdry : ∀ i j, C₂ j (κ₁ i) = C₁ i (κ₂ j)) :
    Set.range (twoCoord C₁ C_F₁ κ₁ s₁ C₂ C_F₂ κ₂ s₂) =
      {u : A₁ × A₂ → V |
        (∀ i, sliceOne (C₁ i) u = κ₁ i) ∧ (∀ j, sliceTwo (C₂ j) u = κ₂ j)} :=
  range_twoCoordWith_eq hcompat₁
    (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet₁)) hcompat₂
    (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet₂)) hcomm hbdry

end Field

end TwoCoord

end FunctionalConnections

end
