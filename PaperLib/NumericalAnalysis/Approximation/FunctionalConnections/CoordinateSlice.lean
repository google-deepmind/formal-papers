module

public import PaperLib.NumericalAnalysis.Approximation.FunctionalConnections.Basic

/-!
# Coordinate-Slice Operators and Single-Coordinate TFC Steps

This module develops coordinate complements, coordinate removal/insertion maps, coordinate-slice
linear constraint operators, and single-coordinate Theory of Functional Connections (TFC) steps
on arbitrary finite product domains `(j : Fin n) → A j`.

Along coordinate `k : Fin n`, a univariate linear operator `C : (A k → V) →ₗ[F] V` induces the
slice operator `FunctionalConnections.sliceOp k C` mapping `(((j : Fin n) → A j) → V) →ₗ[F]
(CoordComplement A k → V)`. Applying `FunctionalConnections.univariateWith` along each
coordinate-`k` slice defines `FunctionalConnections.coordStepWith` (and field-level
`FunctionalConnections.coordStep`), which satisfies all coordinate-`k` slice constraints while
preserving constraints along any other coordinate `l ≠ k` whenever the operators commute on `g`
and the boundary targets are compatible.

## Main declarations

- Coordinate complements, projections, and insertions:
  `FunctionalConnections.CoordComplement`, `FunctionalConnections.removeCoord`,
  `FunctionalConnections.removeCoord_def`, `FunctionalConnections.removeCoord_apply`,
  `FunctionalConnections.insertCoord`, `FunctionalConnections.insertCoord_def`,
  `FunctionalConnections.insertCoord_self`, `FunctionalConnections.insertCoord_ne`,
  `FunctionalConnections.removeCoord_insertCoord`, `FunctionalConnections.insertCoord_removeCoord`,
  `FunctionalConnections.insertCoord_removeCoord_eq_update`,
  `FunctionalConnections.removeCoord_update_self`, `FunctionalConnections.update_insertCoord_self`.
- Coordinate-slice operators:
  `FunctionalConnections.sliceOp`, `FunctionalConnections.sliceOp_def`,
  `FunctionalConnections.sliceOp_apply`, `FunctionalConnections.sliceOp_removeCoord`.
- Single-coordinate TFC steps:
  `FunctionalConnections.coordStepWith`, `FunctionalConnections.coordStepWith_def`,
  `FunctionalConnections.coordStepWith_apply`, `FunctionalConnections.sliceOp_coordStepWith`,
  `FunctionalConnections.coordStepWith_eq_self`,
  `FunctionalConnections.sliceOp_coordStepWith_other`, `FunctionalConnections.coordStep`,
  `FunctionalConnections.coordStep_def`, `FunctionalConnections.coordStep_apply`.

## References

* Carl Leake, *The Theory of Functional Connections on Vector Spaces*, arXiv:2302.10223 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace FunctionalConnections

section CoordComplement

variable {n : ℕ}

/-- The product `(j : {j : Fin n // j ≠ k}) → A j.1` of all coordinate domains other than `k`,
representing the complementary domain `X_{-k}` in the multivariate TFC construction. -/
abbrev CoordComplement (A : Fin n → Type*) (k : Fin n) :=
  (j : {j : Fin n // j ≠ k}) → A j.val

/-- Deletes coordinate `k` from a tuple `x : (j : Fin n) → A j`, producing its projection in
`FunctionalConnections.CoordComplement A k`. -/
def removeCoord {A : Fin n → Type*} (k : Fin n) (x : (j : Fin n) → A j) : CoordComplement A k :=
  fun j ↦ x j.val

/-- Definitional unfolding of `FunctionalConnections.removeCoord`. -/
theorem removeCoord_def {A : Fin n → Type*} (k : Fin n) (x : (j : Fin n) → A j) :
    removeCoord k x = fun (j : {j : Fin n // j ≠ k}) ↦ x j.val :=
  rfl

/-- Evaluation of `FunctionalConnections.removeCoord` at a complementary index `j`. -/
@[simp, grind =]
theorem removeCoord_apply {A : Fin n → Type*} (k : Fin n) (x : (j : Fin n) → A j)
    (j : {j : Fin n // j ≠ k}) : removeCoord k x j = x j.val :=
  rfl

/-- Inserts `a : A k` into slot `k` of a complementary tuple `y : CoordComplement A k`, forming a
full tuple `(j : Fin n) → A j`. -/
def insertCoord {A : Fin n → Type*} (k : Fin n) (a : A k) (y : CoordComplement A k)
    (j : Fin n) : A j :=
  if h : j = k then h ▸ a else y ⟨j, h⟩

/-- Definitional unfolding of `FunctionalConnections.insertCoord`. -/
theorem insertCoord_def {A : Fin n → Type*} (k : Fin n) (a : A k) (y : CoordComplement A k) :
    insertCoord k a y = fun j ↦ if h : j = k then h ▸ a else y ⟨j, h⟩ :=
  rfl

/-- Evaluating `insertCoord k a y` at `k` returns `a`. -/
@[simp, grind =]
theorem insertCoord_self {A : Fin n → Type*} (k : Fin n) (a : A k) (y : CoordComplement A k) :
    insertCoord k a y k = a := by
  simp [insertCoord]

/-- Evaluating `insertCoord k a y` at `j ≠ k` returns `y ⟨j, hj⟩`. -/
@[simp, grind =]
theorem insertCoord_ne {A : Fin n → Type*} (k : Fin n) (a : A k) (y : CoordComplement A k)
    {j : Fin n} (hj : j ≠ k) : insertCoord k a y j = y ⟨j, hj⟩ := by
  simp [insertCoord, hj]

/-- Removing coordinate `k` after inserting `a` at coordinate `k` recovers `y`. -/
@[simp, grind =]
theorem removeCoord_insertCoord {A : Fin n → Type*} (k : Fin n) (a : A k)
    (y : CoordComplement A k) : removeCoord k (insertCoord k a y) = y := by
  ext ⟨j, hj⟩
  simp [hj]

/-- Inserting `a` at coordinate `k` into `removeCoord k x` agrees with `Function.update x k a`. -/
@[grind =]
theorem insertCoord_removeCoord_eq_update {A : Fin n → Type*} (k : Fin n)
    (x : (j : Fin n) → A j) (a : A k) :
    insertCoord k a (removeCoord k x) = Function.update x k a := by
  ext j
  by_cases hj : j = k
  · subst hj; simp
  · simp [hj]

/-- Reinserting `x k` into `removeCoord k x` recovers `x`. -/
@[simp, grind =]
theorem insertCoord_removeCoord {A : Fin n → Type*} (k : Fin n) (x : (j : Fin n) → A j) :
    insertCoord k (x k) (removeCoord k x) = x := by
  rw [insertCoord_removeCoord_eq_update, Function.update_eq_self]

/-- Updating `x` at coordinate `k` leaves `removeCoord k` invariant. -/
@[simp, grind =]
theorem removeCoord_update_self {A : Fin n → Type*} (k : Fin n) (x : (j : Fin n) → A j)
    (a : A k) : removeCoord k (Function.update x k a) = removeCoord k x := by
  ext ⟨j, hj⟩
  simp [hj]

/-- Updating `insertCoord k b y` at coordinate `k` with `a` gives `insertCoord k a y`. -/
@[simp, grind =]
theorem update_insertCoord_self {A : Fin n → Type*} (k : Fin n) (a b : A k)
    (y : CoordComplement A k) :
    Function.update (insertCoord k b y) k a = insertCoord k a y := by
  rw [← insertCoord_removeCoord_eq_update, removeCoord_insertCoord]

end CoordComplement

section SliceOp

variable {n : ℕ} {A : Fin n → Type*} {F V : Type*} [Semiring F] [AddCommMonoid V] [Module F V]

/-- The `k`-th coordinate-slice linear operator lifting `C : (A k → V) →ₗ[F] V` to
`(((j : Fin n) → A j) → V) →ₗ[F] (CoordComplement A k → V)` by acting along slot `k`. -/
def sliceOp (k : Fin n) (C : (A k → V) →ₗ[F] V) :
    (((j : Fin n) → A j) → V) →ₗ[F] (CoordComplement A k → V) where
  toFun u y := C (fun a ↦ u (insertCoord k a y))
  map_add' u₁ u₂ := by
    ext y; exact map_add C (fun a ↦ u₁ (insertCoord k a y)) (fun a ↦ u₂ (insertCoord k a y))
  map_smul' c u := by
    ext y; exact map_smul C c (fun a ↦ u (insertCoord k a y))

/-- Definitional unfolding of `FunctionalConnections.sliceOp` as a function. -/
theorem sliceOp_def (k : Fin n) (C : (A k → V) →ₗ[F] V) :
    (sliceOp k C : (((j : Fin n) → A j) → V) → CoordComplement A k → V) =
      fun u y ↦ C (fun a ↦ u (insertCoord k a y)) :=
  rfl

/-- Pointwise evaluation of `FunctionalConnections.sliceOp`. -/
@[simp, grind =]
theorem sliceOp_apply (k : Fin n) (C : (A k → V) →ₗ[F] V)
    (u : ((j : Fin n) → A j) → V) (y : CoordComplement A k) :
    sliceOp k C u y = C (fun a ↦ u (insertCoord k a y)) :=
  rfl

/-- Evaluating `sliceOp k C u` at `removeCoord k x` applies `C` along `Function.update x k`. -/
theorem sliceOp_removeCoord (k : Fin n) (C : (A k → V) →ₗ[F] V)
    (u : ((j : Fin n) → A j) → V) (x : (j : Fin n) → A j) :
    sliceOp k C u (removeCoord k x) = C (fun a ↦ u (Function.update x k a)) := by
  simp only [sliceOp_apply, insertCoord_removeCoord_eq_update]

end SliceOp

section CoordStep

section CommRing

variable {n : ℕ} {A : Fin n → Type*} {ι F V : Type*} [Fintype ι]
variable [CommRing F] [AddCommGroup V] [Module F V]

/-- Single-coordinate TFC step along coordinate `k` over a commutative ring `F`, applying
`FunctionalConnections.univariateWith` to each coordinate-`k` slice with right inverse `α_k`. -/
def coordStepWith (k : Fin n) (C_k : ι → (A k → V) →ₗ[F] V) (κ_k : ι → CoordComplement A k → V)
    (s_k : ι → A k → F) (α_k : Matrix ι ι F)
    (g : ((j : Fin n) → A j) → V) (x : (j : Fin n) → A j) : V :=
  univariateWith C_k (fun i ↦ κ_k i (removeCoord k x)) s_k α_k
    (fun a ↦ g (Function.update x k a)) (x k)

/-- Definitional unfolding of `FunctionalConnections.coordStepWith`. -/
theorem coordStepWith_def (k : Fin n) (C_k : ι → (A k → V) →ₗ[F] V)
    (κ_k : ι → CoordComplement A k → V) (s_k : ι → A k → F) (α_k : Matrix ι ι F)
    (g : ((j : Fin n) → A j) → V) :
    coordStepWith k C_k κ_k s_k α_k g = fun x ↦
      univariateWith C_k (fun i ↦ κ_k i (removeCoord k x)) s_k α_k
        (fun a ↦ g (Function.update x k a)) (x k) :=
  rfl

/-- Pointwise evaluation of `FunctionalConnections.coordStepWith`. -/
@[simp, grind =]
theorem coordStepWith_apply (k : Fin n) (C_k : ι → (A k → V) →ₗ[F] V)
    (κ_k : ι → CoordComplement A k → V) (s_k : ι → A k → F) (α_k : Matrix ι ι F)
    (g : ((j : Fin n) → A j) → V) (x : (j : Fin n) → A j) :
    coordStepWith k C_k κ_k s_k α_k g x =
      univariateWith C_k (fun i ↦ κ_k i (removeCoord k x)) s_k α_k
        (fun a ↦ g (Function.update x k a)) (x k) :=
  rfl

/-- If `g` already satisfies all coordinate-`k` constraints `sliceOp k (C_k i) g = κ_k i`, then
`FunctionalConnections.coordStepWith` returns `g` unchanged. -/
theorem coordStepWith_eq_self {k : Fin n} {C_k : ι → (A k → V) →ₗ[F] V}
    {κ_k : ι → CoordComplement A k → V} {s_k : ι → A k → F} {α_k : Matrix ι ι F}
    {g : ((j : Fin n) → A j) → V} (hg : ∀ i, sliceOp k (C_k i) g = κ_k i) :
    coordStepWith k C_k κ_k s_k α_k g = g := by
  ext x
  have hslice : ∀ i, C_k i (fun a ↦ g (Function.update x k a)) = κ_k i (removeCoord k x) := by
    intro i; rw [← sliceOp_removeCoord, hg i]
  simp only [coordStepWith_apply, univariateWith_eq_self hslice, Function.update_eq_self]

/-- **Preservation of constraints in another coordinate**: if `g` satisfies `sliceOp l C_l g = κ_l`
along `l ≠ k`, and `C_l` commutes with every `C_k i` on `g` and satisfies boundary compatibility
with `κ_k i` and `κ_l`, then `coordStepWith k ... g` still satisfies `sliceOp l C_l (...) = κ_l`. -/
theorem sliceOp_coordStepWith_other {k l : Fin n} (hkl : k ≠ l)
    {C_k : ι → (A k → V) →ₗ[F] V} {κ_k : ι → CoordComplement A k → V}
    {s_k : ι → A k → F} {α_k : Matrix ι ι F}
    {C_l : (A l → V) →ₗ[F] V} {κ_l : CoordComplement A l → V} {g : ((j : Fin n) → A j) → V}
    (hcomm : ∀ i (x : (j : Fin n) → A j),
      C_l (fun a_l ↦ C_k i (fun a_k ↦ g (Function.update (Function.update x l a_l) k a_k))) =
        C_k i (fun a_k ↦ C_l (fun a_l ↦ g (Function.update (Function.update x k a_k) l a_l))))
    (hbdry : ∀ i (x : (j : Fin n) → A j),
      C_l (fun a_l ↦ κ_k i (removeCoord k (Function.update x l a_l))) =
        C_k i (fun a_k ↦ κ_l (removeCoord l (Function.update x k a_k))))
    (hg : sliceOp l C_l g = κ_l) :
    sliceOp l C_l (coordStepWith k C_k κ_k s_k α_k g) = κ_l := by
  ext y
  by_cases hAl : IsEmpty (A l)
  · have hzero : ∀ u : A l → V, u = 0 := fun u ↦ funext fun a ↦ hAl.elim a
    rw [sliceOp_apply, hzero (fun a ↦ coordStepWith k C_k κ_k s_k α_k g (insertCoord l a y)),
      ← hg, sliceOp_apply, hzero (fun a ↦ g (insertCoord l a y))]
  · obtain ⟨a₀⟩ := not_isEmpty_iff.mp hAl
    let x : (j : Fin n) → A j := insertCoord l a₀ y
    have hy : removeCoord l x = y := removeCoord_insertCoord l a₀ y
    rw [← hy, sliceOp_removeCoord]
    have hfun : (fun a_l ↦ coordStepWith k C_k κ_k s_k α_k g (Function.update x l a_l)) =
        (fun a_l ↦ g (Function.update x l a_l)) +
        ∑ i : ι, switchingFun s_k α_k i (x k) •
          fun a_l ↦ κ_k i (removeCoord k (Function.update x l a_l)) -
            C_k i (fun a_k ↦ g (Function.update (Function.update x l a_l) k a_k)) := by
      ext a_l
      rw [coordStepWith_apply, univariateWith_apply, Function.update_eq_self]
      simp only [projection_apply, Function.update_of_ne hkl, Pi.add_apply, Finset.sum_apply,
        Pi.smul_apply]
    rw [hfun, map_add, map_sum]
    have hbase : C_l (fun a_l ↦ g (Function.update x l a_l)) = κ_l (removeCoord l x) := by
      rw [← sliceOp_removeCoord, hg]
    have hsum : ∑ i : ι, C_l (switchingFun s_k α_k i (x k) •
        fun a_l ↦ κ_k i (removeCoord k (Function.update x l a_l)) -
          C_k i (fun a_k ↦ g (Function.update (Function.update x l a_l) k a_k))) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [map_smul]
      have hsub : C_l (fun a_l ↦ κ_k i (removeCoord k (Function.update x l a_l)) -
          C_k i (fun a_k ↦ g (Function.update (Function.update x l a_l) k a_k))) = 0 := by
        change C_l ((fun a_l ↦ κ_k i (removeCoord k (Function.update x l a_l))) -
          fun a_l ↦ C_k i (fun a_k ↦ g (Function.update (Function.update x l a_l) k a_k))) = 0
        rw [map_sub, hbdry i x, hcomm i x]
        have hgl : (fun a_k ↦ C_l (fun a_l ↦ g (Function.update (Function.update x k a_k) l a_l))) =
            fun a_k ↦ κ_l (removeCoord l (Function.update x k a_k)) := by
          ext a_k; rw [← sliceOp_removeCoord, hg]
        rw [hgl, sub_self]
      rw [hsub, smul_zero]
    rw [hbase, hsum, add_zero]

end CommRing

section Decidable

variable {n : ℕ} {A : Fin n → Type*} {ι F V : Type*} [Fintype ι] [DecidableEq ι]
variable [CommRing F] [AddCommGroup V] [Module F V]

/-- **Single-coordinate constraint satisfaction**: under scalar-action compatibility `hcompat` and
`supportMatrix C_F s_k * α_k = 1`, `coordStepWith k C_k κ_k s_k α_k g` satisfies all coordinate-`k`
constraints `sliceOp k (C_k l) (...) = κ_k l`. -/
theorem sliceOp_coordStepWith {k : Fin n} {C_k : ι → (A k → V) →ₗ[F] V}
    {C_F : ι → (A k → F) →ₗ[F] F} {κ_k : ι → CoordComplement A k → V}
    {s_k : ι → A k → F} {α_k : Matrix ι ι F}
    (hcompat : ∀ i (f : A k → F) (v : V), C_k i (fun a ↦ f a • v) = C_F i f • v)
    (hα : supportMatrix C_F s_k * α_k = 1) (g : ((j : Fin n) → A j) → V) (l : ι) :
    sliceOp k (C_k l) (coordStepWith k C_k κ_k s_k α_k g) = κ_k l := by
  ext y
  rw [sliceOp_apply]
  have hfun : (fun a ↦ coordStepWith k C_k κ_k s_k α_k g (insertCoord k a y)) =
      univariateWith C_k (fun i ↦ κ_k i y) s_k α_k (fun b ↦ g (insertCoord k b y)) := by
    ext a
    simp only [coordStepWith_apply, removeCoord_insertCoord, update_insertCoord_self,
      insertCoord_self]
  rw [hfun]
  exact apply_univariateWith hcompat hα (fun b ↦ g (insertCoord k b y)) l

end Decidable

section Field

variable {n : ℕ} {A : Fin n → Type*} {ι F V : Type*} [Fintype ι] [DecidableEq ι]
variable [Field F] [AddCommGroup V] [Module F V]

/-- Single-coordinate TFC step along coordinate `k` over a field `F`, inverting the scalar support
matrix `supportMatrix C_F s_k`. -/
noncomputable def coordStep (k : Fin n) (C_k : ι → (A k → V) →ₗ[F] V)
    (C_F : ι → (A k → F) →ₗ[F] F) (κ_k : ι → CoordComplement A k → V) (s_k : ι → A k → F)
    (g : ((j : Fin n) → A j) → V) (x : (j : Fin n) → A j) : V :=
  coordStepWith k C_k κ_k s_k (supportMatrix C_F s_k)⁻¹ g x

/-- Definitional unfolding of `FunctionalConnections.coordStep` in terms of
`FunctionalConnections.coordStepWith`. -/
theorem coordStep_def (k : Fin n) (C_k : ι → (A k → V) →ₗ[F] V) (C_F : ι → (A k → F) →ₗ[F] F)
    (κ_k : ι → CoordComplement A k → V) (s_k : ι → A k → F) (g : ((j : Fin n) → A j) → V) :
    coordStep k C_k C_F κ_k s_k g = coordStepWith k C_k κ_k s_k (supportMatrix C_F s_k)⁻¹ g :=
  rfl

/-- Pointwise evaluation of `FunctionalConnections.coordStep`. -/
@[simp, grind =]
theorem coordStep_apply (k : Fin n) (C_k : ι → (A k → V) →ₗ[F] V) (C_F : ι → (A k → F) →ₗ[F] F)
    (κ_k : ι → CoordComplement A k → V) (s_k : ι → A k → F)
    (g : ((j : Fin n) → A j) → V) (x : (j : Fin n) → A j) :
    coordStep k C_k C_F κ_k s_k g x =
      univariateWith C_k (fun i ↦ κ_k i (removeCoord k x)) s_k (supportMatrix C_F s_k)⁻¹
        (fun a ↦ g (Function.update x k a)) (x k) :=
  rfl

end Field

end CoordStep

end FunctionalConnections

end
