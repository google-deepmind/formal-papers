module

public import PaperLib.Algebra.LieSuperalgebra.Basic
public import PaperLib.Algebra.NonAssoc.LeftSymmetric
public import PaperLib.Algebra.Superalgebra.SemiAlternative.Basic
public import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Left-Symmetric, Novikov, and Balinsky–Novikov Superalgebras

Foundational theory of left-symmetric superalgebras (LSSAs), Novikov superalgebras, and
Balinsky–Novikov (BN) superalgebras over a commutative ring `R`, on an internally
`ZMod 2`-graded `R`-module `ℳ : ZMod 2 → Submodule R M`:

1. **Left-symmetric superalgebras (`IsLeftSymmetricSuper`)**: even bilinear multiplications with
   `(x, y, z) = (-1)^{ij} (y, x, z)`, representation identity
   (`isLeftSymmetricSuper_iff_leftMul_comm`), Lie-admissibility (`toLieSuperalgebra`), even-part
   restriction (`evenMul`, `isLeftSymmetric_even`), purely even reduction, and compatibility
   (`IsCompatibleLSSA`).
2. **Novikov superalgebras (`IsNovikovSuper`)**: left-symmetric superalgebras satisfying right
   super-commutativity (`IsRightSuperCommMul`), compatibility (`IsCompatibleNovikov`), inclusion
   from associative supercommutative superalgebras, and homogeneous basis criteria.
3. **Balinsky–Novikov superalgebras (`IsBalinskyNovikovSuper`)**: graded Balinsky–Novikov axioms,
   the associated superbracket `bnBracket` (for `[Invertible (2 : R)]`), the induced
   `LieSuperalgebra R ℳ` (`IsBalinskyNovikovSuper.toLieSuperalgebra`), compatibility
   (`IsCompatibleBalinskyNovikov`), and homogeneous basis criterion.
4. **Non-vacuity and separation witnesses**: concrete `(1|1)`-dimensional products on
   `prodGrading R R R` (`novikovProdMul`, `leftUnitProdMul`, `bnOnlyProdMul`).

## Main declarations

- `Superalgebra.evenMul`, `Superalgebra.IsLeftSymmetricSuper`,
  `Superalgebra.isLeftSymmetricSuper_iff_leftMul_comm`,
  `Superalgebra.IsLeftSymmetricSuper.isLieAdmissibleSuper`,
  `Superalgebra.IsLeftSymmetricSuper.toLieSuperalgebra`,
  `Superalgebra.IsLeftSymmetricSuper.isLeftSymmetric_even`,
  `Superalgebra.isLeftSymmetricSuper_purelyEvenGrading_iff`, `Superalgebra.IsCompatibleLSSA`.
- `Superalgebra.IsRightSuperCommMul`, `Superalgebra.IsNovikovSuper`,
  `Superalgebra.IsCompatibleNovikov`,
  `Superalgebra.IsAssociativeSuper.isNovikovSuper_of_isSuperCommutativeMul`,
  `Superalgebra.isLeftSymmetricSuper_of_basis`, `Superalgebra.isNovikovSuper_of_basis`.
- `Superalgebra.IsBalinskyNovikovSuper`, `Superalgebra.bnBracket`,
  `Superalgebra.IsBalinskyNovikovSuper.toLieSuperalgebra`,
  `Superalgebra.IsCompatibleBalinskyNovikov`, `Superalgebra.isBalinskyNovikovSuper_of_basis`.
- `Superalgebra.novikovProdMul`, `Superalgebra.leftUnitProdMul`, `Superalgebra.bnOnlyProdMul`.

## References

* Sofiane Bouarroudj, Ana-Maria Radu, *Lagrangian extensions and left symmetric structures on
  the four-dimensional real Lie superalgebras*, arXiv:2410.01520 (2024) (source licensed under
  CC BY 4.0).
-/

public section

namespace Superalgebra

private lemma map_units_smul {R M N : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (u : ℤˣ) (x : M) : f (u • x) = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma units_smul_linearMap_apply {R M N : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [AddCommGroup N] [Module R N] (u : ℤˣ) (f : M →ₗ[R] N) (x : M) :
    (u • f) x = u • f x := by rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma invOf_two_add_invOf_two {R : Type*} [CommRing R] [Invertible (2 : R)] :
    ⅟(2 : R) + ⅟(2 : R) = 1 := by rw [← two_mul, mul_invOf_self]

private lemma zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

private lemma zmod2_zero_ne_one : (0 : ZMod 2) ≠ 1 := by decide

private lemma zmod2_one_ne_zero : (1 : ZMod 2) ≠ 0 := by decide

private lemma mulAssociator_add_right {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (mul : M →ₗ[R] M →ₗ[R] M) (x y z₁ z₂ : M) :
    LinearMap.mulAssociator mul x y (z₁ + z₂) =
      LinearMap.mulAssociator mul x y z₁ + LinearMap.mulAssociator mul x y z₂ := by
  simp only [LinearMap.mulAssociator_apply, map_add]; abel

/-! ### 1. Even-submodule restriction and Left-Symmetric Superalgebras (LSSAs) -/

section LeftSymmetricSuper
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable (ℳ : ZMod 2 → Submodule R M)

/-- Restriction of an even `R`-bilinear multiplication `mul` on `(M, ℳ)` to `ℳ 0`. -/
def evenMul {mul : M →ₗ[R] M →ₗ[R] M} (hmul : IsHomogeneousBilinearMap ℳ 0 mul) :
    (ℳ 0) →ₗ[R] (ℳ 0) →ₗ[R] (ℳ 0) :=
  LinearMap.mk₂ R
    (fun x y ↦ ⟨mul x.val y.val, by simpa only [add_zero] using hmul x.property y.property⟩)
    (fun _ _ _ ↦ Subtype.ext (by simp)) (fun _ _ _ ↦ Subtype.ext (by simp))
    (fun _ _ _ ↦ Subtype.ext (by simp)) (fun _ _ _ ↦ Subtype.ext (by simp))

theorem evenMul_def {mul : M →ₗ[R] M →ₗ[R] M} (hmul : IsHomogeneousBilinearMap ℳ 0 mul) :
    evenMul ℳ hmul = LinearMap.mk₂ R
      (fun x y ↦ ⟨mul x.val y.val, by simpa only [add_zero] using hmul x.property y.property⟩)
      (fun _ _ _ ↦ Subtype.ext (by simp)) (fun _ _ _ ↦ Subtype.ext (by simp))
      (fun _ _ _ ↦ Subtype.ext (by simp)) (fun _ _ _ ↦ Subtype.ext (by simp)) := by rfl

@[simp, grind =] theorem coe_evenMul {mul : M →ₗ[R] M →ₗ[R] M}
    (hmul : IsHomogeneousBilinearMap ℳ 0 mul) (x y : ℳ 0) :
    ((evenMul ℳ hmul x y : ℳ 0) : M) = mul x.val y.val := by rfl

/-- An even `R`-bilinear multiplication `mul` on `(M, ℳ)` is a *left-symmetric superalgebra*
(LSSA) if `(x, y, z) = (-1)^{ij} (y, x, z)` for `x ∈ ℳ i`, `y ∈ ℳ j`, `z : M`. -/
def IsLeftSymmetricSuper (mul : M →ₗ[R] M →ₗ[R] M) : Prop :=
  IsHomogeneousBilinearMap ℳ 0 mul ∧
    ∀ ⦃i j : ZMod 2⦄ ⦃x y : M⦄ (z : M), x ∈ ℳ i → y ∈ ℳ j →
      LinearMap.mulAssociator mul x y z = koszulSign i j • LinearMap.mulAssociator mul y x z

theorem isLeftSymmetricSuper_def (mul : M →ₗ[R] M →ₗ[R] M) :
    IsLeftSymmetricSuper ℳ mul = (IsHomogeneousBilinearMap ℳ 0 mul ∧
      ∀ ⦃i j : ZMod 2⦄ ⦃x y : M⦄ (z : M), x ∈ ℳ i → y ∈ ℳ j →
        LinearMap.mulAssociator mul x y z =
          koszulSign i j • LinearMap.mulAssociator mul y x z) := by rfl

@[simp, grind =] theorem isLeftSymmetricSuper_iff {mul : M →ₗ[R] M →ₗ[R] M} :
    IsLeftSymmetricSuper ℳ mul ↔ IsHomogeneousBilinearMap ℳ 0 mul ∧
      ∀ (i j : ZMod 2) (x y z : M), x ∈ ℳ i → y ∈ ℳ j →
        LinearMap.mulAssociator mul x y z =
          koszulSign i j • LinearMap.mulAssociator mul y x z := by
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ _ _ _ z hx hy ↦ h2 z hx hy⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ _ _ _ z hx hy ↦ h2 _ _ _ _ z hx hy⟩⟩

section LSSAAccessors
variable {ℳ} {mul : M →ₗ[R] M →ₗ[R] M}

/-- A left-symmetric superalgebra multiplication is homogeneous of degree `0`. -/
theorem IsLeftSymmetricSuper.isHomogeneous (hmul : IsLeftSymmetricSuper ℳ mul) :
    IsHomogeneousBilinearMap ℳ 0 mul := hmul.1

/-- Left-symmetric associator swap identity on homogeneous first two arguments. -/
theorem IsLeftSymmetricSuper.associator_swap (hmul : IsLeftSymmetricSuper ℳ mul)
    {i j : ZMod 2} {x y : M} (z : M) (hx : x ∈ ℳ i) (hy : y ∈ ℳ j) :
    LinearMap.mulAssociator mul x y z = koszulSign i j • LinearMap.mulAssociator mul y x z :=
  hmul.2 z hx hy

/-- Every associative superalgebra multiplication is left-symmetric. -/
theorem IsAssociativeSuper.isLeftSymmetricSuper (hass : IsAssociativeSuper ℳ mul) :
    IsLeftSymmetricSuper ℳ mul := by
  have haz := ((isAssociativeSuper_iff_mulAssociator_eq_zero ℳ).mp hass).2
  exact ⟨hass.1, fun _ _ _ _ _ _ _ ↦ by rw [haz, haz, smul_zero]⟩

/-- Every assosymmetric superalgebra over a decomposed superspace is left-symmetric. -/
theorem IsAssosymmetricSuper.isLeftSymmetricSuper [DirectSum.Decomposition ℳ]
    (hasym : IsAssosymmetricSuper ℳ mul) : IsLeftSymmetricSuper ℳ mul := by
  refine ⟨hasym.1, fun i j x y z hx hy ↦ ?_⟩
  rw [← proj_zero_add_proj_one ℳ z, mulAssociator_add_right, mulAssociator_add_right, smul_add,
    (hasym.2 hx hy (proj_mem ℳ 0 z)).1, (hasym.2 hx hy (proj_mem ℳ 1 z)).1]

/-- Restricting an LSSA multiplication to `ℳ 0` yields an ordinary left-symmetric algebra. -/
theorem IsLeftSymmetricSuper.isLeftSymmetric_even (hmul : IsLeftSymmetricSuper ℳ mul) :
    LinearMap.IsLeftSymmetric (evenMul ℳ hmul.isHomogeneous) := fun x y z ↦
  Subtype.ext <| by
    simpa only [LinearMap.mulAssociator_apply, Submodule.coe_sub, coe_evenMul,
      koszulSign_zero_left, one_smul] using hmul.associator_swap z.val x.property y.property

end LSSAAccessors

/-- On the purely even grading, `IsLeftSymmetricSuper` coincides with `LinearMap.IsLeftSymmetric`.
-/
theorem isLeftSymmetricSuper_purelyEvenGrading_iff (mul : M →ₗ[R] M →ₗ[R] M) :
    IsLeftSymmetricSuper (purelyEvenGrading R M) mul ↔ LinearMap.IsLeftSymmetric mul := by
  rw [isLeftSymmetricSuper_iff, LinearMap.isLeftSymmetric_def]
  refine ⟨fun ⟨_, h⟩ x y z ↦ by
      simpa only [koszulSign_zero_left, one_smul] using
        h 0 0 x y z (mem_purelyEvenGrading_zero R M x) (mem_purelyEvenGrading_zero R M y),
    fun h ↦ ⟨isHomogeneousBilinearMap_zero_purelyEvenGrading mul, fun i j x y z hx hy ↦ ?_⟩⟩
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
  · simpa only [koszulSign_zero_left, one_smul] using h x y z
  · rw [(mem_purelyEvenGrading_one_iff R M).mp hy]; simp
  · rw [(mem_purelyEvenGrading_one_iff R M).mp hx]; simp
  · rw [(mem_purelyEvenGrading_one_iff R M).mp hx]; simp

section DecomposedLSSA
variable [DirectSum.Decomposition ℳ]

variable {ℳ} in
/-- Left-multiplication representation identity for a left-symmetric superalgebra:
`L_{[x, y]} z = L_x (L_y z) - (-1)^{ij} L_y (L_x z)`. -/
theorem IsLeftSymmetricSuper.leftMul_comm {mul : M →ₗ[R] M →ₗ[R] M}
    (hmul : IsLeftSymmetricSuper ℳ mul) {i j : ZMod 2} {x y : M} (z : M)
    (hx : x ∈ ℳ i) (hy : y ∈ ℳ j) :
    mul (unnormSuperComm ℳ mul x y) z =
      mul x (mul y z) - koszulSign i j • mul y (mul x z) := by
  have hass := sub_eq_zero.mpr (hmul.associator_swap z hx hy)
  simp only [LinearMap.mulAssociator_apply, smul_sub] at hass
  rw [unnormSuperComm_apply_of_mem ℳ mul hx hy, map_sub, LinearMap.sub_apply,
    map_units_smul, units_smul_linearMap_apply]
  exact sub_eq_zero.mp (by rw [← hass]; abel)

/-- Characterization of LSSAs via the left-multiplication representation identity. -/
theorem isLeftSymmetricSuper_iff_leftMul_comm {mul : M →ₗ[R] M →ₗ[R] M} :
    IsLeftSymmetricSuper ℳ mul ↔ IsHomogeneousBilinearMap ℳ 0 mul ∧
      ∀ (i j : ZMod 2) (x y z : M), x ∈ ℳ i → y ∈ ℳ j →
        mul (unnormSuperComm ℳ mul x y) z =
          mul x (mul y z) - koszulSign i j • mul y (mul x z) := by
  refine ⟨fun h ↦ ⟨h.isHomogeneous, fun _ _ _ _ z hx hy ↦ h.leftMul_comm z hx hy⟩,
    fun ⟨heven, hrep⟩ ↦ ⟨heven, fun i j x y z hx hy ↦ ?_⟩⟩
  have hr := sub_eq_zero.mpr (hrep i j x y z hx hy)
  rw [unnormSuperComm_apply_of_mem ℳ mul hx hy, map_sub, LinearMap.sub_apply,
    map_units_smul, units_smul_linearMap_apply] at hr
  simp only [LinearMap.mulAssociator_apply, smul_sub]
  exact sub_eq_zero.mp (by rw [← hr]; abel)

variable {ℳ} in
/-- Every left-symmetric superalgebra is Lie-admissible over any commutative ring `R`. -/
theorem IsLeftSymmetricSuper.isLieAdmissibleSuper {mul : M →ₗ[R] M →ₗ[R] M}
    (hmul : IsLeftSymmetricSuper ℳ mul) : IsLieAdmissibleSuper ℳ mul := by
  refine ⟨hmul.isHomogeneous, fun i j k x y z hx hy hz ↦ ?_⟩
  rw [superJacobiatorHom_unnormSuperComm hmul.isHomogeneous hx hy hz,
    hmul.associator_swap z hx hy, hmul.associator_swap x hy hz, hmul.associator_swap y hz hx,
    smul_smul, smul_smul, smul_smul, koszulSign_comm k i]
  abel

variable {ℳ} in
/-- Every LSSA induces a `LieSuperalgebra R ℳ` structure via `unnormSuperComm ℳ mul`. -/
@[instance_reducible] def IsLeftSymmetricSuper.toLieSuperalgebra {mul : M →ₗ[R] M →ₗ[R] M}
    (hmul : IsLeftSymmetricSuper ℳ mul) : LieSuperalgebra R ℳ :=
  hmul.isLieAdmissibleSuper.toLieSuperalgebra

variable {ℳ} in
/-- The bracket of `IsLeftSymmetricSuper.toLieSuperalgebra` is `unnormSuperComm ℳ mul`. -/
theorem IsLeftSymmetricSuper.toLieSuperalgebra_bracket {mul : M →ₗ[R] M →ₗ[R] M}
    (hmul : IsLeftSymmetricSuper ℳ mul) :
    hmul.toLieSuperalgebra.bracket = unnormSuperComm ℳ mul := by rfl

variable {ℳ} in
theorem IsLeftSymmetricSuper.toLieSuperalgebra_bracket_apply_of_mem
    {mul : M →ₗ[R] M →ₗ[R] M} (hmul : IsLeftSymmetricSuper ℳ mul) {i j : ZMod 2} {x y : M}
    (hx : x ∈ ℳ i) (hy : y ∈ ℳ j) :
    hmul.toLieSuperalgebra.bracket x y = mul x y - koszulSign i j • mul y x := by
  rw [hmul.toLieSuperalgebra_bracket, unnormSuperComm_apply_of_mem ℳ mul hx hy]

end DecomposedLSSA
end LeftSymmetricSuper

/-! ### 2. Novikov Superalgebras and Lie Superalgebra Compatibility -/

section NovikovSuper
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable (ℳ : ZMod 2 → Submodule R M)

/-- A bilinear multiplication `mul` on `(M, ℳ)` is *right super-commutative* if
`(z · x) · y = (-1)^{ij} (z · y) · x` for `z : M`, `x ∈ ℳ i`, `y ∈ ℳ j`. -/
def IsRightSuperCommMul (mul : M →ₗ[R] M →ₗ[R] M) : Prop :=
  ∀ ⦃i j : ZMod 2⦄ (z : M) ⦃x y : M⦄, x ∈ ℳ i → y ∈ ℳ j →
    mul (mul z x) y = koszulSign i j • mul (mul z y) x

theorem isRightSuperCommMul_def (mul : M →ₗ[R] M →ₗ[R] M) :
    IsRightSuperCommMul ℳ mul = (∀ ⦃i j : ZMod 2⦄ (z : M) ⦃x y : M⦄, x ∈ ℳ i → y ∈ ℳ j →
      mul (mul z x) y = koszulSign i j • mul (mul z y) x) := by rfl

@[simp, grind =] theorem isRightSuperCommMul_iff {mul : M →ₗ[R] M →ₗ[R] M} :
    IsRightSuperCommMul ℳ mul ↔ ∀ (i j : ZMod 2) (z x y : M), x ∈ ℳ i → y ∈ ℳ j →
      mul (mul z x) y = koszulSign i j • mul (mul z y) x := by
  exact ⟨fun h _ _ z _ _ hx hy ↦ h z hx hy, fun h _ _ z _ _ hx hy ↦ h _ _ z _ _ hx hy⟩

/-- A *Novikov superalgebra* is a left-symmetric, right super-commutative superalgebra. -/
def IsNovikovSuper (mul : M →ₗ[R] M →ₗ[R] M) : Prop :=
  IsLeftSymmetricSuper ℳ mul ∧ IsRightSuperCommMul ℳ mul

theorem isNovikovSuper_def (mul : M →ₗ[R] M →ₗ[R] M) :
    IsNovikovSuper ℳ mul = (IsLeftSymmetricSuper ℳ mul ∧ IsRightSuperCommMul ℳ mul) := by rfl

@[simp, grind =] theorem isNovikovSuper_iff {mul : M →ₗ[R] M →ₗ[R] M} :
    IsNovikovSuper ℳ mul ↔ IsLeftSymmetricSuper ℳ mul ∧ IsRightSuperCommMul ℳ mul := by
  exact Iff.rfl

section NovikovAccessors
variable {ℳ} {mul : M →ₗ[R] M →ₗ[R] M}

/-- Right super-commutativity on homogeneous right factors. -/
theorem IsRightSuperCommMul.mul_right_comm (h : IsRightSuperCommMul ℳ mul) {i j : ZMod 2}
    (z : M) {x y : M} (hx : x ∈ ℳ i) (hy : y ∈ ℳ j) :
    mul (mul z x) y = koszulSign i j • mul (mul z y) x := h z hx hy

/-- Every Novikov superalgebra is left-symmetric. -/
theorem IsNovikovSuper.isLeftSymmetricSuper (h : IsNovikovSuper ℳ mul) :
    IsLeftSymmetricSuper ℳ mul := h.1

/-- Every Novikov superalgebra is right super-commutative. -/
theorem IsNovikovSuper.isRightSuperCommMul (h : IsNovikovSuper ℳ mul) :
    IsRightSuperCommMul ℳ mul := h.2

/-- Right super-commutativity identity of a Novikov superalgebra. -/
theorem IsNovikovSuper.mul_right_comm (h : IsNovikovSuper ℳ mul) {i j : ZMod 2} (z : M)
    {x y : M} (hx : x ∈ ℳ i) (hy : y ∈ ℳ j) :
    mul (mul z x) y = koszulSign i j • mul (mul z y) x := h.2 z hx hy

/-- Every associative supercommutative superalgebra is a Novikov superalgebra. -/
theorem IsAssociativeSuper.isNovikovSuper_of_isSuperCommutativeMul
    (hass : IsAssociativeSuper ℳ mul) (hcomm : IsSuperCommutativeMul ℳ mul) :
    IsNovikovSuper ℳ mul :=
  ⟨hass.isLeftSymmetricSuper, fun _ _ z _ _ hx hy ↦ by
    rw [hass.2 z _ _, hcomm.2 hx hy, map_units_smul, hass.2 z _ _]⟩

end NovikovAccessors
end NovikovSuper

section CompatibleLSSANovikov
variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]

/-- Compatible LSSA structure on a Lie superalgebra `(L, ℒ)`. -/
def IsCompatibleLSSA (mul : L →ₗ[R] L →ₗ[R] L) : Prop :=
  IsLeftSymmetricSuper ℒ mul ∧ unnormSuperComm ℒ mul = LieSuperalgebra.bracket ℒ

theorem isCompatibleLSSA_def (mul : L →ₗ[R] L →ₗ[R] L) :
    IsCompatibleLSSA ℒ mul =
      (IsLeftSymmetricSuper ℒ mul ∧ unnormSuperComm ℒ mul = LieSuperalgebra.bracket ℒ) := by rfl

@[simp, grind =] theorem isCompatibleLSSA_iff {mul : L →ₗ[R] L →ₗ[R] L} :
    IsCompatibleLSSA ℒ mul ↔
      IsLeftSymmetricSuper ℒ mul ∧ unnormSuperComm ℒ mul = LieSuperalgebra.bracket ℒ := by
  exact Iff.rfl

/-- Compatible Novikov structure on a Lie superalgebra `(L, ℒ)`. -/
def IsCompatibleNovikov (mul : L →ₗ[R] L →ₗ[R] L) : Prop :=
  IsNovikovSuper ℒ mul ∧ unnormSuperComm ℒ mul = LieSuperalgebra.bracket ℒ

theorem isCompatibleNovikov_def (mul : L →ₗ[R] L →ₗ[R] L) :
    IsCompatibleNovikov ℒ mul =
      (IsNovikovSuper ℒ mul ∧ unnormSuperComm ℒ mul = LieSuperalgebra.bracket ℒ) := by rfl

@[simp, grind =] theorem isCompatibleNovikov_iff {mul : L →ₗ[R] L →ₗ[R] L} :
    IsCompatibleNovikov ℒ mul ↔
      IsNovikovSuper ℒ mul ∧ unnormSuperComm ℒ mul = LieSuperalgebra.bracket ℒ := by
  exact Iff.rfl

section CompatAccessors
variable {ℒ} {mul : L →ₗ[R] L →ₗ[R] L}

/-- Underlying LSSA property of a compatible LSSA structure. -/
theorem IsCompatibleLSSA.isLeftSymmetricSuper (h : IsCompatibleLSSA ℒ mul) :
    IsLeftSymmetricSuper ℒ mul := h.1

/-- Bracket compatibility identity of a compatible LSSA structure. -/
theorem IsCompatibleLSSA.unnormSuperComm_eq_bracket (h : IsCompatibleLSSA ℒ mul) :
    unnormSuperComm ℒ mul = LieSuperalgebra.bracket ℒ := h.2

/-- Underlying Novikov property of a compatible Novikov structure. -/
theorem IsCompatibleNovikov.isNovikovSuper (h : IsCompatibleNovikov ℒ mul) :
    IsNovikovSuper ℒ mul := h.1

/-- Every compatible Novikov structure is a compatible LSSA structure. -/
theorem IsCompatibleNovikov.isCompatibleLSSA (h : IsCompatibleNovikov ℒ mul) :
    IsCompatibleLSSA ℒ mul := ⟨h.1.1, h.2⟩

end CompatAccessors
end CompatibleLSSANovikov

/-! ### 3. Balinsky–Novikov Superalgebras (BN Superalgebras) -/

section BalinskyNovikov
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable (ℳ : ZMod 2 → Submodule R M)

/-- An even `R`-bilinear multiplication `mul` on `(M, ℳ)` is a *Balinsky–Novikov superalgebra*
if it satisfies the Novikov identities on triples with at most one odd element, commutativity on
`ℳ 1 × ℳ 1`, and the three mixed-parity compatibility identities. -/
def IsBalinskyNovikovSuper (mul : M →ₗ[R] M →ₗ[R] M) : Prop :=
  IsHomogeneousBilinearMap ℳ 0 mul ∧
    (∀ ⦃i j k : ZMod 2⦄ ⦃x y z : M⦄,
      ¬(i = 1 ∧ j = 1) → ¬(i = 1 ∧ k = 1) → ¬(j = 1 ∧ k = 1) →
      x ∈ ℳ i → y ∈ ℳ j → z ∈ ℳ k →
      LinearMap.mulAssociator mul x y z = LinearMap.mulAssociator mul y x z ∧
        mul (mul x y) z = mul (mul x z) y) ∧
    (∀ ⦃x y : M⦄, x ∈ ℳ 1 → y ∈ ℳ 1 → mul x y = mul y x) ∧
    (∀ ⦃x y z : M⦄, x ∈ ℳ 1 → y ∈ ℳ 1 → z ∈ ℳ 0 → mul (mul x y) z = mul (mul x z) y) ∧
    (∀ ⦃x y z : M⦄, x ∈ ℳ 0 → y ∈ ℳ 1 → z ∈ ℳ 1 →
      mul x (mul y z) = mul (mul x y) z + mul y (mul x z)) ∧
    (∀ ⦃x y z : M⦄, x ∈ ℳ 1 → y ∈ ℳ 1 → z ∈ ℳ 1 →
      mul x (mul y z) = mul (mul x y) z + mul (mul x z) y)

theorem isBalinskyNovikovSuper_def (mul : M →ₗ[R] M →ₗ[R] M) :
    IsBalinskyNovikovSuper ℳ mul = (IsHomogeneousBilinearMap ℳ 0 mul ∧
      (∀ ⦃i j k : ZMod 2⦄ ⦃x y z : M⦄,
        ¬(i = 1 ∧ j = 1) → ¬(i = 1 ∧ k = 1) → ¬(j = 1 ∧ k = 1) →
        x ∈ ℳ i → y ∈ ℳ j → z ∈ ℳ k →
        LinearMap.mulAssociator mul x y z = LinearMap.mulAssociator mul y x z ∧
          mul (mul x y) z = mul (mul x z) y) ∧
      (∀ ⦃x y : M⦄, x ∈ ℳ 1 → y ∈ ℳ 1 → mul x y = mul y x) ∧
      (∀ ⦃x y z : M⦄, x ∈ ℳ 1 → y ∈ ℳ 1 → z ∈ ℳ 0 → mul (mul x y) z = mul (mul x z) y) ∧
      (∀ ⦃x y z : M⦄, x ∈ ℳ 0 → y ∈ ℳ 1 → z ∈ ℳ 1 →
        mul x (mul y z) = mul (mul x y) z + mul y (mul x z)) ∧
      (∀ ⦃x y z : M⦄, x ∈ ℳ 1 → y ∈ ℳ 1 → z ∈ ℳ 1 →
        mul x (mul y z) = mul (mul x y) z + mul (mul x z) y)) := by rfl

@[simp, grind =] theorem isBalinskyNovikovSuper_iff {mul : M →ₗ[R] M →ₗ[R] M} :
    IsBalinskyNovikovSuper ℳ mul ↔ IsHomogeneousBilinearMap ℳ 0 mul ∧
      (∀ (i j k : ZMod 2) (x y z : M),
        ¬(i = 1 ∧ j = 1) → ¬(i = 1 ∧ k = 1) → ¬(j = 1 ∧ k = 1) →
        x ∈ ℳ i → y ∈ ℳ j → z ∈ ℳ k →
        LinearMap.mulAssociator mul x y z = LinearMap.mulAssociator mul y x z ∧
          mul (mul x y) z = mul (mul x z) y) ∧
      (∀ (x y : M), x ∈ ℳ 1 → y ∈ ℳ 1 → mul x y = mul y x) ∧
      (∀ (x y z : M), x ∈ ℳ 1 → y ∈ ℳ 1 → z ∈ ℳ 0 → mul (mul x y) z = mul (mul x z) y) ∧
      (∀ (x y z : M), x ∈ ℳ 0 → y ∈ ℳ 1 → z ∈ ℳ 1 →
        mul x (mul y z) = mul (mul x y) z + mul y (mul x z)) ∧
      (∀ (x y z : M), x ∈ ℳ 1 → y ∈ ℳ 1 → z ∈ ℳ 1 →
        mul x (mul y z) = mul (mul x y) z + mul (mul x z) y) := by
  exact ⟨fun ⟨h0, h1, h2, h3a, h3b, h3c⟩ ↦
      ⟨h0, fun _ _ _ _ _ _ hij hik hjk hx hy hz ↦ h1 hij hik hjk hx hy hz,
       fun _ _ hx hy ↦ h2 hx hy, fun _ _ _ hx hy hz ↦ h3a hx hy hz,
       fun _ _ _ hx hy hz ↦ h3b hx hy hz, fun _ _ _ hx hy hz ↦ h3c hx hy hz⟩,
    fun ⟨h0, h1, h2, h3a, h3b, h3c⟩ ↦
      ⟨h0, fun _ _ _ _ _ _ hij hik hjk hx hy hz ↦ h1 _ _ _ _ _ _ hij hik hjk hx hy hz,
       fun _ _ hx hy ↦ h2 _ _ hx hy, fun _ _ _ hx hy hz ↦ h3a _ _ _ hx hy hz,
       fun _ _ _ hx hy hz ↦ h3b _ _ _ hx hy hz, fun _ _ _ hx hy hz ↦ h3c _ _ _ hx hy hz⟩⟩

section BNAccessors
variable {ℳ} {mul : M →ₗ[R] M →ₗ[R] M}

/-- A Balinsky–Novikov superalgebra multiplication is homogeneous of degree `0`. -/
theorem IsBalinskyNovikovSuper.isHomogeneous (h : IsBalinskyNovikovSuper ℳ mul) :
    IsHomogeneousBilinearMap ℳ 0 mul := h.1

/-- Associator symmetry on homogeneous triples with at most one odd element. -/
theorem IsBalinskyNovikovSuper.associator_swap_of_atMostOneOdd
    (h : IsBalinskyNovikovSuper ℳ mul) {i j k : ZMod 2} {x y z : M}
    (hij : ¬(i = 1 ∧ j = 1)) (hik : ¬(i = 1 ∧ k = 1)) (hjk : ¬(j = 1 ∧ k = 1))
    (hx : x ∈ ℳ i) (hy : y ∈ ℳ j) (hz : z ∈ ℳ k) :
    LinearMap.mulAssociator mul x y z = LinearMap.mulAssociator mul y x z :=
  (h.2.1 hij hik hjk hx hy hz).1

/-- Right commutativity on homogeneous triples with at most one odd element. -/
theorem IsBalinskyNovikovSuper.mul_right_comm_of_atMostOneOdd
    (h : IsBalinskyNovikovSuper ℳ mul) {i j k : ZMod 2} {x y z : M}
    (hij : ¬(i = 1 ∧ j = 1)) (hik : ¬(i = 1 ∧ k = 1)) (hjk : ¬(j = 1 ∧ k = 1))
    (hx : x ∈ ℳ i) (hy : y ∈ ℳ j) (hz : z ∈ ℳ k) :
    mul (mul x y) z = mul (mul x z) y := (h.2.1 hij hik hjk hx hy hz).2

/-- Commutativity of a Balinsky–Novikov product on odd elements. -/
theorem IsBalinskyNovikovSuper.mul_comm_odd (h : IsBalinskyNovikovSuper ℳ mul)
    {x y : M} (hx : x ∈ ℳ 1) (hy : y ∈ ℳ 1) : mul x y = mul y x := h.2.2.1 hx hy

/-- Mixed odd-odd-even right commutativity `(x · y) · z = (x · z) · y`. -/
theorem IsBalinskyNovikovSuper.mul_right_comm_odd_odd_even (h : IsBalinskyNovikovSuper ℳ mul)
    {x y z : M} (hx : x ∈ ℳ 1) (hy : y ∈ ℳ 1) (hz : z ∈ ℳ 0) :
    mul (mul x y) z = mul (mul x z) y := h.2.2.2.1 hx hy hz

/-- Mixed even-odd-odd derivation identity `x · (y · z) = (x · y) · z + y · (x · z)`. -/
theorem IsBalinskyNovikovSuper.mul_even_odd_odd (h : IsBalinskyNovikovSuper ℳ mul)
    {x y z : M} (hx : x ∈ ℳ 0) (hy : y ∈ ℳ 1) (hz : z ∈ ℳ 1) :
    mul x (mul y z) = mul (mul x y) z + mul y (mul x z) := h.2.2.2.2.1 hx hy hz

/-- Odd-odd-odd compatibility identity `x · (y · z) = (x · y) · z + (x · z) · y`. -/
theorem IsBalinskyNovikovSuper.mul_odd_odd_odd (h : IsBalinskyNovikovSuper ℳ mul)
    {x y z : M} (hx : x ∈ ℳ 1) (hy : y ∈ ℳ 1) (hz : z ∈ ℳ 1) :
    mul x (mul y z) = mul (mul x y) z + mul (mul x z) y := h.2.2.2.2.2 hx hy hz

end BNAccessors

private lemma superJacobiatorHom_cycle {i j k : ZMod 2} (br : M →ₗ[R] M →ₗ[R] M) (x y z : M) :
    superJacobiatorHom i j k br x y z = superJacobiatorHom j k i br y z x := by
  simp only [superJacobiatorHom_apply, koszulSign_comm k i, koszulSign_comm j i]; abel

section BNBracket
variable [Invertible (2 : R)] [DirectSum.Decomposition ℳ]

/-- Balinsky–Novikov superbracket associated with `mul` when `2` is invertible. -/
def bnBracket (mul : M →ₗ[R] M →ₗ[R] M) : M →ₗ[R] M →ₗ[R] M :=
  LinearMap.mk₂ R
    (fun x y ↦ (mul (proj ℳ 0 x) (proj ℳ 0 y) - mul (proj ℳ 0 y) (proj ℳ 0 x)) +
      (mul (proj ℳ 0 x) (proj ℳ 1 y) - ⅟(2 : R) • mul (proj ℳ 1 y) (proj ℳ 0 x)) +
      (⅟(2 : R) • mul (proj ℳ 1 x) (proj ℳ 0 y) - mul (proj ℳ 0 y) (proj ℳ 1 x)) +
      mul (proj ℳ 1 x) (proj ℳ 1 y))
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply, smul_add]; abel)
    (fun _ _ _ ↦ by
      simp only [map_smul, LinearMap.smul_apply, smul_add, smul_sub, smul_comm _ (⅟(2 : R))])
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply, smul_add]; abel)
    (fun _ _ _ ↦ by
      simp only [map_smul, LinearMap.smul_apply, smul_add, smul_sub, smul_comm _ (⅟(2 : R))])

theorem bnBracket_def (mul : M →ₗ[R] M →ₗ[R] M) :
    bnBracket ℳ mul = LinearMap.mk₂ R
      (fun x y ↦ (mul (proj ℳ 0 x) (proj ℳ 0 y) - mul (proj ℳ 0 y) (proj ℳ 0 x)) +
        (mul (proj ℳ 0 x) (proj ℳ 1 y) - ⅟(2 : R) • mul (proj ℳ 1 y) (proj ℳ 0 x)) +
        (⅟(2 : R) • mul (proj ℳ 1 x) (proj ℳ 0 y) - mul (proj ℳ 0 y) (proj ℳ 1 x)) +
        mul (proj ℳ 1 x) (proj ℳ 1 y))
      (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply, smul_add]; abel)
      (fun _ _ _ ↦ by
        simp only [map_smul, LinearMap.smul_apply, smul_add, smul_sub, smul_comm _ (⅟(2 : R))])
      (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply, smul_add]; abel)
      (fun _ _ _ ↦ by
        simp only [map_smul, LinearMap.smul_apply, smul_add, smul_sub, smul_comm _ (⅟(2 : R))]) :=
  by rfl

/-- Pointwise projection formula for `bnBracket ℳ mul`. -/
theorem bnBracket_apply (mul : M →ₗ[R] M →ₗ[R] M) (x y : M) :
    bnBracket ℳ mul x y = (mul (proj ℳ 0 x) (proj ℳ 0 y) - mul (proj ℳ 0 y) (proj ℳ 0 x)) +
      (mul (proj ℳ 0 x) (proj ℳ 1 y) - ⅟(2 : R) • mul (proj ℳ 1 y) (proj ℳ 0 x)) +
      (⅟(2 : R) • mul (proj ℳ 1 x) (proj ℳ 0 y) - mul (proj ℳ 0 y) (proj ℳ 1 x)) +
      mul (proj ℳ 1 x) (proj ℳ 1 y) := by rfl

@[simp, grind =] theorem bnBracket_apply_zero_zero (mul : M →ₗ[R] M →ₗ[R] M) {x y : M}
    (hx : x ∈ ℳ 0) (hy : y ∈ ℳ 0) : bnBracket ℳ mul x y = mul x y - mul y x := by
  simp [bnBracket_apply, proj_of_mem_same ℳ hx, proj_of_mem_same ℳ hy,
    proj_of_mem_ne ℳ hx zmod2_zero_ne_one, proj_of_mem_ne ℳ hy zmod2_zero_ne_one]

@[simp, grind =] theorem bnBracket_apply_zero_one (mul : M →ₗ[R] M →ₗ[R] M) {x y : M}
    (hx : x ∈ ℳ 0) (hy : y ∈ ℳ 1) : bnBracket ℳ mul x y = mul x y - ⅟(2 : R) • mul y x := by
  simp [bnBracket_apply, proj_of_mem_same ℳ hx, proj_of_mem_same ℳ hy,
    proj_of_mem_ne ℳ hx zmod2_zero_ne_one, proj_of_mem_ne ℳ hy zmod2_one_ne_zero]

@[simp, grind =] theorem bnBracket_apply_one_zero (mul : M →ₗ[R] M →ₗ[R] M) {x y : M}
    (hx : x ∈ ℳ 1) (hy : y ∈ ℳ 0) : bnBracket ℳ mul x y = ⅟(2 : R) • mul x y - mul y x := by
  simp [bnBracket_apply, proj_of_mem_same ℳ hx, proj_of_mem_same ℳ hy,
    proj_of_mem_ne ℳ hx zmod2_one_ne_zero, proj_of_mem_ne ℳ hy zmod2_zero_ne_one]

@[simp, grind =] theorem bnBracket_apply_one_one (mul : M →ₗ[R] M →ₗ[R] M) {x y : M}
    (hx : x ∈ ℳ 1) (hy : y ∈ ℳ 1) : bnBracket ℳ mul x y = mul x y := by
  simp [bnBracket_apply, proj_of_mem_same ℳ hx, proj_of_mem_same ℳ hy,
    proj_of_mem_ne ℳ hx zmod2_one_ne_zero, proj_of_mem_ne ℳ hy zmod2_one_ne_zero]

/-- If `mul` is even, then `bnBracket ℳ mul` is even. -/
theorem isHomogeneousBilinearMap_bnBracket {mul : M →ₗ[R] M →ₗ[R] M}
    (hmul : IsHomogeneousBilinearMap ℳ 0 mul) : IsHomogeneousBilinearMap ℳ 0 (bnBracket ℳ mul) := by
  intro i j x y hx hy
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
  · rw [bnBracket_apply_zero_zero ℳ mul hx hy]; exact sub_mem (hmul hx hy) (hmul hy hx)
  · rw [bnBracket_apply_zero_one ℳ mul hx hy]
    exact sub_mem (hmul hx hy) (Submodule.smul_mem _ _ (by simpa [add_comm] using hmul hy hx))
  · rw [bnBracket_apply_one_zero ℳ mul hx hy]
    exact sub_mem (Submodule.smul_mem _ _ (hmul hx hy)) (by simpa [add_comm] using hmul hy hx)
  · rw [bnBracket_apply_one_one ℳ mul hx hy]; exact hmul hx hy

/-- If `mul` is symmetric on `ℳ 1 × ℳ 1`, then `bnBracket ℳ mul` is super-skew-symmetric. -/
theorem isSuperSkewBilin_bnBracket {mul : M →ₗ[R] M →ₗ[R] M}
    (hodd : ∀ ⦃x y : M⦄, x ∈ ℳ 1 → y ∈ ℳ 1 → mul x y = mul y x) :
    IsSuperSkewBilin ℳ (bnBracket ℳ mul) := by
  intro i j x y hx hy
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
  · rw [bnBracket_apply_zero_zero ℳ mul hx hy, bnBracket_apply_zero_zero ℳ mul hy hx,
      koszulSign_zero_left, one_smul, neg_sub]
  · rw [bnBracket_apply_zero_one ℳ mul hx hy, bnBracket_apply_one_zero ℳ mul hy hx,
      koszulSign_zero_left, one_smul, neg_sub]
  · rw [bnBracket_apply_one_zero ℳ mul hx hy, bnBracket_apply_zero_one ℳ mul hy hx,
      koszulSign_zero_right, one_smul, neg_sub]
  · rw [bnBracket_apply_one_one ℳ mul hx hy, bnBracket_apply_one_one ℳ mul hy hx,
      koszulSign_one_one, Units.neg_smul, one_smul, neg_neg, hodd hx hy]

private lemma bn_jacobi_000 {mul : M →ₗ[R] M →ₗ[R] M} (hbn : IsBalinskyNovikovSuper ℳ mul)
    {x y z : M} (hx : x ∈ ℳ 0) (hy : y ∈ ℳ 0) (hz : z ∈ ℳ 0) :
    superJacobiatorHom 0 0 0 (bnBracket ℳ mul) x y z = 0 := by
  have hev := isHomogeneousBilinearMap_bnBracket ℳ hbn.isHomogeneous
  have h1 := sub_eq_zero.mpr <|
    hbn.associator_swap_of_atMostOneOdd (by decide) (by decide) (by decide) hx hy hz
  have h2 := sub_eq_zero.mpr <|
    hbn.associator_swap_of_atMostOneOdd (by decide) (by decide) (by decide) hy hz hx
  have h3 := sub_eq_zero.mpr <|
    hbn.associator_swap_of_atMostOneOdd (by decide) (by decide) (by decide) hz hx hy
  simp only [LinearMap.mulAssociator_apply] at h1 h2 h3
  have hxy : bnBracket ℳ mul x y ∈ ℳ 0 := by simpa using hev hx hy
  have hyz : bnBracket ℳ mul y z ∈ ℳ 0 := by simpa using hev hy hz
  have hzx : bnBracket ℳ mul z x ∈ ℳ 0 := by simpa using hev hz hx
  rw [superJacobiatorHom_apply,
    bnBracket_apply_zero_zero ℳ mul (x := bnBracket ℳ mul x y) (y := z) hxy hz,
    bnBracket_apply_zero_zero ℳ mul (x := bnBracket ℳ mul y z) (y := x) hyz hx,
    bnBracket_apply_zero_zero ℳ mul (x := bnBracket ℳ mul z x) (y := y) hzx hy,
    bnBracket_apply_zero_zero ℳ mul hx hy, bnBracket_apply_zero_zero ℳ mul hy hz,
    bnBracket_apply_zero_zero ℳ mul hz hx]
  simp only [koszulSign_zero_left, one_smul, map_sub, LinearMap.sub_apply]
  calc _ = (mul (mul x y) z - mul x (mul y z) - (mul (mul y x) z - mul y (mul x z))) +
        (mul (mul y z) x - mul y (mul z x) - (mul (mul z y) x - mul z (mul y x))) +
        (mul (mul z x) y - mul z (mul x y) - (mul (mul x z) y - mul x (mul z y))) := by abel
    _ = 0 := by rw [h1, h2, h3, add_zero, add_zero]

private lemma bn_jacobi_001 {mul : M →ₗ[R] M →ₗ[R] M} (hbn : IsBalinskyNovikovSuper ℳ mul)
    {x y z : M} (hx : x ∈ ℳ 0) (hy : y ∈ ℳ 0) (hz : z ∈ ℳ 1) :
    superJacobiatorHom 0 0 1 (bnBracket ℳ mul) x y z = 0 := by
  have hev := isHomogeneousBilinearMap_bnBracket ℳ hbn.isHomogeneous
  rw [superJacobiatorHom_eq_jacobi_diff_of_isSuperSkew hev
    (isSuperSkewBilin_bnBracket ℳ hbn.2.2.1) hx hy hz]
  simp only [koszulSign_zero_left, one_smul]
  have hxy : bnBracket ℳ mul x y ∈ ℳ 0 := by simpa using hev hx hy
  have hyz : bnBracket ℳ mul y z ∈ ℳ 1 := by simpa using hev hy hz
  have hxz : bnBracket ℳ mul x z ∈ ℳ 1 := by simpa using hev hx hz
  rw [bnBracket_apply_zero_one ℳ mul (x := bnBracket ℳ mul x y) (y := z) hxy hz,
    bnBracket_apply_zero_one ℳ mul (x := x) (y := bnBracket ℳ mul y z) hx hyz,
    bnBracket_apply_zero_one ℳ mul (x := y) (y := bnBracket ℳ mul x z) hy hxz,
    bnBracket_apply_zero_zero ℳ mul hx hy, bnBracket_apply_zero_one ℳ mul hy hz,
    bnBracket_apply_zero_one ℳ mul hx hz]
  simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_sub]
  have ha1 := sub_eq_zero.mpr <|
    hbn.associator_swap_of_atMostOneOdd (by decide) (by decide) (by decide) hx hy hz
  have ha2 := hbn.associator_swap_of_atMostOneOdd (by decide) (by decide) (by decide) hz hx hy
  have ha3 := hbn.associator_swap_of_atMostOneOdd (by decide) (by decide) (by decide) hz hy hx
  have hr := hbn.mul_right_comm_of_atMostOneOdd (by decide) (by decide) (by decide) hz hx hy
  simp only [LinearMap.mulAssociator_apply] at ha1 ha2 ha3
  have hmid : (mul (mul x z) y - mul x (mul z y)) - (mul (mul y z) x - mul y (mul z x)) +
      (mul z (mul x y) - mul z (mul y x)) = 0 := by
    rw [← ha2, ← ha3]
    calc _ = mul (mul z x) y - mul (mul z y) x := by abel
      _ = 0 := sub_eq_zero.mpr hr
  have hc1 := congrArg (⅟(2 : R) • ·) hmid
  have hc2 : ⅟(2 : R) • ⅟(2 : R) • (mul (mul z y) x - mul (mul z x) y) = 0 := by
    rw [hr, sub_self, smul_zero, smul_zero]
  simp only [smul_add, smul_sub, smul_zero] at hc1 hc2
  calc _ = ((mul (mul x y) z - mul x (mul y z)) - (mul (mul y x) z - mul y (mul x z))) -
        ((⅟(2 : R) • mul (mul x z) y - ⅟(2 : R) • mul x (mul z y)) -
          (⅟(2 : R) • mul (mul y z) x - ⅟(2 : R) • mul y (mul z x)) +
          (⅟(2 : R) • mul z (mul x y) - ⅟(2 : R) • mul z (mul y x))) -
        (⅟(2 : R) • ⅟(2 : R) • mul (mul z y) x - ⅟(2 : R) • ⅟(2 : R) • mul (mul z x) y) := by
          abel
    _ = 0 := by rw [ha1, hc1, hc2, sub_zero, sub_zero]

private lemma bn_jacobi_011 {mul : M →ₗ[R] M →ₗ[R] M} (hbn : IsBalinskyNovikovSuper ℳ mul)
    {x y z : M} (hx : x ∈ ℳ 0) (hy : y ∈ ℳ 1) (hz : z ∈ ℳ 1) :
    superJacobiatorHom 0 1 1 (bnBracket ℳ mul) x y z = 0 := by
  have hev := isHomogeneousBilinearMap_bnBracket ℳ hbn.isHomogeneous
  rw [superJacobiatorHom_eq_jacobi_diff_of_isSuperSkew hev
    (isSuperSkewBilin_bnBracket ℳ hbn.2.2.1) hx hy hz]
  simp only [koszulSign_zero_left, one_smul]
  have hxy : bnBracket ℳ mul x y ∈ ℳ 1 := by simpa using hev hx hy
  have hyz : bnBracket ℳ mul y z ∈ ℳ 0 := by simpa [zmod2_one_add_one] using hev hy hz
  have hxz : bnBracket ℳ mul x z ∈ ℳ 1 := by simpa using hev hx hz
  rw [bnBracket_apply_one_one ℳ mul (x := bnBracket ℳ mul x y) (y := z) hxy hz,
    bnBracket_apply_zero_zero ℳ mul (x := x) (y := bnBracket ℳ mul y z) hx hyz,
    bnBracket_apply_one_one ℳ mul (x := y) (y := bnBracket ℳ mul x z) hy hxz,
    bnBracket_apply_zero_one ℳ mul hx hy, bnBracket_apply_one_one ℳ mul hy hz,
    bnBracket_apply_zero_one ℳ mul hx hz]
  simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply]
  have h3a₂ : mul y (mul z x) = mul (mul y z) x := by
    rw [hbn.mul_comm_odd hy (by simpa using hbn.isHomogeneous hz hx),
      ← hbn.mul_right_comm_odd_odd_even hz hy hx, hbn.mul_comm_odd hz hy]
  rw [hbn.mul_even_odd_odd hx hy hz, ← hbn.mul_right_comm_odd_odd_even hy hz hx, h3a₂]
  have hhalf : ⅟(2 : R) • mul (mul y z) x + ⅟(2 : R) • mul (mul y z) x = mul (mul y z) x := by
    rw [← add_smul, invOf_two_add_invOf_two, one_smul]
  calc _ = mul (mul y z) x - (⅟(2 : R) • mul (mul y z) x + ⅟(2 : R) • mul (mul y z) x) := by abel
    _ = 0 := by rw [hhalf, sub_self]

private lemma bn_jacobi_111 {mul : M →ₗ[R] M →ₗ[R] M} (hbn : IsBalinskyNovikovSuper ℳ mul)
    {x y z : M} (hx : x ∈ ℳ 1) (hy : y ∈ ℳ 1) (hz : z ∈ ℳ 1) :
    superJacobiatorHom 1 1 1 (bnBracket ℳ mul) x y z = 0 := by
  have hev := isHomogeneousBilinearMap_bnBracket ℳ hbn.isHomogeneous
  have hxy : bnBracket ℳ mul x y ∈ ℳ 0 := by simpa [zmod2_one_add_one] using hev hx hy
  have hyz : bnBracket ℳ mul y z ∈ ℳ 0 := by simpa [zmod2_one_add_one] using hev hy hz
  have hzx : bnBracket ℳ mul z x ∈ ℳ 0 := by simpa [zmod2_one_add_one] using hev hz hx
  rw [superJacobiatorHom_apply,
    bnBracket_apply_zero_one ℳ mul (x := bnBracket ℳ mul x y) (y := z) hxy hz,
    bnBracket_apply_zero_one ℳ mul (x := bnBracket ℳ mul y z) (y := x) hyz hx,
    bnBracket_apply_zero_one ℳ mul (x := bnBracket ℳ mul z x) (y := y) hzx hy,
    bnBracket_apply_one_one ℳ mul hx hy, bnBracket_apply_one_one ℳ mul hy hz,
    bnBracket_apply_one_one ℳ mul hz hx]
  simp only [koszulSign_one_one, Units.neg_smul, one_smul,
    hbn.mul_odd_odd_odd hz hx hy, hbn.mul_odd_odd_odd hx hy hz, hbn.mul_odd_odd_odd hy hz hx,
    hbn.mul_comm_odd hz hy, hbn.mul_comm_odd hx hz, hbn.mul_comm_odd hy hx, smul_add]
  have hhalf : ∀ w : M, ⅟(2 : R) • w + ⅟(2 : R) • w = w := fun w ↦ by
    rw [← add_smul, invOf_two_add_invOf_two, one_smul]
  calc _ = (⅟(2 : R) • mul (mul x y) z + ⅟(2 : R) • mul (mul x y) z - mul (mul x y) z) +
        (⅟(2 : R) • mul (mul y z) x + ⅟(2 : R) • mul (mul y z) x - mul (mul y z) x) +
        (⅟(2 : R) • mul (mul z x) y + ⅟(2 : R) • mul (mul z x) y - mul (mul z x) y) := by abel
    _ = 0 := by rw [hhalf, hhalf, hhalf, sub_self, sub_self, sub_self, add_zero, add_zero]

variable {ℳ} in
/-- Every Balinsky–Novikov superalgebra over a commutative ring with `2` invertible defines a
`LieSuperalgebra R ℳ` structure with superbracket `bnBracket ℳ mul`. -/
@[instance_reducible] def IsBalinskyNovikovSuper.toLieSuperalgebra {mul : M →ₗ[R] M →ₗ[R] M}
    (hbn : IsBalinskyNovikovSuper ℳ mul) : LieSuperalgebra R ℳ where
  bracket := bnBracket ℳ mul
  bracket_mem_grading {i j x y} hx hy := by
    simpa only [add_zero] using isHomogeneousBilinearMap_bnBracket ℳ hbn.isHomogeneous hx hy
  bracket_skew {i j x y} hx hy := isSuperSkewBilin_bnBracket ℳ hbn.2.2.1 hx hy
  bracket_jacobi {i j x y} z hx hy := by
    have hjac : ∀ {p q r : ZMod 2} {a b c : M}, a ∈ ℳ p → b ∈ ℳ q → c ∈ ℳ r →
        superJacobiatorHom p q r (bnBracket ℳ mul) a b c = 0 := fun {p q r a b c} ha hb hc ↦ by
      rcases eq_zero_or_eq_one p with rfl | rfl <;>
        rcases eq_zero_or_eq_one q with rfl | rfl <;>
        rcases eq_zero_or_eq_one r with rfl | rfl
      · exact bn_jacobi_000 ℳ hbn ha hb hc
      · exact bn_jacobi_001 ℳ hbn ha hb hc
      · rw [superJacobiatorHom_cycle, superJacobiatorHom_cycle]; exact bn_jacobi_001 ℳ hbn hc ha hb
      · exact bn_jacobi_011 ℳ hbn ha hb hc
      · rw [superJacobiatorHom_cycle]; exact bn_jacobi_001 ℳ hbn hb hc ha
      · rw [superJacobiatorHom_cycle]; exact bn_jacobi_011 ℳ hbn hb hc ha
      · rw [superJacobiatorHom_cycle, superJacobiatorHom_cycle]; exact bn_jacobi_011 ℳ hbn hc ha hb
      · exact bn_jacobi_111 ℳ hbn ha hb hc
    have hhom : ∀ {k : ZMod 2} {w : M}, w ∈ ℳ k →
        bnBracket ℳ mul x (bnBracket ℳ mul y w) = bnBracket ℳ mul (bnBracket ℳ mul x y) w +
          koszulSign i j • bnBracket ℳ mul y (bnBracket ℳ mul x w) := fun {k w} hw ↦ by
      have hj := (congrArg (koszulSign i k • ·) (superJacobiatorHom_eq_jacobi_diff_of_isSuperSkew
        (isHomogeneousBilinearMap_bnBracket ℳ hbn.isHomogeneous)
        (isSuperSkewBilin_bnBracket ℳ hbn.2.2.1) hx hy hw)).symm
      rw [hjac hx hy hw, smul_zero, smul_smul, koszulSign_mul_self, one_smul] at hj
      exact (sub_eq_zero.mp (by rw [← hj]; abel)).symm
    rw [← proj_zero_add_proj_one ℳ z]
    simp only [map_add, smul_add, hhom (proj_mem ℳ 0 z), hhom (proj_mem ℳ 1 z)]
    abel

variable {ℳ} in
@[simp] theorem IsBalinskyNovikovSuper.toLieSuperalgebra_bracket
    {mul : M →ₗ[R] M →ₗ[R] M} (hbn : IsBalinskyNovikovSuper ℳ mul) :
    hbn.toLieSuperalgebra.bracket = bnBracket ℳ mul := by rfl

end BNBracket

section CompatibleBN
variable {L : Type*} [AddCommGroup L] [Module R L] [Invertible (2 : R)]
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]

/-- Compatible Balinsky–Novikov structure on a Lie superalgebra `(L, ℒ)`. -/
def IsCompatibleBalinskyNovikov (mul : L →ₗ[R] L →ₗ[R] L) : Prop :=
  IsBalinskyNovikovSuper ℒ mul ∧ bnBracket ℒ mul = LieSuperalgebra.bracket ℒ

theorem isCompatibleBalinskyNovikov_def (mul : L →ₗ[R] L →ₗ[R] L) :
    IsCompatibleBalinskyNovikov ℒ mul =
      (IsBalinskyNovikovSuper ℒ mul ∧ bnBracket ℒ mul = LieSuperalgebra.bracket ℒ) := by rfl

@[simp, grind =] theorem isCompatibleBalinskyNovikov_iff {mul : L →ₗ[R] L →ₗ[R] L} :
    IsCompatibleBalinskyNovikov ℒ mul ↔
      IsBalinskyNovikovSuper ℒ mul ∧ bnBracket ℒ mul = LieSuperalgebra.bracket ℒ := by
  exact Iff.rfl

variable {ℒ} in
/-- Underlying Balinsky–Novikov property of a compatible BN structure. -/
theorem IsCompatibleBalinskyNovikov.isBalinskyNovikovSuper {mul : L →ₗ[R] L →ₗ[R] L}
    (h : IsCompatibleBalinskyNovikov ℒ mul) : IsBalinskyNovikovSuper ℒ mul := h.1

variable {ℒ} in
/-- Bracket compatibility identity of a compatible BN structure. -/
theorem IsCompatibleBalinskyNovikov.bnBracket_eq_bracket {mul : L →ₗ[R] L →ₗ[R] L}
    (h : IsCompatibleBalinskyNovikov ℒ mul) : bnBracket ℒ mul = LieSuperalgebra.bracket ℒ := h.2

end CompatibleBN
end BalinskyNovikov

/-! ### 4. Homogeneous Basis Criteria -/

section BasisCriteria
variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ]

private lemma mem_eq_sum_filter_basis (b : Module.Basis ι R M) (p : ι → ZMod 2)
    (hb : ∀ a, b a ∈ ℳ (p a)) {i : ZMod 2} {x : M} (hx : x ∈ ℳ i) :
    x = ∑ a ∈ (b.repr x).support with p a = i, b.repr x a • b a := by
  have hsum : ∑ a ∈ (b.repr x).support, b.repr x a • b a = x := by
    simpa only [Finsupp.linearCombination_apply, Finsupp.sum] using b.linearCombination_repr x
  calc x = proj ℳ i x := (proj_of_mem_same ℳ hx).symm
    _ = proj ℳ i (∑ a ∈ (b.repr x).support, b.repr x a • b a) := by rw [hsum]
    _ = ∑ a ∈ (b.repr x).support, b.repr x a • proj ℳ i (b a) := by
          rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ map_smul _ _ _
    _ = ∑ a ∈ (b.repr x).support, if p a = i then b.repr x a • b a else 0 :=
          Finset.sum_congr rfl fun a _ ↦ by
            split_ifs with h
            · rw [proj_of_mem_same ℳ (h ▸ hb a)]
            · rw [proj_of_mem_ne ℳ (hb a) h, smul_zero]
    _ = ∑ a ∈ (b.repr x).support with p a = i, b.repr x a • b a := by rw [Finset.sum_filter]

private lemma eq_of_basis_mem {N : Type*} [AddCommGroup N] [Module R N]
    (b : Module.Basis ι R M) (p : ι → ZMod 2) (hb : ∀ a, b a ∈ ℳ (p a))
    {i : ZMod 2} (f g : M →ₗ[R] N) (h : ∀ a, p a = i → f (b a) = g (b a))
    {x : M} (hx : x ∈ ℳ i) : f x = g x := by
  rw [mem_eq_sum_filter_basis ℳ b p hb hx, map_sum, map_sum]
  exact Finset.sum_congr rfl fun a ha ↦ by rw [map_smul, map_smul, h a (Finset.mem_filter.mp ha).2]

private lemma eq_of_basis_all {N : Type*} [AddCommGroup N] [Module R N]
    (b : Module.Basis ι R M) (f g : M →ₗ[R] N) (h : ∀ a, f (b a) = g (b a)) (x : M) :
    f x = g x := by
  have hsum : ∑ a ∈ (b.repr x).support, b.repr x a • b a = x := by
    simpa only [Finsupp.linearCombination_apply, Finsupp.sum] using b.linearCombination_repr x
  rw [← hsum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [map_smul, map_smul, h a]

private def mulLeft₃ (mul : M →ₗ[R] M →ₗ[R] M) : M →ₗ[R] M →ₗ[R] M →ₗ[R] M :=
  LinearMap.mk₂ R (fun x y ↦ mul (mul x y))
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)

private def mulRight₃ (mul : M →ₗ[R] M →ₗ[R] M) : M →ₗ[R] M →ₗ[R] M →ₗ[R] M :=
  LinearMap.mk₂ R (fun x y ↦ (mul x).comp (mul y))
    (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp)
    (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp)

private def mulAssoc₃ (mul : M →ₗ[R] M →ₗ[R] M) : M →ₗ[R] M →ₗ[R] M →ₗ[R] M :=
  mulLeft₃ mul - mulRight₃ mul

private lemma mulAssoc₃_apply (mul : M →ₗ[R] M →ₗ[R] M) (x y z : M) :
    mulAssoc₃ mul x y z = LinearMap.mulAssociator mul x y z := rfl

private def mulSwap23 (mul : M →ₗ[R] M →ₗ[R] M) : M →ₗ[R] M →ₗ[R] M →ₗ[R] M :=
  LinearMap.mk₂ R (fun x y ↦ (mulLeft₃ mul x).flip y)
    (fun _ _ _ ↦ by ext; simp [mulLeft₃]) (fun _ _ _ ↦ by ext; simp [mulLeft₃])
    (fun _ _ _ ↦ by ext; simp [mulLeft₃]) (fun _ _ _ ↦ by ext; simp [mulLeft₃])

private lemma eq_of_basis_hom₃ (b : Module.Basis ι R M) (p : ι → ZMod 2)
    (hb : ∀ a, b a ∈ ℳ (p a)) {i j k : ZMod 2} (F G : M →ₗ[R] M →ₗ[R] M →ₗ[R] M)
    (h : ∀ a c d, p a = i → p c = j → p d = k → F (b a) (b c) (b d) = G (b a) (b c) (b d))
    {x y z : M} (hx : x ∈ ℳ i) (hy : y ∈ ℳ j) (hz : z ∈ ℳ k) : F x y z = G x y z :=
  eq_of_basis_mem ℳ b p hb (F x y) (G x y) (fun d hd ↦
    eq_of_basis_mem ℳ b p hb ((F x).flip (b d)) ((G x).flip (b d)) (fun c hc ↦
      eq_of_basis_mem ℳ b p hb ((F.flip (b c)).flip (b d)) ((G.flip (b c)).flip (b d))
        (fun a ha ↦ h a c d ha hc hd) hx) hy) hz

private lemma eq_of_basis_hom₂_any (b : Module.Basis ι R M) (p : ι → ZMod 2)
    (hb : ∀ a, b a ∈ ℳ (p a)) {i j : ZMod 2} (F G : M →ₗ[R] M →ₗ[R] M →ₗ[R] M)
    (h : ∀ a c d, p a = i → p c = j → F (b a) (b c) (b d) = G (b a) (b c) (b d))
    {x y : M} (z : M) (hx : x ∈ ℳ i) (hy : y ∈ ℳ j) : F x y z = G x y z :=
  eq_of_basis_all b (F x y) (G x y) (fun d ↦
    eq_of_basis_mem ℳ b p hb ((F x).flip (b d)) ((G x).flip (b d)) (fun c hc ↦
      eq_of_basis_mem ℳ b p hb ((F.flip (b c)).flip (b d)) ((G.flip (b c)).flip (b d))
        (fun a ha ↦ h a c d ha hc) hx) hy) z

/-- Homogeneous basis criterion for degree-`0` bilinearity of `mul`. -/
theorem isHomogeneousBilinearMap_zero_of_basis (b : Module.Basis ι R M) (p : ι → ZMod 2)
    (hb : ∀ a, b a ∈ ℳ (p a)) {mul : M →ₗ[R] M →ₗ[R] M}
    (heven : ∀ a c, mul (b a) (b c) ∈ ℳ (p a + p c)) : IsHomogeneousBilinearMap ℳ 0 mul := by
  intro i j x y hx hy
  rw [add_zero, mem_eq_sum_filter_basis ℳ b p hb hx, mem_eq_sum_filter_basis ℳ b p hb hy]
  simp only [map_sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun c hc ↦ Submodule.sum_mem _ fun a ha ↦ ?_
  simp only [map_smul, LinearMap.smul_apply]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
    ((Finset.mem_filter.mp ha).2 ▸ (Finset.mem_filter.mp hc).2 ▸ heven a c))

/-- Homogeneous basis criterion for `IsLeftSymmetricSuper`. -/
theorem isLeftSymmetricSuper_of_basis (b : Module.Basis ι R M) (p : ι → ZMod 2)
    (hb : ∀ a, b a ∈ ℳ (p a)) {mul : M →ₗ[R] M →ₗ[R] M}
    (heven : ∀ a c, mul (b a) (b c) ∈ ℳ (p a + p c))
    (hassoc : ∀ a c d, LinearMap.mulAssociator mul (b a) (b c) (b d) =
      koszulSign (p a) (p c) • LinearMap.mulAssociator mul (b c) (b a) (b d)) :
    IsLeftSymmetricSuper ℳ mul := by
  refine ⟨isHomogeneousBilinearMap_zero_of_basis ℳ b p hb heven, fun i j x y z hx hy ↦ ?_⟩
  let F := mulAssoc₃ mul
  let G := koszulSign i j • (mulAssoc₃ mul).flip
  simpa only [F, G, units_smul_linearMap_apply, LinearMap.flip_apply, mulAssoc₃_apply] using
    eq_of_basis_hom₂_any ℳ b p hb F G (fun a c d ha hc ↦ by
      simp only [F, G, units_smul_linearMap_apply, LinearMap.flip_apply, mulAssoc₃_apply]
      simpa only [ha, hc] using hassoc a c d) z hx hy

/-- Homogeneous basis criterion for `IsRightSuperCommMul`. -/
theorem isRightSuperCommMul_of_basis (b : Module.Basis ι R M) (p : ι → ZMod 2)
    (hb : ∀ a, b a ∈ ℳ (p a)) {mul : M →ₗ[R] M →ₗ[R] M}
    (hright : ∀ d a c, mul (mul (b d) (b a)) (b c) =
      koszulSign (p a) (p c) • mul (mul (b d) (b c)) (b a)) : IsRightSuperCommMul ℳ mul := by
  intro i j z x y hx hy
  let F : M →ₗ[R] M →ₗ[R] M →ₗ[R] M :=
    LinearMap.mk₂ R (fun u v ↦ ((mulLeft₃ mul).flip u).flip v)
      (fun _ _ _ ↦ by ext; simp [mulLeft₃]) (fun _ _ _ ↦ by ext; simp [mulLeft₃])
      (fun _ _ _ ↦ by ext; simp [mulLeft₃]) (fun _ _ _ ↦ by ext; simp [mulLeft₃])
  let G := koszulSign i j • F.flip
  simpa only [F, G, units_smul_linearMap_apply, LinearMap.flip_apply, LinearMap.mk₂_apply,
    mulLeft₃] using eq_of_basis_hom₂_any ℳ b p hb F G (fun a c d ha hc ↦ by
      simp only [F, G, units_smul_linearMap_apply, LinearMap.flip_apply, LinearMap.mk₂_apply,
        mulLeft₃]
      simpa only [ha, hc] using hright d a c) z hx hy

/-- Homogeneous basis criterion for `IsNovikovSuper`. -/
theorem isNovikovSuper_of_basis (b : Module.Basis ι R M) (p : ι → ZMod 2)
    (hb : ∀ a, b a ∈ ℳ (p a)) {mul : M →ₗ[R] M →ₗ[R] M}
    (heven : ∀ a c, mul (b a) (b c) ∈ ℳ (p a + p c))
    (hassoc : ∀ a c d, LinearMap.mulAssociator mul (b a) (b c) (b d) =
      koszulSign (p a) (p c) • LinearMap.mulAssociator mul (b c) (b a) (b d))
    (hright : ∀ d a c, mul (mul (b d) (b a)) (b c) =
      koszulSign (p a) (p c) • mul (mul (b d) (b c)) (b a)) : IsNovikovSuper ℳ mul :=
  ⟨isLeftSymmetricSuper_of_basis ℳ b p hb heven hassoc,
   isRightSuperCommMul_of_basis ℳ b p hb hright⟩

/-- Homogeneous basis criterion for `IsBalinskyNovikovSuper`. -/
theorem isBalinskyNovikovSuper_of_basis (b : Module.Basis ι R M) (p : ι → ZMod 2)
    (hb : ∀ a, b a ∈ ℳ (p a)) {mul : M →ₗ[R] M →ₗ[R] M}
    (heven : ∀ a c, mul (b a) (b c) ∈ ℳ (p a + p c))
    (h1 : ∀ a c d, ¬(p a = 1 ∧ p c = 1) → ¬(p a = 1 ∧ p d = 1) → ¬(p c = 1 ∧ p d = 1) →
      LinearMap.mulAssociator mul (b a) (b c) (b d) =
        LinearMap.mulAssociator mul (b c) (b a) (b d) ∧
      mul (mul (b a) (b c)) (b d) = mul (mul (b a) (b d)) (b c))
    (h2 : ∀ a c, p a = 1 → p c = 1 → mul (b a) (b c) = mul (b c) (b a))
    (h3a : ∀ a c d, p a = 1 → p c = 1 → p d = 0 →
      mul (mul (b a) (b c)) (b d) = mul (mul (b a) (b d)) (b c))
    (h3b : ∀ a c d, p a = 0 → p c = 1 → p d = 1 →
      mul (b a) (mul (b c) (b d)) =
        mul (mul (b a) (b c)) (b d) + mul (b c) (mul (b a) (b d)))
    (h3c : ∀ a c d, p a = 1 → p c = 1 → p d = 1 →
      mul (b a) (mul (b c) (b d)) =
        mul (mul (b a) (b c)) (b d) + mul (mul (b a) (b d)) (b c)) :
    IsBalinskyNovikovSuper ℳ mul :=
  ⟨isHomogeneousBilinearMap_zero_of_basis ℳ b p hb heven,
   fun _ _ _ _ _ _ hij hik hjk hx hy hz ↦
     ⟨eq_of_basis_hom₃ ℳ b p hb (mulAssoc₃ mul) (mulAssoc₃ mul).flip
        (fun a c d ha hc hd ↦ (h1 a c d (ha.symm ▸ hc.symm ▸ hij)
          (ha.symm ▸ hd.symm ▸ hik) (hc.symm ▸ hd.symm ▸ hjk)).1) hx hy hz,
      eq_of_basis_hom₃ ℳ b p hb (mulLeft₃ mul) (mulSwap23 mul)
        (fun a c d ha hc hd ↦ (h1 a c d (ha.symm ▸ hc.symm ▸ hij)
          (ha.symm ▸ hd.symm ▸ hik) (hc.symm ▸ hd.symm ▸ hjk)).2) hx hy hz⟩,
   fun x _ hx hy ↦ eq_of_basis_mem ℳ b p hb (mul x) (mul.flip x)
     (fun c hc ↦ eq_of_basis_mem ℳ b p hb (mul.flip (b c)) (mul (b c))
       (fun a ha ↦ h2 a c ha hc) hx) hy,
   fun _ _ _ hx hy hz ↦ eq_of_basis_hom₃ ℳ b p hb (mulLeft₃ mul) (mulSwap23 mul) h3a hx hy hz,
   fun _ _ _ hx hy hz ↦
     eq_of_basis_hom₃ ℳ b p hb (mulRight₃ mul) (mulLeft₃ mul + (mulRight₃ mul).flip) h3b hx hy hz,
   fun _ _ _ hx hy hz ↦
     eq_of_basis_hom₃ ℳ b p hb (mulRight₃ mul) (mulLeft₃ mul + mulSwap23 mul) h3c hx hy hz⟩

end BasisCriteria

/-! ### 5. Non-Vacuity and Separation Witnesses -/

section Witnesses
variable (R : Type*) [CommRing R]

/-- Concrete `(1|1)`-dimensional product on `R × R`: `(a, b) · (c, d) = (0, a * d)`. -/
def novikovProdMul : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R) :=
  LinearMap.mk₂ R (fun x y ↦ (0, x.1 * y.2))
    (fun _ _ _ ↦ by ext <;> simp [add_mul]) (fun _ _ _ ↦ by ext <;> simp [mul_assoc])
    (fun _ _ _ ↦ by ext <;> simp [mul_add]) (fun _ _ _ ↦ by ext <;> simp [mul_left_comm])

theorem novikovProdMul_def : novikovProdMul R = LinearMap.mk₂ R (fun x y ↦ (0, x.1 * y.2))
    (fun _ _ _ ↦ by ext <;> simp [add_mul]) (fun _ _ _ ↦ by ext <;> simp [mul_assoc])
    (fun _ _ _ ↦ by ext <;> simp [mul_add]) (fun _ _ _ ↦ by ext <;> simp [mul_left_comm]) := by rfl

@[simp, grind =] theorem novikovProdMul_apply (x y : R × R) :
    novikovProdMul R x y = (0, x.1 * y.2) := by rfl

/-- `novikovProdMul R` is a Novikov superalgebra on `prodGrading R R R`. -/
theorem isNovikovSuper_novikovProdMul :
    IsNovikovSuper (prodGrading R R R) (novikovProdMul R) := by
  refine ⟨⟨fun i j x y hx hy ↦ ?_, fun i j x y z hx hy ↦ ?_⟩, fun _ _ _ _ _ _ _ ↦ by simp⟩
  · rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · simp [(mem_prodGrading_zero_iff R R R).mp hy, mem_prodGrading_zero_iff]
    · simp [mem_prodGrading_one_iff]
    · simp [(mem_prodGrading_one_iff R R R).mp hx, mem_prodGrading_one_iff]
    · simp [zmod2_one_add_one, (mem_prodGrading_one_iff R R R).mp hx, mem_prodGrading_zero_iff]
  · rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · simp only [LinearMap.mulAssociator_apply, novikovProdMul_apply, koszulSign_zero_left,
        one_smul]; ext <;> simp [mul_left_comm]
    · simp [(mem_prodGrading_one_iff R R R).mp hy]
    · simp [(mem_prodGrading_one_iff R R R).mp hx]
    · simp [(mem_prodGrading_one_iff R R R).mp hx]

/-- `novikovProdMul R` is also a Balinsky–Novikov superalgebra on `prodGrading R R R`. -/
theorem isBalinskyNovikovSuper_novikovProdMul :
    IsBalinskyNovikovSuper (prodGrading R R R) (novikovProdMul R) :=
  ⟨(isNovikovSuper_novikovProdMul R).1.1,
   fun _ _ _ _ _ _ _ _ _ _ _ _ ↦ ⟨by ext <;> simp [mul_left_comm], by simp⟩,
   fun _ _ hx hy ↦ by
     simp [(mem_prodGrading_one_iff R R R).mp hx, (mem_prodGrading_one_iff R R R).mp hy],
   fun _ _ _ _ _ _ ↦ by simp,
   fun _ _ _ _ hy _ ↦ by simp [(mem_prodGrading_one_iff R R R).mp hy],
   fun _ _ _ hx _ _ ↦ by simp [(mem_prodGrading_one_iff R R R).mp hx]⟩

/-- Over any nontrivial commutative ring `R`, `novikovProdMul R` is not associative. -/
theorem not_isAssociativeSuper_novikovProdMul [Nontrivial R] :
    ¬ IsAssociativeSuper (prodGrading R R R) (novikovProdMul R) := fun h ↦ by
  have h1 := congrArg Prod.snd (h.2 (1, 0) (1, 0) (0, 1)); simp at h1

/-- Concrete `(1|1)`-dimensional associative product on `R × R`:
`(a, b) · (c, d) = (a * c, a * d)`. -/
def leftUnitProdMul : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R) :=
  LinearMap.mk₂ R (fun x y ↦ (x.1 * y.1, x.1 * y.2))
    (fun _ _ _ ↦ by ext <;> simp [add_mul]) (fun _ _ _ ↦ by ext <;> simp [mul_assoc])
    (fun _ _ _ ↦ by ext <;> simp [mul_add]) (fun _ _ _ ↦ by ext <;> simp [mul_left_comm])

theorem leftUnitProdMul_def : leftUnitProdMul R = LinearMap.mk₂ R (fun x y ↦ (x.1 * y.1, x.1 * y.2))
    (fun _ _ _ ↦ by ext <;> simp [add_mul]) (fun _ _ _ ↦ by ext <;> simp [mul_assoc])
    (fun _ _ _ ↦ by ext <;> simp [mul_add]) (fun _ _ _ ↦ by ext <;> simp [mul_left_comm]) := by rfl

@[simp, grind =] theorem leftUnitProdMul_apply (x y : R × R) :
    leftUnitProdMul R x y = (x.1 * y.1, x.1 * y.2) := by rfl

/-- `leftUnitProdMul R` is associative on `prodGrading R R R`. -/
theorem isAssociativeSuper_leftUnitProdMul :
    IsAssociativeSuper (prodGrading R R R) (leftUnitProdMul R) := by
  refine ⟨fun i j x y hx hy ↦ ?_, fun _ _ _ ↦ by ext <;> simp [mul_assoc]⟩
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
  · simp [(mem_prodGrading_zero_iff R R R).mp hy, mem_prodGrading_zero_iff]
  · simp [(mem_prodGrading_one_iff R R R).mp hy, mem_prodGrading_one_iff]
  · simp [(mem_prodGrading_one_iff R R R).mp hx, mem_prodGrading_one_iff]
  · simp [zmod2_one_add_one, (mem_prodGrading_one_iff R R R).mp hx, mem_prodGrading_zero_iff]

/-- `leftUnitProdMul R` is left-symmetric on `prodGrading R R R`. -/
theorem isLeftSymmetricSuper_leftUnitProdMul :
    IsLeftSymmetricSuper (prodGrading R R R) (leftUnitProdMul R) :=
  (isAssociativeSuper_leftUnitProdMul R).isLeftSymmetricSuper

/-- Over any nontrivial commutative ring `R`, `leftUnitProdMul R` is not Novikov. -/
theorem not_isNovikovSuper_leftUnitProdMul [Nontrivial R] :
    ¬ IsNovikovSuper (prodGrading R R R) (leftUnitProdMul R) := fun h ↦ by
  have h1 := congrArg Prod.snd <| h.mul_right_comm (i := 0) (j := 1) ((1 : R), (0 : R))
    (x := ((1 : R), (0 : R))) (y := ((0 : R), (1 : R)))
    (by simp [mem_prodGrading_zero_iff]) (by simp [mem_prodGrading_one_iff])
  simp at h1

/-- Over any nontrivial commutative ring `R`, `leftUnitProdMul R` is not Balinsky–Novikov. -/
theorem not_isBalinskyNovikovSuper_leftUnitProdMul [Nontrivial R] :
    ¬ IsBalinskyNovikovSuper (prodGrading R R R) (leftUnitProdMul R) := fun h ↦ by
  have h1 := congrArg Prod.snd <| h.mul_right_comm_of_atMostOneOdd (i := 0) (j := 0) (k := 1)
    (x := ((1 : R), (0 : R))) (y := ((1 : R), (0 : R))) (z := ((0 : R), (1 : R)))
    (by decide) (by decide) (by decide) (by simp [mem_prodGrading_zero_iff])
    (by simp [mem_prodGrading_zero_iff]) (by simp [mem_prodGrading_one_iff])
  simp at h1

/-- Concrete `(1|1)`-dimensional Balinsky–Novikov product on `R × R`:
`(a, b) · (c, d) = (2 * a * c + b * d, a * d + 2 * b * c)`. -/
def bnOnlyProdMul : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R) :=
  LinearMap.mk₂ R (fun x y ↦ (2 * x.1 * y.1 + x.2 * y.2, x.1 * y.2 + 2 * x.2 * y.1))
    (fun _ _ _ ↦ by ext <;> dsimp <;> ring) (fun _ _ _ ↦ by ext <;> dsimp <;> ring)
    (fun _ _ _ ↦ by ext <;> dsimp <;> ring) (fun _ _ _ ↦ by ext <;> dsimp <;> ring)

theorem bnOnlyProdMul_def : bnOnlyProdMul R = LinearMap.mk₂ R
    (fun x y ↦ (2 * x.1 * y.1 + x.2 * y.2, x.1 * y.2 + 2 * x.2 * y.1))
    (fun _ _ _ ↦ by ext <;> dsimp <;> ring) (fun _ _ _ ↦ by ext <;> dsimp <;> ring)
    (fun _ _ _ ↦ by ext <;> dsimp <;> ring) (fun _ _ _ ↦ by ext <;> dsimp <;> ring) := by rfl

@[simp, grind =] theorem bnOnlyProdMul_apply (x y : R × R) :
    bnOnlyProdMul R x y = (2 * x.1 * y.1 + x.2 * y.2, x.1 * y.2 + 2 * x.2 * y.1) := by rfl

/-- `bnOnlyProdMul R` is a Balinsky–Novikov superalgebra on `prodGrading R R R`. -/
theorem isBalinskyNovikovSuper_bnOnlyProdMul :
    IsBalinskyNovikovSuper (prodGrading R R R) (bnOnlyProdMul R) := by
  refine ⟨fun i j x y hx hy ↦ ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · simp [(mem_prodGrading_zero_iff R R R).mp hx, (mem_prodGrading_zero_iff R R R).mp hy,
        mem_prodGrading_zero_iff]
    · simp [(mem_prodGrading_zero_iff R R R).mp hx, (mem_prodGrading_one_iff R R R).mp hy,
        mem_prodGrading_one_iff]
    · simp [(mem_prodGrading_one_iff R R R).mp hx, (mem_prodGrading_zero_iff R R R).mp hy,
        mem_prodGrading_one_iff]
    · simp [zmod2_one_add_one, (mem_prodGrading_one_iff R R R).mp hx,
        (mem_prodGrading_one_iff R R R).mp hy, mem_prodGrading_zero_iff]
  · intro i j k ⟨x1, x2⟩ ⟨y1, y2⟩ ⟨z1, z2⟩ hij hik hjk hx hy hz
    rcases eq_zero_or_eq_one i with rfl | rfl <;>
      rcases eq_zero_or_eq_one j with rfl | rfl <;>
      rcases eq_zero_or_eq_one k with rfl | rfl
    all_goals try exact absurd ⟨rfl, rfl⟩ hij
    all_goals try exact absurd ⟨rfl, rfl⟩ hik
    all_goals try exact absurd ⟨rfl, rfl⟩ hjk
    all_goals
      simp only [mem_prodGrading_zero_iff, mem_prodGrading_one_iff] at hx hy hz
      refine ⟨by ext <;> simp [hx, hy, hz]; ring, by ext <;> simp [hx, hy, hz]; ring⟩
  · intro ⟨x1, x2⟩ ⟨y1, y2⟩ hx hy
    simp only [mem_prodGrading_one_iff] at hx hy; ext <;> simp [hx, hy, mul_comm]
  · intro ⟨x1, x2⟩ ⟨y1, y2⟩ ⟨z1, z2⟩ hx hy hz
    simp only [mem_prodGrading_zero_iff, mem_prodGrading_one_iff] at hx hy hz
    ext <;> simp [hx, hy, hz]; ring
  · intro ⟨x1, x2⟩ ⟨y1, y2⟩ ⟨z1, z2⟩ hx hy hz
    simp only [mem_prodGrading_zero_iff, mem_prodGrading_one_iff] at hx hy hz
    ext <;> simp [hx, hy, hz]; ring
  · intro ⟨x1, x2⟩ ⟨y1, y2⟩ ⟨z1, z2⟩ hx hy hz
    simp only [mem_prodGrading_one_iff] at hx hy hz
    ext <;> simp [hx, hy, hz]; ring

/-- Over any nontrivial ring `R` with `2` invertible, `bnOnlyProdMul R` is not left-symmetric. -/
theorem not_isLeftSymmetricSuper_bnOnlyProdMul [Nontrivial R] [Invertible (2 : R)] :
    ¬ IsLeftSymmetricSuper (prodGrading R R R) (bnOnlyProdMul R) := fun h ↦ by
  have hs := congrArg Prod.snd <| h.associator_swap (i := 1) (j := 1)
    (x := ((0 : R), (1 : R))) (y := ((0 : R), (1 : R))) ((0 : R), (1 : R))
    (by simp [mem_prodGrading_one_iff]) (by simp [mem_prodGrading_one_iff])
  simp only [LinearMap.mulAssociator_apply, bnOnlyProdMul_apply, koszulSign_one_one,
    Units.neg_smul, one_smul, Prod.snd_sub, Prod.snd_neg, mul_zero, add_zero, zero_add,
    mul_one] at hs
  have h2 : (2 : R) = 0 := by
    calc (2 : R) = -(1 - 2) - (1 - 2) := by ring
      _ = 0 := by rw [← hs, sub_self]
  exact one_ne_zero (calc (1 : R) = ⅟(2 : R) * (2 : R) := (invOf_mul_self (2 : R)).symm
    _ = ⅟(2 : R) * 0 := congrArg (⅟(2 : R) * ·) h2
    _ = 0 := mul_zero _)

/-- Over any nontrivial ring `R` with `2` invertible, `bnOnlyProdMul R` is not Novikov. -/
theorem not_isNovikovSuper_bnOnlyProdMul [Nontrivial R] [Invertible (2 : R)] :
    ¬ IsNovikovSuper (prodGrading R R R) (bnOnlyProdMul R) :=
  fun h ↦ not_isLeftSymmetricSuper_bnOnlyProdMul R h.isLeftSymmetricSuper

end Witnesses

end Superalgebra
