module

public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.LinearAlgebra.Alternating.DomCoprod
public import TauCeti.Algebra.Lie.Cohomology.ChevalleyEilenberg

import Mathlib.Tactic.FinCases

/-!
# Trivial-Coefficient Chevalley–Eilenberg Cochains and Exterior Product

This module develops scalar-valued Chevalley–Eilenberg cochains `L [⋀^Fin n]→ₗ[R] R` with trivial
`L`-module coefficients, low-degree differential formulas, the exterior (wedge) product on
alternating cochains via `AlternatingMap.domCoprod`, graded skew-symmetry, associativity and the
graded Leibniz rule on low-degree cochains, and the `1`-form wedge division criterion over a field.

## Main declarations

* `LieAlgebra.TrivialCohomology.Cochain`, `LieAlgebra.TrivialCohomology.cochainTrivEquiv`,
  `LieAlgebra.TrivialCohomology.ceDiff`: scalar Chevalley–Eilenberg cochains and differential
  induced from `TauCeti.LieModule.Cohomology.d` on `TrivialLieModule R L R`.
* `LieAlgebra.TrivialCohomology.ceDiff_zero`, `LieAlgebra.TrivialCohomology.ceDiff_succ_apply`,
  `LieAlgebra.TrivialCohomology.ceDiff_one_apply`,
  `LieAlgebra.TrivialCohomology.ceDiff_two_apply`: explicit trivial-coefficient differentials.
* `LieAlgebra.TrivialCohomology.ceWedge`, `LieAlgebra.TrivialCohomology.ceWedge₁₁`,
  `LieAlgebra.TrivialCohomology.ceWedge₁₂`, `LieAlgebra.TrivialCohomology.ceWedge₂₁`:
  general and low-degree exterior products of scalar alternating cochains.
* `LieAlgebra.TrivialCohomology.ceWedge₁₁_skew`, `LieAlgebra.TrivialCohomology.ceWedge₁₁_self`,
  `LieAlgebra.TrivialCohomology.ceWedge₂₁_ceWedge₁₁`,
  `LieAlgebra.TrivialCohomology.ceWedge₁₂_ceWedge₁₁_self`,
  `LieAlgebra.TrivialCohomology.ceDiff_two_ceWedge₁₁`,
  `LieAlgebra.TrivialCohomology.ceWedge₁₁_eq_zero_iff`: exterior algebra identities, graded
  Leibniz rule, and `1`-form wedge division over a field.
-/

public section

open AlternatingMap Fin

namespace LieAlgebra.TrivialCohomology

section Basic

variable (R : Type*) [CommRing R] (L : Type*) [LieRing L] [LieAlgebra R L]

/-- Scalar-valued Chevalley–Eilenberg `n`-cochains of `L` over `R`. -/
abbrev Cochain (n : ℕ) := L [⋀^Fin n]→ₗ[R] R

/-- The canonical `R`-linear equivalence identifying scalar `n`-cochains with alternating maps into
`TrivialLieModule R L R`. -/
def cochainTrivEquiv (n : ℕ) :
    Cochain R L n ≃ₗ[R] (L [⋀^Fin n]→ₗ[R] TrivialLieModule R L R) :=
  LinearEquiv.alternatingMapCongrRight (TrivialLieModule.equiv R L R).symm

/-- The Chevalley–Eilenberg differential on scalar `n`-cochains with trivial `L`-action on `R`. -/
def ceDiff (n : ℕ) : Cochain R L n →ₗ[R] Cochain R L (n + 1) :=
  (cochainTrivEquiv R L (n + 1)).symm.toLinearMap ∘ₗ
    TauCeti.LieModule.Cohomology.d R L (TrivialLieModule R L R) n ∘ₗ
    (cochainTrivEquiv R L n).toLinearMap

variable {R L}

/-- Evaluating the transported trivial-coefficient cochain agrees with the original scalar
cochain. -/
@[simp]
theorem cochainTrivEquiv_apply {n : ℕ} (ω : Cochain R L n) (v : Fin n → L) :
    TrivialLieModule.equiv R L R (cochainTrivEquiv R L n ω v) = ω v :=
  (TrivialLieModule.equiv R L R).apply_symm_apply (ω v)

/-- Applying the inverse equivalence evaluates the underlying scalar cochain. -/
@[simp]
theorem cochainTrivEquiv_symm_apply {n : ℕ}
    (ω : L [⋀^Fin n]→ₗ[R] TrivialLieModule R L R) (v : Fin n → L) :
    (cochainTrivEquiv R L n).symm ω v = TrivialLieModule.equiv R L R (ω v) := by
  rfl

/-- Definition of the trivial-coefficient Chevalley–Eilenberg differential. -/
theorem ceDiff_def (n : ℕ) :
    ceDiff R L n =
      (cochainTrivEquiv R L (n + 1)).symm.toLinearMap ∘ₗ
        TauCeti.LieModule.Cohomology.d R L (TrivialLieModule R L R) n ∘ₗ
        (cochainTrivEquiv R L n).toLinearMap := by
  rfl

/-- Consecutive trivial-coefficient Chevalley–Eilenberg differentials square to zero. -/
@[simp]
theorem ceDiff_ceDiff (n : ℕ) (ω : Cochain R L n) :
    ceDiff R L (n + 1) (ceDiff R L n ω) = 0 := by
  simp only [ceDiff, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply, TauCeti.LieModule.Cohomology.d_d, _root_.map_zero]

/-- Composition of consecutive trivial-coefficient Chevalley–Eilenberg differentials is zero. -/
theorem ceDiff_comp_ceDiff (n : ℕ) : ceDiff R L (n + 1) ∘ₗ ceDiff R L n = 0 :=
  LinearMap.ext (ceDiff_ceDiff n)

/-- The degree-zero differential vanishes identically for trivial coefficients. -/
@[simp]
theorem ceDiff_zero (ω : Cochain R L 0) : ceDiff R L 0 ω = 0 := by
  ext v
  simp only [ceDiff, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    cochainTrivEquiv_symm_apply, TauCeti.LieModule.Cohomology.d_zero_apply, trivial_lie_zero,
    _root_.map_zero, zero_apply]

/-- Explicit Chevalley–Eilenberg formula for positive-degree cochains with trivial coefficients. -/
theorem ceDiff_succ_apply {n : ℕ} (ω : Cochain R L (n + 1)) (v : Fin (n + 2) → L) :
    ceDiff R L (n + 1) ω v =
      ∑ i : Fin (n + 1), ∑ j ≥ i, (-1 : ℤ) ^ (i + j + 1 : ℕ) •
        ω (Matrix.vecCons ⁅v i.castSucc, v j.succ⁆ (j.removeNth (i.castSucc.removeNth v))) := by
  simp only [ceDiff, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    cochainTrivEquiv_symm_apply, TauCeti.LieModule.Cohomology.d_succ_apply, trivial_lie_zero,
    smul_zero, Finset.sum_const_zero, zero_add, map_sum, map_zsmul, cochainTrivEquiv_apply]

/-- Explicit degree-`1` Chevalley–Eilenberg differential: `(d α)(x, y) = -α([x, y])`. -/
@[simp]
theorem ceDiff_one_apply (α : Cochain R L 1) (x y : L) :
    ceDiff R L 1 α ![x, y] = -α ![⁅x, y⁆] := by
  rw [ceDiff_succ_apply]
  have hIci : Finset.Ici (0 : Fin 1) = {0} := by decide
  simp [hIci]

/-- Explicit degree-`2` Chevalley–Eilenberg differential:
`(d ω)(x, y, z) = -ω([x, y], z) + ω([x, z], y) - ω([y, z], x)`. -/
@[simp]
theorem ceDiff_two_apply (ω : Cochain R L 2) (x y z : L) :
    ceDiff R L 2 ω ![x, y, z] =
      -ω ![⁅x, y⁆, z] + ω ![⁅x, z⁆, y] - ω ![⁅y, z⁆, x] := by
  rw [ceDiff_succ_apply]
  have hI0 : Finset.Ici (0 : Fin 2) = {0, 1} := by decide
  have hI1 : Finset.Ici (1 : Fin 2) = {1} := by decide
  have h00 : Matrix.vecCons ⁅(![x, y, z] : Fin 3 → L) (0 : Fin 2).castSucc,
      (![x, y, z] : Fin 3 → L) (0 : Fin 2).succ⁆
      ((0 : Fin 2).removeNth ((0 : Fin 2).castSucc.removeNth ![x, y, z])) = ![⁅x, y⁆, z] := by
    ext i; fin_cases i <;> rfl
  have h01 : Matrix.vecCons ⁅(![x, y, z] : Fin 3 → L) (0 : Fin 2).castSucc,
      (![x, y, z] : Fin 3 → L) (1 : Fin 2).succ⁆
      ((1 : Fin 2).removeNth ((0 : Fin 2).castSucc.removeNth ![x, y, z])) = ![⁅x, z⁆, y] := by
    ext i; fin_cases i <;> rfl
  have h11 : Matrix.vecCons ⁅(![x, y, z] : Fin 3 → L) (1 : Fin 2).castSucc,
      (![x, y, z] : Fin 3 → L) (1 : Fin 2).succ⁆
      ((1 : Fin 2).removeNth ((1 : Fin 2).castSucc.removeNth ![x, y, z])) = ![⁅y, z⁆, x] := by
    ext i; fin_cases i <;> rfl
  rw [Fin.sum_univ_two, hI0, hI1, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1),
    Finset.sum_singleton, h00, h01, h11]
  simp only [Fin.val_zero, Fin.val_one]
  norm_num
  abel

/-! ### Low-degree coordinate helper lemmas -/

/-- Additivity of a `1`-cochain in its unique slot. -/
theorem cochain_one_add (α : Cochain R L 1) (x y : L) :
    α ![x + y] = α ![x] + α ![y] := by
  have h := α.map_update_add ![x] 0 x y
  have h1 : Function.update (![x] : Fin 1 → L) 0 (x + y) = ![x + y] := by
    ext k; fin_cases k; rfl
  have h2 : Function.update (![x] : Fin 1 → L) 0 x = ![x] := by ext k; fin_cases k; rfl
  have h3 : Function.update (![x] : Fin 1 → L) 0 y = ![y] := by ext k; fin_cases k; rfl
  rwa [h1, h2, h3] at h

/-- Homogeneity of a `1`-cochain in its unique slot. -/
theorem cochain_one_smul (α : Cochain R L 1) (c : R) (x : L) :
    α ![c • x] = c * α ![x] := by
  have h := α.map_update_smul ![x] 0 c x
  have h1 : Function.update (![x] : Fin 1 → L) 0 (c • x) = ![c • x] := by
    ext k; fin_cases k; rfl
  have h2 : Function.update (![x] : Fin 1 → L) 0 x = ![x] := by ext k; fin_cases k; rfl
  rw [h1, h2, smul_eq_mul] at h
  exact h

/-- A `2`-cochain vanishes on equal arguments. -/
theorem cochain_two_diag (ω : Cochain R L 2) (a : L) : ω ![a, a] = 0 :=
  ω.map_eq_zero_of_eq ![a, a] (i := 0) (j := 1) rfl (by decide)

/-- A `2`-cochain is skew-symmetric. -/
theorem cochain_two_skew (ω : Cochain R L 2) (a b : L) : ω ![a, b] = -ω ![b, a] := by
  have h := ω.map_swap ![b, a] (by decide : (0 : Fin 2) ≠ 1)
  have heq : (![b, a] : Fin 2 → L) ∘ Equiv.swap 0 1 = ![a, b] := by
    ext k; fin_cases k <;> rfl
  rwa [heq] at h

/-- Additivity of a `2`-cochain in its first slot. -/
theorem cochain_two_add_left (ω : Cochain R L 2) (x y z : L) :
    ω ![x + y, z] = ω ![x, z] + ω ![y, z] := by
  have h := ω.map_update_add ![x, z] 0 x y
  have h1 : Function.update (![x, z] : Fin 2 → L) 0 (x + y) = ![x + y, z] := by
    ext k; fin_cases k <;> rfl
  have h2 : Function.update (![x, z] : Fin 2 → L) 0 x = ![x, z] := by
    ext k; fin_cases k <;> rfl
  have h3 : Function.update (![x, z] : Fin 2 → L) 0 y = ![y, z] := by
    ext k; fin_cases k <;> rfl
  rwa [h1, h2, h3] at h

/-- Additivity of a `2`-cochain in its second slot. -/
theorem cochain_two_add_right (ω : Cochain R L 2) (x y z : L) :
    ω ![x, y + z] = ω ![x, y] + ω ![x, z] := by
  rw [cochain_two_skew ω x (y + z), cochain_two_add_left,
    cochain_two_skew ω x y, cochain_two_skew ω x z]
  ring

/-- Homogeneity of a `2`-cochain in its first slot. -/
theorem cochain_two_smul_left (ω : Cochain R L 2) (c : R) (x y : L) :
    ω ![c • x, y] = c * ω ![x, y] := by
  have h := ω.map_update_smul ![x, y] 0 c x
  have h1 : Function.update (![x, y] : Fin 2 → L) 0 (c • x) = ![c • x, y] := by
    ext k; fin_cases k <;> rfl
  have h2 : Function.update (![x, y] : Fin 2 → L) 0 x = ![x, y] := by
    ext k; fin_cases k <;> rfl
  rw [h1, h2, smul_eq_mul] at h
  exact h

/-- Homogeneity of a `2`-cochain in its second slot. -/
theorem cochain_two_smul_right (ω : Cochain R L 2) (c : R) (x y : L) :
    ω ![x, c • y] = c * ω ![x, y] := by
  rw [cochain_two_skew ω x (c • y), cochain_two_smul_left, cochain_two_skew ω x y]
  ring

/-! ### Exterior (wedge) product on scalar cochains -/

private theorem domCoprod_add_left {p q : ℕ} (α₁ α₂ : Cochain R L p) (β : Cochain R L q) :
    (α₁ + α₂).domCoprod β = α₁.domCoprod β + α₂.domCoprod β := by
  rw [← domCoprod'_apply, ← domCoprod'_apply, ← domCoprod'_apply, TensorProduct.add_tmul, map_add]

private theorem domCoprod_smul_left {p q : ℕ} (c : R) (α : Cochain R L p) (β : Cochain R L q) :
    (c • α).domCoprod β = c • (α.domCoprod β) := by
  rw [← domCoprod'_apply, ← domCoprod'_apply, ← TensorProduct.smul_tmul', map_smul]

private theorem domCoprod_add_right {p q : ℕ} (α : Cochain R L p) (β₁ β₂ : Cochain R L q) :
    α.domCoprod (β₁ + β₂) = α.domCoprod β₁ + α.domCoprod β₂ := by
  rw [← domCoprod'_apply, ← domCoprod'_apply, ← domCoprod'_apply, TensorProduct.tmul_add, map_add]

private theorem domCoprod_smul_right {p q : ℕ} (c : R) (α : Cochain R L p) (β : Cochain R L q) :
    α.domCoprod (c • β) = c • (α.domCoprod β) := by
  rw [← domCoprod'_apply, ← domCoprod'_apply, TensorProduct.tmul_smul, map_smul]

/-- The exterior (wedge) product `Cochain R L p →ₗ[R] Cochain R L q →ₗ[R] Cochain R L (p + q)`
induced by `AlternatingMap.domCoprod` and scalar multiplication in `R`. -/
noncomputable def ceWedge (p q : ℕ) :
    Cochain R L p →ₗ[R] Cochain R L q →ₗ[R] Cochain R L (p + q) :=
  LinearMap.mk₂ R
    (fun α β ↦
      ((LinearMap.mul' R R).compAlternatingMap (α.domCoprod β)).domDomCongr finSumFinEquiv)
    (fun α₁ α₂ β ↦ by ext v; simp [domCoprod_add_left])
    (fun c α β ↦ by ext v; simp [domCoprod_smul_left])
    (fun α β₁ β₂ ↦ by ext v; simp [domCoprod_add_right])
    (fun c α β ↦ by ext v; simp [domCoprod_smul_right])

/-- Explicit formula for `ceWedge` in terms of `AlternatingMap.domCoprod`. -/
theorem ceWedge_def {p q : ℕ} (α : Cochain R L p) (β : Cochain R L q) :
    ceWedge (R := R) (L := L) p q α β =
      ((LinearMap.mul' R R).compAlternatingMap (α.domCoprod β)).domDomCongr finSumFinEquiv := by
  rfl

/-- Evaluation of `ceWedge` on a tuple `v : Fin (p + q) → L`. -/
theorem ceWedge_apply {p q : ℕ} (α : Cochain R L p) (β : Cochain R L q)
    (v : Fin (p + q) → L) :
    ceWedge (R := R) (L := L) p q α β v =
      LinearMap.mul' R R (α.domCoprod β (v ∘ finSumFinEquiv)) := by
  simp [ceWedge_def]

/-- Explicit wedge product of two `1`-cochains: `(α ∧ β)(u, v) = α(u) β(v) - α(v) β(u)`. -/
def ceWedge₁₁ : Cochain R L 1 →ₗ[R] Cochain R L 1 →ₗ[R] Cochain R L 2 :=
  LinearMap.mk₂ R
    (fun α β ↦
      { toFun := fun v ↦ α ![v 0] * β ![v 1] - α ![v 1] * β ![v 0]
        map_update_add' := fun v i x y ↦ by
          fin_cases i <;>
            simp only [Fin.zero_eta, Fin.mk_one, Function.update_self,
              Function.update_of_ne (by omega : (1 : Fin 2) ≠ 0),
              Function.update_of_ne (by omega : (0 : Fin 2) ≠ 1), cochain_one_add] <;>
            ring
        map_update_smul' := fun v i c x ↦ by
          fin_cases i <;>
            simp only [Fin.zero_eta, Fin.mk_one, Function.update_self,
              Function.update_of_ne (by omega : (1 : Fin 2) ≠ 0),
              Function.update_of_ne (by omega : (0 : Fin 2) ≠ 1), cochain_one_smul,
              RingHom.id_apply, smul_eq_mul] <;>
            ring
        map_eq_zero_of_eq' := fun v i j hv hij ↦ by
          fin_cases i <;> fin_cases j <;> simp_all })
    (fun α₁ α₂ β ↦ by ext v; simp; ring)
    (fun c α β ↦ by ext v; simp; ring)
    (fun α β₁ β₂ ↦ by ext v; simp; ring)
    (fun c α β ↦ by ext v; simp; ring)

/-- Explicit wedge product of a `1`-cochain and a `2`-cochain:
`(α ∧ ω)(u, v, w) = α(u) ω(v, w) - α(v) ω(u, w) + α(w) ω(u, v)`. -/
def ceWedge₁₂ : Cochain R L 1 →ₗ[R] Cochain R L 2 →ₗ[R] Cochain R L 3 :=
  LinearMap.mk₂ R
    (fun α ω ↦
      { toFun := fun v ↦
          α ![v 0] * ω ![v 1, v 2] - α ![v 1] * ω ![v 0, v 2] + α ![v 2] * ω ![v 0, v 1]
        map_update_add' := fun v i x y ↦ by
          fin_cases i
          · dsimp only [Fin.zero_eta]
            simp only [Function.update_self,
              Function.update_of_ne (by omega : (1 : Fin 3) ≠ 0),
              Function.update_of_ne (by omega : (2 : Fin 3) ≠ 0),
              cochain_one_add, cochain_two_add_left]
            ring
          · dsimp only [Fin.mk_one]
            simp only [Function.update_self,
              Function.update_of_ne (by omega : (0 : Fin 3) ≠ 1),
              Function.update_of_ne (by omega : (2 : Fin 3) ≠ 1),
              cochain_one_add, cochain_two_add_left, cochain_two_add_right]
            ring
          · dsimp only [Fin.reduceFinMk]
            simp only [Function.update_self,
              Function.update_of_ne (by omega : (0 : Fin 3) ≠ 2),
              Function.update_of_ne (by omega : (1 : Fin 3) ≠ 2),
              cochain_one_add, cochain_two_add_right]
            ring
        map_update_smul' := fun v i c x ↦ by
          fin_cases i
          · dsimp only [Fin.zero_eta]
            simp only [Function.update_self,
              Function.update_of_ne (by omega : (1 : Fin 3) ≠ 0),
              Function.update_of_ne (by omega : (2 : Fin 3) ≠ 0),
              cochain_one_smul, cochain_two_smul_left, RingHom.id_apply, smul_eq_mul]
            ring
          · dsimp only [Fin.mk_one]
            simp only [Function.update_self,
              Function.update_of_ne (by omega : (0 : Fin 3) ≠ 1),
              Function.update_of_ne (by omega : (2 : Fin 3) ≠ 1),
              cochain_one_smul, cochain_two_smul_left, cochain_two_smul_right,
              RingHom.id_apply, smul_eq_mul]
            ring
          · dsimp only [Fin.reduceFinMk]
            simp only [Function.update_self,
              Function.update_of_ne (by omega : (0 : Fin 3) ≠ 2),
              Function.update_of_ne (by omega : (1 : Fin 3) ≠ 2),
              cochain_one_smul, cochain_two_smul_right, RingHom.id_apply, smul_eq_mul]
            ring
        map_eq_zero_of_eq' := fun v i j hv hij ↦ by
          fin_cases i <;> fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
            at hv hij
          · exact absurd rfl hij
          · rw [hv, cochain_two_diag]; ring
          · rw [hv, cochain_two_diag, cochain_two_skew ω (v 1) (v 2)]; ring
          · rw [hv, cochain_two_diag]; ring
          · exact absurd rfl hij
          · rw [hv, cochain_two_diag]; ring
          · rw [hv, cochain_two_diag, cochain_two_skew ω (v 1) (v 0)]; ring
          · rw [hv, cochain_two_diag]; ring
          · exact absurd rfl hij })
    (fun α₁ α₂ ω ↦ by ext v; simp; ring)
    (fun c α ω ↦ by ext v; simp; ring)
    (fun α ω₁ ω₂ ↦ by ext v; simp; ring)
    (fun c α ω ↦ by ext v; simp; ring)

/-- Evaluation of `ceWedge₁₁` on a pair of vectors. -/
@[simp]
theorem ceWedge₁₁_apply (α β : Cochain R L 1) (u v : L) :
    ceWedge₁₁ (R := R) (L := L) α β ![u, v] = α ![u] * β ![v] - α ![v] * β ![u] := by
  rfl

/-- Evaluation of `ceWedge₁₂` on a triple of vectors. -/
@[simp]
theorem ceWedge₁₂_apply (α : Cochain R L 1) (ω : Cochain R L 2) (u v w : L) :
    ceWedge₁₂ (R := R) (L := L) α ω ![u, v, w] =
      α ![u] * ω ![v, w] - α ![v] * ω ![u, w] + α ![w] * ω ![u, v] := by
  rfl

/-- Explicit wedge product of a `2`-cochain and a `1`-cochain:
`(ω ∧ α)(u, v, w) = ω(v, w) α(u) - ω(u, w) α(v) + ω(u, v) α(w)`. -/
def ceWedge₂₁ : Cochain R L 2 →ₗ[R] Cochain R L 1 →ₗ[R] Cochain R L 3 :=
  ceWedge₁₂.flip

/-- Evaluation of `ceWedge₂₁` on a triple of vectors. -/
@[simp]
theorem ceWedge₂₁_apply (ω : Cochain R L 2) (α : Cochain R L 1) (u v w : L) :
    ceWedge₂₁ (R := R) (L := L) ω α ![u, v, w] =
      ω ![v, w] * α ![u] - ω ![u, w] * α ![v] + ω ![u, v] * α ![w] := by
  simp only [ceWedge₂₁, LinearMap.flip_apply, ceWedge₁₂_apply]
  ring

/-- The degree-`(1, 1)` wedge product `ceWedge₁₁` agrees with `ceWedge 1 1`. -/
theorem ceWedge_one_one_eq (α β : Cochain R L 1) :
    ceWedge (R := R) (L := L) 1 1 α β = ceWedge₁₁ α β := by
  classical
  ext v
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hv, ceWedge_apply, ceWedge₁₁_apply, AlternatingMap.domCoprod_apply]
  let σ₀ : Equiv.Perm (Fin 1 ⊕ Fin 1) := 1
  let σ₁ : Equiv.Perm (Fin 1 ⊕ Fin 1) := Equiv.swap (Sum.inl 0) (Sum.inr 0)
  have huniv :
      (Finset.univ : Finset (Equiv.Perm.ModSumCongr (Fin 1) (Fin 1))) =
        {Quotient.mk'' σ₀, Quotient.mk'' σ₁} := by
    ext q
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    induction q using Quotient.inductionOn with
    | h σ =>
      rcases h0 : σ (Sum.inl 0) with a | a
      · have ha : a = 0 := Subsingleton.elim a 0
        subst ha
        left
        apply Quotient.sound'
        rw [QuotientGroup.leftRel_apply]
        refine ⟨(1, 1), ?_⟩
        ext x
        rcases x with i | i
        · have hi : i = 0 := Subsingleton.elim i 0
          subst hi
          have : (σ⁻¹ * σ₀) (Sum.inl 0) = Sum.inl 0 := by
            simp only [σ₀, mul_one, Equiv.Perm.inv_eq_iff_eq, h0]
          simpa using this.symm
        · have hi : i = 0 := Subsingleton.elim i 0
          subst hi
          rcases h1 : σ (Sum.inr 0) with b | b
          · have hb : b = 0 := Subsingleton.elim b 0
            subst hb
            exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
          · have hb : b = 0 := Subsingleton.elim b 0
            subst hb
            have : (σ⁻¹ * σ₀) (Sum.inr 0) = Sum.inr 0 := by
              simp only [σ₀, mul_one, Equiv.Perm.inv_eq_iff_eq, h1]
            simpa using this.symm
      · have ha : a = 0 := Subsingleton.elim a 0
        subst ha
        right
        apply Quotient.sound'
        rw [QuotientGroup.leftRel_apply]
        refine ⟨(1, 1), ?_⟩
        ext x
        rcases x with i | i
        · have hi : i = 0 := Subsingleton.elim i 0
          subst hi
          have : (σ⁻¹ * σ₁) (Sum.inl 0) = Sum.inl 0 := by
            simp only [Equiv.Perm.coe_mul, Function.comp_apply, σ₁, Equiv.swap_apply_left]
            rw [Equiv.Perm.inv_eq_iff_eq]
            exact h0.symm
          simpa using this.symm
        · have hi : i = 0 := Subsingleton.elim i 0
          subst hi
          rcases h1 : σ (Sum.inr 0) with b | b
          · have hb : b = 0 := Subsingleton.elim b 0
            subst hb
            have : (σ⁻¹ * σ₁) (Sum.inr 0) = Sum.inr 0 := by
              simp only [Equiv.Perm.coe_mul, Function.comp_apply, σ₁, Equiv.swap_apply_right,
                Equiv.Perm.inv_eq_iff_eq]
              exact h1.symm
            simpa using this.symm
          · have hb : b = 0 := Subsingleton.elim b 0
            subst hb
            exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
  have hne : (Quotient.mk'' σ₀ : Equiv.Perm.ModSumCongr (Fin 1) (Fin 1)) ≠ Quotient.mk'' σ₁ := by
    intro h
    obtain ⟨⟨sl, sr⟩, hrel⟩ := QuotientGroup.leftRel_apply.mp (Quotient.exact' h)
    have heval := congrArg (fun τ : Equiv.Perm (Fin 1 ⊕ Fin 1) ↦ τ (Sum.inl 0)) hrel
    simp [σ₀, σ₁] at heval
  rw [sum_apply, huniv]
  rw [Finset.sum_pair (f := fun i ↦ AlternatingMap.domCoprod.summand α β i
    (![v 0, v 1] ∘ finSumFinEquiv)) hne, map_add]
  have hterm0 : LinearMap.mul' R R
      (AlternatingMap.domCoprod.summand α β (Quotient.mk'' σ₀)
        (![v 0, v 1] ∘ finSumFinEquiv (m := 1) (n := 1))) =
      α ![v 0] * β ![v 1] := by
    rw [AlternatingMap.domCoprod.summand_mk'']
    have hL : (fun i : Fin 1 ↦ (![v 0, v 1] : Fin 2 → L)
        (finSumFinEquiv (m := 1) (n := 1) (Sum.inl i))) = ![v 0] := by ext i; fin_cases i; rfl
    have hR : (fun i : Fin 1 ↦ (![v 0, v 1] : Fin 2 → L)
        (finSumFinEquiv (m := 1) (n := 1) (Sum.inr i))) = ![v 1] := by ext i; fin_cases i; rfl
    simp [σ₀, hL, hR]
  have hterm1 : LinearMap.mul' R R
      (AlternatingMap.domCoprod.summand α β (Quotient.mk'' σ₁)
        (![v 0, v 1] ∘ finSumFinEquiv (m := 1) (n := 1))) =
      -(α ![v 1] * β ![v 0]) := by
    rw [AlternatingMap.domCoprod.summand_mk'']
    have hL : (fun i : Fin 1 ↦ (![v 0, v 1] : Fin 2 → L)
        (finSumFinEquiv (m := 1) (n := 1) (σ₁ (Sum.inl i)))) = ![v 1] := by
      ext i; fin_cases i; rfl
    have hR : (fun i : Fin 1 ↦ (![v 0, v 1] : Fin 2 → L)
        (finSumFinEquiv (m := 1) (n := 1) (σ₁ (Sum.inr i)))) = ![v 0] := by
      ext i; fin_cases i; rfl
    have hsign : Equiv.Perm.sign σ₁ = -1 := Equiv.Perm.sign_swap (by decide)
    simp [hsign, hL, hR]
  rw [hterm0, hterm1, sub_eq_add_neg]

/-- Skew-symmetry of the wedge product of two `1`-cochains. -/
theorem ceWedge₁₁_skew (α β : Cochain R L 1) :
    ceWedge₁₁ (R := R) (L := L) α β = -ceWedge₁₁ β α := by
  ext v
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hv]
  simp only [ceWedge₁₁_apply, neg_apply]
  ring

/-- The wedge square of a `1`-cochain vanishes. -/
@[simp]
theorem ceWedge₁₁_self (α : Cochain R L 1) :
    ceWedge₁₁ (R := R) (L := L) α α = 0 := by
  ext v
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hv]
  simp only [ceWedge₁₁_apply, zero_apply]
  ring

/-- Associativity of the wedge product on three `1`-cochains: `(α ∧ β) ∧ γ = α ∧ (β ∧ γ)`. -/
theorem ceWedge₂₁_ceWedge₁₁ (α β γ : Cochain R L 1) :
    ceWedge₂₁ (R := R) (L := L) (ceWedge₁₁ α β) γ = ceWedge₁₂ α (ceWedge₁₁ β γ) := by
  ext v
  have hv : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
  rw [hv]
  simp only [ceWedge₂₁_apply, ceWedge₁₂_apply, ceWedge₁₁_apply]
  ring

/-- Wedging a `1`-cochain `α` with `α ∧ β` vanishes identically. -/
@[simp]
theorem ceWedge₁₂_ceWedge₁₁_self (α β : Cochain R L 1) :
    ceWedge₁₂ (R := R) (L := L) α (ceWedge₁₁ α β) = 0 := by
  ext v
  have hv : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
  rw [hv]
  simp only [ceWedge₁₂_apply, ceWedge₁₁_apply, zero_apply]
  ring

/-- Graded Leibniz rule for the wedge product of two `1`-cochains:
`d₂ (α ∧ β) = (d₁ α) ∧ β - α ∧ (d₁ β)`. -/
theorem ceDiff_two_ceWedge₁₁ (α β : Cochain R L 1) :
    ceDiff R L 2 (ceWedge₁₁ α β) =
      ceWedge₂₁ (ceDiff R L 1 α) β - ceWedge₁₂ α (ceDiff R L 1 β) := by
  ext v
  have hv : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
  rw [hv, ceDiff_two_apply, sub_apply, ceWedge₂₁_apply, ceWedge₁₂_apply]
  simp only [ceWedge₁₁_apply, ceDiff_one_apply]
  ring

end Basic

section FieldDivision

variable {K : Type*} [Field K] {L : Type*} [LieRing L] [LieAlgebra K L]

/-- **One-form wedge division criterion**: over a field `K`, for a nonzero `1`-cochain `α`,
`α ∧ β = 0` holds if and only if `β` is a scalar multiple of `α`. -/
theorem ceWedge₁₁_eq_zero_iff {α β : Cochain K L 1} (hα : α ≠ 0) :
    ceWedge₁₁ (R := K) (L := L) α β = 0 ↔ ∃ c : K, β = c • α := by
  constructor
  · intro h
    have hex : ∃ u₀ : L, α ![u₀] ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hα
      ext v
      have hv : v = ![v 0] := by ext i; fin_cases i; rfl
      rw [hv]
      exact hall (v 0)
    obtain ⟨u₀, hu₀⟩ := hex
    refine ⟨β ![u₀] / α ![u₀], ?_⟩
    ext v
    have hv : v = ![v 0] := by ext i; fin_cases i; rfl
    rw [hv]
    have hpair : ceWedge₁₁ (R := K) (L := L) α β ![u₀, v 0] = 0 := by
      rw [h]
      rfl
    rw [ceWedge₁₁_apply, sub_eq_zero] at hpair
    simp only [smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, eq_div_iff hu₀]
    calc
      β ![v 0] * α ![u₀] = α ![u₀] * β ![v 0] := mul_comm _ _
      _ = α ![v 0] * β ![u₀] := hpair
      _ = β ![u₀] * α ![v 0] := mul_comm _ _
  · rintro ⟨c, rfl⟩
    rw [map_smul, ceWedge₁₁_self, smul_zero]

end FieldDivision

end LieAlgebra.TrivialCohomology
