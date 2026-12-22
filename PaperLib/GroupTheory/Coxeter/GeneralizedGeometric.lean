module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finsupp.Order
public import Mathlib.GroupTheory.Coxeter.Length
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RepresentationTheory.Basic
public import TauCeti.GroupTheory.Coxeter.Parabolic.Basic
public import TauCeti.GroupTheory.Coxeter.Parabolic.Product

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.GroupTheory.Coxeter.Dihedral

/-!
# Generalized Geometric Representations of Coxeter Systems

Let `M : CoxeterMatrix B` be a Coxeter matrix and `cs : CoxeterSystem M W` a Coxeter system.
A symmetric kernel `c : B → B → ℝ` is a generalized Gram matrix for `M`
(`CoxeterMatrix.IsGeneralizedGram M c`) if `c i j = -cos (π / M i j)` whenever `M i j ≠ 0`
(in particular `c i i = 1`) and `c i j ≤ -1` whenever `M i j = 0` (`∞`).

This generalizes Tits' standard geometric representation (where `c i j = -1` at `∞` entries) to
arbitrary off-diagonal entries `≤ -1` at `∞`, as needed in Dyer's root-system criterion for
reflection subgroups. We construct the bilinear form `CoxeterMatrix.generalizedForm`, the simple
reflections `CoxeterMatrix.generalizedReflection`, the orthogonal representation
`CoxeterSystem.generalizedRepresentation`, the sign criterion and faithfulness, and the positivity
preservation of simple reflections on non-simple positive roots.

## Main declarations

* `CoxeterMatrix.IsGeneralizedGram`: predicate that `c : B → B → ℝ` is a generalized Gram matrix
  for `M`.
* `CoxeterMatrix.end_mul_pow_eq_one_of_bilinForm`: abstract rank-two rotation order lemma for two
  orthogonal reflections across unit vectors with pairing `-cos (π / m)` (`m ≥ 2`).
* `CoxeterMatrix.generalizedForm` and `CoxeterMatrix.generalizedReflection`: symmetric bilinear
  form and simple reflections attached to `c`.
* `CoxeterSystem.generalizedRepresentation`: generalized geometric representation of `W` on
  `B →₀ ℝ`.
* `CoxeterSystem.generalizedRepresentation_single_pos_iff`,
  `CoxeterSystem.generalizedRepresentation_single_neg_iff`, and
  `CoxeterSystem.generalizedRepresentation_injective`: sign criterion and faithfulness.
* `CoxeterSystem.generalizedReflection_pos_of_pos_orbit`: a simple reflection keeps every positive
  orbit root other than its own simple root positive.
-/

public section

open Real Polynomial.Chebyshev

namespace CoxeterMatrix

section BilinearRotation

private lemma cos_rotation_step {u w c s : ℝ} (hs : s ≠ 0) (hsc : s ^ 2 = 1 - c ^ 2) :
    (4 * c ^ 2 - 1) * (u + c * (w / s)) - 2 * c * (w / s) =
      u * (2 * c ^ 2 - 1) - w * (2 * s * c) +
        c * ((w * (2 * c ^ 2 - 1) + u * (2 * s * c)) / s) := by
  field_simp
  linear_combination (2 * c * w) * hsc

private lemma sin_rotation_step {u w c s : ℝ} (hs : s ≠ 0) :
    2 * c * (u + c * (w / s)) - w / s = (w * (2 * c ^ 2 - 1) + u * (2 * s * c)) / s := by
  field_simp
  ring

/-- Abstract rank-two rotation relation for a symmetric bilinear form `B`: if `u, v` are unit
vectors with `B u v = -cos (π / m)` (`m ≥ 2`) and `r₁, r₂` are the corresponding `B`-orthogonal
reflections, then `(r₁ * r₂) ^ m = 1`. -/
theorem end_mul_pow_eq_one_of_bilinForm
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : LinearMap.BilinForm ℝ V} (hB : ∀ x y, B x y = B y x)
    {u v : V} (hu : B u u = 1) (hv : B v v = 1)
    {m : ℕ} (hm : 2 ≤ m) (huv : B u v = -cos (π / m))
    {r₁ r₂ : Module.End ℝ V}
    (hr₁ : ∀ x, r₁ x = x - (2 * B u x) • u)
    (hr₂ : ∀ x, r₂ x = x - (2 * B v x) • v) :
    (r₁ * r₂) ^ m = 1 := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs : sin (π / m) ≠ 0 :=
    (TauCeti.sin_pi_div_pos (by exact_mod_cast hm : (1 : ℝ) < m)).ne'
  have hden : (1 : ℝ) - cos (π / m) ^ 2 ≠ 0 := by
    rw [← Real.sin_sq]; exact pow_ne_zero 2 hs
  have hvu : B v u = -cos (π / m) := (hB v u).trans huv
  have hr₁_pair (a b : ℝ) :
      r₁ (a • u + b • v) = (2 * cos (π / m) * b - a) • u + b • v := by
    rw [hr₁, map_add, map_smul, map_smul, hu, huv, smul_eq_mul, smul_eq_mul]; module
  have hr₂_pair (a b : ℝ) :
      r₂ (a • u + b • v) = a • u + (2 * cos (π / m) * a - b) • v := by
    rw [hr₂, map_add, map_smul, map_smul, hvu, hv, smul_eq_mul, smul_eq_mul]; module
  have hstep (a b : ℝ) :
      (r₁ * r₂) (a • u + b • v) =
        ((4 * cos (π / m) ^ 2 - 1) * a - 2 * cos (π / m) * b) • u +
          (2 * cos (π / m) * a - b) • v := by
    rw [mul_apply_eq_comp, hr₂_pair, hr₁_pair]; module
  have hpow_u (k : ℕ) :
      ((r₁ * r₂) ^ k) u =
        (cos (2 * k * (π / m)) +
            cos (π / m) * (sin (2 * k * (π / m)) / sin (π / m))) • u +
          (sin (2 * k * (π / m)) / sin (π / m)) • v := by
    have hsc := Real.sin_sq (π / m)
    induction k with
    | zero => simp
    | succ k ih =>
      have hangle : 2 * ((k : ℝ) + 1) * (π / m) = 2 * k * (π / m) + 2 * (π / m) := by ring
      rw [pow_succ', mul_apply_eq_comp, ih, hstep]
      push_cast
      rw [hangle, Real.cos_add, Real.sin_add, Real.cos_two_mul, Real.sin_two_mul,
        cos_rotation_step hs hsc, sin_rotation_step hs]
  have hfix_u : ((r₁ * r₂) ^ m) u = u := by
    have hangle : 2 * (m : ℝ) * (π / m) = 2 * π := by field_simp
    rw [hpow_u m, hangle, Real.cos_two_pi, Real.sin_two_pi]; simp
  have hpow_v_inv (k : ℕ) :
      ((r₂ * r₁) ^ k) v =
        (cos (2 * k * (π / m)) +
            cos (π / m) * (sin (2 * k * (π / m)) / sin (π / m))) • v +
          (sin (2 * k * (π / m)) / sin (π / m)) • u := by
    have hsc := Real.sin_sq (π / m)
    have hstep' (a b : ℝ) :
        (r₂ * r₁) (a • v + b • u) =
          ((4 * cos (π / m) ^ 2 - 1) * a - 2 * cos (π / m) * b) • v +
            (2 * cos (π / m) * a - b) • u := by
      rw [mul_apply_eq_comp, add_comm (a • v), hr₁_pair, hr₂_pair]; module
    induction k with
    | zero => simp
    | succ k ih =>
      have hangle : 2 * ((k : ℝ) + 1) * (π / m) = 2 * k * (π / m) + 2 * (π / m) := by ring
      rw [pow_succ', mul_apply_eq_comp, ih, hstep']
      push_cast
      rw [hangle, Real.cos_add, Real.sin_add, Real.cos_two_mul, Real.sin_two_mul,
        cos_rotation_step hs hsc, sin_rotation_step hs]
  have hfix_v_inv : ((r₂ * r₁) ^ m) v = v := by
    have hangle : 2 * (m : ℝ) * (π / m) = 2 * π := by field_simp
    rw [hpow_v_inv m, hangle, Real.cos_two_pi, Real.sin_two_pi]; simp
  have hr₁_sq : r₁ * r₁ = 1 := LinearMap.ext fun x ↦ by
    simp only [mul_apply_eq_comp, one_apply_eq_self, hr₁, map_sub, map_smul, hu, smul_eq_mul]
    module
  have hr₂_sq : r₂ * r₂ = 1 := LinearMap.ext fun x ↦ by
    simp only [mul_apply_eq_comp, one_apply_eq_self, hr₂, map_sub, map_smul, hv, smul_eq_mul]
    module
  have hmul_inv : (r₁ * r₂) * (r₂ * r₁) = 1 := by
    rw [mul_assoc, ← mul_assoc r₂, hr₂_sq, one_mul, hr₁_sq]
  have hfix_v : ((r₁ * r₂) ^ m) v = v := by
    have hinv := LinearMap.congr_fun (pow_mul_pow_eq_one m hmul_inv) v
    rwa [mul_apply_eq_comp, hfix_v_inv, one_apply_eq_self] at hinv
  have hfix_orth {w : V} (hwu : B u w = 0) (hwv : B v w = 0) (k : ℕ) :
      ((r₁ * r₂) ^ k) w = w := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, mul_apply_eq_comp, hr₂, hwv]
      simp [hr₁, hwu]
  refine LinearMap.ext fun x ↦ ?_
  rw [one_apply_eq_self]
  let a := (B u x + cos (π / m) * B v x) / (1 - cos (π / m) ^ 2)
  let b := (B v x + cos (π / m) * B u x) / (1 - cos (π / m) ^ 2)
  have hwu : B u (x - (a • u + b • v)) = 0 := by
    simp only [map_sub, map_add, map_smul, smul_eq_mul, hu, huv, a, b]
    field_simp; ring
  have hwv : B v (x - (a • u + b • v)) = 0 := by
    simp only [map_sub, map_add, map_smul, smul_eq_mul, hv, hvu, a, b]
    field_simp; ring
  rw [← sub_add_cancel x (a • u + b • v), map_add, hfix_orth hwu hwv m, map_add, map_smul,
    map_smul, hfix_u, hfix_v]

end BilinearRotation

/-! ### Generalized Gram matrices, bilinear forms, and reflections -/

section GeneralizedForm

variable {B : Type*} (M : CoxeterMatrix B)

/-- A symmetric kernel `c : B → B → ℝ` is a generalized Gram matrix for `M` if
`c i j = -cos (π / M i j)` whenever `M i j ≠ 0` and `c i j ≤ -1` whenever `M i j = 0`. -/
def IsGeneralizedGram (c : B → B → ℝ) : Prop :=
  (∀ i j, c i j = c j i) ∧
  (∀ i j, M i j ≠ 0 → c i j = -cos (π / M i j)) ∧
  (∀ i j, M i j = 0 → c i j ≤ -1)

theorem isGeneralizedGram_def (c : B → B → ℝ) :
    M.IsGeneralizedGram c =
      ((∀ i j, c i j = c j i) ∧
        (∀ i j, M i j ≠ 0 → c i j = -cos (π / M i j)) ∧
        (∀ i j, M i j = 0 → c i j ≤ -1)) := (rfl)

/-- Unfolding characterization of `CoxeterMatrix.IsGeneralizedGram`. -/
@[simp, grind =]
theorem isGeneralizedGram_iff {c : B → B → ℝ} :
    M.IsGeneralizedGram c ↔
      (∀ i j, c i j = c j i) ∧
      (∀ i j, M i j ≠ 0 → c i j = -cos (π / M i j)) ∧
      (∀ i j, M i j = 0 → c i j ≤ -1) := Iff.rfl

/-- The standard Coxeter Gram matrix `fun i j ↦ -cos (π / M i j)` is a generalized Gram matrix. -/
theorem isGeneralizedGram_standard :
    M.IsGeneralizedGram (fun i j ↦ -cos (π / M i j)) :=
  ⟨fun i j ↦ by dsimp only; rw [M.symmetric i j], fun _ _ _ ↦ rfl, fun i j h0 ↦ by simp [h0]⟩

/-- Diagonal entries of a generalized Gram matrix equal `1`. -/
theorem IsGeneralizedGram.diag {M : CoxeterMatrix B} {c : B → B → ℝ}
    (hc : M.IsGeneralizedGram c) (i : B) : c i i = 1 := by
  simpa [M.diagonal] using hc.2.1 i i (by rw [M.diagonal]; exact one_ne_zero)

/-- The bilinear form on `B →₀ ℝ` whose Gram matrix in the standard basis is `c`. -/
noncomputable def generalizedForm (c : B → B → ℝ) : LinearMap.BilinForm ℝ (B →₀ ℝ) :=
  Finsupp.linearCombination ℝ fun i ↦ Finsupp.linearCombination ℝ fun j ↦ c i j

theorem generalizedForm_def (c : B → B → ℝ) :
    generalizedForm c =
      Finsupp.linearCombination ℝ fun i ↦ Finsupp.linearCombination ℝ fun j ↦ c i j := (rfl)

@[simp]
theorem generalizedForm_single_single (c : B → B → ℝ) (i j : B) (a b : ℝ) :
    generalizedForm c (Finsupp.single i a) (Finsupp.single j b) = a * b * c i j := by
  simp only [generalizedForm, Finsupp.linearCombination_single, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- Symmetry of `generalizedForm c` for a generalized Gram matrix `c`. -/
theorem generalizedForm_comm {M : CoxeterMatrix B} {c : B → B → ℝ}
    (hc : M.IsGeneralizedGram c) (u v : B →₀ ℝ) :
    generalizedForm c u v = generalizedForm c v u := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u₁ u₂ h₁ h₂ => simp [h₁, h₂]
  | single i a =>
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v₁ v₂ h₁ h₂ => simp [h₁, h₂]
    | single j b =>
      rw [generalizedForm_single_single, generalizedForm_single_single, hc.1 i j]; ring

/-- Every basis vector has unit norm under `generalizedForm c`. -/
theorem generalizedForm_single_self {M : CoxeterMatrix B} {c : B → B → ℝ}
    (hc : M.IsGeneralizedGram c) (i : B) :
    generalizedForm c (Finsupp.single i 1) (Finsupp.single i 1) = 1 := by
  rw [generalizedForm_single_single, hc.diag i]; ring

/-- The `i`-th generalized reflection `v ↦ v - 2 B_c(αᵢ, v) αᵢ` on `B →₀ ℝ`. -/
noncomputable def generalizedReflection (c : B → B → ℝ) (i : B) : Module.End ℝ (B →₀ ℝ) :=
  LinearMap.id -
    (LinearMap.toSpanSingleton ℝ (B →₀ ℝ) (Finsupp.single i 1)).comp
      ((2 : ℝ) • generalizedForm c (Finsupp.single i 1))

theorem generalizedReflection_def (c : B → B → ℝ) (i : B) :
    generalizedReflection c i =
      LinearMap.id -
        (LinearMap.toSpanSingleton ℝ (B →₀ ℝ) (Finsupp.single i 1)).comp
          ((2 : ℝ) • generalizedForm c (Finsupp.single i 1)) := (rfl)

@[simp]
theorem generalizedReflection_apply (c : B → B → ℝ) (i : B) (v : B →₀ ℝ) :
    generalizedReflection c i v =
      v - (2 * generalizedForm c (Finsupp.single i 1) v) • Finsupp.single i 1 := by
  simp [generalizedReflection, LinearMap.toSpanSingleton_apply]

/-- The `i`-th generalized reflection negates `Finsupp.single i 1`. -/
theorem generalizedReflection_apply_single_self {M : CoxeterMatrix B} {c : B → B → ℝ}
    (hc : M.IsGeneralizedGram c) (i : B) :
    generalizedReflection c i (Finsupp.single i 1) = -Finsupp.single i (1 : ℝ) := by
  rw [generalizedReflection_apply, generalizedForm_single_self hc]; module

private lemma generalizedReflection_apply_pair {M : CoxeterMatrix B} {c : B → B → ℝ}
    (hc : M.IsGeneralizedGram c) (i j : B) (a b : ℝ) :
    generalizedReflection c i (a • Finsupp.single i 1 + b • Finsupp.single j 1) =
      (2 * (-c i j) * b - a) • Finsupp.single i 1 + b • Finsupp.single j 1 := by
  simp only [generalizedReflection_apply, map_add, map_smul, generalizedForm_single_single,
    hc.diag i, one_mul]
  module

/-- A generalized reflection changes only the `i`-th coordinate of a vector. -/
theorem generalizedReflection_apply_apply_of_ne (c : B → B → ℝ) {i j : B} (h : j ≠ i)
    (v : B →₀ ℝ) : generalizedReflection c i v j = v j := by
  simp [generalizedReflection_apply, h.symm]

/-- Each generalized reflection is an involution. -/
theorem generalizedReflection_mul_self {M : CoxeterMatrix B} {c : B → B → ℝ}
    (hc : M.IsGeneralizedGram c) (i : B) :
    generalizedReflection c i * generalizedReflection c i = 1 := LinearMap.ext fun v ↦ by
  simp only [mul_apply_eq_comp, one_apply_eq_self, generalizedReflection_apply, map_sub, map_smul,
    generalizedForm_single_single, hc.diag i, one_mul]
  module

/-- Each generalized reflection is orthogonal for `generalizedForm c`. -/
theorem generalizedForm_generalizedReflection {M : CoxeterMatrix B} {c : B → B → ℝ}
    (hc : M.IsGeneralizedGram c) (i : B) (u v : B →₀ ℝ) :
    generalizedForm c (generalizedReflection c i u) (generalizedReflection c i v) =
      generalizedForm c u v := by
  simp only [generalizedReflection_apply, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, generalizedForm_single_self hc,
    generalizedForm_comm hc (Finsupp.single i 1) u]
  ring

/-- The generalized reflections attached to a generalized Gram matrix satisfy the Coxeter
relations of `M`. -/
theorem isLiftable_generalizedReflection {M : CoxeterMatrix B} {c : B → B → ℝ}
    (hc : M.IsGeneralizedGram c) : M.IsLiftable (generalizedReflection c) := fun i j ↦ by
  rcases eq_or_ne i j with rfl | hne
  · rw [M.diagonal, pow_one, generalizedReflection_mul_self hc]
  · by_cases h0 : M i j = 0
    · rw [h0, pow_zero]
    · have hm2 : 2 ≤ M i j := by
        have := M.off_diagonal i j hne; omega
      exact end_mul_pow_eq_one_of_bilinForm (generalizedForm_comm hc)
        (generalizedForm_single_self hc i) (generalizedForm_single_self hc j)
        hm2 (by rw [generalizedForm_single_single, hc.2.1 i j h0]; ring)
        (generalizedReflection_apply c i) (generalizedReflection_apply c j)

end GeneralizedForm

end CoxeterMatrix

/-! ### Generalized geometric representation and sign criterion -/

namespace CoxeterSystem

section GeneralizedRepresentation

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The generalized geometric representation of `cs` attached to a generalized Gram matrix `c`. -/
noncomputable def generalizedRepresentation {c : B → B → ℝ} (hc : M.IsGeneralizedGram c) :
    Representation ℝ W (B →₀ ℝ) :=
  cs.lift ⟨CoxeterMatrix.generalizedReflection c, CoxeterMatrix.isLiftable_generalizedReflection hc⟩

@[simp]
theorem generalizedRepresentation_simple {c : B → B → ℝ} (hc : M.IsGeneralizedGram c) (i : B) :
    cs.generalizedRepresentation hc (cs.simple i) = CoxeterMatrix.generalizedReflection c i :=
  cs.lift_apply_simple (CoxeterMatrix.isLiftable_generalizedReflection hc) i

/-- Right-multiplying by `cs.simple i` negates the image of the `i`-th simple root. -/
theorem generalizedRepresentation_mul_simple_single {c : B → B → ℝ}
    (hc : M.IsGeneralizedGram c) (w : W) (i : B) :
    cs.generalizedRepresentation hc (w * cs.simple i) (Finsupp.single i 1) =
      -cs.generalizedRepresentation hc w (Finsupp.single i 1) := by
  rw [map_mul, mul_apply_eq_comp, generalizedRepresentation_simple,
    CoxeterMatrix.generalizedReflection_apply_single_self hc, map_neg]

/-- The generalized geometric representation is orthogonal for `CoxeterMatrix.generalizedForm c`. -/
theorem generalizedForm_generalizedRepresentation {c : B → B → ℝ}
    (hc : M.IsGeneralizedGram c) (w : W) (u v : B →₀ ℝ) :
    CoxeterMatrix.generalizedForm c
        (cs.generalizedRepresentation hc w u) (cs.generalizedRepresentation hc w v) =
      CoxeterMatrix.generalizedForm c u v := by
  induction w using cs.simple_induction generalizing u v with
  | simple i =>
    rw [generalizedRepresentation_simple, CoxeterMatrix.generalizedForm_generalizedReflection hc]
  | one => simp
  | mul w₁ w₂ h₁ h₂ => rw [map_mul, mul_apply_eq_comp, mul_apply_eq_comp, h₁, h₂]

private noncomputable def chebyshevCoeff (d : ℝ) (n : ℕ) : ℝ :=
  (U ℝ ((n : ℤ) - 1)).eval d

private lemma chebyshevCoeff_add_two (d : ℝ) (n : ℕ) :
    chebyshevCoeff d (n + 2) = 2 * d * chebyshevCoeff d (n + 1) - chebyshevCoeff d n := by
  unfold chebyshevCoeff
  push_cast
  rw [show (n : ℤ) + 2 - 1 = (n : ℤ) - 1 + 2 by omega, U_add_two]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_X, sub_add_cancel, add_sub_cancel_right]

private lemma chebyshevCoeff_nonneg_of_one_le {d : ℝ} (hd : 1 ≤ d) (n : ℕ) :
    0 ≤ chebyshevCoeff d n ∧ chebyshevCoeff d n ≤ chebyshevCoeff d (n + 1) := by
  induction n with
  | zero => simp [chebyshevCoeff]
  | succ n ih =>
    refine ⟨le_trans ih.1 ih.2, ?_⟩
    rw [chebyshevCoeff_add_two]
    nlinarith [ih.1, ih.2]

private lemma chebyshevCoeff_nonneg_of_cos {m : ℕ} (hm : 2 ≤ m) {n : ℕ} (hn : n ≤ m) :
    0 ≤ chebyshevCoeff (cos (π / m)) n := by
  have hsin : 0 < sin (π / m) := TauCeti.sin_pi_div_pos (by exact_mod_cast (by omega : 1 < m))
  have heq : chebyshevCoeff (cos (π / m)) n = sin (n * (π / m)) / sin (π / m) := by
    apply (eq_div_iff hsin.ne').2
    simp [chebyshevCoeff]
  rw [heq]
  refine div_nonneg (sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_) hsin.le
  have hcast : (n : ℝ) ≤ m := by exact_mod_cast hn
  calc
    (n : ℝ) * (π / m) ≤ (m : ℝ) * (π / m) := mul_le_mul_of_nonneg_right hcast (by positivity)
    _ = π := mul_div_cancel₀ π (Nat.cast_ne_zero.mpr (by omega))

private lemma generalizedRepresentation_alternatingWord {c : B → B → ℝ}
    (hc : M.IsGeneralizedGram c) (i j : B) (k : ℕ) :
    cs.generalizedRepresentation hc (cs.wordProd (alternatingWord i j k)) (Finsupp.single i 1) =
      if Even k then
        chebyshevCoeff (-c i j) (k + 1) • Finsupp.single i 1 +
          chebyshevCoeff (-c i j) k • Finsupp.single j 1
      else
        chebyshevCoeff (-c i j) k • Finsupp.single i 1 +
          chebyshevCoeff (-c i j) (k + 1) • Finsupp.single j 1 := by
  classical
  induction k with
  | zero => simp [alternatingWord, wordProd_nil, chebyshevCoeff]
  | succ k ih =>
    rw [alternatingWord_succ', wordProd_cons, map_mul, mul_apply_eq_comp, ih]
    by_cases hk : Even k
    · have hk' : ¬ Even (k + 1) := by simp only [Nat.even_iff] at *; omega
      simp only [hk, hk', ite_true, ite_false, generalizedRepresentation_simple]
      rw [add_comm (chebyshevCoeff (-c i j) (k + 1) • _),
        CoxeterMatrix.generalizedReflection_apply_pair hc j i, hc.1 j i, chebyshevCoeff_add_two]
      module
    · have hk' : Even (k + 1) := by simp only [Nat.even_iff] at *; omega
      simp only [hk, hk', ite_true, ite_false, generalizedRepresentation_simple]
      rw [CoxeterMatrix.generalizedReflection_apply_pair hc i j, chebyshevCoeff_add_two]

private lemma generalizedRankTwo_nonneg {c : B → B → ℝ} (hc : M.IsGeneralizedGram c)
    (i j : B) {k : ℕ} (hk : k < M i j ∨ M i j = 0) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
      cs.generalizedRepresentation hc (cs.wordProd (alternatingWord i j k)) (Finsupp.single i 1) =
        a • Finsupp.single i 1 + b • Finsupp.single j 1 := by
  have hnonneg (n : ℕ) (hn : n ≤ M i j ∨ M i j = 0) : 0 ≤ chebyshevCoeff (-c i j) n := by
    by_cases hm0 : M i j = 0
    · exact (chebyshevCoeff_nonneg_of_one_le (by linarith [hc.2.2 i j hm0]) n).1
    · have hle : n ≤ M i j := hn.resolve_right hm0
      rw [hc.2.1 i j hm0, neg_neg]
      by_cases hm1 : M i j = 1
      · have : n = 0 ∨ n = 1 := by omega
        rcases this with rfl | rfl <;> simp [chebyshevCoeff]
      · exact chebyshevCoeff_nonneg_of_cos (by omega) hle
  have h₀ := hnonneg k (by omega)
  have h₁ := hnonneg (k + 1) (by omega)
  rw [generalizedRepresentation_alternatingWord]
  split_ifs
  · exact ⟨_, _, h₁, h₀, rfl⟩
  · exact ⟨_, _, h₀, h₁, rfl⟩

private lemma exists_nonneg_generalizedRepresentation_of_mem_parabolic_pair {c : B → B → ℝ}
    (hc : M.IsGeneralizedGram c) {i j : B} {v : W}
    (hv : v ∈ cs.parabolic {i, j}) (hvi : ¬ cs.IsRightDescent v i) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
      cs.generalizedRepresentation hc v (Finsupp.single i 1) =
        a • Finsupp.single i 1 + b • Finsupp.single j 1 := by
  have hlen := cs.not_isRightDescent_iff.mp hvi
  have hword : cs.wordProd (alternatingWord i j (cs.length v)) = v := by
    refine (cs.wordProd_alternatingWord_eq_of_mem_parabolic_pair hv).elim id fun h ↦ ?_
    rcases hk : cs.length v with - | k
    · simp [cs.length_eq_zero_iff.mp hk, alternatingWord]
    · rw [hk, alternatingWord_succ, wordProd_concat] at h
      have hle := cs.length_wordProd_le (alternatingWord i j k)
      rw [length_alternatingWord] at hle
      rw [← h, cs.simple_mul_simple_cancel_right, h] at hlen
      omega
  have hred : cs.IsReduced (alternatingWord j i (cs.length v + 1)) := by
    rw [IsReduced, alternatingWord_succ, wordProd_concat, hword, hlen, List.concat_eq_append,
      List.length_append, length_alternatingWord, List.length_singleton]
  have hk : cs.length v < M i j ∨ M i j = 0 := by
    by_contra hcon
    rw [not_or, not_lt] at hcon
    rw [← M.symmetric j i] at hcon
    exact cs.not_isReduced_alternatingWord j i hcon.2 (by omega) hred
  rw [← hword]
  exact generalizedRankTwo_nonneg cs hc i j hk

private lemma generalizedRepresentation_single_pos {c : B → B → ℝ} (hc : M.IsGeneralizedGram c)
    {w : W} {i : B} (h : ¬ cs.IsRightDescent w i) :
    0 < cs.generalizedRepresentation hc w (Finsupp.single i 1) := by
  have hnonneg : ∀ (n : ℕ) (w : W) (i : B), cs.length w = n → ¬ cs.IsRightDescent w i →
      0 ≤ cs.generalizedRepresentation hc w (Finsupp.single i 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro w i hn hnd
      rcases eq_or_ne w 1 with rfl | hw
      · simp
      obtain ⟨j, hj⟩ := cs.exists_rightDescent_of_ne_one hw
      obtain ⟨⟨u, v⟩, ⟨hu, hv, huv⟩, -⟩ := cs.existsUnique_isMinimalCosetRep_mul {i, j} w
      dsimp only at hu hv huv
      subst huv
      have hu' := cs.isMinimalCosetRep_iff.mp hu
      have hlen := cs.length_mul_of_isMinimalCosetRep hu hv
      have hv₁ : v ≠ 1 := by
        rintro rfl; exact hu' j (by simp) (by simpa using hj)
      have hvpos : 0 < cs.length v := Nat.pos_of_ne_zero (mt cs.length_eq_zero_iff.mp hv₁)
      have hvi : ¬ cs.IsRightDescent v i := fun hd ↦ hnd <| by
        rw [IsRightDescent] at hd ⊢
        rw [mul_assoc, cs.length_mul_of_isMinimalCosetRep hu
          (mul_mem hv (cs.simple_mem_parabolic (by simp))), hlen]
        omega
      obtain ⟨a, b, ha, hb, hab⟩ :=
        exists_nonneg_generalizedRepresentation_of_mem_parabolic_pair cs hc hv hvi
      rw [map_mul, mul_apply_eq_comp, hab, map_add, map_smul, map_smul]
      exact add_nonneg
        (smul_nonneg ha (ih (cs.length u) (by omega) u i rfl (hu' i (by simp))))
        (smul_nonneg hb (ih (cs.length u) (by omega) u j rfl (hu' j (by simp))))
  exact lt_of_le_of_ne (hnonneg (cs.length w) w i rfl h)
    ((map_ne_zero_iff _ ((cs.generalizedRepresentation hc).apply_bijective w).injective).mpr
      (Finsupp.single_ne_zero.mpr one_ne_zero)).symm

private lemma generalizedRepresentation_single_neg {c : B → B → ℝ} (hc : M.IsGeneralizedGram c)
    {w : W} {i : B} (h : cs.IsRightDescent w i) :
    cs.generalizedRepresentation hc w (Finsupp.single i 1) < 0 := by
  have hpos := generalizedRepresentation_single_pos cs hc
    (cs.isRightDescent_iff_not_isRightDescent_mul.mp h)
  rwa [cs.generalizedRepresentation_mul_simple_single hc, neg_pos] at hpos

/-- Positive sign criterion for `CoxeterSystem.generalizedRepresentation`: the root image
`ρ_c(w) αᵢ` is strictly positive if and only if `i` is not a right descent of `w`. -/
theorem generalizedRepresentation_single_pos_iff {c : B → B → ℝ} (hc : M.IsGeneralizedGram c)
    (w : W) (i : B) :
    0 < cs.generalizedRepresentation hc w (Finsupp.single i 1) ↔ ¬ cs.IsRightDescent w i :=
  ⟨fun hpos hd ↦ lt_asymm hpos (generalizedRepresentation_single_neg cs hc hd),
    generalizedRepresentation_single_pos cs hc⟩

/-- Negative sign criterion for `CoxeterSystem.generalizedRepresentation`: the root image
`ρ_c(w) αᵢ` is strictly negative if and only if `i` is a right descent of `w`. -/
theorem generalizedRepresentation_single_neg_iff {c : B → B → ℝ} (hc : M.IsGeneralizedGram c)
    (w : W) (i : B) :
    cs.generalizedRepresentation hc w (Finsupp.single i 1) < 0 ↔ cs.IsRightDescent w i :=
  ⟨fun hneg ↦ by_contra fun hd ↦ lt_asymm hneg (generalizedRepresentation_single_pos cs hc hd),
    generalizedRepresentation_single_neg cs hc⟩

/-- Every generalized geometric representation of a Coxeter system is faithful. -/
theorem generalizedRepresentation_injective {c : B → B → ℝ} (hc : M.IsGeneralizedGram c) :
    Function.Injective (cs.generalizedRepresentation hc) := by
  refine (injective_iff_map_eq_one _).mpr fun w hw ↦ by_contra fun hw₁ ↦ ?_
  obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hw₁
  have hneg := generalizedRepresentation_single_neg cs hc hi
  rw [hw, one_apply_eq_self] at hneg
  exact (Finsupp.single_nonneg.mpr zero_le_one).not_gt hneg

/-- Every orbit root `ρ_c(w) αᵢ` in a generalized geometric representation is either positive or
negative. -/
theorem generalizedRepresentation_single_pos_or_neg {c : B → B → ℝ} (hc : M.IsGeneralizedGram c)
    (w : W) (i : B) :
    0 < cs.generalizedRepresentation hc w (Finsupp.single i 1) ∨
      cs.generalizedRepresentation hc w (Finsupp.single i 1) < 0 := by
  by_cases hd : cs.IsRightDescent w i
  · exact Or.inr (generalizedRepresentation_single_neg cs hc hd)
  · exact Or.inl (generalizedRepresentation_single_pos cs hc hd)

/-- A generalized simple reflection keeps every positive orbit root distinct from its own simple
root positive. -/
theorem generalizedReflection_pos_of_pos_orbit {c : B → B → ℝ} (hc : M.IsGeneralizedGram c)
    {w : W} {j i : B}
    (hpos : 0 < cs.generalizedRepresentation hc w (Finsupp.single j 1))
    (hne : cs.generalizedRepresentation hc w (Finsupp.single j 1) ≠ Finsupp.single i 1) :
    0 < CoxeterMatrix.generalizedReflection c i
      (cs.generalizedRepresentation hc w (Finsupp.single j 1)) := by
  set v := cs.generalizedRepresentation hc w (Finsupp.single j 1)
  have horb : CoxeterMatrix.generalizedReflection c i v =
      cs.generalizedRepresentation hc (cs.simple i * w) (Finsupp.single j 1) := by
    rw [map_mul, mul_apply_eq_comp, cs.generalizedRepresentation_simple hc]
  rw [horb]
  refine (cs.generalizedRepresentation_single_pos_or_neg hc (cs.simple i * w) j).resolve_right
    fun hneg ↦ ?_
  rw [← horb] at hneg
  have hsupp (k : B) (hk : k ≠ i) : v k = 0 := by
    have h₁ := hneg.le k
    rw [CoxeterMatrix.generalizedReflection_apply_apply_of_ne c hk] at h₁
    exact le_antisymm h₁ (hpos.le k)
  have hv_single : v = Finsupp.single i (v i) := by
    ext k
    by_cases hk : k = i
    · simp [hk]
    · simp [hsupp k hk, Ne.symm hk]
  have hnorm : CoxeterMatrix.generalizedForm c v v = 1 := by
    change CoxeterMatrix.generalizedForm c
        (cs.generalizedRepresentation hc w (Finsupp.single j 1))
        (cs.generalizedRepresentation hc w (Finsupp.single j 1)) = 1
    rw [cs.generalizedForm_generalizedRepresentation hc,
      CoxeterMatrix.generalizedForm_single_self hc]
  rw [hv_single, CoxeterMatrix.generalizedForm_single_single, hc.diag i, mul_one] at hnorm
  rcases mul_self_eq_one_iff.mp hnorm with h1 | hm1
  · exact hne (by rwa [h1] at hv_single)
  · rw [hm1, Finsupp.single_neg] at hv_single
    rw [hv_single, neg_pos] at hpos
    exact (Finsupp.single_nonneg.mpr zero_le_one).not_gt hpos

end GeneralizedRepresentation

end CoxeterSystem

/-! ### Non-vacuity and non-tautology witnesses for `IsGeneralizedGram` -/

namespace CoxeterMatrix

section Witnesses

/-- Positive witness for `CoxeterMatrix.IsGeneralizedGram` with a strict inequality `< -1` at an
infinite Coxeter entry on the nontrivial index type `Fin 2`. -/
theorem exists_isGeneralizedGram_strict_finTwo :
    ∃ (M : CoxeterMatrix (Fin 2)) (c : Fin 2 → Fin 2 → ℝ),
      Nontrivial (Fin 2) ∧ M.IsGeneralizedGram c ∧ c 0 1 < -1 := by
  let M : CoxeterMatrix (Fin 2) :=
    { M := Matrix.of fun i j ↦ if i = j then 1 else 0
      isSymm := Matrix.ext fun i j ↦ by simp [eq_comm]
      diagonal := fun i ↦ by simp
      off_diagonal := fun i j hne ↦ by simp [hne] }
  let c : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 1 else -2
  refine ⟨M, c, inferInstance, ⟨fun i j ↦ by simp [c, eq_comm], fun i j hne0 ↦ ?_,
    fun i j h0 ↦ ?_⟩, by simp [c]⟩
  · have hij : i = j := by
      by_contra hne
      exact hne0 (by simp [M, hne])
    subst hij
    simp [M, c]
  · have hne : i ≠ j := by
      rintro rfl
      simp [M] at h0
    simp [c, hne]

/-- Negative witness for `CoxeterMatrix.IsGeneralizedGram` on the nontrivial Coxeter matrix
`CoxeterMatrix.A 2`: the constant-zero kernel fails the diagonal condition `c 0 0 = 1`. -/
theorem exists_not_isGeneralizedGram_A2 :
    ∃ c : Fin 2 → Fin 2 → ℝ, Nontrivial (Fin 2) ∧ ¬ (CoxeterMatrix.A 2).IsGeneralizedGram c := by
  refine ⟨fun _ _ ↦ 0, inferInstance, fun hc ↦ ?_⟩
  have h1 := hc.diag 0
  norm_num at h1

end Witnesses

end CoxeterMatrix
