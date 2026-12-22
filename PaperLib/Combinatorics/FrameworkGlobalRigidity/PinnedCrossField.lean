module

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.GenericRigidity
public import PaperLib.Combinatorics.FrameworkGlobalRigidity.PlanarConnelly

import PaperLib.Combinatorics.FrameworkGlobalRigidity.GenericRegularValue
import PaperLib.Combinatorics.FrameworkGlobalRigidity.Hendrickson
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Pinned Planar Coordinates, Reflection Symmetry, and Cross-Product Vector Fields

Coordinate infrastructure for planar bar-and-joint frameworks with an edge $s(a, b)$ pinned at
$(p(a), p(b))$, together with the reflection involution across the line through $p(a), p(b)$ and
the determinant cross-product vector field tangent to pinned edge-length fibers.

## Main declarations

* `EuclideanGeometry.pinCfg`, `EuclideanGeometry.unpinCfg`, `EuclideanGeometry.flatPin`,
  `EuclideanGeometry.reflectPin`, `EuclideanGeometry.eq_or_eq_reflectPin_of_areFrameworkCongruent`,
  `EuclideanGeometry.reflectPin_unpinCfg_ne`.
* `EuclideanGeometry.jacMat`, `EuclideanGeometry.gradPin`, `EuclideanGeometry.augMat`,
  `EuclideanGeometry.crossVec`, `EuclideanGeometry.crossVec_dotProduct_gradPin_eq_zero`,
  `EuclideanGeometry.exists_sign_crossVec_reflectPin`,
  `EuclideanGeometry.reflectPin_ne_self_of_linearIndependent`.
-/

@[expose] public section

open scoped EuclideanGeometry InnerProductSpace Matrix NNReal Topology
open EuclideanSpace SimpleGraph

namespace EuclideanGeometry

/-! ### 1. Pinned Coordinates, Reflection Involution, and Congruence Classification -/

section PinnedCoordinates

variable {V : Type*}

/-- Vertices other than the two pinned vertices `a` and `b`. -/
abbrev PinVert (a b : V) := {v : V // v ≠ a ∧ v ≠ b}

/-- Free Cartesian coordinates of the unpinned vertices `V \ {a, b}`. -/
abbrev PinCoord (a b : V) := PinVert a b × Fin 2

/-- Reconstruct a planar configuration from free coordinates `z`, pinning `a ↦ p a`, `b ↦ p b`. -/
noncomputable def pinCfg [DecidableEq V] (p : V → EuclideanSpace ℝ (Fin 2))
    (a b : V) (z : PinCoord a b → ℝ) : V → EuclideanSpace ℝ (Fin 2) := fun v ↦
  if hva : v = a then p a
  else if hvb : v = b then p b
  else WithLp.toLp 2 fun k : Fin 2 ↦ z (⟨v, hva, hvb⟩, k)

/-- Extract the free coordinates of a configuration `p`. -/
def unpinCfg (p : V → EuclideanSpace ℝ (Fin 2)) (a b : V) : PinCoord a b → ℝ :=
  fun j ↦ p j.1.val j.2

@[simp] theorem pinCfg_a [DecidableEq V] (p : V → EuclideanSpace ℝ (Fin 2)) (a b : V)
    (z : PinCoord a b → ℝ) : pinCfg p a b z a = p a := by
  simp [pinCfg]

theorem pinCfg_b [DecidableEq V] (p : V → EuclideanSpace ℝ (Fin 2)) {a b : V}
    (hab : a ≠ b) (z : PinCoord a b → ℝ) : pinCfg p a b z b = p b := by
  simp [pinCfg, hab.symm]

theorem pinCfg_of_ne [DecidableEq V] (p : V → EuclideanSpace ℝ (Fin 2)) (a b : V)
    (z : PinCoord a b → ℝ) {v : V} (hva : v ≠ a) (hvb : v ≠ b) (k : Fin 2) :
    pinCfg p a b z v k = z (⟨v, hva, hvb⟩, k) := by
  simp [pinCfg, hva, hvb]

@[simp] theorem pinCfg_unpinCfg [DecidableEq V] (p : V → EuclideanSpace ℝ (Fin 2)) (a b : V) :
    pinCfg p a b (unpinCfg p a b) = p := by
  funext v
  by_cases hva : v = a
  · subst hva; exact pinCfg_a p v b _
  · by_cases hvb : v = b
    · subst hvb; simp [pinCfg, hva]
    · ext k; simp [pinCfg, unpinCfg, hva, hvb]

/-- Flattened `V × Fin 2 → ℝ` coordinates of `pinCfg p a b z`. -/
noncomputable def flatPin [DecidableEq V] (p : V → EuclideanSpace ℝ (Fin 2))
    (a b : V) (z : PinCoord a b → ℝ) : V × Fin 2 → ℝ :=
  flatConfig (pinCfg p a b z)

theorem flatPin_unpinCfg [DecidableEq V] (p : V → EuclideanSpace ℝ (Fin 2)) (a b : V) :
    flatPin p a b (unpinCfg p a b) = flatConfig p := by
  simp [flatPin, pinCfg_unpinCfg]

/-- Equivalence splitting `V × Fin 2` into pinned coordinates `(Bool × Fin 2)` and free
coordinates `PinCoord a b`. -/
def pinCoordEquiv [DecidableEq V] {a b : V} (hab : a ≠ b) :
    (Bool × Fin 2) ⊕ PinCoord a b ≃ V × Fin 2 where
  toFun := Sum.elim (fun bk ↦ (if bk.1 then b else a, bk.2)) (fun j ↦ (j.1.val, j.2))
  invFun x :=
    if hva : x.1 = a then Sum.inl (false, x.2)
    else if hvb : x.1 = b then Sum.inl (true, x.2)
    else Sum.inr (⟨x.1, hva, hvb⟩, x.2)
  left_inv y := by
    rcases y with ⟨flag, k⟩ | ⟨⟨v, hva, hvb⟩, k⟩
    · cases flag
      · simp
      · simp [hab.symm]
    · simp [hva, hvb]
  right_inv x := by
    rcases x with ⟨v, k⟩
    by_cases hva : v = a
    · subst hva; simp
    · by_cases hvb : v = b
      · subst hvb; simp [hva]
      · simp [hva, hvb]

theorem card_pinVert [Fintype V] [DecidableEq V] {a b : V} (hab : a ≠ b) :
    Fintype.card (PinVert a b) + 2 = Fintype.card V := by
  have heq : Fintype.card ((Bool × Fin 2) ⊕ PinCoord a b) = Fintype.card (V × Fin 2) :=
    Fintype.card_congr (pinCoordEquiv hab)
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at heq
  omega

theorem card_pinCoord [Fintype V] [DecidableEq V] {a b : V} (hab : a ≠ b) :
    Fintype.card (PinCoord a b) + 4 = 2 * Fintype.card V := by
  have h := card_pinVert hab
  simp only [Fintype.card_prod, Fintype.card_fin]
  omega

/-- Chain rule for evaluating a rational multivariate polynomial on pinned coordinates. -/
theorem hasStrictFDerivAt_aeval_flatPin [Fintype V] [DecidableEq V]
    (p : V → EuclideanSpace ℝ (Fin 2)) {a b : V} (hab : a ≠ b)
    (P : MvPolynomial (V × Fin 2) ℚ) (z : PinCoord a b → ℝ) :
    HasStrictFDerivAt (fun w : PinCoord a b → ℝ ↦ (MvPolynomial.aeval (flatPin p a b w) P : ℝ))
      (∑ j : PinCoord a b,
        (MvPolynomial.aeval (flatPin p a b z) (MvPolynomial.pderiv (j.1.val, j.2) P) : ℝ) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : PinCoord a b ↦ ℝ) j) z := by
  have hflat : HasStrictFDerivAt (flatPin p a b)
      (ContinuousLinearMap.pi fun x : V × Fin 2 ↦
        if hva : x.1 = a then (0 : (PinCoord a b → ℝ) →L[ℝ] ℝ)
        else if hvb : x.1 = b then 0
        else ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : PinCoord a b ↦ ℝ)
          (⟨x.1, hva, hvb⟩, x.2)) z := by
    rw [hasStrictFDerivAt_pi]
    intro x
    rcases x with ⟨v, k⟩
    by_cases hva : v = a
    · have hfun : (fun w : PinCoord a b → ℝ ↦ flatPin p a b w (v, k)) = fun _ ↦ p a k := by
        ext w; simp [flatPin, flatConfig_apply, pinCfg, hva]
      rw [hfun]
      simp only [hva, ↓reduceDIte]
      exact hasStrictFDerivAt_const (p a k) z
    · by_cases hvb : v = b
      · have hba : b ≠ a := fun h ↦ hva (hvb.trans h)
        have hfun : (fun w : PinCoord a b → ℝ ↦ flatPin p a b w (v, k)) = fun _ ↦ p b k := by
          ext w; simp [flatPin, flatConfig_apply, pinCfg, hvb, hba]
        rw [hfun]
        dsimp only
        simp only [hvb, hba, ↓reduceDIte]
        exact hasStrictFDerivAt_const (p b k) z
      · have hfun : (fun w : PinCoord a b → ℝ ↦ flatPin p a b w (v, k)) =
            fun w ↦ w (⟨v, hva, hvb⟩, k) := by
          ext w; simp [flatPin, flatConfig_apply, pinCfg, hva, hvb]
        rw [hfun]
        dsimp only
        simp only [hva, hvb, ↓reduceDIte]
        exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : PinCoord a b ↦ ℝ)
          (⟨v, hva, hvb⟩, k)).hasStrictFDerivAt
  have hcomp := (hasStrictFDerivAt_aeval_mvPolynomial P (flatPin p a b z)).comp z hflat
  convert hcomp using 1
  ext h
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.pi_apply, smul_eq_mul]
  rw [← (pinCoordEquiv hab).sum_comp]
  rw [Fintype.sum_sum_type]
  have hzero : ∑ bk : Bool × Fin 2,
      (MvPolynomial.aeval (flatPin p a b z)
          (MvPolynomial.pderiv (pinCoordEquiv hab (Sum.inl bk)) P) : ℝ) *
        (if hva : (pinCoordEquiv hab (Sum.inl bk)).1 = a then (0 : (PinCoord a b → ℝ) →L[ℝ] ℝ)
         else if hvb : (pinCoordEquiv hab (Sum.inl bk)).1 = b then 0
         else ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : PinCoord a b ↦ ℝ)
           (⟨(pinCoordEquiv hab (Sum.inl bk)).1, hva, hvb⟩,
             (pinCoordEquiv hab (Sum.inl bk)).2)) h = 0 := by
    refine Finset.sum_eq_zero fun bk _ ↦ ?_
    rcases bk with ⟨flag, k⟩
    cases flag <;> simp [pinCoordEquiv, hab.symm]
  rw [hzero, zero_add]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases j with ⟨⟨v, hva, hvb⟩, k⟩
  simp [pinCoordEquiv, hva, hvb]

/-- Every multivariate polynomial composed with `flatPin p a b` is `C^∞`. -/
theorem contDiff_aeval_flatPin [Fintype V] [DecidableEq V] (p : V → EuclideanSpace ℝ (Fin 2))
    (a b : V) (P : MvPolynomial (V × Fin 2) ℚ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : PinCoord a b → ℝ ↦
      (MvPolynomial.aeval (flatPin p a b z) P : ℝ)) := by
  induction P using MvPolynomial.induction_on with
  | C q =>
    have hfun : (fun z : PinCoord a b → ℝ ↦
        (MvPolynomial.aeval (flatPin p a b z) (MvPolynomial.C q) : ℝ)) =
        fun _ ↦ algebraMap ℚ ℝ q := by ext z; simp
    rw [hfun]; exact contDiff_const
  | add P₁ P₂ h₁ h₂ =>
    have hfun : (fun z : PinCoord a b → ℝ ↦
        (MvPolynomial.aeval (flatPin p a b z) (P₁ + P₂) : ℝ)) =
        (fun z ↦ (MvPolynomial.aeval (flatPin p a b z) P₁ : ℝ)) +
        (fun z ↦ (MvPolynomial.aeval (flatPin p a b z) P₂ : ℝ)) := by ext z; simp
    rw [hfun]; exact h₁.add h₂
  | mul_X P x hP =>
    have hfun : (fun z : PinCoord a b → ℝ ↦
        (MvPolynomial.aeval (flatPin p a b z) (P * MvPolynomial.X x) : ℝ)) =
        fun z ↦ (MvPolynomial.aeval (flatPin p a b z) P : ℝ) * flatPin p a b z x := by
      ext z; simp
    rw [hfun]
    refine hP.mul ?_
    rcases x with ⟨v, k⟩
    by_cases hva : v = a
    · have hc : (fun z : PinCoord a b → ℝ ↦ flatPin p a b z (v, k)) = fun _ ↦ p a k := by
        ext z; simp [flatPin, flatConfig_apply, pinCfg, hva]
      rw [hc]; exact contDiff_const
    · by_cases hvb : v = b
      · have hba : b ≠ a := fun h ↦ hva (hvb.trans h)
        have hc : (fun z : PinCoord a b → ℝ ↦ flatPin p a b z (v, k)) = fun _ ↦ p b k := by
          ext z; simp [flatPin, flatConfig_apply, pinCfg, hvb, hba]
        rw [hc]; exact contDiff_const
      · have hc : (fun z : PinCoord a b → ℝ ↦ flatPin p a b z (v, k)) =
            fun z ↦ z (⟨v, hva, hvb⟩, k) := by
          ext z; simp [flatPin, flatConfig_apply, pinCfg, hva, hvb]
        rw [hc]; exact contDiff_apply ℝ (fun _ : PinCoord a b ↦ ℝ) (⟨v, hva, hvb⟩, k)

/-- Unit direction vector along `p b - p a`. -/
noncomputable def pinDir (p : V → EuclideanSpace ℝ (Fin 2)) (a b : V) :
    EuclideanSpace ℝ (Fin 2) :=
  ‖p b - p a‖⁻¹ • (p b - p a)

/-- Unit normal vector orthogonal to `p b - p a`. -/
noncomputable def pinNormal (p : V → EuclideanSpace ℝ (Fin 2)) (a b : V) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-(pinDir p a b 1), pinDir p a b 0]

private lemma norm_pinDir (p : V → EuclideanSpace ℝ (Fin 2)) {a b : V} (hpab : p a ≠ p b) :
    ‖pinDir p a b‖ = 1 := by
  have hne : ‖p b - p a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hpab.symm)
  rw [pinDir, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hne]

private lemma norm_pinNormal (p : V → EuclideanSpace ℝ (Fin 2)) {a b : V} (hpab : p a ≠ p b) :
    ‖pinNormal p a b‖ = 1 := by
  have hu : ‖pinDir p a b‖ ^ 2 = 1 := by rw [norm_pinDir p hpab, one_pow]
  have hsq : ‖pinNormal p a b‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two] at hu
    simp only [RCLike.inner_apply, conj_trivial, pinNormal, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hu ⊢
    nlinarith
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)

private lemma inner_pinNormal_pinDir (p : V → EuclideanSpace ℝ (Fin 2)) (a b : V) :
    ⟪pinNormal p a b, pinDir p a b⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, pinNormal, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

private lemma inner_pinNormal_sub (p : V → EuclideanSpace ℝ (Fin 2)) {a b : V}
    (hpab : p a ≠ p b) : ⟪pinNormal p a b, p b - p a⟫_ℝ = 0 := by
  have hne : ‖p b - p a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hpab.symm)
  have hsub : p b - p a = ‖p b - p a‖ • pinDir p a b := by
    rw [pinDir, smul_smul, mul_inv_cancel₀ hne, one_smul]
  rw [hsub, real_inner_smul_right, inner_pinNormal_pinDir, mul_zero]

private lemma eq_decomp_pinDir_pinNormal (p : V → EuclideanSpace ℝ (Fin 2)) {a b : V}
    (hpab : p a ≠ p b) (x : EuclideanSpace ℝ (Fin 2)) :
    x = ⟪x, pinDir p a b⟫_ℝ • pinDir p a b + ⟪x, pinNormal p a b⟫_ℝ • pinNormal p a b := by
  have hu2 : (pinDir p a b 0) ^ 2 + (pinDir p a b 1) ^ 2 = 1 := by
    have hu : ‖pinDir p a b‖ ^ 2 = 1 := by rw [norm_pinDir p hpab, one_pow]
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two] at hu
    simp only [RCLike.inner_apply, conj_trivial] at hu
    linarith
  ext k
  rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
    PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, pinNormal]
  fin_cases k
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination -x 0 * hu2
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination -x 1 * hu2

private lemma norm_sq_eq_inner_pinDir_sq_add_pinNormal_sq (p : V → EuclideanSpace ℝ (Fin 2))
    {a b : V} (hpab : p a ≠ p b) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = ⟪x, pinDir p a b⟫_ℝ ^ 2 + ⟪x, pinNormal p a b⟫_ℝ ^ 2 := by
  conv_lhs => rw [eq_decomp_pinDir_pinNormal p hpab x]
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    norm_pinDir p hpab, norm_pinNormal p hpab, mul_one, mul_one, sq_abs, sq_abs,
    real_inner_smul_left, real_inner_smul_right,
    real_inner_comm (pinNormal p a b) (pinDir p a b), inner_pinNormal_pinDir]
  ring

private lemma inner_eq_inner_pinDir_mul_add_pinNormal_mul (p : V → EuclideanSpace ℝ (Fin 2))
    {a b : V} (hpab : p a ≠ p b) (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = ⟪x, pinDir p a b⟫_ℝ * ⟪y, pinDir p a b⟫_ℝ +
      ⟪x, pinNormal p a b⟫_ℝ * ⟪y, pinNormal p a b⟫_ℝ := by
  have h1 := norm_sq_eq_inner_pinDir_sq_add_pinNormal_sq p hpab (x + y)
  have h2 := norm_sq_eq_inner_pinDir_sq_add_pinNormal_sq p hpab x
  have h3 := norm_sq_eq_inner_pinDir_sq_add_pinNormal_sq p hpab y
  rw [norm_add_sq_real, inner_add_left, inner_add_left] at h1
  linarith

/-- Reflection of pinned coordinates across the affine line through `p a` and `p b`. -/
noncomputable def reflectPin [DecidableEq V] (p : V → EuclideanSpace ℝ (Fin 2))
    (a b : V) (z : PinCoord a b → ℝ) : PinCoord a b → ℝ :=
  fun j ↦ hyperplaneReflect (p a) (pinNormal p a b) (pinCfg p a b z j.1.val) j.2

private lemma pinCfg_reflectPin [DecidableEq V] (p : V → EuclideanSpace ℝ (Fin 2))
    {a b : V} (hpab : p a ≠ p b) (z : PinCoord a b → ℝ) (v : V) :
    pinCfg p a b (reflectPin p a b z) v =
      hyperplaneReflect (p a) (pinNormal p a b) (pinCfg p a b z v) := by
  by_cases hva : v = a
  · subst hva
    rw [pinCfg_a, pinCfg_a,
      hyperplaneReflect_self_of_inner_eq_zero (by simp)]
  · by_cases hvb : v = b
    · subst hvb
      have hab : a ≠ v := fun h ↦ hva h.symm
      rw [pinCfg_b p hab, pinCfg_b p hab,
        hyperplaneReflect_self_of_inner_eq_zero (inner_pinNormal_sub p hpab)]
    · ext k
      rw [pinCfg_of_ne p a b _ hva hvb, reflectPin]

private lemma reflectPin_involutive [DecidableEq V] (p : V → EuclideanSpace ℝ (Fin 2))
    {a b : V} (hpab : p a ≠ p b) (z : PinCoord a b → ℝ) :
    reflectPin p a b (reflectPin p a b z) = z := by
  ext j
  rcases j with ⟨⟨v, hva, hvb⟩, k⟩
  dsimp only [reflectPin]
  rw [pinCfg_reflectPin p hpab z v, hyperplaneReflect_hyperplaneReflect (norm_pinNormal p hpab),
    pinCfg_of_ne p a b z hva hvb k]

theorem aeval_planarEdgePoly_reflectPin [DecidableEq V] (p : V → EuclideanSpace ℝ (Fin 2))
    {a b : V} (hpab : p a ≠ p b) (z : PinCoord a b → ℝ) (e : Sym2 V) :
    MvPolynomial.aeval (flatPin p a b (reflectPin p a b z)) (planarEdgePoly e) =
      MvPolynomial.aeval (flatPin p a b z) (planarEdgePoly e) := by
  induction e using Sym2.inductionOn with
  | _ u v =>
    simp only [flatPin, aeval_planarEdgePoly, pinCfg_reflectPin p hpab z,
      norm_hyperplaneReflect_sub_eq (norm_pinNormal p hpab)]

/-- Block-diagonal orthogonal matrix representing the linear part of `reflectPin p a b`. -/
noncomputable def reflectMat [DecidableEq V] (p : V → EuclideanSpace ℝ (Fin 2))
    (a b : V) : Matrix (PinCoord a b) (PinCoord a b) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = j.1 then
      (if i.2 = j.2 then 1 else 0) - 2 * pinNormal p a b i.2 * pinNormal p a b j.2
    else 0

private lemma reflectMat_transpose [DecidableEq V] (p : V → EuclideanSpace ℝ (Fin 2)) (a b : V) :
    (reflectMat p a b)ᵀ = reflectMat p a b := by
  ext i j
  simp only [Matrix.transpose_apply, reflectMat, Matrix.of_apply]
  by_cases h : i.1 = j.1
  · simp only [h, eq_comm, ↓reduceIte]; ring
  · have h' : j.1 ≠ i.1 := fun heq ↦ h heq.symm
    simp [h, h']

private lemma reflectMat_mul_self [Fintype V] [DecidableEq V]
    (p : V → EuclideanSpace ℝ (Fin 2)) {a b : V} (hpab : p a ≠ p b) :
    reflectMat p a b * reflectMat p a b = 1 := by
  have hn2 : (pinNormal p a b 0) ^ 2 + (pinNormal p a b 1) ^ 2 = 1 := by
    have hn : ‖pinNormal p a b‖ ^ 2 = 1 := by rw [norm_pinNormal p hpab, one_pow]
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two] at hn
    simp only [RCLike.inner_apply, conj_trivial] at hn
    linarith
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  rcases i with ⟨v, k⟩
  rcases j with ⟨w, l⟩
  by_cases hvw : v = w
  · subst hvw
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single v]
    · rw [Fin.sum_univ_two]
      fin_cases k <;> fin_cases l
      · simp [reflectMat, h01, h10]
        linear_combination 4 * (pinNormal p a b 0) ^ 2 * hn2
      · simp [reflectMat, h01]
        linear_combination 4 * pinNormal p a b 0 * pinNormal p a b 1 * hn2
      · simp [reflectMat, h10]
        linear_combination 4 * pinNormal p a b 1 * pinNormal p a b 0 * hn2
      · simp [reflectMat, h01, h10]
        linear_combination 4 * (pinNormal p a b 1) ^ 2 * hn2
    · intro u _ huv
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      simp [reflectMat, Ne.symm huv]
    · intro hv; exact (hv (Finset.mem_univ v)).elim
  · simp only [show (v, k) ≠ (w, l) from fun heq ↦ hvw (congrArg Prod.fst heq), ↓reduceIte]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hxv : v = x.1
    · have hxw : x.1 ≠ w := fun h ↦ hvw (hxv.trans h)
      simp [reflectMat, hxw]
    · simp [reflectMat, hxv]

private lemma reflectPin_eq_add_mulVec [Fintype V] [DecidableEq V]
    (p : V → EuclideanSpace ℝ (Fin 2)) (a b : V) (z : PinCoord a b → ℝ) :
    reflectPin p a b z = reflectPin p a b 0 + reflectMat p a b *ᵥ z := by
  ext j
  rcases j with ⟨⟨v, hva, hvb⟩, k⟩
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single ⟨v, hva, hvb⟩]
  · simp only [reflectPin, hyperplaneReflect_def, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      pinCfg_of_ne p a b _ hva hvb, Pi.zero_apply, PiLp.inner_apply, Fin.sum_univ_two,
      RCLike.inner_apply, conj_trivial, reflectMat, Matrix.of_apply, ↓reduceIte]
    fin_cases k <;> simp <;> ring
  · intro u _ huv
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    simp [reflectMat, Ne.symm huv]
  · intro hv; exact (hv (Finset.mem_univ _)).elim

theorem hasDerivAt_reflectPin_comp [Fintype V] [DecidableEq V]
    (p : V → EuclideanSpace ℝ (Fin 2)) (a b : V) {γ : ℝ → PinCoord a b → ℝ}
    {v : PinCoord a b → ℝ} {t : ℝ} (hγ : HasDerivAt γ v t) :
    HasDerivAt (fun s ↦ reflectPin p a b (γ s)) (reflectMat p a b *ᵥ v) t := by
  let L : (PinCoord a b → ℝ) →L[ℝ] (PinCoord a b → ℝ) :=
    (Matrix.mulVecLin (reflectMat p a b)).toContinuousLinearMap
  have hfun : (fun s ↦ reflectPin p a b (γ s)) = fun s ↦ reflectPin p a b 0 + L (γ s) := by
    ext s j
    exact congr_fun (reflectPin_eq_add_mulVec p a b (γ s)) j
  rw [hfun]
  have h1 : HasDerivAt (fun s ↦ L (γ s)) (L v) t := L.hasFDerivAt.comp_hasDerivAt t hγ
  exact (hasDerivAt_const_add_iff (reflectPin p a b 0)).mpr h1

/-- Every pinned configuration congruent to a general-position planar configuration `p` (with
`|V| ≥ 3`) is either `unpinCfg p a b` or its reflection `reflectPin p a b (unpinCfg p a b)`. -/
theorem eq_or_eq_reflectPin_of_areFrameworkCongruent [Fintype V] [DecidableEq V]
    {p : V → EuclideanSpace ℝ (Fin 2)} (hp : InGeneralPosition p) (hV : 3 ≤ Fintype.card V)
    {a b : V} (hab : a ≠ b) {z : PinCoord a b → ℝ}
    (hcong : AreFrameworkCongruent p (pinCfg p a b z)) :
    z = unpinCfg p a b ∨ z = reflectPin p a b (unpinCfg p a b) := by
  have hpab : p a ≠ p b := hp.injective (by decide) |>.ne hab
  have hV_pin : 0 < Fintype.card (PinVert a b) := by have := card_pinVert hab; omega
  obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp hV_pin
  let q := pinCfg p a b z
  have hqa : q a = p a := pinCfg_a p a b z
  have hqb : q b = p b := pinCfg_b p hab z
  have hdist_sq : ∀ x y : V, ‖q x - q y‖ ^ 2 = ‖p x - p y‖ ^ 2 := fun x y ↦ by
    rw [hcong x y]
  have hdir_eq : ∀ v : V, ⟪q v - p a, pinDir p a b⟫_ℝ = ⟪p v - p a, pinDir p a b⟫_ℝ := fun v ↦ by
    have h1 := hdist_sq v a
    have h2 := hdist_sq v b
    rw [hqa] at h1
    rw [hqb] at h2
    have hsub1 : q v - p b = (q v - p a) - (p b - p a) := by abel
    have hsub2 : p v - p b = (p v - p a) - (p b - p a) := by abel
    rw [hsub1, hsub2, norm_sub_sq_real (q v - p a) (p b - p a),
      norm_sub_sq_real (p v - p a) (p b - p a)] at h2
    have hdot : ⟪q v - p a, p b - p a⟫_ℝ = ⟪p v - p a, p b - p a⟫_ℝ := by linarith
    simp only [pinDir, real_inner_smul_right, hdot]
  have hnorm_sq_eq : ∀ v : V,
      ⟪q v - p a, pinNormal p a b⟫_ℝ ^ 2 = ⟪p v - p a, pinNormal p a b⟫_ℝ ^ 2 := fun v ↦ by
    have h1 := norm_sq_eq_inner_pinDir_sq_add_pinNormal_sq p hpab (q v - p a)
    have h2 := norm_sq_eq_inner_pinDir_sq_add_pinNormal_sq p hpab (p v - p a)
    have h3 : ‖q v - p a‖ ^ 2 = ‖p v - p a‖ ^ 2 := by simpa [hqa] using hdist_sq v a
    rw [hdir_eq v] at h1
    linarith
  have hv₀_ne : ⟪p v₀.val - p a, pinNormal p a b⟫_ℝ ≠ 0 := by
    intro h0
    have hdecomp := eq_decomp_pinDir_pinNormal p hpab (p v₀.val - p a)
    rw [h0, zero_smul, add_zero, pinDir, smul_smul] at hdecomp
    let s : Finset V := {a, b, v₀.val}
    have hs_card : s.card ≤ 2 + 1 := by
      dsimp only [s]
      have hc1 := Finset.card_insert_le a ({b, v₀.val} : Finset V)
      have hc2 := Finset.card_insert_le b ({v₀.val} : Finset V)
      simp only [Finset.card_singleton] at hc2
      omega
    have haff : AffineIndependent ℝ (fun x : s ↦ p x.val) := hp s hs_card
    have hli := (affineIndependent_iff_linearIndependent_vsub ℝ (fun x : s ↦ p x.val)
      ⟨a, by simp [s]⟩).mp haff
    let x_b : {x : s // x ≠ ⟨a, by simp [s]⟩} :=
      ⟨⟨b, by simp [s]⟩, fun h ↦ hab (congrArg Subtype.val h).symm⟩
    let x_v : {x : s // x ≠ ⟨a, by simp [s]⟩} :=
      ⟨⟨v₀.val, by simp [s]⟩, fun h ↦ v₀.property.1 (congrArg Subtype.val h)⟩
    have hxv_ne_xb : x_v ≠ x_b := fun h ↦
      v₀.property.2 (congrArg Subtype.val (congrArg Subtype.val h))
    let c : ℝ := ⟪p v₀.val - p a, pinDir p a b⟫_ℝ * ‖p b - p a‖⁻¹
    have hcomb : (1 : ℝ) • (p x_v.val.val -ᵥ p a) + (-c) • (p x_b.val.val -ᵥ p a) = 0 := by
      change (1 : ℝ) • (p v₀.val - p a) + (-c) • (p b - p a) = 0
      conv_lhs => arg 1; rw [one_smul, hdecomp]
      dsimp only [c, pinDir]
      rw [neg_smul, add_neg_cancel]
    have hcoeff := (Fintype.linearIndependent_iff.mp hli)
      (fun y ↦ if y = x_v then 1 else if y = x_b then -c else 0) (by
        rw [Finset.sum_eq_add x_v x_b hxv_ne_xb]
        · simpa [hxv_ne_xb, hxv_ne_xb.symm] using hcomb
        · intro y _ hy
          simp [hy.1, hy.2]
        · intro h; exact (h (Finset.mem_univ _)).elim
        · intro h; exact (h (Finset.mem_univ _)).elim) x_v
    simp at hcoeff
  have hprod_eq : ∀ v : V,
      ⟪q v - p a, pinNormal p a b⟫_ℝ * ⟪q v₀.val - p a, pinNormal p a b⟫_ℝ =
        ⟪p v - p a, pinNormal p a b⟫_ℝ * ⟪p v₀.val - p a, pinNormal p a b⟫_ℝ := fun v ↦ by
    have h1 := hdist_sq v v₀.val
    have h2 : ‖q v - p a‖ ^ 2 = ‖p v - p a‖ ^ 2 := by simpa [hqa] using hdist_sq v a
    have h3 : ‖q v₀.val - p a‖ ^ 2 = ‖p v₀.val - p a‖ ^ 2 := by simpa [hqa] using hdist_sq v₀.val a
    have hsub1 : q v - q v₀.val = (q v - p a) - (q v₀.val - p a) := by abel
    have hsub2 : p v - p v₀.val = (p v - p a) - (p v₀.val - p a) := by abel
    rw [hsub1, hsub2, norm_sub_sq_real (q v - p a) (q v₀.val - p a),
      norm_sub_sq_real (p v - p a) (p v₀.val - p a)] at h1
    have hdot : ⟪q v - p a, q v₀.val - p a⟫_ℝ = ⟪p v - p a, p v₀.val - p a⟫_ℝ := by linarith
    rw [inner_eq_inner_pinDir_mul_add_pinNormal_mul p hpab (q v - p a) (q v₀.val - p a),
      inner_eq_inner_pinDir_mul_add_pinNormal_mul p hpab (p v - p a) (p v₀.val - p a),
      hdir_eq v, hdir_eq v₀.val] at hdot
    linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hnorm_sq_eq v₀.val) with hpos | hneg
  · left
    ext j
    rcases j with ⟨⟨v, hva, hvb⟩, k⟩
    have hnv : ⟪q v - p a, pinNormal p a b⟫_ℝ = ⟪p v - p a, pinNormal p a b⟫_ℝ := by
      have hpv := hprod_eq v
      rw [hpos] at hpv
      exact mul_right_cancel₀ hv₀_ne hpv
    have hqv : q v = p v := by
      have hd1 := eq_decomp_pinDir_pinNormal p hpab (q v - p a)
      have hd2 := eq_decomp_pinDir_pinNormal p hpab (p v - p a)
      rw [hdir_eq v, hnv, ← hd2] at hd1
      exact sub_left_inj.mp hd1
    have hk := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x k) hqv
    simpa [q, pinCfg_of_ne p a b z hva hvb k, unpinCfg] using hk
  · right
    ext j
    rcases j with ⟨⟨v, hva, hvb⟩, k⟩
    have hnv : ⟪q v - p a, pinNormal p a b⟫_ℝ = -⟪p v - p a, pinNormal p a b⟫_ℝ := by
      have hpv := hprod_eq v
      rw [hneg] at hpv
      have : ⟪q v - p a, pinNormal p a b⟫_ℝ * ⟪p v₀.val - p a, pinNormal p a b⟫_ℝ =
          (-⟪p v - p a, pinNormal p a b⟫_ℝ) * ⟪p v₀.val - p a, pinNormal p a b⟫_ℝ := by linarith
      exact mul_right_cancel₀ hv₀_ne this
    have hqv : q v = hyperplaneReflect (p a) (pinNormal p a b) (p v) := by
      have hd1 := eq_decomp_pinDir_pinNormal p hpab (q v - p a)
      have hd2 := eq_decomp_pinDir_pinNormal p hpab (p v - p a)
      rw [hdir_eq v, hnv] at hd1
      have hhref : hyperplaneReflect (p a) (pinNormal p a b) (p v) - p a =
          (p v - p a) - (2 * ⟪p v - p a, pinNormal p a b⟫_ℝ) • pinNormal p a b := by
        rw [hyperplaneReflect_def, real_inner_comm]
        abel
      have heq_sub : q v - p a = hyperplaneReflect (p a) (pinNormal p a b) (p v) - p a := by
        rw [hhref, hd1]
        conv_rhs => arg 1; rw [hd2]
        module
      exact sub_left_inj.mp heq_sub
    have hk := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x k) hqv
    simpa [q, pinCfg_of_ne p a b z hva hvb k, reflectPin, pinCfg_unpinCfg] using hk

/-- For general-position `p` on `≥ 3` vertices, `unpinCfg p a b` is not fixed by `reflectPin`. -/
theorem reflectPin_unpinCfg_ne [Fintype V] [DecidableEq V]
    {p : V → EuclideanSpace ℝ (Fin 2)} (hp : InGeneralPosition p) (hV : 3 ≤ Fintype.card V)
    {a b : V} (hab : a ≠ b) :
    reflectPin p a b (unpinCfg p a b) ≠ unpinCfg p a b := by
  intro heq
  have hpab : p a ≠ p b := hp.injective (by decide) |>.ne hab
  have hV_pin : 0 < Fintype.card (PinVert a b) := by have := card_pinVert hab; omega
  obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp hV_pin
  have hv₀_eq : hyperplaneReflect (p a) (pinNormal p a b) (p v₀.val) = p v₀.val := by
    ext k
    have hk := congr_fun heq (v₀, k)
    simpa [reflectPin, pinCfg_unpinCfg, unpinCfg] using hk
  have hn0 : ⟪pinNormal p a b, p v₀.val - p a⟫_ℝ = 0 := by
    rw [hyperplaneReflect_def, sub_eq_self] at hv₀_eq
    have hnorm := congrArg norm hv₀_eq
    rw [norm_smul, norm_zero, norm_pinNormal p hpab, mul_one, Real.norm_eq_abs, abs_eq_zero]
      at hnorm
    linarith
  have hdecomp := eq_decomp_pinDir_pinNormal p hpab (p v₀.val - p a)
  rw [real_inner_comm (pinNormal p a b) (p v₀.val - p a), hn0, zero_smul, add_zero, pinDir,
    smul_smul] at hdecomp
  let s : Finset V := {a, b, v₀.val}
  have hs_card : s.card ≤ 2 + 1 := by
    dsimp only [s]
    have hc1 := Finset.card_insert_le a ({b, v₀.val} : Finset V)
    have hc2 := Finset.card_insert_le b ({v₀.val} : Finset V)
    simp only [Finset.card_singleton] at hc2
    omega
  have haff : AffineIndependent ℝ (fun x : s ↦ p x.val) := hp s hs_card
  have hli := (affineIndependent_iff_linearIndependent_vsub ℝ (fun x : s ↦ p x.val)
    ⟨a, by simp [s]⟩).mp haff
  let x_b : {x : s // x ≠ ⟨a, by simp [s]⟩} :=
    ⟨⟨b, by simp [s]⟩, fun h ↦ hab (congrArg Subtype.val h).symm⟩
  let x_v : {x : s // x ≠ ⟨a, by simp [s]⟩} :=
    ⟨⟨v₀.val, by simp [s]⟩, fun h ↦ v₀.property.1 (congrArg Subtype.val h)⟩
  have hxv_ne_xb : x_v ≠ x_b := fun h ↦
    v₀.property.2 (congrArg Subtype.val (congrArg Subtype.val h))
  let c : ℝ := ⟪p v₀.val - p a, pinDir p a b⟫_ℝ * ‖p b - p a‖⁻¹
  have hcomb : (1 : ℝ) • (p x_v.val.val -ᵥ p a) + (-c) • (p x_b.val.val -ᵥ p a) = 0 := by
    change (1 : ℝ) • (p v₀.val - p a) + (-c) • (p b - p a) = 0
    conv_lhs => arg 1; rw [one_smul, hdecomp]
    dsimp only [c, pinDir]
    rw [neg_smul, add_neg_cancel]
  have hcoeff := (Fintype.linearIndependent_iff.mp hli)
    (fun y ↦ if y = x_v then 1 else if y = x_b then -c else 0) (by
      rw [Finset.sum_eq_add x_v x_b hxv_ne_xb]
      · simpa [hxv_ne_xb, hxv_ne_xb.symm] using hcomb
      · intro y _ hy; simp [hy.1, hy.2]
      · intro h; exact (h (Finset.mem_univ _)).elim
      · intro h; exact (h (Finset.mem_univ _)).elim) x_v
  simp at hcoeff

end PinnedCoordinates

/-! ### 2. Block-Pinned Jacobian, Cross-Product Vector Field, and Polynomial Tangency -/

section CrossProductField

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Free-coordinate Jacobian matrix of a polynomial family `Q` evaluated at `flatPin p a b z`. -/
noncomputable def jacMat {ι : Type*} (p : V → EuclideanSpace ℝ (Fin 2)) (a b : V)
    (Q : ι → MvPolynomial (V × Fin 2) ℚ) (z : PinCoord a b → ℝ) : Matrix ι (PinCoord a b) ℝ :=
  Matrix.of fun i j ↦ MvPolynomial.aeval (flatPin p a b z) (MvPolynomial.pderiv (j.1.val, j.2)
      (Q i))

/-- Free-coordinate gradient vector of a polynomial `g` evaluated at `flatPin p a b z`. -/
noncomputable def gradPin (p : V → EuclideanSpace ℝ (Fin 2)) (a b : V)
    (g : MvPolynomial (V × Fin 2) ℚ) (z : PinCoord a b → ℝ) : PinCoord a b → ℝ :=
  fun j ↦ MvPolynomial.aeval (flatPin p a b z) (MvPolynomial.pderiv (j.1.val, j.2) g)

/-- Square matrix augmenting `A : Matrix ι (PinCoord a b) ℝ` with a last row `w` (reindexed along
an equivalence `κ : PinCoord a b ≃ Option ι`). -/
def augMat {ι : Type*} {a b : V} (κ : PinCoord a b ≃ Option ι)
    (A : Matrix ι (PinCoord a b) ℝ) (w : PinCoord a b → ℝ) : Matrix (Option ι) (Option ι) ℝ :=
  Matrix.of fun r c ↦ match r with
    | some i => A i (κ.symm c)
    | none => w (κ.symm c)

/-- Determinant cross-product vector orthogonal to all rows of `A`. -/
noncomputable def crossVec {ι : Type*} [Fintype ι] [DecidableEq ι] {a b : V}
    (κ : PinCoord a b ≃ Option ι) (A : Matrix ι (PinCoord a b) ℝ) : PinCoord a b → ℝ :=
  fun j ↦ (augMat κ A (Pi.single j 1)).det

omit [Fintype V] [DecidableEq V] in
private lemma augMat_updateRow {ι : Type*} [DecidableEq ι] {a b : V}
    (κ : PinCoord a b ≃ Option ι) (A : Matrix ι (PinCoord a b) ℝ) (w : PinCoord a b → ℝ) :
    augMat κ A w = (augMat κ A 0).updateRow none (fun c ↦ w (κ.symm c)) := by
  ext r c
  cases r with
  | none => simp [augMat, Matrix.updateRow_self]
  | some i => simp [augMat, Matrix.updateRow_ne]

private lemma det_updateRow_finset_sum {α β : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℝ) (r : α) (s : Finset β) (f : β → α → ℝ) :
    (M.updateRow r (∑ j ∈ s, f j)).det = ∑ j ∈ s, (M.updateRow r (f j)).det := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact Matrix.det_eq_zero_of_row_eq_zero r (by simp)
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, Matrix.det_updateRow_add, ih]

theorem crossVec_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι] {a b : V}
    (κ : PinCoord a b ≃ Option ι) (A : Matrix ι (PinCoord a b) ℝ) (w : PinCoord a b → ℝ) :
    crossVec κ A ⬝ᵥ w = (augMat κ A w).det := by
  have hw_fun : (fun c : Option ι ↦ w (κ.symm c)) =
      ∑ j : PinCoord a b, w j • (fun c : Option ι ↦ (Pi.single j (1 : ℝ) : PinCoord a b → ℝ)
        (κ.symm c)) := by
    ext c
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    rw [Finset.sum_eq_single (κ.symm c)]
    · simp
    · intro j _ hj; simp [hj.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [augMat_updateRow, hw_fun, det_updateRow_finset_sum]
  simp only [dotProduct, crossVec]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.det_updateRow_smul, ← augMat_updateRow, mul_comm]

theorem det_ne_zero_of_linearIndependent_rows {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} (hli : LinearIndependent ℝ M.row) : M.det ≠ 0 := by
  intro hdet
  have hdetT : Mᵀ.det = 0 := by rwa [Matrix.det_transpose]
  obtain ⟨c, hc_ne, hMc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
  apply hc_ne
  ext i
  refine Fintype.linearIndependent_iff.mp hli c ?_ i
  ext j
  have hj := congr_fun hMc j
  simpa [Matrix.mulVec, dotProduct, mul_comm] using hj

omit [Fintype V] in
theorem crossVec_ne_zero_of_linearIndependent {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a b : V} (κ : PinCoord a b ≃ Option ι) {A : Matrix ι (PinCoord a b) ℝ}
    (hli : LinearIndependent ℝ A.row) : crossVec κ A ≠ 0 := by
  let A' : Matrix ι (Option ι) ℝ := Matrix.of fun i c ↦ A i (κ.symm c)
  have hli' : LinearIndependent ℝ A'.row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    refine Fintype.linearIndependent_iff.mp hli c ?_
    ext j
    have hj := congr_fun hc (κ j)
    simpa [A', Matrix.row_apply, Matrix.of_apply, Equiv.symm_apply_apply] using hj
  have hspan_ne : Submodule.span ℝ (Set.range A'.row) ≠ ⊤ := by
    intro htop
    have hfr := congrArg (fun S : Submodule ℝ (Option ι → ℝ) ↦ Module.finrank ℝ S) htop
    rw [finrank_top, Module.finrank_pi, finrank_span_eq_card hli', Fintype.card_option] at hfr
    omega
  obtain ⟨w', hw'_not⟩ : ∃ w' : Option ι → ℝ, w' ∉ Submodule.span ℝ (Set.range A'.row) := by
    by_contra h
    push Not at h
    exact hspan_ne (eq_top_iff.mpr fun x _ ↦ h x)
  let w : PinCoord a b → ℝ := fun j ↦ w' (κ j)
  have hli_aug : LinearIndependent ℝ (augMat κ A w).row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hrow : ∑ i : ι, c (some i) • A'.row i + c none • w' = 0 := by
      ext col
      have hcol := congr_fun hc col
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Fintype.sum_option, augMat, Matrix.row_apply, Matrix.of_apply, w,
        Equiv.apply_symm_apply] at hcol
      simpa [A', Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, add_comm] using hcol
    have hc_none : c none = 0 := by
      by_contra hne
      apply hw'_not
      have hw_eq : w' = ∑ i : ι, (-(c none)⁻¹ * c (some i)) • A'.row i := by
        ext col
        have hj := congr_fun hrow col
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          at hj ⊢
        simp_rw [mul_assoc]
        rw [← Finset.mul_sum]
        have : c none * w' col = -(∑ i : ι, c (some i) * A'.row i col) := by linarith
        calc w' col = (c none)⁻¹ * (c none * w' col) := by field_simp [hne]
          _ = (c none)⁻¹ * -(∑ i : ι, c (some i) * A'.row i col) := by rw [this]
          _ = -(c none)⁻¹ * ∑ i : ι, c (some i) * A'.row i col := by ring
      rw [hw_eq]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    intro r
    cases r with
    | none => exact hc_none
    | some i =>
      rw [hc_none, zero_smul, add_zero] at hrow
      exact Fintype.linearIndependent_iff.mp hli' (fun k ↦ c (some k)) hrow i
  have hdet : (augMat κ A w).det ≠ 0 := det_ne_zero_of_linearIndependent_rows hli_aug
  have hw_fun : (fun c : Option ι ↦ w (κ.symm c)) =
      ∑ c₀ : Option ι, w (κ.symm c₀) •
        (fun c : Option ι ↦ (Pi.single (κ.symm c₀) (1 : ℝ) : PinCoord a b → ℝ) (κ.symm c)) := by
    ext c
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    rw [Finset.sum_eq_single c]
    · simp
    · intro c₀ _ hne
      simp [κ.symm.injective.eq_iff, Ne.symm hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hdet_sum : (augMat κ A w).det =
      ∑ c₀ : Option ι, w (κ.symm c₀) * crossVec κ A (κ.symm c₀) := by
    rw [augMat_updateRow, hw_fun, det_updateRow_finset_sum]
    refine Finset.sum_congr rfl fun c₀ _ ↦ ?_
    rw [Matrix.det_updateRow_smul, ← augMat_updateRow, crossVec]
  intro h0
  rw [hdet_sum, h0] at hdet
  simp at hdet

/-- Full pinned polynomial family `(X_a, X_b, Q)`. -/
noncomputable def pinnedFamily {ι : Type*} (a b : V)
    (Q : ι → MvPolynomial (V × Fin 2) ℚ) :
    (Bool × Fin 2) ⊕ ι → MvPolynomial (V × Fin 2) ℚ :=
  Sum.elim (fun bk ↦ MvPolynomial.X (if bk.1 then b else a, bk.2)) Q

omit [Fintype V] in
/-- Equivalence between row-independence of `jacMat` and row-independence of the full pinned
Jacobian at `flatPin p a b z`. -/
theorem linearIndependent_jacMat_iff_pinned {ι : Type*}
    (p : V → EuclideanSpace ℝ (Fin 2)) {a b : V} (hab : a ≠ b)
    (Q : ι → MvPolynomial (V × Fin 2) ℚ) (z : PinCoord a b → ℝ) :
    LinearIndependent ℝ (jacMat p a b Q z).row ↔
      LinearIndependent ℝ
        (Matrix.of fun (i : (Bool × Fin 2) ⊕ ι) (x : V × Fin 2) ↦
          MvPolynomial.aeval (flatPin p a b z)
            (MvPolynomial.pderiv x (pinnedFamily a b Q i))).row := by
  classical
  constructor
  · intro hli
    rw [linearIndependent_iff']
    intro s c hc
    let sR : Finset ι := s.preimage Sum.inr (Sum.inr_injective.injOn)
    have hright : ∀ i ∈ sR, c (Sum.inr i) = 0 := by
      refine linearIndependent_iff'.mp hli sR (fun i ↦ c (Sum.inr i)) ?_
      ext j
      have hj := congr_fun hc (j.1.val, j.2)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Matrix.row_apply, Matrix.of_apply] at hj ⊢
      have hsplit : ∑ r ∈ s, c r * (MvPolynomial.aeval (flatPin p a b z)
            (MvPolynomial.pderiv (j.1.val, j.2) (pinnedFamily a b Q r)) : ℝ) =
          ∑ i ∈ sR, c (Sum.inr i) * jacMat p a b Q z i j := by
        rw [← Finset.sum_filter_add_sum_filter_not s (fun r ↦ r.isRight)]
        have hleft0 : ∑ r ∈ s.filter (fun r ↦ !r.isRight), c r *
            (MvPolynomial.aeval (flatPin p a b z)
              (MvPolynomial.pderiv (j.1.val, j.2) (pinnedFamily a b Q r)) : ℝ) = 0 := by
          refine Finset.sum_eq_zero fun r hr ↦ ?_
          rcases r with ⟨flag, k⟩ | i
          · have hne : (if flag then b else a, k) ≠ (j.1.val, j.2) := by
              intro h; cases flag
              · exact j.1.property.1 (congrArg Prod.fst h).symm
              · exact j.1.property.2 (congrArg Prod.fst h).symm
            simp [pinnedFamily, MvPolynomial.pderiv_X, Ne.symm hne]
          · simp at hr
        rw [show s.filter (fun r ↦ ¬r.isRight = true) = s.filter (fun r ↦ !r.isRight) by
            ext r; simp, hleft0, add_zero]
        symm
        refine Finset.sum_bij (fun i _ ↦ Sum.inr i)
          (fun i hi ↦ by
            simp only [Finset.mem_filter, Sum.isRight_inr, and_true]; simpa [sR] using hi)
          (fun _ _ _ _ h ↦ Sum.inr_injective h)
          (fun r hr ↦ by
            rcases r with bk | i
            · simp at hr
            · exact ⟨i, by simpa [sR] using (Finset.mem_filter.mp hr).1, rfl⟩)
          (fun i _ ↦ by simp [pinnedFamily, jacMat])
      rwa [hsplit] at hj
    intro r hr
    cases r with
    | inr i => exact hright i (by simpa [sR] using hr)
    | inl bk =>
      rcases bk with ⟨flag, k⟩
      have hbk := congr_fun hc (if flag then b else a, k)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Matrix.row_apply, Matrix.of_apply] at hbk
      rw [Finset.sum_eq_single (Sum.inl (flag, k))] at hbk
      · simpa [pinnedFamily, MvPolynomial.pderiv_X] using hbk
      · intro r' hr' hne
        cases r' with
        | inr i =>
          have hi : i ∈ sR := by simpa [sR] using hr'
          rw [hright i hi, zero_mul]
        | inl bk' =>
          rcases bk' with ⟨flag', k'⟩
          have hne' : (if flag' then b else a, k') ≠ (if flag then b else a, k) := by
            intro heq
            apply hne
            congr 1
            refine Prod.ext ?_ (Prod.mk.inj heq).2
            cases flag' <;> cases flag
            · rfl
            · exact (hab (by simpa using congrArg Prod.fst heq)).elim
            · exact (hab ((by simpa using congrArg Prod.fst heq : b = a).symm)).elim
            · rfl
          simp [pinnedFamily, MvPolynomial.pderiv_X, Ne.symm hne']
      · intro hnot; exact (hnot hr).elim
  · intro hli
    rw [linearIndependent_iff']
    intro s c hc i₀ hi₀
    let sL : Finset ((Bool × Fin 2) ⊕ ι) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
    let sR : Finset ((Bool × Fin 2) ⊕ ι) := s.map ⟨Sum.inr, Sum.inr_injective⟩
    have hdisj : Disjoint sL sR := by
      rw [Finset.disjoint_left]
      intro r hrL hrR
      simp only [sL, sR, Finset.mem_map, Function.Embedding.coeFn_mk] at hrL hrR
      rcases hrL with ⟨_, _, rfl⟩
      rcases hrR with ⟨_, _, h⟩
      cases h
    let c' : (Bool × Fin 2) ⊕ ι → ℝ := Sum.elim
      (fun bk ↦ -(∑ i ∈ s, c i * MvPolynomial.aeval (flatPin p a b z)
        (MvPolynomial.pderiv (if bk.1 then b else a, bk.2) (Q i)))) c
    have h0 := linearIndependent_iff'.mp hli (sL ∪ sR) c' (by
      ext x
      rcases x with ⟨v, k⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Matrix.row_apply, Matrix.of_apply, Finset.sum_union hdisj, sL, sR, Finset.sum_map,
        Function.Embedding.coeFn_mk, pinnedFamily, Sum.elim_inl, Sum.elim_inr, c']
      by_cases hva : v = a
      · rw [Finset.sum_eq_single (false, k)]
        · simp [hva, MvPolynomial.pderiv_X]
        · intro bk _ hne
          rcases bk with ⟨flag, l⟩
          have hne' : (if flag then b else a, l) ≠ (v, k) := by
            intro h
            apply hne
            cases flag
            · exact Prod.ext rfl (Prod.mk.inj h).2
            · exact (hab (by rw [← hva]; exact (congrArg Prod.fst h).symm)).elim
          simp [MvPolynomial.pderiv_X, Ne.symm hne']
        · intro h; exact (h (Finset.mem_univ _)).elim
      · by_cases hvb : v = b
        · rw [Finset.sum_eq_single (true, k)]
          · simp [hvb, MvPolynomial.pderiv_X]
          · intro bk _ hne
            rcases bk with ⟨flag, l⟩
            have hne' : (if flag then b else a, l) ≠ (v, k) := by
              intro h
              apply hne
              cases flag
              · exact (hab (by rw [← hvb]; exact congrArg Prod.fst h)).elim
              · exact Prod.ext rfl (Prod.mk.inj h).2
            simp [MvPolynomial.pderiv_X, Ne.symm hne']
          · intro h; exact (h (Finset.mem_univ _)).elim
        · have hpin0 : ∑ bk : Bool × Fin 2,
              (-(∑ i ∈ s, c i * MvPolynomial.aeval (flatPin p a b z)
                (MvPolynomial.pderiv (if bk.1 then b else a, bk.2) (Q i)))) *
              (MvPolynomial.aeval (flatPin p a b z)
                (MvPolynomial.pderiv (v, k)
                  (MvPolynomial.X (if bk.1 then b else a, bk.2) : MvPolynomial (V × Fin 2) ℚ)) :
                ℝ) = 0 := by
            refine Finset.sum_eq_zero fun bk _ ↦ ?_
            rcases bk with ⟨flag, l⟩
            have hne : (if flag then b else a, l) ≠ (v, k) := by
              intro h; cases flag
              · exact hva (congrArg Prod.fst h).symm
              · exact hvb (congrArg Prod.fst h).symm
            simp [MvPolynomial.pderiv_X, Ne.symm hne]
          rw [hpin0, zero_add]
          have hj := congr_fun hc (⟨v, hva, hvb⟩, k)
          simpa [jacMat] using hj) (Sum.inr i₀) (by
            simp [sR, hi₀])
    simpa [c'] using h0

omit [Fintype V] in
/-- Block-triangular determinant identity: the determinant of the `(2n) × (2n)` pinned Jacobian
of `(X_a, X_b, Q, g)` equals `(augMat κ (jacMat p a b Q z) (gradPin p a b g z)).det`. -/
theorem det_pinnedAug_eq_augMat {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : V → EuclideanSpace ℝ (Fin 2)) {a b : V} (hab : a ≠ b)
    (κ : PinCoord a b ≃ Option ι) (Q : ι → MvPolynomial (V × Fin 2) ℚ)
    (g : MvPolynomial (V × Fin 2) ℚ) (z : PinCoord a b → ℝ) :
    let eCol : (Bool × Fin 2) ⊕ Option ι ≃ V × Fin 2 :=
      (Equiv.sumCongr (Equiv.refl _) κ.symm).trans (pinCoordEquiv hab)
    let F : (Bool × Fin 2) ⊕ Option ι → MvPolynomial (V × Fin 2) ℚ :=
      Sum.elim (fun bk ↦ MvPolynomial.X (if bk.1 then b else a, bk.2)) (Option.elim' g Q)
    (Matrix.of fun r c : (Bool × Fin 2) ⊕ Option ι ↦
      (MvPolynomial.aeval (flatPin p a b z) (MvPolynomial.pderiv (eCol c) (F r)) : ℝ)).det =
      (augMat κ (jacMat p a b Q z) (gradPin p a b g z)).det := by
  intro eCol F
  let C : Matrix (Option ι) (Bool × Fin 2) ℝ := Matrix.of fun r bk ↦
    MvPolynomial.aeval (flatPin p a b z)
      (MvPolynomial.pderiv (if bk.1 then b else a, bk.2) (Option.elim' g Q r))
  have hblocks : (Matrix.of fun r c : (Bool × Fin 2) ⊕ Option ι ↦
      (MvPolynomial.aeval (flatPin p a b z) (MvPolynomial.pderiv (eCol c) (F r)) : ℝ)) =
      Matrix.fromBlocks (1 : Matrix (Bool × Fin 2) (Bool × Fin 2) ℝ) 0 C
        (augMat κ (jacMat p a b Q z) (gradPin p a b g z)) := by
    ext r c
    rcases r with ⟨flag, k⟩ | r' <;> rcases c with ⟨flag', k'⟩ | c'
    · simp only [Matrix.of_apply, Matrix.fromBlocks_apply₁₁, Matrix.one_apply, F, eCol,
        Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_apply, pinCoordEquiv,
        Equiv.coe_fn_mk, Sum.elim_inl, MvPolynomial.pderiv_X]
      by_cases h : (flag, k) = (flag', k')
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp
      · have hne : (if flag then b else a, k) ≠ (if flag' then b else a, k') := by
          intro heq
          apply h
          refine Prod.ext ?_ (Prod.mk.inj heq).2
          cases flag <;> cases flag'
          · rfl
          · exact (hab (by simpa using congrArg Prod.fst heq)).elim
          · exact (hab ((by simpa using congrArg Prod.fst heq : b = a).symm)).elim
          · rfl
        simp [h, Ne.symm hne]
    · simp only [Matrix.of_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, F, eCol,
        Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, pinCoordEquiv, Equiv.coe_fn_mk,
        Sum.elim_inl, Sum.elim_inr, MvPolynomial.pderiv_X]
      have hne : (if flag then b else a, k) ≠ ((κ.symm c').1.val, (κ.symm c').2) := by
        intro h; cases flag
        · exact (κ.symm c').1.property.1 (congrArg Prod.fst h).symm
        · exact (κ.symm c').1.property.2 (congrArg Prod.fst h).symm
      simp [Ne.symm hne]
    · simp [Matrix.fromBlocks_apply₂₁, C, F, eCol, pinCoordEquiv]
    · cases r' <;> simp [Matrix.fromBlocks_apply₂₂, augMat, jacMat, gradPin, F, eCol,
        pinCoordEquiv]
  rw [hblocks, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]

/-- **Polynomial Tangency Lemma**: if `p` is generic and at `flatConfig p` the full gradient of `g`
lies in the row span of the pinned family `(X_a, X_b, Q)`, then `crossVec κ (jacMat p a b Q z)` is
orthogonal to `gradPin p a b g z` for **every** `z : PinCoord a b → ℝ`. -/
theorem crossVec_dotProduct_gradPin_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : V → EuclideanSpace ℝ (Fin 2)} (hp : IsGenericConfig p) {a b : V} (hab : a ≠ b)
    (κ : PinCoord a b ≃ Option ι) (Q : ι → MvPolynomial (V × Fin 2) ℚ)
    (g : MvPolynomial (V × Fin 2) ℚ)
    (hdep : (fun x : V × Fin 2 ↦
        (MvPolynomial.aeval (flatConfig p) (MvPolynomial.pderiv x g) : ℝ)) ∈
      Submodule.span ℝ (Set.range (Matrix.of fun (i : (Bool × Fin 2) ⊕ ι) (x : V × Fin 2) ↦
        (MvPolynomial.aeval (flatConfig p)
          (MvPolynomial.pderiv x (pinnedFamily a b Q i)) : ℝ)).row))
    (z : PinCoord a b → ℝ) :
    crossVec κ (jacMat p a b Q z) ⬝ᵥ gradPin p a b g z = 0 := by
  let eCol : (Bool × Fin 2) ⊕ Option ι ≃ V × Fin 2 :=
    (Equiv.sumCongr (Equiv.refl _) κ.symm).trans (pinCoordEquiv hab)
  let F : (Bool × Fin 2) ⊕ Option ι → MvPolynomial (V × Fin 2) ℚ :=
    Sum.elim (fun bk ↦ MvPolynomial.X (if bk.1 then b else a, bk.2)) (Option.elim' g Q)
  let Mpoly : Matrix ((Bool × Fin 2) ⊕ Option ι) ((Bool × Fin 2) ⊕ Option ι)
      (MvPolynomial (V × Fin 2) ℚ) :=
    Matrix.of fun r c ↦ MvPolynomial.pderiv (eCol c) (F r)
  have hdet_at_p : MvPolynomial.aeval (flatConfig p) Mpoly.det = 0 := by
    rw [show MvPolynomial.aeval (flatConfig p) Mpoly.det =
        (Mpoly.map (MvPolynomial.aeval (flatConfig p))).det from
      RingHom.map_det (MvPolynomial.aeval (flatConfig p)).toRingHom Mpoly]
    apply Matrix.det_eq_zero_of_not_linearIndependent_rows
    intro hli
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hdep
    let c' : (Bool × Fin 2) ⊕ Option ι → ℝ :=
      Sum.elim (fun bk ↦ c (Sum.inl bk)) (Option.elim' (-1) (fun i ↦ c (Sum.inr i)))
    have hc' : ∑ r : (Bool × Fin 2) ⊕ Option ι,
        c' r • (Mpoly.map (MvPolynomial.aeval (flatConfig p))).row r = 0 := by
      ext col
      have hcol := congr_fun hc (eCol col)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Fintype.sum_sum_type, Fintype.sum_option, Matrix.row_apply, Matrix.map_apply,
        Matrix.of_apply, c', Sum.elim_inl, Sum.elim_inr, Option.elim'_none, Option.elim'_some,
        Mpoly, F, pinnedFamily] at hcol ⊢
      linarith
    have hnone := Fintype.linearIndependent_iff.mp hli c' hc' (Sum.inr none)
    simp [c'] at hnone
  have hpoly0 : Mpoly.det = 0 :=
    algebraicIndependent_iff.mp ((flatConfig_isGenericConfig_iff p).mp hp) Mpoly.det hdet_at_p
  have hdet_at_z : MvPolynomial.aeval (flatPin p a b z) Mpoly.det = 0 := by
    rw [hpoly0, map_zero]
  rw [show MvPolynomial.aeval (flatPin p a b z) Mpoly.det =
      (Mpoly.map (MvPolynomial.aeval (flatPin p a b z))).det from
    RingHom.map_det (MvPolynomial.aeval (flatPin p a b z)).toRingHom Mpoly] at hdet_at_z
  rw [crossVec_dotProduct, ← det_pinnedAug_eq_augMat p hab κ Q g z]
  convert hdet_at_z using 2
  ext r c
  simp [Mpoly, eCol, F]

/-- The cross-product vector field `z ↦ crossVec κ (jacMat p a b Q z)` is `C^∞`. -/
theorem contDiff_crossVec_jacMat {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : V → EuclideanSpace ℝ (Fin 2)) (a b : V) (κ : PinCoord a b ≃ Option ι)
    (Q : ι → MvPolynomial (V × Fin 2) ℚ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : PinCoord a b → ℝ ↦ crossVec κ (jacMat p a b Q z)) := by
  rw [contDiff_pi]
  intro j
  have hdet_fun : (fun z : PinCoord a b → ℝ ↦ crossVec κ (jacMat p a b Q z) j) =
      fun z ↦ ∑ σ : Equiv.Perm (Option ι),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ r : Option ι, augMat κ (jacMat p a b Q z) (Pi.single j 1)
          (σ r) r := by
    ext z
    simp [crossVec, Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [hdet_fun]
  refine ContDiff.sum fun σ _ ↦ contDiff_const.mul ?_
  have hprod : ∀ s : Finset (Option ι),
      ContDiff ℝ (⊤ : ℕ∞) (fun z : PinCoord a b → ℝ ↦
        ∏ r ∈ s, augMat κ (jacMat p a b Q z) (Pi.single j 1) (σ r) r) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      exact contDiff_const
    | insert r s hr ih =>
      have hfun : (fun z : PinCoord a b → ℝ ↦
          ∏ x ∈ insert r s, augMat κ (jacMat p a b Q z) (Pi.single j 1) (σ x) x) =
          fun z ↦ augMat κ (jacMat p a b Q z) (Pi.single j 1) (σ r) r *
            ∏ x ∈ s, augMat κ (jacMat p a b Q z) (Pi.single j 1) (σ x) x := by
        ext z; exact Finset.prod_insert hr
      rw [hfun]
      refine ContDiff.mul ?_ ih
      cases hσ : σ r with
      | none =>
        simp only [augMat, Matrix.of_apply]
        exact contDiff_const
      | some i =>
        simp only [augMat, Matrix.of_apply, jacMat]
        exact contDiff_aeval_flatPin p a b
          (MvPolynomial.pderiv ((κ.symm r).1.val, (κ.symm r).2) (Q i))
  exact hprod Finset.univ

/-- Chain rule along an integral curve: `d/dt (aeval (flatPin z(t)) P) = gradPin P (z(t)) ⬝ᵥ v`. -/
theorem hasDerivAt_aeval_flatPin_comp (p : V → EuclideanSpace ℝ (Fin 2)) {a b : V}
    (hab : a ≠ b) (P : MvPolynomial (V × Fin 2) ℚ) {γ : ℝ → PinCoord a b → ℝ}
    {v : PinCoord a b → ℝ} {t : ℝ} (hγ : HasDerivAt γ v t) :
    HasDerivAt (fun s ↦ (MvPolynomial.aeval (flatPin p a b (γ s)) P : ℝ))
      (v ⬝ᵥ gradPin p a b P (γ t)) t := by
  have hc := (hasStrictFDerivAt_aeval_flatPin p hab P (γ t)).hasFDerivAt.comp_hasDerivAt t hγ
  have hval : (∑ j : PinCoord a b,
      (MvPolynomial.aeval (flatPin p a b (γ t)) (MvPolynomial.pderiv (j.1.val, j.2) P) : ℝ) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : PinCoord a b ↦ ℝ) j) v =
      v ⬝ᵥ gradPin p a b P (γ t) := by
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, dotProduct, gradPin]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rwa [hval] at hc

/-- Reflection equivariance of `jacMat` for edge-length polynomials:
`jacMat Q (reflectPin z) = jacMat Q z * reflectMat`. -/
private lemma jacMat_reflectPin_eq_mul {ι : Type*} (p : V → EuclideanSpace ℝ (Fin 2))
    {a b : V} (hab : a ≠ b) (hpab : p a ≠ p b) (e : ι → Sym2 V) (z : PinCoord a b → ℝ) :
    jacMat p a b (fun i ↦ planarEdgePoly (e i)) (reflectPin p a b z) =
      jacMat p a b (fun i ↦ planarEdgePoly (e i)) z * reflectMat p a b := by
  ext i j
  have hfun : (fun w : PinCoord a b → ℝ ↦
      (MvPolynomial.aeval (flatPin p a b (reflectPin p a b w)) (planarEdgePoly (e i)) : ℝ)) =
      fun w ↦ (MvPolynomial.aeval (flatPin p a b w) (planarEdgePoly (e i)) : ℝ) := by
    ext w; exact aeval_planarEdgePoly_reflectPin p hpab w (e i)
  let L : (PinCoord a b → ℝ) →L[ℝ] (PinCoord a b → ℝ) :=
    (Matrix.mulVecLin (reflectMat p a b)).toContinuousLinearMap
  have href_deriv : HasFDerivAt (reflectPin p a b) L z := by
    have heq : reflectPin p a b = fun w ↦ reflectPin p a b 0 + L w := by
      ext w k; exact congr_fun (reflectPin_eq_add_mulVec p a b w) k
    rw [heq]
    simpa using (hasFDerivAt_const (reflectPin p a b 0) z).add L.hasFDerivAt
  have hd1 := (hasStrictFDerivAt_aeval_flatPin p hab (planarEdgePoly (e i))
    (reflectPin p a b z)).hasFDerivAt.comp z href_deriv
  have hd2 := (hasStrictFDerivAt_aeval_flatPin p hab (planarEdgePoly (e i)) z).hasFDerivAt
  rw [show (fun w ↦ (MvPolynomial.aeval (flatPin p a b w) (planarEdgePoly (e i)) : ℝ)) ∘
      reflectPin p a b = fun w ↦ (MvPolynomial.aeval (flatPin p a b w) (planarEdgePoly (e i)) : ℝ)
      from hfun] at hd1
  have huniq := hd1.unique hd2
  have hpt := congrArg (fun f : (PinCoord a b → ℝ) →L[ℝ] ℝ ↦ f (reflectMat p a b *ᵥ Pi.single j 1))
    huniq
  have hmul_single : reflectMat p a b *ᵥ (reflectMat p a b *ᵥ Pi.single j 1) = Pi.single j 1 := by
    rw [Matrix.mulVec_mulVec, reflectMat_mul_self p hpab, Matrix.one_mulVec]
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, L,
    LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, hmul_single] at hpt
  rw [Finset.sum_eq_single j] at hpt
  · simp only [Pi.single_eq_same, mul_one] at hpt
    rw [jacMat, Matrix.of_apply, hpt, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hMkj : (reflectMat p a b *ᵥ Pi.single j (1 : ℝ)) k = reflectMat p a b k j := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hMkj, jacMat, Matrix.of_apply]
  · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Reflection equivariance of the cross-product vector field:
`crossVec κ (jacMat Q (reflectPin z)) = σ • (reflectMat *ᵥ crossVec κ (jacMat Q z))`
for a sign `σ` with `σ ^ 2 = 1`. -/
theorem exists_sign_crossVec_reflectPin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : V → EuclideanSpace ℝ (Fin 2)) {a b : V} (hab : a ≠ b) (hpab : p a ≠ p b)
    (κ : PinCoord a b ≃ Option ι) (e : ι → Sym2 V) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ z : PinCoord a b → ℝ,
      crossVec κ (jacMat p a b (fun i ↦ planarEdgePoly (e i)) (reflectPin p a b z)) =
        σ • (reflectMat p a b *ᵥ crossVec κ (jacMat p a b (fun i ↦ planarEdgePoly (e i)) z)) := by
  let M' : Matrix (Option ι) (Option ι) ℝ :=
    Matrix.of fun c₁ c₂ ↦ reflectMat p a b (κ.symm c₁) (κ.symm c₂)
  have hM'sq : M' * M' = 1 := by
    ext c₁ c₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : ∑ c : Option ι, reflectMat p a b (κ.symm c₁) (κ.symm c) *
        reflectMat p a b (κ.symm c) (κ.symm c₂) =
        (reflectMat p a b * reflectMat p a b) (κ.symm c₁) (κ.symm c₂) := by
      rw [Matrix.mul_apply, ← κ.symm.sum_comp]
    change ∑ c : Option ι, reflectMat p a b (κ.symm c₁) (κ.symm c) *
        reflectMat p a b (κ.symm c) (κ.symm c₂) = if c₁ = c₂ then 1 else 0
    rw [hsum, reflectMat_mul_self p hpab, Matrix.one_apply]
    simp [κ.symm.injective.eq_iff]
  have hσ_sq : M'.det ^ 2 = 1 := by
    rw [sq, ← Matrix.det_mul, hM'sq, Matrix.det_one]
  refine ⟨M'.det, sq_eq_one_iff.mp hσ_sq, fun z ↦ ?_⟩
  ext j
  have hdot : ∀ w : PinCoord a b → ℝ,
      crossVec κ (jacMat p a b (fun i ↦ planarEdgePoly (e i)) (reflectPin p a b z)) ⬝ᵥ w =
      (M'.det • (reflectMat p a b *ᵥ
        crossVec κ (jacMat p a b (fun i ↦ planarEdgePoly (e i)) z))) ⬝ᵥ w := fun w ↦ by
    rw [crossVec_dotProduct, jacMat_reflectPin_eq_mul p hab hpab e z]
    have hmat : augMat κ (jacMat p a b (fun i ↦ planarEdgePoly (e i)) z * reflectMat p a b) w =
        augMat κ (jacMat p a b (fun i ↦ planarEdgePoly (e i)) z) (reflectMat p a b *ᵥ w) * M' := by
      ext r c
      rw [Matrix.mul_apply]
      cases r with
      | some i =>
        simp only [augMat, Matrix.of_apply, M', Matrix.mul_apply]
        rw [← κ.symm.sum_comp]
      | none =>
        simp only [augMat, Matrix.of_apply, M']
        have h1 : ∑ c' : Option ι, (reflectMat p a b *ᵥ w) (κ.symm c') *
            reflectMat p a b (κ.symm c') (κ.symm c) =
            ((reflectMat p a b)ᵀ *ᵥ (reflectMat p a b *ᵥ w)) (κ.symm c) := by
          calc ∑ c' : Option ι, (reflectMat p a b *ᵥ w) (κ.symm c') *
                reflectMat p a b (κ.symm c') (κ.symm c)
              = ∑ k : PinCoord a b, (reflectMat p a b *ᵥ w) k *
                reflectMat p a b k (κ.symm c) := Fintype.sum_equiv κ.symm _ _ (fun _ ↦ rfl)
            _ = ((reflectMat p a b)ᵀ *ᵥ (reflectMat p a b *ᵥ w)) (κ.symm c) := by
                simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]
        rw [h1, reflectMat_transpose, Matrix.mulVec_mulVec, reflectMat_mul_self p hpab,
          Matrix.one_mulVec]
    rw [hmat, Matrix.det_mul, ← crossVec_dotProduct, mul_comm, smul_dotProduct, smul_eq_mul]
    congr 1
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, reflectMat_transpose]
  simpa [dotProduct, Pi.single_apply] using hdot (Pi.single j 1)

/-- No regular point of a `(2n - 5)`-edge fiber (with `n ≥ 4`) is fixed by `reflectPin`. -/
theorem reflectPin_ne_self_of_linearIndependent {ι : Type*} [Fintype ι]
    (p : V → EuclideanSpace ℝ (Fin 2)) (hV : 4 ≤ Fintype.card V)
    {a b : V} (hab : a ≠ b) (hpab : p a ≠ p b) (e : ι → Sym2 V)
    (hcard : Fintype.card ι = 2 * Fintype.card V - 5) {z : PinCoord a b → ℝ}
    (hli : LinearIndependent ℝ (jacMat p a b (fun i ↦ planarEdgePoly (e i)) z).row) :
    reflectPin p a b z ≠ z := by
  intro hfix
  let q := pinCfg p a b z
  have hcollinear : ∀ v : V, ⟪pinNormal p a b, q v - p a⟫_ℝ = 0 := fun v ↦ by
    by_cases hva : v = a
    · subst hva; simp [q, pinCfg_a]
    · by_cases hvb : v = b
      · subst hvb; rw [show q v = p v from pinCfg_b p hab z]; exact inner_pinNormal_sub p hpab
      · have hqv : hyperplaneReflect (p a) (pinNormal p a b) (q v) = q v := by
          ext k
          have hk := congr_fun hfix (⟨v, hva, hvb⟩, k)
          simpa [reflectPin, q, pinCfg_of_ne p a b z hva hvb k] using hk
        rw [hyperplaneReflect_def, sub_eq_self] at hqv
        have hnorm := congrArg norm hqv
        rw [norm_smul, norm_zero, norm_pinNormal p hpab, mul_one, Real.norm_eq_abs, abs_eq_zero]
          at hnorm
        linarith
  -- Construct `n - 2` linearly independent vectors in `ker (jacMat)` by moving each free vertex
  -- along `pinNormal p a b`.
  let ξ : PinVert a b → (PinCoord a b → ℝ) := fun v₀ j ↦
    if j.1 = v₀ then pinNormal p a b j.2 else 0
  have hξ_ker : ∀ v₀ : PinVert a b,
      jacMat p a b (fun i ↦ planarEdgePoly (e i)) z *ᵥ ξ v₀ = 0 := fun v₀ ↦ by
    ext i
    let u : V → EuclideanSpace ℝ (Fin 2) := fun v ↦ if v = v₀.val then pinNormal p a b else 0
    have hsum := sum_aeval_pderiv_planarEdgePoly q u (e i)
    have hker_u : undirectedRigidityRow q (e i) u = 0 := by
      induction (e i) using Sym2.inductionOn with
      | _ x y =>
        rw [undirectedRigidityRow_mk]
        have hxy : ⟪pinNormal p a b, q x - q y⟫_ℝ = 0 := by
          rw [show q x - q y = (q x - p a) - (q y - p a) by abel, inner_sub_right,
            hcollinear x, hcollinear y, sub_self]
        by_cases hx : x = v₀.val <;> by_cases hy : y = v₀.val
        · simp [u, hx, hy]
        · rw [hx] at hxy
          simp only [u, hx, hy, ↓reduceIte, sub_zero]
          rw [real_inner_comm]; exact hxy
        · rw [hy] at hxy
          simp only [u, hx, hy, ↓reduceIte, zero_sub, inner_neg_right, real_inner_comm]
          rw [hxy, neg_zero]
        · simp [u, hx, hy]
    rw [hker_u, mul_zero] at hsum
    change ∑ j : PinCoord a b,
      MvPolynomial.aeval (flatPin p a b z) (MvPolynomial.pderiv (j.1.val, j.2)
        (planarEdgePoly (e i))) * ξ v₀ j = 0
    rw [← hsum, ← (pinCoordEquiv hab).sum_comp, Fintype.sum_sum_type]
    have hpin0 : ∑ bk : Bool × Fin 2,
        MvPolynomial.aeval (flatConfig q)
          (MvPolynomial.pderiv (pinCoordEquiv hab (Sum.inl bk)) (planarEdgePoly (e i))) *
        flatConfig u (pinCoordEquiv hab (Sum.inl bk)) = 0 := by
      refine Finset.sum_eq_zero fun bk _ ↦ ?_
      rcases bk with ⟨flag, k⟩
      have hne : (if flag then b else a) ≠ v₀.val := by
        cases flag
        · exact v₀.property.1.symm
        · exact v₀.property.2.symm
      simp [pinCoordEquiv, flatConfig_apply, u, hne]
    rw [hpin0, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j.1 = v₀
    · subst hj; simp [pinCoordEquiv, flatPin, q, flatConfig_apply, u, ξ]
    · have hj' : j.1.val ≠ v₀.val := fun h ↦ hj (Subtype.ext h)
      simp [pinCoordEquiv, flatPin, q, flatConfig_apply, u, ξ, hj, hj']
  have hξ_li : LinearIndependent ℝ ξ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc v₀
    have hn_ne : pinNormal p a b ≠ 0 := by
      intro h0
      have := norm_pinNormal p hpab
      rw [h0, norm_zero] at this
      exact zero_ne_one this
    obtain ⟨k, hk⟩ : ∃ k : Fin 2, pinNormal p a b k ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hn_ne (by ext k; exact hall k)
    have hpt := congr_fun hc (v₀, k)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, ξ] at hpt
    rw [Finset.sum_eq_single v₀] at hpt
    · simp only [↓reduceIte] at hpt
      exact (mul_eq_zero.mp hpt).resolve_right hk
    · intro w _ hne; simp [Ne.symm hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  let T := (jacMat p a b (fun i ↦ planarEdgePoly (e i)) z).mulVecLin
  have hker_le : Submodule.span ℝ (Set.range ξ) ≤ LinearMap.ker T := by
    rw [Submodule.span_le]
    rintro _ ⟨v₀, rfl⟩
    exact hξ_ker v₀
  have hker_dim : Fintype.card (PinVert a b) ≤ Module.finrank ℝ (LinearMap.ker T) := by
    rw [← finrank_span_eq_card hξ_li]
    exact Submodule.finrank_mono hker_le
  have hsurj : LinearMap.range T = ⊤ :=
    LinearMap.range_eq_top.mpr hli.mulVec_surjective
  have hnull := LinearMap.finrank_range_add_finrank_ker T
  rw [hsurj, finrank_top, Module.finrank_pi, Module.finrank_pi] at hnull
  have hcv := card_pinVert hab
  have hcc := card_pinCoord hab
  omega

end CrossProductField

section PinnedCrossFieldAPI

variable {V : Type*}

@[simp] theorem flatPin_def [DecidableEq V] (p : V → EuclideanSpace ℝ (Fin 2))
    (a b : V) (z : PinCoord a b → ℝ) :
    flatPin p a b z = flatConfig (pinCfg p a b z) := rfl

@[simp] theorem jacMat_apply {ι : Type*} [DecidableEq V]
    (p : V → EuclideanSpace ℝ (Fin 2)) (a b : V)
    (Q : ι → MvPolynomial (V × Fin 2) ℚ) (z : PinCoord a b → ℝ)
    (i : ι) (j : PinCoord a b) :
    jacMat p a b Q z i j =
      MvPolynomial.aeval (flatPin p a b z) (MvPolynomial.pderiv (j.1.val, j.2) (Q i)) := rfl

@[simp] theorem augMat_some {ι : Type*} {a b : V} (κ : PinCoord a b ≃ Option ι)
    (A : Matrix ι (PinCoord a b) ℝ) (w : PinCoord a b → ℝ) (i : ι) (c : Option ι) :
    augMat κ A w (some i) c = A i (κ.symm c) := rfl

@[simp] theorem augMat_none {ι : Type*} {a b : V} (κ : PinCoord a b ≃ Option ι)
    (A : Matrix ι (PinCoord a b) ℝ) (w : PinCoord a b → ℝ) (c : Option ι) :
    augMat κ A w none c = w (κ.symm c) := rfl

@[simp] theorem crossVec_apply {ι : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq V] {a b : V}
    (κ : PinCoord a b ≃ Option ι) (A : Matrix ι (PinCoord a b) ℝ) (j : PinCoord a b) :
    crossVec κ A j = (augMat κ A (Pi.single j 1)).det := rfl

@[simp] theorem pinnedFamily_inl {ι : Type*} (a b : V)
    (Q : ι → MvPolynomial (V × Fin 2) ℚ) (bk : Bool × Fin 2) :
    pinnedFamily a b Q (Sum.inl bk) = MvPolynomial.X (if bk.1 then b else a, bk.2) := rfl

@[simp] theorem pinnedFamily_inr {ι : Type*} (a b : V)
    (Q : ι → MvPolynomial (V × Fin 2) ℚ) (i : ι) :
    pinnedFamily a b Q (Sum.inr i) = Q i := rfl

end PinnedCrossFieldAPI

end EuclideanGeometry
