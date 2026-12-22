/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Regular.IsSMulRegular
public import TauCeti.RingTheory.Ideal.AssociatedGraded

import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Normal-Cone Graded Pieces, Graded Regularity, and Hironaka Normal Flatness

For an ideal $I \trianglelefteq R$ of a commutative ring $R$, this module develops Hironaka normal
flatness along $I$, its canonical linear equivalences with the associated graded pieces
`Ideal.GradedPiece I n`, its characterization via graded-piece regularity (`IsSMulRegular`) and
vertical torsion submodules, and Hironaka's plane-cusp deformation counterexample both globally
over $\mathbb{Q}[\tau, x, y]$ and after localization at the origin maximal ideal:

1. **Normal-cone graded pieces**: `Ideal.normalConeGradedPiece`, `Ideal.smul_top_ideal_pow`, and
   the $R$-linear equivalences `Ideal.quotientTensorPowEquivGradedPiece`,
   `Ideal.gradedPieceEquivNormalConeGradedPiece`, and
   `Ideal.quotientTensorPowEquivNormalConeGradedPiece`.
2. **Hironaka normal flatness**: `Ideal.IsNormallyFlat`, instances on $\top$ and $\bot$, maximal and
   principal regular constructors, and invariance across ring equivalences.
3. **Graded regularity and vertical torsion excess**: `IsSMulRegular` criteria on
   `Ideal.GradedPiece`, `Ideal.normalConeVerticalTorsion`, Hironaka's graded-regularity theorems,
   and the Colley–Kennedy weighted vertical torsion excess `Ideal.normalConeVerticalExcess`.
4. **Plane-cusp deformation counterexample**: `Ideal.cuspDeformationIdeal` in
   $\mathbb{Q}[\tau, x, y]$ and its localization at `Ideal.cuspOriginIdeal`.

## Main declarations

- `Ideal.normalConeGradedPiece`, `Ideal.smul_top_ideal_pow`,
  `Ideal.quotientTensorPowEquivGradedPiece`, `Ideal.gradedPieceEquivNormalConeGradedPiece`,
  `Ideal.quotientTensorPowEquivNormalConeGradedPiece`
- `Ideal.IsNormallyFlat`, `Ideal.instIsNormallyFlatTop`, `Ideal.instIsNormallyFlatBot`,
  `Ideal.IsNormallyFlat.of_isMaximal`, `Ideal.spanSingletonPowLinearEquiv`,
  `Ideal.IsNormallyFlat.of_span_singleton_nonZeroDivisor`, `Ideal.IsNormallyFlat.map_ringEquiv`,
  `Ideal.isNormallyFlat_map_ringEquiv_iff`
- `Ideal.isSMulRegular_gradedPiece_iff`, `Ideal.normalConeVerticalTorsion`,
  `Ideal.normalConeVerticalTorsion_eq_bot_iff`, `Ideal.isSMulRegular_gradedPiece_of_quotient_pow`,
  `Ideal.isSMulRegular_quotient_pow_of_gradedPieces`,
  `Ideal.forall_isSMulRegular_quotient_pow_le_iff`, `Ideal.forall_isSMulRegular_quotient_pow_iff`,
  `Ideal.IsNormallyFlat.isSMulRegular_gradedPiece`,
  `Ideal.IsNormallyFlat.isSMulRegular_quotient_pow`,
  `Ideal.finrank_normalConeVerticalTorsion_eq_zero_iff`, `Ideal.normalConeVerticalExcess`,
  `Ideal.normalConeVerticalExcess_eq_zero_iff`
- `Ideal.isNormallyFlat_span_X_one_rat`, `Ideal.tau_mul_cube_mem_sq`, `Ideal.cuspDeformationIdeal`,
  `Ideal.cuspOriginIdeal`, `Ideal.instIsPrimeCuspOriginIdeal`, `Ideal.isSMulRegular_quotient_cusp`,
  `Ideal.not_isSMulRegular_gradedPiece_cusp`, `Ideal.not_isNormallyFlat_cusp`,
  `Ideal.exists_proper_isNormallyFlat_and_not_isNormallyFlat`,
  `Ideal.isSMulRegular_quotient_cusp_localization`,
  `Ideal.not_isSMulRegular_gradedPiece_cusp_localization`,
  `Ideal.not_isNormallyFlat_cusp_localization`
-/

public section

open scoped TensorProduct

namespace Ideal

/-! ### Normal-cone graded pieces and associated graded equivalences -/

section NormalConeGradedPieces

variable {R : Type*} [CommRing R]

/-- The $n$-th normal-cone graded piece $I^n / I^{n+1} \le R / I^{n+1}$ of an ideal
$I \trianglelefteq R$, realized as the image of $I^n$ under $R \to R / I^{n+1}$. -/
def normalConeGradedPiece (I : Ideal R) (n : ℕ) : Submodule R (R ⧸ I ^ (n + 1)) :=
  Submodule.map (I ^ (n + 1)).mkQ (I ^ n)

/-- Definitional unfolding of `Ideal.normalConeGradedPiece`. -/
lemma normalConeGradedPiece_def (I : Ideal R) (n : ℕ) :
    I.normalConeGradedPiece n = Submodule.map (I ^ (n + 1)).mkQ (I ^ n) := by rfl

/-- A quotient class `Ideal.Quotient.mk (I ^ (n + 1)) x` belongs to `I.normalConeGradedPiece n`
if and only if `x ∈ I ^ n`. -/
@[simp, grind =]
lemma mk_mem_normalConeGradedPiece_iff (I : Ideal R) (n : ℕ) (x : R) :
    Ideal.Quotient.mk (I ^ (n + 1)) x ∈ I.normalConeGradedPiece n ↔ x ∈ I ^ n := by
  refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
  have hdiff : y - x ∈ I ^ n :=
    Ideal.pow_le_pow_right (Nat.le_succ n) ((Submodule.Quotient.eq (I ^ (n + 1))).mp hyx)
  simpa only [sub_sub_cancel] using (I ^ n).sub_mem hy hdiff

/-- In degree `0`, `I.normalConeGradedPiece 0` is the whole quotient `R ⧸ I ^ 1`. -/
@[simp, grind =]
lemma normalConeGradedPiece_zero (I : Ideal R) : I.normalConeGradedPiece 0 = ⊤ := by
  rw [eq_top_iff]; intro q _
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact (I.mk_mem_normalConeGradedPiece_iff 0 r).mpr (I.mem_pow_zero r)

/-- Inside the $R$-module $I^n$, the submodule $I \cdot \top$ coincides with the preimage of
$I^{n+1}$ along $(I^n).\mathrm{subtype}$. -/
theorem smul_top_ideal_pow (I : Ideal R) (n : ℕ) :
    I • (⊤ : Submodule R ↥(I ^ n)) = Submodule.comap (I ^ n).subtype (I ^ (n + 1)) := by
  refine le_antisymm (Submodule.smul_le.mpr fun r hr x _ ↦ ?_) fun x hx ↦ ?_
  · rw [Submodule.mem_comap, Submodule.coe_subtype, SetLike.val_smul, smul_eq_mul, pow_succ']
    exact Ideal.mul_mem_mul hr x.property
  · rw [Submodule.mem_comap, Submodule.coe_subtype, pow_succ'] at hx
    have hex : ∀ z ∈ I * I ^ n,
        ∃ y : ↥(I ^ n), y.val = z ∧ y ∈ I • (⊤ : Submodule R ↥(I ^ n)) := fun z hz ↦
      Submodule.mul_induction_on hz
        (fun r hr s hs ↦ ⟨r • (⟨s, hs⟩ : ↥(I ^ n)), rfl,
          Submodule.smul_mem_smul hr Submodule.mem_top⟩)
        (fun _ _ ⟨y₁, hy₁_eq, hy₁⟩ ⟨y₂, hy₂_eq, hy₂⟩ ↦
          ⟨y₁ + y₂, by rw [Submodule.coe_add, hy₁_eq, hy₂_eq], add_mem hy₁ hy₂⟩)
    obtain ⟨y, hyx, hy⟩ := hex x.val hx
    exact (Subtype.ext hyx : y = x) ▸ hy

/-- Canonical $R$-linear equivalence identifying $(R / I) \otimes_R I^n$ with the associated graded
piece `Ideal.GradedPiece I n` via $[r] \otimes x \mapsto [r \cdot x]$. -/
noncomputable def quotientTensorPowEquivGradedPiece (I : Ideal R) (n : ℕ) :
    ((R ⧸ I) ⊗[R] ↥(I ^ n)) ≃ₗ[R] I.GradedPiece n :=
  (TensorProduct.quotTensorEquivQuotSMul ↥(I ^ n) I).trans
    (Submodule.quotEquivOfEq _ _ (I.smul_top_ideal_pow n))

/-- Definitional unfolding of `Ideal.quotientTensorPowEquivGradedPiece`. -/
lemma quotientTensorPowEquivGradedPiece_def (I : Ideal R) (n : ℕ) :
    I.quotientTensorPowEquivGradedPiece n =
      (TensorProduct.quotTensorEquivQuotSMul ↥(I ^ n) I).trans
        (Submodule.quotEquivOfEq _ _ (I.smul_top_ideal_pow n)) := by rfl

/-- Evaluation of `Ideal.quotientTensorPowEquivGradedPiece` on a pure tensor `[r] ⊗ₜ x`. -/
@[simp, grind =]
lemma quotientTensorPowEquivGradedPiece_tmul (I : Ideal R) (n : ℕ) (r : R) (x : ↥(I ^ n)) :
    quotientTensorPowEquivGradedPiece I n (Ideal.Quotient.mk I r ⊗ₜ[R] x) =
      Submodule.Quotient.mk (r • x) := by simp [quotientTensorPowEquivGradedPiece_def]

/-- Evaluation of `Ideal.quotientTensorPowEquivGradedPiece` on `1 ⊗ₜ x`. -/
@[simp, grind =]
lemma quotientTensorPowEquivGradedPiece_one_tmul (I : Ideal R) (n : ℕ) (x : ↥(I ^ n)) :
    quotientTensorPowEquivGradedPiece I n (1 ⊗ₜ[R] x) = Submodule.Quotient.mk x := by
  simp [quotientTensorPowEquivGradedPiece_def]

/-- Inverse evaluation of `Ideal.quotientTensorPowEquivGradedPiece` on a quotient class. -/
@[simp, grind =]
lemma quotientTensorPowEquivGradedPiece_symm_mk (I : Ideal R) (n : ℕ) (x : ↥(I ^ n)) :
    (quotientTensorPowEquivGradedPiece I n).symm (Submodule.Quotient.mk x) = 1 ⊗ₜ[R] x := by rfl

/-- Canonical $R$-linear equivalence identifying `Ideal.GradedPiece I n` with the submodule
`Ideal.normalConeGradedPiece I n` of $R / I^{n+1}$. -/
noncomputable def gradedPieceEquivNormalConeGradedPiece (I : Ideal R) (n : ℕ) :
    I.GradedPiece n ≃ₗ[R] I.normalConeGradedPiece n :=
  (Submodule.quotEquivOfEq _ _ (by rw [LinearMap.ker_comp, Submodule.ker_mkQ])).trans
    ((LinearMap.quotKerEquivRange ((I ^ (n + 1)).mkQ.comp (I ^ n).subtype)).trans
      (LinearEquiv.ofEq _ _
        (by rw [LinearMap.range_comp, Submodule.range_subtype, normalConeGradedPiece_def])))

/-- Underlying quotient element of `Ideal.gradedPieceEquivNormalConeGradedPiece` on a class. -/
@[simp, grind =]
lemma coe_gradedPieceEquivNormalConeGradedPiece_mk (I : Ideal R) (n : ℕ) (x : ↥(I ^ n)) :
    (gradedPieceEquivNormalConeGradedPiece I n (Submodule.Quotient.mk x) : R ⧸ I ^ (n + 1)) =
      Ideal.Quotient.mk (I ^ (n + 1)) x.val := by rfl

/-- Inverse evaluation of `Ideal.gradedPieceEquivNormalConeGradedPiece` on a quotient class. -/
@[simp]
lemma gradedPieceEquivNormalConeGradedPiece_symm_mk (I : Ideal R) (n : ℕ) (x : R)
    (hx : Ideal.Quotient.mk (I ^ (n + 1)) x ∈ I.normalConeGradedPiece n) :
    (gradedPieceEquivNormalConeGradedPiece I n).symm ⟨Ideal.Quotient.mk (I ^ (n + 1)) x, hx⟩ =
      Submodule.Quotient.mk ⟨x, (I.mk_mem_normalConeGradedPiece_iff n x).mp hx⟩ := by
  apply (gradedPieceEquivNormalConeGradedPiece I n).injective; ext; simp

/-- Canonical $R$-linear equivalence identifying $(R / I) \otimes_R I^n$ with
`Ideal.normalConeGradedPiece I n` via $[r] \otimes x \mapsto [r x] \in I^n / I^{n+1}$. -/
noncomputable def quotientTensorPowEquivNormalConeGradedPiece (I : Ideal R) (n : ℕ) :
    ((R ⧸ I) ⊗[R] ↥(I ^ n)) ≃ₗ[R] I.normalConeGradedPiece n :=
  (quotientTensorPowEquivGradedPiece I n).trans (gradedPieceEquivNormalConeGradedPiece I n)

/-- Definitional unfolding of `Ideal.quotientTensorPowEquivNormalConeGradedPiece`. -/
lemma quotientTensorPowEquivNormalConeGradedPiece_def (I : Ideal R) (n : ℕ) :
    I.quotientTensorPowEquivNormalConeGradedPiece n =
      (I.quotientTensorPowEquivGradedPiece n).trans
        (I.gradedPieceEquivNormalConeGradedPiece n) := by rfl

/-- Underlying quotient element of `Ideal.quotientTensorPowEquivNormalConeGradedPiece` on a pure
tensor `[r] ⊗ₜ x`. -/
@[simp, grind =]
lemma coe_quotientTensorPowEquivNormalConeGradedPiece_tmul (I : Ideal R) (n : ℕ) (r : R)
    (x : ↥(I ^ n)) :
    (quotientTensorPowEquivNormalConeGradedPiece I n (Ideal.Quotient.mk I r ⊗ₜ[R] x) :
        R ⧸ I ^ (n + 1)) =
      Ideal.Quotient.mk (I ^ (n + 1)) (r * x.val) := by
  rw [quotientTensorPowEquivNormalConeGradedPiece_def, LinearEquiv.trans_apply,
    quotientTensorPowEquivGradedPiece_tmul, coe_gradedPieceEquivNormalConeGradedPiece_mk]
  rfl

/-- Inverse evaluation of `Ideal.quotientTensorPowEquivNormalConeGradedPiece` on a quotient
class. -/
@[simp]
lemma quotientTensorPowEquivNormalConeGradedPiece_symm_mk (I : Ideal R) (n : ℕ) (x : R)
    (hx : Ideal.Quotient.mk (I ^ (n + 1)) x ∈ I.normalConeGradedPiece n) :
    (quotientTensorPowEquivNormalConeGradedPiece I n).symm
        ⟨Ideal.Quotient.mk (I ^ (n + 1)) x, hx⟩ =
      1 ⊗ₜ[R] ⟨x, (I.mk_mem_normalConeGradedPiece_iff n x).mp hx⟩ := by
  simp [quotientTensorPowEquivNormalConeGradedPiece_def]

end NormalConeGradedPieces

/-! ### Hironaka normal flatness: constructors and ring-equivalence invariance -/

section HironakaNormalFlatness

private lemma tensor_eq_zero_of_subsingleton_right {A N M : Type*} [CommRing A]
    [AddCommMonoid N] [Module A N] [AddCommGroup M] [Module A M] [Subsingleton M]
    (z : N ⊗[A] M) : z = 0 :=
  TensorProduct.inductionOn z
    (fun _ m ↦ by rw [Subsingleton.elim m 0, TensorProduct.tmul_zero])
    (fun _ _ ha hb ↦ by rw [ha, hb, add_zero])

private lemma flat_of_subsingleton (A M : Type*) [CommRing A] [AddCommGroup M] [Module A M]
    [Subsingleton M] : Module.Flat A M :=
  Module.Flat.iff_rTensor_injectiveₛ.mpr fun _ _ _ _ x y _ ↦
    (tensor_eq_zero_of_subsingleton_right x).trans (tensor_eq_zero_of_subsingleton_right y).symm

/-- Hironaka normal flatness of an ideal $I \trianglelefteq R$: every associated graded tensor piece
$(R / I) \otimes_R I^n \cong I^n / I^{n+1}$ is a flat $(R / I)$-module. -/
class IsNormallyFlat {R : Type*} [CommRing R] (I : Ideal R) : Prop where
  /-- Flatness of the $n$-th normal-cone graded piece $(R / I) \otimes_R I^n$ over $R / I$ for
  every $n \in \mathbb{N}$. -/
  flat_quotientTensor_pow : ∀ n : ℕ, Module.Flat (R ⧸ I) ((R ⧸ I) ⊗[R] ↥(I ^ n))

/-- Unfolding characterization of `Ideal.IsNormallyFlat`. -/
lemma isNormallyFlat_iff {R : Type*} [CommRing R] (I : Ideal R) :
    I.IsNormallyFlat ↔ ∀ n : ℕ, Module.Flat (R ⧸ I) ((R ⧸ I) ⊗[R] ↥(I ^ n)) :=
  ⟨fun h ↦ h.flat_quotientTensor_pow, fun h ↦ ⟨h⟩⟩

/-- The unit ideal $\top = R$ is normally flat in every commutative ring $R$. -/
instance instIsNormallyFlatTop (R : Type*) [CommRing R] : (⊤ : Ideal R).IsNormallyFlat where
  flat_quotientTensor_pow n := by
    have : Subsingleton (R ⧸ (⊤ : Ideal R)) := Ideal.Quotient.subsingleton_iff.mpr rfl
    have : Subsingleton ((R ⧸ (⊤ : Ideal R)) ⊗[R] ↥((⊤ : Ideal R) ^ n)) :=
      Module.subsingleton (R ⧸ (⊤ : Ideal R)) _
    exact flat_of_subsingleton _ _

/-- The zero ideal $\bot = (0)$ is normally flat in every commutative ring $R$. -/
instance instIsNormallyFlatBot (R : Type*) [CommRing R] : (⊥ : Ideal R).IsNormallyFlat where
  flat_quotientTensor_pow
    | 0 => by
      let eTop : ↥((⊥ : Ideal R) ^ 0) ≃ₗ[R] R :=
        (LinearEquiv.ofEq _ _ ((pow_zero _).trans Ideal.one_eq_top)).trans Submodule.topEquiv
      exact Module.Flat.of_linearEquiv
        ((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl (R ⧸ (⊥ : Ideal R)) _)
          eTop).trans (TensorProduct.AlgebraTensorModule.rid R (R ⧸ (⊥ : Ideal R)) _))
    | n + 1 => by
      have : Subsingleton ↥((⊥ : Ideal R) ^ (n + 1)) := by
        rw [Submodule.bot_pow (Nat.succ_ne_zero n)]; infer_instance
      have : Subsingleton ((R ⧸ (⊥ : Ideal R)) ⊗[R] ↥((⊥ : Ideal R) ^ (n + 1))) :=
        ⟨fun x y ↦ (tensor_eq_zero_of_subsingleton_right x).trans
          (tensor_eq_zero_of_subsingleton_right y).symm⟩
      exact flat_of_subsingleton _ _

/-- Hironaka's point normal-flatness theorem: every maximal ideal $\mathfrak{m} \trianglelefteq R$
is normally flat because $R / \mathfrak{m}$ is a field. -/
theorem IsNormallyFlat.of_isMaximal {R : Type*} [CommRing R] (I : Ideal R) [I.IsMaximal] :
    I.IsNormallyFlat where
  flat_quotientTensor_pow _ := by
    let : Field (R ⧸ I) := Ideal.Quotient.field I
    exact Module.Flat.of_free

/-- Canonical $R$-linear equivalence $R \simeq_R (d)^n$ sending $r \mapsto r d^n$ for any
non-zero-divisor $d \in R$. -/
noncomputable def spanSingletonPowLinearEquiv {R : Type*} [CommRing R] {d : R}
    (hd : d ∈ nonZeroDivisors R) (n : ℕ) : R ≃ₗ[R] ↥(Ideal.span {d} ^ n) :=
  LinearEquiv.ofBijective
    { toFun := fun r ↦ ⟨r * d ^ n, Ideal.span_singleton_pow d n ▸
        Ideal.mem_span_singleton.mpr ⟨r, mul_comm r (d ^ n)⟩⟩
      map_add' := fun r₁ r₂ ↦ Subtype.ext (add_mul r₁ r₂ (d ^ n))
      map_smul' := fun c r ↦ Subtype.ext (by simp [mul_assoc]) }
    ⟨fun r₁ r₂ h ↦ by
      have hsub : (r₁ - r₂) * d ^ n = 0 := by
        rw [sub_mul, sub_eq_zero]; exact congrArg Subtype.val h
      exact sub_eq_zero.mp
        (mem_nonZeroDivisors_iff_right.mp (Submonoid.pow_mem _ hd n) (r₁ - r₂) hsub),
    fun y ↦ by
      have hy : y.val ∈ Ideal.span {d ^ n} := by rw [← Ideal.span_singleton_pow]; exact y.property
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hy
      exact ⟨r, Subtype.ext ((mul_comm r (d ^ n)).trans hr.symm)⟩⟩

/-- Evaluation of `Ideal.spanSingletonPowLinearEquiv` on an element `r : R`. -/
lemma spanSingletonPowLinearEquiv_apply {R : Type*} [CommRing R] {d : R}
    (hd : d ∈ nonZeroDivisors R) (n : ℕ) (r : R) :
    spanSingletonPowLinearEquiv hd n r =
      ⟨r * d ^ n, Ideal.span_singleton_pow d n ▸
        Ideal.mem_span_singleton.mpr ⟨r, mul_comm r (d ^ n)⟩⟩ := by rfl

/-- Underlying ring element of `Ideal.spanSingletonPowLinearEquiv hd n r`. -/
@[simp, grind =]
lemma coe_spanSingletonPowLinearEquiv_apply {R : Type*} [CommRing R] {d : R}
    (hd : d ∈ nonZeroDivisors R) (n : ℕ) (r : R) :
    (spanSingletonPowLinearEquiv hd n r : R) = r * d ^ n := by rfl

/-- Inverse evaluation of `Ideal.spanSingletonPowLinearEquiv` on a multiple `r * d ^ n`. -/
@[simp, grind =]
lemma spanSingletonPowLinearEquiv_symm_apply {R : Type*} [CommRing R] {d : R}
    (hd : d ∈ nonZeroDivisors R) (n : ℕ) (r : R) (hr : r * d ^ n ∈ Ideal.span {d} ^ n) :
    (spanSingletonPowLinearEquiv hd n).symm ⟨r * d ^ n, hr⟩ = r := by
  apply (spanSingletonPowLinearEquiv hd n).injective; ext; simp

/-- Multiplying the inverse image under `Ideal.spanSingletonPowLinearEquiv` by `d ^ n` recovers
the element. -/
@[simp]
lemma spanSingletonPowLinearEquiv_symm_apply_mul_pow {R : Type*} [CommRing R] {d : R}
    (hd : d ∈ nonZeroDivisors R) (n : ℕ) (y : ↥(Ideal.span {d} ^ n)) :
    (spanSingletonPowLinearEquiv hd n).symm y * d ^ n = (y : R) :=
  congrArg Subtype.val ((spanSingletonPowLinearEquiv hd n).apply_symm_apply y)

/-- Every principal ideal generated by a non-zero-divisor $d \in R$ (local equation of an effective
Cartier divisor) is normally flat. -/
theorem IsNormallyFlat.of_span_singleton_nonZeroDivisor {R : Type*} [CommRing R] {d : R}
    (hd : d ∈ nonZeroDivisors R) : (Ideal.span {d}).IsNormallyFlat where
  flat_quotientTensor_pow n :=
    Module.Flat.of_linearEquiv
      ((TensorProduct.AlgebraTensorModule.congr
        (LinearEquiv.refl (R ⧸ Ideal.span {d}) (R ⧸ Ideal.span {d}))
        (spanSingletonPowLinearEquiv hd n).symm).trans
        (TensorProduct.AlgebraTensorModule.rid R (R ⧸ Ideal.span {d}) (R ⧸ Ideal.span {d})))

private lemma flat_of_ringEquiv_addEquiv {A B M N : Type*} [CommRing A] [CommRing B]
    [AddCommGroup M] [Module A M] [Module.Flat A M] [AddCommGroup N] [Module B N]
    (f : A ≃+* B) (g : M ≃+ N) (hsmul : ∀ (a : A) (m : M), g (a • m) = f a • g m) :
    Module.Flat B N := by
  let _ : Algebra A B := f.toRingHom.toAlgebra
  let _ : Module A N := Module.compHom N f.toRingHom
  have : IsScalarTower A B N := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let gL : M ≃ₗ[A] N := { g with map_smul' := hsmul }
  have : Module.Flat A N := Module.Flat.of_linearEquiv gL.symm
  have : Module.Flat B (B ⊗[A] N) := inferInstance
  let bil : B →ₗ[A] N →ₗ[A] N :=
    { toFun := fun b ↦
        { toFun := fun n ↦ b • n, map_add' := smul_add b,
          map_smul' := fun a n ↦ smul_comm b (f a) n }
      map_add' := fun b₁ b₂ ↦ LinearMap.ext (add_smul b₁ b₂)
      map_smul' := fun a b ↦ LinearMap.ext (mul_smul (f a) b) }
  let toN : (B ⊗[A] N) →ₗ[B] N :=
    { toFun := TensorProduct.lift bil, map_add' := map_add (TensorProduct.lift bil)
      map_smul' := fun b z ↦ TensorProduct.inductionOn
        (motive := fun w ↦ TensorProduct.lift bil (b • w) = b • TensorProduct.lift bil w) z
        (fun b' n ↦ by
          simp only [TensorProduct.smul_tmul', TensorProduct.lift.tmul, bil, LinearMap.coe_mk,
            AddHom.coe_mk, smul_eq_mul, mul_smul]
          rfl)
        (fun _ _ h₁ h₂ ↦ by simp only [smul_add, map_add, h₁, h₂]) }
  let fromN : N →ₗ[B] (B ⊗[A] N) :=
    { toFun := fun n ↦ (1 : B) ⊗ₜ[A] n, map_add' := TensorProduct.tmul_add 1
      map_smul' := fun b n ↦ by
        have hb : b • n = (f.symm b : A) • n := by
          change b • n = f (f.symm b) • n; rw [f.apply_symm_apply]
        rw [hb, ← TensorProduct.smul_tmul, RingHom.id_apply, TensorProduct.smul_tmul']
        change (f (f.symm b) * 1) ⊗ₜ[A] n = (b * 1) ⊗ₜ[A] n; rw [f.apply_symm_apply] }
  exact Module.Flat.of_linearEquiv <| LinearEquiv.ofLinearMap fromN toN
    (LinearMap.ext fun z ↦ TensorProduct.inductionOn (motive := fun w ↦ fromN (toN w) = w) z
      (fun b n ↦ by
        change (1 : B) ⊗ₜ[A] (b • n) = b ⊗ₜ[A] n
        have hb : b • n = (f.symm b : A) • n := by
          change b • n = f (f.symm b) • n; rw [f.apply_symm_apply]
        rw [hb, ← TensorProduct.smul_tmul]
        change (f (f.symm b) * 1) ⊗ₜ[A] n = b ⊗ₜ[A] n; rw [f.apply_symm_apply, mul_one])
      (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]))
    (LinearMap.ext fun n ↦ one_smul B n)

/-- Normal flatness is preserved along any ring equivalence $e : R \simeq+* S$. -/
theorem IsNormallyFlat.map_ringEquiv {R S : Type*} [CommRing R] [CommRing S] {I : Ideal R}
    [hI : I.IsNormallyFlat] (e : R ≃+* S) : (I.map e.toRingHom).IsNormallyFlat where
  flat_quotientTensor_pow n := by
    let J : Ideal S := I.map e.toRingHom
    have hmem : ∀ {k : ℕ} (r : R), e r ∈ J ^ k ↔ r ∈ I ^ k := fun {k} r ↦
      ⟨fun hr ↦ by
        have h1 : e.symm (e r) ∈ (J ^ k).map e.symm.toRingHom :=
          Ideal.mem_map_of_mem e.symm.toRingHom hr
        rwa [Ideal.map_pow, Ideal.map_map, e.symm_toRingHom_comp_toRingHom, Ideal.map_id,
          e.symm_apply_apply] at h1,
      fun hr ↦ Ideal.map_pow e.toRingHom I k ▸ Ideal.mem_map_of_mem e.toRingHom hr⟩
    let eQ : R ⧸ I ≃+* S ⧸ J := Ideal.quotientEquiv I J e rfl
    let ePow : (R ⧸ I ^ (n + 1)) ≃+* (S ⧸ J ^ (n + 1)) :=
      Ideal.quotientEquiv (I ^ (n + 1)) (J ^ (n + 1)) e (Ideal.map_pow e.toRingHom I (n + 1)).symm
    let eGr : I.normalConeGradedPiece n ≃+ J.normalConeGradedPiece n :=
      { toFun := fun u ↦ ⟨ePow u.val, by
          rcases u with ⟨q, hq⟩; obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
          exact (J.mk_mem_normalConeGradedPiece_iff n (e x)).mpr
            ((hmem x).mpr ((I.mk_mem_normalConeGradedPiece_iff n x).mp hq))⟩
        invFun := fun v ↦ ⟨ePow.symm v.val, by
          rcases v with ⟨q, hq⟩; obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q
          exact (I.mk_mem_normalConeGradedPiece_iff n (e.symm y)).mpr
            ((hmem (e.symm y)).mp (by simpa using (J.mk_mem_normalConeGradedPiece_iff n y).mp hq))⟩
        left_inv := fun u ↦ Subtype.ext (ePow.symm_apply_apply u.val)
        right_inv := fun v ↦ Subtype.ext (ePow.apply_symm_apply v.val)
        map_add' := fun u₁ u₂ ↦ Subtype.ext (map_add ePow u₁.val u₂.val) }
    let g : ((R ⧸ I) ⊗[R] ↥(I ^ n)) ≃+ ((S ⧸ J) ⊗[S] ↥(J ^ n)) :=
      (I.quotientTensorPowEquivNormalConeGradedPiece n).toAddEquiv.trans
        (eGr.trans (J.quotientTensorPowEquivNormalConeGradedPiece n).symm.toAddEquiv)
    have : Module.Flat (R ⧸ I) ((R ⧸ I) ⊗[R] ↥(I ^ n)) := hI.flat_quotientTensor_pow n
    refine flat_of_ringEquiv_addEquiv eQ g fun q z ↦ ?_
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    apply (J.quotientTensorPowEquivNormalConeGradedPiece n).injective
    have hg_app : ∀ w : (R ⧸ I) ⊗[R] ↥(I ^ n),
        J.quotientTensorPowEquivNormalConeGradedPiece n (g w) =
          eGr (I.quotientTensorPowEquivNormalConeGradedPiece n w) := fun w ↦
      (J.quotientTensorPowEquivNormalConeGradedPiece n).apply_symm_apply _
    have hsmulI : Ideal.Quotient.mk I r • z = r • z := algebraMap_smul (R ⧸ I) r z
    have hsmulJ : eQ (Ideal.Quotient.mk I r) • g z = e r • g z :=
      algebraMap_smul (S ⧸ J) (e r) (g z)
    rw [hsmulI, hsmulJ, hg_app, (I.quotientTensorPowEquivNormalConeGradedPiece n).map_smul,
      (J.quotientTensorPowEquivNormalConeGradedPiece n).map_smul, hg_app]
    rcases I.quotientTensorPowEquivNormalConeGradedPiece n z with ⟨p, hp⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective p
    apply Subtype.ext
    change Ideal.Quotient.mk (J ^ (n + 1)) (e (r * x)) =
      Ideal.Quotient.mk (J ^ (n + 1)) (e r * e x)
    rw [map_mul]

/-- Equivalence characterization of `Ideal.IsNormallyFlat` across a ring equivalence
$e : R \simeq+* S$. -/
theorem isNormallyFlat_map_ringEquiv_iff {R S : Type*} [CommRing R] [CommRing S] (I : Ideal R)
    (e : R ≃+* S) : (I.map e.toRingHom).IsNormallyFlat ↔ I.IsNormallyFlat := by
  refine ⟨fun h ↦ ?_, fun h ↦ @IsNormallyFlat.map_ringEquiv R S _ _ I h e⟩
  have h' := @IsNormallyFlat.map_ringEquiv S R _ _ (I.map e.toRingHom) h e.symm
  rwa [Ideal.map_map, e.symm_toRingHom_comp_toRingHom, Ideal.map_id] at h'

end HironakaNormalFlatness

/-! ### Graded-piece regularity (`IsSMulRegular`) and vertical torsion submodules -/

section GradedRegularityAndVerticalTorsion

variable {R : Type*} [CommRing R]

/-- Scalar multiplication by $\tau \in R$ is regular on `Ideal.GradedPiece I n` if and only if for
every $a \in I^n$, $\tau a \in I^{n+1}$ implies $a \in I^{n+1}$. -/
theorem isSMulRegular_gradedPiece_iff (I : Ideal R) (τ : R) (n : ℕ) :
    IsSMulRegular (I.GradedPiece n) τ ↔ ∀ a ∈ I ^ n, τ * a ∈ I ^ (n + 1) → a ∈ I ^ (n + 1) := by
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
  exact ⟨fun h a ha hτa ↦ h ⟨a, ha⟩ hτa, fun h ⟨a, ha⟩ hτa ↦ h a ha hτa⟩

/-- The vertical $\tau$-torsion submodule $K_n(I, \tau) \le R / I^{n+1}$ of the $n$-th normal-cone
graded piece $I^n / I^{n+1}$, consisting of classes in `Ideal.normalConeGradedPiece I n` annihilated
by scalar multiplication by $\tau$. -/
def normalConeVerticalTorsion (I : Ideal R) (τ : R) (n : ℕ) : Submodule R (R ⧸ I ^ (n + 1)) :=
  I.normalConeGradedPiece n ⊓ LinearMap.ker (LinearMap.lsmul R (R ⧸ I ^ (n + 1)) τ)

/-- Definitional unfolding of `Ideal.normalConeVerticalTorsion`. -/
lemma normalConeVerticalTorsion_def (I : Ideal R) (τ : R) (n : ℕ) :
    I.normalConeVerticalTorsion τ n =
      I.normalConeGradedPiece n ⊓ LinearMap.ker (LinearMap.lsmul R (R ⧸ I ^ (n + 1)) τ) := by rfl

/-- Membership characterization of `Ideal.normalConeVerticalTorsion`. -/
@[simp, grind =]
lemma mem_normalConeVerticalTorsion_iff (I : Ideal R) (τ : R) (n : ℕ) (q : R ⧸ I ^ (n + 1)) :
    q ∈ I.normalConeVerticalTorsion τ n ↔ q ∈ I.normalConeGradedPiece n ∧ τ • q = 0 :=
  Iff.rfl

/-- Membership of a quotient class `Ideal.Quotient.mk (I ^ (n + 1)) x` in
`I.normalConeVerticalTorsion τ n`. -/
lemma mk_mem_normalConeVerticalTorsion_iff (I : Ideal R) (τ : R) (n : ℕ) (x : R) :
    Ideal.Quotient.mk (I ^ (n + 1)) x ∈ I.normalConeVerticalTorsion τ n ↔
      x ∈ I ^ n ∧ τ * x ∈ I ^ (n + 1) := by
  rw [mem_normalConeVerticalTorsion_iff, mk_mem_normalConeGradedPiece_iff]
  change (x ∈ I ^ n ∧ Submodule.Quotient.mk (p := I ^ (n + 1)) (τ * x) = 0) ↔ _
  rw [Submodule.Quotient.mk_eq_zero]

/-- The $n$-th vertical $\tau$-torsion submodule vanishes if and only if $\tau$ is regular on
`Ideal.GradedPiece I n`. -/
theorem normalConeVerticalTorsion_eq_bot_iff (I : Ideal R) (τ : R) (n : ℕ) :
    I.normalConeVerticalTorsion τ n = ⊥ ↔ IsSMulRegular (I.GradedPiece n) τ := by
  rw [Submodule.eq_bot_iff, isSMulRegular_gradedPiece_iff]
  refine ⟨fun h a ha hτa ↦ (Ideal.Quotient.eq_zero_iff_mem).mp
      (h _ ((I.mk_mem_normalConeVerticalTorsion_iff τ n a).mpr ⟨ha, hτa⟩)), fun h q hq ↦ ?_⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨ha, hτa⟩ := (I.mk_mem_normalConeVerticalTorsion_iff τ n a).mp hq
  exact (Ideal.Quotient.eq_zero_iff_mem).mpr (h a ha hτa)

/-- Quotient regularity of $\tau$ on $R / I^{n+1}$ implies graded-piece regularity of $\tau$ on
`Ideal.GradedPiece I n`. -/
theorem isSMulRegular_gradedPiece_of_quotient_pow {I : Ideal R} {τ : R} {n : ℕ}
    (h : IsSMulRegular (R ⧸ I ^ (n + 1)) τ) : IsSMulRegular (I.GradedPiece n) τ :=
  ((I.gradedPieceEquivNormalConeGradedPiece n).isSMulRegular_congr τ).mpr
    (h.submodule (I.normalConeGradedPiece n) τ)

/-- Inductive lift from graded-piece regularity of $\tau$ in all degrees $k < m$ to quotient
regularity of $\tau$ on $R / I^m$. -/
theorem isSMulRegular_quotient_pow_of_gradedPieces {I : Ideal R} {τ : R} :
    ∀ {m : ℕ}, (∀ k < m, IsSMulRegular (I.GradedPiece k) τ) → IsSMulRegular (R ⧸ I ^ m) τ
  | 0, _ => by
    rw [isSMulRegular_quotient_iff_mem_of_smul_mem, pow_zero, Ideal.one_eq_top]
    exact fun _ _ ↦ Submodule.mem_top
  | m + 1, h => by
    rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
    intro a hτa
    have ih := isSMulRegular_quotient_pow_of_gradedPieces fun k hk ↦ h k (Nat.lt_succ_of_lt hk)
    have ham : a ∈ I ^ m :=
      mem_of_isSMulRegular_quotient_of_smul_mem ih (Ideal.pow_le_pow_right (Nat.le_succ m) hτa)
    exact (I.isSMulRegular_gradedPiece_iff τ m).mp (h m (Nat.lt_succ_self m)) a ham hτa

/-- Bounded equivalence between quotient regularity of $\tau$ on $R / I^m$ for all $m \le N$ and
graded-piece regularity of $\tau$ on `Ideal.GradedPiece I n` for all $n < N$. -/
theorem forall_isSMulRegular_quotient_pow_le_iff (I : Ideal R) (τ : R) (N : ℕ) :
    (∀ m ≤ N, IsSMulRegular (R ⧸ I ^ m) τ) ↔ ∀ n < N, IsSMulRegular (I.GradedPiece n) τ :=
  ⟨fun h n hn ↦ isSMulRegular_gradedPiece_of_quotient_pow (h (n + 1) (Nat.succ_le_of_lt hn)),
    fun h m hm ↦ isSMulRegular_quotient_pow_of_gradedPieces (m := m) fun k hk ↦
      h k (lt_of_lt_of_le hk hm)⟩

/-- All-degree equivalence between quotient regularity of $\tau$ on $R / I^m$ for all $m \ge 1$ and
graded-piece regularity of $\tau$ on `Ideal.GradedPiece I n` for all $n \in \mathbb{N}$. -/
theorem forall_isSMulRegular_quotient_pow_iff (I : Ideal R) (τ : R) :
    (∀ m : ℕ, 1 ≤ m → IsSMulRegular (R ⧸ I ^ m) τ) ↔
      ∀ n : ℕ, IsSMulRegular (I.GradedPiece n) τ :=
  ⟨fun h n ↦ isSMulRegular_gradedPiece_of_quotient_pow
      (h (n + 1) (Nat.succ_le_succ (Nat.zero_le n))),
    fun h m _ ↦ isSMulRegular_quotient_pow_of_gradedPieces (m := m) fun k _ ↦ h k⟩

/-- Hironaka's graded-regularity theorem: if $I \trianglelefteq R$ is normally flat and $\tau \in R$
acts regularly on $R / I$, then $\tau$ acts regularly on every graded piece
`Ideal.GradedPiece I n`. -/
theorem IsNormallyFlat.isSMulRegular_gradedPiece {I : Ideal R} [hflat : I.IsNormallyFlat] {τ : R}
    (hτ : IsSMulRegular (R ⧸ I) τ) (n : ℕ) : IsSMulRegular (I.GradedPiece n) τ := by
  let A := R ⧸ I
  let M := A ⊗[R] ↥(I ^ n)
  have : Module.Flat A M := hflat.flat_quotientTensor_pow n
  let τbar : A := Ideal.Quotient.mk I τ
  have hτbar : IsSMulRegular A τbar := hτ
  have hMbar : IsSMulRegular M τbar :=
    ((TensorProduct.lid A M).isSMulRegular_congr τbar).mp (hτbar.rTensor M)
  have hMR : IsSMulRegular M τ := fun x y hxy ↦ hMbar <| by
    dsimp only at hxy ⊢
    rwa [← algebraMap_smul (R ⧸ I) τ x, ← algebraMap_smul (R ⧸ I) τ y] at hxy
  exact ((I.quotientTensorPowEquivGradedPiece n).isSMulRegular_congr τ).mp hMR

/-- If $I \trianglelefteq R$ is normally flat and $\tau \in R$ acts regularly on $R / I$, then
$\tau$ acts regularly on $R / I^m$ for every $m \in \mathbb{N}$. -/
theorem IsNormallyFlat.isSMulRegular_quotient_pow {I : Ideal R} [I.IsNormallyFlat] {τ : R}
    (hτ : IsSMulRegular (R ⧸ I) τ) (m : ℕ) : IsSMulRegular (R ⧸ I ^ m) τ :=
  isSMulRegular_quotient_pow_of_gradedPieces fun k _ ↦ IsNormallyFlat.isSMulRegular_gradedPiece hτ k

end GradedRegularityAndVerticalTorsion

/-! ### Weighted vertical torsion excess over a base field -/

section VerticalTorsionExcess

variable (k : Type*) [Field k] {R : Type*} [CommRing R] [Algebra k R]

/-- Over a field $k$, when the $n$-th vertical $\tau$-torsion submodule is finite-dimensional, its
$k$-vector-space dimension (`Module.finrank`) vanishes if and only if $\tau$ acts regularly on
`Ideal.GradedPiece I n`. -/
theorem finrank_normalConeVerticalTorsion_eq_zero_iff (I : Ideal R) (τ : R) (n : ℕ)
    [FiniteDimensional k (I.normalConeVerticalTorsion τ n)] :
    Module.finrank k (I.normalConeVerticalTorsion τ n) = 0 ↔ IsSMulRegular (I.GradedPiece n) τ := by
  rw [Module.finrank_zero_iff, Submodule.subsingleton_iff_eq_bot,
    normalConeVerticalTorsion_eq_bot_iff]

/-- Colley–Kennedy weighted vertical torsion excess
$\sum_{i=0}^{n-1} (\dim_k K_i(I, \tau)) \cdot \delta_i$ across the first $n$ normal-cone graded
pieces $I^i / I^{i+1}$. -/
noncomputable def normalConeVerticalExcess (I : Ideal R) (τ : R) (n : ℕ) (δ : Fin n → ℕ) : ℕ :=
  ∑ i : Fin n, Module.finrank k (I.normalConeVerticalTorsion τ i.val) * δ i

/-- Definitional unfolding of `Ideal.normalConeVerticalExcess`. -/
lemma normalConeVerticalExcess_def (I : Ideal R) (τ : R) (n : ℕ) (δ : Fin n → ℕ) :
    normalConeVerticalExcess k I τ n δ =
      ∑ i : Fin n, Module.finrank k (I.normalConeVerticalTorsion τ i.val) * δ i := by rfl

/-- At `n = 0`, `Ideal.normalConeVerticalExcess` vanishes trivially. -/
@[simp, grind =]
lemma normalConeVerticalExcess_zero (I : Ideal R) (τ : R) (δ : Fin 0 → ℕ) :
    normalConeVerticalExcess k I τ 0 δ = 0 := by rfl

/-- Colley–Kennedy vertical excess vanishing criterion: when each vertical $\tau$-torsion submodule
in degrees $i < n$ is finite-dimensional over $k$ and each polarized fiber degree $\delta_i$ is
strictly positive, `Ideal.normalConeVerticalExcess` vanishes if and only if $\tau$ acts regularly on
`Ideal.GradedPiece I i.1` for every $i : \mathrm{Fin}\,n$. -/
theorem normalConeVerticalExcess_eq_zero_iff (I : Ideal R) (τ : R) (n : ℕ) {δ : Fin n → ℕ}
    [∀ i : Fin n, FiniteDimensional k (I.normalConeVerticalTorsion τ i.val)]
    (hδ : ∀ i : Fin n, 0 < δ i) :
    normalConeVerticalExcess k I τ n δ = 0 ↔
      ∀ i : Fin n, IsSMulRegular (I.GradedPiece i.val) τ := by
  rw [normalConeVerticalExcess_def, Finset.sum_eq_zero_iff]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ by
    rw [(finrank_normalConeVerticalTorsion_eq_zero_iff k I τ i.val).mpr (h i), zero_mul]⟩
  rw [← finrank_normalConeVerticalTorsion_eq_zero_iff k I τ i.val]
  rcases Nat.eq_zero_or_pos (Module.finrank k (I.normalConeVerticalTorsion τ i.val)) with h0 | hpos
  · exact h0
  · exact False.elim (Nat.mul_ne_zero (Nat.ne_of_gt hpos) (Nat.ne_of_gt (hδ i))
      (h i (Finset.mem_univ i)))

end VerticalTorsionExcess

/-! ### Hironaka's plane-cusp deformation counterexample -/

section CuspDeformationAndWitnesses

/-- The coordinate-axis ideal $(X_1) \trianglelefteq \mathbb{Q}[X_0, X_1]$ is normally flat,
giving a normally flat ideal with a positive-dimension non-field quotient. -/
theorem isNormallyFlat_span_X_one_rat :
    (Ideal.span {(MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ)}).IsNormallyFlat :=
  IsNormallyFlat.of_span_singleton_nonZeroDivisor
    (mem_nonZeroDivisors_of_ne_zero (MvPolynomial.X_ne_zero 1))

/-- Universal algebraic normal-cone torsion relation $\tau x^3 \in (x^2, x y, y^2 - \tau x)^2$ in
any commutative ring $R$. -/
theorem tau_mul_cube_mem_sq {R : Type*} [CommRing R] (τ x y : R) :
    τ * x ^ 3 ∈ (Ideal.span ({x ^ 2, x * y, y ^ 2 - τ * x} : Set R)) ^ 2 := by
  rw [show τ * x ^ 3 = (x * y) * (x * y) - x ^ 2 * (y ^ 2 - τ * x) by ring, sq]
  exact sub_mem (Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp)))
    (Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp)))

/-- Hironaka's plane-cusp deformation ideal $I = (x^2, x y, y^2 - \tau x) \trianglelefteq
\mathbb{Q}[\tau, x, y]$ (with $\tau = X_0$, $x = X_1$, $y = X_2$). -/
noncomputable def cuspDeformationIdeal : Ideal (MvPolynomial (Fin 3) ℚ) :=
  Ideal.span ({(MvPolynomial.X 1 : MvPolynomial (Fin 3) ℚ) ^ 2,
    MvPolynomial.X 1 * MvPolynomial.X 2,
    (MvPolynomial.X 2) ^ 2 - MvPolynomial.X 0 * MvPolynomial.X 1} : Set (MvPolynomial (Fin 3) ℚ))

/-- Definitional unfolding of `Ideal.cuspDeformationIdeal`. -/
lemma cuspDeformationIdeal_def :
    cuspDeformationIdeal = Ideal.span ({(MvPolynomial.X 1 : MvPolynomial (Fin 3) ℚ) ^ 2,
      MvPolynomial.X 1 * MvPolynomial.X 2,
      (MvPolynomial.X 2) ^ 2 - MvPolynomial.X 0 * MvPolynomial.X 1} :
      Set (MvPolynomial (Fin 3) ℚ)) := by rfl

/-- The maximal ideal $\mathfrak{m}_0 = \ker(\mathrm{eval}\,0) = (\tau, x, y) \trianglelefteq
\mathbb{Q}[\tau, x, y]$ of the origin in $\mathbb{A}^3_{\mathbb{Q}}$. -/
noncomputable def cuspOriginIdeal : Ideal (MvPolynomial (Fin 3) ℚ) :=
  RingHom.ker (MvPolynomial.eval 0)

/-- Definitional unfolding of `Ideal.cuspOriginIdeal`. -/
lemma cuspOriginIdeal_def : cuspOriginIdeal = RingHom.ker (MvPolynomial.eval 0) := by rfl

/-- Membership in `Ideal.cuspOriginIdeal` is equivalent to vanishing at the origin `0`. -/
@[simp, grind =]
lemma mem_cuspOriginIdeal_iff (p : MvPolynomial (Fin 3) ℚ) :
    p ∈ cuspOriginIdeal ↔ MvPolynomial.eval 0 p = 0 := Iff.rfl

/-- `Ideal.cuspOriginIdeal` is a prime ideal of $\mathbb{Q}[\tau, x, y]$. -/
scoped instance instIsPrimeCuspOriginIdeal : cuspOriginIdeal.IsPrime :=
  RingHom.ker_isPrime (MvPolynomial.eval (0 : Fin 3 → ℚ))

private noncomputable def polyInX0 : Polynomial ℚ →+* MvPolynomial (Fin 3) ℚ :=
  Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)

private lemma exists_cusp_linear_rep (f : MvPolynomial (Fin 3) ℚ) :
    ∃ a₀ a₁ a₂ : Polynomial ℚ,
      f - (polyInX0 a₀ + polyInX0 a₁ * MvPolynomial.X 1 + polyInX0 a₂ * MvPolynomial.X 2) ∈
        cuspDeformationIdeal := by
  induction f using MvPolynomial.induction_on with
  | C q =>
    refine ⟨Polynomial.C q, 0, 0, ?_⟩
    convert cuspDeformationIdeal.zero_mem using 1; simp [polyInX0]
  | add f g hf hg =>
    rcases hf with ⟨a₀, a₁, a₂, ha⟩; rcases hg with ⟨b₀, b₁, b₂, hb⟩
    refine ⟨a₀ + b₀, a₁ + b₁, a₂ + b₂, ?_⟩
    convert add_mem ha hb using 1; simp only [map_add]; ring
  | mul_X p i hp =>
    rcases hp with ⟨a₀, a₁, a₂, ha⟩
    have hX0 : polyInX0 Polynomial.X = MvPolynomial.X 0 := by simp [polyInX0]
    have hx2 : (MvPolynomial.X 1 : MvPolynomial (Fin 3) ℚ) ^ 2 ∈ cuspDeformationIdeal :=
      Ideal.subset_span (by simp)
    have hxy : MvPolynomial.X 1 * MvPolynomial.X 2 ∈ cuspDeformationIdeal :=
      Ideal.subset_span (by simp)
    have hy2 : (MvPolynomial.X 2) ^ 2 - MvPolynomial.X 0 * MvPolynomial.X 1 ∈
        cuspDeformationIdeal := Ideal.subset_span (by simp)
    fin_cases i
    · simp only [Fin.zero_eta]; refine ⟨Polynomial.X * a₀, Polynomial.X * a₁, Polynomial.X * a₂, ?_⟩
      convert cuspDeformationIdeal.mul_mem_left (MvPolynomial.X 0) ha using 1
      simp only [map_mul, hX0]; ring
    · simp only [Fin.mk_one]; refine ⟨0, a₀, 0, ?_⟩
      convert add_mem (add_mem (cuspDeformationIdeal.mul_mem_left (MvPolynomial.X 1) ha)
        (cuspDeformationIdeal.mul_mem_left (polyInX0 a₁) hx2))
        (cuspDeformationIdeal.mul_mem_left (polyInX0 a₂) hxy) using 1
      simp only [map_zero]; ring
    · simp only [Fin.reduceFinMk]; refine ⟨0, Polynomial.X * a₂, a₀, ?_⟩
      convert add_mem (add_mem (cuspDeformationIdeal.mul_mem_left (MvPolynomial.X 2) ha)
        (cuspDeformationIdeal.mul_mem_left (polyInX0 a₁) hxy))
        (cuspDeformationIdeal.mul_mem_left (polyInX0 a₂) hy2) using 1
      simp only [map_zero, map_mul, hX0]; ring

private noncomputable def cuspTestHom :
    MvPolynomial (Fin 3) ℚ →+* Polynomial (Polynomial ℚ) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C) fun i ↦
    if i = 0 then Polynomial.C (Polynomial.X ^ 2)
    else if i = 1 then Polynomial.X ^ 2
    else Polynomial.C Polynomial.X * Polynomial.X

private lemma cuspTestHom_polyInX0 (a : Polynomial ℚ) :
    cuspTestHom (polyInX0 a) = Polynomial.C (a.comp (Polynomial.X ^ 2)) :=
  DFunLike.congr_fun (Polynomial.ringHom_ext (fun q ↦ by simp [cuspTestHom, polyInX0])
    (by simp [cuspTestHom, polyInX0]) : cuspTestHom.comp polyInX0 =
      Polynomial.C.comp (Polynomial.compRingHom (Polynomial.X ^ 2))) a

private lemma comp_X_sq_eq_zero {a : Polynomial ℚ} (h : a.comp (Polynomial.X ^ 2) = 0) :
    a = 0 := by
  rcases eq_or_ne a 0 with rfl | ha0
  · rfl
  · have hlead : (a.comp (Polynomial.X ^ 2)).leadingCoeff = 0 := by rw [h]; simp
    rw [Polynomial.leadingCoeff_comp (by simp : (Polynomial.X ^ 2 : Polynomial ℚ).natDegree ≠ 0),
      Polynomial.leadingCoeff_X_pow, one_pow, mul_one] at hlead
    exact False.elim (ha0 (Polynomial.leadingCoeff_eq_zero.mp hlead))

private lemma coeff_lt_three_eq_zero_of_mem_cuspDeformationIdeal
    {g : MvPolynomial (Fin 3) ℚ} (hg : g ∈ cuspDeformationIdeal) :
    cuspTestHom g ∈ Ideal.span {(Polynomial.X : Polynomial (Polynomial ℚ)) ^ 3} := by
  have hX0 : cuspTestHom (MvPolynomial.X 0) = Polynomial.C (Polynomial.X ^ 2) := by
    simp [cuspTestHom]
  have hX1 : cuspTestHom (MvPolynomial.X 1) = Polynomial.X ^ 2 := by simp [cuspTestHom]
  have hX2 : cuspTestHom (MvPolynomial.X 2) = Polynomial.C Polynomial.X * Polynomial.X := by
    simp [cuspTestHom]
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
    (fun r a _ ha ↦ by rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ ha) hg
  rintro _ (rfl | rfl | rfl)
  · rw [map_pow, hX1, Ideal.mem_span_singleton]; exact ⟨Polynomial.X, by ring⟩
  · rw [map_mul, hX1, hX2, Ideal.mem_span_singleton]; exact ⟨Polynomial.C Polynomial.X, by ring⟩
  · rw [map_sub, map_pow, map_mul, hX0, hX1, hX2]
    convert zero_mem (Ideal.span {(Polynomial.X : Polynomial (Polynomial ℚ)) ^ 3}) using 1
    rw [mul_pow, ← Polynomial.C_pow]; ring

private lemma coeff_zero_one_two_eq_zero_of_mem_span_X_cube {P : Polynomial (Polynomial ℚ)}
    (hP : P ∈ Ideal.span {(Polynomial.X : Polynomial (Polynomial ℚ)) ^ 3}) :
    P.coeff 0 = 0 ∧ P.coeff 1 = 0 ∧ P.coeff 2 = 0 := by
  rcases Ideal.mem_span_singleton.mp hP with ⟨Q, rfl⟩
  exact ⟨by simp, by rw [mul_comm, Polynomial.coeff_mul_X_pow']; simp,
    by rw [mul_comm, Polynomial.coeff_mul_X_pow']; simp⟩

private lemma mem_cuspDeformationIdeal_of_mul_X0_mem {u f : MvPolynomial (Fin 3) ℚ}
    (hu : u ∉ cuspOriginIdeal) (hmem : u * (MvPolynomial.X 0 * f) ∈ cuspDeformationIdeal) :
    f ∈ cuspDeformationIdeal := by
  obtain ⟨a₀, a₁, a₂, hrep⟩ := exists_cusp_linear_rep f
  set L := polyInX0 a₀ + polyInX0 a₁ * MvPolynomial.X 1 + polyInX0 a₂ * MvPolynomial.X 2
  have huL_mem : u * (MvPolynomial.X 0 * L) ∈ cuspDeformationIdeal := by
    convert cuspDeformationIdeal.sub_mem hmem
      (cuspDeformationIdeal.mul_mem_left (u * MvPolynomial.X 0) hrep) using 1
    ring
  clear hmem
  have hu0_ne : (cuspTestHom u).coeff 0 ≠ 0 := fun h0 ↦ hu <| by
    rw [mem_cuspOriginIdeal_iff]
    let ev0 : Polynomial (Polynomial ℚ) →+* ℚ :=
      (Polynomial.evalRingHom 0).comp (Polynomial.evalRingHom 0)
    have hcoeff0 : ((cuspTestHom u).coeff 0).eval 0 = ev0 (cuspTestHom u) := by
      change ((cuspTestHom u).coeff 0).eval 0 = ((cuspTestHom u).eval 0).eval 0
      rw [Polynomial.coeff_zero_eq_eval_zero]
    have hev : ev0.comp cuspTestHom = MvPolynomial.eval 0 :=
      MvPolynomial.ringHom_ext (fun q ↦ by simp [ev0, cuspTestHom])
        (fun i ↦ by fin_cases i <;> simp [ev0, cuspTestHom])
    rw [← RingHom.comp_apply _ _ u, hev] at hcoeff0
    rw [← hcoeff0, h0, Polynomial.eval_zero]
  obtain ⟨hc0, hc1, hc2⟩ := coeff_zero_one_two_eq_zero_of_mem_span_X_cube
    (coeff_lt_three_eq_zero_of_mem_cuspDeformationIdeal huL_mem)
  have hX0 : cuspTestHom (MvPolynomial.X 0) = Polynomial.C (Polynomial.X ^ 2) := by
    simp [cuspTestHom]
  have hX1 : cuspTestHom (MvPolynomial.X 1) = Polynomial.X ^ 2 := by simp [cuspTestHom]
  have hX2 : cuspTestHom (MvPolynomial.X 2) = Polynomial.C Polynomial.X * Polynomial.X := by
    simp [cuspTestHom]
  have hψL : cuspTestHom (MvPolynomial.X 0 * L) =
      Polynomial.C (Polynomial.X ^ 2 * a₀.comp (Polynomial.X ^ 2)) +
        Polynomial.C (Polynomial.X ^ 3 * a₂.comp (Polynomial.X ^ 2)) * Polynomial.X +
        Polynomial.C (Polynomial.X ^ 2 * a₁.comp (Polynomial.X ^ 2)) * Polynomial.X ^ 2 := by
    simp only [L, map_mul, map_add, cuspTestHom_polyInX0, hX0, hX1, hX2, Polynomial.C_pow]; ring
  rw [map_mul, hψL] at hc0 hc1 hc2
  set U := cuspTestHom u
  set A₀ := Polynomial.X ^ 2 * a₀.comp (Polynomial.X ^ 2)
  set A₂ := Polynomial.X ^ 3 * a₂.comp (Polynomial.X ^ 2)
  set A₁ := Polynomial.X ^ 2 * a₁.comp (Polynomial.X ^ 2)
  have hprod : U * (Polynomial.C A₀ + Polynomial.C A₂ * Polynomial.X +
      Polynomial.C A₁ * Polynomial.X ^ 2) =
      A₀ • U + (A₂ • U) * Polynomial.X + (A₁ • U) * Polynomial.X ^ 2 := by
    simp only [Algebra.smul_def, Polynomial.algebraMap_eq]; ring
  rw [hprod] at hc0 hc1 hc2
  simp only [Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
    Polynomial.coeff_mul_X_zero, Polynomial.coeff_mul_X_pow', Nat.reduceLeDiff, reduceIte,
    add_zero] at hc0 hc1 hc2
  have hA₀ : A₀ = 0 := (mul_eq_zero.mp hc0).resolve_right hu0_ne
  have ha₀ : a₀ = 0 :=
    comp_X_sq_eq_zero ((mul_eq_zero.mp hA₀).resolve_left (pow_ne_zero 2 Polynomial.X_ne_zero))
  simp only [hA₀, zero_mul, zero_add, Polynomial.coeff_mul_X] at hc1
  have hA₂ : A₂ = 0 := (mul_eq_zero.mp hc1).resolve_right hu0_ne
  have ha₂ : a₂ = 0 :=
    comp_X_sq_eq_zero ((mul_eq_zero.mp hA₂).resolve_left (pow_ne_zero 3 Polynomial.X_ne_zero))
  simp only [hA₀, hA₂, zero_smul, zero_mul, zero_add, Polynomial.coeff_zero, tsub_self] at hc2
  have hA₁ : A₁ = 0 := (mul_eq_zero.mp hc2).resolve_right hu0_ne
  have ha₁ : a₁ = 0 :=
    comp_X_sq_eq_zero ((mul_eq_zero.mp hA₁).resolve_left (pow_ne_zero 2 Polynomial.X_ne_zero))
  have hL0 : L = 0 := by simp [L, ha₀, ha₁, ha₂]
  rwa [hL0, sub_zero] at hrep

private noncomputable def cuspAxisEval : MvPolynomial (Fin 3) ℚ →+* Polynomial ℚ :=
  MvPolynomial.eval₂Hom Polynomial.C fun i ↦ if i = 1 then Polynomial.X else 0

private lemma cuspAxisEval_eval_zero (p : MvPolynomial (Fin 3) ℚ) :
    (cuspAxisEval p).eval 0 = MvPolynomial.eval 0 p :=
  DFunLike.congr_fun (MvPolynomial.ringHom_ext (fun q ↦ by simp [cuspAxisEval])
    (fun i ↦ by fin_cases i <;> simp [cuspAxisEval]) :
    (Polynomial.evalRingHom 0).comp cuspAxisEval = MvPolynomial.eval 0) p

private lemma map_cuspAxisEval_cuspDeformationIdeal_le :
    Ideal.map cuspAxisEval cuspDeformationIdeal ≤ Ideal.span {Polynomial.X ^ 2} := by
  rw [cuspDeformationIdeal_def, Ideal.map_span, Ideal.span_le]
  rintro _ ⟨w, hw, rfl⟩
  rcases Set.mem_insert_iff.mp hw with rfl | hw
  · rw [map_pow]; simp [cuspAxisEval]
  · rcases Set.mem_insert_iff.mp hw with rfl | hw
    · rw [map_mul]; simp [cuspAxisEval]
    · rw [Set.mem_singleton_iff.mp hw, map_sub, map_pow, map_mul]; simp [cuspAxisEval]

private lemma X1_cube_mem_cuspDeformationIdeal :
    (MvPolynomial.X 1 : MvPolynomial (Fin 3) ℚ) ^ 3 ∈ cuspDeformationIdeal := by
  have hx2 : (MvPolynomial.X 1 : MvPolynomial (Fin 3) ℚ) ^ 2 ∈ cuspDeformationIdeal :=
    Ideal.subset_span (by simp)
  simpa only [← pow_succ'] using cuspDeformationIdeal.mul_mem_left (MvPolynomial.X 1) hx2

private lemma not_mul_X1_cube_mem_cuspDeformationIdeal_sq {w : MvPolynomial (Fin 3) ℚ}
    (hw : w ∉ cuspOriginIdeal) :
    w * (MvPolynomial.X 1) ^ 3 ∉ cuspDeformationIdeal ^ 2 := by
  intro hmem
  have hmem_poly : cuspAxisEval w * Polynomial.X ^ 3 ∈
      Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 4} := by
    have h1 := Ideal.mem_map_of_mem cuspAxisEval hmem
    have hev1 : cuspAxisEval (MvPolynomial.X 1) = Polynomial.X := by simp [cuspAxisEval]
    rw [map_mul, map_pow, hev1, Ideal.map_pow] at h1
    have h2 := Ideal.pow_right_mono map_cuspAxisEval_cuspDeformationIdeal_le 2 h1
    rwa [Ideal.span_singleton_pow, ← pow_mul] at h2
  rcases Ideal.mem_span_singleton.mp hmem_poly with ⟨q, hq⟩
  have hw_eval : (cuspAxisEval w).eval 0 ≠ 0 := cuspAxisEval_eval_zero w ▸ hw
  have hX4 : (Polynomial.X : Polynomial ℚ) ^ 4 = Polynomial.X ^ 3 * Polynomial.X := by ring
  have hrel : Polynomial.X ^ 3 * (cuspAxisEval w - Polynomial.X * q) = 0 := by
    linear_combination hq - q * hX4
  have hsub : cuspAxisEval w = Polynomial.X * q :=
    sub_eq_zero.mp ((mul_eq_zero.mp hrel).resolve_left (pow_ne_zero 3 Polynomial.X_ne_zero))
  exact hw_eval (by rw [hsub, Polynomial.eval_mul, Polynomial.eval_X, zero_mul])

/-- Despite the normal-cone failure in degree $1$, the deformation parameter $\tau = X_0$ acts
regularly on $\mathbb{Q}[\tau, x, y] / (x^2, x y, y^2 - \tau x)$. -/
theorem isSMulRegular_quotient_cusp :
    IsSMulRegular (MvPolynomial (Fin 3) ℚ ⧸ cuspDeformationIdeal)
      (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℚ) := by
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
  intro f hf
  have h1 : (1 : MvPolynomial (Fin 3) ℚ) ∉ cuspOriginIdeal := by
    rw [mem_cuspOriginIdeal_iff, map_one]; exact one_ne_zero
  exact mem_cuspDeformationIdeal_of_mul_X0_mem h1 (by simpa only [smul_eq_mul, one_mul] using hf)

/-- On $\mathbb{Q}[\tau, x, y]$, $\tau = X_0$ fails graded-piece regularity on the degree-$1$
normal-cone piece `cuspDeformationIdeal.GradedPiece 1`, since $x^3 \in I \setminus I^2$ satisfies
$\tau x^3 \in I^2$. -/
theorem not_isSMulRegular_gradedPiece_cusp :
    ¬ IsSMulRegular (cuspDeformationIdeal.GradedPiece 1)
      (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℚ) := by
  rw [isSMulRegular_gradedPiece_iff]
  intro hreg
  have hx3_mem : (MvPolynomial.X 1 : MvPolynomial (Fin 3) ℚ) ^ 3 ∈ cuspDeformationIdeal ^ 1 :=
    (pow_one cuspDeformationIdeal).symm ▸ X1_cube_mem_cuspDeformationIdeal
  have hx3_sq : (MvPolynomial.X 1 : MvPolynomial (Fin 3) ℚ) ^ 3 ∈ cuspDeformationIdeal ^ 2 :=
    hreg ((MvPolynomial.X 1) ^ 3) hx3_mem
      (tau_mul_cube_mem_sq (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2))
  have h1 : (1 : MvPolynomial (Fin 3) ℚ) ∉ cuspOriginIdeal := by
    rw [mem_cuspOriginIdeal_iff, map_one]; exact one_ne_zero
  exact not_mul_X1_cube_mem_cuspDeformationIdeal_sq h1 (by simpa only [one_mul] using hx3_sq)

/-- Hironaka's plane-cusp deformation ideal $(x^2, x y, y^2 - \tau x) \trianglelefteq
\mathbb{Q}[\tau, x, y]$ is not normally flat. -/
theorem not_isNormallyFlat_cusp : ¬ cuspDeformationIdeal.IsNormallyFlat :=
  fun h ↦ not_isSMulRegular_gradedPiece_cusp
    (@IsNormallyFlat.isSMulRegular_gradedPiece _ _ _ h _ isSMulRegular_quotient_cusp 1)

/-- On $\mathbb{Q}[\tau, x, y]$, there exist both a nontrivial proper ideal that is normally flat
and a nontrivial proper ideal that is not normally flat. -/
theorem exists_proper_isNormallyFlat_and_not_isNormallyFlat :
    (∃ I : Ideal (MvPolynomial (Fin 3) ℚ), I ≠ ⊥ ∧ I ≠ ⊤ ∧ I.IsNormallyFlat) ∧
      (∃ J : Ideal (MvPolynomial (Fin 3) ℚ), J ≠ ⊥ ∧ J ≠ ⊤ ∧ ¬ J.IsNormallyFlat) := by
  refine ⟨⟨Ideal.span {MvPolynomial.X 1}, ?_, ?_,
      IsNormallyFlat.of_span_singleton_nonZeroDivisor
        (mem_nonZeroDivisors_of_ne_zero (MvPolynomial.X_ne_zero 1))⟩,
    ⟨cuspDeformationIdeal, ?_, ?_, not_isNormallyFlat_cusp⟩⟩
  · rw [ne_eq, Ideal.span_singleton_eq_bot]; exact MvPolynomial.X_ne_zero 1
  · intro htop
    rcases Ideal.mem_span_singleton.mp (htop ▸ Submodule.mem_top :
      (1 : MvPolynomial (Fin 3) ℚ) ∈ _) with ⟨q, hq⟩
    have hev := congrArg (MvPolynomial.eval (0 : Fin 3 → ℚ)) hq; simp at hev
  · intro hbot
    have hx2 : (MvPolynomial.X 1 : MvPolynomial (Fin 3) ℚ) ^ 2 ∈ (⊥ : Ideal _) :=
      hbot ▸ Ideal.subset_span (by simp)
    exact pow_ne_zero 2 (MvPolynomial.X_ne_zero (1 : Fin 3)) (Ideal.mem_bot.mp hx2)
  · intro htop
    have hle : cuspDeformationIdeal ≤ cuspOriginIdeal := by
      rw [cuspDeformationIdeal_def, Ideal.span_le]
      rintro _ (rfl | rfl | rfl) <;> simp [mem_cuspOriginIdeal_iff]
    have h1 : (1 : MvPolynomial (Fin 3) ℚ) ∈ cuspOriginIdeal := hle (htop ▸ Submodule.mem_top)
    rw [mem_cuspOriginIdeal_iff, map_one] at h1; exact one_ne_zero h1

/-- After localizing $\mathbb{Q}[\tau, x, y]$ at `Ideal.cuspOriginIdeal`, $\tau$ remains regular on
$S / I S$. -/
theorem isSMulRegular_quotient_cusp_localization (S : Type*) [CommRing S]
    [Algebra (MvPolynomial (Fin 3) ℚ) S] [IsLocalization.AtPrime S cuspOriginIdeal] :
    IsSMulRegular (S ⧸ cuspDeformationIdeal.map (algebraMap (MvPolynomial (Fin 3) ℚ) S))
      (algebraMap (MvPolynomial (Fin 3) ℚ) S (MvPolynomial.X 0)) := by
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
  intro z hz; rw [smul_eq_mul] at hz
  obtain ⟨⟨f, u⟩, hfu⟩ := IsLocalization.surj cuspOriginIdeal.primeCompl z
  dsimp only at hfu
  have hmul : algebraMap (MvPolynomial (Fin 3) ℚ) S (MvPolynomial.X 0 * f) ∈
      cuspDeformationIdeal.map (algebraMap (MvPolynomial (Fin 3) ℚ) S) := by
    rw [map_mul, ← hfu, ← mul_assoc]; exact Ideal.mul_mem_right _ _ hz
  rw [IsLocalization.mem_map_algebraMap_iff cuspOriginIdeal.primeCompl S] at hmul
  rcases hmul with ⟨⟨g, v⟩, hgv⟩
  obtain ⟨w, hw⟩ := (IsLocalization.eq_iff_exists cuspOriginIdeal.primeCompl S).mp
    (by simpa [map_mul] using hgv :
      algebraMap (MvPolynomial (Fin 3) ℚ) S (MvPolynomial.X 0 * f * v.val) =
        algebraMap (MvPolynomial (Fin 3) ℚ) S g.val)
  have hmemR : (w.val * v.val) * (MvPolynomial.X 0 * f) ∈ cuspDeformationIdeal := by
    convert cuspDeformationIdeal.mul_mem_left w.val g.property using 1; linear_combination hw
  have hf_mem := mem_cuspDeformationIdeal_of_mul_X0_mem (w * v).property hmemR
  obtain ⟨u_inv, hu_inv⟩ := (IsLocalization.map_units S u).exists_left_inv
  have hz_eq : z = u_inv * algebraMap (MvPolynomial (Fin 3) ℚ) S f := by
    calc z = u_inv * (algebraMap (MvPolynomial (Fin 3) ℚ) S u.val * z) := by
          rw [← mul_assoc, hu_inv, one_mul]
      _ = u_inv * (z * algebraMap (MvPolynomial (Fin 3) ℚ) S u.val) := by ring
      _ = u_inv * algebraMap (MvPolynomial (Fin 3) ℚ) S f := by rw [hfu]
  exact hz_eq ▸ Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hf_mem)

/-- After localizing $\mathbb{Q}[\tau, x, y]$ at `Ideal.cuspOriginIdeal`, $\tau$ fails graded-piece
regularity in degree $1$ on `(cuspDeformationIdeal.map (algebraMap _ S)).GradedPiece 1`. -/
theorem not_isSMulRegular_gradedPiece_cusp_localization (S : Type*) [CommRing S]
    [Algebra (MvPolynomial (Fin 3) ℚ) S] [IsLocalization.AtPrime S cuspOriginIdeal] :
    ¬ IsSMulRegular ((cuspDeformationIdeal.map (algebraMap (MvPolynomial (Fin 3) ℚ) S)).GradedPiece
      1) (algebraMap (MvPolynomial (Fin 3) ℚ) S (MvPolynomial.X 0)) := by
  rw [isSMulRegular_gradedPiece_iff]
  intro hreg
  let φ := algebraMap (MvPolynomial (Fin 3) ℚ) S
  set τ : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 0
  set x : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 1
  set y : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 2
  have hx3_mem : φ (x ^ 3) ∈ (cuspDeformationIdeal.map φ) ^ 1 := by
    rw [pow_one]; exact Ideal.mem_map_of_mem φ X1_cube_mem_cuspDeformationIdeal
  have hτx3_sq : φ τ * φ (x ^ 3) ∈ (cuspDeformationIdeal.map φ) ^ 2 := by
    rw [← map_mul, ← Ideal.map_pow]; exact Ideal.mem_map_of_mem φ (tau_mul_cube_mem_sq τ x y)
  have hx3_sq : φ (x ^ 3) ∈ (cuspDeformationIdeal.map φ) ^ 2 := hreg (φ (x ^ 3)) hx3_mem hτx3_sq
  rw [← Ideal.map_pow, IsLocalization.mem_map_algebraMap_iff cuspOriginIdeal.primeCompl S]
    at hx3_sq
  rcases hx3_sq with ⟨⟨g, u⟩, hgu⟩
  obtain ⟨v, hv⟩ := (IsLocalization.eq_iff_exists cuspOriginIdeal.primeCompl S).mp
    (by simpa [map_mul] using hgu : φ (x ^ 3 * u.val) = φ g.val)
  have hvu_mem : (v.val * u.val) * x ^ 3 ∈ cuspDeformationIdeal ^ 2 := by
    convert (cuspDeformationIdeal ^ 2).mul_mem_left v.val g.property using 1; linear_combination hv
  exact not_mul_X1_cube_mem_cuspDeformationIdeal_sq (v * u).property hvu_mem

/-- After localizing $\mathbb{Q}[\tau, x, y]$ at `Ideal.cuspOriginIdeal`, the extended cusp
deformation ideal $I S$ is not normally flat. -/
theorem not_isNormallyFlat_cusp_localization (S : Type*) [CommRing S]
    [Algebra (MvPolynomial (Fin 3) ℚ) S] [IsLocalization.AtPrime S cuspOriginIdeal] :
    ¬ (cuspDeformationIdeal.map (algebraMap (MvPolynomial (Fin 3) ℚ) S)).IsNormallyFlat :=
  fun h ↦ not_isSMulRegular_gradedPiece_cusp_localization S
    (@IsNormallyFlat.isSMulRegular_gradedPiece _ _ _ h _
      (isSMulRegular_quotient_cusp_localization S) 1)

end CuspDeformationAndWitnesses

end Ideal
