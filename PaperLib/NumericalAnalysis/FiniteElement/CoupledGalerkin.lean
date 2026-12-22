module

public import PaperLib.NumericalAnalysis.FiniteElement.SaddlePoint.PetrovGalerkin
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import TauCeti.Analysis.InnerProductSpace.Variational.Compatibility
public import TauCeti.Analysis.Normed.Operator.Coercive

/-!
# Coupled Block Variational Forms, Gårding Solvability, and Perturbed Strip Duality

Abstract Hilbert-space and algebraic variational theory for antisymmetric coupled block bilinear
forms on `WithLp 2 (V × M)`:

1. `coupledBlockForm` (`((u, φ), (v, ψ)) ↦ aTilde u v - b v φ + b u ψ + c φ ψ`),
   `dualCoupledBlockForm`, diagonal cancellation, Frobenius continuity bounds, split-row
   equivalences, and `coupledSubmodule`.
2. Gårding inequality transfer, Fredholm unique solvability, `IsInvertible`, `SatisfiesInfSupWith`,
   `IsAdjointNondegenerate` (primal and dual), conforming Strang Type I quasi-optimality, and
   Schatz's compact-perturbation discrete inf–sup theorem with automatic adjoint nondegeneracy.
3. Exact algebraic perturbed primal–dual and bidual strip-duality error identities.
4. Active `[Nontrivial]` witnesses on `EuclideanSpace ℝ (Fin 2)` (coercive, indefinite Gårding-
   invertible yet non-coercive, and degenerate non-coercive / non-inf–sup).

## Main declarations

* `ContinuousLinearMap.coupledSubmodule`, `ContinuousLinearMap.coupledBlockForm`,
  `ContinuousLinearMap.coupledBlockForm_self`, `ContinuousLinearMap.dualCoupledBlockForm`,
  `ContinuousLinearMap.forall_coupledBlockForm_eq_iff`,
  `ContinuousLinearMap.norm_coupledBlockForm_le`,
  `ContinuousLinearMap.norm_coupledBlockForm_le_add`.
* `ContinuousLinearMap.SatisfiesInfSupWith.flip_of_isAdjointNondegenerate`,
  `ContinuousLinearMap.coupledBlockForm_garding`,
  `ContinuousLinearMap.existsUnique_coupledBlockForm_of_garding`,
  `ContinuousLinearMap.isInvertible_coupledBlockForm_of_garding`,
  `ContinuousLinearMap.exists_satisfiesInfSupWith_and_isAdjointNondegenerate_coupledBlockForm`,
  `ContinuousLinearMap.dualCoupledBlockForm_satisfiesInfSupWith`,
  `ContinuousLinearMap.dualCoupledBlockForm_isAdjointNondegenerate`,
  `ContinuousLinearMap.existsUnique_dualCoupledBlockForm_of_garding`.
* `ContinuousLinearMap.norm_sub_le_strang_of_infSup`,
  `ContinuousLinearMap.norm_add_norm_sub_le_strang_coupledBlockForm`,
  `ContinuousLinearMap.norm_add_norm_sub_le_infDist_strang_coupledBlockForm`,
  `ContinuousLinearMap.norm_map_le_of_adjoint_approx`,
  `ContinuousLinearMap.norm_sub_le_of_garding_orth`,
  `ContinuousLinearMap.isAdjointNondegenerate_bilinearComp_of_garding_adjoint_approx`,
  `ContinuousLinearMap.satisfiesInfSupWith_bilinearComp_of_garding_adjoint_approx`,
  `ContinuousLinearMap.norm_sub_petrovGalerkinProjector_le_of_garding_adjoint_approx`.
* `ContinuousLinearMap.coupledBlockForm_primal_dual_error_identity`,
  `ContinuousLinearMap.coupledBlockForm_bidual_error_identity`.
* `ContinuousLinearMap.coerciveCoupledBlockWitness`,
  `ContinuousLinearMap.indefiniteCoupledBlockWitness`,
  `ContinuousLinearMap.degenerateCoupledBlockWitness`.
-/

public section

noncomputable section

open Module
open scoped InnerProductSpace

namespace ContinuousLinearMap

/-! ### 1. Antisymmetric Coupled Block Bilinear Forms and Product Submodules -/

section SubmoduleDef

variable {V M : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup M] [Module ℝ M]

/-- Product submodule `V_h × M_h` inside the `L^2` product space `WithLp 2 (V × M)`. -/
def coupledSubmodule (V_h : Submodule ℝ V) (M_h : Submodule ℝ M) :
    Submodule ℝ (WithLp 2 (V × M)) :=
  V_h.comap (WithLp.fstₗ 2 ℝ V M) ⊓ M_h.comap (WithLp.sndₗ 2 ℝ V M)

@[simp, grind =]
theorem mem_coupledSubmodule (V_h : Submodule ℝ V) (M_h : Submodule ℝ M) (x : WithLp 2 (V × M)) :
    x ∈ coupledSubmodule V_h M_h ↔ x.fst ∈ V_h ∧ x.snd ∈ M_h := by rfl

end SubmoduleDef

section BlockForm

variable {V M : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
  [SeminormedAddCommGroup M] [NormedSpace ℝ M]

/-- Antisymmetric coupled block bilinear form `((u, φ), (v, ψ)) ↦ aTilde u v - b v φ + b u ψ +
c φ ψ` on `WithLp 2 (V × M)`. -/
def coupledBlockForm (aTilde : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] M →L[ℝ] ℝ)
    (c : M →L[ℝ] M →L[ℝ] ℝ) : WithLp 2 (V × M) →L[ℝ] WithLp 2 (V × M) →L[ℝ] ℝ :=
  aTilde.bilinearComp (WithLp.fstL 2 ℝ V M) (WithLp.fstL 2 ℝ V M) -
    b.flip.bilinearComp (WithLp.sndL 2 ℝ V M) (WithLp.fstL 2 ℝ V M) +
    b.bilinearComp (WithLp.fstL 2 ℝ V M) (WithLp.sndL 2 ℝ V M) +
    c.bilinearComp (WithLp.sndL 2 ℝ V M) (WithLp.sndL 2 ℝ V M)

/-- Definitional unfolding of `ContinuousLinearMap.coupledBlockForm`. -/
theorem coupledBlockForm_def (aTilde : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] M →L[ℝ] ℝ)
    (c : M →L[ℝ] M →L[ℝ] ℝ) :
    coupledBlockForm aTilde b c =
      aTilde.bilinearComp (WithLp.fstL 2 ℝ V M) (WithLp.fstL 2 ℝ V M) -
        b.flip.bilinearComp (WithLp.sndL 2 ℝ V M) (WithLp.fstL 2 ℝ V M) +
        b.bilinearComp (WithLp.fstL 2 ℝ V M) (WithLp.sndL 2 ℝ V M) +
        c.bilinearComp (WithLp.sndL 2 ℝ V M) (WithLp.sndL 2 ℝ V M) := by rfl

@[simp, grind =]
theorem coupledBlockForm_apply (aTilde : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] M →L[ℝ] ℝ)
    (c : M →L[ℝ] M →L[ℝ] ℝ) (x y : WithLp 2 (V × M)) :
    coupledBlockForm aTilde b c x y =
      aTilde x.fst y.fst - b y.fst x.snd + b x.fst y.snd + c x.snd y.snd := by
  simp [coupledBlockForm_def]

/-- Diagonal cancellation of the antisymmetric off-diagonal `b`-couplings. -/
@[simp high, grind =]
theorem coupledBlockForm_self (aTilde : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] M →L[ℝ] ℝ)
    (c : M →L[ℝ] M →L[ℝ] ℝ) (x : WithLp 2 (V × M)) :
    coupledBlockForm aTilde b c x x = aTilde x.fst x.fst + c x.snd x.snd := by
  rw [coupledBlockForm_apply]; ring

/-- Adjoint (dual) coupled block bilinear form `coupledBlockForm aTilde.flip b c.flip`, sending
`((w, λ), (v, ψ)) ↦ aTilde v w - b v λ + b w ψ + c ψ λ`. -/
def dualCoupledBlockForm (aTilde : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] M →L[ℝ] ℝ)
    (c : M →L[ℝ] M →L[ℝ] ℝ) : WithLp 2 (V × M) →L[ℝ] WithLp 2 (V × M) →L[ℝ] ℝ :=
  coupledBlockForm aTilde.flip b c.flip

/-- Definitional unfolding of `ContinuousLinearMap.dualCoupledBlockForm`. -/
theorem dualCoupledBlockForm_def (aTilde : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] M →L[ℝ] ℝ)
    (c : M →L[ℝ] M →L[ℝ] ℝ) :
    dualCoupledBlockForm aTilde b c = coupledBlockForm aTilde.flip b c.flip := by rfl

@[simp, grind =]
theorem dualCoupledBlockForm_apply (aTilde : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] M →L[ℝ] ℝ)
    (c : M →L[ℝ] M →L[ℝ] ℝ) (x y : WithLp 2 (V × M)) :
    dualCoupledBlockForm aTilde b c x y =
      aTilde y.fst x.fst - b y.fst x.snd + b x.fst y.snd + c y.snd x.snd := by
  simp [dualCoupledBlockForm_def]

@[simp high, grind =]
theorem dualCoupledBlockForm_self (aTilde : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] M →L[ℝ] ℝ)
    (c : M →L[ℝ] M →L[ℝ] ℝ) (x : WithLp 2 (V × M)) :
    dualCoupledBlockForm aTilde b c x x = aTilde x.fst x.fst + c x.snd x.snd := by
  simp [dualCoupledBlockForm_def]

/-- When `aTilde` and `c` are symmetric, `dualCoupledBlockForm` equals `coupledBlockForm`. -/
theorem dualCoupledBlockForm_eq_coupledBlockForm {aTilde : V →L[ℝ] V →L[ℝ] ℝ}
    (b : V →L[ℝ] M →L[ℝ] ℝ) {c : M →L[ℝ] M →L[ℝ] ℝ}
    (ha : ∀ u v : V, aTilde u v = aTilde v u) (hc : ∀ φ ψ : M, c φ ψ = c ψ φ) :
    dualCoupledBlockForm aTilde b c = coupledBlockForm aTilde b c := by
  ext x y; simp [ha, hc]

/-- Equivalence between the coupled block variational equation and the split two-row system. -/
theorem forall_coupledBlockForm_eq_iff (aTilde : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] M →L[ℝ] ℝ)
    (c : M →L[ℝ] M →L[ℝ] ℝ) (ℓ₁ : V →L[ℝ] ℝ) (ℓ₂ : M →L[ℝ] ℝ) (x : WithLp 2 (V × M)) :
    (∀ y : WithLp 2 (V × M), coupledBlockForm aTilde b c x y = ℓ₁ y.fst + ℓ₂ y.snd) ↔
      (∀ v : V, aTilde x.fst v - b v x.snd = ℓ₁ v) ∧
        (∀ ψ : M, b x.fst ψ + c x.snd ψ = ℓ₂ ψ) := by
  refine ⟨fun h ↦ ⟨fun v ↦ by simpa using h (WithLp.toLp 2 (v, (0 : M))),
    fun ψ ↦ by simpa using h (WithLp.toLp 2 ((0 : V), ψ))⟩, fun ⟨h₁, h₂⟩ y ↦ ?_⟩
  rw [coupledBlockForm_apply, ← h₁ y.fst, ← h₂ y.snd]; ring

/-- Equivalence between the adjoint coupled block variational equation and the split dual system. -/
theorem forall_dualCoupledBlockForm_eq_iff (aTilde : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] M →L[ℝ] ℝ)
    (c : M →L[ℝ] M →L[ℝ] ℝ) (ℓ₁ : V →L[ℝ] ℝ) (ℓ₂ : M →L[ℝ] ℝ) (x : WithLp 2 (V × M)) :
    (∀ y : WithLp 2 (V × M), dualCoupledBlockForm aTilde b c x y = ℓ₁ y.fst + ℓ₂ y.snd) ↔
      (∀ v : V, aTilde v x.fst - b v x.snd = ℓ₁ v) ∧
        (∀ ψ : M, b x.fst ψ + c ψ x.snd = ℓ₂ ψ) := by
  simpa [dualCoupledBlockForm_def] using
    forall_coupledBlockForm_eq_iff aTilde.flip b c.flip ℓ₁ ℓ₂ x

private def coupledSubmoduleEquiv (V_h : Submodule ℝ V) (M_h : Submodule ℝ M) :
    WithLp 2 (V_h × M_h) ≃ₗᵢ[ℝ] coupledSubmodule V_h M_h where
  toFun x := ⟨WithLp.toLp 2 (x.fst.val, x.snd.val),
      (mem_coupledSubmodule _ _ _).mpr ⟨x.fst.property, x.snd.property⟩⟩
  invFun y := WithLp.toLp 2 (⟨y.val.fst, y.property.1⟩, ⟨y.val.snd, y.property.2⟩)
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl
  norm_map' x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    change ‖WithLp.toLp 2 ((x.fst : V), (x.snd : M))‖ ^ 2 = ‖x‖ ^ 2
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]; rfl

/-- Completeness of `coupledSubmodule V_h M_h` whenever `V_h` and `M_h` are complete. -/
instance instCompleteSpace_coupledSubmodule (V_h : Submodule ℝ V) (M_h : Submodule ℝ M)
    [CompleteSpace V_h] [CompleteSpace M_h] : CompleteSpace (coupledSubmodule V_h M_h) :=
  (coupledSubmoduleEquiv V_h M_h).toIsometryEquiv.completeSpace_iff.mp inferInstance

private def blockSignFlip : WithLp 2 (V × M) ≃ₗᵢ[ℝ] WithLp 2 (V × M) where
  toFun x := WithLp.toLp 2 (x.fst, -x.snd)
  invFun x := WithLp.toLp 2 (x.fst, -x.snd)
  left_inv _ := WithLp.ofLp_injective 2 (Prod.ext rfl (neg_neg _))
  right_inv _ := WithLp.ofLp_injective 2 (Prod.ext rfl (neg_neg _))
  map_add' _ _ := WithLp.ofLp_injective 2 (Prod.ext rfl (neg_add _ _))
  map_smul' _ _ := WithLp.ofLp_injective 2 (Prod.ext rfl (smul_neg _ _).symm)
  norm_map' x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    change ‖WithLp.toLp 2 (x.fst, -x.snd)‖ ^ 2 = ‖x‖ ^ 2; simp [WithLp.prod_norm_sq_eq_of_L2]

private lemma blockSignFlip_invol (x : WithLp 2 (V × M)) :
    blockSignFlip (blockSignFlip x) = x := blockSignFlip.left_inv x

private lemma dualCoupledBlockForm_apply_eq_coupledBlockForm (aTilde : V →L[ℝ] V →L[ℝ] ℝ)
    (b : V →L[ℝ] M →L[ℝ] ℝ) (c : M →L[ℝ] M →L[ℝ] ℝ) (x y : WithLp 2 (V × M)) :
    dualCoupledBlockForm aTilde b c x y =
      coupledBlockForm aTilde b c (blockSignFlip y) (blockSignFlip x) := by
  change dualCoupledBlockForm aTilde b c x y =
    coupledBlockForm aTilde b c (WithLp.toLp 2 (y.fst, -y.snd)) (WithLp.toLp 2 (x.fst, -x.snd))
  simp [dualCoupledBlockForm_apply]; ring

/-- Pointwise Frobenius continuity bound for `ContinuousLinearMap.coupledBlockForm`. -/
theorem abs_coupledBlockForm_apply_le (aTilde : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] M →L[ℝ] ℝ)
    (c : M →L[ℝ] M →L[ℝ] ℝ) (x y : WithLp 2 (V × M)) :
    |coupledBlockForm aTilde b c x y| ≤
      Real.sqrt (‖aTilde‖ ^ 2 + 2 * ‖b‖ ^ 2 + ‖c‖ ^ 2) * ‖x‖ * ‖y‖ := by
  let M_F : ℝ := Real.sqrt (‖aTilde‖ ^ 2 + 2 * ‖b‖ ^ 2 + ‖c‖ ^ 2)
  let A : ℝ := ‖aTilde‖ * ‖x.fst‖ + ‖b‖ * ‖x.snd‖
  let B : ℝ := ‖b‖ * ‖x.fst‖ + ‖c‖ * ‖x.snd‖
  have htri : |coupledBlockForm aTilde b c x y| ≤ A * ‖y.fst‖ + B * ‖y.snd‖ := by
    rw [coupledBlockForm_apply]
    have h1 : |aTilde x.fst y.fst| ≤ ‖aTilde‖ * ‖x.fst‖ * ‖y.fst‖ := aTilde.le_opNorm₂ x.fst y.fst
    have h2 : |b y.fst x.snd| ≤ ‖b‖ * ‖y.fst‖ * ‖x.snd‖ := b.le_opNorm₂ y.fst x.snd
    have h3 : |b x.fst y.snd| ≤ ‖b‖ * ‖x.fst‖ * ‖y.snd‖ := b.le_opNorm₂ x.fst y.snd
    have h4 : |c x.snd y.snd| ≤ ‖c‖ * ‖x.snd‖ * ‖y.snd‖ := c.le_opNorm₂ x.snd y.snd
    have ht1 := abs_add_le (aTilde x.fst y.fst - b y.fst x.snd + b x.fst y.snd) (c x.snd y.snd)
    have ht2 := abs_add_le (aTilde x.fst y.fst - b y.fst x.snd) (b x.fst y.snd)
    have ht3 := abs_sub (aTilde x.fst y.fst) (b y.fst x.snd)
    dsimp [A, B]; linarith
  have hcs_y : (A * ‖y.fst‖ + B * ‖y.snd‖) ^ 2 ≤ (A ^ 2 + B ^ 2) * ‖y‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2 y]; nlinarith [sq_nonneg (A * ‖y.snd‖ - B * ‖y.fst‖)]
  have hcs_AB : A ^ 2 + B ^ 2 ≤ M_F ^ 2 * ‖x‖ ^ 2 := by
    rw [Real.sq_sqrt (by positivity), WithLp.prod_norm_sq_eq_of_L2 x]; dsimp [A, B]
    nlinarith [sq_nonneg (‖aTilde‖ * ‖x.snd‖ - ‖b‖ * ‖x.fst‖),
      sq_nonneg (‖b‖ * ‖x.snd‖ - ‖c‖ * ‖x.fst‖)]
  exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp <| calc
    |coupledBlockForm aTilde b c x y| ^ 2 ≤ (A * ‖y.fst‖ + B * ‖y.snd‖) ^ 2 :=
      sq_le_sq' (by linarith [abs_nonneg (coupledBlockForm aTilde b c x y)]) htri
    _ ≤ (A ^ 2 + B ^ 2) * ‖y‖ ^ 2 := hcs_y
    _ ≤ (M_F ^ 2 * ‖x‖ ^ 2) * ‖y‖ ^ 2 := mul_le_mul_of_nonneg_right hcs_AB (sq_nonneg _)
    _ = (M_F * ‖x‖ * ‖y‖) ^ 2 := by ring

/-- Frobenius operator-norm bound `‖coupledBlockForm aTilde b c‖ ≤ √(‖aTilde‖² + 2‖b‖² + ‖c‖²)`. -/
theorem norm_coupledBlockForm_le (aTilde : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] M →L[ℝ] ℝ)
    (c : M →L[ℝ] M →L[ℝ] ℝ) :
    ‖coupledBlockForm aTilde b c‖ ≤ Real.sqrt (‖aTilde‖ ^ 2 + 2 * ‖b‖ ^ 2 + ‖c‖ ^ 2) :=
  opNorm_le_bound₂ _ (Real.sqrt_nonneg _) fun x y ↦ abs_coupledBlockForm_apply_le aTilde b c x y

/-- Additive operator-norm bound `‖coupledBlockForm aTilde b c‖ ≤ ‖aTilde‖ + 2‖b‖ + ‖c‖`. -/
theorem norm_coupledBlockForm_le_add (aTilde : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] M →L[ℝ] ℝ)
    (c : M →L[ℝ] M →L[ℝ] ℝ) :
    ‖coupledBlockForm aTilde b c‖ ≤ ‖aTilde‖ + 2 * ‖b‖ + ‖c‖ :=
  (norm_coupledBlockForm_le aTilde b c).trans <|
    (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp <| by
      rw [Real.sq_sqrt (by positivity)]
      nlinarith [norm_nonneg aTilde, norm_nonneg b, norm_nonneg c]

/-- Operator-norm bound `‖dualCoupledBlockForm aTilde b c‖ ≤ √(‖aTilde‖² + 2‖b‖² + ‖c‖²)`. -/
theorem norm_dualCoupledBlockForm_le (aTilde : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] M →L[ℝ] ℝ)
    (c : M →L[ℝ] M →L[ℝ] ℝ) :
    ‖dualCoupledBlockForm aTilde b c‖ ≤ Real.sqrt (‖aTilde‖ ^ 2 + 2 * ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  simpa [dualCoupledBlockForm_def, opNorm_flip] using
    norm_coupledBlockForm_le aTilde.flip b c.flip

end BlockForm

/-! ### 2. Gårding Solvability, Inf–Sup Duality, Strang Crime, and Schatz Discrete Inf–Sup -/

section FlipInfSup

/-- Trial inf–sup stability of `B` implies adjoint nondegeneracy of `B.flip`. -/
theorem SatisfiesInfSupWith.isAdjointNondegenerate_flip {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {B : U →L[ℝ] V →L[ℝ] ℝ} {β : ℝ} (hβ : B.SatisfiesInfSupWith β) :
    B.flip.IsAdjointNondegenerate :=
  isAdjointNondegenerate_iff.mpr fun _ hu ↦ hβ.injective (ext fun v ↦ (hu v).trans (by simp))

/-- On real Hilbert spaces, trial inf–sup stability with constant `β > 0` together with adjoint
nondegeneracy transfers to `B.flip` with the exact same constant `β`. -/
theorem SatisfiesInfSupWith.flip_of_isAdjointNondegenerate {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {B : U →L[ℝ] V →L[ℝ] ℝ} {β : ℝ}
    (hβ : B.SatisfiesInfSupWith β) (hnd : B.IsAdjointNondegenerate) :
    B.flip.SatisfiesInfSupWith β := by
  rw [satisfiesInfSupWith_iff]
  refine ⟨hβ.pos, fun v ↦ ?_⟩
  rcases eq_or_lt_of_le (norm_nonneg v) with hv | hv
  · rw [← hv, mul_zero]; exact norm_nonneg _
  · let u : U := (B.necasBabuskaEquiv hβ hnd).symm (innerSL ℝ v)
    have hu_norm : ‖u‖ ≤ ‖v‖ / β := by
      simpa using B.norm_necasBabuskaEquiv_symm_apply_le hβ hnd (innerSL ℝ v)
    have hvu : B.flip v u = ‖v‖ ^ 2 :=
      (B.apply_necasBabuskaEquiv_symm hβ hnd (innerSL ℝ v) v).trans (real_inner_self_eq_norm_sq v)
    have hbound : ‖v‖ ^ 2 ≤ ‖B.flip v‖ * (‖v‖ / β) := calc
      ‖v‖ ^ 2 = ‖B.flip v u‖ := by rw [hvu, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      _ ≤ ‖B.flip v‖ * ‖u‖ := (B.flip v).le_opNorm u
      _ ≤ ‖B.flip v‖ * (‖v‖ / β) := mul_le_mul_of_nonneg_left hu_norm (norm_nonneg _)
    have hdiv : ‖v‖ ≤ ‖B.flip v‖ / β := le_of_mul_le_mul_right
      (by nlinarith [show ‖B.flip v‖ * (‖v‖ / β) = (‖B.flip v‖ / β) * ‖v‖ by ring]) hv
    rwa [le_div_iff₀ hβ.pos, mul_comm] at hdiv

end FlipInfSup

section GardingCoupled

variable {V M H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup M] [InnerProductSpace ℝ M]
  [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Transfer of a Gårding inequality on `aTilde` and coercivity on `c` to `coupledBlockForm`. -/
theorem coupledBlockForm_garding (aTilde : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] M →L[ℝ] ℝ)
    (c : M →L[ℝ] M →L[ℝ] ℝ) (J : V →L[ℝ] H) {α₀ β γ : ℝ}
    (ha : ∀ v : V, α₀ * ‖v‖ ^ 2 ≤ aTilde v v + β * ‖J v‖ ^ 2)
    (hc : ∀ φ : M, γ * ‖φ‖ ^ 2 ≤ c φ φ) (w : WithLp 2 (V × M)) :
    min α₀ γ * ‖w‖ ^ 2 ≤
      coupledBlockForm aTilde b c w w + β * ‖(J.comp (WithLp.fstL 2 ℝ V M)) w‖ ^ 2 := by
  rw [coupledBlockForm_self, WithLp.prod_norm_sq_eq_of_L2]
  have hf := mul_le_mul_of_nonneg_right (min_le_left α₀ γ) (sq_nonneg ‖w.fst‖)
  have hs := mul_le_mul_of_nonneg_right (min_le_right α₀ γ) (sq_nonneg ‖w.snd‖)
  change min α₀ γ * (‖w.fst‖ ^ 2 + ‖w.snd‖ ^ 2) ≤
    aTilde w.fst w.fst + c w.snd w.snd + β * ‖J w.fst‖ ^ 2
  linarith [ha w.fst, hc w.snd]

/-- The Gårding-shifted coupled block form is coercive on `WithLp 2 (V × M)`. -/
theorem isCoercive_coupledBlockForm_add_garding (aTilde : V →L[ℝ] V →L[ℝ] ℝ)
    (b : V →L[ℝ] M →L[ℝ] ℝ) (c : M →L[ℝ] M →L[ℝ] ℝ) (J : V →L[ℝ] H) {α₀ β γ : ℝ}
    (hα₀ : 0 < α₀) (ha : ∀ v : V, α₀ * ‖v‖ ^ 2 ≤ aTilde v v + β * ‖J v‖ ^ 2)
    (hγ : 0 < γ) (hc : ∀ φ : M, γ * ‖φ‖ ^ 2 ≤ c φ φ) :
    IsCoercive (coupledBlockForm aTilde b c +
      β • ((ContinuousLinearMap.toSesqForm (J.comp (WithLp.fstL 2 ℝ V M))).comp
        (J.comp (WithLp.fstL 2 ℝ V M)) :
          WithLp 2 (V × M) →L[ℝ] WithLp 2 (V × M) →L[ℝ] ℝ)) :=
  ⟨min α₀ γ, lt_min hα₀ hγ, fun w ↦ by
    simpa [mul_assoc, sq, ContinuousLinearMap.toSesqForm_apply_coe, real_inner_self_eq_norm_sq]
      using coupledBlockForm_garding aTilde b c J ha hc w⟩

/-- When both `aTilde` and `c` are coercive, `coupledBlockForm aTilde b c` is coercive. -/
theorem isCoercive_coupledBlockForm (aTilde : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] M →L[ℝ] ℝ)
    (c : M →L[ℝ] M →L[ℝ] ℝ) {α₀ γ : ℝ} (hα₀ : 0 < α₀)
    (ha : ∀ v : V, α₀ * ‖v‖ ^ 2 ≤ aTilde v v) (hγ : 0 < γ) (hc : ∀ φ : M, γ * ‖φ‖ ^ 2 ≤ c φ φ) :
    IsCoercive (coupledBlockForm aTilde b c) :=
  ⟨min α₀ γ, lt_min hα₀ hγ, fun w ↦ by
    simpa [mul_assoc, sq] using coupledBlockForm_garding aTilde b c (0 : V →L[ℝ] ℝ) (β := 0)
      (fun v ↦ by simpa using ha v) hc w⟩

/-- Transfer of adjoint nondegeneracy from `coupledBlockForm` to `dualCoupledBlockForm`. -/
theorem dualCoupledBlockForm_isAdjointNondegenerate {aTilde : V →L[ℝ] V →L[ℝ] ℝ}
    {b : V →L[ℝ] M →L[ℝ] ℝ} {c : M →L[ℝ] M →L[ℝ] ℝ} {β_inf : ℝ}
    (hβ : (coupledBlockForm aTilde b c).SatisfiesInfSupWith β_inf) :
    (dualCoupledBlockForm aTilde b c).IsAdjointNondegenerate :=
  isAdjointNondegenerate_iff.mpr fun y hy ↦ by
    have hzero : blockSignFlip y = 0 :=
      (isAdjointNondegenerate_iff.mp hβ.isAdjointNondegenerate_flip) (blockSignFlip y) fun z ↦ by
        calc (coupledBlockForm aTilde b c).flip z (blockSignFlip y)
            = dualCoupledBlockForm aTilde b c (blockSignFlip z) y := by
                change coupledBlockForm aTilde b c (blockSignFlip y) z = _
                rw [dualCoupledBlockForm_apply_eq_coupledBlockForm, blockSignFlip_invol]
          _ = 0 := hy (blockSignFlip z)
    exact blockSignFlip.injective (hzero.trans (map_zero blockSignFlip).symm)

variable [CompleteSpace V] [CompleteSpace M]

/-- **Fredholm unique solvability of Gårding coupled block systems**. -/
theorem existsUnique_coupledBlockForm_of_garding (aTilde : V →L[ℝ] V →L[ℝ] ℝ)
    (b : V →L[ℝ] M →L[ℝ] ℝ) (c : M →L[ℝ] M →L[ℝ] ℝ) {J : V →L[ℝ] H}
    (hJ : IsCompactOperator J) {α₀ β γ : ℝ} (hα₀ : 0 < α₀)
    (ha : ∀ v : V, α₀ * ‖v‖ ^ 2 ≤ aTilde v v + β * ‖J v‖ ^ 2)
    (hγ : 0 < γ) (hc : ∀ φ : M, γ * ‖φ‖ ^ 2 ≤ c φ φ)
    (hker : ∀ (u : V) (φ : M), (∀ v : V, aTilde u v - b v φ = 0) →
      (∀ ψ : M, b u ψ + c φ ψ = 0) → u = 0 ∧ φ = 0)
    (ℓ : StrongDual ℝ (WithLp 2 (V × M))) :
    ∃! x : WithLp 2 (V × M), ∀ y : WithLp 2 (V × M), coupledBlockForm aTilde b c x y = ℓ y := by
  refine IsCompactOperator.existsUnique_forall_apply_eq_of_garding
    (hJ.comp_clm (WithLp.fstL 2 ℝ V M)) (lt_min hα₀ hγ)
    (coupledBlockForm_garding aTilde b c J ha hc) (fun x hx ↦ ?_) ℓ
  have hsplit := (forall_coupledBlockForm_eq_iff aTilde b c 0 0 x).mp (by simpa using hx)
  obtain ⟨h1, h2⟩ := hker x.fst x.snd (by simpa using hsplit.1) (by simpa using hsplit.2)
  exact WithLp.ofLp_injective 2 (Prod.ext h1 h2)

/-- Invertibility of `coupledBlockForm aTilde b c` under Gårding and trivial-kernel hypotheses. -/
theorem isInvertible_coupledBlockForm_of_garding (aTilde : V →L[ℝ] V →L[ℝ] ℝ)
    (b : V →L[ℝ] M →L[ℝ] ℝ) (c : M →L[ℝ] M →L[ℝ] ℝ) {J : V →L[ℝ] H}
    (hJ : IsCompactOperator J) {α₀ β γ : ℝ} (hα₀ : 0 < α₀)
    (ha : ∀ v : V, α₀ * ‖v‖ ^ 2 ≤ aTilde v v + β * ‖J v‖ ^ 2)
    (hγ : 0 < γ) (hc : ∀ φ : M, γ * ‖φ‖ ^ 2 ≤ c φ φ)
    (hker : ∀ (u : V) (φ : M), (∀ v : V, aTilde u v - b v φ = 0) →
      (∀ ψ : M, b u ψ + c φ ψ = 0) → u = 0 ∧ φ = 0) :
    (coupledBlockForm aTilde b c).IsInvertible := by
  have hex := existsUnique_coupledBlockForm_of_garding aTilde b c hJ hα₀ ha hγ hc hker
  have hbij : Function.Bijective (coupledBlockForm aTilde b c) :=
    ⟨fun _ _ h ↦ (hex _).unique (fun _ ↦ rfl) (fun y ↦ congr($h.symm y)),
      fun ℓ ↦ let ⟨x, hx, _⟩ := hex ℓ; ⟨x, ext hx⟩⟩
  exact ⟨ContinuousLinearEquiv.ofBijective (coupledBlockForm aTilde b c)
    (LinearMap.ker_eq_bot.mpr hbij.injective) (LinearMap.range_eq_top.mpr hbij.surjective), rfl⟩

/-- **Continuous Nečas–Babuška inf–sup stability and adjoint nondegeneracy** for an injective
Gårding-coercive coupled block bilinear form. -/
theorem exists_satisfiesInfSupWith_and_isAdjointNondegenerate_coupledBlockForm
    (aTilde : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] M →L[ℝ] ℝ) (c : M →L[ℝ] M →L[ℝ] ℝ)
    {J : V →L[ℝ] H} (hJ : IsCompactOperator J) {α₀ β γ : ℝ} (hα₀ : 0 < α₀)
    (ha : ∀ v : V, α₀ * ‖v‖ ^ 2 ≤ aTilde v v + β * ‖J v‖ ^ 2)
    (hγ : 0 < γ) (hc : ∀ φ : M, γ * ‖φ‖ ^ 2 ≤ c φ φ)
    (hker : ∀ (u : V) (φ : M), (∀ v : V, aTilde u v - b v φ = 0) →
      (∀ ψ : M, b u ψ + c φ ψ = 0) → u = 0 ∧ φ = 0) :
    (∃ β_inf : ℝ, (coupledBlockForm aTilde b c).SatisfiesInfSupWith β_inf) ∧
      (coupledBlockForm aTilde b c).IsAdjointNondegenerate :=
  isInvertible_iff_infSup_and_isAdjointNondegenerate.mp
    (isInvertible_coupledBlockForm_of_garding aTilde b c hJ hα₀ ha hγ hc hker)

/-- Transfer of inf–sup stability with the same constant `β_inf` from `coupledBlockForm` to
`dualCoupledBlockForm`. -/
theorem dualCoupledBlockForm_satisfiesInfSupWith {aTilde : V →L[ℝ] V →L[ℝ] ℝ}
    {b : V →L[ℝ] M →L[ℝ] ℝ} {c : M →L[ℝ] M →L[ℝ] ℝ} {β_inf : ℝ}
    (hβ : (coupledBlockForm aTilde b c).SatisfiesInfSupWith β_inf)
    (hnd : (coupledBlockForm aTilde b c).IsAdjointNondegenerate) :
    (dualCoupledBlockForm aTilde b c).SatisfiesInfSupWith β_inf := by
  have hflip := hβ.flip_of_isAdjointNondegenerate hnd
  refine satisfiesInfSupWith_iff.mpr ⟨hflip.pos, fun x ↦ ?_⟩
  rw [← blockSignFlip.norm_map x]
  refine (hflip.mul_norm_le (blockSignFlip x)).trans <|
    ((coupledBlockForm aTilde b c).flip (blockSignFlip x)).opNorm_le_bound (norm_nonneg _)
      fun y ↦ ?_
  have heq : (coupledBlockForm aTilde b c).flip (blockSignFlip x) y =
      dualCoupledBlockForm aTilde b c x (blockSignFlip y) := by
    change coupledBlockForm aTilde b c y (blockSignFlip x) = _
    rw [dualCoupledBlockForm_apply_eq_coupledBlockForm, blockSignFlip_invol]
  rw [heq]
  exact ((dualCoupledBlockForm aTilde b c x).le_opNorm _).trans_eq (by rw [blockSignFlip.norm_map])

/-- Unique solvability of the adjoint coupled block system under `SatisfiesInfSupWith` and
`IsAdjointNondegenerate` of the primal form. -/
theorem existsUnique_dualCoupledBlockForm_of_garding {aTilde : V →L[ℝ] V →L[ℝ] ℝ}
    {b : V →L[ℝ] M →L[ℝ] ℝ} {c : M →L[ℝ] M →L[ℝ] ℝ} {β_inf : ℝ}
    (hβ : (coupledBlockForm aTilde b c).SatisfiesInfSupWith β_inf)
    (hnd : (coupledBlockForm aTilde b c).IsAdjointNondegenerate)
    (ℓ₁ : V →L[ℝ] ℝ) (ℓ₂ : M →L[ℝ] ℝ) :
    ∃! (x : WithLp 2 (V × M)),
      (∀ v : V, aTilde v x.fst - b v x.snd = ℓ₁ v) ∧
        (∀ ψ : M, b x.fst ψ + c ψ x.snd = ℓ₂ ψ) := by
  obtain ⟨x, hx, hunique⟩ := (dualCoupledBlockForm aTilde b c).existsUnique_of_satisfiesInfSupWith
    (dualCoupledBlockForm_satisfiesInfSupWith hβ hnd)
    (dualCoupledBlockForm_isAdjointNondegenerate hβ)
    (ℓ₁.comp (WithLp.fstL 2 ℝ V M) + ℓ₂.comp (WithLp.sndL 2 ℝ V M))
  exact ⟨x, (forall_dualCoupledBlockForm_eq_iff aTilde b c ℓ₁ ℓ₂ x).mp hx,
    fun y hy ↦ hunique y ((forall_dualCoupledBlockForm_eq_iff aTilde b c ℓ₁ ℓ₂ y).mpr hy)⟩

end GardingCoupled

section StrangCoupled

private lemma norm_fst_add_norm_snd_le_sqrt_two {V M : Type*} [SeminormedAddCommGroup V]
    [SeminormedAddCommGroup M] (x : WithLp 2 (V × M)) :
    ‖x.fst‖ + ‖x.snd‖ ≤ Real.sqrt 2 * ‖x‖ :=
  (sq_le_sq₀ (by positivity) (by positivity)).mp <| by
    rw [mul_pow, Real.sq_sqrt (by positivity), WithLp.prod_norm_sq_eq_of_L2]
    nlinarith [sq_nonneg (‖x.fst‖ - ‖x.snd‖)]

private lemma norm_le_norm_fst_add_norm_snd {V M : Type*} [SeminormedAddCommGroup V]
    [SeminormedAddCommGroup M] (x : WithLp 2 (V × M)) : ‖x‖ ≤ ‖x.fst‖ + ‖x.snd‖ :=
  (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp <| by
    rw [WithLp.prod_norm_sq_eq_of_L2]; nlinarith [norm_nonneg x.fst, norm_nonneg x.snd]

/-- **Strang Type I error estimate under discrete inf–sup**. -/
theorem norm_sub_le_strang_of_infSup {U V : Type*} [SeminormedAddCommGroup U] [NormedSpace ℝ U]
    [SeminormedAddCommGroup V] [NormedSpace ℝ V] (B : U →L[ℝ] V →L[ℝ] ℝ)
    (U_h : Submodule ℝ U) (V_h : Submodule ℝ V) {β_h M : ℝ} (hM : 0 ≤ M)
    (hbdd : ∀ x : U, ∀ y : V, |B x y| ≤ M * ‖x‖ * ‖y‖)
    (hβh : (B.bilinearComp U_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith β_h)
    (u : U) {u_h : U} (hu_h : u_h ∈ U_h) (ε : StrongDual ℝ V)
    (hgal : ∀ v_h ∈ V_h, B (u - u_h) v_h = ε v_h) {w_h : U} (hw_h : w_h ∈ U_h) :
    ‖u - u_h‖ ≤ (1 + M / β_h) * ‖u - w_h‖ + ‖ε.comp V_h.subtypeL‖ / β_h := by
  let B_h := B.bilinearComp U_h.subtypeL V_h.subtypeL
  let d : U_h := ⟨u_h - w_h, U_h.sub_mem hu_h hw_h⟩
  have hB_h_le : ‖B_h d‖ ≤ M * ‖u - w_h‖ + ‖ε.comp V_h.subtypeL‖ := by
    refine (B_h d).opNorm_le_bound (by positivity) fun v_h ↦ ?_
    have hEq : B_h d v_h = B (u - w_h) v_h.val - ε v_h.val := by
      change B (u_h - w_h) v_h.val = B (u - w_h) v_h.val - ε v_h.val
      rw [show u_h - w_h =
          (u - w_h) - (u - u_h) by abel, map_sub, sub_apply, hgal v_h.val v_h.property]
    rw [hEq, Real.norm_eq_abs]
    have h1 : |B (u - w_h) v_h.val| ≤ M * ‖u - w_h‖ * ‖v_h‖ := by
      simpa only [Submodule.norm_coe] using hbdd (u - w_h) v_h.val
    have h2 : |ε v_h.val| ≤ ‖ε.comp V_h.subtypeL‖ * ‖v_h‖ := (ε.comp V_h.subtypeL).le_opNorm v_h
    linarith [abs_sub (B (u - w_h) v_h.val) (ε v_h.val)]
  have hd_div : ‖u_h - w_h‖ ≤ (M / β_h) * ‖u - w_h‖ + ‖ε.comp V_h.subtypeL‖ / β_h := by
    rw [show (M / β_h) * ‖u - w_h‖ + ‖ε.comp V_h.subtypeL‖ / β_h =
      (M * ‖u - w_h‖ + ‖ε.comp V_h.subtypeL‖) / β_h by ring, le_div_iff₀ hβh.pos, mul_comm]
    exact (hβh.mul_norm_le d).trans hB_h_le
  have htri : ‖u - u_h‖ ≤ ‖u - w_h‖ + ‖u_h - w_h‖ := by
    rw [show u - u_h = (u - w_h) - (u_h - w_h) by abel]; exact norm_sub_le _ _
  linarith

/-- **Coupled Strang Type I quasi-optimality** on `V_h × M_h` under discrete inf–sup stability. -/
theorem norm_add_norm_sub_le_strang_coupledBlockForm {V M : Type*} [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] [SeminormedAddCommGroup M] [NormedSpace ℝ M]
    (aTilde : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] M →L[ℝ] ℝ) (c : M →L[ℝ] M →L[ℝ] ℝ)
    (V_h : Submodule ℝ V) (M_h : Submodule ℝ M) {β_h M_op : ℝ} (hM : 0 ≤ M_op)
    (hbdd : ∀ x y : WithLp 2 (V × M), |coupledBlockForm aTilde b c x y| ≤ M_op * ‖x‖ * ‖y‖)
    (hβh : ((coupledBlockForm aTilde b c).bilinearComp
      (coupledSubmodule V_h M_h).subtypeL (coupledSubmodule V_h M_h).subtypeL).SatisfiesInfSupWith
        β_h)
    (u : V) (φ : M) {u_h : V} {φ_h : M} (hu_h : u_h ∈ V_h) (hφ_h : φ_h ∈ M_h)
    (ε₁ : V →L[ℝ] ℝ) (ε₂ : M →L[ℝ] ℝ)
    (hgal₁ : ∀ v_h ∈ V_h, aTilde (u - u_h) v_h - b v_h (φ - φ_h) = ε₁ v_h)
    (hgal₂ : ∀ ψ_h ∈ M_h, b (u - u_h) ψ_h + c (φ - φ_h) ψ_h = ε₂ ψ_h)
    {v_h : V} {ψ_h : M} (hv_h : v_h ∈ V_h) (hψ_h : ψ_h ∈ M_h) :
    ‖u - u_h‖ + ‖φ - φ_h‖ ≤
      Real.sqrt 2 * (1 + M_op / β_h) * (‖u - v_h‖ + ‖φ - ψ_h‖) +
        (Real.sqrt 2 / β_h) * (‖ε₁.comp V_h.subtypeL‖ + ‖ε₂.comp M_h.subtypeL‖) := by
  let x : WithLp 2 (V × M) := WithLp.toLp 2 (u, φ)
  let x_h : WithLp 2 (V × M) := WithLp.toLp 2 (u_h, φ_h)
  let w_h : WithLp 2 (V × M) := WithLp.toLp 2 (v_h, ψ_h)
  let ε := ε₁.comp (WithLp.fstL 2 ℝ V M) + ε₂.comp (WithLp.sndL 2 ℝ V M)
  have hgal : ∀ y_h ∈ coupledSubmodule V_h M_h,
      coupledBlockForm aTilde b c (x - x_h) y_h = ε y_h := fun y_h hy_h ↦ by
    rw [mem_coupledSubmodule] at hy_h
    change aTilde (u - u_h) y_h.fst - b y_h.fst (φ - φ_h) + b (u - u_h) y_h.snd +
      c (φ - φ_h) y_h.snd = ε₁ y_h.fst + ε₂ y_h.snd
    rw [← hgal₁ y_h.fst hy_h.1, ← hgal₂ y_h.snd hy_h.2]; ring
  have hstrang := norm_sub_le_strang_of_infSup (coupledBlockForm aTilde b c)
    (coupledSubmodule V_h M_h) (coupledSubmodule V_h M_h) hM hbdd hβh x
    ((mem_coupledSubmodule V_h M_h x_h).mpr ⟨hu_h, hφ_h⟩) ε hgal
    ((mem_coupledSubmodule V_h M_h w_h).mpr ⟨hv_h, hψ_h⟩)
  have hε_bound : ‖ε.comp (coupledSubmodule V_h M_h).subtypeL‖ ≤
      ‖ε₁.comp V_h.subtypeL‖ + ‖ε₂.comp M_h.subtypeL‖ := by
    refine (ε.comp (coupledSubmodule V_h M_h).subtypeL).opNorm_le_bound (by positivity) fun y_h ↦ ?_
    have h1 : |ε₁ y_h.val.fst| ≤ ‖ε₁.comp V_h.subtypeL‖ * ‖y_h‖ :=
      ((ε₁.comp V_h.subtypeL).le_opNorm ⟨y_h.val.fst, y_h.property.1⟩).trans
        (mul_le_mul_of_nonneg_left (WithLp.norm_fst_le V y_h.val) (norm_nonneg _))
    have h2 : |ε₂ y_h.val.snd| ≤ ‖ε₂.comp M_h.subtypeL‖ * ‖y_h‖ :=
      ((ε₂.comp M_h.subtypeL).le_opNorm ⟨y_h.val.snd, y_h.property.2⟩).trans
        (mul_le_mul_of_nonneg_left (WithLp.norm_snd_le V y_h.val) (norm_nonneg _))
    change |ε₁ y_h.val.fst + ε₂ y_h.val.snd| ≤
        (‖ε₁.comp V_h.subtypeL‖ + ‖ε₂.comp M_h.subtypeL‖) * ‖y_h‖
    exact (abs_add_le _ _).trans (by linarith)
  have hβ_pos := hβh.pos
  have hrhs_w : ‖x - w_h‖ ≤ ‖u - v_h‖ + ‖φ - ψ_h‖ := norm_le_norm_fst_add_norm_snd (x - w_h)
  have hscale : Real.sqrt 2 * ‖x - x_h‖ ≤
      Real.sqrt 2 * ((1 + M_op / β_h) * (‖u - v_h‖ + ‖φ - ψ_h‖) +
        (‖ε₁.comp V_h.subtypeL‖ + ‖ε₂.comp M_h.subtypeL‖) / β_h) :=
    mul_le_mul_of_nonneg_left (by
      linarith [mul_le_mul_of_nonneg_left hrhs_w (by positivity : 0 ≤ 1 + M_op / β_h),
        div_le_div_of_nonneg_right hε_bound hβ_pos.le]) (Real.sqrt_nonneg _)
  exact (norm_fst_add_norm_snd_le_sqrt_two (x - x_h)).trans (hscale.trans_eq (by ring))

/-- Best-approximation `Metric.infDist` version of coupled Strang Type I quasi-optimality. -/
theorem norm_add_norm_sub_le_infDist_strang_coupledBlockForm {V M : Type*}
    [SeminormedAddCommGroup V] [NormedSpace ℝ V] [SeminormedAddCommGroup M] [NormedSpace ℝ M]
    (aTilde : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] M →L[ℝ] ℝ) (c : M →L[ℝ] M →L[ℝ] ℝ)
    (V_h : Submodule ℝ V) (M_h : Submodule ℝ M) {β_h M_op : ℝ} (hM : 0 ≤ M_op)
    (hbdd : ∀ x y : WithLp 2 (V × M), |coupledBlockForm aTilde b c x y| ≤ M_op * ‖x‖ * ‖y‖)
    (hβh : ((coupledBlockForm aTilde b c).bilinearComp
      (coupledSubmodule V_h M_h).subtypeL (coupledSubmodule V_h M_h).subtypeL).SatisfiesInfSupWith
        β_h)
    (u : V) (φ : M) {u_h : V} {φ_h : M} (hu_h : u_h ∈ V_h) (hφ_h : φ_h ∈ M_h)
    (ε₁ : V →L[ℝ] ℝ) (ε₂ : M →L[ℝ] ℝ)
    (hgal₁ : ∀ v_h ∈ V_h, aTilde (u - u_h) v_h - b v_h (φ - φ_h) = ε₁ v_h)
    (hgal₂ : ∀ ψ_h ∈ M_h, b (u - u_h) ψ_h + c (φ - φ_h) ψ_h = ε₂ ψ_h) :
    ‖u - u_h‖ + ‖φ - φ_h‖ ≤
      Real.sqrt 2 * (1 + M_op / β_h) *
          (Metric.infDist u (V_h : Set V) + Metric.infDist φ (M_h : Set M)) +
        (Real.sqrt 2 / β_h) * (‖ε₁.comp V_h.subtypeL‖ + ‖ε₂.comp M_h.subtypeL‖) := by
  have hβ_pos := hβh.pos
  let C : ℝ := Real.sqrt 2 * (1 + M_op / β_h)
  let D : ℝ := (Real.sqrt 2 / β_h) * (‖ε₁.comp V_h.subtypeL‖ + ‖ε₂.comp M_h.subtypeL‖)
  have hC : 0 < C := mul_pos (Real.sqrt_pos.mpr zero_lt_two) (by positivity)
  have hstep₁ : ∀ v_h ∈ V_h, ‖u - u_h‖ + ‖φ - φ_h‖ - D - C * ‖u - v_h‖ ≤
      C * Metric.infDist φ (M_h : Set M) := fun v_h hv_h ↦ by
    rw [← div_le_iff₀' hC, Metric.le_infDist ⟨0, M_h.zero_mem⟩]
    intro ψ_h hψ_h; rw [div_le_iff₀' hC, dist_eq_norm]
    linarith [norm_add_norm_sub_le_strang_coupledBlockForm aTilde b c V_h M_h hM hbdd hβh
      u φ hu_h hφ_h ε₁ ε₂ hgal₁ hgal₂ hv_h hψ_h]
  have hstep₂ : ‖u - u_h‖ + ‖φ - φ_h‖ - D - C * Metric.infDist φ (M_h : Set M) ≤
      C * Metric.infDist u (V_h : Set V) := by
    rw [← div_le_iff₀' hC, Metric.le_infDist ⟨0, V_h.zero_mem⟩]
    intro v_h hv_h; rw [div_le_iff₀' hC, dist_eq_norm]; linarith [hstep₁ v_h hv_h]
  linarith

end StrangCoupled

section SchatzInfSup

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Aubin–Nitsche perturbation estimate with discrete residual**. -/
theorem norm_map_le_of_adjoint_approx (B : E →L[ℝ] E →L[ℝ] ℝ) (J : E →L[ℝ] H)
    (W_h : Submodule ℝ E) [CompleteSpace W_h] {σ_h C_adj : ℝ} (hσ : 0 ≤ σ_h) (hC : 0 ≤ C_adj)
    (hadj : ∀ g : H, ∃ ψ_g : E, (∀ v : E, B v ψ_g = ⟪g, J v⟫_ℝ) ∧
      ‖ψ_g‖ ≤ C_adj * ‖g‖ ∧ Metric.infDist ψ_g (W_h : Set E) ≤ σ_h * ‖g‖) (w : E) :
    ‖J w‖ ≤ ‖B‖ * σ_h * ‖w‖ +
      C_adj * ‖B.bilinearComp (ContinuousLinearMap.id ℝ E) W_h.subtypeL w‖ := by
  let g : H := J w
  rcases eq_or_lt_of_le (norm_nonneg g) with hg | hg
  · rw [← hg]; positivity
  · obtain ⟨ψ_g, hψ, hψ_norm, hψ_dist⟩ := hadj g
    let w_star : W_h := ⟨W_h.starProjection ψ_g, W_h.starProjection_apply_mem ψ_g⟩
    have hdist : ‖ψ_g - w_star.val‖ ≤ σ_h * ‖g‖ := by
      rw [← dist_eq_norm, W_h.dist_starProjection_eq_infDist]; exact hψ_dist
    have h1 : |B w (ψ_g - w_star.val)| ≤ ‖B‖ * σ_h * ‖w‖ * ‖g‖ :=
      (B.le_opNorm₂ w _).trans
        ((mul_le_mul_of_nonneg_left hdist (by positivity)).trans_eq (by ring))
    have h2 : |B w w_star.val| ≤
        C_adj * ‖B.bilinearComp (ContinuousLinearMap.id ℝ E) W_h.subtypeL w‖ * ‖g‖ :=
      ((B.bilinearComp (ContinuousLinearMap.id ℝ E) W_h.subtypeL w).le_opNorm w_star).trans
        ((mul_le_mul_of_nonneg_left ((W_h.norm_starProjection_apply_le ψ_g).trans hψ_norm)
          (norm_nonneg _)).trans_eq (by ring))
    have hpair : ‖g‖ * ‖g‖ = B w (ψ_g - w_star.val) + B w w_star.val := by
      rw [← real_inner_self_eq_norm_mul_norm, ← hψ w, map_sub, sub_add_cancel]
    refine le_of_mul_le_mul_right ?_ hg
    calc ‖g‖ * ‖g‖ ≤ |B w (ψ_g - w_star.val)| + |B w w_star.val| := by
          rw [hpair]; exact add_le_add (le_abs_self _) (le_abs_self _)
      _ ≤ (‖B‖ * σ_h * ‖w‖ +
            C_adj * ‖B.bilinearComp (ContinuousLinearMap.id ℝ E) W_h.subtypeL w‖) * ‖g‖ := by
          linarith

/-- **Schatz error bound from Galerkin orthogonality**. -/
theorem norm_sub_le_of_garding_orth (B : E →L[ℝ] E →L[ℝ] ℝ) (J : E →L[ℝ] H)
    (W_h : Submodule ℝ E) {α β δ : ℝ} (hG : ∀ w : E, α * ‖w‖ ^ 2 ≤ B w w + β * ‖J w‖ ^ 2)
    (hδ : ∀ e : E, (∀ z ∈ W_h, B e z = 0) → ‖J e‖ ≤ δ * ‖e‖)
    (hsmall : max β 0 * δ ^ 2 < α) (u : E) {u_h : E} (hu_h : u_h ∈ W_h)
    (hgal : ∀ z ∈ W_h, B (u - u_h) z = 0) {w_h : E} (hw_h : w_h ∈ W_h) :
    ‖u - u_h‖ ≤ (‖B‖ / (α - max β 0 * δ ^ 2)) * ‖u - w_h‖ := by
  let e : E := u - u_h
  have hA : 0 < α - max β 0 * δ ^ 2 := sub_pos.mpr hsmall
  rcases eq_or_lt_of_le (norm_nonneg e) with he | he
  · rw [show u - u_h = e from rfl, ← he]; positivity
  · have hβ_le : β * ‖J e‖ ^ 2 ≤ max β 0 * (δ * ‖e‖) ^ 2 :=
      (mul_le_mul_of_nonneg_right (le_max_left β 0) (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_left
          ((sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans (hδ e hgal))).mpr (hδ e hgal))
          (le_max_right β 0))
    have hBe : B e e = B e (u - w_h) := by
      nth_rw 2 [show e = (u - w_h) - (u_h - w_h) by simp [e]]
      rw [map_sub, hgal (u_h - w_h) (W_h.sub_mem hu_h hw_h), sub_zero]
    have hB_le : B e (u - w_h) ≤ ‖B‖ * ‖e‖ * ‖u - w_h‖ :=
      (le_abs_self _).trans (B.le_opNorm₂ e (u - w_h))
    rw [div_mul_eq_mul_div, le_div_iff₀ hA, mul_comm]
    refine le_of_mul_le_mul_right ?_ he; nlinarith [hG e, hBe, hB_le]

/-- **Automatic discrete adjoint nondegeneracy on Gårding subspaces** via Fredholm index `0`. -/
theorem isAdjointNondegenerate_bilinearComp_of_garding_adjoint_approx
    (B : E →L[ℝ] E →L[ℝ] ℝ) {J : E →L[ℝ] H} (hJ : IsCompactOperator J)
    (W_h : Submodule ℝ E) [CompleteSpace W_h] {α β β_h : ℝ} (hα : 0 < α)
    (hG : ∀ w : E, α * ‖w‖ ^ 2 ≤ B w w + β * ‖J w‖ ^ 2)
    (hβh : (B.bilinearComp W_h.subtypeL W_h.subtypeL).SatisfiesInfSupWith β_h) :
    (B.bilinearComp W_h.subtypeL W_h.subtypeL).IsAdjointNondegenerate := by
  let B_h := B.bilinearComp W_h.subtypeL W_h.subtypeL
  let J_h : W_h →L[ℝ] H := J.comp W_h.subtypeL
  have hJ_h : IsCompactOperator J_h := hJ.comp_clm W_h.subtypeL
  have hG_h : ∀ w : W_h, α * ‖w‖ ^ 2 ≤ B_h w w + β * ‖J_h w‖ ^ 2 := fun w ↦ by
    simpa [B_h, J_h] using hG w.val
  have hfin_adj : FiniteDimensional ℝ B_h.flip.ker :=
    IsCompactOperator.finiteDimensional_ker_of_garding hJ_h hα fun w ↦ by simpa using hG_h w
  have hrank : Module.finrank ℝ B_h.flip.ker = Module.finrank ℝ B_h.ker :=
    IsCompactOperator.finrank_ker_flip_eq_finrank_ker_of_garding hJ_h hα hG_h
  rw [hβh.ker_eq_bot, finrank_bot] at hrank
  exact isAdjointNondegenerate_iff_ker_flip_eq_bot.mpr (Submodule.finrank_eq_zero.mp hrank)

variable [CompleteSpace E]

/-- **Schatz Discrete Inf–Sup Theorem**: uniform discrete inf–sup on `W_h` under Gårding's
inequality, continuous inf–sup + adjoint nondegeneracy, and sufficiently fine adjoint
approximation `max β 0 * (‖B‖ * σ_h) ^ 2 < α`. -/
theorem satisfiesInfSupWith_bilinearComp_of_garding_adjoint_approx (B : E →L[ℝ] E →L[ℝ] ℝ)
    (J : E →L[ℝ] H) (W_h : Submodule ℝ E) [CompleteSpace W_h] {α β β_inf σ_h : ℝ}
    (hG : ∀ w : E, α * ‖w‖ ^ 2 ≤ B w w + β * ‖J w‖ ^ 2)
    (hB_inf : B.SatisfiesInfSupWith β_inf) (hB_nd : B.IsAdjointNondegenerate) (hσ : 0 ≤ σ_h)
    (hadj : ∀ g : H, ∃ ψ_g : E, (∀ v : E, B v ψ_g = ⟪g, J v⟫_ℝ) ∧
      Metric.infDist ψ_g (W_h : Set E) ≤ σ_h * ‖g‖)
    (hsmall : max β 0 * (‖B‖ * σ_h) ^ 2 < α) :
    let β_pos : ℝ := max β 0
    let C₀ : ℝ := ‖J‖ / β_inf
    let A : ℝ := α - β_pos * (‖B‖ * σ_h) ^ 2
    let K₁ : ℝ := 1 + 2 * β_pos * (‖B‖ * σ_h) * C₀
    let K₂ : ℝ := β_pos * C₀ ^ 2
    (B.bilinearComp W_h.subtypeL W_h.subtypeL).SatisfiesInfSupWith
      (min (1 : ℝ) (A / (K₁ + K₂))) := by
  intro β_pos C₀ A K₁ K₂
  have hflip := hB_inf.flip_of_isAdjointNondegenerate hB_nd
  have hC₀ : 0 ≤ C₀ := div_nonneg (norm_nonneg J) hB_inf.pos.le
  have hA : 0 < A := sub_pos.mpr hsmall
  have hβ_pos_nn : 0 ≤ β_pos := le_max_right β 0
  have hK₁ : 1 ≤ K₁ := le_add_of_nonneg_right (by positivity)
  have hK₂ : 0 ≤ K₂ := mul_nonneg hβ_pos_nn (sq_nonneg _)
  let β_h : ℝ := min (1 : ℝ) (A / (K₁ + K₂))
  have hβ_h_pos : 0 < β_h := lt_min zero_lt_one (div_pos hA (by linarith))
  have hadj_bound : ∀ g : H, ∃ ψ_g : E, (∀ v : E, B v ψ_g = ⟪g, J v⟫_ℝ) ∧
      ‖ψ_g‖ ≤ C₀ * ‖g‖ ∧ Metric.infDist ψ_g (W_h : Set E) ≤ σ_h * ‖g‖ := fun g ↦ by
    obtain ⟨ψ_g, hψ, hdist⟩ := hadj g
    have hdual_le : ‖B.flip ψ_g‖ ≤ ‖J‖ * ‖g‖ :=
      (B.flip ψ_g).opNorm_le_bound (by positivity) fun v ↦ by
        rw [ContinuousLinearMap.flip_apply, hψ v, Real.norm_eq_abs]
        exact (abs_real_inner_le_norm g (J v)).trans
          ((mul_le_mul_of_nonneg_left (J.le_opNorm v) (norm_nonneg g)).trans_eq (by ring))
    have hψ_le : ‖ψ_g‖ ≤ C₀ * ‖g‖ := by
      rw [show C₀ * ‖g‖ = (‖J‖ * ‖g‖) / β_inf by ring, le_div_iff₀ hB_inf.pos, mul_comm]
      exact (hflip.mul_norm_le ψ_g).trans hdual_le
    exact ⟨ψ_g, hψ, hψ_le, hdist⟩
  let B_h := B.bilinearComp W_h.subtypeL W_h.subtypeL
  refine satisfiesInfSupWith_iff.mpr ⟨hβ_h_pos, fun w ↦ ?_⟩
  by_contra hlt; rw [not_le] at hlt
  have hw_pos : 0 < ‖w‖ := by
    by_contra hwn
    have hw0 : ‖w‖ = 0 := le_antisymm (not_lt.mp hwn) (norm_nonneg w)
    rw [hw0, mul_zero] at hlt; exact (not_le_of_gt hlt) (norm_nonneg _)
  have hB_le : B w.val w.val ≤ ‖B_h w‖ * ‖w‖ := (Real.le_norm_self _).trans ((B_h w).le_opNorm w)
  have hnorm_sub_le : ‖B.bilinearComp (ContinuousLinearMap.id ℝ E) W_h.subtypeL w.val‖ ≤ ‖B_h w‖ :=
    (B.bilinearComp (ContinuousLinearMap.id ℝ E) W_h.subtypeL w.val).opNorm_le_bound
      (norm_nonneg _) fun z ↦ (B_h w).le_opNorm z
  have hJ_le : ‖J w.val‖ ≤ ‖B‖ * σ_h * ‖w‖ + C₀ * ‖B_h w‖ := by
    have hbase := norm_map_le_of_adjoint_approx B J W_h hσ hC₀ hadj_bound w.val
    rw [Submodule.norm_coe] at hbase; linarith [mul_le_mul_of_nonneg_left hnorm_sub_le hC₀]
  have hβ_le : β * ‖J w.val‖ ^ 2 ≤ β_pos * (‖B‖ * σ_h * ‖w‖ + C₀ * ‖B_h w‖) ^ 2 :=
    (mul_le_mul_of_nonneg_right (le_max_left β 0) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left
        ((sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hJ_le)).mpr hJ_le) hβ_pos_nn)
  have hA_bound : A * ‖w‖ ^ 2 ≤ K₁ * ‖w‖ * ‖B_h w‖ + K₂ * ‖B_h w‖ ^ 2 := by
    have hg : α * ‖w‖ ^ 2 ≤ B w.val w.val + β * ‖J w.val‖ ^ 2 := by
      simpa only [Submodule.norm_coe] using hG w.val
    have hexp : β_pos * (‖B‖ * σ_h * ‖w‖ + C₀ * ‖B_h w‖) ^ 2 =
        β_pos * (‖B‖ * σ_h) ^ 2 * ‖w‖ ^ 2 +
          2 * β_pos * (‖B‖ * σ_h) * C₀ * ‖w‖ * ‖B_h w‖ + K₂ * ‖B_h w‖ ^ 2 := by
      dsimp [K₂]; ring
    have h1 : A * ‖w‖ ^ 2 = α * ‖w‖ ^ 2 - β_pos * (‖B‖ * σ_h) ^ 2 * ‖w‖ ^ 2 := by dsimp [A]; ring
    have h2 : K₁ * ‖w‖ * ‖B_h w‖ =
        ‖B_h w‖ * ‖w‖ + 2 * β_pos * (‖B‖ * σ_h) * C₀ * ‖w‖ * ‖B_h w‖ := by dsimp [K₁]; ring
    linarith
  have hK_ineq : K₁ * β_h + K₂ * β_h ^ 2 ≤ A := by
    have hβ_sq : β_h ^ 2 ≤ β_h := by nlinarith [min_le_left (1 : ℝ) (A / (K₁ + K₂)), hβ_h_pos]
    calc K₁ * β_h + K₂ * β_h ^ 2 ≤ (K₁ + K₂) * β_h := by
          linarith [mul_le_mul_of_nonneg_left hβ_sq hK₂]
      _ ≤ (K₁ + K₂) * (A / (K₁ + K₂)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
      _ = A := mul_div_cancel₀ A (by linarith)
  have h1 : K₁ * ‖w‖ * ‖B_h w‖ < K₁ * β_h * ‖w‖ ^ 2 := by
    have hpos : 0 < K₁ * ‖w‖ := mul_pos (by linarith) hw_pos
    have := mul_lt_mul_of_pos_left hlt hpos
    linarith [show K₁ * ‖w‖ * (β_h * ‖w‖) = K₁ * β_h * ‖w‖ ^ 2 by ring]
  have h2 : K₂ * ‖B_h w‖ ^ 2 ≤ K₂ * β_h ^ 2 * ‖w‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg hβ_h_pos.le (norm_nonneg _))).mpr hlt.le) hK₂).trans_eq (by ring)
  exact lt_irrefl (A * ‖w‖ ^ 2) <| hA_bound.trans_lt
    ((by linarith : K₁ * ‖w‖ * ‖B_h w‖ + K₂ * ‖B_h w‖ ^ 2 <
      (K₁ * β_h + K₂ * β_h ^ 2) * ‖w‖ ^ 2).trans_le
        (mul_le_mul_of_nonneg_right hK_ineq (sq_nonneg _)))

/-- **Schatz Petrov–Galerkin quasi-optimality** for conforming discretizations of Gårding-coercive
forms under sufficiently fine adjoint approximation. -/
theorem norm_sub_petrovGalerkinProjector_le_of_garding_adjoint_approx
    (B : E →L[ℝ] E →L[ℝ] ℝ) {J : E →L[ℝ] H} (hJ : IsCompactOperator J)
    (W_h : Submodule ℝ E) [CompleteSpace W_h] {α β β_inf σ_h : ℝ} (hα : 0 < α)
    (hG : ∀ w : E, α * ‖w‖ ^ 2 ≤ B w w + β * ‖J w‖ ^ 2)
    (hB_inf : B.SatisfiesInfSupWith β_inf) (hB_nd : B.IsAdjointNondegenerate) (hσ : 0 ≤ σ_h)
    (hadj : ∀ g : H, ∃ ψ_g : E, (∀ v : E, B v ψ_g = ⟪g, J v⟫_ℝ) ∧
      Metric.infDist ψ_g (W_h : Set E) ≤ σ_h * ‖g‖)
    (hsmall : max β 0 * (‖B‖ * σ_h) ^ 2 < α) :
    let β_pos : ℝ := max β 0
    let C₀ : ℝ := ‖J‖ / β_inf
    let β_h : ℝ := min (1 : ℝ) ((α - β_pos * (‖B‖ * σ_h) ^ 2) /
      (1 + 2 * β_pos * (‖B‖ * σ_h) * C₀ + β_pos * C₀ ^ 2))
    ∃ (hβh : (B.bilinearComp W_h.subtypeL W_h.subtypeL).SatisfiesInfSupWith β_h)
      (hnd_h : (B.bilinearComp W_h.subtypeL W_h.subtypeL).IsAdjointNondegenerate),
      ∀ u : E, ‖u - B.petrovGalerkinProjector W_h W_h hβh hnd_h u‖ ≤
        (1 + ‖B‖ / β_h) * Metric.infDist u (W_h : Set E) := by
  have hβh := satisfiesInfSupWith_bilinearComp_of_garding_adjoint_approx B J W_h hG hB_inf hB_nd
    hσ hadj hsmall
  have hnd_h := isAdjointNondegenerate_bilinearComp_of_garding_adjoint_approx B hJ W_h hα hG hβh
  exact ⟨hβh, hnd_h, fun u ↦ B.norm_sub_petrovGalerkinProjector_le_infDist W_h W_h hβh hnd_h u⟩

end SchatzInfSup

/-! ### 3. Perturbed Primal–Dual and Bidual Strip-Duality Identities -/

section StripDuality

variable {V M : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [AddCommGroup M] [Module ℝ M] [TopologicalSpace M]

/-- **Perturbed coupled primal–dual error identity** (no symmetry assumed). -/
theorem coupledBlockForm_primal_dual_error_identity
    (aTilde : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] M →L[ℝ] ℝ) (c : M →L[ℝ] M →L[ℝ] ℝ)
    (V_h : Submodule ℝ V) (M_h : Submodule ℝ M) (ε₁ F_u : V → ℝ) (ε₂ : M → ℝ)
    {u u_h w w_h I_u : V} {φ φ_h lam lam_h I_φ : M}
    (hu_h : u_h ∈ V_h) (hφ_h : φ_h ∈ M_h) (hw_h : w_h ∈ V_h) (hlam_h : lam_h ∈ M_h)
    (hI_u : I_u ∈ V_h) (hI_φ : I_φ ∈ M_h)
    (hp_orth₁ : ∀ v_h ∈ V_h, aTilde (u - u_h) v_h - b v_h (φ - φ_h) = ε₁ v_h)
    (hp_orth₂ : ∀ ψ_h ∈ M_h, b (u - u_h) ψ_h + c (φ - φ_h) ψ_h = ε₂ ψ_h)
    (hdual₁ : ∀ v : V, aTilde v w - b v lam = F_u v)
    (hdual₂ : ∀ ψ : M, b w ψ + c ψ lam = 0)
    (hdorth₁ : ∀ v_h ∈ V_h, aTilde v_h (w - w_h) - b v_h (lam - lam_h) = 0)
    (hdorth₂ : ∀ ψ_h ∈ M_h, b (w - w_h) ψ_h + c ψ_h (lam - lam_h) = 0) :
    F_u (u - u_h) =
      aTilde (u - I_u) (w - w_h) - b (u - I_u) (lam - lam_h) -
        b (w - w_h) (φ - I_φ) - c (φ - I_φ) (lam - lam_h) + ε₁ w_h - ε₂ lam_h := by
  have h1 := hdual₁ (u - u_h); have h2 := hdorth₁ (I_u - u_h) (V_h.sub_mem hI_u hu_h)
  have h3 := hp_orth₁ w_h hw_h; have h4 := hp_orth₂ lam_h hlam_h
  have h5 := hdual₂ (φ - I_φ); have h6 := hdual₂ (I_φ - φ_h)
  have h7 := hdorth₂ (I_φ - φ_h) (M_h.sub_mem hI_φ hφ_h)
  simp only [map_sub, sub_apply] at h1 h2 h3 h4 h5 h6 h7 ⊢; linarith

/-- **Bidual energy-error identity** (no symmetry assumed). -/
theorem coupledBlockForm_bidual_error_identity
    (aTilde : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] M →L[ℝ] ℝ) (c : M →L[ℝ] M →L[ℝ] ℝ)
    (V_h : Submodule ℝ V) (M_h : Submodule ℝ M) (F_z : V → ℝ)
    {w w_h z I_z : V} {lam lam_h ψ I_ψ : M}
    (hI_z : I_z ∈ V_h) (hI_ψ : I_ψ ∈ M_h)
    (hdorth₁ : ∀ v_h ∈ V_h, aTilde v_h (w - w_h) - b v_h (lam - lam_h) = 0)
    (hdorth₂ : ∀ ψ_h ∈ M_h, b (w - w_h) ψ_h + c ψ_h (lam - lam_h) = 0)
    (hbidual₁ : ∀ v : V, aTilde z v - b v ψ = F_z v)
    (hbidual₂ : ∀ μ : M, b z μ + c ψ μ = 0) :
    F_z (w - w_h) =
      aTilde (z - I_z) (w - w_h) + b (I_z - z) (lam - lam_h) -
        b (w - w_h) (ψ - I_ψ) + c (I_ψ - ψ) (lam - lam_h) := by
  have h1 := hbidual₁ (w - w_h); have h2 := hdorth₁ I_z hI_z
  have h3 := hdorth₂ I_ψ hI_ψ; have h4 := hbidual₂ (lam - lam_h)
  simp only [map_sub, sub_apply] at h1 h2 h3 h4 ⊢; linarith

end StripDuality

/-! ### 4. Active `[Nontrivial]` Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private lemma euclidean_fin2_basis_zero_ne_zero :
    (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun h0 ↦ by
  have h := congrFun (congrArg WithLp.ofLp h0) (0 : Fin 2); simp at h

/-- Positive coercive coupled block witness on `EuclideanSpace ℝ (Fin 2)` with nonzero antisymmetric
coupling `(x, y) ↦ x 0 * y 1`. -/
def coerciveCoupledBlockWitness :
    WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →L[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ :=
  coupledBlockForm (innerSL ℝ)
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)))
    (innerSL ℝ)

/-- `coerciveCoupledBlockWitness` is coercive, invertible, inf–sup stable, and
adjoint-nondegenerate. -/
theorem coerciveCoupledBlockWitness_properties :
    IsCoercive coerciveCoupledBlockWitness ∧ coerciveCoupledBlockWitness.IsInvertible ∧
      coerciveCoupledBlockWitness.SatisfiesInfSupWith 1 ∧
      coerciveCoupledBlockWitness.IsAdjointNondegenerate := by
  have hcoer : IsCoercive coerciveCoupledBlockWitness :=
    isCoercive_coupledBlockForm (innerSL ℝ) _ (innerSL ℝ) zero_lt_one
      (fun v ↦ by rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, one_mul]) zero_lt_one
      (fun φ ↦ by rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, one_mul])
  have hbij : Function.Bijective coerciveCoupledBlockWitness :=
    ⟨fun x₁ x₂ h ↦ sub_eq_zero.mp <| by
        by_contra hne
        have hsub : coerciveCoupledBlockWitness (x₁ - x₂) = 0 := by rw [map_sub, h, sub_self]
        exact ne_of_gt (hcoer.apply_self_pos hne) (by rw [hsub, zero_apply]),
      fun ℓ ↦ ⟨hcoer.solutionOfFunctional ℓ, ext fun y ↦ hcoer.apply_solutionOfFunctional_eq ℓ y⟩⟩
  have hinv : coerciveCoupledBlockWitness.IsInvertible :=
    ⟨ContinuousLinearEquiv.ofBijective coerciveCoupledBlockWitness
      (LinearMap.ker_eq_bot.mpr hbij.injective) (LinearMap.range_eq_top.mpr hbij.surjective), rfl⟩
  have hinf : coerciveCoupledBlockWitness.SatisfiesInfSupWith 1 :=
    satisfiesInfSupWith_iff.mpr ⟨zero_lt_one, fun x ↦ by
      rw [one_mul]
      rcases eq_or_lt_of_le (norm_nonneg x) with hx | hx
      · rw [← hx]; exact norm_nonneg _
      · have hself : coerciveCoupledBlockWitness x x = ‖x‖ ^ 2 := by
          rw [coerciveCoupledBlockWitness, coupledBlockForm_self, innerSL_apply_apply,
            innerSL_apply_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
            WithLp.prod_norm_sq_eq_of_L2]
        refine le_of_mul_le_mul_right ?_ hx
        calc ‖x‖ * ‖x‖ = coerciveCoupledBlockWitness x x := by rw [hself, sq]
          _ ≤ ‖coerciveCoupledBlockWitness x x‖ := Real.le_norm_self _
          _ ≤ ‖coerciveCoupledBlockWitness x‖ * ‖x‖ := (coerciveCoupledBlockWitness x).le_opNorm x⟩
  exact ⟨hcoer, hinv, hinf, (isInvertible_iff_infSup_and_isAdjointNondegenerate.mp hinv).2⟩

/-- Indefinite Gårding-coercive coupled block witness on `EuclideanSpace ℝ (Fin 2)` with
`aTilde = -⟪·, ·⟫`, `b = 2 ⟪·, ·⟫`, and `c = ⟪·, ·⟫`. -/
def indefiniteCoupledBlockWitness :
    WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →L[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ :=
  coupledBlockForm (-(innerSL ℝ)) ((2 : ℝ) • innerSL ℝ) (innerSL ℝ)

/-- Active witness proving `indefiniteCoupledBlockWitness` fails coercivity while satisfying
Gårding Fredholm invertibility, inf–sup stability, and adjoint nondegeneracy. -/
theorem indefiniteCoupledBlockWitness_properties :
    ¬ IsCoercive indefiniteCoupledBlockWitness ∧
      indefiniteCoupledBlockWitness.IsInvertible ∧
      (∃ β : ℝ, indefiniteCoupledBlockWitness.SatisfiesInfSupWith β) ∧
      indefiniteCoupledBlockWitness.IsAdjointNondegenerate := by
  let aT : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := -(innerSL ℝ)
  let bT : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := (2 : ℝ) • innerSL ℝ
  let cT : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ
  have hncoer : ¬ IsCoercive indefiniteCoupledBlockWitness := fun hcoer ↦ by
    let e₀ := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let x₀ : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) := WithLp.toLp 2 (e₀, 0)
    have hx₀_ne : x₀ ≠ 0 := fun h ↦
      euclidean_fin2_basis_zero_ne_zero (by simpa [x₀, e₀] using congrArg WithLp.fst h)
    have hpos := hcoer.apply_self_pos hx₀_ne
    have hneg : indefiniteCoupledBlockWitness x₀ x₀ = -1 := by
      rw [indefiniteCoupledBlockWitness, coupledBlockForm_self]
      change -⟪e₀, e₀⟫_ℝ + ⟪(0 : EuclideanSpace ℝ (Fin 2)), 0⟫_ℝ = -1
      rw [inner_zero_left, add_zero, real_inner_self_eq_norm_sq]; simp [e₀]
    linarith
  have ha : ∀ v : EuclideanSpace ℝ (Fin 2),
      1 * ‖v‖ ^ 2 ≤ aT v v + 2 * ‖ContinuousLinearMap.id ℝ _ v‖ ^ 2 := fun v ↦ by
    change 1 * ‖v‖ ^ 2 ≤ -⟪v, v⟫_ℝ + 2 * ‖v‖ ^ 2; rw [real_inner_self_eq_norm_sq]; linarith
  have hc : ∀ φ : EuclideanSpace ℝ (Fin 2), 1 * ‖φ‖ ^ 2 ≤ cT φ φ := fun φ ↦ by
    change 1 * ‖φ‖ ^ 2 ≤ ⟪φ, φ⟫_ℝ; rw [real_inner_self_eq_norm_sq]; linarith
  have hker : ∀ (u φ : EuclideanSpace ℝ (Fin 2)), (∀ v, aT u v - bT v φ = 0) →
      (∀ ψ, bT u ψ + cT φ ψ = 0) → u = 0 ∧ φ = 0 := fun u φ h1 h2 ↦ by
    have hphi : φ = (-2 : ℝ) • u := by
      have hψ : 2 * ⟪u, φ + (2 : ℝ) • u⟫_ℝ + ⟪φ, φ + (2 : ℝ) • u⟫_ℝ = 0 := h2 (φ + (2 : ℝ) • u)
      have h0 : ⟪φ + (2 : ℝ) • u, φ + (2 : ℝ) • u⟫_ℝ = 0 := by
        rw [inner_add_left, real_inner_smul_left]; linarith
      exact (add_eq_zero_iff_eq_neg.mp (inner_self_eq_zero.mp h0)).trans (by simp)
    have hu_in : ⟪u, u⟫_ℝ = 0 := by
      have hv : -⟪u, u⟫_ℝ - 2 * ⟪u, φ⟫_ℝ = 0 := h1 u
      rw [hphi, real_inner_smul_right] at hv; linarith
    have hu0 : u = 0 := inner_self_eq_zero.mp hu_in
    exact ⟨hu0, by simp [hphi, hu0]⟩
  have hinv := isInvertible_coupledBlockForm_of_garding aT bT cT isCompactOperator_id zero_lt_one
    ha zero_lt_one hc hker
  have hpair := exists_satisfiesInfSupWith_and_isAdjointNondegenerate_coupledBlockForm
    aT bT cT isCompactOperator_id zero_lt_one ha zero_lt_one hc hker
  exact ⟨hncoer, hinv, hpair.1, hpair.2⟩

/-- Degenerate coupled block witness with `aTilde = innerSL ℝ`, `b = 0`, and `c = 0`, failing
coercivity, `SatisfiesInfSupWith β` for all `β`, and `IsAdjointNondegenerate`. -/
def degenerateCoupledBlockWitness :
    WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →L[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ :=
  coupledBlockForm (innerSL ℝ) 0 0

/-- Negative witness proving that coercivity or nondegeneracy of the `M`-block is essential. -/
theorem degenerateCoupledBlockWitness_properties :
    ¬ IsCoercive degenerateCoupledBlockWitness ∧
      (∀ β : ℝ, ¬ degenerateCoupledBlockWitness.SatisfiesInfSupWith β) ∧
      ¬ degenerateCoupledBlockWitness.IsAdjointNondegenerate := by
  let e₀ := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let x₁ : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) := WithLp.toLp 2 (0, e₀)
  have hx₁_ne : x₁ ≠ 0 := fun h ↦
    euclidean_fin2_basis_zero_ne_zero (by simpa [x₁, e₀] using congrArg WithLp.snd h)
  have hx₁_eval : ∀ y, degenerateCoupledBlockWitness x₁ y = 0 := fun y ↦ by
    simp [degenerateCoupledBlockWitness, x₁]
  have hx₁_eval_right : ∀ u, degenerateCoupledBlockWitness u x₁ = 0 := fun u ↦ by
    simp [degenerateCoupledBlockWitness, x₁]
  refine ⟨fun hcoer ↦ ne_of_gt (hcoer.apply_self_pos hx₁_ne) (hx₁_eval x₁),
    fun β hβ ↦ hx₁_ne (hβ.injective ((ext hx₁_eval).trans (map_zero _).symm)),
    fun hnd ↦ hx₁_ne ((isAdjointNondegenerate_iff.mp hnd) x₁ hx₁_eval_right)⟩

end Witnesses

end ContinuousLinearMap

end
