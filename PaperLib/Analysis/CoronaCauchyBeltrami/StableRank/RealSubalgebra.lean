module

public import PaperLib.Analysis.CoronaCauchyBeltrami.CoronaAlgebra
public import PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.Ring

import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Schwarz Reflection, $H^\infty_{\mathbb{R}}(B(0, 1))$, and Treil--Suárez--Wick Predicates

This module constructs the isometric Schwarz conjugate-reflection involution
$f^*(z) = \overline{f(\bar{z})}$ on $C_b(B(0, 1), \mathbb{C})$ and $H^\infty_b(B(0, 1))$, builds
the norm-closed commutative Banach $\mathbb{R}$-subalgebra $H^\infty_{\mathbb{R}}(B(0, 1))$ of
Schwarz-symmetric elements, introduces the constant-sign condition on real zeros in $(-1, 1)$ and
the pointwise modulus-sum infimum $\inf_{z \in B(0, 1)} (\|f_1(z)\| + \|f_2(z)\|)$, and states the
canonical `Prop` predicates for Treil's stable-rank theorem, Suárez's topological-stable-rank
theorem, and Wick's real stabilization theorem.

## Main declarations

- `Complex.conj_mem_ball_zero_one`, `Complex.ofReal_mem_ball_of_mem_Ioo`: conjugation invariance
  of $B(0, 1)$ and the real-interval inclusion $(-1, 1) \hookrightarrow B(0, 1)$.
- `Complex.schwarzSymm`, `Complex.schwarzSymm_involutive`, `Complex.norm_schwarzSymm`,
  `Complex.isometry_schwarzSymm`, `Complex.schwarzSymm_mem_HInftyBanachAlg`,
  `Complex.schwarzSymmHInfty`, `Complex.schwarzSymmHInfty_involutive`,
  `Complex.norm_schwarzSymmHInfty`: isometric unital $\mathbb{R}$-algebra Schwarz
  conjugate-reflection involutions on $C_b(B(0, 1), \mathbb{C})$ and $H^\infty_b(B(0, 1))$.
- `Complex.IsSchwarzSymmetric`, `Complex.isSchwarzSymmetric_hInftyCoord`,
  `Complex.not_isSchwarzSymmetric_I_smul_one`, `Complex.HInftyRealSubalg`,
  `Complex.isClosed_HInftyRealSubalg`, `Complex.instCompleteSpaceHInftyRealSubalg`:
  Schwarz-symmetric elements with positive/negative witnesses and the complete Banach
  $\mathbb{R}$-subalgebra $H^\infty_{\mathbb{R}}(B(0, 1))$.
- `Complex.HasConstantSignOnRealZeros`, `Complex.hasConstantSignOnRealZeros_one_hInftyCoord`,
  `Complex.HasConstantSignOnApproxRealZeros`, `Complex.HasConstantSignOnApproxRealZeros.mono`,
  `Complex.HasConstantSignOnApproxRealZeros.hasConstantSignOnRealZeros`,
  `Complex.hasConstantSignOnApproxRealZeros_smul_pos`,
  `Complex.coronaPairInf`, `Complex.coronaPairInf_nonneg`, `Complex.coronaPairInf_le_apply`,
  `Complex.le_coronaPairInf_iff`, `Complex.coronaPairInf_le_add_norm`,
  `Complex.coronaPairInf_smul_of_nonneg`: interior and $\varepsilon$-approximate real-zero
  constant-sign conditions on $(-1, 1)$ and the pointwise modulus-sum infimum on $B(0, 1)$ with
  its monotonicity and homogeneity API.
- `Complex.TreilStableRankTheorem`, `Complex.SuarezTopStableRankTheorem`,
  `Complex.WickRealStabilizationTheorem`: canonical `Prop` predicates for Treil's, Suárez's, and
  Wick's theorems.
-/

@[expose] public section

open Set Metric BoundedContinuousFunction
open scoped ComplexConjugate

namespace Complex

open Ring

section SchwarzReflectionAndRealHInfty

/-- Complex conjugation preserves the open unit disc $B(0, 1) \subseteq \mathbb{C}$. -/
lemma conj_mem_ball_zero_one {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    conj z ∈ ball (0 : ℂ) 1 := by
  simpa only [mem_ball_zero_iff, norm_conj] using hz

/-- Real numbers in $(-1, 1)$ embed into the open unit disc $B(0, 1) \subseteq \mathbb{C}$. -/
lemma ofReal_mem_ball_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    (x : ℂ) ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
  exact hx

/-- The *Schwarz conjugate-reflection involution* $f^*(z) = \overline{f(\bar{z})}$ on
$C_b(B(0, 1), \mathbb{C})$, bundled as a continuous unital $\mathbb{R}$-algebra isomorphism. -/
noncomputable def schwarzSymm :
    (ball (0 : ℂ) 1 →ᵇ ℂ) ≃A[ℝ] (ball (0 : ℂ) 1 →ᵇ ℂ) := by
  let F : (ball (0 : ℂ) 1 →ᵇ ℂ) → (ball (0 : ℂ) 1 →ᵇ ℂ) := fun f ↦
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun z : ball (0 : ℂ) 1 ↦ conj (f ⟨conj z.val, conj_mem_ball_zero_one z.property⟩))
      (Complex.continuous_conj.comp
        (f.continuous.comp ((Complex.continuous_conj.comp continuous_subtypeVal).subtype_mk _)))
      ‖f‖
      (fun z : ball (0 : ℂ) 1 ↦ by
        rw [norm_conj]
        exact BoundedContinuousFunction.norm_coe_le_norm f ⟨conj z.val, conj_mem_ball_zero_one
            z.property⟩)
  have hF_apply : ∀ (f : ball (0 : ℂ) 1 →ᵇ ℂ) (z : ball (0 : ℂ) 1),
      F f z = conj (f ⟨conj z.val, conj_mem_ball_zero_one z.property⟩) := fun _ _ ↦ rfl
  have hF_inv : Function.Involutive F := fun f ↦ by ext z; simp [hF_apply]
  have hF_norm : ∀ f : ball (0 : ℂ) 1 →ᵇ ℂ, ‖F f‖ = ‖f‖ := fun f ↦ by
    apply le_antisymm
    · exact (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun z ↦ by
        rw [hF_apply, norm_conj]
        exact BoundedContinuousFunction.norm_coe_le_norm f ⟨conj z.val, conj_mem_ball_zero_one
            z.property⟩
    · conv_lhs => rw [← hF_inv f]
      exact (BoundedContinuousFunction.norm_le (norm_nonneg (F f))).mpr fun z ↦ by
        rw [hF_apply, norm_conj]
        exact BoundedContinuousFunction.norm_coe_le_norm (F f)
          ⟨conj z.val, conj_mem_ball_zero_one z.property⟩
  have hF_cont : Continuous F :=
    (AddMonoidHomClass.isometry_of_norm
      ({ toFun := F
         map_zero' := by ext z; simp [hF_apply]
         map_add' := fun f g ↦ by ext z; simp [hF_apply] } :
        (ball (0 : ℂ) 1 →ᵇ ℂ) →+ (ball (0 : ℂ) 1 →ᵇ ℂ))
      hF_norm).continuous
  exact
    { toFun := F
      invFun := F
      left_inv := hF_inv
      right_inv := hF_inv
      map_mul' := fun f g ↦ by ext z; simp [hF_apply]
      map_add' := fun f g ↦ by ext z; simp [hF_apply]
      map_smul' := fun r f ↦ by ext z; simp [hF_apply]
      continuous_toFun := hF_cont
      continuous_invFun := hF_cont }

/-- Definitional unfolding of `Complex.schwarzSymm` as a function on $B(0, 1)$. -/
lemma schwarzSymm_def (f : ball (0 : ℂ) 1 →ᵇ ℂ) :
    (schwarzSymm f : ball (0 : ℂ) 1 → ℂ) =
      fun z ↦ conj (f ⟨conj z.val, conj_mem_ball_zero_one z.property⟩) := rfl

/-- Pointwise evaluation of `Complex.schwarzSymm`. -/
@[simp, grind =]
lemma schwarzSymm_apply (f : ball (0 : ℂ) 1 →ᵇ ℂ) (z : ball (0 : ℂ) 1) :
    schwarzSymm f z = conj (f ⟨conj z.val, conj_mem_ball_zero_one z.property⟩) := rfl

/-- The inverse of `Complex.schwarzSymm` equals `Complex.schwarzSymm`. -/
@[simp, grind =]
lemma schwarzSymm_symm_apply (f : ball (0 : ℂ) 1 →ᵇ ℂ) :
    schwarzSymm.symm f = schwarzSymm f := rfl

/-- `Complex.schwarzSymm` is an involution on $C_b(B(0, 1), \mathbb{C})$. -/
@[simp]
lemma schwarzSymm_schwarzSymm (f : ball (0 : ℂ) 1 →ᵇ ℂ) :
    schwarzSymm (schwarzSymm f) = f := by ext z; simp

/-- Function-level involutivity of `Complex.schwarzSymm`. -/
theorem schwarzSymm_involutive :
    Function.Involutive (schwarzSymm : (ball (0 : ℂ) 1 →ᵇ ℂ) → (ball (0 : ℂ) 1 →ᵇ ℂ)) :=
  schwarzSymm_schwarzSymm

/-- `Complex.schwarzSymm` is norm-preserving on $C_b(B(0, 1), \mathbb{C})$. -/
@[simp]
theorem norm_schwarzSymm (f : ball (0 : ℂ) 1 →ᵇ ℂ) :
    ‖schwarzSymm f‖ = ‖f‖ := by
  apply le_antisymm
  · exact (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun z ↦ by
      rw [schwarzSymm_apply, norm_conj]
      exact BoundedContinuousFunction.norm_coe_le_norm f ⟨conj z.val, conj_mem_ball_zero_one
          z.property⟩
  · conv_lhs => rw [← schwarzSymm_schwarzSymm f]
    exact (BoundedContinuousFunction.norm_le (norm_nonneg (schwarzSymm f))).mpr fun z ↦ by
      rw [schwarzSymm_apply, norm_conj]
      exact BoundedContinuousFunction.norm_coe_le_norm (schwarzSymm f)
        ⟨conj z.val, conj_mem_ball_zero_one z.property⟩

/-- `Complex.schwarzSymm` is an isometry on $C_b(B(0, 1), \mathbb{C})$. -/
theorem isometry_schwarzSymm :
    Isometry (schwarzSymm : (ball (0 : ℂ) 1 →ᵇ ℂ) → (ball (0 : ℂ) 1 →ᵇ ℂ)) :=
  AddMonoidHomClass.isometry_of_norm schwarzSymm.toAlgEquiv.toLinearEquiv.toAddEquiv.toAddMonoidHom
    norm_schwarzSymm

/-- Zero-extension formula for `Complex.schwarzSymm` across $\mathbb{C}$. -/
lemma bcfZeroExtend_schwarzSymm (f : ball (0 : ℂ) 1 →ᵇ ℂ) (z : ℂ) :
    bcfZeroExtend (schwarzSymm f) z = conj (bcfZeroExtend f (conj z)) := by
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · have hcz : conj z ∈ ball (0 : ℂ) 1 := conj_mem_ball_zero_one hz
    rw [bcfZeroExtend_of_mem _ hz, bcfZeroExtend_of_mem _ hcz, schwarzSymm_apply]
  · have hcz : conj z ∉ ball (0 : ℂ) 1 := fun hc ↦ hz (by simpa using conj_mem_ball_zero_one hc)
    rw [bcfZeroExtend_of_notMem _ hz, bcfZeroExtend_of_notMem _ hcz, map_zero]

/-- The Schwarz conjugate-reflection involution preserves $H^\infty_b(B(0, 1))$. -/
theorem schwarzSymm_mem_HInftyBanachAlg {f : ball (0 : ℂ) 1 →ᵇ ℂ}
    (hf : f ∈ HInftyBanachAlg (ball (0 : ℂ) 1)) :
    schwarzSymm f ∈ HInftyBanachAlg (ball (0 : ℂ) 1) := by
  rw [mem_HInftyBanachAlg_iff] at hf ⊢
  intro z hz
  have hcz : conj z ∈ ball (0 : ℂ) 1 := conj_mem_ball_zero_one hz
  have hcc : DifferentiableAt ℂ (conj ∘ bcfZeroExtend f ∘ conj) z :=
    differentiableAt_conj_conj_iff.mpr (hf.differentiableAt (isOpen_ball.mem_nhds hcz))
  have heq : bcfZeroExtend (schwarzSymm f) = conj ∘ bcfZeroExtend f ∘ conj := by
    ext w; exact bcfZeroExtend_schwarzSymm f w
  rw [heq]
  exact hcc.differentiableWithinAt

/-- The Schwarz conjugate-reflection involution restricted to $H^\infty_b(B(0, 1))$, bundled as an
isometric continuous unital $\mathbb{R}$-algebra automorphism. -/
noncomputable def schwarzSymmHInfty :
    HInftyBanachAlg (ball (0 : ℂ) 1) ≃A[ℝ] HInftyBanachAlg (ball (0 : ℂ) 1) where
  toFun f := ⟨schwarzSymm f.val, schwarzSymm_mem_HInftyBanachAlg f.property⟩
  invFun f := ⟨schwarzSymm f.val, schwarzSymm_mem_HInftyBanachAlg f.property⟩
  left_inv f := Subtype.ext (schwarzSymm_schwarzSymm f.val)
  right_inv f := Subtype.ext (schwarzSymm_schwarzSymm f.val)
  map_mul' f g := Subtype.ext (map_mul schwarzSymm f.val g.val)
  map_add' f g := Subtype.ext (map_add schwarzSymm f.val g.val)
  map_smul' r f := Subtype.ext (map_smul schwarzSymm r f.val)
  continuous_toFun := (schwarzSymm.continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (schwarzSymm.continuous.comp continuous_subtypeVal).subtype_mk _

/-- Underlying bounded continuous function of `Complex.schwarzSymmHInfty`. -/
lemma schwarzSymmHInfty_def (f : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    (schwarzSymmHInfty f).val = schwarzSymm f.val := rfl

/-- Pointwise evaluation of `Complex.schwarzSymmHInfty` on $B(0, 1)$. -/
@[simp, grind =]
lemma coe_schwarzSymmHInfty_apply (f : HInftyBanachAlg (ball (0 : ℂ) 1))
    (z : ball (0 : ℂ) 1) :
    (schwarzSymmHInfty f).val z =
        conj (f.val ⟨conj z.val, conj_mem_ball_zero_one z.property⟩) := rfl

/-- The inverse of `Complex.schwarzSymmHInfty` equals `Complex.schwarzSymmHInfty`. -/
@[simp, grind =]
lemma coe_schwarzSymmHInfty_symm_apply (f : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    schwarzSymmHInfty.symm f = schwarzSymmHInfty f := rfl

/-- `Complex.schwarzSymmHInfty` is an involution on $H^\infty_b(B(0, 1))$. -/
@[simp]
lemma schwarzSymmHInfty_schwarzSymmHInfty (f : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    schwarzSymmHInfty (schwarzSymmHInfty f) = f :=
  Subtype.ext (schwarzSymm_schwarzSymm f.val)

/-- Function-level involutivity of `Complex.schwarzSymmHInfty`. -/
theorem schwarzSymmHInfty_involutive :
    Function.Involutive
      (schwarzSymmHInfty :
        HInftyBanachAlg (ball (0 : ℂ) 1) → HInftyBanachAlg (ball (0 : ℂ) 1)) :=
  schwarzSymmHInfty_schwarzSymmHInfty

/-- `Complex.schwarzSymmHInfty` preserves the norm of the underlying bounded continuous function. -/
@[simp]
lemma norm_coe_schwarzSymmHInfty (f : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    ‖(schwarzSymmHInfty f : ball (0 : ℂ) 1 →ᵇ ℂ)‖ = ‖(f : ball (0 : ℂ) 1 →ᵇ ℂ)‖ :=
  norm_schwarzSymm f.val

/-- `Complex.schwarzSymmHInfty` preserves the supremum norm on $H^\infty_b(B(0, 1))$. -/
theorem norm_schwarzSymmHInfty (f : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    ‖schwarzSymmHInfty f‖ = ‖f‖ :=
  norm_coe_schwarzSymmHInfty f

/-- An element $f \in H^\infty_b(B(0, 1))$ is *real-symmetric* (Schwarz-symmetric) if $f^* = f$. -/
def IsSchwarzSymmetric (f : HInftyBanachAlg (ball (0 : ℂ) 1)) : Prop :=
  schwarzSymmHInfty f = f

/-- Definitional unfolding of `Complex.IsSchwarzSymmetric`. -/
lemma isSchwarzSymmetric_def (f : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    IsSchwarzSymmetric f = (schwarzSymmHInfty f = f) := rfl

/-- Characterization of `Complex.IsSchwarzSymmetric` as a fixed point of `schwarzSymmHInfty`. -/
@[simp, grind =]
lemma isSchwarzSymmetric_iff {f : HInftyBanachAlg (ball (0 : ℂ) 1)} :
    IsSchwarzSymmetric f ↔ schwarzSymmHInfty f = f := Iff.rfl

/-- Positive non-vacuity witness for `IsSchwarzSymmetric`: $z_{B(0, 1)}$ is real-symmetric. -/
theorem isSchwarzSymmetric_hInftyCoord : IsSchwarzSymmetric hInftyCoord := by
  rw [isSchwarzSymmetric_iff]; apply Subtype.ext; ext z; simp

/-- Negative non-tautology witness for `IsSchwarzSymmetric`: the constant function $i$ is not
real-symmetric. -/
theorem not_isSchwarzSymmetric_I_smul_one :
    ¬ IsSchwarzSymmetric ((I : ℂ) • (1 : HInftyBanachAlg (ball (0 : ℂ) 1))) := by
  rw [isSchwarzSymmetric_iff]
  intro h
  have hz0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hz := congrArg (fun g : HInftyBanachAlg (ball (0 : ℂ) 1) ↦ (g.val ⟨0, hz0⟩).im) h
  change ((schwarzSymmHInfty ((I : ℂ) • 1)).val ⟨0, hz0⟩).im =
    (((I : ℂ) • (1 : HInftyBanachAlg (ball (0 : ℂ) 1))).val ⟨0, hz0⟩).im at hz
  rw [coe_schwarzSymmHInfty_apply] at hz
  have hi_apply : ∀ z : ball (0 : ℂ) 1,
      ((I : ℂ) • (1 : HInftyBanachAlg (ball (0 : ℂ) 1))).val z = I := fun z ↦ by
    rw [← bcfZeroExtend_of_mem _ z.property, bcfZeroExtend_smul_of_mem _ _ z.property,
      bcfZeroExtend_one_of_mem z.property, mul_one]
  rw [hi_apply, hi_apply, conj_I, neg_im, I_im] at hz
  linarith

/-- The real-symmetric subalgebra $H^\infty_{\mathbb{R}}(B(0, 1)) = \{f \in H^\infty_b(B(0, 1)) :
f^* = f\}$, realized as a unital $\mathbb{R}$-subalgebra of $H^\infty_b(B(0, 1))$. -/
noncomputable def HInftyRealSubalg : Subalgebra ℝ (HInftyBanachAlg (ball (0 : ℂ) 1)) where
  carrier := {f : HInftyBanachAlg (ball (0 : ℂ) 1) | IsSchwarzSymmetric f}
  mul_mem' {f g} hf hg := by rw [Set.mem_ofPred_eq, isSchwarzSymmetric_iff, map_mul, hf, hg]
  one_mem' := by rw [Set.mem_ofPred_eq, isSchwarzSymmetric_iff, map_one]
  add_mem' {f g} hf hg := by rw [Set.mem_ofPred_eq, isSchwarzSymmetric_iff, map_add, hf, hg]
  zero_mem' := by rw [Set.mem_ofPred_eq, isSchwarzSymmetric_iff, map_zero]
  algebraMap_mem' r := by
    rw [Set.mem_ofPred_eq, isSchwarzSymmetric_iff]
    exact AlgHomClass.commutes schwarzSymmHInfty r

/-- Underlying carrier set of `Complex.HInftyRealSubalg`. -/
lemma hInftyRealSubalg_def :
    (HInftyRealSubalg : Set (HInftyBanachAlg (ball (0 : ℂ) 1))) =
      {f : HInftyBanachAlg (ball (0 : ℂ) 1) | IsSchwarzSymmetric f} := rfl

/-- Membership characterization for `Complex.HInftyRealSubalg`. -/
@[simp, grind =]
lemma mem_HInftyRealSubalg_iff {f : HInftyBanachAlg (ball (0 : ℂ) 1)} :
    f ∈ HInftyRealSubalg ↔ IsSchwarzSymmetric f := Iff.rfl

/-- $H^\infty_{\mathbb{R}}(B(0, 1))$ is norm-closed in $H^\infty_b(B(0, 1))$ (and hence in
$C_b(B(0, 1), \mathbb{C})$). -/
theorem isClosed_HInftyRealSubalg :
    IsClosed (HInftyRealSubalg : Set (HInftyBanachAlg (ball (0 : ℂ) 1))) :=
  isClosed_eq schwarzSymmHInfty.continuous continuous_id

/-- Complete Banach-algebra instance on $H^\infty_{\mathbb{R}}(B(0, 1))$. -/
instance instCompleteSpaceHInftyRealSubalg : CompleteSpace HInftyRealSubalg :=
  isClosed_HInftyRealSubalg.completeSpace_coe

/-- For $f_1, f_2 \in H^\infty_b(B(0, 1))$, $f_1$ *has constant sign on the real zeros of $f_2$*
if either $\mathrm{Re}\, f_1(x) > 0$ for every $x \in (-1, 1)$ with $f_2(x) = 0$, or
$\mathrm{Re}\, f_1(x) < 0$ for every $x \in (-1, 1)$ with $f_2(x) = 0$. -/
def HasConstantSignOnRealZeros (f₁ f₂ : HInftyBanachAlg (ball (0 : ℂ) 1)) : Prop :=
  (∀ x : ℝ, (hx : x ∈ Ioo (-1 : ℝ) 1) →
    f₂.val ⟨(x : ℂ), ofReal_mem_ball_of_mem_Ioo hx⟩ = 0 →
    0 < (f₁.val ⟨(x : ℂ), ofReal_mem_ball_of_mem_Ioo hx⟩).re) ∨
  (∀ x : ℝ, (hx : x ∈ Ioo (-1 : ℝ) 1) →
    f₂.val ⟨(x : ℂ), ofReal_mem_ball_of_mem_Ioo hx⟩ = 0 →
    (f₁.val ⟨(x : ℂ), ofReal_mem_ball_of_mem_Ioo hx⟩).re < 0)

/-- Definitional unfolding of `Complex.HasConstantSignOnRealZeros`. -/
lemma hasConstantSignOnRealZeros_def (f₁ f₂ : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    HasConstantSignOnRealZeros f₁ f₂ =
      ((∀ x : ℝ, (hx : x ∈ Ioo (-1 : ℝ) 1) →
        f₂.val ⟨(x : ℂ), ofReal_mem_ball_of_mem_Ioo hx⟩ = 0 →
        0 < (f₁.val ⟨(x : ℂ), ofReal_mem_ball_of_mem_Ioo hx⟩).re) ∨
      (∀ x : ℝ, (hx : x ∈ Ioo (-1 : ℝ) 1) →
        f₂.val ⟨(x : ℂ), ofReal_mem_ball_of_mem_Ioo hx⟩ = 0 →
        (f₁.val ⟨(x : ℂ), ofReal_mem_ball_of_mem_Ioo hx⟩).re < 0)) := rfl

/-- Characterization of `Complex.HasConstantSignOnRealZeros`. -/
@[simp, grind =]
lemma hasConstantSignOnRealZeros_iff {f₁ f₂ : HInftyBanachAlg (ball (0 : ℂ) 1)} :
    HasConstantSignOnRealZeros f₁ f₂ ↔
      (∀ x : ℝ, (hx : x ∈ Ioo (-1 : ℝ) 1) →
        f₂.val ⟨(x : ℂ), ofReal_mem_ball_of_mem_Ioo hx⟩ = 0 →
        0 < (f₁.val ⟨(x : ℂ), ofReal_mem_ball_of_mem_Ioo hx⟩).re) ∨
      (∀ x : ℝ, (hx : x ∈ Ioo (-1 : ℝ) 1) →
        f₂.val ⟨(x : ℂ), ofReal_mem_ball_of_mem_Ioo hx⟩ = 0 →
        (f₁.val ⟨(x : ℂ), ofReal_mem_ball_of_mem_Ioo hx⟩).re < 0) := Iff.rfl

/-- Positive non-vacuity witness for `HasConstantSignOnRealZeros`: $(1, z_{B(0, 1)})$. -/
theorem hasConstantSignOnRealZeros_one_hInftyCoord :
    HasConstantSignOnRealZeros 1 hInftyCoord :=
  Or.inl fun _ _ _ ↦ by simp

/-- Quantitative approximate-real-zero constant-sign condition: for $\varepsilon \in \mathbb{R}$ and
$f_1, f_2 \in H^\infty_b(B(0, 1))$, $f_1$ *has constant sign on the $\varepsilon$-approximate real
zeros of $f_2$* if either $\mathrm{Re}\, f_1(x) > 0$ for every $x \in (-1, 1)$ with
$\|f_2(x)\| < \varepsilon$, or $\mathrm{Re}\, f_1(x) < 0$ for every such $x$. -/
def HasConstantSignOnApproxRealZeros (ε : ℝ) (f₁ f₂ : HInftyBanachAlg (ball (0 : ℂ) 1)) : Prop :=
  (∀ x : ℝ, (hx : x ∈ Ioo (-1 : ℝ) 1) →
    ‖f₂.val ⟨(x : ℂ), ofReal_mem_ball_of_mem_Ioo hx⟩‖ < ε →
    0 < (f₁.val ⟨(x : ℂ), ofReal_mem_ball_of_mem_Ioo hx⟩).re) ∨
  (∀ x : ℝ, (hx : x ∈ Ioo (-1 : ℝ) 1) →
    ‖f₂.val ⟨(x : ℂ), ofReal_mem_ball_of_mem_Ioo hx⟩‖ < ε →
    (f₁.val ⟨(x : ℂ), ofReal_mem_ball_of_mem_Ioo hx⟩).re < 0)

/-- Definitional unfolding of `Complex.HasConstantSignOnApproxRealZeros`. -/
lemma hasConstantSignOnApproxRealZeros_def (ε : ℝ) (f₁ f₂ : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    HasConstantSignOnApproxRealZeros ε f₁ f₂ =
      ((∀ x : ℝ, (hx : x ∈ Ioo (-1 : ℝ) 1) →
        ‖f₂.val ⟨(x : ℂ), ofReal_mem_ball_of_mem_Ioo hx⟩‖ < ε →
        0 < (f₁.val ⟨(x : ℂ), ofReal_mem_ball_of_mem_Ioo hx⟩).re) ∨
      (∀ x : ℝ, (hx : x ∈ Ioo (-1 : ℝ) 1) →
        ‖f₂.val ⟨(x : ℂ), ofReal_mem_ball_of_mem_Ioo hx⟩‖ < ε →
        (f₁.val ⟨(x : ℂ), ofReal_mem_ball_of_mem_Ioo hx⟩).re < 0)) := rfl

/-- Characterization of `Complex.HasConstantSignOnApproxRealZeros`. -/
@[simp, grind =]
lemma hasConstantSignOnApproxRealZeros_iff {ε : ℝ} {f₁ f₂ : HInftyBanachAlg (ball (0 : ℂ) 1)} :
    HasConstantSignOnApproxRealZeros ε f₁ f₂ ↔
      (∀ x : ℝ, (hx : x ∈ Ioo (-1 : ℝ) 1) →
        ‖f₂.val ⟨(x : ℂ), ofReal_mem_ball_of_mem_Ioo hx⟩‖ < ε →
        0 < (f₁.val ⟨(x : ℂ), ofReal_mem_ball_of_mem_Ioo hx⟩).re) ∨
      (∀ x : ℝ, (hx : x ∈ Ioo (-1 : ℝ) 1) →
        ‖f₂.val ⟨(x : ℂ), ofReal_mem_ball_of_mem_Ioo hx⟩‖ < ε →
        (f₁.val ⟨(x : ℂ), ofReal_mem_ball_of_mem_Ioo hx⟩).re < 0) := Iff.rfl

/-- Antitonicity of `HasConstantSignOnApproxRealZeros` in the threshold $\varepsilon$. -/
theorem HasConstantSignOnApproxRealZeros.mono {ε₁ ε₂ : ℝ} {f₁ f₂ : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (h : HasConstantSignOnApproxRealZeros ε₂ f₁ f₂) (hle : ε₁ ≤ ε₂) :
    HasConstantSignOnApproxRealZeros ε₁ f₁ f₂ :=
  h.imp (fun hpos x hx hlt ↦ hpos x hx (hlt.trans_le hle))
    (fun hneg x hx hlt ↦ hneg x hx (hlt.trans_le hle))

/-- Any positive-threshold approximate-real-zero constant-sign condition implies exact interior
`HasConstantSignOnRealZeros`. -/
theorem HasConstantSignOnApproxRealZeros.hasConstantSignOnRealZeros {ε : ℝ} (hε : 0 < ε)
    {f₁ f₂ : HInftyBanachAlg (ball (0 : ℂ) 1)} (h : HasConstantSignOnApproxRealZeros ε f₁ f₂) :
    HasConstantSignOnRealZeros f₁ f₂ :=
  h.imp (fun hpos x hx hz ↦ hpos x hx (by rwa [hz, norm_zero]))
    (fun hneg x hx hz ↦ hneg x hx (by rwa [hz, norm_zero]))

/-- Positive real scaling equivariance of `HasConstantSignOnApproxRealZeros`. -/
theorem hasConstantSignOnApproxRealZeros_smul_pos {c ε : ℝ} (hc : 0 < c)
    {f₁ f₂ : HInftyBanachAlg (ball (0 : ℂ) 1)} (h : HasConstantSignOnApproxRealZeros ε f₁ f₂) :
    HasConstantSignOnApproxRealZeros (c * ε) (c • f₁) (c • f₂) := by
  have hre : ∀ (g : HInftyBanachAlg (ball (0 : ℂ) 1)) (z : ball (0 : ℂ) 1),
      ((c • g).val z).re = c * (g.val z).re := fun g z ↦ by
    change (c • g.val z).re = c * (g.val z).re; simp
  have hnorm : ∀ z : ball (0 : ℂ) 1, ‖(c • f₂).val z‖ = c * ‖f₂.val z‖ := fun z ↦ by
    change ‖c • f₂.val z‖ = c * ‖f₂.val z‖; rw [norm_smul, Real.norm_of_nonneg hc.le]
  refine h.imp (fun hpos x hx hlt ↦ ?_) (fun hneg x hx hlt ↦ ?_)
  · rw [hre]
    exact mul_pos hc (hpos x hx (lt_of_mul_lt_mul_left (by rwa [← hnorm]) hc.le))
  · rw [hre]
    exact mul_neg_of_pos_of_neg hc (hneg x hx (lt_of_mul_lt_mul_left (by rwa [← hnorm]) hc.le))

/-- Pointwise modulus-sum infimum $\inf_{z \in B(0, 1)} (\|f_1(z)\| + \|f_2(z)\|)$ of a pair
$f_1, f_2 \in H^\infty_b(B(0, 1))$. -/
noncomputable def coronaPairInf (f₁ f₂ : HInftyBanachAlg (ball (0 : ℂ) 1)) : ℝ :=
  sInf ((fun z : ball (0 : ℂ) 1 ↦ ‖f₁.val z‖ + ‖f₂.val z‖) '' Set.univ)

/-- Definitional unfolding of `Complex.coronaPairInf`. -/
lemma coronaPairInf_def (f₁ f₂ : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    coronaPairInf f₁ f₂ =
        sInf ((fun z : ball (0 : ℂ) 1 ↦ ‖f₁.val z‖ + ‖f₂.val z‖) '' Set.univ) := rfl

/-- Nonnegativity of `Complex.coronaPairInf`. -/
theorem coronaPairInf_nonneg (f₁ f₂ : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    0 ≤ coronaPairInf f₁ f₂ := by
  refine Real.sInf_nonneg ?_; rintro _ ⟨_, _, rfl⟩; positivity

/-- Pointwise upper bound $\mathrm{coronaPairInf}(f_1, f_2) \le \|f_1(z)\| + \|f_2(z)\|$ on
$B(0, 1)$. -/
theorem coronaPairInf_le_apply (f₁ f₂ : HInftyBanachAlg (ball (0 : ℂ) 1)) (z : ball (0 : ℂ) 1) :
    coronaPairInf f₁ f₂ ≤ ‖f₁.val z‖ + ‖f₂.val z‖ := by
  refine csInf_le ⟨0, ?_⟩ ⟨z, trivial, rfl⟩; rintro _ ⟨_, _, rfl⟩; positivity

/-- Greatest-lower-bound characterization of `Complex.coronaPairInf`. -/
theorem le_coronaPairInf_iff {f₁ f₂ : HInftyBanachAlg (ball (0 : ℂ) 1)} {δ : ℝ} :
    δ ≤ coronaPairInf f₁ f₂ ↔ ∀ z : ball (0 : ℂ) 1, δ ≤ ‖f₁.val z‖ + ‖f₂.val z‖ := by
  refine ⟨fun h z ↦ h.trans (coronaPairInf_le_apply f₁ f₂ z), fun h ↦ ?_⟩
  refine le_csInf ⟨_, ⟨⟨0, mem_ball_self zero_lt_one⟩, trivial, rfl⟩⟩ ?_
  rintro _ ⟨z, _, rfl⟩; exact h z

/-- Upper bound $\mathrm{coronaPairInf}(f_1, f_2) \le \|f_1\| + \|f_2\|$. -/
theorem coronaPairInf_le_add_norm (f₁ f₂ : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    coronaPairInf f₁ f₂ ≤ ‖f₁‖ + ‖f₂‖ :=
  (coronaPairInf_le_apply f₁ f₂ ⟨0, mem_ball_self zero_lt_one⟩).trans
    (add_le_add (BoundedContinuousFunction.norm_coe_le_norm f₁.val _)
      (BoundedContinuousFunction.norm_coe_le_norm f₂.val _))

/-- Positive homogeneity of `Complex.coronaPairInf` under nonnegative real scaling. -/
theorem coronaPairInf_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c)
    (f₁ f₂ : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    coronaPairInf (c • f₁) (c • f₂) = c * coronaPairInf f₁ f₂ := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp only [zero_smul, zero_mul]
    exact le_antisymm
      ((coronaPairInf_le_apply 0 0 ⟨0, mem_ball_self zero_lt_one⟩).trans (by simp))
      (coronaPairInf_nonneg 0 0)
  · apply le_antisymm
    · rw [← div_le_iff₀' hc_pos, le_coronaPairInf_iff]
      intro z; rw [div_le_iff₀' hc_pos]
      have hle := coronaPairInf_le_apply (c • f₁) (c • f₂) z
      have hpt : ‖(c • f₁).val z‖ + ‖(c • f₂).val z‖ = c * (‖f₁.val z‖ + ‖f₂.val z‖) := by
        change ‖c • f₁.val z‖ + ‖c • f₂.val z‖ = c * (‖f₁.val z‖ + ‖f₂.val z‖)
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hc_pos.le, mul_add]
      linarith
    · rw [le_coronaPairInf_iff]
      intro z
      have hpt : ‖(c • f₁).val z‖ + ‖(c • f₂).val z‖ = c * (‖f₁.val z‖ + ‖f₂.val z‖) := by
        change ‖c • f₁.val z‖ + ‖c • f₂.val z‖ = c * (‖f₁.val z‖ + ‖f₂.val z‖)
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hc_pos.le, mul_add]
      rw [hpt]
      exact mul_le_mul_of_nonneg_left (coronaPairInf_le_apply f₁ f₂ z) hc_pos.le

/-- Canonical `Prop` predicate for *Treil's stable-rank theorem* (1992). -/
def TreilStableRankTheorem : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ f₁ f₂ : HInftyBanachAlg (ball (0 : ℂ) 1),
      ‖f₁‖ ≤ 1 → ‖f₂‖ ≤ 1 → coronaPairInf f₁ f₂ = δ →
      HasBoundedUnitBezoutSolution C f₁ f₂

/-- Definitional unfolding of `Complex.TreilStableRankTheorem`. -/
lemma treilStableRankTheorem_def :
    TreilStableRankTheorem =
      (∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧
        ∀ f₁ f₂ : HInftyBanachAlg (ball (0 : ℂ) 1),
          ‖f₁‖ ≤ 1 → ‖f₂‖ ≤ 1 → coronaPairInf f₁ f₂ = δ →
          HasBoundedUnitBezoutSolution C f₁ f₂) := rfl

/-- Characterization of `Complex.TreilStableRankTheorem`. -/
@[simp, grind =]
lemma treilStableRankTheorem_iff :
    TreilStableRankTheorem ↔
      ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧
        ∀ f₁ f₂ : HInftyBanachAlg (ball (0 : ℂ) 1),
          ‖f₁‖ ≤ 1 → ‖f₂‖ ≤ 1 → coronaPairInf f₁ f₂ = δ →
          HasBoundedUnitBezoutSolution C f₁ f₂ := Iff.rfl

/-- Canonical `Prop` predicate for *Suárez's topological-stable-rank theorem* (1996):
$\mathrm{tsr}(H^\infty_b(B(0, 1))) = 2$. -/
def SuarezTopStableRankTheorem : Prop :=
  HasTopStableRankTwo (HInftyBanachAlg (ball (0 : ℂ) 1))

/-- Definitional unfolding of `Complex.SuarezTopStableRankTheorem`. -/
lemma suarezTopStableRankTheorem_def :
    SuarezTopStableRankTheorem = HasTopStableRankTwo (HInftyBanachAlg (ball (0 : ℂ) 1)) := rfl

/-- Characterization of `Complex.SuarezTopStableRankTheorem`. -/
@[simp, grind =]
lemma suarezTopStableRankTheorem_iff :
    SuarezTopStableRankTheorem ↔ HasTopStableRankTwo (HInftyBanachAlg (ball (0 : ℂ) 1)) := Iff.rfl

/-- Canonical `Prop` predicate for *Wick's real stabilization theorem* (Wick 2006,
arXiv:math/0611022; Mortini–Wick 2009, *Studia Math.* 191, 223–235): for every corona lower bound
$\delta > 0$ and approximate-real-zero threshold $\varepsilon > 0$, there exists $C(\delta,
\varepsilon) \ge 0$ yielding a real bounded unit-Bézout solution for every normalized pair in
$H^\infty_{\mathbb{R}}(B(0, 1))$ with $\mathrm{coronaPairInf}(f_1, f_2) = \delta$ and constant
strict sign of $\mathrm{Re}\, f_1$ on $\{x \in (-1, 1) : \|f_2(x)\| < \varepsilon\}$. -/
def WickRealStabilizationTheorem : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
    ∀ f₁ f₂ : HInftyRealSubalg,
      ‖f₁‖ ≤ 1 → ‖f₂‖ ≤ 1 → coronaPairInf f₁.val f₂.val = δ →
      HasConstantSignOnApproxRealZeros ε f₁.val f₂.val →
      HasBoundedUnitBezoutSolution C f₁ f₂

/-- Definitional unfolding of `Complex.WickRealStabilizationTheorem`. -/
lemma wickRealStabilizationTheorem_def :
    WickRealStabilizationTheorem =
      (∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
        ∀ f₁ f₂ : HInftyRealSubalg,
          ‖f₁‖ ≤ 1 → ‖f₂‖ ≤ 1 → coronaPairInf f₁.val f₂.val = δ →
          HasConstantSignOnApproxRealZeros ε f₁.val f₂.val →
          HasBoundedUnitBezoutSolution C f₁ f₂) := rfl

/-- Characterization of `Complex.WickRealStabilizationTheorem`. -/
@[simp, grind =]
lemma wickRealStabilizationTheorem_iff :
    WickRealStabilizationTheorem ↔
      ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
        ∀ f₁ f₂ : HInftyRealSubalg,
          ‖f₁‖ ≤ 1 → ‖f₂‖ ≤ 1 → coronaPairInf f₁.val f₂.val = δ →
          HasConstantSignOnApproxRealZeros ε f₁.val f₂.val →
          HasBoundedUnitBezoutSolution C f₁ f₂ := Iff.rfl

end SchwarzReflectionAndRealHInfty

end Complex
