module

public import PaperLib.Analysis.InnerProductSpace.PowerOrder
public import PaperLib.Analysis.Matrix.Loewner.Basic

import PaperLib.Analysis.InnerProductSpace.BlockPositivity
import TauCeti.Analysis.Matrix.PosDef

/-!
# Hilbert-Space Anderson–Duffin Parallel Sum

The Anderson–Duffin parallel sum `ContinuousLinearMap.parallelSum A B =`
`A ∘L Ring.inverse (A + B) ∘L B` of bounded operators on a Hilbert space over any `RCLike` scalar
field `𝕜` in arbitrary dimension, lifting `PaperLib.Analysis.Matrix.Loewner.Basic` cleanly
from finite matrices to `E →L[𝕜] E`:

1. **Definition & Basic Properties**: `parallelSum`, `parallelSum_def`, `@[simp]` zero identities,
   reciprocal formula `parallelSum A B = Ring.inverse (Ring.inverse A + Ring.inverse B)`,
   commutativity, strict positivity, self-adjointness, difference identity
   `A - A ∘L Ring.inverse (A + B) ∘L A`, and upper bounds `parallelSum A B ≤ A`, `≤ B`.
2. **Order & Variational Principle**: Loewner monotonicity, the Anderson–Duffin variational
   formula `re ⟪x, parallelSum A B x⟫_𝕜 = inf { re ⟪y, A y⟫_𝕜 + re ⟪z, B z⟫_𝕜 | y + z = x }`
   with exact attainment at `y₀ = (A + B)⁻¹ B x`, `z₀ = (A + B)⁻¹ A x`, joint Loewner
   superadditivity `parallelSum A₁ B₁ + parallelSum A₂ B₂ ≤ parallelSum (A₁ + A₂) (B₁ + B₂)`,
   real scaling homogeneity, self-halving `parallelSum A A = (1 / 2 : ℝ) • A`, joint Loewner
   concavity, and the harmonic–arithmetic bound `(2 : ℝ) • parallelSum A B ≤ (1 / 2 : ℝ) • (A + B)`.
3. **Matrix Bridge & Concrete Witnesses**: `Matrix.toEuclideanCLM_parallelSum`, a non-commuting
   `2 × 2` witness on `EuclideanSpace ℝ (Fin 2)`, and an infinite-dimensional witness on `ℓ²(ℕ, ℂ)`.

## Main declarations

* `ContinuousLinearMap.parallelSum`, `ContinuousLinearMap.parallelSum_def`,
  `ContinuousLinearMap.parallelSum_zero_left`, `ContinuousLinearMap.parallelSum_zero_right`.
* `ContinuousLinearMap.isStrictlyPositive_ringInverse_add_ringInverse`,
  `ContinuousLinearMap.parallelSum_eq_ringInverse_add`, `ContinuousLinearMap.parallelSum_comm`,
  `ContinuousLinearMap.isStrictlyPositive_parallelSum`, `ContinuousLinearMap.parallelSum_nonneg`,
  `ContinuousLinearMap.isSelfAdjoint_parallelSum`, `ContinuousLinearMap.parallelSum_eq_sub`,
  `ContinuousLinearMap.parallelSum_le_left`, `ContinuousLinearMap.parallelSum_le_right`,
  `ContinuousLinearMap.parallelSum_mono`.
* `ContinuousLinearMap.re_inner_parallelSum_eq_add`,
  `ContinuousLinearMap.re_inner_parallelSum_le_add`,
  `ContinuousLinearMap.isLeast_re_inner_parallelSum`,
  `ContinuousLinearMap.sInf_re_inner_add_eq_parallelSum`,
  `ContinuousLinearMap.parallelSum_add_parallelSum_le`.
* `ContinuousLinearMap.parallelSum_real_smul`, `ContinuousLinearMap.parallelSum_self`,
  `ContinuousLinearMap.concaveOn_parallelSum`,
  `ContinuousLinearMap.two_smul_parallelSum_le_half_smul_add`.
* `Matrix.toEuclideanCLM_parallelSum`.
* `ContinuousLinearMap.exists_parallelSum_noncomm_finTwo`,
  `ContinuousLinearMap.exists_l2_parallelSum_witness`.

## References

* Frank Hansen, *A note on the parallel sum*, arXiv:2107.07935 (2021) (source licensed under CC
  BY 4.0).
-/

@[expose] public section
noncomputable section

open Set
open scoped ComplexOrder ENNReal InnerProductSpace Matrix MatrixOrder NNReal

namespace ContinuousLinearMap

/-! ### Definition and Basic Zero Identities -/

section Defs

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The Anderson–Duffin parallel sum `A : B = A ∘L Ring.inverse (A + B) ∘L B` of two bounded
linear operators on a Hilbert space. -/
def parallelSum (A B : E →L[𝕜] E) : E →L[𝕜] E :=
  A ∘L Ring.inverse (A + B) ∘L B

/-- Definitional expansion of `ContinuousLinearMap.parallelSum`. -/
lemma parallelSum_def (A B : E →L[𝕜] E) :
    parallelSum A B = A ∘L Ring.inverse (A + B) ∘L B := rfl

/-- The Anderson–Duffin parallel sum with `0` on the left vanishes. -/
@[simp, grind =]
lemma parallelSum_zero_left (B : E →L[𝕜] E) :
    parallelSum (0 : E →L[𝕜] E) B = 0 := by
  simp [parallelSum_def]

/-- The Anderson–Duffin parallel sum with `0` on the right vanishes. -/
@[simp, grind =]
lemma parallelSum_zero_right (A : E →L[𝕜] E) :
    parallelSum A (0 : E →L[𝕜] E) = 0 := by
  simp [parallelSum_def]

end Defs

/-! ### Parallel Sum Reciprocal Formula, Order, and Variational Characterization -/

section ParallelSumOrder

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

private lemma isSelfAdjoint_of_isStrictlyPositive {T : E →L[𝕜] E} (hT : IsStrictlyPositive T) :
    IsSelfAdjoint T :=
  (nonneg_iff_isPositive.mp hT.nonneg).isSelfAdjoint

private lemma isStrictlyPositive_ringInverse {T : E →L[𝕜] E} (hT : IsStrictlyPositive T) :
    IsStrictlyPositive (Ring.inverse T) := by
  have hTsa : IsSelfAdjoint T := isSelfAdjoint_of_isStrictlyPositive hT
  have hinv_sa : IsSelfAdjoint (Ring.inverse T) := by
    rw [isSelfAdjoint_iff', ← ringInverse_adjoint, hTsa.adjoint_eq]
  have hinv_pos : (0 : E →L[𝕜] E) ≤ Ring.inverse T := by
    rw [nonneg_iff_isPositive, isPositive_def']
    refine ⟨hinv_sa, fun x ↦ ?_⟩
    rw [reApplyInnerSelf_apply, inner_re_symm]
    have hx : RCLike.re ⟪T (Ring.inverse T x), Ring.inverse T x⟫_𝕜 =
        RCLike.re ⟪x, Ring.inverse T x⟫_𝕜 := by
      have hmul : T (Ring.inverse T x) = x := by
        change (T * Ring.inverse T) x = x
        rw [Ring.mul_inverse_cancel T hT.isUnit]
        rfl
      rw [hmul]
    rw [← hx]
    exact (nonneg_iff_isPositive.mp hT.nonneg).re_inner_nonneg_left (Ring.inverse T x)
  exact IsStrictlyPositive.iff_of_unital.mpr ⟨hinv_pos, hT.isUnit.ringInverse⟩

/-- If `A` and `B` are strictly positive bounded operators, then `Ring.inverse A + Ring.inverse B`
is strictly positive. -/
theorem isStrictlyPositive_ringInverse_add_ringInverse {A B : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) :
    IsStrictlyPositive (Ring.inverse A + Ring.inverse B) :=
  isStrictlyPositive_add (isStrictlyPositive_ringInverse hA) (isStrictlyPositive_ringInverse hB)

/-- Reciprocal formula for the parallel sum of strictly positive bounded operators:
`parallelSum A B = Ring.inverse (Ring.inverse A + Ring.inverse B)`. -/
theorem parallelSum_eq_ringInverse_add {A B : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) :
    parallelSum A B = Ring.inverse (Ring.inverse A + Ring.inverse B) := by
  have hAB : IsUnit (A + B) := (isStrictlyPositive_add hA hB).isUnit
  have hinv : IsUnit (Ring.inverse A + Ring.inverse B) :=
    (isStrictlyPositive_ringInverse_add_ringInverse hA hB).isUnit
  have hmul : (Ring.inverse A + Ring.inverse B) * parallelSum A B = 1 := by
    calc (Ring.inverse A + Ring.inverse B) * (A ∘L Ring.inverse (A + B) ∘L B)
        = (Ring.inverse A + Ring.inverse B) * (A * (Ring.inverse (A + B) * B)) := rfl
      _ = ((Ring.inverse A + Ring.inverse B) * A) * Ring.inverse (A + B) * B := by
            simp only [mul_assoc]
      _ = (1 + Ring.inverse B * A) * Ring.inverse (A + B) * B := by
            rw [add_mul, Ring.inverse_mul_cancel A hA.isUnit]
      _ = (Ring.inverse B * (B + A)) * Ring.inverse (A + B) * B := by
            rw [mul_add, Ring.inverse_mul_cancel B hB.isUnit]
      _ = Ring.inverse B * ((A + B) * Ring.inverse (A + B)) * B := by
            rw [add_comm B A]; simp only [mul_assoc]
      _ = Ring.inverse B * B := by rw [Ring.mul_inverse_cancel _ hAB, mul_one]
      _ = 1 := Ring.inverse_mul_cancel B hB.isUnit
  calc parallelSum A B
      = (Ring.inverse (Ring.inverse A + Ring.inverse B) * (Ring.inverse A + Ring.inverse B)) *
          parallelSum A B := by rw [Ring.inverse_mul_cancel _ hinv, one_mul]
    _ = Ring.inverse (Ring.inverse A + Ring.inverse B) *
          ((Ring.inverse A + Ring.inverse B) * parallelSum A B) := mul_assoc _ _ _
    _ = Ring.inverse (Ring.inverse A + Ring.inverse B) := by rw [hmul, mul_one]

/-- Commutativity of the parallel sum of strictly positive operators. -/
theorem parallelSum_comm {A B : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) :
    parallelSum A B = parallelSum B A := by
  rw [parallelSum_eq_ringInverse_add hA hB, parallelSum_eq_ringInverse_add hB hA, add_comm]

/-- The parallel sum of two strictly positive bounded operators is strictly positive. -/
theorem isStrictlyPositive_parallelSum {A B : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) :
    IsStrictlyPositive (parallelSum A B) :=
  parallelSum_eq_ringInverse_add hA hB ▸
    isStrictlyPositive_ringInverse (isStrictlyPositive_ringInverse_add_ringInverse hA hB)

/-- The parallel sum of two strictly positive bounded operators is positive semidefinite. -/
theorem parallelSum_nonneg {A B : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) :
    0 ≤ parallelSum A B :=
  (isStrictlyPositive_parallelSum hA hB).nonneg

/-- The parallel sum of two strictly positive bounded operators is self-adjoint. -/
theorem isSelfAdjoint_parallelSum {A B : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) :
    IsSelfAdjoint (parallelSum A B) :=
  isSelfAdjoint_of_isStrictlyPositive (isStrictlyPositive_parallelSum hA hB)

/-- Difference identity for the parallel sum:
`parallelSum A B = A - A ∘L Ring.inverse (A + B) ∘L A`. -/
theorem parallelSum_eq_sub {A B : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) :
    parallelSum A B = A - A ∘L Ring.inverse (A + B) ∘L A := by
  have hAB : IsUnit (A + B) := (isStrictlyPositive_add hA hB).isUnit
  calc parallelSum A B
      = A * Ring.inverse (A + B) * ((A + B) - A) := by
          rw [parallelSum_def, add_sub_cancel_left]; rfl
    _ = A * (Ring.inverse (A + B) * (A + B)) - A * Ring.inverse (A + B) * A := by
          rw [mul_sub, mul_assoc A (Ring.inverse (A + B)) (A + B)]
    _ = A - A ∘L Ring.inverse (A + B) ∘L A := by
          rw [Ring.inverse_mul_cancel _ hAB, mul_one]; rfl

/-- The parallel sum is bounded above in Loewner order by its left argument:
`parallelSum A B ≤ A`. -/
theorem parallelSum_le_left {A B : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) :
    parallelSum A B ≤ A := by
  rw [parallelSum_eq_sub hA hB, sub_le_self_iff]
  have h0 : (0 : E →L[𝕜] E) ≤ Ring.inverse (A + B) :=
    (isStrictlyPositive_ringInverse (isStrictlyPositive_add hA hB)).nonneg
  have hconj := conj_le_conj_of_le h0 A
  rw [(isSelfAdjoint_of_isStrictlyPositive hA).adjoint_eq] at hconj
  simpa only [comp_zero, zero_comp] using hconj

/-- The parallel sum is bounded above in Loewner order by its right argument:
`parallelSum A B ≤ B`. -/
theorem parallelSum_le_right {A B : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) :
    parallelSum A B ≤ B :=
  parallelSum_comm hA hB ▸ parallelSum_le_left hB hA

/-- Loewner monotonicity of the parallel sum on strictly positive bounded operators:
if `0 < A₁ ≤ A₂` and `0 < B₁ ≤ B₂`, then `parallelSum A₁ B₁ ≤ parallelSum A₂ B₂`. -/
theorem parallelSum_mono {A₁ A₂ B₁ B₂ : E →L[𝕜] E}
    (hA₁ : IsStrictlyPositive A₁) (hB₁ : IsStrictlyPositive B₁)
    (hA : A₁ ≤ A₂) (hB : B₁ ≤ B₂) :
    parallelSum A₁ B₁ ≤ parallelSum A₂ B₂ := by
  have hA₂ : IsStrictlyPositive A₂ := isStrictlyPositive_of_le hA₁ hA
  have hB₂ : IsStrictlyPositive B₂ := isStrictlyPositive_of_le hB₁ hB
  rw [parallelSum_eq_ringInverse_add hA₁ hB₁, parallelSum_eq_ringInverse_add hA₂ hB₂]
  exact ringInverse_le_ringInverse (isStrictlyPositive_ringInverse_add_ringInverse hA₂ hB₂)
    (add_le_add (ringInverse_le_ringInverse hA₁ hA) (ringInverse_le_ringInverse hB₁ hB))

private lemma re_inner_selfAdjoint_add_self {M : E →L[𝕜] E} (hM : IsSelfAdjoint M) (v u : E) :
    RCLike.re ⟪v + u, M (v + u)⟫_𝕜 =
      RCLike.re ⟪v, M v⟫_𝕜 + 2 * RCLike.re ⟪u, M v⟫_𝕜 + RCLike.re ⟪u, M u⟫_𝕜 := by
  have hsymm : RCLike.re ⟪v, M u⟫_𝕜 = RCLike.re ⟪u, M v⟫_𝕜 := by
    have hadj : ⟪v, M u⟫_𝕜 = ⟪M v, u⟫_𝕜 := by
      conv_rhs => rw [← hM.adjoint_eq, adjoint_inner_left]
    rw [hadj, ← RCLike.conj_re, inner_conj_symm]
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, map_add, map_add, map_add, hsymm]
  ring

omit [CompleteSpace E] in
private lemma isStrictlyPositive_re_inner_nonneg {M : E →L[𝕜] E} (hM : IsStrictlyPositive M)
    (u : E) : 0 ≤ RCLike.re ⟪u, M u⟫_𝕜 := by
  simpa only [reApplyInnerSelf_apply, inner_re_symm] using
    (nonneg_iff_isPositive.mp hM.nonneg).re_inner_nonneg_right u

/-- Exact attainment of the Anderson–Duffin variational infimum for `parallelSum A B`:
at `y₀ = (A + B)⁻¹ (B x)` and `z₀ = (A + B)⁻¹ (A x)`, `y₀ + z₀ = x` and
`re ⟪x, parallelSum A B x⟫_𝕜 = re ⟪y₀, A y₀⟫_𝕜 + re ⟪z₀, B z₀⟫_𝕜`. -/
theorem re_inner_parallelSum_eq_add {A B : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) (x : E) :
    let y₀ : E := Ring.inverse (A + B) (B x)
    let z₀ : E := Ring.inverse (A + B) (A x)
    y₀ + z₀ = x ∧
      RCLike.re ⟪x, parallelSum A B x⟫_𝕜 =
        RCLike.re ⟪y₀, A y₀⟫_𝕜 + RCLike.re ⟪z₀, B z₀⟫_𝕜 := by
  intro y₀ z₀
  have hAB : IsUnit (A + B) := (isStrictlyPositive_add hA hB).isUnit
  have hyz₀ : y₀ + z₀ = x := by
    calc y₀ + z₀
        = Ring.inverse (A + B) (B x + A x) := (map_add _ _ _).symm
      _ = Ring.inverse (A + B) ((A + B) x) := by rw [add_comm (B x) (A x)]; rfl
      _ = (Ring.inverse (A + B) * (A + B)) x := rfl
      _ = x := by rw [Ring.inverse_mul_cancel _ hAB]; rfl
  have hAy₀ : A y₀ = parallelSum A B x := rfl
  have hBz₀ : B z₀ = parallelSum A B x := by
    change (B ∘L Ring.inverse (A + B) ∘L A) x = parallelSum A B x
    rw [parallelSum_comm hA hB, parallelSum_def, add_comm A B]
  exact ⟨hyz₀, by rw [hAy₀, hBz₀, ← map_add, ← inner_add_left, hyz₀]⟩

/-- Anderson–Duffin variational inequality on arbitrary Hilbert spaces:
for strictly positive `A, B` and any splitting `y + z = x`,
`re ⟪x, parallelSum A B x⟫_𝕜 ≤ re ⟪y, A y⟫_𝕜 + re ⟪z, B z⟫_𝕜`. -/
theorem re_inner_parallelSum_le_add {A B : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B)
    (x y z : E) (hxyz : y + z = x) :
    RCLike.re ⟪x, parallelSum A B x⟫_𝕜 ≤
      RCLike.re ⟪y, A y⟫_𝕜 + RCLike.re ⟪z, B z⟫_𝕜 := by
  let y₀ : E := Ring.inverse (A + B) (B x)
  let z₀ : E := Ring.inverse (A + B) (A x)
  obtain ⟨hyz₀, -⟩ := re_inner_parallelSum_eq_add hA hB x
  have hAy₀ : A y₀ = parallelSum A B x := rfl
  have hBz₀ : B z₀ = parallelSum A B x := by
    change (B ∘L Ring.inverse (A + B) ∘L A) x = parallelSum A B x
    rw [parallelSum_comm hA hB, parallelSum_def, add_comm A B]
  let u : E := y - y₀
  have hy_eq : y = y₀ + u := (add_sub_cancel y₀ y).symm
  have hz_eq : z = z₀ + (-u) := by
    rw [eq_sub_of_add_eq' hxyz, ← hyz₀, hy_eq]
    abel
  rw [hy_eq, hz_eq,
    re_inner_selfAdjoint_add_self (isSelfAdjoint_of_isStrictlyPositive hA) y₀ u,
    re_inner_selfAdjoint_add_self (isSelfAdjoint_of_isStrictlyPositive hB) z₀ (-u),
    hAy₀, hBz₀]
  have hneg : RCLike.re ⟪-u, parallelSum A B x⟫_𝕜 = -RCLike.re ⟪u, parallelSum A B x⟫_𝕜 := by
    rw [inner_neg_left, map_neg]
  have hquad_neg : RCLike.re ⟪-u, B (-u)⟫_𝕜 = RCLike.re ⟪u, B u⟫_𝕜 := by
    rw [map_neg, inner_neg_left, inner_neg_right, neg_neg]
  have hsum_base : RCLike.re ⟪y₀, parallelSum A B x⟫_𝕜 + RCLike.re ⟪z₀, parallelSum A B x⟫_𝕜 =
      RCLike.re ⟪x, parallelSum A B x⟫_𝕜 := by
    rw [← map_add, ← inner_add_left, hyz₀]
  linarith [isStrictlyPositive_re_inner_nonneg hA u, isStrictlyPositive_re_inner_nonneg hB u]

/-- `IsLeast` formulation of the Anderson–Duffin variational principle for `parallelSum A B`. -/
theorem isLeast_re_inner_parallelSum {A B : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) (x : E) :
    IsLeast
      {r : ℝ | ∃ y z : E, y + z = x ∧ r = RCLike.re ⟪y, A y⟫_𝕜 + RCLike.re ⟪z, B z⟫_𝕜}
      (RCLike.re ⟪x, parallelSum A B x⟫_𝕜) := by
  obtain ⟨hyz, heq⟩ := re_inner_parallelSum_eq_add hA hB x
  exact ⟨⟨_, _, hyz, heq⟩,
    fun _ ⟨y, z, hyz', hr⟩ ↦ hr ▸ re_inner_parallelSum_le_add hA hB x y z hyz'⟩

/-- Guarded `sInf` Anderson–Duffin variational formula for strictly positive `A, B`. -/
theorem sInf_re_inner_add_eq_parallelSum {A B : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) (x : E) :
    sInf {r : ℝ | ∃ y z : E, y + z = x ∧ r = RCLike.re ⟪y, A y⟫_𝕜 + RCLike.re ⟪z, B z⟫_𝕜} =
      RCLike.re ⟪x, parallelSum A B x⟫_𝕜 :=
  (isLeast_re_inner_parallelSum hA hB x).csInf_eq

/-- Joint Loewner superadditivity of the parallel sum on strictly positive bounded operators:
`parallelSum A₁ B₁ + parallelSum A₂ B₂ ≤ parallelSum (A₁ + A₂) (B₁ + B₂)`. -/
theorem parallelSum_add_parallelSum_le {A₁ A₂ B₁ B₂ : E →L[𝕜] E}
    (hA₁ : IsStrictlyPositive A₁) (hA₂ : IsStrictlyPositive A₂)
    (hB₁ : IsStrictlyPositive B₁) (hB₂ : IsStrictlyPositive B₂) :
    parallelSum A₁ B₁ + parallelSum A₂ B₂ ≤ parallelSum (A₁ + A₂) (B₁ + B₂) := by
  have hsum_sa : IsSelfAdjoint (parallelSum (A₁ + A₂) (B₁ + B₂)) :=
    isSelfAdjoint_parallelSum (isStrictlyPositive_add hA₁ hA₂) (isStrictlyPositive_add hB₁ hB₂)
  have hlhs_sa : IsSelfAdjoint (parallelSum A₁ B₁ + parallelSum A₂ B₂) :=
    (isSelfAdjoint_parallelSum hA₁ hB₁).add (isSelfAdjoint_parallelSum hA₂ hB₂)
  rw [le_def, isPositive_def']
  refine ⟨hsum_sa.sub hlhs_sa, fun x ↦ ?_⟩
  rw [reApplyInnerSelf_apply, inner_re_symm, sub_apply, add_apply, inner_sub_right,
    inner_add_right, map_sub, map_add, sub_nonneg]
  obtain ⟨hyz, heq⟩ := re_inner_parallelSum_eq_add
    (isStrictlyPositive_add hA₁ hA₂) (isStrictlyPositive_add hB₁ hB₂) x
  have h1 := re_inner_parallelSum_le_add hA₁ hB₁ x _ _ hyz
  have h2 := re_inner_parallelSum_le_add hA₂ hB₂ x _ _ hyz
  have hlin :
      RCLike.re ⟪Ring.inverse (A₁ + A₂ + (B₁ + B₂)) ((B₁ + B₂) x),
          (A₁ + A₂) (Ring.inverse (A₁ + A₂ + (B₁ + B₂)) ((B₁ + B₂) x))⟫_𝕜 +
        RCLike.re ⟪Ring.inverse (A₁ + A₂ + (B₁ + B₂)) ((A₁ + A₂) x),
          (B₁ + B₂) (Ring.inverse (A₁ + A₂ + (B₁ + B₂)) ((A₁ + A₂) x))⟫_𝕜 =
      (RCLike.re ⟪Ring.inverse (A₁ + A₂ + (B₁ + B₂)) ((B₁ + B₂) x),
          A₁ (Ring.inverse (A₁ + A₂ + (B₁ + B₂)) ((B₁ + B₂) x))⟫_𝕜 +
        RCLike.re ⟪Ring.inverse (A₁ + A₂ + (B₁ + B₂)) ((A₁ + A₂) x),
          B₁ (Ring.inverse (A₁ + A₂ + (B₁ + B₂)) ((A₁ + A₂) x))⟫_𝕜) +
      (RCLike.re ⟪Ring.inverse (A₁ + A₂ + (B₁ + B₂)) ((B₁ + B₂) x),
          A₂ (Ring.inverse (A₁ + A₂ + (B₁ + B₂)) ((B₁ + B₂) x))⟫_𝕜 +
        RCLike.re ⟪Ring.inverse (A₁ + A₂ + (B₁ + B₂)) ((A₁ + A₂) x),
          B₂ (Ring.inverse (A₁ + A₂ + (B₁ + B₂)) ((A₁ + A₂) x))⟫_𝕜) := by
    simp only [add_apply, inner_add_right, map_add]
    ring
  linarith

end ParallelSumOrder

/-! ### Scaling, Self-Halving, Joint Concavity, and Harmonic–Arithmetic Bound -/

section ParallelSumRealAlgebra

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]

private lemma ringInverse_real_smul (c : ℝ) (T : E →L[𝕜] E) :
    Ring.inverse (c • T) = c⁻¹ • Ring.inverse T := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [real_smul_eq_coe_smul, real_smul_eq_coe_smul]
    by_cases hT : IsUnit T
    · let u : (E →L[𝕜] E)ˣ :=
        { val := (c : 𝕜) • T
          inv := ((c⁻¹ : ℝ) : 𝕜) • Ring.inverse T
          val_inv := by
            rw [smul_mul_smul_comm, ← RCLike.ofReal_mul, mul_inv_cancel₀ hc,
              RCLike.ofReal_one, one_smul, Ring.mul_inverse_cancel T hT]
          inv_val := by
            rw [smul_mul_smul_comm, ← RCLike.ofReal_mul, inv_mul_cancel₀ hc,
              RCLike.ofReal_one, one_smul, Ring.inverse_mul_cancel T hT] }
      exact Ring.inverse_unit u
    · have hcT : ¬ IsUnit ((c : 𝕜) • T) := by
        intro hu
        apply hT
        let scInv : (E →L[𝕜] E)ˣ :=
          { val := ((c⁻¹ : ℝ) : 𝕜) • (1 : E →L[𝕜] E)
            inv := (c : 𝕜) • (1 : E →L[𝕜] E)
            val_inv := by
              rw [smul_mul_smul_comm, ← RCLike.ofReal_mul, inv_mul_cancel₀ hc,
                RCLike.ofReal_one, one_smul, one_mul]
            inv_val := by
              rw [smul_mul_smul_comm, ← RCLike.ofReal_mul, mul_inv_cancel₀ hc,
                RCLike.ofReal_one, one_smul, one_mul] }
        have hprod : ((scInv : E →L[𝕜] E) * (hu.unit : E →L[𝕜] E)) = T := by
          rw [hu.unit_spec]
          change (((c⁻¹ : ℝ) : 𝕜) • (1 : E →L[𝕜] E)) * ((c : 𝕜) • T) = T
          rw [smul_mul_smul_comm, ← RCLike.ofReal_mul, inv_mul_cancel₀ hc,
            RCLike.ofReal_one, one_smul, one_mul]
        exact hprod ▸ (scInv * hu.unit).isUnit
      rw [Ring.inverse_non_unit T hT, Ring.inverse_non_unit _ hcT, smul_zero]

/-- Positive (in fact, arbitrary real) homogeneity of the parallel sum:
`parallelSum (c • A) (c • B) = c • parallelSum A B`. -/
theorem parallelSum_real_smul (c : ℝ) (A B : E →L[𝕜] E) :
    parallelSum (c • A) (c • B) = c • parallelSum A B := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [parallelSum_def, parallelSum_def, ← smul_add, ringInverse_real_smul]
    simp_rw [real_smul_eq_coe_smul, ← mul_def, smul_mul_assoc, mul_smul_comm, smul_smul,
      ← RCLike.ofReal_mul]
    have hmul : c * (c⁻¹ * c) = c := by rw [inv_mul_cancel₀ hc, mul_one]
    rw [hmul]

variable [CompleteSpace E]

/-- Self-idempotence up to halving: `parallelSum A A = (1 / 2 : ℝ) • A` for strictly positive `A`.
-/
theorem parallelSum_self {A : E →L[𝕜] E} (hA : IsStrictlyPositive A) :
    parallelSum A A = (1 / 2 : ℝ) • A := by
  have hinv_inv : Ring.inverse (Ring.inverse A) = A := Ring.inverse_inverse hA.isUnit
  rw [parallelSum_eq_ringInverse_add hA hA, ← two_smul ℝ (Ring.inverse A),
    ringInverse_real_smul, hinv_inv, one_div]

/-- Joint Loewner concavity of `(A, B) ↦ parallelSum A B` on
`{A | IsStrictlyPositive A} ×ˢ {B | IsStrictlyPositive B}`. -/
theorem concaveOn_parallelSum :
    ConcaveOn ℝ
      ({A : E →L[𝕜] E | IsStrictlyPositive A} ×ˢ {B : E →L[𝕜] E | IsStrictlyPositive B})
      (fun p : (E →L[𝕜] E) × (E →L[𝕜] E) ↦ parallelSum p.1 p.2) := by
  have hconv : Convex ℝ {A : E →L[𝕜] E | IsStrictlyPositive A} :=
    convexOn_isStrictlyPositive_ringInverse.1
  refine ⟨hconv.prod hconv, ?_⟩
  rintro ⟨A₁, B₁⟩ ⟨hA₁, hB₁⟩ ⟨A₂, B₂⟩ ⟨hA₂, hB₂⟩ a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | ha0
  · obtain rfl : b = 1 := by linarith
    simp
  rcases eq_or_lt_of_le hb with rfl | hb0
  · obtain rfl : a = 1 := by linarith
    simp
  dsimp only
  calc a • parallelSum A₁ B₁ + b • parallelSum A₂ B₂
      = parallelSum (a • A₁) (a • B₁) + parallelSum (b • A₂) (b • B₂) := by
          rw [parallelSum_real_smul, parallelSum_real_smul]
    _ ≤ parallelSum (a • A₁ + b • A₂) (a • B₁ + b • B₂) :=
          parallelSum_add_parallelSum_le (isStrictlyPositive_real_smul ha0 hA₁)
            (isStrictlyPositive_real_smul hb0 hA₂)
            (isStrictlyPositive_real_smul ha0 hB₁)
            (isStrictlyPositive_real_smul hb0 hB₂)

/-- Harmonic–arithmetic mean inequality for strictly positive bounded operators:
`(2 : ℝ) • parallelSum A B ≤ (1 / 2 : ℝ) • (A + B)`. -/
theorem two_smul_parallelSum_le_half_smul_add {A B : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) :
    (2 : ℝ) • parallelSum A B ≤ (1 / 2 : ℝ) • (A + B) := by
  have hP := isStrictlyPositive_parallelSum hA hB
  have hrhs_sa : IsSelfAdjoint ((1 / 2 : ℝ) • (A + B)) := by
    rw [real_smul_eq_coe_smul, IsSelfAdjoint, star_smul, RCLike.star_def, RCLike.conj_ofReal,
      (isStrictlyPositive_add hA hB).isSelfAdjoint.star_eq]
  have hlhs_sa : IsSelfAdjoint ((2 : ℝ) • parallelSum A B) := by
    rw [real_smul_eq_coe_smul, IsSelfAdjoint, star_smul, RCLike.star_def, RCLike.conj_ofReal,
      hP.isSelfAdjoint.star_eq]
  rw [le_def, isPositive_def']
  refine ⟨hrhs_sa.sub hlhs_sa, fun x ↦ ?_⟩
  rw [reApplyInnerSelf_apply, inner_re_symm, sub_apply, inner_sub_right, map_sub, sub_nonneg,
    real_smul_eq_coe_smul, real_smul_eq_coe_smul, smul_apply, smul_apply, add_apply,
    inner_smul_right, inner_smul_right, RCLike.re_ofReal_mul, RCLike.re_ofReal_mul]
  let half_x : E := ((1 / 2 : ℝ) : 𝕜) • x
  have hsplit : half_x + half_x = x := by
    rw [← add_smul, ← RCLike.ofReal_add, add_halves, RCLike.ofReal_one, one_smul]
  have hvar := re_inner_parallelSum_le_add hA hB x half_x half_x hsplit
  have hform : RCLike.re ⟪half_x, A half_x⟫_𝕜 + RCLike.re ⟪half_x, B half_x⟫_𝕜 =
      (1 / 4 : ℝ) * RCLike.re ⟪x, A x + B x⟫_𝕜 := by
    have hsm : ∀ M : E →L[𝕜] E,
        RCLike.re ⟪half_x, M half_x⟫_𝕜 = (1 / 4 : ℝ) * RCLike.re ⟪x, M x⟫_𝕜 := fun M ↦ by
      rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_ofReal,
        RCLike.re_ofReal_mul, RCLike.re_ofReal_mul]
      ring
    rw [hsm A, hsm B, inner_add_right, map_add]
    ring
  linarith

end ParallelSumRealAlgebra

end ContinuousLinearMap

/-! ### Matrix-to-Operator Bridge -/

namespace Matrix

section EuclideanCLMParallelSum

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- `Matrix.toEuclideanCLM` intertwines `Matrix.parallelSum` with
`ContinuousLinearMap.parallelSum`. -/
@[simp]
theorem toEuclideanCLM_parallelSum (A B : Matrix n n 𝕜) :
    toEuclideanCLM (𝕜 := 𝕜) (Matrix.parallelSum A B) =
      ContinuousLinearMap.parallelSum (toEuclideanCLM (𝕜 := 𝕜) A) (toEuclideanCLM (𝕜 := 𝕜) B) := by
  rw [Matrix.parallelSum_def, ContinuousLinearMap.parallelSum_def, map_mul, map_mul,
    ← toEuclideanCLM_ringInverse, map_add]
  rfl

end EuclideanCLMParallelSum

end Matrix

/-! ### Finite-Dimensional Non-Commuting and Infinite-Dimensional `ℓ²` Witnesses -/

namespace ContinuousLinearMap

section ParallelSumWitnesses

private lemma inv_succ_ofReal_norm_le_one (n : ℕ) :
    ‖((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])

private lemma l2_summable_norm_sq (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    Summable fun n : ℕ ↦ ‖x n‖ ^ 2 := by
  have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hrp2 : (2 : ℝ≥0∞).toReal = (2 : ℕ) := by norm_num
  simpa only [hrp2, Real.rpow_natCast] using (memℓp_gen_iff hp2).mp (lp.memℓp x)

private lemma diagInvSucc_memℓp (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    Memℓp (fun n : ℕ ↦ ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * x n) 2 := by
  have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hrp2 : (2 : ℝ≥0∞).toReal = (2 : ℕ) := by norm_num
  rw [memℓp_gen_iff hp2]
  simp only [hrp2, Real.rpow_natCast]
  refine (l2_summable_norm_sq x).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
  simpa [norm_mul] using pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_left (norm_nonneg _) (inv_succ_ofReal_norm_le_one n)) 2

private def diagInvSuccComplexLp :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun x := ⟨fun n : ℕ ↦ ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * x n, diagInvSucc_memℓp x⟩
      map_add' x y := by
        ext n
        simp only [lp.coe_mk, add_apply, mul_add]
      map_smul' c x := by
        ext n
        simp only [lp.coe_mk, smul_apply, RingHom.id_apply, smul_eq_mul, mul_left_comm] }
    1 fun x ↦ by
      let y : lp (fun _ : ℕ ↦ ℂ) 2 :=
        ⟨fun n : ℕ ↦ ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * x n, diagInvSucc_memℓp x⟩
      have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      have hrp2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      have hnorm : ∀ z : lp (fun _ : ℕ ↦ ℂ) 2, ‖z‖ ^ (2 : ℝ) = ∑' n : ℕ, ‖z n‖ ^ 2 := fun z ↦ by
        have hz := lp.norm_rpow_eq_tsum hp2 z
        simpa only [hrp2, Real.rpow_two] using hz
      change ‖y‖ ≤ 1 * ‖x‖
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        ← Real.rpow_two ‖y‖, ← Real.rpow_two ‖x‖, hnorm y, hnorm x]
      refine Summable.tsum_le_tsum (fun n ↦ ?_) (l2_summable_norm_sq y) (l2_summable_norm_sq x)
      change ‖((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * x n‖ ^ 2 ≤ ‖x n‖ ^ 2
      simpa [norm_mul] using pow_le_pow_left₀ (by positivity)
        (mul_le_of_le_one_left (norm_nonneg _) (inv_succ_ofReal_norm_le_one n)) 2

/-- Non-commuting `2 × 2` parallel-sum witness on `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_parallelSum_noncomm_finTwo :
    ∃ A B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      IsStrictlyPositive A ∧ IsStrictlyPositive B ∧ A ∘L B ≠ B ∘L A ∧
        IsStrictlyPositive (parallelSum A B) ∧
        (2 : ℝ) • parallelSum A B ≤ (1 / 2 : ℝ) • (A + B) ∧ parallelSum A B ≠ 0 := by
  let A₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
  let B₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3, 0], ![0, 1]]
  have hsq_pos : ∀ x : Fin 2 → ℝ, x ≠ 0 → 0 < x 0 ^ 2 + x 1 ^ 2 := fun x hx ↦ by
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (funext fun i ↦ by fin_cases i <;> simp [h])
    rcases hne with h0 | h1
    · nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), mul_self_pos.mpr h0]
    · nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), mul_self_pos.mpr h1]
  have hA₀ : A₀.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
      fun x hx ↦ ?_
    have hsq := hsq_pos x hx
    have hform : star x ⬝ᵥ (A₀ *ᵥ x) = (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by
      simp [A₀, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [hform]
    nlinarith [sq_nonneg (x 0 + x 1)]
  have hB₀ : B₀.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
      fun x hx ↦ ?_
    have hsq := hsq_pos x hx
    have hform : star x ⬝ᵥ (B₀ *ᵥ x) = 3 * x 0 ^ 2 + x 1 ^ 2 := by
      simp [B₀, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [hform]
    nlinarith [sq_nonneg (x 0)]
  let A := Matrix.toEuclideanCLM (𝕜 := ℝ) A₀
  let B := Matrix.toEuclideanCLM (𝕜 := ℝ) B₀
  have hA : IsStrictlyPositive A := (Matrix.toEuclideanCLM_isStrictlyPositive_iff A₀).mpr hA₀
  have hB : IsStrictlyPositive B := (Matrix.toEuclideanCLM_isStrictlyPositive_iff B₀).mpr hB₀
  have hnc : A ∘L B ≠ B ∘L A := by
    intro h
    have hm : A₀ * B₀ = B₀ * A₀ := EquivLike.injective (Matrix.toEuclideanCLM (𝕜 := ℝ))
      (by simpa [A, B, mul_def] using h)
    have h01 := congr_fun (congr_fun hm 0) 1
    norm_num [A₀, B₀, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hP := isStrictlyPositive_parallelSum hA hB
  have hne0 : parallelSum A B ≠ 0 := fun h0 ↦ by
    have hu : IsUnit (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
      h0 ▸ hP.isUnit
    have hmul : (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) = 1 := by
      simpa using Ring.mul_inverse_cancel _ hu
    have he0 := congr_arg norm (DFunLike.congr_fun hmul (EuclideanSpace.single 0 1))
    simp at he0
  exact ⟨A, B, hA, hB, hnc, hP, two_smul_parallelSum_le_half_smul_add hA hB, hne0⟩

/-- Infinite-dimensional parallel-sum witness on `ℓ²(ℕ, ℂ)` using shifted compact multipliers. -/
theorem exists_l2_parallelSum_witness :
    ∃ A B : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      IsStrictlyPositive A ∧ IsStrictlyPositive B ∧ A ≠ B ∧
        IsStrictlyPositive (parallelSum A B) ∧
        parallelSum A B = Ring.inverse (Ring.inverse A + Ring.inverse B) ∧
        (2 : ℝ) • parallelSum A B ≤ (1 / 2 : ℝ) • (A + B) ∧ parallelSum A B ≠ 0 := by
  let D := diagInvSuccComplexLp
  have hD_sa : IsSelfAdjoint D := by
    rw [isSelfAdjoint_iff', eq_comm, eq_adjoint_iff]
    intro x y
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine tsum_congr fun n ↦ ?_
    change ⟪((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) • x n, y n⟫_ℂ =
      ⟪x n, ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) • y n⟫_ℂ
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  have hD_nonneg : 0 ≤ D := by
    rw [nonneg_iff_isPositive, isPositive_def']
    refine ⟨hD_sa, fun x ↦ ?_⟩
    rw [reApplyInnerSelf_apply, inner_re_symm, lp.inner_eq_tsum]
    have hsum : Summable fun n : ℕ ↦ ⟪x n, (D x) n⟫_ℂ := lp.summable_inner x (D x)
    have hre : RCLike.re (∑' n : ℕ, ⟪x n, (D x) n⟫_ℂ) =
        ∑' n : ℕ, RCLike.re ⟪x n, (D x) n⟫_ℂ := by
      simpa using RCLike.reCLM.map_tsum hsum
    rw [hre]
    refine tsum_nonneg fun n ↦ ?_
    change 0 ≤ RCLike.re ⟪x n, ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) • x n⟫_ℂ
    rw [inner_smul_right]
    change 0 ≤ (((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * ⟪x n, x n⟫_ℂ).re
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹)
      (by simpa using inner_self_nonneg (𝕜 := ℂ) (x := x n))
  let A : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := 1 + D
  let B : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
    (2 : ℝ) • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) + D
  have hA : IsStrictlyPositive A := isStrictlyPositive_add_nonneg isStrictlyPositive_one hD_nonneg
  have hB : IsStrictlyPositive B :=
    isStrictlyPositive_add_nonneg
      (isStrictlyPositive_real_smul (by norm_num) isStrictlyPositive_one) hD_nonneg
  have hne : A ≠ B := by
    intro h
    have h0 := DFunLike.congr_fun h (lp.single 2 (0 : ℕ) (1 : ℂ))
    have hc := congr_arg (fun z : lp (fun _ : ℕ ↦ ℂ) 2 ↦ z 0) h0
    simp only [A, B, add_apply, one_apply_eq_self, real_smul_eq_coe_smul, smul_apply,
      smul_eq_mul, lp.single_apply_self] at hc
    norm_num at hc
  have hP := isStrictlyPositive_parallelSum hA hB
  have hne0 : parallelSum A B ≠ 0 := fun h0 ↦ by
    have hu : IsUnit (0 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) := h0 ▸ hP.isUnit
    have hmul : (0 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) = 1 := by
      simpa using Ring.mul_inverse_cancel _ hu
    have he0 := congr_arg norm (DFunLike.congr_fun hmul (lp.single 2 (0 : ℕ) (1 : ℂ)))
    simp at he0
  exact ⟨A, B, hA, hB, hne, hP, parallelSum_eq_ringInverse_add hA hB,
    two_smul_parallelSum_le_half_smul_add hA hB, hne0⟩

end ParallelSumWitnesses

end ContinuousLinearMap
