module

public import PaperLib.Analysis.PositiveDefinite.Aronszajn
public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Mercer Sequence Kernels and Stable Sequence Reproducing Kernel Hilbert Spaces

Foundational theory of real Mercer sequence kernels on `ℕ`, their canonical reproducing kernel
Hilbert spaces (RKHS), and Chen's `ℓ¹` stability characterization:

1. **Mercer sequence kernels** (`RKHS.IsMercerKernel`): nonzero positive-semidefinite kernels
   `K : ℕ → ℕ → ℝ`, with symmetry, diagonal nonnegativity, Cauchy–Schwarz inequality, and
   existence of a strictly positive diagonal entry.
2. **Kernel sections and sequence RKHSs** (`RKHS.kernelSection`, `RKHS.IsSeqRKHS`,
   `RKHS.seqKerFun`): reproducing sections `K t ·`, scalar sequence RKHS predicate
   `RKHS.kernel H s t 1 = K s t`, reproducing kernel elements, evaluation bound, and density.
3. **Canonical sequence RKHS and isometric uniqueness** (`RKHS.seqKernelOp`, `RKHS.SeqRKHS`,
   `RKHS.seqRKHSEquiv`): existence via `RKHS.OfKernel` and evaluation-preserving linear
   isometric equivalence for any sequence RKHS with kernel `K`.
4. **Stable sequence kernels and Chen's theorem** (`RKHS.IsStableKernel`,
   `RKHS.isStableKernel_of_summable_norm_row`, `RKHS.isStableKernel_iff_memℓp_one`,
   `RKHS.toLpOneCLM`): equivalence between `ℓ∞ → ℓ¹` kernel stability and `H ⊆ ℓ¹`, together
   with the continuous linear embedding `toLpOneCLM : H →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1`.
5. **Concrete positive and negative witnesses** (`RKHS.geomRankOneKernel`,
   `RKHS.identitySeqKernel`): the geometric rank-one kernel `(1 / 2) ^ (s + t)` (Mercer and
   stable) and the identity kernel `δ_{s, t}` (Mercer and unstable).

## Main declarations

* `RKHS.IsMercerKernel`, `RKHS.isMercerKernel_def`, `RKHS.isMercerKernel_iff`,
  `RKHS.IsMercerKernel.ne_zero`, `RKHS.IsMercerKernel.posSemidef`, `RKHS.IsMercerKernel.symm`,
  `RKHS.IsMercerKernel.diag_nonneg`, `RKHS.IsMercerKernel.sq_le_diag_mul_diag`,
  `RKHS.IsMercerKernel.exists_diag_pos`.
* `RKHS.kernelSection`, `RKHS.kernelSection_def`, `RKHS.kernelSection_apply`.
* `RKHS.IsSeqRKHS`, `RKHS.isSeqRKHS_def`, `RKHS.isSeqRKHS_iff`, `RKHS.seqKerFun`,
  `RKHS.seqKerFun_def`, `RKHS.seqKerFun_apply`, `RKHS.inner_seqKerFun`,
  `RKHS.seqKerFun_inner`, `RKHS.inner_seqKerFun_seqKerFun`, `RKHS.norm_sq_seqKerFun`,
  `RKHS.abs_apply_le_norm_mul_sqrt`, `RKHS.span_seqKerFun_dense`.
* `RKHS.seqKernelOp`, `RKHS.seqKernelOp_apply`, `RKHS.posSemidef_seqKernelOp`, `RKHS.SeqRKHS`,
  `RKHS.instNormedAddCommGroupSeqRKHS`, `RKHS.instInnerProductSpaceSeqRKHS`,
  `RKHS.instCompleteSpaceSeqRKHS`, `RKHS.instRKHSSeqRKHS`, `RKHS.isSeqRKHS_seqRKHS`,
  `RKHS.seqRKHSEquiv`, `RKHS.seqRKHSEquiv_apply`, `RKHS.seqRKHSEquiv_symm_apply`.
* `RKHS.IsStableKernel`, `RKHS.isStableKernel_def`, `RKHS.isStableKernel_iff`,
  `RKHS.isStableKernel_of_summable_norm_row`, `RKHS.isStableKernel_iff_memℓp_one`,
  `RKHS.toLpOneCLM`, `RKHS.toLpOneCLM_apply`.
* `RKHS.geomRankOneKernel`, `RKHS.geomRankOneKernel_def`, `RKHS.geomRankOneKernel_apply`,
  `RKHS.isMercerKernel_geomRankOneKernel`, `RKHS.isStableKernel_geomRankOneKernel`,
  `RKHS.identitySeqKernel`, `RKHS.identitySeqKernel_def`, `RKHS.identitySeqKernel_apply`,
  `RKHS.isMercerKernel_identitySeqKernel`, `RKHS.not_isStableKernel_identitySeqKernel`.

## References

* Mohammad Khosravi, Roy S. Smith, *Regularized Identification with Internal Positivity
  Side-Information*, arXiv:2111.00407 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ENNReal InnerProductSpace

namespace RKHS

/-! ### 1. Mercer Sequence Kernels and Kernel Sections -/

section MercerKernel

/-- A real kernel `K : ℕ → ℕ → ℝ` is a **Mercer sequence kernel** if it is nonzero and
positive semidefinite. -/
def IsMercerKernel (K : ℕ → ℕ → ℝ) : Prop :=
  K ≠ 0 ∧ Matrix.PosSemidef (Matrix.of K)

/-- Unfolding equation for `RKHS.IsMercerKernel`. -/
theorem isMercerKernel_def (K : ℕ → ℕ → ℝ) :
    IsMercerKernel K ↔ K ≠ 0 ∧ Matrix.PosSemidef (Matrix.of K) := Iff.rfl

/-- Definitional equivalence for `RKHS.IsMercerKernel`. -/
@[simp, grind =]
theorem isMercerKernel_iff {K : ℕ → ℕ → ℝ} :
    IsMercerKernel K ↔ K ≠ 0 ∧ Matrix.PosSemidef (Matrix.of K) := Iff.rfl

variable {K : ℕ → ℕ → ℝ}

/-- A Mercer sequence kernel is nonzero. -/
theorem IsMercerKernel.ne_zero (hK : IsMercerKernel K) : K ≠ 0 := hK.1

/-- A Mercer sequence kernel is positive semidefinite as a matrix on `ℕ`. -/
theorem IsMercerKernel.posSemidef (hK : IsMercerKernel K) : Matrix.PosSemidef (Matrix.of K) := hK.2

/-- A Mercer sequence kernel is symmetric: `K s t = K t s`. -/
theorem IsMercerKernel.symm (hK : IsMercerKernel K) (s t : ℕ) : K s t = K t s := by
  simpa using (hK.posSemidef.isHermitian.apply s t).symm

/-- Diagonal entries of a Mercer sequence kernel are nonnegative. -/
theorem IsMercerKernel.diag_nonneg (hK : IsMercerKernel K) (t : ℕ) : 0 ≤ K t t := by
  simpa using hK.posSemidef.diag_nonneg (i := t)

/-- Cauchy–Schwarz inequality `(K s t) ^ 2 ≤ K s s * K t t` for a Mercer sequence kernel. -/
theorem IsMercerKernel.sq_le_diag_mul_diag (hK : IsMercerKernel K) (s t : ℕ) :
    (K s t) ^ 2 ≤ K s s * K t t := by
  simpa [RCLike.normSq_apply, sq] using hK.posSemidef.normSq_le s t

/-- Every Mercer sequence kernel has at least one strictly positive diagonal entry. -/
theorem IsMercerKernel.exists_diag_pos (hK : IsMercerKernel K) : ∃ t, 0 < K t t := by
  by_contra h
  push Not at h
  have hdiag : ∀ t, K t t = 0 := fun t ↦ le_antisymm (h t) (hK.diag_nonneg t)
  have hzero : K = 0 := by
    ext s t
    have hsq : (K s t) ^ 2 ≤ 0 := by simpa [hdiag s, hdiag t] using hK.sq_le_diag_mul_diag s t
    exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
  exact hK.ne_zero hzero

/-- The kernel section `s ↦ K t s` of `K : ℕ → ℕ → ℝ` at index `t : ℕ`. -/
def kernelSection (K : ℕ → ℕ → ℝ) (t : ℕ) : ℕ → ℝ := fun s ↦ K t s

/-- Unfolding equation for `RKHS.kernelSection`. -/
theorem kernelSection_def (K : ℕ → ℕ → ℝ) (t : ℕ) :
    kernelSection K t = fun s ↦ K t s := by rfl

/-- Pointwise evaluation of `RKHS.kernelSection`. -/
@[simp, grind =]
theorem kernelSection_apply (K : ℕ → ℕ → ℝ) (t s : ℕ) :
    kernelSection K t s = K t s := by rfl

end MercerKernel

/-! ### 2. Sequence Reproducing Kernel Hilbert Spaces -/

section SeqRKHSClass

/-- A reproducing kernel Hilbert space `H` on `ℕ → ℝ` is a **sequence RKHS** for `K : ℕ → ℕ → ℝ`
if `RKHS.kernel H s t 1 = K s t` for all `s, t : ℕ`. -/
def IsSeqRKHS (K : ℕ → ℕ → ℝ) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℕ ℝ] : Prop :=
  ∀ s t : ℕ, RKHS.kernel H s t 1 = K s t

/-- Unfolding equation for `RKHS.IsSeqRKHS`. -/
theorem isSeqRKHS_def (K : ℕ → ℕ → ℝ) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℕ ℝ] :
    IsSeqRKHS K H ↔ ∀ s t : ℕ, RKHS.kernel H s t 1 = K s t := Iff.rfl

/-- Definitional equivalence for `RKHS.IsSeqRKHS`. -/
@[simp, grind =]
theorem isSeqRKHS_iff {K : ℕ → ℕ → ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℕ ℝ] :
    IsSeqRKHS K H ↔ ∀ s t : ℕ, RKHS.kernel H s t 1 = K s t := Iff.rfl

private lemma isSeqRKHS_symm {K : ℕ → ℕ → ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ]
    (hK : IsSeqRKHS K H) (s t : ℕ) : K s t = K t s := by
  have hpsd := (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq hK).1
  simpa using (hpsd.isHermitian.apply s t).symm

/-- Canonical reproducing kernel vector `RKHS.kerFun H t 1` at index `t : ℕ` in a sequence RKHS
`H` over `ℕ → ℝ`. -/
noncomputable def seqKerFun (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℕ ℝ] (t : ℕ) : H :=
  RKHS.kerFun H t 1

/-- Unfolding equation for `RKHS.seqKerFun`. -/
theorem seqKerFun_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H ℕ ℝ] (t : ℕ) :
    seqKerFun H t = RKHS.kerFun H t 1 := by rfl

/-- Pointwise evaluation of the reproducing kernel element `seqKerFun H t` recovers `K t s`. -/
@[simp]
theorem seqKerFun_apply {K : ℕ → ℕ → ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ]
    (hK : IsSeqRKHS K H) (t s : ℕ) :
    seqKerFun H t s = K t s := by
  rw [seqKerFun_def, RKHS.kerFun_apply, hK s t, isSeqRKHS_symm hK s t]

/-- Reproducing property on the right: `⟪g, seqKerFun H t⟫_ℝ = g t`. -/
@[simp]
theorem inner_seqKerFun {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℕ ℝ] (g : H) (t : ℕ) :
    ⟪g, seqKerFun H t⟫_ℝ = g t := by
  simp [seqKerFun_def]

/-- Reproducing property on the left: `⟪seqKerFun H t, g⟫_ℝ = g t`. -/
@[simp]
theorem seqKerFun_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℕ ℝ] (t : ℕ) (g : H) :
    ⟪seqKerFun H t, g⟫_ℝ = g t := by
  simp [seqKerFun_def]

/-- Reproducing inner product between two kernel elements `seqKerFun H s` and `seqKerFun H t`. -/
theorem inner_seqKerFun_seqKerFun {K : ℕ → ℕ → ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ]
    (hK : IsSeqRKHS K H) (s t : ℕ) :
    ⟪seqKerFun H s, seqKerFun H t⟫_ℝ = K s t := by
  rw [inner_seqKerFun, seqKerFun_apply hK s t]

/-- Squared norm of a reproducing kernel element `seqKerFun H t`. -/
theorem norm_sq_seqKerFun {K : ℕ → ℕ → ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ]
    (hK : IsSeqRKHS K H) (t : ℕ) :
    ‖seqKerFun H t‖ ^ 2 = K t t := by
  rw [← real_inner_self_eq_norm_sq, inner_seqKerFun_seqKerFun hK]

/-- Pointwise evaluation bound `|g t| ≤ ‖g‖ * Real.sqrt (K t t)` in a sequence RKHS for `K`. -/
theorem abs_apply_le_norm_mul_sqrt {K : ℕ → ℕ → ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ]
    (hK : IsSeqRKHS K H) (g : H) (t : ℕ) :
    |g t| ≤ ‖g‖ * Real.sqrt (K t t) := by
  have hnorm : ‖seqKerFun H t‖ = Real.sqrt (K t t) := by
    rw [← norm_sq_seqKerFun hK t, Real.sqrt_sq (norm_nonneg _)]
  have hle : ‖⟪g, seqKerFun H t⟫_ℝ‖ ≤ ‖g‖ * ‖seqKerFun H t‖ :=
    norm_inner_le_norm (𝕜 := ℝ) g (seqKerFun H t)
  rw [Real.norm_eq_abs, inner_seqKerFun, hnorm] at hle
  exact hle

/-- The linear span of the reproducing kernel elements `seqKerFun H t` is dense in `H`. -/
theorem span_seqKerFun_dense (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℕ ℝ] :
    (Submodule.span ℝ (Set.range (seqKerFun H))).topologicalClosure = ⊤ := by
  have hsub : Submodule.span ℝ {RKHS.kerFun H t c | (t : ℕ) (c : ℝ)} ≤
      Submodule.span ℝ (Set.range (seqKerFun H)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨t, c, rfl⟩
    have hsmul : RKHS.kerFun H t c = c • seqKerFun H t := by
      rw [seqKerFun_def, ← map_smul, smul_eq_mul, mul_one]
    rw [hsmul]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨t, rfl⟩)
  exact top_unique (RKHS.kerFun_dense H ▸ Submodule.topologicalClosure_mono hsub)

end SeqRKHSClass

/-! ### 3. Canonical Sequence RKHS and Isometric Uniqueness -/

section CanonicalSeqRKHS

/-- Operator-valued kernel on `ℕ` associated with `K : ℕ → ℕ → ℝ`, sending `(s, t)` to left
multiplication by `K s t` on `ℝ`. -/
noncomputable def seqKernelOp (K : ℕ → ℕ → ℝ) : Matrix ℕ ℕ (ℝ →L[ℝ] ℝ) :=
  TauCeti.positiveDefiniteKernelOperator K

/-- Evaluation of `RKHS.seqKernelOp K` at `(s, t)` and `x : ℝ`. -/
@[simp, grind =]
theorem seqKernelOp_apply (K : ℕ → ℕ → ℝ) (s t : ℕ) (x : ℝ) :
    seqKernelOp K s t x = K s t * x := by
  rw [seqKernelOp, TauCeti.positiveDefiniteKernelOperator_apply]

/-- Positive semidefiniteness of `seqKernelOp K` for any positive-semidefinite sequence kernel
`K : ℕ → ℕ → ℝ`. -/
theorem posSemidef_seqKernelOp {K : ℕ → ℕ → ℝ} (hK : Matrix.PosSemidef (Matrix.of K)) :
    (seqKernelOp K).PosSemidef := by
  rw [seqKernelOp]
  exact TauCeti.posSemidef_positiveDefiniteKernelOperator hK

/-- Canonical reproducing kernel Hilbert space on `ℕ → ℝ` generated by a positive-semidefinite
sequence kernel `K : ℕ → ℕ → ℝ`. -/
noncomputable abbrev SeqRKHS (K : ℕ → ℕ → ℝ) (hK : Matrix.PosSemidef (Matrix.of K)) :=
  let : Fact (seqKernelOp K).PosSemidef := ⟨posSemidef_seqKernelOp hK⟩
  RKHS.OfKernel (seqKernelOp K)

/-- `NormedAddCommGroup` structure on `SeqRKHS K hK`. -/
noncomputable instance instNormedAddCommGroupSeqRKHS (K : ℕ → ℕ → ℝ)
    (hK : Matrix.PosSemidef (Matrix.of K)) :
    NormedAddCommGroup (SeqRKHS K hK) :=
  let : Fact (seqKernelOp K).PosSemidef := ⟨posSemidef_seqKernelOp hK⟩
  inferInstanceAs (NormedAddCommGroup (RKHS.OfKernel (seqKernelOp K)))

/-- `InnerProductSpace ℝ` structure on `SeqRKHS K hK`. -/
noncomputable instance instInnerProductSpaceSeqRKHS (K : ℕ → ℕ → ℝ)
    (hK : Matrix.PosSemidef (Matrix.of K)) :
    InnerProductSpace ℝ (SeqRKHS K hK) :=
  let : Fact (seqKernelOp K).PosSemidef := ⟨posSemidef_seqKernelOp hK⟩
  inferInstanceAs (InnerProductSpace ℝ (RKHS.OfKernel (seqKernelOp K)))

/-- Completeness of `SeqRKHS K hK`. -/
noncomputable instance instCompleteSpaceSeqRKHS (K : ℕ → ℕ → ℝ)
    (hK : Matrix.PosSemidef (Matrix.of K)) :
    CompleteSpace (SeqRKHS K hK) :=
  let : Fact (seqKernelOp K).PosSemidef := ⟨posSemidef_seqKernelOp hK⟩
  inferInstanceAs (CompleteSpace (RKHS.OfKernel (seqKernelOp K)))

/-- Reproducing kernel Hilbert space structure on `SeqRKHS K hK` over `ℕ → ℝ`. -/
noncomputable instance instRKHSSeqRKHS (K : ℕ → ℕ → ℝ)
    (hK : Matrix.PosSemidef (Matrix.of K)) :
    RKHS ℝ (SeqRKHS K hK) ℕ ℝ :=
  let : Fact (seqKernelOp K).PosSemidef := ⟨posSemidef_seqKernelOp hK⟩
  inferInstanceAs (RKHS ℝ (RKHS.OfKernel (seqKernelOp K)) ℕ ℝ)

/-- The canonical space `SeqRKHS K hK` is a sequence RKHS for `K`. -/
theorem isSeqRKHS_seqRKHS {K : ℕ → ℕ → ℝ} (hK : Matrix.PosSemidef (Matrix.of K)) :
    IsSeqRKHS K (SeqRKHS K hK) := by
  intro s t
  let : Fact (seqKernelOp K).PosSemidef := ⟨posSemidef_seqKernelOp hK⟩
  rw [RKHS.OfKernel.kernel_ofKernel]
  simp

/-- Isometric uniqueness of sequence RKHSs: any sequence RKHS `H` for `K` admits a
function-preserving linear isometric equivalence onto `SeqRKHS K hK`. -/
noncomputable def seqRKHSEquiv {K : ℕ → ℕ → ℝ} (hK : Matrix.PosSemidef (Matrix.of K))
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H ℕ ℝ] (hKH : IsSeqRKHS K H) :
    H ≃ₗᵢ[ℝ] SeqRKHS K hK :=
  RKHS.equiv (H := H) (H' := SeqRKHS K hK) (by
    refine Matrix.ext fun s t ↦ ContinuousLinearMap.ext fun x ↦ ?_
    have hx : x = x • (1 : ℝ) := by simp
    rw [hx, map_smul, map_smul, hKH s t, isSeqRKHS_seqRKHS hK s t])

/-- `seqRKHSEquiv` preserves pointwise evaluation on `ℕ`. -/
@[simp]
theorem seqRKHSEquiv_apply {K : ℕ → ℕ → ℝ} (hK : Matrix.PosSemidef (Matrix.of K))
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H ℕ ℝ] (hKH : IsSeqRKHS K H) (f : H) (t : ℕ) :
    seqRKHSEquiv hK hKH f t = f t :=
  congrFun (RKHS.coe_equiv _ f) t

/-- The inverse of `seqRKHSEquiv` preserves pointwise evaluation on `ℕ`. -/
@[simp]
theorem seqRKHSEquiv_symm_apply {K : ℕ → ℕ → ℝ} (hK : Matrix.PosSemidef (Matrix.of K))
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H ℕ ℝ] (hKH : IsSeqRKHS K H) (f : SeqRKHS K hK) (t : ℕ) :
    (seqRKHSEquiv hK hKH).symm f t = f t := by
  rw [← seqRKHSEquiv_apply hK hKH ((seqRKHSEquiv hK hKH).symm f) t]
  simp

end CanonicalSeqRKHS

/-! ### 4. Stable Sequence Kernels and Chen's Theorem -/

section StableKernel

/-- A real kernel `K : ℕ → ℕ → ℝ` is **stable** if its associated series operator maps
`ℓ^∞(ℕ, ℝ)` into `ℓ^1(ℕ, ℝ)`, with explicit summability of every row series `∑' s, u s * K t s`. -/
def IsStableKernel (K : ℕ → ℕ → ℝ) : Prop :=
  ∀ u : ℕ → ℝ, BddAbove (Set.range (fun s ↦ |u s|)) →
    (∀ t, Summable (fun s ↦ u s * K t s)) ∧ Summable (fun t ↦ |∑' s, u s * K t s|)

/-- Unfolding equation for `RKHS.IsStableKernel`. -/
theorem isStableKernel_def (K : ℕ → ℕ → ℝ) :
    IsStableKernel K ↔
      ∀ u : ℕ → ℝ, BddAbove (Set.range (fun s ↦ |u s|)) →
        (∀ t, Summable (fun s ↦ u s * K t s)) ∧ Summable (fun t ↦ |∑' s, u s * K t s|) :=
  Iff.rfl

/-- Definitional equivalence for `RKHS.IsStableKernel`. -/
@[simp, grind =]
theorem isStableKernel_iff {K : ℕ → ℕ → ℝ} :
    IsStableKernel K ↔
      ∀ u : ℕ → ℝ, BddAbove (Set.range (fun s ↦ |u s|)) →
        (∀ t, Summable (fun s ↦ u s * K t s)) ∧ Summable (fun t ↦ |∑' s, u s * K t s|) :=
  Iff.rfl

private lemma summable_abs_mul_of_bddAbove {u v : ℕ → ℝ}
    (hu : BddAbove (Set.range (fun s ↦ |u s|))) (hv : Summable (fun s ↦ |v s|)) :
    Summable (fun s ↦ u s * v s) := by
  obtain ⟨B, hB⟩ := hu
  refine Summable.of_norm_bounded (hv.mul_left B) fun s ↦ ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (hB ⟨s, rfl⟩) (abs_nonneg (v s))

private lemma abs_tsum_mul_le_of_bddAbove {u v : ℕ → ℝ} {B : ℝ}
    (hu : ∀ s, |u s| ≤ B) (hv : Summable (fun s ↦ |v s|)) :
    |∑' s, u s * v s| ≤ B * ∑' s, |v s| := by
  have huv : Summable (fun s ↦ u s * v s) :=
    summable_abs_mul_of_bddAbove ⟨B, by rintro _ ⟨s, rfl⟩; exact hu s⟩ hv
  have h1 : |∑' s, u s * v s| ≤ ∑' s, |u s * v s| := by
    have hnorm := norm_tsum_le_tsum_norm huv.norm
    simp_rw [Real.norm_eq_abs] at hnorm
    exact hnorm
  have h2 : ∑' s, |u s * v s| ≤ ∑' s, B * |v s| := by
    refine huv.abs.tsum_le_tsum (fun s ↦ ?_) (hv.mul_left B)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hu s) (abs_nonneg (v s))
  exact h1.trans (h2.trans_eq tsum_mul_left)

/-- Sufficient Schur row-sum condition for kernel stability: if every row `s ↦ K t s` is
absolutely summable and the row `ℓ¹` norms `t ↦ ∑' s, |K t s|` are summable, then `K` is
stable. -/
theorem isStableKernel_of_summable_norm_row {K : ℕ → ℕ → ℝ}
    (hrow : (∀ t, Summable (fun s ↦ |K t s|)) ∧ Summable (fun t ↦ ∑' s, |K t s|)) :
    IsStableKernel K := by
  intro u hu
  obtain ⟨B, hB⟩ := hu
  have hB' : ∀ s, |u s| ≤ B := fun s ↦ hB ⟨s, rfl⟩
  refine ⟨fun t ↦ summable_abs_mul_of_bddAbove ⟨B, hB⟩ (hrow.1 t), ?_⟩
  exact Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
    (fun t ↦ abs_tsum_mul_le_of_bddAbove hB' (hrow.1 t)) (hrow.2.mul_left B)

private lemma memℓp_one_iff_summable_abs {f : ℕ → ℝ} :
    Memℓp f 1 ↔ Summable (fun t ↦ |f t|) := by
  have hp : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by norm_num
  simp [memℓp_gen_iff hp, Real.norm_eq_abs]

private lemma norm_lp_one_eq_tsum_abs (f : lp (fun _ : ℕ ↦ ℝ) 1) :
    ‖f‖ = ∑' t, |f t| := by
  have hp : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by norm_num
  simp [lp.norm_eq_tsum_rpow hp, Real.norm_eq_abs]

private lemma summable_abs_row_of_isStableKernel {K : ℕ → ℕ → ℝ} (hstab : IsStableKernel K)
    (t : ℕ) : Summable (fun s ↦ |K t s|) := by
  let σ : ℕ → ℝ := fun s ↦ if 0 ≤ K t s then 1 else -1
  have hσ : BddAbove (Set.range (fun s ↦ |σ s|)) := ⟨1, by
    rintro _ ⟨s, rfl⟩
    dsimp [σ]
    split_ifs <;> norm_num⟩
  have hsum := (hstab σ hσ).1 t
  have heq : (fun s ↦ σ s * K t s) = fun s ↦ |K t s| := by
    ext s
    dsimp [σ]
    split_ifs with h
    · simp [abs_of_nonneg h]
    · simp [abs_of_neg (lt_of_not_ge h)]
  rwa [heq] at hsum

private noncomputable def kernelSeriesCLM {K : ℕ → ℕ → ℝ} (hstab : IsStableKernel K) :
    lp (fun _ : ℕ ↦ ℝ) ∞ →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1 := by
  have hrow : ∀ t, Summable (fun s ↦ |K t s|) := summable_abs_row_of_isStableKernel hstab
  let T : lp (fun _ : ℕ ↦ ℝ) ∞ →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 1 :=
    { toFun := fun u ↦ ⟨fun t ↦ ∑' s, u s * K t s,
        memℓp_one_iff_summable_abs.mpr (hstab (⇑u) (memℓp_infty_iff.mp (lp.memℓp u))).2⟩
      map_add' := fun u v ↦ by
        ext t
        have hu := (hstab (⇑u) (memℓp_infty_iff.mp (lp.memℓp u))).1 t
        have hv := (hstab (⇑v) (memℓp_infty_iff.mp (lp.memℓp v))).1 t
        simp only [FunLike.coe_add, Pi.add_apply, add_mul]
        exact hu.tsum_add hv
      map_smul' := fun c u ↦ by
        ext t
        have hu := (hstab (⇑u) (memℓp_infty_iff.mp (lp.memℓp u))).1 t
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc]
        exact hu.tsum_const_smul c }
  have hclosed : IsClosed (T.graph : Set (lp (fun _ : ℕ ↦ ℝ) ∞ × lp (fun _ : ℕ ↦ ℝ) 1)) := by
    have hgraph : (T.graph : Set (lp (fun _ : ℕ ↦ ℝ) ∞ × lp (fun _ : ℕ ↦ ℝ) 1)) =
        ⋂ t : ℕ, {p | p.2 t = T p.1 t} := by
      ext ⟨u, w⟩
      simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      exact ⟨fun h t ↦ by rw [h], fun h ↦ lp.ext (funext fun t ↦ h t)⟩
    rw [hgraph]
    refine isClosed_iInter fun t ↦ isClosed_eq
      ((lp.lipschitzWith_one_eval 1 t).continuous.comp continuous_snd) ?_
    have hlip : LipschitzWith ⟨∑' s, |K t s|, tsum_nonneg fun _ ↦ abs_nonneg _⟩
        (fun u : lp (fun _ : ℕ ↦ ℝ) ∞ ↦ T u t) := by
      refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
      have hsub : T u t - T v t = ∑' s, (u - v) s * K t s := by
        rw [← Pi.sub_apply, ← FunLike.coe_sub, ← map_sub T u v]
        rfl
      have hbd : ∀ s, |(u - v) s| ≤ ‖u - v‖ := fun s ↦ by
        simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero (u - v) s
      rw [Real.dist_eq, hsub, dist_eq_norm, mul_comm]
      exact abs_tsum_mul_le_of_bddAbove hbd (hrow t)
    exact hlip.continuous.comp continuous_fst
  exact ContinuousLinearMap.ofIsClosedGraph hclosed

private lemma kernelSeriesCLM_apply {K : ℕ → ℕ → ℝ} (hstab : IsStableKernel K)
    (u : lp (fun _ : ℕ ↦ ℝ) ∞) (t : ℕ) :
    kernelSeriesCLM hstab u t = ∑' s, u s * K t s := rfl

private lemma memℓp_one_of_isStableKernel {K : ℕ → ℕ → ℝ} (hK : IsMercerKernel K)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H ℕ ℝ] (hKH : IsSeqRKHS K H) (hstab : IsStableKernel K) (g : H) :
    Memℓp (g : ℕ → ℝ) 1 := by
  rw [memℓp_one_iff_summable_abs]
  let T := kernelSeriesCLM hstab
  refine summable_of_sum_range_le (fun _ ↦ abs_nonneg _) (c := ‖g‖ * Real.sqrt ‖T‖) fun N ↦ ?_
  let u_fn : ℕ → ℝ := fun t ↦ if t < N then (if 0 ≤ g t then 1 else -1) else 0
  have hu_le : ∀ t, |u_fn t| ≤ 1 := fun t ↦ by
    dsimp [u_fn]
    split_ifs <;> norm_num
  let u : lp (fun _ : ℕ ↦ ℝ) ∞ := ⟨u_fn, memℓp_infty ⟨1, by rintro _ ⟨t, rfl⟩; exact hu_le t⟩⟩
  have hu_norm : ‖u‖ ≤ 1 := lp.norm_le_of_forall_le zero_le_one fun t ↦ by
    simpa [Real.norm_eq_abs, u] using hu_le t
  let v : H := ∑ t ∈ Finset.range N, u t • seqKerFun H t
  have hT_row (t : ℕ) : T u t = ∑ s ∈ Finset.range N, u s * K t s := by
    rw [kernelSeriesCLM_apply]
    refine tsum_eq_sum fun s hs ↦ ?_
    rw [Finset.mem_range, not_lt] at hs
    simp [u, u_fn, not_lt.mpr hs]
  have hv_sq : ‖v‖ ^ 2 ≤ ‖T‖ := by
    have hinner_v : ‖v‖ ^ 2 = ∑ t ∈ Finset.range N, u t * T u t := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [v, sum_inner, inner_sum, inner_smul_left, inner_smul_right, conj_trivial]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [hT_row t]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [inner_seqKerFun_seqKerFun hKH s t, hK.symm s t]
    have hsum_le : ∑ t ∈ Finset.range N, u t * T u t ≤ ∑ t ∈ Finset.range N, |T u t| := by
      refine Finset.sum_le_sum fun t _ ↦ ?_
      calc u t * T u t ≤ |u t * T u t| := le_abs_self _
        _ = |u t| * |T u t| := abs_mul _ _
        _ ≤ 1 * |T u t| := mul_le_mul_of_nonneg_right (hu_le t) (abs_nonneg _)
        _ = |T u t| := one_mul _
    calc ‖v‖ ^ 2 = ∑ t ∈ Finset.range N, u t * T u t := hinner_v
      _ ≤ ∑ t ∈ Finset.range N, |T u t| := hsum_le
      _ ≤ ‖T u‖ := by
          rw [norm_lp_one_eq_tsum_abs]
          exact Summable.sum_le_tsum (Finset.range N) (fun _ _ ↦ abs_nonneg _)
            (memℓp_one_iff_summable_abs.mp (lp.memℓp (T u)))
      _ ≤ ‖T‖ * ‖u‖ := T.le_opNorm u
      _ ≤ ‖T‖ * 1 := mul_le_mul_of_nonneg_left hu_norm (norm_nonneg T)
      _ = ‖T‖ := mul_one _
  have hv_norm : ‖v‖ ≤ Real.sqrt ‖T‖ := by
    simpa [Real.sqrt_sq (norm_nonneg v)] using Real.sqrt_le_sqrt hv_sq
  have hgv : ∑ t ∈ Finset.range N, |g t| = ⟪g, v⟫_ℝ := by
    simp only [v, inner_sum, inner_smul_right, inner_seqKerFun]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [Finset.mem_range] at ht
    dsimp [u, u_fn]
    rw [ite_eq_left ht]
    split_ifs with hg
    · simp [abs_of_nonneg hg]
    · simp [abs_of_neg (lt_of_not_ge hg)]
  calc ∑ t ∈ Finset.range N, |g t| = ⟪g, v⟫_ℝ := hgv
    _ ≤ ‖g‖ * ‖v‖ := real_inner_le_norm g v
    _ ≤ ‖g‖ * Real.sqrt ‖T‖ := mul_le_mul_of_nonneg_left hv_norm (norm_nonneg g)

private lemma isClosed_graph_lpOneIncl (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RKHS ℝ H ℕ ℝ]
    (hmem : ∀ g : H, Memℓp (g : ℕ → ℝ) 1) :
    let L : H →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 1 :=
      { toFun := fun g ↦ ⟨⇑g, hmem g⟩
        map_add' := fun _ _ ↦ by
          ext t
          simp only [FunLike.coe_add, lp.coe_mk, RKHS.coe_add, Pi.add_apply]
        map_smul' := fun _ _ ↦ by
          ext t
          simp only [FunLike.coe_smul, lp.coe_mk, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul,
            RingHom.id_apply] }
    IsClosed (L.graph : Set (H × lp (fun _ : ℕ ↦ ℝ) 1)) := by
  intro L
  have hgraph : (L.graph : Set (H × lp (fun _ : ℕ ↦ ℝ) 1)) =
      ⋂ t : ℕ, {p | p.2 t = p.1 t} := by
    ext ⟨g, w⟩
    simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h t ↦ by rw [h]; rfl, fun h ↦ lp.ext (funext fun t ↦ h t)⟩
  rw [hgraph]
  exact isClosed_iInter fun t ↦ isClosed_eq
    ((lp.lipschitzWith_one_eval 1 t).continuous.comp continuous_snd)
    ((RKHS.continuous_eval_const t).comp continuous_fst)

private lemma isStableKernel_of_memℓp_one {K : ℕ → ℕ → ℝ} (hK : IsMercerKernel K)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H ℕ ℝ] (hKH : IsSeqRKHS K H) (hmem : ∀ g : H, Memℓp (g : ℕ → ℝ) 1) :
    IsStableKernel K := by
  let ι : H →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1 :=
    ContinuousLinearMap.ofIsClosedGraph (isClosed_graph_lpOneIncl H hmem)
  have hι_apply (g : H) (t : ℕ) : ι g t = g t := rfl
  intro u hu
  obtain ⟨B, hB⟩ := hu
  have hB_nonneg : 0 ≤ B := (abs_nonneg (u 0)).trans (hB ⟨0, rfl⟩)
  have hB' : ∀ s, |u s| ≤ B := fun s ↦ hB ⟨s, rfl⟩
  let φ_lin : H →ₗ[ℝ] ℝ :=
    { toFun := fun g ↦ ∑' s, u s * g s
      map_add' := fun g₁ g₂ ↦ by
        have h₁ := summable_abs_mul_of_bddAbove ⟨B, hB⟩ (memℓp_one_iff_summable_abs.mp (hmem g₁))
        have h₂ := summable_abs_mul_of_bddAbove ⟨B, hB⟩ (memℓp_one_iff_summable_abs.mp (hmem g₂))
        simp only [RKHS.coe_add, Pi.add_apply, mul_add]
        exact h₁.tsum_add h₂
      map_smul' := fun c g ↦ by
        have hg := summable_abs_mul_of_bddAbove ⟨B, hB⟩ (memℓp_one_iff_summable_abs.mp (hmem g))
        simp only [RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        simp_rw [mul_left_comm _ c]
        exact hg.tsum_const_smul c }
  let φ : H →L[ℝ] ℝ := φ_lin.mkContinuous (B * ‖ι‖) fun g ↦ by
    have hg := memℓp_one_iff_summable_abs.mp (hmem g)
    rw [Real.norm_eq_abs]
    calc |∑' s, u s * g s|
        ≤ B * ∑' s, |g s| := abs_tsum_mul_le_of_bddAbove hB' hg
      _ = B * ‖ι g‖ := by rw [norm_lp_one_eq_tsum_abs]; simp [hι_apply]
      _ ≤ B * (‖ι‖ * ‖g‖) := mul_le_mul_of_nonneg_left (ι.le_opNorm g) hB_nonneg
      _ = (B * ‖ι‖) * ‖g‖ := (mul_assoc _ _ _).symm
  let w : H := (InnerProductSpace.toDual ℝ H).symm φ
  have hw_eq (t : ℕ) : w t = ∑' s, u s * K t s := by
    have h1 : ⟪w, seqKerFun H t⟫_ℝ = φ (seqKerFun H t) :=
      InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := H)
    rw [inner_seqKerFun] at h1
    refine h1.trans ?_
    refine tsum_congr fun s ↦ ?_
    rw [seqKerFun_def, RKHS.kerFun_apply, hKH s t, hK.symm s t]
  refine ⟨fun t ↦ ?_, ?_⟩
  · have hsum := summable_abs_mul_of_bddAbove ⟨B, hB⟩
      (memℓp_one_iff_summable_abs.mp (hmem (seqKerFun H t)))
    refine hsum.congr fun s ↦ ?_
    rw [seqKerFun_def, RKHS.kerFun_apply, hKH s t, hK.symm s t]
  · have hw_sum : Summable (fun t ↦ |w t|) := memℓp_one_iff_summable_abs.mp (hmem w)
    exact hw_sum.congr fun t ↦ by rw [hw_eq t]

/-- **Chen's stability characterization**: for a Mercer sequence kernel `K` and any sequence RKHS
`H` for `K`, every function in `H` lies in `ℓ^1(ℕ, ℝ)` if and only if `K` is stable. -/
theorem isStableKernel_iff_memℓp_one {K : ℕ → ℕ → ℝ} (hK : IsMercerKernel K)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H ℕ ℝ] (hKH : IsSeqRKHS K H) :
    (∀ g : H, Memℓp (g : ℕ → ℝ) 1) ↔ IsStableKernel K :=
  ⟨isStableKernel_of_memℓp_one hK hKH, memℓp_one_of_isStableKernel hK hKH⟩

/-- Continuous linear embedding of a sequence RKHS `H` into `lp (fun _ : ℕ ↦ ℝ) 1` when its
kernel `K` is stable. -/
noncomputable def toLpOneCLM {K : ℕ → ℕ → ℝ} (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ]
    (hKH : IsSeqRKHS K H) (hstab : IsStableKernel K) :
    H →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1 :=
  have hmem : ∀ g : H, Memℓp (g : ℕ → ℝ) 1 := fun g ↦ by
    by_cases h0 : K = 0
    · subst h0
      have hg0 : g = 0 := RKHS.ext fun t ↦ by
        have hnorm : ‖seqKerFun H t‖ ^ 2 = 0 := norm_sq_seqKerFun hKH t
        have hker0 : seqKerFun H t = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
        rw [← inner_seqKerFun g t, hker0, inner_zero_right, RKHS.coe_zero, Pi.zero_apply]
      subst hg0
      have hp : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by norm_num
      rw [memℓp_gen_iff hp]
      simp
    · exact (isStableKernel_iff_memℓp_one
        ⟨h0, (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq hKH).1⟩ hKH).mpr hstab g
  let L : H →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 1 :=
    { toFun := fun g ↦ ⟨⇑g, hmem g⟩
      map_add' := fun _ _ ↦ by
        ext t
        simp only [FunLike.coe_add, lp.coe_mk, RKHS.coe_add, Pi.add_apply]
      map_smul' := fun _ _ ↦ by
        ext t
        simp only [FunLike.coe_smul, lp.coe_mk, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply] }
  have hclosed : IsClosed (L.graph : Set (H × lp (fun _ : ℕ ↦ ℝ) 1)) := by
    have hgraph : (L.graph : Set (H × lp (fun _ : ℕ ↦ ℝ) 1)) =
        ⋂ t : ℕ, {p | p.2 t = p.1 t} := by
      ext ⟨g, w⟩
      simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      exact ⟨fun h t ↦ by rw [h]; rfl, fun h ↦ lp.ext (funext fun t ↦ h t)⟩
    rw [hgraph]
    exact isClosed_iInter fun t ↦ isClosed_eq
      ((lp.lipschitzWith_one_eval 1 t).continuous.comp continuous_snd)
      ((RKHS.continuous_eval_const t).comp continuous_fst)
  ContinuousLinearMap.ofIsClosedGraph hclosed

/-- Coordinate evaluation of `RKHS.toLpOneCLM`. -/
@[simp]
theorem toLpOneCLM_apply {K : ℕ → ℕ → ℝ} (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ]
    (hKH : IsSeqRKHS K H) (hstab : IsStableKernel K) (g : H) (t : ℕ) :
    toLpOneCLM H hKH hstab g t = g t := rfl

end StableKernel

/-! ### 5. Concrete Positive and Negative Witnesses -/

section Witnesses

/-- Geometric rank-one sequence kernel `K(s, t) = (1 / 2) ^ (s + t)` on `ℕ`. -/
noncomputable def geomRankOneKernel (s t : ℕ) : ℝ := (1 / 2 : ℝ) ^ (s + t)

/-- Unfolding equation for `RKHS.geomRankOneKernel`. -/
theorem geomRankOneKernel_def (s t : ℕ) :
    geomRankOneKernel s t = (1 / 2 : ℝ) ^ (s + t) := by rfl

/-- Evaluation formula for `RKHS.geomRankOneKernel`. -/
@[simp, grind =]
theorem geomRankOneKernel_apply (s t : ℕ) :
    geomRankOneKernel s t = (1 / 2 : ℝ) ^ (s + t) := by rfl

/-- `geomRankOneKernel` is a Mercer sequence kernel. -/
theorem isMercerKernel_geomRankOneKernel : IsMercerKernel geomRankOneKernel := by
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · have hval : geomRankOneKernel 0 0 = 0 := congrFun (congrFun h0 0) 0
    norm_num [geomRankOneKernel] at hval
  · let v : ℕ → ℝ := fun s ↦ (1 / 2 : ℝ) ^ s
    have heq : Matrix.of geomRankOneKernel = Matrix.vecMulVec (star v) v := by
      ext s t
      simp [v, geomRankOneKernel, Matrix.vecMulVec, pow_add]
    rw [heq]
    exact Matrix.posSemidef_vecMulVec_star_self v

/-- `geomRankOneKernel` is a stable sequence kernel. -/
theorem isStableKernel_geomRankOneKernel : IsStableKernel geomRankOneKernel := by
  have hgeom : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hrow : ∀ t : ℕ, Summable (fun s ↦ |geomRankOneKernel t s|) := fun t ↦ by
    have heq : (fun s ↦ |geomRankOneKernel t s|) = fun s ↦ (1 / 2 : ℝ) ^ t * (1 / 2 : ℝ) ^ s := by
      ext s
      rw [geomRankOneKernel_apply, abs_of_nonneg (by positivity), pow_add]
    rw [heq]
    exact hgeom.mul_left ((1 / 2 : ℝ) ^ t)
  refine isStableKernel_of_summable_norm_row ⟨hrow, ?_⟩
  have heq : (fun t ↦ ∑' s, |geomRankOneKernel t s|) =
      fun t ↦ (1 / 2 : ℝ) ^ t * ∑' s, (1 / 2 : ℝ) ^ s := by
    ext t
    have hts : (fun s ↦ |geomRankOneKernel t s|) = fun s ↦ (1 / 2 : ℝ) ^ t * (1 / 2 : ℝ) ^ s := by
      ext s
      rw [geomRankOneKernel_apply, abs_of_nonneg (by positivity), pow_add]
    rw [hts, tsum_mul_left]
  rw [heq]
  exact hgeom.mul_right (∑' s, (1 / 2 : ℝ) ^ s)

/-- Identity (Kronecker delta) sequence kernel `K(s, t) = if s = t then 1 else 0` on `ℕ`. -/
def identitySeqKernel (s t : ℕ) : ℝ := if s = t then 1 else 0

/-- Unfolding equation for `RKHS.identitySeqKernel`. -/
theorem identitySeqKernel_def (s t : ℕ) :
    identitySeqKernel s t = if s = t then 1 else 0 := by rfl

/-- Evaluation formula for `RKHS.identitySeqKernel`. -/
@[simp, grind =]
theorem identitySeqKernel_apply (s t : ℕ) :
    identitySeqKernel s t = if s = t then 1 else 0 := by rfl

/-- `identitySeqKernel` is a Mercer sequence kernel. -/
theorem isMercerKernel_identitySeqKernel : IsMercerKernel identitySeqKernel := by
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · have hval : identitySeqKernel 0 0 = 0 := congrFun (congrFun h0 0) 0
    norm_num [identitySeqKernel] at hval
  · have heq : Matrix.of identitySeqKernel = Matrix.diagonal (fun _ : ℕ ↦ (1 : ℝ)) := by
      ext s t
      simp [identitySeqKernel, Matrix.diagonal_apply]
    rw [heq]
    exact Matrix.PosSemidef.diagonal fun _ ↦ zero_le_one

/-- `identitySeqKernel` is not a stable sequence kernel (witnessed by `u = 1`). -/
theorem not_isStableKernel_identitySeqKernel : ¬ IsStableKernel identitySeqKernel := by
  intro hstab
  have hu : BddAbove (Set.range (fun s : ℕ ↦ |(1 : ℕ → ℝ) s|)) := ⟨1, by
    rintro _ ⟨s, rfl⟩
    norm_num⟩
  have hsum := (hstab 1 hu).2
  have heq : (fun t : ℕ ↦ |∑' s, (1 : ℕ → ℝ) s * identitySeqKernel t s|) = fun _ ↦ (1 : ℝ) := by
    ext t
    have hts : (fun s ↦ (1 : ℕ → ℝ) s * identitySeqKernel t s) =
        fun s ↦ if s = t then (1 : ℝ) else 0 := by
      ext s
      simp [identitySeqKernel, eq_comm]
    rw [hts, tsum_ite_eq t (fun _ : ℕ ↦ (1 : ℝ)), abs_one]
  rw [heq] at hsum
  have htend : Filter.Tendsto (fun _ : ℕ ↦ (1 : ℝ)) Filter.atTop (nhds 0) :=
    hsum.tendsto_atTop_zero
  exact one_ne_zero (tendsto_const_nhds_iff.mp htend)

end Witnesses

end RKHS
