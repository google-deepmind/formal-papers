module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.InnerProductSpace.Parseval

/-!
# Finite Parseval $p$-Frames and Frame Entropies in Normed Spaces

Finite Parseval $p$-frames ($1 \le p < \infty$) for normed spaces `X` and their strong duals
`StrongDual 𝕜 X`, together with their nonvanishing loci, $p$-Shannon entropies, $p$-Rényi
entropies, normalization and upper bounds, orthonormal-basis instances in Hilbert spaces, and the
$\alpha \to 1$ Rényi-to-Shannon limit.

## Main declarations

- `PaperLib.NormedSpace.IsParsevalPFrame`, `PaperLib.NormedSpace.IsDualParsevalPFrame`: finite
  Parseval $p$-frame predicates on `X` and `StrongDual 𝕜 X` with `_iff`, `opNorm_le_one`,
  `norm_le_one`, `sum_norm_div_rpow_eq_one`, and orthonormal-basis instances
  (`isParsevalPFrame_orthonormalBasis`, `isDualParsevalPFrame_orthonormalBasis`).
- `PaperLib.NormedSpace.pFrameNonzeroSet`, `PaperLib.NormedSpace.dualPFrameNonzeroSet`:
  nonvanishing loci `X_f` and `X^*_τ` with membership and scaling lemmas.
- `PaperLib.NormedSpace.pShannonEntropy`, `PaperLib.NormedSpace.dualPShannonEntropy`:
  $p$-Shannon entropies `S_f(x)` and `S_τ(f)`, nonnegativity (`pShannonEntropy_nonneg`), and
  uniform upper bound `pShannonEntropy_le_log_card`.
- `PaperLib.NormedSpace.pRenyiEntropy`, `PaperLib.NormedSpace.dualPRenyiEntropy`:
  $p$-Rényi entropies `R_{f,α}(x)` and `R_{τ,α}(f)`, and the $\alpha \to 1$ limits
  `tendsto_pRenyiEntropy_one` and `tendsto_dualPRenyiEntropy_one`.
- Positive and negative non-vacuity witnesses on `EuclideanSpace ℝ (Fin 2)` and `PiLp 1 (Fin 2)`.

## References

- A. Aldroubi, Q. Sun, and W.-S. Tang, *$p$-Frames and Shift Invariant Subspaces of $L^p$*,
  J. Fourier Anal. Appl. 7 (2001), no. 1, 1–22, `doi:10.1007/s00041-001-0001-2`.
- O. Christensen and D. T. Stoeva, *$p$-Frames in Separable Banach Spaces*, Adv. Comput. Math.
  18 (2003), no. 2–4, 117–126, `doi:10.1023/a:1021364413257`.
- S. Wehner and A. Winter, *Entropic uncertainty relations—a survey*, New J. Phys. 12 (2010),
  025009, `doi:10.1088/1367-2630/12/2/025009`.
* K. Mahesh Krishna, *Functional Deutsch Uncertainty Principle*, arXiv:2309.00266 (2023) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Topology
open scoped BigOperators InnerProductSpace

namespace PaperLib.NormedSpace

open _root_.NormedSpace

/-! ### Finite Parseval $p$-frames on `X` and `X*` -/

section ParsevalPFrameDefs

variable {𝕜 X ι : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [Fintype ι]

/-- A finite family `f : ι → StrongDual 𝕜 X` is a *Parseval $p$-frame* ($1 \le p < \infty$) for
`X` if `1 ≤ p` and `‖x‖ ^ p = ∑ j, ‖f j x‖ ^ p` for every `x : X`. -/
def IsParsevalPFrame (p : ℝ) (f : ι → StrongDual 𝕜 X) : Prop :=
  1 ≤ p ∧ ∀ x : X, ‖x‖ ^ p = ∑ j : ι, ‖f j x‖ ^ p

/-- Characterization of `IsParsevalPFrame`. -/
lemma isParsevalPFrame_iff (p : ℝ) (f : ι → StrongDual 𝕜 X) :
    IsParsevalPFrame p f ↔ 1 ≤ p ∧ ∀ x : X, ‖x‖ ^ p = ∑ j : ι, ‖f j x‖ ^ p := by
  rw [IsParsevalPFrame]

end ParsevalPFrameDefs

section DualParsevalPFrameDefs

variable {X ι : Type*} [NormedAddCommGroup X] [Fintype ι]

/-- A finite family `τ : ι → X` is a *Parseval $p$-frame for `StrongDual 𝕜 X`*
($1 \le p < \infty$) if `1 ≤ p` and `‖f‖ ^ p = ∑ j, ‖f (τ j)‖ ^ p` for every
`f : StrongDual 𝕜 X`. -/
def IsDualParsevalPFrame (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 X] (p : ℝ) (τ : ι → X) : Prop :=
  1 ≤ p ∧ ∀ f : StrongDual 𝕜 X, ‖f‖ ^ p = ∑ j : ι, ‖f (τ j)‖ ^ p

/-- Characterization of `IsDualParsevalPFrame`. -/
lemma isDualParsevalPFrame_iff (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 X] (p : ℝ) (τ : ι → X) :
    IsDualParsevalPFrame 𝕜 p τ ↔
      1 ≤ p ∧ ∀ f : StrongDual 𝕜 X, ‖f‖ ^ p = ∑ j : ι, ‖f (τ j)‖ ^ p := by
  rw [IsDualParsevalPFrame]

end DualParsevalPFrameDefs

section ParsevalPFrameProps

variable {𝕜 X ι : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [Fintype ι]

/-- The exponent of a Parseval $p$-frame satisfies `1 ≤ p`. -/
lemma IsParsevalPFrame.one_le {p : ℝ} {f : ι → StrongDual 𝕜 X} (hf : IsParsevalPFrame p f) :
    1 ≤ p := hf.1

/-- The exponent of a Parseval $p$-frame is strictly positive. -/
lemma IsParsevalPFrame.pos {p : ℝ} {f : ι → StrongDual 𝕜 X} (hf : IsParsevalPFrame p f) :
    0 < p := lt_of_lt_of_le zero_lt_one hf.1

/-- Parseval $p$-frame identity `‖x‖ ^ p = ∑ j, ‖f j x‖ ^ p`. -/
lemma IsParsevalPFrame.norm_rpow_eq_sum {p : ℝ} {f : ι → StrongDual 𝕜 X}
    (hf : IsParsevalPFrame p f) (x : X) :
    ‖x‖ ^ p = ∑ j : ι, ‖f j x‖ ^ p := hf.2 x

/-- Every functional in a Parseval $p$-frame has operator norm at most `1`. -/
theorem IsParsevalPFrame.opNorm_le_one {p : ℝ} {f : ι → StrongDual 𝕜 X}
    (hf : IsParsevalPFrame p f) (j : ι) : ‖f j‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  have hle : ‖f j x‖ ^ p ≤ ‖x‖ ^ p := by
    rw [hf.norm_rpow_eq_sum x]
    exact Finset.single_le_sum (fun i _ ↦ Real.rpow_nonneg (norm_nonneg (f i x)) p)
      (Finset.mem_univ j)
  exact (Real.rpow_le_rpow_iff (norm_nonneg (f j x)) (norm_nonneg x) hf.pos).mp hle

/-- Every normalized vector `x / ‖x‖` (`x ≠ 0`) has unit `p`-norm under a Parseval $p$-frame. -/
theorem IsParsevalPFrame.sum_norm_div_rpow_eq_one {p : ℝ} {f : ι → StrongDual 𝕜 X}
    (hf : IsParsevalPFrame p f) {x : X} (hx : x ≠ 0) :
    ∑ j : ι, ‖f j ((‖x‖ : 𝕜)⁻¹ • x)‖ ^ p = 1 := by
  have hnorm : ‖(‖x‖ : 𝕜)⁻¹ • x‖ = 1 := by
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg x),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  rw [← hf.norm_rpow_eq_sum, hnorm, Real.one_rpow]

/-- Each normalized coordinate `‖f j (‖x‖⁻¹ • x)‖ ^ p` lies in `[0, 1]` for `x ≠ 0`. -/
lemma IsParsevalPFrame.norm_div_rpow_le_one {p : ℝ} {f : ι → StrongDual 𝕜 X}
    (hf : IsParsevalPFrame p f) {x : X} (hx : x ≠ 0) (j : ι) :
    ‖f j ((‖x‖ : 𝕜)⁻¹ • x)‖ ^ p ≤ 1 := by
  rw [← hf.sum_norm_div_rpow_eq_one hx]
  exact Finset.single_le_sum (fun i _ ↦ Real.rpow_nonneg (norm_nonneg (f i _)) p)
    (Finset.mem_univ j)

/-- A Parseval $p$-frame for a nontrivial space has nonempty index type. -/
lemma IsParsevalPFrame.nonempty [Nontrivial X] {p : ℝ} {f : ι → StrongDual 𝕜 X}
    (hf : IsParsevalPFrame p f) : Nonempty ι := by
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  by_contra h
  have : IsEmpty ι := not_nonempty_iff.mp h
  have h1 := hf.sum_norm_div_rpow_eq_one hx
  simp at h1

/-- The exponent of a dual Parseval $p$-frame satisfies `1 ≤ p`. -/
lemma IsDualParsevalPFrame.one_le {p : ℝ} {τ : ι → X} (hτ : IsDualParsevalPFrame 𝕜 p τ) :
    1 ≤ p := hτ.1

/-- The exponent of a dual Parseval $p$-frame is strictly positive. -/
lemma IsDualParsevalPFrame.pos {p : ℝ} {τ : ι → X} (hτ : IsDualParsevalPFrame 𝕜 p τ) :
    0 < p := lt_of_lt_of_le zero_lt_one hτ.1

/-- Dual Parseval $p$-frame identity `‖f‖ ^ p = ∑ j, ‖f (τ j)‖ ^ p`. -/
lemma IsDualParsevalPFrame.norm_rpow_eq_sum {p : ℝ} {τ : ι → X}
    (hτ : IsDualParsevalPFrame 𝕜 p τ) (f : StrongDual 𝕜 X) :
    ‖f‖ ^ p = ∑ j : ι, ‖f (τ j)‖ ^ p := hτ.2 f

/-- Canonical evaluation maps `inclusionInDoubleDual 𝕜 X (τ j)` turn a dual
Parseval $p$-frame for `StrongDual 𝕜 X` into a Parseval $p$-frame on `StrongDual 𝕜 X`. -/
theorem IsDualParsevalPFrame.isParsevalPFrame_eval {p : ℝ} {τ : ι → X}
    (hτ : IsDualParsevalPFrame 𝕜 p τ) :
    IsParsevalPFrame p (fun j ↦ inclusionInDoubleDual 𝕜 X (τ j)) := by
  refine ⟨hτ.1, fun f ↦ ?_⟩
  simpa only [dual_def] using hτ.2 f

/-- Every vector in a dual Parseval $p$-frame has norm at most `1`. -/
theorem IsDualParsevalPFrame.norm_le_one {p : ℝ} {τ : ι → X}
    (hτ : IsDualParsevalPFrame 𝕜 p τ) (j : ι) : ‖τ j‖ ≤ 1 := by
  have h := hτ.isParsevalPFrame_eval.opNorm_le_one j
  have hnorm : ‖inclusionInDoubleDual 𝕜 X (τ j)‖ = ‖τ j‖ :=
    (inclusionInDoubleDualLi 𝕜 (E := X)).norm_map (τ j)
  rwa [hnorm] at h

/-- Every nonzero functional `f : StrongDual 𝕜 X` has normalized `p`-weights summing to `1`
on a dual Parseval $p$-frame. -/
theorem IsDualParsevalPFrame.sum_norm_div_rpow_eq_one {p : ℝ} {τ : ι → X}
    (hτ : IsDualParsevalPFrame 𝕜 p τ) {f : StrongDual 𝕜 X} (hf : f ≠ 0) :
    ∑ j : ι, (‖f (τ j)‖ / ‖f‖) ^ p = 1 := by
  have h := hτ.isParsevalPFrame_eval.sum_norm_div_rpow_eq_one hf
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans h
  simp only [dual_def, smul_apply, norm_smul, norm_inv, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg f), div_eq_inv_mul]

/-- A dual Parseval $p$-frame for a nontrivial space has nonempty index type. -/
lemma IsDualParsevalPFrame.nonempty [Nontrivial X] {p : ℝ} {τ : ι → X}
    (hτ : IsDualParsevalPFrame 𝕜 p τ) : Nonempty ι := by
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  obtain ⟨f, hfn, _⟩ := exists_dual_vector 𝕜 x (norm_ne_zero_iff.mpr hx)
  have hf : f ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hfn; exact zero_ne_one hfn
  have : Nontrivial (StrongDual 𝕜 X) := ⟨⟨f, 0, hf⟩⟩
  exact hτ.isParsevalPFrame_eval.nonempty

end ParsevalPFrameProps

/-! ### Nonvanishing loci -/

section PrimalNonzeroSets

variable {𝕜 X ι : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Nonvanishing locus `X_f = {x : X | ∀ j, f j x ≠ 0}` of a family of functionals `f`. -/
def pFrameNonzeroSet (f : ι → StrongDual 𝕜 X) : Set X :=
  {x : X | ∀ j : ι, f j x ≠ 0}

/-- Membership characterization for `pFrameNonzeroSet`. -/
lemma mem_pFrameNonzeroSet_iff (f : ι → StrongDual 𝕜 X) (x : X) :
    x ∈ pFrameNonzeroSet f ↔ ∀ j : ι, f j x ≠ 0 := by
  rw [pFrameNonzeroSet, Set.mem_ofPred_eq]

/-- Every vector in `pFrameNonzeroSet f` is nonzero whenever the index type is nonempty. -/
lemma ne_zero_of_mem_pFrameNonzeroSet [Nonempty ι] {f : ι → StrongDual 𝕜 X} {x : X}
    (hx : x ∈ pFrameNonzeroSet f) : x ≠ 0 := by
  intro h0
  obtain ⟨j⟩ := ‹Nonempty ι›
  exact hx j (by simp [h0])

/-- Nonzero scalar multiplication preserves `pFrameNonzeroSet f`. -/
lemma smul_mem_pFrameNonzeroSet {f : ι → StrongDual 𝕜 X} {x : X} {c : 𝕜}
    (hc : c ≠ 0) (hx : x ∈ pFrameNonzeroSet f) : c • x ∈ pFrameNonzeroSet f := by
  intro j
  rw [map_smul, smul_eq_mul]
  exact mul_ne_zero hc (hx j)

end PrimalNonzeroSets

section DualNonzeroSetDefs

variable {X ι : Type*} [NormedAddCommGroup X]

/-- Dual nonvanishing locus `X^*_τ = {f : StrongDual 𝕜 X | ∀ j, f (τ j) ≠ 0}` of a family `τ`. -/
def dualPFrameNonzeroSet (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 X] (τ : ι → X) :
    Set (StrongDual 𝕜 X) :=
  {f : StrongDual 𝕜 X | ∀ j : ι, f (τ j) ≠ 0}

/-- Membership characterization for `dualPFrameNonzeroSet`. -/
lemma mem_dualPFrameNonzeroSet_iff (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 X]
    (τ : ι → X) (f : StrongDual 𝕜 X) :
    f ∈ dualPFrameNonzeroSet 𝕜 τ ↔ ∀ j : ι, f (τ j) ≠ 0 := by
  rw [dualPFrameNonzeroSet, Set.mem_ofPred_eq]

end DualNonzeroSetDefs

section DualNonzeroSets

variable {𝕜 X ι : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Every functional in `dualPFrameNonzeroSet 𝕜 τ` is nonzero whenever `ι` is nonempty. -/
lemma ne_zero_of_mem_dualPFrameNonzeroSet [Nonempty ι] {τ : ι → X} {f : StrongDual 𝕜 X}
    (hf : f ∈ dualPFrameNonzeroSet 𝕜 τ) : f ≠ 0 := by
  intro h0
  obtain ⟨j⟩ := ‹Nonempty ι›
  exact hf j (by simp [h0])

/-- Nonzero scalar multiplication preserves `dualPFrameNonzeroSet 𝕜 τ`. -/
lemma smul_mem_dualPFrameNonzeroSet {τ : ι → X} {f : StrongDual 𝕜 X} {c : 𝕜}
    (hc : c ≠ 0) (hf : f ∈ dualPFrameNonzeroSet 𝕜 τ) : c • f ∈ dualPFrameNonzeroSet 𝕜 τ := by
  intro j
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  exact mul_ne_zero hc (hf j)

end DualNonzeroSets

/-! ### $p$-Shannon entropy and $p$-Rényi entropy -/

section FrameEntropy

variable {𝕜 X ι : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [Fintype ι]

/-- The finite $p$-Shannon entropy
`S_f(x) = - ∑ j, ‖f j (x / ‖x‖)‖ ^ p * log (‖f j (x / ‖x‖)‖ ^ p)`. -/
def pShannonEntropy (p : ℝ) (f : ι → StrongDual 𝕜 X) (x : X) : ℝ :=
  -∑ j : ι, ‖f j ((‖x‖ : 𝕜)⁻¹ • x)‖ ^ p * Real.log (‖f j ((‖x‖ : 𝕜)⁻¹ • x)‖ ^ p)

/-- Formula for `pShannonEntropy`. -/
lemma pShannonEntropy_eq (p : ℝ) (f : ι → StrongDual 𝕜 X) (x : X) :
    pShannonEntropy p f x =
      -∑ j : ι, ‖f j ((‖x‖ : 𝕜)⁻¹ • x)‖ ^ p * Real.log (‖f j ((‖x‖ : 𝕜)⁻¹ • x)‖ ^ p) := by
  rw [pShannonEntropy]

/-- `pShannonEntropy` expressed as a sum of `Real.negMulLog`. -/
lemma pShannonEntropy_eq_sum_negMulLog (p : ℝ) (f : ι → StrongDual 𝕜 X) (x : X) :
    pShannonEntropy p f x = ∑ j : ι, Real.negMulLog (‖f j ((‖x‖ : 𝕜)⁻¹ • x)‖ ^ p) := by
  rw [pShannonEntropy_eq, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.negMulLog_def]
  dsimp only
  rw [neg_mul]

/-- The finite dual $p$-Shannon entropy
`S_τ(f) = - ∑ j, (‖f (τ j)‖ / ‖f‖) ^ p * log ((‖f (τ j)‖ / ‖f‖) ^ p)`. -/
def dualPShannonEntropy (p : ℝ) (τ : ι → X) (f : StrongDual 𝕜 X) : ℝ :=
  -∑ j : ι, (‖f (τ j)‖ / ‖f‖) ^ p * Real.log ((‖f (τ j)‖ / ‖f‖) ^ p)

/-- Formula for `dualPShannonEntropy`. -/
lemma dualPShannonEntropy_eq (p : ℝ) (τ : ι → X) (f : StrongDual 𝕜 X) :
    dualPShannonEntropy p τ f =
      -∑ j : ι, (‖f (τ j)‖ / ‖f‖) ^ p * Real.log ((‖f (τ j)‖ / ‖f‖) ^ p) := by
  rw [dualPShannonEntropy]

/-- `dualPShannonEntropy` equals `pShannonEntropy` of the canonical evaluation family on `X*`. -/
lemma dualPShannonEntropy_eq_pShannonEntropy_eval (p : ℝ) (τ : ι → X) (f : StrongDual 𝕜 X) :
    dualPShannonEntropy p τ f =
      pShannonEntropy p (fun j ↦ inclusionInDoubleDual 𝕜 X (τ j)) f := by
  rw [dualPShannonEntropy_eq, pShannonEntropy_eq]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [dual_def, FunLike.coe_smul, Pi.smul_apply,
    norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg f), div_eq_inv_mul]

/-- The finite $p$-Rényi entropy of order `α` at `x`:
`R_{f,α}(x) = (1 - α)⁻¹ * log (∑ j, ‖f j (x / ‖x‖)‖ ^ (p * α))`. -/
def pRenyiEntropy (p α : ℝ) (f : ι → StrongDual 𝕜 X) (x : X) : ℝ :=
  (1 - α)⁻¹ * Real.log (∑ j : ι, ‖f j ((‖x‖ : 𝕜)⁻¹ • x)‖ ^ (p * α))

/-- Formula for `pRenyiEntropy`. -/
lemma pRenyiEntropy_eq (p α : ℝ) (f : ι → StrongDual 𝕜 X) (x : X) :
    pRenyiEntropy p α f x =
      (1 - α)⁻¹ * Real.log (∑ j : ι, ‖f j ((‖x‖ : 𝕜)⁻¹ • x)‖ ^ (p * α)) := by
  rw [pRenyiEntropy]

/-- The finite dual $p$-Rényi entropy of order `α` at `f`:
`R_{τ,α}(f) = (1 - α)⁻¹ * log (∑ j, (‖f (τ j)‖ / ‖f‖) ^ (p * α))`. -/
def dualPRenyiEntropy (p α : ℝ) (τ : ι → X) (f : StrongDual 𝕜 X) : ℝ :=
  (1 - α)⁻¹ * Real.log (∑ j : ι, (‖f (τ j)‖ / ‖f‖) ^ (p * α))

/-- Formula for `dualPRenyiEntropy`. -/
lemma dualPRenyiEntropy_eq (p α : ℝ) (τ : ι → X) (f : StrongDual 𝕜 X) :
    dualPRenyiEntropy p α τ f =
      (1 - α)⁻¹ * Real.log (∑ j : ι, (‖f (τ j)‖ / ‖f‖) ^ (p * α)) := by
  rw [dualPRenyiEntropy]

/-- `dualPRenyiEntropy` equals `pRenyiEntropy` of the canonical evaluation family on `X*`. -/
lemma dualPRenyiEntropy_eq_pRenyiEntropy_eval (p α : ℝ) (τ : ι → X) (f : StrongDual 𝕜 X) :
    dualPRenyiEntropy p α τ f =
      pRenyiEntropy p α (fun j ↦ inclusionInDoubleDual 𝕜 X (τ j)) f := by
  rw [dualPRenyiEntropy_eq, pRenyiEntropy_eq]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [dual_def, FunLike.coe_smul, Pi.smul_apply,
    norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg f), div_eq_inv_mul]

/-- The $p$-Shannon entropy of a Parseval $p$-frame is nonnegative at every nonzero vector. -/
theorem IsParsevalPFrame.pShannonEntropy_nonneg {p : ℝ} {f : ι → StrongDual 𝕜 X}
    (hf : IsParsevalPFrame p f) {x : X} (hx : x ≠ 0) :
    0 ≤ pShannonEntropy p f x := by
  rw [pShannonEntropy_eq_sum_negMulLog]
  exact Finset.sum_nonneg fun j _ ↦
    Real.negMulLog_nonneg (Real.rpow_nonneg (norm_nonneg (f j _)) p) (hf.norm_div_rpow_le_one hx j)

/-- The $p$-Shannon entropy of a Parseval $p$-frame at any nonzero vector is at most
`log (Fintype.card ι)`. -/
theorem IsParsevalPFrame.pShannonEntropy_le_log_card {p : ℝ} {f : ι → StrongDual 𝕜 X}
    (hf : IsParsevalPFrame p f) {x : X} (hx : x ≠ 0) :
    pShannonEntropy p f x ≤ Real.log (Fintype.card ι) := by
  have hsum : ∑ j : ι, ‖f j ((‖x‖ : 𝕜)⁻¹ • x)‖ ^ p = 1 := hf.sum_norm_div_rpow_eq_one hx
  have hne : Nonempty ι := by
    by_contra h
    have : IsEmpty ι := not_nonempty_iff.mp h
    simp at hsum
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hjensen := Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ)
    (w := fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹)
    (p := fun j : ι ↦ ‖f j ((‖x‖ : 𝕜)⁻¹ • x)‖ ^ p)
    (fun _ _ ↦ inv_nonneg.mpr hcard_pos.le)
    (by simp [Finset.sum_const, nsmul_eq_mul, hcard_pos.ne'])
    (fun j _ ↦ Real.rpow_nonneg (norm_nonneg (f j _)) p)
  simp only [smul_eq_mul, ← Finset.mul_sum, hsum, mul_one, Real.negMulLog_def, Real.log_inv,
    mul_neg] at hjensen
  rw [pShannonEntropy_eq_sum_negMulLog]
  have hmul : (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, Real.negMulLog (‖f j ((‖x‖ : 𝕜)⁻¹ • x)‖ ^ p) ≤
      (Fintype.card ι : ℝ)⁻¹ * Real.log (Fintype.card ι : ℝ) := by
    simpa [Real.negMulLog_def] using hjensen
  exact le_of_mul_le_mul_left hmul (inv_pos.mpr hcard_pos)

/-- Dual $p$-Shannon entropy of a dual Parseval $p$-frame is nonnegative at every nonzero
functional. -/
theorem IsDualParsevalPFrame.dualPShannonEntropy_nonneg {p : ℝ} {τ : ι → X}
    (hτ : IsDualParsevalPFrame 𝕜 p τ) {f : StrongDual 𝕜 X} (hf : f ≠ 0) :
    0 ≤ dualPShannonEntropy p τ f := by
  rw [dualPShannonEntropy_eq_pShannonEntropy_eval]
  exact hτ.isParsevalPFrame_eval.pShannonEntropy_nonneg hf

/-- Dual $p$-Shannon entropy of a dual Parseval $p$-frame at any nonzero functional is at most
`log (Fintype.card ι)`. -/
theorem IsDualParsevalPFrame.dualPShannonEntropy_le_log_card {p : ℝ} {τ : ι → X}
    (hτ : IsDualParsevalPFrame 𝕜 p τ) {f : StrongDual 𝕜 X} (hf : f ≠ 0) :
    dualPShannonEntropy p τ f ≤ Real.log (Fintype.card ι) := by
  rw [dualPShannonEntropy_eq_pShannonEntropy_eval]
  exact hτ.isParsevalPFrame_eval.pShannonEntropy_le_log_card hf

/-- Derivative of `α ↦ q ^ α` at `α = 1` for any `q ≥ 0` is `q * log q` (including `q = 0`). -/
private lemma hasDerivAt_rpow_one_of_nonneg {q : ℝ} (hq : 0 ≤ q) :
    HasDerivAt (fun α : ℝ ↦ q ^ α) (q * Real.log q) 1 := by
  rcases hq.eq_or_lt with rfl | hq_pos
  · have hzero : (fun α : ℝ ↦ (0 : ℝ) ^ α) =ᶠ[𝓝 (1 : ℝ)] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [eventually_gt_nhds zero_lt_one] with α hα
      exact Real.zero_rpow hα.ne'
    simpa using (hasDerivAt_const (1 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hzero
  · simpa [Real.rpow_one] using (Real.hasStrictDerivAt_const_rpow hq_pos (1 : ℝ)).hasDerivAt

/-- **Rényi-to-Shannon limit**: for a Parseval $p$-frame `f` and any nonzero `x : X`,
`R_{f, α}(x) → S_f(x)` as `α → 1` (`α ≠ 1`). -/
theorem IsParsevalPFrame.tendsto_pRenyiEntropy_one {p : ℝ} {f : ι → StrongDual 𝕜 X}
    (hf : IsParsevalPFrame p f) {x : X} (hx : x ≠ 0) :
    Tendsto (fun α : ℝ ↦ pRenyiEntropy p α f x) (𝓝[≠] 1) (𝓝 (pShannonEntropy p f x)) := by
  let q : ι → ℝ := fun j ↦ ‖f j ((‖x‖ : 𝕜)⁻¹ • x)‖ ^ p
  let Φ : ℝ → ℝ := fun α ↦ ∑ j : ι, q j ^ α
  have hq_nonneg : ∀ j, 0 ≤ q j := fun j ↦ Real.rpow_nonneg (norm_nonneg (f j _)) p
  have hΦ_one : Φ 1 = 1 := by
    simp only [Φ, Real.rpow_one]
    exact hf.sum_norm_div_rpow_eq_one hx
  have hΦ_deriv : HasDerivAt Φ (∑ j : ι, q j * Real.log (q j)) 1 :=
    HasDerivAt.fun_sum fun j _ ↦ hasDerivAt_rpow_one_of_nonneg (hq_nonneg j)
  have hlog_deriv : HasDerivAt (fun α ↦ Real.log (Φ α)) (-pShannonEntropy p f x) 1 := by
    have h1 := hΦ_deriv.log (by rw [hΦ_one]; exact one_ne_zero)
    rw [hΦ_one, div_one] at h1
    simpa [pShannonEntropy_eq, q] using h1
  have hslope := hasDerivAt_iff_tendsto_slope.mp hlog_deriv
  have hneg := hslope.neg
  simp only [neg_neg] at hneg
  refine hneg.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α _
  have hΦeq : ∑ j : ι, ‖f j ((‖x‖ : 𝕜)⁻¹ • x)‖ ^ (p * α) = Φ α := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact Real.rpow_mul (norm_nonneg (f j _)) p α
  simp only [slope_def_field, hΦ_one, Real.log_one, sub_zero, pRenyiEntropy_eq, hΦeq]
  have hneg_inv : -(Real.log (Φ α) / (α - 1)) = (1 - α)⁻¹ * Real.log (Φ α) := by
    have : -(α - 1) = 1 - α := by ring
    rw [div_eq_inv_mul, ← neg_mul, ← inv_neg, this]
  exact hneg_inv

/-- **Dual Rényi-to-Shannon limit**: for a dual Parseval $p$-frame `τ` and any nonzero
`f : StrongDual 𝕜 X`, `R_{τ, α}(f) → S_τ(f)` as `α → 1` (`α ≠ 1`). -/
theorem IsDualParsevalPFrame.tendsto_dualPRenyiEntropy_one {p : ℝ} {τ : ι → X}
    (hτ : IsDualParsevalPFrame 𝕜 p τ) {f : StrongDual 𝕜 X} (hf : f ≠ 0) :
    Tendsto (fun α : ℝ ↦ dualPRenyiEntropy p α τ f) (𝓝[≠] 1) (𝓝 (dualPShannonEntropy p τ f)) := by
  simp_rw [dualPRenyiEntropy_eq_pRenyiEntropy_eval, dualPShannonEntropy_eq_pShannonEntropy_eval]
  exact hτ.isParsevalPFrame_eval.tendsto_pRenyiEntropy_one hf

end FrameEntropy

/-! ### Orthonormal bases as Parseval $2$-frames in Hilbert spaces -/

section HilbertOrthonormalBasis

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [Fintype ι]

/-- Functional `h ↦ ⟪b j, h⟫_𝕜` associated to an orthonormal basis vector `b j`, matching
`‖⟪b j, h⟫_𝕜‖ = ‖⟪h, b j⟫_𝕜‖`. -/
def orthonormalBasisDual (b : OrthonormalBasis ι 𝕜 H) (j : ι) : StrongDual 𝕜 H :=
  innerSL 𝕜 (b j)

/-- Evaluation of `orthonormalBasisDual b j` at `h`. -/
@[simp, grind =]
lemma orthonormalBasisDual_apply (b : OrthonormalBasis ι 𝕜 H) (j : ι) (h : H) :
    orthonormalBasisDual b j h = ⟪b j, h⟫_𝕜 := by
  rw [orthonormalBasisDual, innerSL_apply_apply]

/-- Norm of `orthonormalBasisDual b j h` equals `‖⟪h, b j⟫_𝕜‖`. -/
lemma norm_orthonormalBasisDual_apply (b : OrthonormalBasis ι 𝕜 H) (j : ι) (h : H) :
    ‖orthonormalBasisDual b j h‖ = ‖⟪h, b j⟫_𝕜‖ := by
  rw [orthonormalBasisDual_apply, norm_inner_symm]

/-- Any finite orthonormal basis `b` of a Hilbert space yields a Parseval $2$-frame
`j ↦ ⟪b j, ·⟫_𝕜` for `H`. -/
theorem isParsevalPFrame_orthonormalBasis (b : OrthonormalBasis ι 𝕜 H) :
    IsParsevalPFrame (2 : ℝ) (orthonormalBasisDual b) := by
  refine ⟨by norm_num, fun h ↦ ?_⟩
  have hsq : ∑ j : ι, ‖⟪b j, h⟫_𝕜‖ ^ 2 = ‖h‖ ^ 2 := by
    simpa [b.repr_apply_apply] using b.sum_sq_norm_inner_right h
  simpa only [Real.rpow_two, orthonormalBasisDual_apply] using hsq.symm

/-- Any finite orthonormal basis `b` of a Hilbert space is a dual Parseval $2$-frame for
`StrongDual 𝕜 H`. -/
theorem isDualParsevalPFrame_orthonormalBasis (b : OrthonormalBasis ι 𝕜 H) :
    IsDualParsevalPFrame 𝕜 (2 : ℝ) (fun j ↦ b j) := by
  refine ⟨by norm_num, fun f ↦ ?_⟩
  simpa only [Real.rpow_two] using (b.sum_sq_norm_apply_eq_norm_sq f).symm

end HilbertOrthonormalBasis

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Standard coordinate functionals on `EuclideanSpace ℝ (Fin 2)` form a Parseval $2$-frame. -/
theorem isParsevalPFrame_euclideanTwo :
    IsParsevalPFrame (2 : ℝ) (orthonormalBasisDual (EuclideanSpace.basisFun (Fin 2) ℝ)) :=
  isParsevalPFrame_orthonormalBasis (EuclideanSpace.basisFun (Fin 2) ℝ)

/-- Standard basis vectors on `EuclideanSpace ℝ (Fin 2)` form a dual Parseval $2$-frame. -/
theorem isDualParsevalPFrame_euclideanTwo :
    IsDualParsevalPFrame ℝ (2 : ℝ) (fun j : Fin 2 ↦ EuclideanSpace.basisFun (Fin 2) ℝ j) :=
  isDualParsevalPFrame_orthonormalBasis (EuclideanSpace.basisFun (Fin 2) ℝ)

/-- Coordinate functionals on `PiLp 1 (fun _ : Fin 2 ↦ ℝ)` form a Parseval $1$-frame
(genuine non-Hilbert Banach space witness). -/
theorem isParsevalPFrame_piLpOne_finTwo :
    IsParsevalPFrame (1 : ℝ)
      (fun j : Fin 2 ↦ (ContinuousLinearMap.proj j).comp
        (PiLp.continuousLinearEquiv 1 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap) := by
  refine ⟨le_rfl, fun x ↦ ?_⟩
  have hpos : (0 : ℝ) < (1 : ENNReal).toReal := by norm_num
  simp only [Real.rpow_one, PiLp.norm_eq_sum hpos, ENNReal.toReal_one, one_div, inv_one]
  rfl

/-- Negative non-vacuity witness: the zero functional family on `EuclideanSpace ℝ (Fin 2)` is
not a Parseval $2$-frame. -/
theorem not_isParsevalPFrame_zero_euclideanTwo :
    ¬ IsParsevalPFrame (2 : ℝ) (fun _ : Fin 2 ↦ (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))) := by
  intro h
  have h1 := h.norm_rpow_eq_sum (EuclideanSpace.basisFun (Fin 2) ℝ 0)
  simp at h1

/-- Negative non-vacuity witness: the zero vector family on `EuclideanSpace ℝ (Fin 2)` is
not a dual Parseval $2$-frame. -/
theorem not_isDualParsevalPFrame_zero_euclideanTwo :
    ¬ IsDualParsevalPFrame ℝ (2 : ℝ) (fun _ : Fin 2 ↦ (0 : EuclideanSpace ℝ (Fin 2))) := by
  intro h
  have h1 := h.norm_rpow_eq_sum (orthonormalBasisDual (EuclideanSpace.basisFun (Fin 2) ℝ) 0)
  have hnorm : ‖orthonormalBasisDual (EuclideanSpace.basisFun (Fin 2) ℝ) 0‖ = 1 := by
    rw [orthonormalBasisDual, innerSL_apply_norm]
    exact (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 0
  simp [hnorm] at h1

end Witnesses

end PaperLib.NormedSpace
