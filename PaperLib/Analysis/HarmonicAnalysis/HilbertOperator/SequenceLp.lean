/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Measure.Count

import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank
import TauCeti.MeasureTheory.Function.LpSeminorm.Count

/-!
# Sequence `ℓ^p`, Counting-Measure `L^p`, and Compact Operators into `ℓ^p`

This module provides reusable library infrastructure connecting sequence spaces `lp` with counting-
measure `Lp` spaces and characterizing compactness of bounded linear operators into `ℓ^p(ℕ+)`:

1. **Isometric equivalence `Lp 𝕜 p Measure.count ≃ₗᵢ[𝕜] lp (fun _ : ι ↦ 𝕜) p`**:
   `PaperLib.MeasureTheory.lpCountEquiv` identifies `Lp` over counting measure on any countable
   measurable space with measurable singletons with Mathlib's `lp` sequence space, together with
   `@[simp]` coordinate evaluation formulas `PaperLib.MeasureTheory.lpCountEquiv_apply` and
   `PaperLib.MeasureTheory.lpCountEquiv_symm_apply`.
2. **Finite-coordinate truncations on `ℓ^p(ℕ+)`**: `PaperLib.MeasureTheory.lpTruncCLM` projects
   onto coordinates `(n : ℕ) ≤ N`, has operator norm at most `1`, is compact for every `1 ≤ p ≤ ∞`
   (`PaperLib.MeasureTheory.isCompactOperator_lpTruncCLM`), and yields compactness of any operator
   `T` approximated in norm by `lpTruncCLM N ∘ T`
   (`PaperLib.MeasureTheory.isCompactOperator_of_tendsto_lpTruncCLM`).
3. **Compactness tail-smallness and weak-to-norm convergence (`1 ≤ p < ∞`)**:
   `PaperLib.MeasureTheory.exists_tail_tsum_lt_of_isCompactOperator` establishes uniform tail
   smallness on the closed unit ball via a finite `ε`-net on the totally bounded image, and
   `PaperLib.MeasureTheory.tendsto_lp_of_isCompactOperator_of_tendsto_coord` upgrades boundedness
   plus coordinatewise convergence to zero into norm convergence in `ℓ^p(ℕ+)`.

## Main definitions

* `PaperLib.MeasureTheory.lpCountEquiv`: canonical `𝕜`-linear isometric equivalence between
  `Lp 𝕜 p Measure.count` and `lp (fun _ : ι ↦ 𝕜) p`.
* `PaperLib.MeasureTheory.lpTruncCLM`: finite-coordinate truncation operator on `ℓ^p(ℕ+)`.

## Main results

* `PaperLib.MeasureTheory.lpCountEquiv_apply`, `PaperLib.MeasureTheory.lpCountEquiv_symm_apply`,
  `PaperLib.MeasureTheory.coeFn_lpCountEquiv`, `PaperLib.MeasureTheory.coeFn_lpCountEquiv_symm`
* `PaperLib.MeasureTheory.lpTruncCLM_apply`, `PaperLib.MeasureTheory.norm_lpTruncCLM_le_one`,
  `PaperLib.MeasureTheory.norm_sub_lpTruncCLM_apply_le`,
  `PaperLib.MeasureTheory.isCompactOperator_lpTruncCLM`,
  `PaperLib.MeasureTheory.isCompactOperator_of_tendsto_lpTruncCLM`,
  `PaperLib.MeasureTheory.isCompactOperator_of_forall_norm_sub_lpTruncCLM_le`
* `PaperLib.MeasureTheory.exists_norm_sub_lpTruncCLM_lt_of_isCompactOperator`,
  `PaperLib.MeasureTheory.exists_tail_tsum_lt_of_isCompactOperator`,
  `PaperLib.MeasureTheory.tendsto_lp_of_isCompactOperator_of_tendsto_coord`
* `PaperLib.MeasureTheory.lpCountEquiv_indicatorConstLp_singleton`,
  `PaperLib.MeasureTheory.not_isCompactOperator_id_lp_pnat`

## References

* I. Schur, *Bemerkungen zur Theorie der beschränkten Bilinearformen mit unendlich vielen
  Veränderlichen*, J. Reine Angew. Math. (1911), DOI `10.1515/crll.1911.140.1`.
* E. F. Beckenbach and R. Bellman, *Inequalities*, Springer-Verlag, Berlin (1961),
  DOI `10.1007/978-3-642-64971-4`.
* D. S. Mitrinović, *Analytic Inequalities*, Springer-Verlag, Berlin (1970),
  DOI `10.1007/978-3-642-99970-3`.
* L. Grafakos, *Classical Fourier Analysis*, Springer (2014), DOI `10.1007/978-1-4939-1194-3`.
* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Springer (2010), DOI `10.1007/978-0-387-70914-7`.
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped ENNReal NNReal

namespace PaperLib.MeasureTheory

/-! ### Section 1: Isometric equivalence between `Lp 𝕜 p Measure.count` and `lp` -/

section LpCountEquiv

variable (𝕜 : Type*) [RCLike 𝕜] {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι]
  [Countable ι] (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- Canonical `𝕜`-linear isometric equivalence between `Lp 𝕜 p (Measure.count : Measure ι)` and
the sequence space `lp (fun _ : ι ↦ 𝕜) p` for `[Countable ι]` with measurable singletons and
`1 ≤ p ≤ ∞`. -/
def lpCountEquiv :
    Lp 𝕜 p (Measure.count : Measure ι) ≃ₗᵢ[𝕜] lp (fun _ : ι ↦ 𝕜) p where
  toFun f :=
    ⟨⇑f, (memℓp_iff_eLpNorm_count_lt_top (zero_lt_one.trans_le Fact.out).ne').2
      (Lp.eLpNorm_lt_top f)⟩
  map_add' f g := by
    ext i
    exact Measure.ae_count_iff.1 (Lp.coeFn_add f g) i
  map_smul' c f := by
    ext i
    exact Measure.ae_count_iff.1 (Lp.coeFn_smul c f) i
  invFun a :=
    ((memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le Fact.out).ne').2
      ((memℓp_iff_eLpNorm_count_lt_top
        (zero_lt_one.trans_le Fact.out).ne').1 (lp.memℓp a))).toLp (⇑a)
  left_inv f := Lp.toLp_coeFn f (Lp.memLp f)
  right_inv a := by
    ext i
    have hmem : MemLp (⇑a) p (Measure.count : Measure ι) :=
      (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le Fact.out).ne').2
        ((memℓp_iff_eLpNorm_count_lt_top
          (zero_lt_one.trans_le Fact.out).ne').1 (lp.memℓp a))
    exact Measure.ae_count_iff.1 (hmem.coeFn_toLp) i
  norm_map' f := by
    let g : lp (fun _ : ι ↦ 𝕜) p :=
      ⟨⇑f, (memℓp_iff_eLpNorm_count_lt_top (zero_lt_one.trans_le Fact.out).ne').2
        (Lp.eLpNorm_lt_top f)⟩
    change ‖g‖ = ‖f‖
    have hen : ‖g‖ₑ = ‖f‖ₑ := by
      rw [← lp.eLpNorm_count g, Lp.eNorm_def]
      rfl
    rw [← toReal_eNorm, ← toReal_eNorm, hen]

/-- Forward evaluation of `PaperLib.MeasureTheory.lpCountEquiv` at coordinate `i`. -/
@[simp]
theorem lpCountEquiv_apply (f : Lp 𝕜 p (Measure.count : Measure ι)) (i : ι) :
    lpCountEquiv 𝕜 p f i = f i := by rfl

/-- Inverse evaluation of `PaperLib.MeasureTheory.lpCountEquiv` at coordinate `i`. -/
@[simp]
theorem lpCountEquiv_symm_apply (a : lp (fun _ : ι ↦ 𝕜) p) (i : ι) :
    (lpCountEquiv 𝕜 p).symm a i = a i := by
  have h : (lpCountEquiv 𝕜 p) ((lpCountEquiv 𝕜 p).symm a) = a :=
    LinearIsometryEquiv.apply_symm_apply _ a
  exact congrArg (fun x : lp (fun _ : ι ↦ 𝕜) p ↦ x i) h

/-- Coercion to functions for the forward map `PaperLib.MeasureTheory.lpCountEquiv`. -/
theorem coeFn_lpCountEquiv (f : Lp 𝕜 p (Measure.count : Measure ι)) :
    ⇑(lpCountEquiv 𝕜 p f) = ⇑f := by rfl

/-- Coercion to functions for the inverse map
`(PaperLib.MeasureTheory.lpCountEquiv 𝕜 p).symm`. -/
theorem coeFn_lpCountEquiv_symm (a : lp (fun _ : ι ↦ 𝕜) p) :
    ⇑((lpCountEquiv 𝕜 p).symm a) = ⇑a :=
  funext (lpCountEquiv_symm_apply 𝕜 p a)

end LpCountEquiv

/-! ### Section 2: Finite coordinate truncations on `lp (fun _ : ℕ+ ↦ 𝕜) p` -/

section Truncation

variable (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- Finite-coordinate truncation on `lp (fun _ : ℕ+ ↦ 𝕜) p`, retaining coordinates `(n : ℕ) ≤ N`
and zeroing all coordinates `N < (n : ℕ)`. -/
def lpTruncCLM (N : ℕ) :
    lp (fun _ : ℕ+ ↦ 𝕜) p →L[𝕜] lp (fun _ : ℕ+ ↦ 𝕜) p :=
  LinearMap.mkContinuous
    { toFun a :=
        ⟨fun n ↦ if (n : ℕ) ≤ N then a n else 0,
          (lp.memℓp a).mono' fun n ↦ by
            split_ifs
            · exact le_rfl
            · rw [norm_zero]; exact norm_nonneg _⟩
      map_add' a b := by
        ext n
        change (if (n : ℕ) ≤ N then (a + b) n else 0) =
          (if (n : ℕ) ≤ N then a n else 0) + (if (n : ℕ) ≤ N then b n else 0)
        have hadd : (a + b) n = a n + b n := congrFun (FunLike.coe_add a b) n
        rw [hadd]
        split_ifs <;> simp
      map_smul' c a := by
        ext n
        change (if (n : ℕ) ≤ N then (c • a) n else 0) =
          c * (if (n : ℕ) ≤ N then a n else 0)
        have hsmul : (c • a) n = c * a n := congrFun (FunLike.coe_smul c a) n
        rw [hsmul]
        split_ifs <;> simp }
    1 fun a ↦ by
      rw [one_mul]
      refine lp.norm_mono (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' fun n ↦ ?_
      change ‖if (n : ℕ) ≤ N then a n else 0‖ ≤ ‖a n‖
      split_ifs
      · exact le_rfl
      · rw [norm_zero]; exact norm_nonneg _

/-- Definitional coordinate evaluation of `PaperLib.MeasureTheory.lpTruncCLM`. -/
@[simp]
theorem lpTruncCLM_apply (N : ℕ) (a : lp (fun _ : ℕ+ ↦ 𝕜) p) (n : ℕ+) :
    lpTruncCLM 𝕜 p N a n = if (n : ℕ) ≤ N then a n else 0 := by rfl

/-- The coordinate truncation `PaperLib.MeasureTheory.lpTruncCLM` has operator norm
at most `1`. -/
theorem norm_lpTruncCLM_le_one (N : ℕ) : ‖lpTruncCLM 𝕜 p N‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Subtracting the coordinate truncation `PaperLib.MeasureTheory.lpTruncCLM` does not
increase norms. -/
theorem norm_sub_lpTruncCLM_apply_le (N : ℕ) (a : lp (fun _ : ℕ+ ↦ 𝕜) p) :
    ‖a - lpTruncCLM 𝕜 p N a‖ ≤ ‖a‖ := by
  refine lp.norm_mono (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' fun n ↦ ?_
  rw [FunLike.coe_sub, Pi.sub_apply, lpTruncCLM_apply]
  split_ifs
  · simp [norm_nonneg]
  · simp

private lemma lpTruncCLM_eq_sum_single (N : ℕ) (a : lp (fun _ : ℕ+ ↦ 𝕜) p) :
    lpTruncCLM 𝕜 p N a =
      ∑ k : Fin N, a k.val.succPNat • lp.single p k.val.succPNat (1 : 𝕜) := by
  ext n
  rw [lpTruncCLM_apply]
  have hsum_apply (s : Finset (Fin N)) (v : Fin N → lp (fun _ : ℕ+ ↦ 𝕜) p) :
      (∑ k ∈ s, v k) n = ∑ k ∈ s, v k n := by
    rw [FunLike.coe_sum]
    exact Finset.sum_apply n s fun k ↦ ⇑(v k)
  rw [hsum_apply]
  have hterm (k : Fin N) :
      (a k.val.succPNat • lp.single (E := fun _ : ℕ+ ↦ 𝕜) p k.val.succPNat (1 : 𝕜)) n =
        a k.val.succPNat * Pi.single (M := fun _ : ℕ+ ↦ 𝕜) k.val.succPNat (1 : 𝕜) n := by
    rw [FunLike.coe_smul, Pi.smul_apply, lp.coeFn_single, smul_eq_mul]
  simp_rw [hterm]
  by_cases hn : (n : ℕ) ≤ N
  · simp only [hn, ↓reduceIte]
    let k₀ : Fin N := ⟨(n : ℕ) - 1, by have := n.pos; omega⟩
    rw [Finset.sum_eq_single k₀]
    · have hk₀ : k₀.val.succPNat = n := Subtype.ext (by
        change k₀.val + 1 = (n : ℕ)
        have := n.pos
        simp [k₀]; omega)
      rw [hk₀, Pi.single_eq_same, mul_one]
    · intro k _ hk
      have hne : n ≠ k.val.succPNat := by
        intro heq
        apply hk
        ext
        have : (n : ℕ) = k.val + 1 := congrArg (fun m : ℕ+ ↦ (m : ℕ)) heq
        simp [k₀, this]
      rw [Pi.single_eq_of_ne hne, mul_zero]
    · intro hk
      exact absurd (Finset.mem_univ k₀) hk
  · simp only [hn, ↓reduceIte]
    refine (Finset.sum_eq_zero fun k _ ↦ ?_).symm
    have hne : n ≠ k.val.succPNat := by
      intro heq
      have hle : (n : ℕ) ≤ N := by
        have : (n : ℕ) = k.val + 1 := congrArg (fun m : ℕ+ ↦ (m : ℕ)) heq
        omega
      exact hn hle
    rw [Pi.single_eq_of_ne hne, mul_zero]

/-- Every finite-coordinate truncation `PaperLib.MeasureTheory.lpTruncCLM` has
finite-dimensional range and is therefore a compact operator on `lp (fun _ : ℕ+ ↦ 𝕜) p` for all
`1 ≤ p ≤ ∞`. -/
theorem isCompactOperator_lpTruncCLM (N : ℕ) : IsCompactOperator (lpTruncCLM 𝕜 p N) := by
  let Φ : (Fin N → 𝕜) →ₗ[𝕜] lp (fun _ : ℕ+ ↦ 𝕜) p :=
    { toFun v := ∑ k : Fin N, v k • lp.single p k.val.succPNat (1 : 𝕜)
      map_add' u v := by
        simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' c v := by
        simp_rw [RingHom.id_apply, Pi.smul_apply, smul_assoc, ← Finset.smul_sum] }
  have hrange : LinearMap.range (lpTruncCLM 𝕜 p N :
      lp (fun _ : ℕ+ ↦ 𝕜) p →ₗ[𝕜] lp (fun _ : ℕ+ ↦ 𝕜) p) ≤ LinearMap.range Φ := by
    rintro _ ⟨a, rfl⟩
    exact ⟨fun k ↦ a k.val.succPNat, (lpTruncCLM_eq_sum_single 𝕜 p N a).symm⟩
  have hfd : FiniteDimensional 𝕜 (LinearMap.range (lpTruncCLM 𝕜 p N :
      lp (fun _ : ℕ+ ↦ 𝕜) p →ₗ[𝕜] lp (fun _ : ℕ+ ↦ 𝕜) p)) :=
    Submodule.finiteDimensional_of_le hrange
  exact LinearMap.HasFiniteRange.isCompactOperator ((Submodule.fg_iff_finiteDimensional _).2 hfd)

/-- If `T - (lpTruncCLM 𝕜 p N).comp T → 0` in operator norm as `N → ∞`, then `T` is a compact
operator. -/
theorem isCompactOperator_of_tendsto_lpTruncCLM {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] (T : E →L[𝕜] lp (fun _ : ℕ+ ↦ 𝕜) p)
    (hT : Tendsto (fun N ↦ T - (lpTruncCLM 𝕜 p N).comp T) atTop (𝓝 0)) :
    IsCompactOperator T := by
  have hlim : Tendsto (fun N ↦ (lpTruncCLM 𝕜 p N).comp T) atTop (𝓝 T) := by
    have heq : (fun N ↦ (lpTruncCLM 𝕜 p N).comp T) =
        fun N ↦ T - (T - (lpTruncCLM 𝕜 p N).comp T) := funext fun N ↦ by abel
    rw [heq]
    simpa only [sub_zero] using tendsto_const_nhds.sub hT
  exact isCompactOperator_of_tendsto hlim <|
    Eventually.of_forall fun N ↦ (isCompactOperator_lpTruncCLM 𝕜 p N).comp_clm T

/-- If `‖T - (lpTruncCLM 𝕜 p N).comp T‖` can be made arbitrarily small, then `T` is compact. -/
theorem isCompactOperator_of_forall_norm_sub_lpTruncCLM_le {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] (T : E →L[𝕜] lp (fun _ : ℕ+ ↦ 𝕜) p)
    (hT : ∀ ε > 0, ∃ N : ℕ, ‖T - (lpTruncCLM 𝕜 p N).comp T‖ ≤ ε) :
    IsCompactOperator T := by
  refine isClosed_setOfPred_isCompactOperator.closure_subset
    (Metric.mem_closure_iff.2 fun ε hε ↦ ?_)
  obtain ⟨N, hN⟩ := hT (ε / 2) (half_pos hε)
  refine ⟨(lpTruncCLM 𝕜 p N).comp T, (isCompactOperator_lpTruncCLM 𝕜 p N).comp_clm T, ?_⟩
  rw [dist_eq_norm]
  exact hN.trans_lt (half_lt_self hε)

end Truncation

/-! ### Section 3: Compactness tail-smallness and coordinatewise convergence in `ℓ^p(ℕ+)` -/

section CompactnessCriteria

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

private lemma norm_sub_lpTruncCLM_rpow_eq_tsum (hp : p ≠ ⊤) (N : ℕ)
    (y : lp (fun _ : ℕ+ ↦ 𝕜) p) :
    ‖y - lpTruncCLM 𝕜 p N y‖ ^ p.toReal =
      ∑' n : ℕ+, if N < (n : ℕ) then ‖y n‖ ^ p.toReal else 0 := by
  have hp₀ : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  rw [lp.norm_rpow_eq_tsum hp₀]
  refine tsum_congr fun n ↦ ?_
  rw [FunLike.coe_sub, Pi.sub_apply, lpTruncCLM_apply]
  split_ifs with hle hlt
  · exfalso; omega
  · rw [sub_self, norm_zero, Real.zero_rpow hp₀.ne']
  · rw [sub_zero]
  · exfalso; omega

private lemma tendsto_norm_sub_lpTruncCLM (hp : p ≠ ⊤) (y : lp (fun _ : ℕ+ ↦ 𝕜) p) :
    Tendsto (fun N ↦ ‖y - lpTruncCLM 𝕜 p N y‖) atTop (𝓝 0) := by
  have hp₀ : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  have hsum : Summable (fun n : ℕ+ ↦ ‖y n‖ ^ p.toReal) := (lp.memℓp y).summable hp₀
  have htend_rpow :
      Tendsto (fun N : ℕ ↦ ∑' n : ℕ+, if N < (n : ℕ) then ‖y n‖ ^ p.toReal else 0)
        atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have heq_sum : ∀ N : ℕ,
        (∑' n : ℕ+, if N < (n : ℕ) then ‖y n‖ ^ p.toReal else 0) =
          (∑' n : ℕ+, ‖y n‖ ^ p.toReal) -
            ∑ k ∈ Finset.range N, ‖y k.succPNat‖ ^ p.toReal := by
      intro N
      have hite_sum :
          Summable (fun n : ℕ+ ↦ if (n : ℕ) ≤ N then ‖y n‖ ^ p.toReal else 0) := by
        refine hsum.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) fun n ↦ ?_
        split_ifs
        · exact le_rfl
        · positivity
      have hite_tail :
          Summable (fun n : ℕ+ ↦ if N < (n : ℕ) then ‖y n‖ ^ p.toReal else 0) := by
        refine hsum.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) fun n ↦ ?_
        split_ifs
        · exact le_rfl
        · positivity
      have hsplit : (∑' n : ℕ+, ‖y n‖ ^ p.toReal) =
          (∑' n : ℕ+, if (n : ℕ) ≤ N then ‖y n‖ ^ p.toReal else 0) +
            ∑' n : ℕ+, if N < (n : ℕ) then ‖y n‖ ^ p.toReal else 0 := by
        rw [← hite_sum.tsum_add hite_tail]
        refine tsum_congr fun n ↦ ?_
        by_cases hn : (n : ℕ) ≤ N
        · simp [hn, not_lt.2 hn]
        · have hlt : N < (n : ℕ) := Nat.lt_of_not_le hn
          simp [hn, hlt]
      have hfin : (∑' n : ℕ+, if (n : ℕ) ≤ N then ‖y n‖ ^ p.toReal else 0) =
          ∑ k ∈ Finset.range N, ‖y k.succPNat‖ ^ p.toReal := by
        let fEmb : ℕ ↪ ℕ+ :=
          ⟨Nat.succPNat, fun a b h ↦ by
            have := congrArg (fun m : ℕ+ ↦ (m : ℕ)) h
            simpa [Nat.succPNat] using this⟩
        let sN : Finset ℕ+ := (Finset.range N).map fEmb
        have hmem (n : ℕ+) : n ∈ sN ↔ (n : ℕ) ≤ N := by
          dsimp only [sN]
          rw [Finset.mem_map]
          constructor
          · rintro ⟨k, hk, rfl⟩
            change k + 1 ≤ N
            rw [Finset.mem_range] at hk
            omega
          · intro hn
            refine ⟨(n : ℕ) - 1, Finset.mem_range.2 (by have := n.pos; omega), Subtype.ext ?_⟩
            change (n : ℕ) - 1 + 1 = (n : ℕ)
            have := n.pos
            omega
        rw [tsum_eq_sum (s := sN) fun n hn ↦ by
          split_ifs with h
          · exact absurd ((hmem n).2 h) hn
          · rfl]
        rw [Finset.sum_congr rfl fun n hn ↦ by
          split_ifs with h
          · rfl
          · exact absurd ((hmem n).1 hn) h]
        exact Finset.sum_map _ _ _
      linarith
    let e : ℕ ≃ ℕ+ :=
      { toFun := Nat.succPNat
        invFun n := (n : ℕ) - 1
        left_inv k := by simp [Nat.succPNat]
        right_inv n := Subtype.ext (by
          change (n : ℕ) - 1 + 1 = (n : ℕ)
          have := n.pos
          omega) }
    have hnat : Summable (fun k : ℕ ↦ ‖y k.succPNat‖ ^ p.toReal) :=
      (e.summable_iff).2 hsum
    have htsum_eq :
        (∑' k : ℕ, ‖y k.succPNat‖ ^ p.toReal) = ∑' n : ℕ+, ‖y n‖ ^ p.toReal :=
      e.tsum_eq fun n ↦ ‖y n‖ ^ p.toReal
    have htend_nat :
        Tendsto (fun N ↦ ∑ k ∈ Finset.range N, ‖y k.succPNat‖ ^ p.toReal)
          atTop (𝓝 (∑' n : ℕ+, ‖y n‖ ^ p.toReal)) := by
      rw [← htsum_eq]
      exact hnat.hasSum.tendsto_sum_nat
    have hdiff := (tendsto_const_nhds (x := ∑' n : ℕ+, ‖y n‖ ^ p.toReal)).sub htend_nat
    rw [sub_self] at hdiff
    filter_upwards [Metric.tendsto_nhds.1 hdiff δ hδ] with N hN
    rw [heq_sum N]
    exact hN
  have hpow : Tendsto (fun N ↦ (‖y - lpTruncCLM 𝕜 p N y‖ ^ p.toReal) ^ (1 / p.toReal))
      atTop (𝓝 ((0 : ℝ) ^ (1 / p.toReal))) := by
    have htend' : Tendsto (fun N ↦ ‖y - lpTruncCLM 𝕜 p N y‖ ^ p.toReal) atTop (𝓝 0) := by
      simpa only [norm_sub_lpTruncCLM_rpow_eq_tsum hp _ y] using htend_rpow
    exact (Real.continuous_rpow_const (by positivity : 0 ≤ 1 / p.toReal)).continuousAt.tendsto.comp
      htend'
  rw [Real.zero_rpow (one_div_pos.2 hp₀).ne'] at hpow
  refine hpow.congr fun N ↦ ?_
  rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp₀.ne', Real.rpow_one]

/-- **Uniform tail-smallness in norm** for a compact operator `T : E →L[𝕜] lp (fun _ : ℕ+ ↦ 𝕜) p`
when `1 ≤ p < ∞` (`p ≠ ⊤`). -/
theorem exists_norm_sub_lpTruncCLM_lt_of_isCompactOperator (hp : p ≠ ⊤)
    (T : E →L[𝕜] lp (fun _ : ℕ+ ↦ 𝕜) p) (hT : IsCompactOperator T)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ x : E, ‖x‖ ≤ 1 → ‖T x - lpTruncCLM 𝕜 p N (T x)‖ < ε := by
  have htb : TotallyBounded (T '' Metric.closedBall 0 1) :=
    hT.totallyBounded_image_closedBall 1
  obtain ⟨S, hS_fin, hS_cov⟩ := Metric.totallyBounded_iff.1 htb (ε / 2) (half_pos hε)
  have hN_each : ∀ y ∈ S, ∃ Ny : ℕ, ∀ N ≥ Ny, ‖y - lpTruncCLM 𝕜 p N y‖ < ε / 2 := by
    intro y _
    exact Filter.eventually_atTop.1
      ((tendsto_norm_sub_lpTruncCLM hp y).eventually (gt_mem_nhds (half_pos hε)))
  choose Ny hNy using fun y : S ↦ hN_each y.val y.property
  have : Fintype S := hS_fin.fintype
  let N : ℕ := Finset.univ.sup fun y : S ↦ Ny y
  refine ⟨N, fun x hx ↦ ?_⟩
  have hTx_mem : T x ∈ T '' Metric.closedBall 0 1 :=
    ⟨x, mem_closedBall_zero_iff.2 hx, rfl⟩
  obtain ⟨y, hyS, hy_ball⟩ := Set.mem_iUnion₂.1 (hS_cov hTx_mem)
  have hNy_le : Ny ⟨y, hyS⟩ ≤ N := Finset.le_sup (Finset.mem_univ (⟨y, hyS⟩ : S))
  have h1 : ‖(T x - y) - lpTruncCLM 𝕜 p N (T x - y)‖ < ε / 2 :=
    (norm_sub_lpTruncCLM_apply_le 𝕜 p N (T x - y)).trans_lt
      (by simpa [Metric.mem_ball, dist_eq_norm] using hy_ball)
  have h2 : ‖y - lpTruncCLM 𝕜 p N y‖ < ε / 2 := hNy ⟨y, hyS⟩ N hNy_le
  have hsplit : T x - lpTruncCLM 𝕜 p N (T x) =
      ((T x - y) - lpTruncCLM 𝕜 p N (T x - y)) + (y - lpTruncCLM 𝕜 p N y) := by
    rw [map_sub]; abel
  rw [hsplit]
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- **Compactness tail-smallness for `1 ≤ p < ∞`**: if `T : E →L[𝕜] lp (fun _ : ℕ+ ↦ 𝕜) p` is a
compact operator (`p ≠ ⊤`), then for every `ε > 0` there exists `N : ℕ` such that the `ℓ^p`-tail
sum `∑' n : ℕ+, (if N < (n : ℕ) then ‖T x n‖ ^ p.toReal else 0)` is uniformly `< ε` on the
closed unit ball `‖x‖ ≤ 1`. -/
theorem exists_tail_tsum_lt_of_isCompactOperator (hp : p ≠ ⊤)
    (T : E →L[𝕜] lp (fun _ : ℕ+ ↦ 𝕜) p) (hT : IsCompactOperator T)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ x : E, ‖x‖ ≤ 1 →
      ∑' n : ℕ+, (if N < (n : ℕ) then ‖T x n‖ ^ p.toReal else 0) < ε := by
  have hp₀ : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  obtain ⟨N, hN⟩ := exists_norm_sub_lpTruncCLM_lt_of_isCompactOperator hp T hT
    (Real.rpow_pos_of_pos hε (1 / p.toReal))
  refine ⟨N, fun x hx ↦ ?_⟩
  rw [← norm_sub_lpTruncCLM_rpow_eq_tsum hp N (T x)]
  calc ‖T x - lpTruncCLM 𝕜 p N (T x)‖ ^ p.toReal
      < (ε ^ (1 / p.toReal)) ^ p.toReal :=
        Real.rpow_lt_rpow (norm_nonneg _) (hN x hx) hp₀
    _ = ε := by rw [← Real.rpow_mul hε.le, one_div_mul_cancel hp₀.ne', Real.rpow_one]

/-- **Boundedness + coordinatewise convergence implies norm convergence** after a compact operator
into `ℓ^p(ℕ+)` for `1 ≤ p < ∞`. -/
theorem tendsto_lp_of_isCompactOperator_of_tendsto_coord (hp : p ≠ ⊤)
    (T : E →L[𝕜] lp (fun _ : ℕ+ ↦ 𝕜) p) (hT : IsCompactOperator T)
    {α : Type*} {l : Filter α} {f : α → E} {M : ℝ} (hM : ∀ᶠ a in l, ‖f a‖ ≤ M)
    (hcoord : ∀ n : ℕ+, Tendsto (fun a ↦ T (f a) n) l (𝓝 0)) :
    Tendsto (fun a ↦ T (f a)) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let M' : ℝ := max M 1
  have hM' : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hM'k : ‖(M' : 𝕜)‖ = M' := by
    simpa [RCLike.norm_ofReal] using abs_of_pos hM'
  obtain ⟨N, hN⟩ := exists_norm_sub_lpTruncCLM_lt_of_isCompactOperator hp T hT
    (div_pos (half_pos hε) hM')
  have htrunc_eq (a : α) : lpTruncCLM 𝕜 p N (T (f a)) =
      ∑ k : Fin N, T (f a) k.val.succPNat • lp.single p k.val.succPNat (1 : 𝕜) :=
    lpTruncCLM_eq_sum_single 𝕜 p N (T (f a))
  have htrunc_lim : Tendsto (fun a ↦ lpTruncCLM 𝕜 p N (T (f a))) l (𝓝 0) := by
    simp_rw [htrunc_eq]
    rw [show (0 : lp (fun _ : ℕ+ ↦ 𝕜) p) =
        ∑ k : Fin N, (0 : 𝕜) • lp.single p k.val.succPNat (1 : 𝕜) by simp]
    exact tendsto_finsetSum Finset.univ fun k _ ↦
      (hcoord k.val.succPNat).smul tendsto_const_nhds
  have htrunc_ev : ∀ᶠ a in l, ‖lpTruncCLM 𝕜 p N (T (f a))‖ < ε / 2 :=
    (Metric.tendsto_nhds.1 htrunc_lim) (ε / 2) (half_pos hε) |>.mono fun a ha ↦ by
      simpa [dist_zero_right] using ha
  filter_upwards [hM, htrunc_ev] with a haM ha_trunc
  have hscaled_norm : ‖(M' : 𝕜)⁻¹ • f a‖ ≤ 1 := by
    rw [norm_smul, norm_inv, hM'k, inv_mul_le_iff₀ hM', mul_one]
    exact haM.trans (le_max_left M 1)
  have htail_scaled := hN ((M' : 𝕜)⁻¹ • f a) hscaled_norm
  have htail : ‖T (f a) - lpTruncCLM 𝕜 p N (T (f a))‖ < ε / 2 := by
    have hsm : (T ((M' : 𝕜)⁻¹ • f a) - lpTruncCLM 𝕜 p N (T ((M' : 𝕜)⁻¹ • f a))) =
        (M' : 𝕜)⁻¹ • (T (f a) - lpTruncCLM 𝕜 p N (T (f a))) := by
      rw [map_smul, map_smul, smul_sub]
    rw [hsm, norm_smul, norm_inv, hM'k, inv_mul_lt_iff₀ hM'] at htail_scaled
    have hmul_eq : ε / 2 / M' * M' = ε / 2 := div_mul_cancel₀ (ε / 2) hM'.ne'
    linarith
  rw [dist_zero_right]
  calc ‖T (f a)‖ = ‖(T (f a) - lpTruncCLM 𝕜 p N (T (f a))) + lpTruncCLM 𝕜 p N (T (f a))‖ := by
        rw [sub_add_cancel]
    _ ≤ ‖T (f a) - lpTruncCLM 𝕜 p N (T (f a))‖ + ‖lpTruncCLM 𝕜 p N (T (f a))‖ :=
        norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add htail ha_trunc
    _ = ε := add_halves ε

end CompactnessCriteria

/-! ### Section 4: Positive and negative witnesses -/

section Witnesses

/-- Positive witness: `PaperLib.MeasureTheory.lpCountEquiv` maps the singleton indicator in
`Lp 𝕜 2 Measure.count` to the standard unit vector `lp.single 2 i 1` of norm `1`. -/
theorem lpCountEquiv_indicatorConstLp_singleton (𝕜 : Type*) [RCLike 𝕜] {ι : Type*}
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι] [DecidableEq ι] (i : ι) :
    lpCountEquiv 𝕜 2
        (indicatorConstLp (2 : ℝ≥0∞) (measurableSet_singleton i) (by simp) (1 : 𝕜)) =
      lp.single 2 i (1 : 𝕜) := by
  ext j
  rw [lpCountEquiv_apply, lp.coeFn_single]
  have hind := Measure.ae_count_iff.1
    (indicatorConstLp_coeFn (p := (2 : ℝ≥0∞)) (μ := (Measure.count : Measure ι))
      (hs := measurableSet_singleton i) (hμs := by simp) (c := (1 : 𝕜))) j
  rw [hind]
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

/-- Negative/sharpness witness: for `1 ≤ p < ∞`, the identity operator on
`lp (fun _ : ℕ+ ↦ 𝕜) p` is not compact, witnessed directly by
`PaperLib.MeasureTheory.exists_tail_tsum_lt_of_isCompactOperator`. -/
theorem not_isCompactOperator_id_lp_pnat (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    ¬ IsCompactOperator (ContinuousLinearMap.id 𝕜 (lp (fun _ : ℕ+ ↦ 𝕜) p)) := by
  intro hid
  obtain ⟨N, hN⟩ := exists_tail_tsum_lt_of_isCompactOperator hp
    (ContinuousLinearMap.id 𝕜 (lp (fun _ : ℕ+ ↦ 𝕜) p)) hid (ε := 1) zero_lt_one
  let n₀ : ℕ+ := N.succPNat
  let x₀ : lp (fun _ : ℕ+ ↦ 𝕜) p := lp.single p n₀ (1 : 𝕜)
  have hx₀ : ‖x₀‖ ≤ 1 := by
    have hns : ‖x₀‖ = ‖(1 : 𝕜)‖ :=
      lp.norm_single (E := fun _ : ℕ+ ↦ 𝕜) (zero_lt_one.trans_le (Fact.out : 1 ≤ p)) n₀ (1 : 𝕜)
    rw [hns, norm_one]
  have hlt := hN x₀ hx₀
  have hp₀ : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  have heq : (fun n : ℕ+ ↦ if N < (n : ℕ) then ‖x₀ n‖ ^ p.toReal else 0) =
      fun n : ℕ+ ↦ if n = n₀ then 1 else 0 := by
    ext n
    by_cases hn : n = n₀
    · subst hn
      have hgt : N < (n₀ : ℕ) := by dsimp [n₀]; exact Nat.lt_succ_self N
      have hx : x₀ n₀ = 1 := lp.single_apply_self (E := fun _ : ℕ+ ↦ 𝕜) p n₀ (1 : 𝕜)
      simp only [hgt, ↓reduceIte, hx, norm_one, Real.one_rpow]
    · have hx : x₀ n = 0 := lp.single_apply_ne (E := fun _ : ℕ+ ↦ 𝕜) p n₀ (1 : 𝕜) hn
      simp only [hn, ↓reduceIte]
      split_ifs
      · rw [hx, norm_zero, Real.zero_rpow hp₀.ne']
      · rfl
  rw [ContinuousLinearMap.id_apply, heq, tsum_ite_eq] at hlt
  linarith

end Witnesses

end PaperLib.MeasureTheory
