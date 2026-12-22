module

public import TauCeti.Analysis.Holder.CompLinear
public import TauCeti.Analysis.Holder.Inclusion
public import TauCeti.Analysis.Holder.Little.Basic
public import TauCeti.Analysis.Holder.Little.Cusp
public import TauCeti.Analysis.Holder.Little.Cutoff
public import TauCeti.Analysis.Holder.Little.Distribution
public import TauCeti.Analysis.Holder.Little.OpenSet
public import TauCeti.Analysis.Holder.Localization

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Scale Inclusions and Higher-Order Little Hölder Spaces

This module develops unbounded-domain exponent and order-lowering embeddings for bounded Hölder
spaces `TauCeti.HolderSpace` ($C_b^{0,\alpha}(X, Y)$) and higher-order bounded jet spaces
`TauCeti.CkHolderSpace` ($C_b^{k,\alpha}(E, F)$), proves scale embeddings into the higher-order
little Hölder subspaces `TauCeti.CkHolderSpace.littleHolder` ($h^{k,\alpha}(E, F)$), proves their
properness across all orders $k \in \mathbb{N}$ and exponents $0 < \alpha \le 1$ on nontrivial
normed spaces, and establishes scale-separation witnesses across $0 < \beta < \alpha \le 1$.

## Main declarations

- `TauCeti.HolderSpace.nnHolderNorm_le_add_two_mul_nnnorm`,
  `TauCeti.HolderSpace.nnHolderNorm_le_add_two_mul_norm`: unbounded-domain scale-one seminorm
  bound $[f]_{\beta} \le [f]_{\alpha} + 2 \|f\|_{\infty}$ for $\beta \le \alpha$.
- `TauCeti.HolderSpace.ofExponentLeL`, `TauCeti.HolderSpace.ofExponentLeL_mem_littleHolder`,
  `TauCeti.HolderSpace.isCompactOperator_ofExponentLeL`: bounded linear exponent inclusion
  $C_b^{0,\alpha}(X, Y) \hookrightarrow C_b^{0,\beta}(X, Y)$ of norm at most $3$ on an arbitrary
  metric space $X$, mapping into $h^{0,\beta}(X, Y)$ when $\beta < \alpha$ and acting compactly
  when $X$ is compact and $Y$ is proper.
- `TauCeti.HolderSpace.exists_scale_separation`,
  `TauCeti.HolderSpace.exists_scale_separation_real`: strict separation witnesses between bounded
  Hölder spaces and little Hölder subspaces across exponents $0 < \beta < \alpha \le 1$.
- `TauCeti.CkHolderSpace.sub_apply`: pointwise subtraction evaluation on $C_b^{k,\alpha}(E, F)$.
- `TauCeti.CkHolderSpace.ofExponentLeL`: bounded linear exponent inclusion
  $C_b^{k,\alpha}(E, F) \hookrightarrow C_b^{k,\beta}(E, F)$ of norm at most $3$ for
  $\beta \le \alpha$.
- `TauCeti.CkHolderSpace.ofSuccOrderL`, `TauCeti.CkHolderSpace.ofOrderLeL`: single-step
  ($C_b^{k+1,\alpha} \hookrightarrow C_b^{k,\beta}$, $\beta \le 1$) and multi-step
  ($C_b^{m,\alpha} \hookrightarrow C_b^{k,\alpha}$, $k \le m$, $\alpha \le 1$) order-lowering
  bounded linear embeddings of norm at most $3$.
- `TauCeti.CkHolderSpace.compLeftL_def`, `TauCeti.CkHolderSpace.norm_compLeftL_apply_le`:
  auxiliary formulas and pointwise bounds for `TauCeti.CkHolderSpace.compLeftL`.
- `TauCeti.CkHolderSpace.littleHolder_eq_comap`,
  `TauCeti.CkHolderSpace.ofExponentLeL_mem_littleHolder`,
  `TauCeti.CkHolderSpace.ofSuccOrderL_mem_littleHolder`,
  `TauCeti.CkHolderSpace.littleHolder_ne_top`: scale embeddings into $h^{k,\beta}$ and properness
  $h^{k,\alpha}(E, F) \ne C_b^{k,\alpha}(E, F)$ for all $k \in \mathbb{N}$ and $0 < \alpha \le 1$
  when $E$ and $F$ are nontrivial.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped NNReal ENNReal BoundedContinuousFunction ContDiff

namespace TauCeti

/-! ### Unbounded-domain exponent inclusion and scale separation on `HolderSpace` -/

namespace HolderSpace

section ExponentInclusion

variable {α β γ : ℝ≥0} {X Y : Type*} [MetricSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- On an arbitrary metric space `X`, every bounded globally `α`-Hölder map `f` is globally
`β`-Hölder for every `β ≤ α` with constant `[f]_α + 2 ‖f‖_∞`, obtained by splitting at distance
scale `1`. -/
theorem holderWith_of_exponent_le (hβα : β ≤ α) (f : HolderSpace α X Y) :
    HolderWith (nnHolderNorm α (f : X → Y) + 2 * ‖f.toBoundedContinuousFunction‖₊) β
      (f : X → Y) := by
  have hosc : ∀ x ∈ (univ : Set X), ∀ y ∈ (univ : Set X),
      dist (f x) (f y) ≤ ((2 * ‖f.toBoundedContinuousFunction‖₊ : ℝ≥0) : ℝ) := by
    intro x _ y _
    have hx := f.toBoundedContinuousFunction.norm_coe_le_norm x
    have hy := f.toBoundedContinuousFunction.norm_coe_le_norm y
    rw [toBoundedContinuousFunction_apply] at hx hy
    push_cast
    exact (dist_le_norm_add_norm (f x) (f y)).trans (by linarith)
  simpa using holderOnWith_univ.mp <| HolderOnWith.of_le_of_dist_le (s := univ)
    (K := nnHolderNorm α (f : X → Y)) (D := 2 * ‖f.toBoundedContinuousFunction‖₊) (δ := 1)
    (fun x _ y _ _ ↦ f.holderWith.dist_le x y) hosc hβα one_pos

/-- On an arbitrary metric space `X`, the `ℝ≥0`-valued `β`-Hölder seminorm of `f ∈ C_b^{0,α}(X, Y)`
is bounded by `[f]_α + 2 ‖f‖_∞` whenever `β ≤ α`. -/
theorem nnHolderNorm_le_add_two_mul_nnnorm (hβα : β ≤ α) (f : HolderSpace α X Y) :
    nnHolderNorm β (f : X → Y) ≤
      nnHolderNorm α (f : X → Y) + 2 * ‖f.toBoundedContinuousFunction‖₊ :=
  (f.holderWith_of_exponent_le hβα).nnholderNorm_le

/-- On an arbitrary metric space `X`, the real-valued `β`-Hölder seminorm of `f ∈ C_b^{0,α}(X, Y)`
satisfies `[f]_β ≤ [f]_α + 2 ‖f‖_∞` whenever `β ≤ α`. -/
theorem nnHolderNorm_le_add_two_mul_norm (hβα : β ≤ α) (f : HolderSpace α X Y) :
    (nnHolderNorm β (f : X → Y) : ℝ) ≤
      nnHolderNorm α (f : X → Y) + 2 * ‖f.toBoundedContinuousFunction‖ := by
  exact_mod_cast f.nnHolderNorm_le_add_two_mul_nnnorm hβα

/-- Every `f ∈ C_b^{0,α}(X, Y)` satisfies `MemHolder β` for every `β ≤ α` without any boundedness
assumption on the metric space `X`. -/
theorem memHolder_of_le (hβα : β ≤ α) (f : HolderSpace α X Y) :
    MemHolder β (f.toBoundedContinuousFunction : X → Y) := by
  rw [coe_toBoundedContinuousFunction]
  exact (f.holderWith_of_exponent_le hβα).memHolder

private theorem norm_ofExponentLe_bcf_le (hβα : β ≤ α) (f : HolderSpace α X Y) :
    ‖ofBoundedContinuousFunction f.toBoundedContinuousFunction (f.memHolder_of_le hβα)‖ ≤
      3 * ‖f‖ := by
  have hsem := f.nnHolderNorm_le_add_two_mul_norm hβα
  have hsup : 0 ≤ ‖f.toBoundedContinuousFunction‖ := norm_nonneg _
  have hα0 : (0 : ℝ) ≤ nnHolderNorm α (f : X → Y) := NNReal.coe_nonneg _
  rw [norm_def, norm_def f, toBoundedContinuousFunction_ofBoundedContinuousFunction,
    coe_toBoundedContinuousFunction]
  linarith

/-- The continuous `ℝ`-linear exponent-lowering inclusion
`C_b^{0,α}(X, Y) →L[ℝ] C_b^{0,β}(X, Y)` for `β ≤ α` on an arbitrary metric space `X`, of operator
norm at most `3`. -/
def ofExponentLeL (hβα : β ≤ α) : HolderSpace α X Y →L[ℝ] HolderSpace β X Y :=
  LinearMap.mkContinuous
    { toFun f := ofBoundedContinuousFunction f.toBoundedContinuousFunction (f.memHolder_of_le hβα)
      map_add' f g := ext fun x ↦ by simp
      map_smul' c f := ext fun x ↦ by simp }
    3 (norm_ofExponentLe_bcf_le hβα)

/-- Explicit formula for `HolderSpace.ofExponentLeL` via `ofBoundedContinuousFunction`. -/
theorem ofExponentLeL_def (hβα : β ≤ α) (f : HolderSpace α X Y) :
    ofExponentLeL hβα f =
      ofBoundedContinuousFunction f.toBoundedContinuousFunction (f.memHolder_of_le hβα) := by rfl

@[simp, grind =]
theorem ofExponentLeL_apply (hβα : β ≤ α) (f : HolderSpace α X Y) (x : X) :
    ofExponentLeL hβα f x = f x := by simp [ofExponentLeL]

/-- Coercion to functions commutes with `HolderSpace.ofExponentLeL`. -/
theorem coe_ofExponentLeL (hβα : β ≤ α) (f : HolderSpace α X Y) :
    (ofExponentLeL hβα f : X → Y) = f := funext (ofExponentLeL_apply hβα f)

@[simp, grind =]
theorem toBoundedContinuousFunction_ofExponentLeL (hβα : β ≤ α) (f : HolderSpace α X Y) :
    (ofExponentLeL hβα f).toBoundedContinuousFunction = f.toBoundedContinuousFunction := by
  simp [ofExponentLeL]

@[simp, grind =]
theorem ofExponentLeL_rfl :
    ofExponentLeL (α := α) (X := X) (Y := Y) le_rfl =
      ContinuousLinearMap.id ℝ (HolderSpace α X Y) := by ext f x; simp

@[simp, grind =]
theorem ofExponentLeL_comp (hγβ : γ ≤ β) (hβα : β ≤ α) :
    (ofExponentLeL (X := X) (Y := Y) hγβ).comp (ofExponentLeL hβα) =
      ofExponentLeL (hγβ.trans hβα) := by ext f x; simp

@[simp, grind =]
theorem ofExponentLeL_ofExponentLeL (hγβ : γ ≤ β) (hβα : β ≤ α) (f : HolderSpace α X Y) :
    ofExponentLeL hγβ (ofExponentLeL hβα f) = ofExponentLeL (hγβ.trans hβα) f := by ext x; simp

/-- The exponent-lowering inclusion `C_b^{0,α}(X, Y) →L[ℝ] C_b^{0,β}(X, Y)` is injective. -/
theorem ofExponentLeL_injective (hβα : β ≤ α) :
    Function.Injective (ofExponentLeL (X := X) (Y := Y) hβα) :=
  fun f g h ↦ ext fun x ↦ by simpa using congrArg (fun k : HolderSpace β X Y ↦ k x) h

/-- Every `f ∈ C_b^{0,α}(X, Y)` satisfies `‖f‖_{C^{0,β}} ≤ 3 ‖f‖_{C^{0,α}}` for `β ≤ α`. -/
theorem norm_ofExponentLeL_apply_le (hβα : β ≤ α) (f : HolderSpace α X Y) :
    ‖ofExponentLeL hβα f‖ ≤ 3 * ‖f‖ := norm_ofExponentLe_bcf_le hβα f

/-- The exponent-lowering inclusion `C_b^{0,α}(X, Y) →L[ℝ] C_b^{0,β}(X, Y)` has operator norm at
most `3`. -/
theorem norm_ofExponentLeL_le (hβα : β ≤ α) :
    ‖ofExponentLeL (X := X) (Y := Y) hβα‖ ≤ 3 :=
  LinearMap.mkContinuous_norm_le _ (by norm_num) _

/-- For `β < α`, the exponent-lowering inclusion maps `C_b^{0,α}(X, Y)` into the little Hölder
subspace `h^{0,β}(X, Y)`. -/
theorem ofExponentLeL_mem_littleHolder (hβα : β < α) (f : HolderSpace α X Y) :
    ofExponentLeL hβα.le f ∈ littleHolder β X Y := by
  rw [mem_littleHolder_iff, coe_ofExponentLeL]
  exact f.holderWith.memLittleHolder hβα

/-- On a bounded metric space `X`, `ofExponentLeL` coincides with `inclusionL`. -/
theorem ofExponentLeL_eq_inclusionL [BoundedSpace X] (hβα : β ≤ α) :
    ofExponentLeL (X := X) (Y := Y) hβα = inclusionL hβα := by ext f x; simp

/-- On a compact metric space `X` with values in a proper normed space `Y`, the exponent-lowering
inclusion `C_b^{0,α}(X, Y) →L[ℝ] C_b^{0,β}(X, Y)` is a compact linear operator whenever `β < α`. -/
theorem isCompactOperator_ofExponentLeL [CompactSpace X] [ProperSpace Y] (hβα : β < α) :
    IsCompactOperator (ofExponentLeL (X := X) (Y := Y) hβα.le) := by
  rw [ofExponentLeL_eq_inclusionL]
  exact isCompactOperator_inclusionL hβα

end ExponentInclusion

section ScaleSeparation

private theorem truncatedCusp_not_mem_littleHolder {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    {γ : ℝ≥0} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    truncatedCusp (E := E) hγ0 hγ1 (norm_one (α := ℝ)) ∉ littleHolder γ E ℝ := by
  rw [mem_littleHolder_iff]
  refine not_memLittleHolder_of_eqOn_norm_rpow hγ0 one_pos fun x hx ↦ ?_
  rw [truncatedCusp_apply, smul_eq_mul, mul_one]
  exact min_eq_left
    (Real.rpow_le_one (norm_nonneg x) (mem_ball_zero_iff.1 hx).le γ.coe_nonneg)

/-- **Strict separation of Hölder scales and little Hölder subspaces.** On any nontrivial real
normed space `E`, for `0 < β < α ≤ 1` there exist `f ∈ C_b^{0,α}(E, ℝ) \ h^{0,α}(E, ℝ)` whose
image in `C_b^{0,β}(E, ℝ)` lies in `h^{0,β}(E, ℝ)`, and `g ∈ C_b^{0,β}(E, ℝ) \ h^{0,β}(E, ℝ)` that
fails to be globally `α`-Hölder. -/
theorem exists_scale_separation {α β : ℝ≥0} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    (hβ0 : 0 < β) (hβα : β < α) (hα1 : α ≤ 1) :
    (∃ f : HolderSpace α E ℝ,
        f ∉ littleHolder α E ℝ ∧ ofExponentLeL hβα.le f ∈ littleHolder β E ℝ) ∧
      ∃ g : HolderSpace β E ℝ,
        g ∉ littleHolder β E ℝ ∧ ¬ MemHolder α (g : E → ℝ) := by
  have hα0 : 0 < α := hβ0.trans hβα
  have hβ1 : β ≤ 1 := hβα.le.trans hα1
  refine ⟨⟨truncatedCusp hα0 hα1 (norm_one (α := ℝ)),
      truncatedCusp_not_mem_littleHolder hα0 hα1,
      ofExponentLeL_mem_littleHolder hβα _⟩,
    ⟨truncatedCusp hβ0 hβ1 (norm_one (α := ℝ)),
      truncatedCusp_not_mem_littleHolder hβ0 hβ1, fun hgα ↦ ?_⟩⟩
  exact truncatedCusp_not_mem_littleHolder hβ0 hβ1
    (mem_littleHolder_iff.2 (hgα.holderWith.memLittleHolder hβα))

/-- **Scale separation on `ℝ`.** For `0 < β < α ≤ 1`, there exist
`f ∈ C_b^{0,α}(ℝ, ℝ) \ h^{0,α}(ℝ, ℝ)` with `ofExponentLeL hβα.le f ∈ h^{0,β}(ℝ, ℝ)` and
`g ∈ C_b^{0,β}(ℝ, ℝ) \ h^{0,β}(ℝ, ℝ)` with `¬ MemHolder α (g : ℝ → ℝ)`. -/
theorem exists_scale_separation_real {α β : ℝ≥0} (hβ0 : 0 < β) (hβα : β < α) (hα1 : α ≤ 1) :
    (∃ f : HolderSpace α ℝ ℝ,
        f ∉ littleHolder α ℝ ℝ ∧ ofExponentLeL hβα.le f ∈ littleHolder β ℝ ℝ) ∧
      ∃ g : HolderSpace β ℝ ℝ,
        g ∉ littleHolder β ℝ ℝ ∧ ¬ MemHolder α (g : ℝ → ℝ) :=
  exists_scale_separation hβ0 hβα hα1

end ScaleSeparation

end HolderSpace

/-! ### Higher-order scale inclusions, postcomposition, and little Hölder subspaces -/

namespace CkHolderSpace

/-- Local shortcut normed group instance on bounded continuous multilinear fields. -/
local instance instNormedAddCommGroupBCFMultilinear {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (n : ℕ) :
    NormedAddCommGroup (E →ᵇ (E [×n]→L[ℝ] F)) :=
  inferInstance

section AlgebraicApply

variable {k : ℕ} {α : ℝ≥0} {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Evaluation of a difference of `CkHolderSpace` maps is pointwise subtraction. -/
@[simp]
theorem sub_apply (f g : CkHolderSpace k α E F) (x : E) : (f - g) x = f x - g x :=
  congrFun (coe_sub f g) x

end AlgebraicApply

section ExponentInclusion

variable {k : ℕ} {α β γ : ℝ≥0} {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- For `f ∈ C_b^{k,α}(E, F)` and `β ≤ α`, the `β`-Hölder seminorm of `D^k f` is bounded by
`[D^k f]_α + 2 ‖D^k f‖_∞`. -/
theorem nnHolderNorm_iteratedFDeriv_le_add_two_mul_norm (hβα : β ≤ α)
    (f : CkHolderSpace k α E F) :
    (nnHolderNorm β (_root_.iteratedFDeriv ℝ k f) : ℝ) ≤
      nnHolderNorm α (_root_.iteratedFDeriv ℝ k f) + 2 * ‖f.iteratedFDeriv (Fin.last k)‖ := by
  have h := f.iteratedFDerivHolder.nnHolderNorm_le_add_two_mul_norm hβα
  rwa [coe_iteratedFDerivHolder, toBoundedContinuousFunction_iteratedFDerivHolder] at h

/-- Every `f ∈ C_b^{k,α}(E, F)` has globally `β`-Hölder `k`-th iterated derivative for `β ≤ α`. -/
theorem memHolder_iteratedFDeriv_of_le (hβα : β ≤ α) (f : CkHolderSpace k α E F) :
    MemHolder β (_root_.iteratedFDeriv ℝ k f) := by
  have h := f.iteratedFDerivHolder.memHolder_of_le hβα
  rwa [HolderSpace.coe_toBoundedContinuousFunction, coe_iteratedFDerivHolder] at h

private theorem norm_ofExponentLe_le (hβα : β ≤ α) (f : CkHolderSpace k α E F) :
    ‖ofContDiff f f.contDiff (fun i hi ↦ ⟨‖f‖, f.norm_iteratedFDeriv_apply_le (i := i) hi⟩)
        (f.memHolder_iteratedFDeriv_of_le hβα)‖ ≤ 3 * ‖f‖ := by
  let g := ofContDiff f f.contDiff (fun i hi ↦ ⟨‖f‖, f.norm_iteratedFDeriv_apply_le (i := i) hi⟩)
    (f.memHolder_iteratedFDeriv_of_le hβα)
  have hfield (i : Fin (k + 1)) : g.iteratedFDeriv i = f.iteratedFDeriv i := by
    ext1 x; rw [← iteratedFDeriv_eq, ← iteratedFDeriv_eq, coe_ofContDiff]
  have hsem : (nnHolderNorm β (_root_.iteratedFDeriv ℝ k g) : ℝ) ≤
      nnHolderNorm α (_root_.iteratedFDeriv ℝ k f) + 2 * ‖f.iteratedFDeriv (Fin.last k)‖ := by
    rw [coe_ofContDiff]; exact f.nnHolderNorm_iteratedFDeriv_le_add_two_mul_norm hβα
  have hlast : ‖f.iteratedFDeriv (Fin.last k)‖ ≤ ∑ i : Fin (k + 1), ‖f.iteratedFDeriv i‖ :=
    Finset.single_le_sum (fun i _ ↦ norm_nonneg (f.iteratedFDeriv i))
      (Finset.mem_univ (Fin.last k))
  have hsum0 : 0 ≤ ∑ i : Fin (k + 1), ‖f.iteratedFDeriv i‖ :=
    Finset.sum_nonneg fun i _ ↦ norm_nonneg (f.iteratedFDeriv i)
  have hα0 : (0 : ℝ) ≤ nnHolderNorm α (_root_.iteratedFDeriv ℝ k f) := NNReal.coe_nonneg _
  rw [norm_eq g, norm_eq f]; simp_rw [hfield]; linarith

/-- The continuous `ℝ`-linear exponent-lowering inclusion
`C_b^{k,α}(E, F) →L[ℝ] C_b^{k,β}(E, F)` for `β ≤ α`, of operator norm at most `3`. -/
def ofExponentLeL (hβα : β ≤ α) : CkHolderSpace k α E F →L[ℝ] CkHolderSpace k β E F :=
  LinearMap.mkContinuous
    { toFun f := ofContDiff f f.contDiff
        (fun i hi ↦ ⟨‖f‖, f.norm_iteratedFDeriv_apply_le (i := i) hi⟩)
        (f.memHolder_iteratedFDeriv_of_le hβα)
      map_add' f g := ext fun x ↦ by simp
      map_smul' c f := ext fun x ↦ by simp }
    3 (norm_ofExponentLe_le hβα)

/-- Explicit formula for `CkHolderSpace.ofExponentLeL` via `ofContDiff`. -/
theorem ofExponentLeL_def (hβα : β ≤ α) (f : CkHolderSpace k α E F) :
    ofExponentLeL hβα f =
      ofContDiff f f.contDiff (fun i hi ↦ ⟨‖f‖, f.norm_iteratedFDeriv_apply_le (i := i) hi⟩)
        (f.memHolder_iteratedFDeriv_of_le hβα) := by rfl

@[simp, grind =]
theorem coe_ofExponentLeL (hβα : β ≤ α) (f : CkHolderSpace k α E F) :
    ⇑(ofExponentLeL hβα f) = ⇑f := coe_ofContDiff _ _ _ _

@[simp, grind =]
theorem ofExponentLeL_apply (hβα : β ≤ α) (f : CkHolderSpace k α E F) (x : E) :
    ofExponentLeL hβα f x = f x := congrFun (coe_ofExponentLeL hβα f) x

@[simp, grind =]
theorem iteratedFDeriv_ofExponentLeL (hβα : β ≤ α) (f : CkHolderSpace k α E F)
    (i : Fin (k + 1)) :
    (ofExponentLeL hβα f).iteratedFDeriv i = f.iteratedFDeriv i := by
  ext1 x; rw [← iteratedFDeriv_eq, ← iteratedFDeriv_eq, coe_ofExponentLeL]

@[simp, grind =]
theorem ofExponentLeL_rfl :
    ofExponentLeL (k := k) (α := α) (E := E) (F := F) le_rfl =
      ContinuousLinearMap.id ℝ (CkHolderSpace k α E F) := by ext f x; simp

@[simp, grind =]
theorem ofExponentLeL_comp (hγβ : γ ≤ β) (hβα : β ≤ α) :
    (ofExponentLeL (k := k) (E := E) (F := F) hγβ).comp (ofExponentLeL hβα) =
      ofExponentLeL (hγβ.trans hβα) := by ext f x; simp

@[simp, grind =]
theorem ofExponentLeL_ofExponentLeL (hγβ : γ ≤ β) (hβα : β ≤ α) (f : CkHolderSpace k α E F) :
    ofExponentLeL hγβ (ofExponentLeL hβα f) = ofExponentLeL (hγβ.trans hβα) f := by ext x; simp

/-- The higher-order exponent-lowering inclusion `C_b^{k,α}(E, F) →L[ℝ] C_b^{k,β}(E, F)` is
injective. -/
theorem ofExponentLeL_injective (hβα : β ≤ α) :
    Function.Injective (ofExponentLeL (k := k) (E := E) (F := F) hβα) :=
  fun f g h ↦ ext fun x ↦ by simpa using congrArg (fun u : CkHolderSpace k β E F ↦ u x) h

/-- Every `f ∈ C_b^{k,α}(E, F)` satisfies `‖f‖_{C^{k,β}} ≤ 3 ‖f‖_{C^{k,α}}` for `β ≤ α`. -/
theorem norm_ofExponentLeL_apply_le (hβα : β ≤ α) (f : CkHolderSpace k α E F) :
    ‖ofExponentLeL hβα f‖ ≤ 3 * ‖f‖ := norm_ofExponentLe_le hβα f

/-- The higher-order exponent-lowering inclusion `C_b^{k,α}(E, F) →L[ℝ] C_b^{k,β}(E, F)` has
operator norm at most `3`. -/
theorem norm_ofExponentLeL_le (hβα : β ≤ α) :
    ‖ofExponentLeL (k := k) (E := E) (F := F) hβα‖ ≤ 3 :=
  LinearMap.mkContinuous_norm_le _ (by norm_num) _

end ExponentInclusion

section OrderInclusion

variable {k m n : ℕ} {α β : ℝ≥0} {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- For any `f ∈ C_b^{k+1,α}(E, F)` and `β ≤ 1`, the `k`-th iterated Fréchet derivative `D^k f` is
globally `β`-Hölder with constant `‖D^{k+1} f‖_∞ + 2 ‖D^k f‖_∞`. -/
theorem holderWith_iteratedFDeriv_of_succ (hβ : β ≤ 1) (f : CkHolderSpace (k + 1) α E F) :
    HolderWith
      (‖f.iteratedFDeriv (Fin.last (k + 1))‖₊ +
        2 * ‖f.iteratedFDeriv (Fin.castSucc (Fin.last k))‖₊)
      β (_root_.iteratedFDeriv ℝ k f) := by
  have hbd (j : Fin (k + 2)) : ∀ x ∈ (univ : Set E),
      ‖_root_.iteratedFDeriv ℝ j f x‖ ≤ ‖f.iteratedFDeriv j‖₊ := fun x _ ↦ by
    rw [coe_nnNorm]; exact (iteratedFDeriv_eq f j x).symm ▸ (f.iteratedFDeriv j).norm_coe_le_norm x
  exact holderOnWith_univ.mp (f.contDiff.contDiffOn.holderOnWith_iteratedFDeriv_of_lt
    isOpen_univ convex_univ (Nat.lt_succ_self k) hβ
    (hbd (Fin.castSucc (Fin.last k))) (hbd (Fin.last (k + 1))))

/-- For any `f ∈ C_b^{k+1,α}(E, F)` and `β ≤ 1`, the `β`-Hölder seminorm of `D^k f` satisfies
`[D^k f]_β ≤ ‖D^{k+1} f‖_∞ + 2 ‖D^k f‖_∞`. -/
theorem nnHolderNorm_iteratedFDeriv_of_succ_le (hβ : β ≤ 1) (f : CkHolderSpace (k + 1) α E F) :
    (nnHolderNorm β (_root_.iteratedFDeriv ℝ k f) : ℝ) ≤
      ‖f.iteratedFDeriv (Fin.last (k + 1))‖ +
        2 * ‖f.iteratedFDeriv (Fin.castSucc (Fin.last k))‖ := by
  exact_mod_cast (f.holderWith_iteratedFDeriv_of_succ hβ).nnholderNorm_le

private theorem norm_ofSuccOrder_le (hβ : β ≤ 1) (f : CkHolderSpace (k + 1) α E F) :
    ‖ofContDiff f (f.contDiff.of_le (by norm_cast; omega))
        (fun i hi ↦ ⟨‖f‖, f.norm_iteratedFDeriv_apply_le (i := i) (by omega)⟩)
        (f.holderWith_iteratedFDeriv_of_succ hβ).memHolder‖ ≤ 3 * ‖f‖ := by
  let g := ofContDiff f (f.contDiff.of_le (by norm_cast; omega))
    (fun i hi ↦ ⟨‖f‖, f.norm_iteratedFDeriv_apply_le (i := i) (by omega)⟩)
    (f.holderWith_iteratedFDeriv_of_succ hβ).memHolder
  have hfield (i : Fin (k + 1)) : g.iteratedFDeriv i = f.iteratedFDeriv i.castSucc := by
    ext1 x; rw [← iteratedFDeriv_eq g i x, ← iteratedFDeriv_eq f i.castSucc x, coe_ofContDiff]; rfl
  have hsem : (nnHolderNorm β (_root_.iteratedFDeriv ℝ k g) : ℝ) ≤
      ‖f.iteratedFDeriv (Fin.last (k + 1))‖ +
        2 * ‖f.iteratedFDeriv (Fin.castSucc (Fin.last k))‖ := by
    rw [coe_ofContDiff]; exact f.nnHolderNorm_iteratedFDeriv_of_succ_le hβ
  have hk_le : ‖f.iteratedFDeriv (Fin.castSucc (Fin.last k))‖ ≤
      ∑ i : Fin (k + 1), ‖f.iteratedFDeriv i.castSucc‖ :=
    Finset.single_le_sum (s := Finset.univ) (a := Fin.last k)
      (f := fun i : Fin (k + 1) ↦ ‖f.iteratedFDeriv i.castSucc‖)
      (fun i _ ↦ norm_nonneg (f.iteratedFDeriv i.castSucc)) (Finset.mem_univ _)
  have hsum0 : 0 ≤ ∑ i : Fin (k + 1), ‖f.iteratedFDeriv i.castSucc‖ :=
    Finset.sum_nonneg fun i _ ↦ norm_nonneg (f.iteratedFDeriv i.castSucc)
  have hlast0 : 0 ≤ ‖f.iteratedFDeriv (Fin.last (k + 1))‖ := norm_nonneg _
  have hα0 : (0 : ℝ) ≤ nnHolderNorm α (_root_.iteratedFDeriv ℝ (k + 1) f) := NNReal.coe_nonneg _
  have hf_norm : ‖f‖ = (∑ i : Fin (k + 1), ‖f.iteratedFDeriv i.castSucc‖) +
      ‖f.iteratedFDeriv (Fin.last (k + 1))‖ +
      nnHolderNorm α (_root_.iteratedFDeriv ℝ (k + 1) f) := by
    rw [norm_eq f, Fin.sum_univ_castSucc, add_assoc]
  rw [norm_eq g, hf_norm]; simp_rw [hfield]; linarith

/-- The single-step order-lowering continuous `ℝ`-linear inclusion
`C_b^{k+1,α}(E, F) →L[ℝ] C_b^{k,β}(E, F)` for arbitrary `α ∈ [0, ∞)` and `β ≤ 1`, of operator
norm at most `3`. -/
def ofSuccOrderL (hβ : β ≤ 1) : CkHolderSpace (k + 1) α E F →L[ℝ] CkHolderSpace k β E F :=
  LinearMap.mkContinuous
    { toFun f := ofContDiff f (f.contDiff.of_le (by norm_cast; omega))
        (fun i hi ↦ ⟨‖f‖, f.norm_iteratedFDeriv_apply_le (i := i) (by omega)⟩)
        (f.holderWith_iteratedFDeriv_of_succ hβ).memHolder
      map_add' f g := ext fun x ↦ by simp
      map_smul' c f := ext fun x ↦ by simp }
    3 (norm_ofSuccOrder_le hβ)

/-- Explicit formula for `CkHolderSpace.ofSuccOrderL` via `ofContDiff`. -/
theorem ofSuccOrderL_def (hβ : β ≤ 1) (f : CkHolderSpace (k + 1) α E F) :
    ofSuccOrderL hβ f =
      ofContDiff f (f.contDiff.of_le (by norm_cast; omega))
        (fun i hi ↦ ⟨‖f‖, f.norm_iteratedFDeriv_apply_le (i := i) (by omega)⟩)
        (f.holderWith_iteratedFDeriv_of_succ hβ).memHolder := by rfl

@[simp, grind =]
theorem coe_ofSuccOrderL (hβ : β ≤ 1) (f : CkHolderSpace (k + 1) α E F) :
    ⇑(ofSuccOrderL hβ f) = ⇑f := coe_ofContDiff _ _ _ _

@[simp, grind =]
theorem ofSuccOrderL_apply (hβ : β ≤ 1) (f : CkHolderSpace (k + 1) α E F) (x : E) :
    ofSuccOrderL hβ f x = f x := congrFun (coe_ofSuccOrderL hβ f) x

@[simp, grind =]
theorem iteratedFDeriv_ofSuccOrderL (hβ : β ≤ 1) (f : CkHolderSpace (k + 1) α E F)
    (i : Fin (k + 1)) :
    (ofSuccOrderL hβ f).iteratedFDeriv i = f.iteratedFDeriv i.castSucc := by
  ext1 x; rw [← iteratedFDeriv_eq _ i x, ← iteratedFDeriv_eq f i.castSucc x, coe_ofSuccOrderL]; rfl

/-- The single-step order-lowering inclusion `C_b^{k+1,α}(E, F) →L[ℝ] C_b^{k,β}(E, F)` is
injective. -/
theorem ofSuccOrderL_injective (hβ : β ≤ 1) :
    Function.Injective (ofSuccOrderL (k := k) (α := α) (E := E) (F := F) hβ) :=
  fun f g h ↦ ext fun x ↦ by simpa using congrArg (fun u : CkHolderSpace k β E F ↦ u x) h

/-- Every `f ∈ C_b^{k+1,α}(E, F)` satisfies `‖f‖_{C^{k,β}} ≤ 3 ‖f‖_{C^{k+1,α}}` for `β ≤ 1`. -/
theorem norm_ofSuccOrderL_apply_le (hβ : β ≤ 1) (f : CkHolderSpace (k + 1) α E F) :
    ‖ofSuccOrderL hβ f‖ ≤ 3 * ‖f‖ := norm_ofSuccOrder_le hβ f

/-- The single-step order-lowering inclusion `C_b^{k+1,α}(E, F) →L[ℝ] C_b^{k,β}(E, F)` has
operator norm at most `3`. -/
theorem norm_ofSuccOrderL_le (hβ : β ≤ 1) :
    ‖ofSuccOrderL (k := k) (α := α) (E := E) (F := F) hβ‖ ≤ 3 :=
  LinearMap.mkContinuous_norm_le _ (by norm_num) _

private theorem norm_ofOrderLe_le (hkm : k ≤ m) (hα : α ≤ 1) (f : CkHolderSpace m α E F) :
    ‖ofContDiff f (f.contDiff.of_le (by exact_mod_cast hkm))
        (fun i hi ↦ ⟨‖f‖, f.norm_iteratedFDeriv_apply_le (i := i) (hi.trans hkm)⟩)
        (f.holderWith_iteratedFDeriv_of_le hα hkm).memHolder‖ ≤ 3 * ‖f‖ := by
  rcases hkm.eq_or_lt with rfl | hlt
  · have heq : ofContDiff f (f.contDiff.of_le (by exact_mod_cast le_rfl))
        (fun i hi ↦ ⟨‖f‖, f.norm_iteratedFDeriv_apply_le (i := i) hi⟩)
        (f.holderWith_iteratedFDeriv_of_le hα le_rfl).memHolder = f :=
      ext fun x ↦ congrFun (coe_ofContDiff _ _ _ _) x
    rw [heq]; linarith [norm_nonneg f]
  · let g := ofContDiff f (f.contDiff.of_le (by exact_mod_cast hlt.le))
      (fun i hi ↦ ⟨‖f‖, f.norm_iteratedFDeriv_apply_le (i := i) (hi.trans hlt.le)⟩)
      (f.holderWith_iteratedFDeriv_of_le hα hlt.le).memHolder
    let emb : Fin (k + 1) ↪ Fin (m + 1) :=
      ⟨fun i ↦ ⟨i.val, by omega⟩, fun i j h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
    let w : Fin (m + 1) → ℝ := fun j ↦ ‖f.iteratedFDeriv j‖
    have hw0 (j : Fin (m + 1)) : 0 ≤ w j := norm_nonneg (f.iteratedFDeriv j)
    have hfield (i : Fin (k + 1)) : ‖g.iteratedFDeriv i‖ = w (emb i) := by
      have heq : g.iteratedFDeriv i = f.iteratedFDeriv ⟨i.val, by omega⟩ := by
        ext1 x
        rw [← iteratedFDeriv_eq g i x, ← iteratedFDeriv_eq f ⟨i.val, by omega⟩ x, coe_ofContDiff]
      exact congrArg norm heq
    let ik : Fin (m + 1) := ⟨k, by omega⟩
    let ik1 : Fin (m + 1) := ⟨k + 1, by omega⟩
    have hbd (j : Fin (m + 1)) : ∀ x ∈ (univ : Set E),
        ‖_root_.iteratedFDeriv ℝ j f x‖ ≤ ‖f.iteratedFDeriv j‖₊ := fun x _ ↦ by
      rw [coe_nnNorm]
      exact (iteratedFDeriv_eq f j x).symm ▸ (f.iteratedFDeriv j).norm_coe_le_norm x
    have hsem : (nnHolderNorm α (_root_.iteratedFDeriv ℝ k g) : ℝ) ≤ w ik1 + 2 * w ik := by
      rw [coe_ofContDiff]
      exact_mod_cast (holderOnWith_univ.mp (f.contDiff.contDiffOn.holderOnWith_iteratedFDeriv_of_lt
        isOpen_univ convex_univ hlt hα (hbd ik) (hbd ik1))).nnholderNorm_le
    have hnotmem : ik1 ∉ Finset.univ.map emb := by
      simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists]
      exact fun i hi ↦ by have : i.val = k + 1 := congrArg Fin.val hi; omega
    have hsum_add : (∑ i : Fin (k + 1), w (emb i)) + w ik1 ≤ ∑ j : Fin (m + 1), w j := by
      rw [← Finset.sum_map Finset.univ emb w, add_comm, ← Finset.sum_insert hnotmem]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦ hw0 j
    have hik_le : w ik ≤ ∑ i : Fin (k + 1), w (emb i) := by
      have hik_eq : emb (Fin.last k) = ik := Fin.ext (Fin.val_last k)
      rw [← hik_eq]
      exact Finset.single_le_sum (fun i _ ↦ hw0 (emb i)) (Finset.mem_univ (Fin.last k))
    have hik1_0 : 0 ≤ w ik1 := hw0 ik1
    have hα0 : (0 : ℝ) ≤ nnHolderNorm α (_root_.iteratedFDeriv ℝ m f) := NNReal.coe_nonneg _
    have hsumM0 : 0 ≤ ∑ j : Fin (m + 1), w j := Finset.sum_nonneg fun j _ ↦ hw0 j
    have hg_norm : ‖g‖ = (∑ i : Fin (k + 1), w (emb i)) +
        nnHolderNorm α (_root_.iteratedFDeriv ℝ k g) := by rw [norm_eq g]; simp_rw [hfield]
    rw [hg_norm, norm_eq f]; linarith

/-- The multi-step order-lowering continuous `ℝ`-linear inclusion
`C_b^{m,α}(E, F) →L[ℝ] C_b^{k,α}(E, F)` for `k ≤ m` and `α ≤ 1`, of operator norm at most `3`. -/
def ofOrderLeL (hkm : k ≤ m) (hα : α ≤ 1) : CkHolderSpace m α E F →L[ℝ] CkHolderSpace k α E F :=
  LinearMap.mkContinuous
    { toFun f := ofContDiff f (f.contDiff.of_le (by exact_mod_cast hkm))
        (fun i hi ↦ ⟨‖f‖, f.norm_iteratedFDeriv_apply_le (i := i) (hi.trans hkm)⟩)
        (f.holderWith_iteratedFDeriv_of_le hα hkm).memHolder
      map_add' f g := ext fun x ↦ by simp
      map_smul' c f := ext fun x ↦ by simp }
    3 (norm_ofOrderLe_le hkm hα)

/-- Explicit formula for `CkHolderSpace.ofOrderLeL` via `ofContDiff`. -/
theorem ofOrderLeL_def (hkm : k ≤ m) (hα : α ≤ 1) (f : CkHolderSpace m α E F) :
    ofOrderLeL hkm hα f =
      ofContDiff f (f.contDiff.of_le (by exact_mod_cast hkm))
        (fun i hi ↦ ⟨‖f‖, f.norm_iteratedFDeriv_apply_le (i := i) (hi.trans hkm)⟩)
        (f.holderWith_iteratedFDeriv_of_le hα hkm).memHolder := by rfl

@[simp, grind =]
theorem coe_ofOrderLeL (hkm : k ≤ m) (hα : α ≤ 1) (f : CkHolderSpace m α E F) :
    ⇑(ofOrderLeL hkm hα f) = ⇑f := coe_ofContDiff _ _ _ _

@[simp, grind =]
theorem ofOrderLeL_apply (hkm : k ≤ m) (hα : α ≤ 1) (f : CkHolderSpace m α E F) (x : E) :
    ofOrderLeL hkm hα f x = f x := congrFun (coe_ofOrderLeL hkm hα f) x

@[simp, grind =]
theorem iteratedFDeriv_ofOrderLeL (hkm : k ≤ m) (hα : α ≤ 1) (f : CkHolderSpace m α E F)
    (i : Fin (k + 1)) :
    (ofOrderLeL hkm hα f).iteratedFDeriv i =
      f.iteratedFDeriv (Fin.castLE (Nat.add_le_add_right hkm 1) i) := by
  ext1 x
  rw [← iteratedFDeriv_eq _ i x,
    ← iteratedFDeriv_eq f (Fin.castLE (Nat.add_le_add_right hkm 1) i) x, coe_ofOrderLeL]
  rfl

@[simp, grind =]
theorem ofOrderLeL_rfl (hα : α ≤ 1) :
    ofOrderLeL (k := k) (m := k) (E := E) (F := F) le_rfl hα =
      ContinuousLinearMap.id ℝ (CkHolderSpace k α E F) := by ext f x; simp

@[simp, grind =]
theorem ofOrderLeL_comp (hkm : k ≤ m) (hmn : m ≤ n) (hα : α ≤ 1) :
    (ofOrderLeL (E := E) (F := F) hkm hα).comp (ofOrderLeL hmn hα) =
      ofOrderLeL (hkm.trans hmn) hα := by ext f x; simp

@[simp, grind =]
theorem ofOrderLeL_ofOrderLeL (hkm : k ≤ m) (hmn : m ≤ n) (hα : α ≤ 1)
    (f : CkHolderSpace n α E F) :
    ofOrderLeL hkm hα (ofOrderLeL hmn hα f) = ofOrderLeL (hkm.trans hmn) hα f := by ext x; simp

/-- The multi-step order-lowering inclusion `C_b^{m,α}(E, F) →L[ℝ] C_b^{k,α}(E, F)` is
injective. -/
theorem ofOrderLeL_injective (hkm : k ≤ m) (hα : α ≤ 1) :
    Function.Injective (ofOrderLeL (E := E) (F := F) hkm hα) :=
  fun f g h ↦ ext fun x ↦ by simpa using congrArg (fun u : CkHolderSpace k α E F ↦ u x) h

/-- Every `f ∈ C_b^{m,α}(E, F)` satisfies `‖f‖_{C^{k,α}} ≤ 3 ‖f‖_{C^{m,α}}` whenever `k ≤ m` and
`α ≤ 1`. -/
theorem norm_ofOrderLeL_apply_le (hkm : k ≤ m) (hα : α ≤ 1) (f : CkHolderSpace m α E F) :
    ‖ofOrderLeL hkm hα f‖ ≤ 3 * ‖f‖ := norm_ofOrderLe_le hkm hα f

/-- The multi-step order-lowering inclusion `C_b^{m,α}(E, F) →L[ℝ] C_b^{k,α}(E, F)` has operator
norm at most `3` whenever `k ≤ m` and `α ≤ 1`. -/
theorem norm_ofOrderLeL_le (hkm : k ≤ m) (hα : α ≤ 1) :
    ‖ofOrderLeL (E := E) (F := F) hkm hα‖ ≤ 3 :=
  LinearMap.mkContinuous_norm_le _ (by norm_num) _

end OrderInclusion

section CompLeft

variable {k : ℕ} {α : ℝ≥0} {E F F' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F']

/-- Pointwise bound on iterated derivatives of `T ∘ f` for `T : F →L[ℝ] F'` and
`f ∈ C_b^{k,α}(E, F)`. -/
theorem norm_iteratedFDeriv_compLeft_le (T : F →L[ℝ] F') (f : CkHolderSpace k α E F)
    {i : ℕ} (hi : i ≤ k) (x : E) :
    ‖_root_.iteratedFDeriv ℝ i (T ∘ f) x‖ ≤ ‖T‖ * ‖f‖ :=
  (T.norm_iteratedFDeriv_comp_left f.contDiff.contDiffAt (by exact_mod_cast hi)).trans
    (mul_le_mul_of_nonneg_left (f.norm_iteratedFDeriv_apply_le hi x) (norm_nonneg T))

/-- Postcomposition with a continuous linear map `T : F →L[ℝ] F'` multiplies the `α`-Hölder
seminorm of the `k`-th iterated derivative by at most `‖T‖`. -/
theorem holderWith_iteratedFDeriv_compLeft (T : F →L[ℝ] F') (f : CkHolderSpace k α E F) :
    HolderWith (‖T‖₊ * nnHolderNorm α (_root_.iteratedFDeriv ℝ k f)) α
      (_root_.iteratedFDeriv ℝ k (T ∘ f)) := by
  have hlip : LipschitzWith ‖T‖₊
      (fun M : E [×k]→L[ℝ] F ↦ T.compContinuousMultilinearMap M) :=
    LipschitzWith.of_dist_le_mul fun M₁ M₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm, coe_nnNorm]
      have hsub : T.compContinuousMultilinearMap M₁ - T.compContinuousMultilinearMap M₂ =
          T.compContinuousMultilinearMap (M₁ - M₂) := by ext m; simp
      rw [hsub]; exact T.norm_compContinuousMultilinearMap_le (M₁ - M₂)
  have h := (holderWith_one.2 hlip).comp f.memHolder_iteratedFDeriv.holderWith
  rw [NNReal.coe_one, NNReal.rpow_one, one_mul] at h
  have heq : _root_.iteratedFDeriv ℝ k (T ∘ f) =
      fun x ↦ T.compContinuousMultilinearMap (_root_.iteratedFDeriv ℝ k f x) :=
    funext fun x ↦ T.iteratedFDeriv_comp_left f.contDiff.contDiffAt le_rfl
  rwa [heq]

/-- Explicit formula for `CkHolderSpace.compLeftL` via `ofContDiff`. -/
theorem compLeftL_def (T : F →L[ℝ] F') (f : CkHolderSpace k α E F) :
    compLeftL T f =
      ofContDiff (T ∘ f) (T.contDiff.comp f.contDiff)
        (fun i hi ↦ ⟨‖T‖ * ‖f‖, norm_iteratedFDeriv_compLeft_le T f (i := i) hi⟩)
        (holderWith_iteratedFDeriv_compLeft T f).memHolder :=
  ext fun x ↦ by simp

/-- Postcomposition with `T : F →L[ℝ] F'` satisfies `‖T ∘ f‖_{C^{k,α}} ≤ ‖T‖ ‖f‖_{C^{k,α}}`. -/
theorem norm_compLeftL_apply_le (T : F →L[ℝ] F') (f : CkHolderSpace k α E F) :
    ‖compLeftL T f‖ ≤ ‖T‖ * ‖f‖ :=
  (ContinuousLinearMap.le_opNorm _ f).trans
    (mul_le_mul_of_nonneg_right (norm_compLeftL_le T) (norm_nonneg f))

end CompLeft

section LittleHolder

variable (k : ℕ) (α : ℝ≥0) (E F : Type*)
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Characterization of `CkHolderSpace.littleHolder` as the preimage of `HolderSpace.littleHolder`
under `iteratedFDerivHolderL`. -/
theorem littleHolder_eq_comap :
    littleHolder k α E F =
      (HolderSpace.littleHolder α E (E [×k]→L[ℝ] F)).comap
        (iteratedFDerivHolderL (k := k) (α := α) (E := E) (F := F)).toLinearMap := by
  ext f
  simp [mem_littleHolder_iff, HolderSpace.mem_littleHolder_iff]

variable {k α E F}

/-- For `β < α`, the higher-order exponent inclusion maps `C_b^{k,α}(E, F)` into
`h^{k,β}(E, F)`. -/
theorem ofExponentLeL_mem_littleHolder {β : ℝ≥0} (hβα : β < α) (f : CkHolderSpace k α E F) :
    ofExponentLeL hβα.le f ∈ littleHolder k β E F := by
  rw [mem_littleHolder_iff, coe_ofExponentLeL]
  exact f.memHolder_iteratedFDeriv.holderWith.memLittleHolder hβα

/-- For `β < 1` and arbitrary `α ∈ [0, ∞)`, the single-step order-lowering inclusion maps
`C_b^{k+1,α}(E, F)` into `h^{k,β}(E, F)`. -/
theorem ofSuccOrderL_mem_littleHolder {β : ℝ≥0} (hβ : β < 1)
    (f : CkHolderSpace (k + 1) α E F) :
    ofSuccOrderL hβ.le f ∈ littleHolder k β E F := by
  rw [mem_littleHolder_iff, coe_ofSuccOrderL]
  have hlip : LipschitzWith ‖f‖₊ (_root_.iteratedFDeriv ℝ k f) := by
    refine lipschitzWith_of_nnNorm_fderiv_le
      (f.contDiff.differentiable_iteratedFDeriv (by norm_cast; omega)) fun x ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, norm_fderiv_iteratedFDeriv, coe_nnNorm]
    exact f.norm_iteratedFDeriv_apply_le le_rfl x
  exact hlip.memLittleHolder hβ

/-- Non-vacuity witness: when `F` is nontrivial, `h^{k,α}(E, F)` contains a nonzero map (namely a
nonzero constant map) for every `k ∈ ℕ` and `α ∈ [0, ∞)`. -/
theorem exists_ne_zero_mem_littleHolder [Nontrivial F] :
    ∃ f : CkHolderSpace k α E F, f ≠ 0 ∧ f ∈ littleHolder k α E F := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : F)
  have hconst_bdd : ∀ i ≤ k, ∃ C, ∀ x : E,
      ‖_root_.iteratedFDeriv ℝ i (fun _ : E ↦ v₀) x‖ ≤ C := fun i _ ↦ ⟨‖v₀‖, fun x ↦ by
    rcases eq_or_ne i 0 with rfl | hi0
    · rw [norm_iteratedFDeriv_zero]
    · rw [iteratedFDeriv_const_of_ne hi0 v₀, Pi.zero_apply, norm_zero]; exact norm_nonneg v₀⟩
  have hconst_top :
      ∃ c : E [×k]→L[ℝ] F, _root_.iteratedFDeriv ℝ k (fun _ : E ↦ v₀) = fun _ ↦ c := by
    rcases eq_or_ne k 0 with rfl | hk0
    · refine ⟨(continuousMultilinearCurryFin0 ℝ E F).symm v₀, funext fun x ↦ ?_⟩
      rw [iteratedFDeriv_zero_eq_comp]; rfl
    · exact ⟨0, iteratedFDeriv_const_of_ne hk0 v₀⟩
  obtain ⟨c, hc⟩ := hconst_top
  let f : CkHolderSpace k α E F :=
    ofContDiff (fun _ : E ↦ v₀) contDiff_const hconst_bdd (hc ▸ memHolder_const)
  refine ⟨f, fun hf0 ↦ hv₀ (by simpa [f] using congrArg (fun g : CkHolderSpace k α E F ↦ g 0) hf0),
    ?_⟩
  rw [mem_littleHolder_iff, coe_ofContDiff, hc]
  exact memLittleHolder_const c

private def iteratedCusp (α : ℝ≥0) : ℕ → ℝ → ℝ
  | 0, x => ‖x‖ ^ (α : ℝ)
  | n + 1, x => ∫ t in (0 : ℝ)..x, iteratedCusp α n t

private theorem continuous_iteratedCusp {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∀ n : ℕ, Continuous (iteratedCusp α n)
  | 0 => (holderWith_norm_rpow (E := ℝ) hα1).continuous hα0
  | n + 1 => continuous_iff_continuousAt.2 fun x ↦
      (((continuous_iteratedCusp hα0 hα1 n).integral_hasStrictDerivAt 0 x).hasDerivAt).continuousAt

private theorem hasDerivAt_iteratedCusp_succ {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (n : ℕ) (x : ℝ) :
    HasDerivAt (iteratedCusp α (n + 1)) (iteratedCusp α n x) x :=
  ((continuous_iteratedCusp hα0 hα1 n).integral_hasStrictDerivAt 0 x).hasDerivAt

private theorem deriv_iteratedCusp_succ {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1) (n : ℕ) :
    deriv (iteratedCusp α (n + 1)) = iteratedCusp α n :=
  funext fun x ↦ (hasDerivAt_iteratedCusp_succ hα0 hα1 n x).deriv

private theorem contDiff_iteratedCusp {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∀ n : ℕ, ContDiff ℝ n (iteratedCusp α n)
  | 0 => contDiff_zero.2 (continuous_iteratedCusp hα0 hα1 0)
  | n + 1 => contDiff_succ_iff_deriv.2
      ⟨fun x ↦ (hasDerivAt_iteratedCusp_succ hα0 hα1 n x).differentiableAt, by simp,
        (deriv_iteratedCusp_succ hα0 hα1 n).symm ▸ contDiff_iteratedCusp hα0 hα1 n⟩

private theorem iteratedDeriv_iteratedCusp_add {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∀ m r : ℕ, iteratedDeriv m (iteratedCusp α (m + r)) = iteratedCusp α r
  | 0, r => by rw [Nat.zero_add, iteratedDeriv_zero]
  | m + 1, r => by
      rw [Nat.succ_add, iteratedDeriv_succ', deriv_iteratedCusp_succ hα0 hα1,
        iteratedDeriv_iteratedCusp_add hα0 hα1 m r]

private theorem exists_scalar_not_mem_littleHolder (k : ℕ) {α : ℝ≥0}
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ ψ : CkHolderSpace k α ℝ ℝ,
      ∀ t ∈ ball (0 : ℝ) 1,
        (_root_.iteratedFDeriv ℝ k ψ t) (fun _ : Fin k ↦ (1 : ℝ)) = ‖t‖ ^ (α : ℝ) := by
  let φ := iteratedCusp α k
  have hφ_cd : ContDiff ℝ k φ := contDiff_iteratedCusp hα0 hα1 k
  have hφ_top : iteratedDeriv k φ = fun t : ℝ ↦ ‖t‖ ^ (α : ℝ) := funext fun t ↦ by
    have ht := congrFun (iteratedDeriv_iteratedCusp_add hα0 hα1 k 0) t; rwa [Nat.add_zero] at ht
  let χ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hχs : tsupport χ ⊆ ball (0 : ℝ) 3 :=
    χ.tsupport_eq.symm ▸ closedBall_subset_ball (by norm_num : (2 : ℝ) < 3)
  choose Cφ hCφ using fun i : Fin (k + 1) ↦
    (isCompact_closedBall (0 : ℝ) 3).exists_bound_of_continuousOn
      (hφ_cd.continuous_iteratedFDeriv (by exact_mod_cast i.is_le)).continuousOn
  let M : ℝ≥0 := ∑ i : Fin (k + 1), (Cφ i).toNNReal
  have hφb : ∀ i ≤ k, ∀ x ∈ ball (0 : ℝ) 3, ‖_root_.iteratedFDeriv ℝ i φ x‖ ≤ M := by
    intro i hi x hx
    let idx : Fin (k + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
    exact (hCφ idx x (ball_subset_closedBall hx)).trans ((Real.le_coe_toNNReal _).trans
      (NNReal.coe_le_coe.2 (Finset.single_le_sum (f := fun j : Fin (k + 1) ↦ (Cφ j).toNNReal)
        (fun _ _ ↦ zero_le) (Finset.mem_univ idx))))
  choose Cχ hCχ using fun i : Fin (k + 2) ↦
    (χ.hasCompactSupport.iteratedFDeriv i).exists_bound_of_continuous
      ((χ.contDiff (n := k + 1)).continuous_iteratedFDeriv (by exact_mod_cast i.is_le))
  let N : ℝ≥0 := ∑ i : Fin (k + 2), (Cχ i).toNNReal
  have hχb : ∀ i ≤ k + 1, ∀ x : ℝ, ‖_root_.iteratedFDeriv ℝ i χ x‖ ≤ N := by
    intro i hi x
    let idx : Fin (k + 2) := ⟨i, Nat.lt_succ_of_le hi⟩
    exact (hCχ idx x).trans ((Real.le_coe_toNNReal _).trans
      (NNReal.coe_le_coe.2 (Finset.single_le_sum (f := fun j : Fin (k + 2) ↦ (Cχ j).toNNReal)
        (fun _ _ ↦ zero_le) (Finset.mem_univ idx))))
  have hφH : HolderOnWith 1 α (_root_.iteratedFDeriv ℝ k φ) (ball (0 : ℝ) 3) := by
    rw [iteratedFDeriv_eq_equiv_comp, hφ_top]
    exact ((ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) ℝ).isometry.comp_holderWith
      (holderWith_norm_rpow (E := ℝ) hα1)).holderOnWith _
  let ψ : CkHolderSpace k α ℝ ℝ :=
    cutoff hφ_cd.contDiffOn (χ.contDiff (n := k + 1)) isOpen_ball (convex_ball 0 3)
      hχs hα1 hφb hχb hφH
  refine ⟨ψ, fun t ht ↦ ?_⟩
  have heq := iteratedFDeriv_cutoff_eq hφ_cd.contDiffOn (χ.contDiff (n := k + 1))
    isOpen_ball (convex_ball 0 3) hχs hα1 hφb hχb hφH (χ.eventuallyEq_one_of_mem_ball ht) k
  change (_root_.iteratedFDeriv ℝ k ψ t) (fun _ ↦ 1) = ‖t‖ ^ (α : ℝ)
  rw [heq, ← iteratedDeriv_eq_iteratedFDeriv]
  exact congrFun hφ_top t

/-- **Properness of higher-order little Hölder subspaces across all orders `k ≥ 0`.** On nontrivial
real normed spaces `E` and `F`, for every `k : ℕ` and `0 < α ≤ 1` there exists
`f ∈ C_b^{k,α}(E, F)` with `f ∉ h^{k,α}(E, F)`. -/
theorem exists_not_mem_littleHolder [Nontrivial E] [Nontrivial F]
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ f : CkHolderSpace k α E F, f ∉ littleHolder k α E F := by
  obtain ⟨u₀, hu₀⟩ := exists_norm_eq E zero_le_one
  obtain ⟨ℓ, -, hℓu₀_raw⟩ := exists_dual_vector ℝ u₀ (by rw [hu₀]; exact one_ne_zero)
  have hℓu₀ : ℓ u₀ = 1 := by simpa [hu₀] using hℓu₀_raw
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : F)
  obtain ⟨ψ, hψ⟩ := exists_scalar_not_mem_littleHolder k hα0 hα1
  let S : ℝ →L[ℝ] F := (ContinuousLinearMap.id ℝ ℝ).smulRight v₀
  let f : CkHolderSpace k α E F := compLeftL S (compLinearL ℓ ψ)
  refine ⟨f, fun hf ↦ ?_⟩
  obtain ⟨δ, hδ, hδf⟩ := memLittleHolder_iff.1 (mem_littleHolder_iff.1 hf)
    (‖v₀‖ / 2) (half_pos (norm_pos_iff.2 hv₀))
  set t : ℝ := min δ 1 / 2
  have ht_pos : 0 < t := half_pos (lt_min hδ one_pos)
  have ht_lt : t < min δ 1 := half_lt_self (lt_min hδ one_pos)
  have heval (s : ℝ) (hs : s ∈ ball (0 : ℝ) 1) :
      (_root_.iteratedFDeriv ℝ k f (s • u₀)) (fun _ : Fin k ↦ u₀) = (‖s‖ ^ (α : ℝ)) • v₀ := by
    have h1 := iteratedFDeriv_eq f (Fin.last k) (s • u₀)
    change _root_.iteratedFDeriv ℝ k f (s • u₀) = f.iteratedFDeriv (Fin.last k) (s • u₀) at h1
    have hℓs : ℓ (s • u₀) = s := by simp [hℓu₀]
    rw [h1]
    simp only [f, iteratedFDeriv_compLeftL, iteratedFDeriv_compLinearL,
      ContinuousLinearMap.compContinuousMultilinearMap_coe,
      ContinuousMultilinearMap.compContinuousLinearMap_apply, Function.comp_apply,
      hℓs, hℓu₀, S, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply]
    have h2 := (iteratedFDeriv_eq ψ (Fin.last k) s).symm
    change ψ.iteratedFDeriv (Fin.last k) s = _root_.iteratedFDeriv ℝ k ψ s at h2
    rw [h2]; exact congrArg (· • v₀) (hψ s hs)
  have h_at_t : (_root_.iteratedFDeriv ℝ k f (t • u₀)) (fun _ ↦ u₀) = (t ^ (α : ℝ)) • v₀ := by
    rw [heval t (by rw [mem_ball_zero_iff, Real.norm_of_nonneg ht_pos.le]
                    exact ht_lt.trans_le (min_le_right _ _)),
      Real.norm_of_nonneg ht_pos.le]
  have h_at_0 : (_root_.iteratedFDeriv ℝ k f 0) (fun _ ↦ u₀) = 0 := by
    simpa [Real.zero_rpow (NNReal.coe_pos.2 hα0).ne'] using heval 0 (mem_ball_self one_pos)
  have hdist_x : dist (t • u₀) 0 = t := by
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le, hu₀, mul_one]
  have hop := (_root_.iteratedFDeriv ℝ k f (t • u₀) - _root_.iteratedFDeriv ℝ k f 0).le_opNorm
    (fun _ : Fin k ↦ u₀)
  simp only [_root_.sub_apply, h_at_t, h_at_0, sub_zero, norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le _), Finset.prod_const, hu₀, one_pow,
    mul_one, ← dist_eq_norm] at hop
  have hsmall := hδf (t • u₀) 0 (by rw [hdist_x]; exact ht_lt.trans_le (min_le_left _ _))
  rw [hdist_x] at hsmall
  have htα_pos : 0 < t ^ (α : ℝ) := Real.rpow_pos_of_pos ht_pos _
  have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.2 hv₀
  nlinarith [hop.trans hsmall]

/-- **Properness of `h^{k,α}(E, F)`.** When `E` and `F` are nontrivial real normed vector spaces,
`k ∈ ℕ`, and `0 < α ≤ 1`, the higher-order little Hölder subspace `h^{k,α}(E, F)` is a proper
subspace of `C_b^{k,α}(E, F)`. -/
theorem littleHolder_ne_top [Nontrivial E] [Nontrivial F] (hα0 : 0 < α) (hα1 : α ≤ 1) :
    littleHolder k α E F ≠ ⊤ := fun htop ↦ by
  obtain ⟨f, hf⟩ := exists_not_mem_littleHolder (k := k) (E := E) (F := F) hα0 hα1
  exact hf (htop ▸ Submodule.mem_top)

end LittleHolder

end CkHolderSpace

end TauCeti
