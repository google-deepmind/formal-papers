module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Iterated
public import TauCeti.Analysis.Sobolev.Wkp.Zero

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.IteratedGradient.Multilinear
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Contraction

/-!
# Zero-Boundary Sobolev Derivative Stability and 1D `C^{n-1}` Representatives

Builds on the upstream `TauCeti.Wkp` operators (`toOrderL`, `lineDerivL`, `iteratedLineDerivL`,
and `iteratedLineDerivZeroL`) to establish:

1. **Zero-boundary stability and `Wkp0` operators** (in arbitrary finite-dimensional real inner
   product spaces `E`): `TauCeti.Wkp.lineDerivL_mem_wkp0Submodule`, `TauCeti.Wkp0.lineDerivL`,
   `TauCeti.Wkp.toOrderL_mem_wkp0Submodule`, `TauCeti.Wkp0.toOrderL`,
   `TauCeti.Wkp.iteratedLineDerivL_mem_wkp0Submodule`, `TauCeti.Wkp0.iteratedLineDerivL`,
   `TauCeti.Wkp0.iteratedLineDerivZeroL`, and the weak-derivative relation
   `TauCeti.Wkp.hasWeakLineDerivOn_iteratedLineDerivZeroL`.
2. **Exact 1D top-derivative norm identity**: `TauCeti.Wkp.norm_iteratedLineDerivZeroL_one_succ`
   and `TauCeti.Wkp.norm_iteratedLineDerivZeroL_one_eq`.
3. **`C^{n-1}([a, b])` derivative representatives & boundary vanishing**:
   `TauCeti.Wkp.intervalDerivOneL`, `TauCeti.Wkp.intervalDerivRepL`, FTC, `C^{n-1}(a, b)`
   regularity, and vanishing of all derivatives of order `< n` at `a` and `b` on
   `W^{n,p}_0(a, b)`.

## References

* T. A. Garmanova, I. A. Sheipak, *On Sharp Estimates of Derivatives of Even Order*,
  arXiv:2606.22646 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti TopologicalSpace intervalIntegral
open scoped ContDiff Distributions ENNReal Interval Topology

/-! ### Section 1: Zero-boundary stability of `Wkp` derivative and truncation operators -/

section ZeroBoundaryStability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

namespace TauCeti.Wkp

/-- On test functions, `Wkp.lineDerivL v k` acts as `TestFunction.lineDerivCLM ℝ v`. -/
theorem lineDerivL_ofTestFunctionₗ (v : E) (k : ℕ) (φ : 𝓓(Omega, ℝ)) :
    Wkp.lineDerivL (mu := mu) (Omega := Omega) (p := p) v k (Wkp.ofTestFunctionₗ (k + 1) φ) =
      Wkp.ofTestFunctionₗ k (TestFunction.lineDerivCLM ℝ v φ) := by
  refine Wkp.lineDerivL_eq_of_hasWeakLineDerivOn ?_
  rw [Wkp.value_ofTestFunctionₗ, Wkp.value_ofTestFunctionₗ]
  have hdiff : HasWeakLineDerivOn mu Omega (φ : E → ℝ)
      (fun x ↦ lineDeriv ℝ (φ : E → ℝ) x v) v :=
    ((hasWeakFDerivOn_of_differentiableOn
      ((φ.contDiff.continuous_fderiv (by simp)).locallyIntegrable.locallyIntegrableOn _)
      (fun x _ ↦ φ.contDiff.differentiable (by simp) x)).hasWeakLineDerivOn v).congr_ae_deriv
      (Eventually.of_forall fun x ↦
        (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv.symm)
  refine (hdiff.congr_ae
    (EventuallyEq.symm (testFunctionLp_apply_ae (mu := mu) p φ))).congr_ae_deriv ?_
  filter_upwards [testFunctionLp_apply_ae (mu := mu) p (TestFunction.lineDerivCLM ℝ v φ)]
    with x hx
  have hcoe : (TestFunction.lineDerivCLM ℝ v φ : 𝓓(Omega, ℝ)) x =
      lineDeriv ℝ (φ : E → ℝ) x v :=
    TestFunction.lineDerivCLM_apply_of_le (𝕜 := ℝ) (n := ⊤) (k := ⊤) le_top
  exact hcoe.symm.trans hx.symm

/-- `Wkp.lineDerivL` preserves the zero-boundary Sobolev subspace `W^{k,p}_0(Ω)`. -/
theorem lineDerivL_mem_wkp0Submodule (v : E) (k : ℕ) {u : Wkp mu Omega p (k + 1)}
    (hu : u ∈ wkp0Submodule mu Omega p (k + 1)) :
    Wkp.lineDerivL v k u ∈ wkp0Submodule mu Omega p k := by
  refine wkp0Submodule_subset_of_isClosed (k + 1)
    ((wkp0Submodule mu Omega p k).isClosed.preimage
      (Wkp.lineDerivL (mu := mu) (Omega := Omega) (p := p) v k).continuous) (fun φ ↦ ?_) hu
  rw [Set.mem_preimage, Wkp.lineDerivL_ofTestFunctionₗ]
  exact Wkp.ofTestFunctionₗ_mem_wkp0Submodule k _

/-- `Wkp.toOrderL` preserves the zero-boundary Sobolev subspace `W^{k,p}_0(Ω)`. -/
theorem toOrderL_mem_wkp0Submodule {j n : ℕ} (hjn : j ≤ n) {u : Wkp mu Omega p n}
    (hu : u ∈ wkp0Submodule mu Omega p n) :
    Wkp.toOrderL hjn u ∈ wkp0Submodule mu Omega p j := by
  induction n with
  | zero =>
    obtain rfl : j = 0 := Nat.le_zero.mp hjn
    simpa only [Wkp.toOrderL_self, ContinuousLinearMap.id_apply] using hu
  | succ n ih =>
    rcases eq_or_lt_of_le hjn with rfl | hlt
    · simpa only [Wkp.toOrderL_self, ContinuousLinearMap.id_apply] using hu
    · have hjn' : j ≤ n := Nat.lt_succ_iff.mp hlt
      rw [Wkp.toOrderL_succ hjn' hjn, ContinuousLinearMap.comp_apply, Wkp.lowerOrderL_apply]
      exact ih hjn' (Wkp.lowerOrder_mem_wkp0Submodule n hu)

/-- `Wkp.iteratedLineDerivL` preserves the zero-boundary Sobolev subspace `W^{k,p}_0(Ω)`. -/
theorem iteratedLineDerivL_mem_wkp0Submodule :
    ∀ {k j : ℕ} (m : Fin j → E) {u : Wkp mu Omega p (k + j)},
      u ∈ wkp0Submodule mu Omega p (k + j) →
        Wkp.iteratedLineDerivL k j m u ∈ wkp0Submodule mu Omega p k
  | _, 0, _, _, hu => by
    rw [Wkp.iteratedLineDerivL_zero]; exact hu
  | k, j + 1, m, u, hu => by
    rw [Wkp.iteratedLineDerivL_succ, ContinuousLinearMap.comp_apply]
    exact Wkp.iteratedLineDerivL_mem_wkp0Submodule (Fin.tail m)
      (Wkp.lineDerivL_mem_wkp0Submodule (m 0) (k + j) hu)

private lemma hasWeakLineDerivOn_iteratedLineDerivZeroL_lowerOrder :
    ∀ {k : ℕ} (v : E) (m : Fin k → E) (u : Wkp mu Omega p (k + 1)),
      HasWeakLineDerivOn mu Omega
        (Wkp.iteratedLineDerivZeroL k m (Wkp.lowerOrder k u))
        (Wkp.iteratedLineDerivZeroL (k + 1) (Fin.cons v m) u) v
  | 0, v, m, u => by
    rw [Wkp.iteratedLineDerivZeroL_zero, ContinuousLinearMap.id_apply,
      Wkp.iteratedLineDerivZeroL_one]
    have h0 : Wkp.value 0 (Wkp.lowerOrder 0 u) = Wkp.value 1 u := (Wkp.value_succ 0 u).symm
    rw [Wkp.value_zero] at h0
    rw [h0]
    simpa only [Fin.cons_zero, Wkp.value_zero] using Wkp.hasWeakLineDerivOn_lineDerivL v 0 u
  | k + 1, v, m, u => by
    have hL : Wkp.iteratedLineDerivZeroL (k + 1) m (Wkp.lowerOrder (k + 1) u) =
        Wkp.iteratedLineDerivZeroL k (Fin.tail m)
          (Wkp.lowerOrder k (Wkp.lineDerivL (m 0) (k + 1) u)) := by
      rw [Wkp.iteratedLineDerivZeroL_succ, ContinuousLinearMap.comp_apply,
        Wkp.lowerOrder_lineDerivL]
    have hR : Wkp.iteratedLineDerivZeroL (k + 2) (Fin.cons v m) u =
        Wkp.iteratedLineDerivZeroL (k + 1) (Fin.cons v (Fin.tail m))
          (Wkp.lineDerivL (m 0) (k + 1) u) := by
      rw [Wkp.iteratedLineDerivZeroL_succ, ContinuousLinearMap.comp_apply,
        Fin.cons_zero, Fin.tail_cons,
        Wkp.iteratedLineDerivZeroL_succ, ContinuousLinearMap.comp_apply,
        Wkp.lineDerivL_comm,
        Wkp.iteratedLineDerivZeroL_succ, ContinuousLinearMap.comp_apply,
        Fin.cons_zero, Fin.tail_cons]
    rw [hL, hR]
    exact hasWeakLineDerivOn_iteratedLineDerivZeroL_lowerOrder v (Fin.tail m)
      (Wkp.lineDerivL (m 0) (k + 1) u)

/-- Consecutive `Wkp.iteratedLineDerivZeroL` projections form a weak line-derivative pair. -/
theorem hasWeakLineDerivOn_iteratedLineDerivZeroL {k n : ℕ} (hk : k < n) (v : E)
    (m : Fin k → E) (u : Wkp mu Omega p n) :
    HasWeakLineDerivOn mu Omega
      (Wkp.iteratedLineDerivZeroL k m (Wkp.toOrderL hk.le u))
      (Wkp.iteratedLineDerivZeroL (k + 1) (Fin.cons v m) (Wkp.toOrderL hk u)) v := by
  have h := hasWeakLineDerivOn_iteratedLineDerivZeroL_lowerOrder v m (Wkp.toOrderL hk u)
  rwa [Wkp.lowerOrder_toOrderL] at h

end TauCeti.Wkp

namespace TauCeti.Wkp0

/-- Continuous directional derivative `W^{k+1,p}_0(Ω) →L[ℝ] W^{k,p}_0(Ω)`. -/
def lineDerivL (v : E) (k : ℕ) :
    Wkp0 mu Omega p (k + 1) →L[ℝ] Wkp0 mu Omega p k :=
  ((Wkp.lineDerivL v k).comp
    (wkp0Submodule mu Omega p (k + 1)).toSubmodule.subtypeL).codRestrict
    (wkp0Submodule mu Omega p k).toSubmodule
    (fun u ↦ Wkp.lineDerivL_mem_wkp0Submodule v k u.property)

/-- Coercion of `Wkp0.lineDerivL` to the ambient `Wkp` space. -/
theorem coe_lineDerivL (v : E) (k : ℕ) (u : Wkp0 mu Omega p (k + 1)) :
    (Wkp0.lineDerivL v k u : Wkp mu Omega p k) =
      Wkp.lineDerivL v k (u : Wkp mu Omega p (k + 1)) := by rfl

/-- On test functions, `Wkp0.lineDerivL` acts as `TestFunction.lineDerivCLM ℝ v`. -/
theorem lineDerivL_ofTestFunctionₗ (v : E) (k : ℕ) (φ : 𝓓(Omega, ℝ)) :
    Wkp0.lineDerivL (mu := mu) (Omega := Omega) (p := p) v k (Wkp0.ofTestFunctionₗ (k + 1) φ) =
      Wkp0.ofTestFunctionₗ k (TestFunction.lineDerivCLM ℝ v φ) := by
  apply Subtype.ext
  rw [Wkp0.coe_lineDerivL, Wkp0.coe_ofTestFunctionₗ, Wkp0.coe_ofTestFunctionₗ,
    Wkp.lineDerivL_ofTestFunctionₗ]

/-- Continuous order truncation `W^{n,p}_0(Ω) →L[ℝ] W^{j,p}_0(Ω)` for `j ≤ n`. -/
def toOrderL {j n : ℕ} (hjn : j ≤ n) :
    Wkp0 mu Omega p n →L[ℝ] Wkp0 mu Omega p j :=
  ((Wkp.toOrderL hjn).comp
    (wkp0Submodule mu Omega p n).toSubmodule.subtypeL).codRestrict
    (wkp0Submodule mu Omega p j).toSubmodule
    (fun u ↦ Wkp.toOrderL_mem_wkp0Submodule hjn u.property)

/-- Coercion of `Wkp0.toOrderL` to the ambient `Wkp` space. -/
theorem coe_toOrderL {j n : ℕ} (hjn : j ≤ n) (u : Wkp0 mu Omega p n) :
    (Wkp0.toOrderL hjn u : Wkp mu Omega p j) =
      Wkp.toOrderL hjn (u : Wkp mu Omega p n) := by rfl

/-- Continuous iterated directional derivative `W^{k+j,p}_0(Ω) →L[ℝ] W^{k,p}_0(Ω)`. -/
def iteratedLineDerivL (k j : ℕ) (m : Fin j → E) :
    Wkp0 mu Omega p (k + j) →L[ℝ] Wkp0 mu Omega p k :=
  ((Wkp.iteratedLineDerivL k j m).comp
    (wkp0Submodule mu Omega p (k + j)).toSubmodule.subtypeL).codRestrict
    (wkp0Submodule mu Omega p k).toSubmodule
    (fun u ↦ Wkp.iteratedLineDerivL_mem_wkp0Submodule m u.property)

/-- Coercion of `Wkp0.iteratedLineDerivL` to the ambient `Wkp` space. -/
theorem coe_iteratedLineDerivL (k j : ℕ) (m : Fin j → E) (u : Wkp0 mu Omega p (k + j)) :
    (Wkp0.iteratedLineDerivL k j m u : Wkp mu Omega p k) =
      Wkp.iteratedLineDerivL k j m (u : Wkp mu Omega p (k + j)) := by rfl

/-- Order-zero iterated directional derivative `W^{j,p}_0(Ω) →L[ℝ] L^p(Ω)`. -/
def iteratedLineDerivZeroL (j : ℕ) (m : Fin j → E) :
    Wkp0 mu Omega p j →L[ℝ] Lp ℝ p (mu.restrict Omega) :=
  (Wkp.iteratedLineDerivZeroL j m).comp
    (wkp0Submodule mu Omega p j).toSubmodule.subtypeL

/-- Evaluation of `Wkp0.iteratedLineDerivZeroL` agrees with `Wkp.iteratedLineDerivZeroL`. -/
@[simp]
theorem iteratedLineDerivZeroL_apply (j : ℕ) (m : Fin j → E) (u : Wkp0 mu Omega p j) :
    Wkp0.iteratedLineDerivZeroL j m u =
      Wkp.iteratedLineDerivZeroL j m (u : Wkp mu Omega p j) := by rfl

end TauCeti.Wkp0

end ZeroBoundaryStability

/-! ### Section 2: Exact 1D top-derivative norm identity -/

section OneDimNorm

namespace TauCeti.Wkp

/-- Exact 1D norm identity at successor order `k + 1`:
`‖Wkp.iteratedLineDerivZeroL (k + 1) (fun _ ↦ 1) u‖ = ‖Wkp.iteratedGradient k u‖`. -/
theorem norm_iteratedLineDerivZeroL_one_succ {mu : Measure ℝ} [mu.IsAddHaarMeasure]
    {Omega : Opens ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (k : ℕ) (u : Wkp mu Omega p (k + 1)) :
    ‖Wkp.iteratedLineDerivZeroL (k + 1) (fun _ ↦ (1 : ℝ)) u‖ = ‖Wkp.iteratedGradient k u‖ := by
  let e : IteratedGradient ℝ k ≃ₗᵢ[ℝ] ℝ :=
    (IteratedGradient.toContinuousMultilinearMapₗᵢ ℝ k).trans
      (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin (k + 1)) ℝ).symm
  have he : IteratedGradient.evalTupleL k ((fun _ : Fin (k + 1) ↦ (1 : ℝ)) ∘ Fin.rev) =
      (e : IteratedGradient ℝ k →L[ℝ] ℝ) := by
    ext G
    change IteratedGradient.evalTupleL k (fun _ ↦ (1 : ℝ)) G =
      (IteratedGradient.toContinuousMultilinearMapₗᵢ ℝ k G) (fun _ ↦ (1 : ℝ))
    rw [IteratedGradient.toContinuousMultilinearMapₗᵢ_apply]
    rfl
  rw [Wkp.iteratedLineDerivZeroL_succ_eq_evalTupleL_compLp, he, Lp.norm_def, Lp.norm_def]
  congr 1
  refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
  filter_upwards [(e : IteratedGradient ℝ k →L[ℝ] ℝ).coeFn_compLp (Wkp.iteratedGradient k u)]
    with x hx
  exact (congrArg norm hx).trans (e.norm_map _)

/-- Exact 1D norm identity for `1 ≤ n`:
`‖Wkp.iteratedLineDerivZeroL n (fun _ ↦ 1) u‖ = ‖Wkp.iteratedGradient (n - 1) _‖`. -/
theorem norm_iteratedLineDerivZeroL_one_eq {mu : Measure ℝ} [mu.IsAddHaarMeasure]
    {Omega : Opens ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {n : ℕ} (hn : 1 ≤ n)
    (u : Wkp mu Omega p n) :
    ‖Wkp.iteratedLineDerivZeroL n (fun _ ↦ (1 : ℝ)) u‖ =
      ‖Wkp.iteratedGradient (n - 1) ((Nat.sub_add_cancel hn).symm ▸ u)‖ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  exact Wkp.norm_iteratedLineDerivZeroL_one_succ k u

end TauCeti.Wkp

end OneDimNorm

/-! ### Section 3: `C^{n-1}([a, b])` derivative representatives and boundary vanishing -/

section DerivativeRepresentatives

namespace TauCeti.Wkp

/-- Continuous linear reduction taking the `k`-th weak derivative of `u ∈ W^{n,p}(a, b)`
(`k < n`) into `W^{1,p}(a, b)`. -/
def intervalDerivOneL (a b : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ} (k : ℕ) (hk : k < n) :
    Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p n →L[ℝ] W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p :=
  (Wkp.iteratedLineDerivL 1 k (fun _ ↦ (1 : ℝ))).comp
    (Wkp.toOrderL (by omega : 1 + k ≤ n))

/-- The `L^p` value of `Wkp.intervalDerivOneL a b p k hk u` is `Wkp.iteratedLineDerivZeroL` at
order `k`. -/
theorem value_intervalDerivOneL {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {n : ℕ} (k : ℕ)
    (hk : k < n) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p n) :
    W1p.value (Wkp.intervalDerivOneL a b p k hk u) =
      Wkp.iteratedLineDerivZeroL k (fun _ ↦ (1 : ℝ)) (Wkp.toOrderL hk.le u) := by
  let v : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 1 := Wkp.intervalDerivOneL a b p k hk u
  rw [(Wkp.value_one v).symm]
  change Wkp.value 1 (Wkp.iteratedLineDerivL 1 k (fun _ ↦ (1 : ℝ))
    (Wkp.toOrderL (by omega : 1 + k ≤ n) u)) = _
  rw [Wkp.value_iteratedLineDerivL_eq_iteratedLineDerivZeroL, Wkp.toOrderL_toOrderL]

/-- The weak gradient of `Wkp.intervalDerivOneL a b p k hk u` is `Wkp.iteratedLineDerivZeroL` at
order `k + 1`. -/
theorem gradient_intervalDerivOneL {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {n : ℕ} (k : ℕ)
    (hk : k < n) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p n) :
    W1p.gradient (Wkp.intervalDerivOneL a b p k hk u) =
      Wkp.iteratedLineDerivZeroL (k + 1) (fun _ ↦ (1 : ℝ)) (Wkp.toOrderL hk u) := by
  have hw := (W1p.hasWeakFDerivOn (Wkp.intervalDerivOneL a b p k hk u)).hasWeakLineDerivOn (1 : ℝ)
  have hw1 : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (Wkp.iteratedLineDerivZeroL k (fun _ ↦ (1 : ℝ)) (Wkp.toOrderL hk.le u))
      (W1p.gradient (Wkp.intervalDerivOneL a b p k hk u)) 1 := by
    rw [← Wkp.value_intervalDerivOneL k hk u]
    exact hw.congr_ae_deriv (Eventually.of_forall fun x ↦ by simp [innerSL_apply_apply])
  have hcons : Fin.cons (1 : ℝ) (fun _ : Fin k ↦ (1 : ℝ)) = fun _ : Fin (k + 1) ↦ (1 : ℝ) := by
    ext i; cases i using Fin.cases <;> rfl
  have hw2 := Wkp.hasWeakLineDerivOn_iteratedLineDerivZeroL hk (1 : ℝ) (fun _ ↦ (1 : ℝ)) u
  rw [hcons] at hw2
  exact Lp.ext (hw1.ae_eq hw2)

/-- `Wkp.intervalDerivOneL` sends `W^{n,p}_0(a, b)` into `W^{1,p}_0(a, b)`. -/
theorem intervalDerivOneL_mem_w1p0Submodule {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {n : ℕ}
    (k : ℕ) (hk : k < n) {u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p n}
    (hu : u ∈ wkp0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ p n) :
    Wkp.intervalDerivOneL a b p k hk u ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ p := by
  rw [← wkp0Submodule_one]
  exact Wkp.iteratedLineDerivL_mem_wkp0Submodule (fun _ ↦ (1 : ℝ))
    (Wkp.toOrderL_mem_wkp0Submodule (by omega : 1 + k ≤ n) hu)

/-- Continuous representative in `C([a, b], ℝ)` of the `k`-th weak derivative (`k < n`) of
`u ∈ W^{n,p}(a, b)`. -/
def intervalDerivRepL {a b : ℝ} (hab : a < b) {p : ℝ≥0∞} [Fact (1 ≤ p)] {n : ℕ} (k : ℕ)
    (hk : k < n) :
    Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p n →L[ℝ] C(Icc a b, ℝ) :=
  (W1p.intervalRepresentativeL hab).comp (Wkp.intervalDerivOneL a b p k hk)

/-- Definitional expansion of `Wkp.intervalDerivRepL`. -/
theorem intervalDerivRepL_def {a b : ℝ} (hab : a < b) {p : ℝ≥0∞} [Fact (1 ≤ p)] {n : ℕ}
    (k : ℕ) (hk : k < n) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p n) :
    Wkp.intervalDerivRepL hab k hk u =
      W1p.intervalRepresentativeL hab (Wkp.intervalDerivOneL a b p k hk u) := by rfl

/-- Almost everywhere on `(a, b)`, the `k`-th weak derivative (`k < n`) equals
`Wkp.intervalDerivRepL hab k hk u`. -/
theorem value_ae_eq_intervalDerivRepL {a b : ℝ} (hab : a < b) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {n : ℕ} (k : ℕ) (hk : k < n) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p n) :
    (Wkp.iteratedLineDerivZeroL k (fun _ ↦ (1 : ℝ)) (Wkp.toOrderL hk.le u) : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo a b)]
        fun t ↦ Wkp.intervalDerivRepL hab k hk u (projIcc a b hab.le t) := by
  rw [Wkp.intervalDerivRepL_def, ← Wkp.value_intervalDerivOneL k hk u]
  exact W1p.value_ae_eq_intervalRepresentativeL hab _

/-- At order `k = 0`, `Wkp.value n u` equals `Wkp.intervalDerivRepL hab 0 hn u` a.e. on
`(a, b)`. -/
theorem value_ae_eq_intervalDerivRepL_zero {a b : ℝ} (hab : a < b) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {n : ℕ} (hn : 0 < n) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p n) :
    (Wkp.value n u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ Wkp.intervalDerivRepL hab 0 hn u (projIcc a b hab.le t) := by
  have h := Wkp.value_ae_eq_intervalDerivRepL hab 0 hn u
  rwa [Wkp.iteratedLineDerivZeroL_zero, ContinuousLinearMap.id_apply,
    Wkp.toOrderL_zero_left_apply] at h

/-- Uniqueness characterization of `Wkp.intervalDerivRepL` via almost-everywhere equality on
`(a, b)`. -/
theorem intervalDerivRepL_eq_iff {a b : ℝ} (hab : a < b) {p : ℝ≥0∞} [Fact (1 ≤ p)] {n : ℕ}
    (k : ℕ) (hk : k < n) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p n) (w : C(Icc a b, ℝ)) :
    Wkp.intervalDerivRepL hab k hk u = w ↔
      (Wkp.iteratedLineDerivZeroL k (fun _ ↦ (1 : ℝ)) (Wkp.toOrderL hk.le u) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo a b)] fun t ↦ w (projIcc a b hab.le t) := by
  rw [Wkp.intervalDerivRepL_def, W1p.intervalRepresentativeL_eq_iff hab,
    Wkp.value_intervalDerivOneL]

/-- Fundamental theorem of calculus on `[a, b]` for `Wkp.intervalDerivRepL hab k hk u` (`k < n`).
-/
theorem integral_intervalDerivRepL_eq_sub {a b : ℝ} (hab : a < b) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {n : ℕ} (k : ℕ) (hk : k < n) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p n) (s t : Icc a b) :
    ∫ r in s.val..t.val,
        (Wkp.iteratedLineDerivZeroL (k + 1) (fun _ ↦ (1 : ℝ)) (Wkp.toOrderL hk u) : ℝ → ℝ) r =
      Wkp.intervalDerivRepL hab k hk u t - Wkp.intervalDerivRepL hab k hk u s := by
  rw [Wkp.intervalDerivRepL_def, ← Wkp.gradient_intervalDerivOneL k hk u]
  exact W1p.integral_gradient_eq_intervalRepresentativeL_sub hab _ s t

/-- Top-order fundamental theorem of calculus on `[a, b]` (`k = n - 1`, `1 ≤ n`) against
`Wkp.iteratedLineDerivZeroL`. -/
theorem integral_iteratedLineDerivZeroL_eq_sub {a b : ℝ} (hab : a < b) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {n : ℕ} (hn : 1 ≤ n) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p n) (s t : Icc a b) :
    ∫ r in s.val..t.val, (Wkp.iteratedLineDerivZeroL n (fun _ ↦ (1 : ℝ)) u : ℝ → ℝ) r =
      Wkp.intervalDerivRepL hab (n - 1) (Nat.sub_lt hn zero_lt_one) u t -
        Wkp.intervalDerivRepL hab (n - 1) (Nat.sub_lt hn zero_lt_one) u s := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  have h := Wkp.integral_intervalDerivRepL_eq_sub hab m (Nat.lt_succ_self m) u s t
  rwa [Wkp.toOrderL_self, ContinuousLinearMap.id_apply] at h

/-- Classical differentiability on `(a, b)` of `Wkp.intervalDerivRepL hab k _ u` for `k + 1 < n`. -/
theorem hasDerivAt_intervalDerivRepL {a b : ℝ} (hab : a < b) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {n k : ℕ} (hk' : k + 1 < n) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p n) {x : ℝ}
    (hx : x ∈ Ioo a b) :
    HasDerivAt
      (fun t ↦ Wkp.intervalDerivRepL hab k (Nat.lt_of_succ_lt hk') u (projIcc a b hab.le t))
      (Wkp.intervalDerivRepL hab (k + 1) hk' u ⟨x, Ioo_subset_Icc_self hx⟩) x := by
  set F : ℝ → ℝ :=
    fun t ↦ Wkp.intervalDerivRepL hab k (Nat.lt_of_succ_lt hk') u (projIcc a b hab.le t)
  set G : ℝ → ℝ := fun t ↦ Wkp.intervalDerivRepL hab (k + 1) hk' u (projIcc a b hab.le t)
  have hGcont : Continuous G :=
    (Wkp.intervalDerivRepL hab (k + 1) hk' u).continuous.comp continuous_projIcc
  have hprim : HasDerivAt (fun t ↦ F a + ∫ s in a..t, G s) (G x) x := by
    simpa using (intervalIntegral.integral_hasDerivAt_right (hGcont.intervalIntegrable a x)
      (hGcont.stronglyMeasurableAtFilter volume (𝓝 x)) hGcont.continuousAt).const_add (F a)
  have hEq : F =ᶠ[𝓝 x] fun t ↦ F a + ∫ s in a..t, G s := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
    have hftc := Wkp.integral_intervalDerivRepL_eq_sub hab k (Nat.lt_of_succ_lt hk') u
      ⟨a, left_mem_Icc.2 hab.le⟩ ⟨t, Ioo_subset_Icc_self ht⟩
    have hint : ∫ s in a..t, (Wkp.iteratedLineDerivZeroL (k + 1) (fun _ ↦ (1 : ℝ))
          (Wkp.toOrderL (Nat.lt_of_succ_lt hk') u) : ℝ → ℝ) s =
        ∫ s in a..t, G s := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1
        (Wkp.value_ae_eq_intervalDerivRepL hab (k + 1) hk' u)] with s hs hsI
      rw [uIoc_of_le ht.1.le] at hsI
      exact hs ⟨hsI.1, hsI.2.trans_lt ht.2⟩
    have hFa : F a = Wkp.intervalDerivRepL hab k (Nat.lt_of_succ_lt hk') u
        ⟨a, left_mem_Icc.2 hab.le⟩ := by simp [F]
    have hFt : F t = Wkp.intervalDerivRepL hab k (Nat.lt_of_succ_lt hk') u
        ⟨t, Ioo_subset_Icc_self ht⟩ := by simp [F, projIcc_of_mem hab.le (Ioo_subset_Icc_self ht)]
    linarith [hftc, hint, hFa, hFt]
  have hGx : G x = Wkp.intervalDerivRepL hab (k + 1) hk' u ⟨x, Ioo_subset_Icc_self hx⟩ := by
    simp [G, projIcc_of_mem hab.le (Ioo_subset_Icc_self hx)]
  rw [← hGx]
  exact hprim.congr_of_eventuallyEq hEq

/-- The order-`k` representative of `u ∈ W^{n,p}(a, b)` is `C^m(a, b)` whenever `k + m < n`. -/
theorem contDiffOn_intervalDerivRepL {a b : ℝ} (hab : a < b) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {n : ℕ} :
    ∀ (m k : ℕ) (hkm : k + m < n) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p n),
      ContDiffOn ℝ m
        (fun t ↦ Wkp.intervalDerivRepL (n := n) hab k (by omega) u (projIcc a b hab.le t))
        (Ioo a b)
  | 0, k, hkm, u => by
    rw [Nat.cast_zero, contDiffOn_zero]
    exact ((Wkp.intervalDerivRepL (n := n) hab k (by omega) u).continuous.comp
      continuous_projIcc).continuousOn
  | m + 1, k, hkm, u => by
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun x hx ↦
      (Wkp.hasDerivAt_intervalDerivRepL hab (by omega : k + 1 < n) u hx).differentiableAt
        |>.differentiableWithinAt, by simp, ?_⟩
    exact (Wkp.contDiffOn_intervalDerivRepL hab m (k + 1) (by omega) u).congr fun x hx ↦ by
      have hd := (Wkp.hasDerivAt_intervalDerivRepL hab (by omega : k + 1 < n) u hx).deriv
      simpa only [projIcc_of_mem hab.le (Ioo_subset_Icc_self hx)] using hd

/-- The canonical continuous representative of `u ∈ W^{n,p}(a, b)` (`1 ≤ n`) is `C^{n-1}` on
`(a, b)`. -/
theorem contDiffOn_intervalDerivRepL_zero {a b : ℝ} (hab : a < b) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {n : ℕ} (hn : 1 ≤ n) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p n) :
    ContDiffOn ℝ (n - 1 : ℕ)
      (fun t ↦ Wkp.intervalDerivRepL hab 0 hn u (projIcc a b hab.le t)) (Ioo a b) :=
  Wkp.contDiffOn_intervalDerivRepL hab (n - 1) 0 (by omega) u

/-- On `(a, b)`, the `j`-th classical derivative (`j < n`) of the canonical representative equals
`Wkp.intervalDerivRepL hab j hj u`. -/
theorem iteratedDeriv_intervalDerivRepL_zero {a b : ℝ} (hab : a < b) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {n : ℕ} (hn : 0 < n) :
    ∀ (j : ℕ) (hj : j < n) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p n) {x : ℝ}
      (hx : x ∈ Ioo a b),
      iteratedDeriv j (fun t ↦ Wkp.intervalDerivRepL hab 0 hn u (projIcc a b hab.le t)) x =
        Wkp.intervalDerivRepL hab j hj u ⟨x, Ioo_subset_Icc_self hx⟩
  | 0, _, _, _, hx => by
    simp only [iteratedDeriv_zero, projIcc_of_mem hab.le (Ioo_subset_Icc_self hx)]
  | j + 1, hj, u, x, hx => by
    have hnhds : (fun t ↦ iteratedDeriv j
        (fun s ↦ Wkp.intervalDerivRepL hab 0 hn u (projIcc a b hab.le s)) t) =ᶠ[𝓝 x]
        fun t ↦ Wkp.intervalDerivRepL hab j (Nat.lt_of_succ_lt hj) u (projIcc a b hab.le t) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
      rw [Wkp.iteratedDeriv_intervalDerivRepL_zero hab hn j (Nat.lt_of_succ_lt hj) u ht,
        projIcc_of_mem hab.le (Ioo_subset_Icc_self ht)]
    rw [iteratedDeriv_succ, hnhds.deriv_eq]
    exact (Wkp.hasDerivAt_intervalDerivRepL hab hj u hx).deriv

end TauCeti.Wkp

namespace TauCeti.Wkp0

/-- Every derivative representative of order `k < n` of `u ∈ W^{n,p}_0(a, b)` vanishes at `a`. -/
theorem intervalDerivRepL_left_eq_zero {a b : ℝ} (hab : a < b) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {n : ℕ} (k : ℕ) (hk : k < n) (u : Wkp0 volume ⟨Ioo a b, isOpen_Ioo⟩ p n) :
    Wkp.intervalDerivRepL hab k hk (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p n)
        ⟨a, left_mem_Icc.2 hab.le⟩ = 0 := by
  have htr := W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hab
    (Wkp.intervalDerivOneL_mem_w1p0Submodule k hk u.property)
  rw [W1p.intervalTraceL_apply] at htr
  rw [Wkp.intervalDerivRepL_def]
  exact congrArg Prod.fst htr

/-- Every derivative representative of order `k < n` of `u ∈ W^{n,p}_0(a, b)` vanishes at `b`. -/
theorem intervalDerivRepL_right_eq_zero {a b : ℝ} (hab : a < b) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {n : ℕ} (k : ℕ) (hk : k < n) (u : Wkp0 volume ⟨Ioo a b, isOpen_Ioo⟩ p n) :
    Wkp.intervalDerivRepL hab k hk (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p n)
        ⟨b, right_mem_Icc.2 hab.le⟩ = 0 := by
  have htr := W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hab
    (Wkp.intervalDerivOneL_mem_w1p0Submodule k hk u.property)
  rw [W1p.intervalTraceL_apply] at htr
  rw [Wkp.intervalDerivRepL_def]
  exact congrArg Prod.snd htr

end TauCeti.Wkp0

end DerivativeRepresentatives

end
