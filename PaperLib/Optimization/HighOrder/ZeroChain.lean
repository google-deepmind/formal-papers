module

public import PaperLib.Optimization.HighOrder.Taylor
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Notation
public import Mathlib.Probability.Process.Filtration

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.HasLawExists
import Mathlib.Probability.Moments.Basic

/-!
# Vector, Tensor, and Oracle Support Progression and Probability-`ρ` Zero-Chains

Paper-independent framework for coordinate support and 1-based progression of vectors,
continuous multilinear forms, higher-order Fréchet derivatives, and stochastic derivative
oracles, together with the Arjevani–Carmon–Duchi–Foster–Srebro–Woodworth (2023)
probability-`ρ` zero-chain progression bounds.

## Main declarations

- **Vector support and progression**: `Optimization.vecSupport`, `Optimization.vecProg`, with
  `@[simp, grind =]` membership, monotonicity, coordinate vanishing, and successor
  characterizations.
- **Tensor and derivative progression**: `Optimization.tensorSupport`, `Optimization.tensorProg`,
  `Optimization.fderivProg`, including symmetry reduction (`mem_tensorSupport_symm_iff`),
  basis characterization (`mem_tensorSupport_iff_exists_basis`), and partial-derivative
  equivalence (`fderivProg_le_iff_iteratedPartialDeriv`).
- **Oracle progression and stochastic zero-chains**: `Optimization.oracleSupport`,
  `Optimization.oracleProg`, `Optimization.IsProbZeroChain`, `Optimization.IsZeroChainAlgorithm`.
- **Probability-`ρ` zero-chain progression bounds**:
  `Optimization.filtration_prog_prob_le`, `Optimization.one_sub_le_prob_filtration_prog_lt`,
  `Optimization.arjevani_probZeroChain_prob_ge_le`,
  `Optimization.arjevani_probZeroChain_forall_prog_lt`,
  `Optimization.arjevani_probZeroChain_prog_lt`.
- **Nontrivial positive and negative witnesses** for vector/tensor progression,
  `IsProbZeroChain`, and `IsZeroChainAlgorithm`.

## References

* Abdurakhmon Sadiev, Peter Richtárik, Ilyas Fatkhullin, *Second-order Optimization under
  Heavy-Tailed Noise: Hessian Clipping and Sample Complexity Limits*, arXiv:2510.10690 (2025)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace Optimization

/-! ### Section 1: Vector Support, Tensor Support, and Coordinate Progression -/

section SupportProg

/-- The set of coordinate indices `i : Fin T` of `x : EuclideanSpace ℝ (Fin T)` satisfying
`α < |x i|`. -/
def vecSupport (α : ℝ) {T : ℕ} (x : EuclideanSpace ℝ (Fin T)) : Finset (Fin T) := by
  classical
  exact Finset.univ.filter fun i : Fin T ↦ α < |x i|

@[simp, grind =]
theorem mem_vecSupport {α : ℝ} {T : ℕ} {x : EuclideanSpace ℝ (Fin T)} {i : Fin T} :
    i ∈ vecSupport α x ↔ α < |x i| := by
  unfold vecSupport; classical simp

theorem vecSupport_eq_filter (α : ℝ) {T : ℕ} (x : EuclideanSpace ℝ (Fin T))
    [DecidablePred fun i : Fin T ↦ α < |x i|] :
    vecSupport α x = Finset.univ.filter fun i : Fin T ↦ α < |x i| := by
  ext i; simp

@[simp, grind =]
theorem vecSupport_zero_of_nonneg {α : ℝ} (hα : 0 ≤ α) {T : ℕ} :
    vecSupport α (0 : EuclideanSpace ℝ (Fin T)) = ∅ := by
  ext i; simp [not_lt_of_ge hα]

theorem vecSupport_mono {α β : ℝ} (hαβ : α ≤ β) {T : ℕ} (x : EuclideanSpace ℝ (Fin T)) :
    vecSupport β x ⊆ vecSupport α x :=
  fun _ hi ↦ mem_vecSupport.mpr (lt_of_le_of_lt hαβ (mem_vecSupport.mp hi))

theorem abs_le_of_notMem_vecSupport {α : ℝ} {T : ℕ} {x : EuclideanSpace ℝ (Fin T)} {i : Fin T}
    (hi : i ∉ vecSupport α x) : |x i| ≤ α :=
  not_lt.mp (mt mem_vecSupport.mpr hi)

theorem eq_zero_of_notMem_vecSupport {T : ℕ} {x : EuclideanSpace ℝ (Fin T)} {i : Fin T}
    (hi : i ∉ vecSupport 0 x) : x i = 0 :=
  abs_nonpos_iff.mp (abs_le_of_notMem_vecSupport hi)

/-- The 1-based coordinate progression `prog_α(x) = max {i + 1 | α < |x_i|}` (or `0` when
empty) of a vector `x : EuclideanSpace ℝ (Fin T)`. -/
def vecProg (α : ℝ) {T : ℕ} (x : EuclideanSpace ℝ (Fin T)) : ℕ :=
  (vecSupport α x).sup fun i : Fin T ↦ i.val + 1

theorem vecProg_def (α : ℝ) {T : ℕ} (x : EuclideanSpace ℝ (Fin T)) :
    vecProg α x = (vecSupport α x).sup fun i : Fin T ↦ i.val + 1 := by
  unfold vecProg; rfl

@[simp, grind =]
theorem vecProg_zero_of_nonneg {α : ℝ} (hα : 0 ≤ α) {T : ℕ} :
    vecProg α (0 : EuclideanSpace ℝ (Fin T)) = 0 := by
  simp [vecProg_def, vecSupport_zero_of_nonneg hα]

theorem vecProg_le (α : ℝ) {T : ℕ} (x : EuclideanSpace ℝ (Fin T)) : vecProg α x ≤ T := by
  rw [vecProg_def, Finset.sup_le_iff]; intro i _; exact i.isLt

theorem vecProg_mono {α β : ℝ} (hαβ : α ≤ β) {T : ℕ} (x : EuclideanSpace ℝ (Fin T)) :
    vecProg β x ≤ vecProg α x := by
  rw [vecProg_def, vecProg_def]; exact Finset.sup_mono (vecSupport_mono hαβ x)

theorem lt_vecProg_of_lt_abs {α : ℝ} {T : ℕ} {x : EuclideanSpace ℝ (Fin T)} {i : Fin T}
    (hi : α < |x i|) : i.val + 1 ≤ vecProg α x := by
  rw [vecProg_def]
  exact Finset.le_sup (f := fun j : Fin T ↦ j.val + 1) (mem_vecSupport.mpr hi)

theorem vecProg_le_iff {α : ℝ} {T : ℕ} {x : EuclideanSpace ℝ (Fin T)} {k : ℕ} :
    vecProg α x ≤ k ↔ ∀ i : Fin T, k ≤ i.val → |x i| ≤ α := by
  rw [vecProg_def, Finset.sup_le_iff]
  refine ⟨fun h i hki ↦ not_lt.mp fun hlt ↦ ?_, fun h i hi ↦ ?_⟩
  · have := h i (mem_vecSupport.mpr hlt); omega
  · by_contra hlt
    exact absurd (mem_vecSupport.mp hi) (not_lt.mpr (h i (by omega)))

theorem vecProg_zero_le_iff {T : ℕ} {x : EuclideanSpace ℝ (Fin T)} {k : ℕ} :
    vecProg 0 x ≤ k ↔ ∀ i : Fin T, k ≤ i.val → x i = 0 := by
  simp only [vecProg_le_iff, abs_nonpos_iff]

theorem abs_le_of_vecProg_le {α : ℝ} {T : ℕ} {x : EuclideanSpace ℝ (Fin T)} {i : Fin T}
    (h : vecProg α x ≤ i.val) : |x i| ≤ α :=
  vecProg_le_iff.mp le_rfl i h

theorem eq_zero_of_vecProg_zero_le {T : ℕ} {x : EuclideanSpace ℝ (Fin T)} {i : Fin T}
    (h : vecProg 0 x ≤ i.val) : x i = 0 :=
  abs_nonpos_iff.mp (abs_le_of_vecProg_le h)

theorem vecProg_eq_zero_iff {α : ℝ} {T : ℕ} {x : EuclideanSpace ℝ (Fin T)} :
    vecProg α x = 0 ↔ ∀ i : Fin T, |x i| ≤ α := by
  rw [← Nat.le_zero, vecProg_le_iff]
  simp only [Nat.zero_le, forall_true_left]

theorem vecProg_zero_single_le {T : ℕ} (i : Fin T) (a : ℝ) :
    vecProg 0 (EuclideanSpace.single i a) ≤ i.val + 1 := by
  rw [vecProg_le_iff]; intro j hj
  simp [show j ≠ i from Fin.ne_of_gt (by omega)]

theorem lt_abs_of_vecProg_eq_succ {α : ℝ} {T : ℕ} {x : EuclideanSpace ℝ (Fin T)} {k : ℕ}
    (hk : vecProg α x = k + 1) : ∃ hkT : k < T, α < |x ⟨k, hkT⟩| := by
  have hne : (vecSupport α x).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]; intro h0
    simp [vecProg_def, h0] at hk
  obtain ⟨j, hjmem, hjsup⟩ :=
    (vecSupport α x).exists_mem_eq_sup hne (fun i : Fin T ↦ i.val + 1)
  have hjk : j.val = k := by rw [← vecProg_def, hk] at hjsup; omega
  have hkT : k < T := hjk ▸ j.isLt
  refine ⟨hkT, ?_⟩
  have hmem := mem_vecSupport.mp hjmem
  rwa [show j = ⟨k, hkT⟩ from Fin.ext hjk] at hmem

/-- The coordinate support of a continuous multilinear form
`L : (EuclideanSpace ℝ (Fin T)) [×r]→L[ℝ] ℝ`: indices `i : Fin T` for which there exist
`m : Fin r → EuclideanSpace ℝ (Fin T)` and `k : Fin r` with `m k = EuclideanSpace.single i 1` and
`L m ≠ 0`. -/
def tensorSupport {T r : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin r ↦ EuclideanSpace ℝ (Fin T)) ℝ) :
    Finset (Fin T) := by
  classical
  exact Finset.univ.filter fun i : Fin T ↦
    ∃ (m : Fin r → EuclideanSpace ℝ (Fin T)) (k : Fin r),
      m k = EuclideanSpace.single i 1 ∧ L m ≠ 0

@[simp, grind =]
theorem mem_tensorSupport {T r : ℕ}
    {L : ContinuousMultilinearMap ℝ (fun _ : Fin r ↦ EuclideanSpace ℝ (Fin T)) ℝ} {i : Fin T} :
    i ∈ tensorSupport L ↔
      ∃ (m : Fin r → EuclideanSpace ℝ (Fin T)) (k : Fin r),
        m k = EuclideanSpace.single i 1 ∧ L m ≠ 0 := by
  unfold tensorSupport; classical simp

theorem tensorSupport_eq_filter {T r : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin r ↦ EuclideanSpace ℝ (Fin T)) ℝ)
    [DecidablePred fun i : Fin T ↦
      ∃ (m : Fin r → EuclideanSpace ℝ (Fin T)) (k : Fin r),
        m k = EuclideanSpace.single i 1 ∧ L m ≠ 0] :
    tensorSupport L = Finset.univ.filter fun i : Fin T ↦
      ∃ (m : Fin r → EuclideanSpace ℝ (Fin T)) (k : Fin r),
        m k = EuclideanSpace.single i 1 ∧ L m ≠ 0 := by
  ext i; simp

@[simp, grind =]
theorem tensorSupport_zero {T r : ℕ} :
    tensorSupport (0 : ContinuousMultilinearMap ℝ (fun _ : Fin r ↦ EuclideanSpace ℝ (Fin T)) ℝ) =
      ∅ := by
  ext i; simp

@[simp, grind =]
theorem tensorSupport_order_zero {T : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin 0 ↦ EuclideanSpace ℝ (Fin T)) ℝ) :
    tensorSupport L = ∅ := by
  ext i; simp

theorem tensorSupport_order_one_iff {T : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin T)) ℝ) {i : Fin T} :
    i ∈ tensorSupport L ↔ L (fun _ ↦ EuclideanSpace.single i 1) ≠ 0 := by
  rw [mem_tensorSupport]
  refine ⟨fun ⟨m, k, hmk, hLm⟩ ↦ ?_,
    fun h ↦ ⟨fun _ ↦ EuclideanSpace.single i 1, 0, rfl, h⟩⟩
  have hm : m = fun _ ↦ EuclideanSpace.single i 1 := by
    funext s; fin_cases s; fin_cases k; exact hmk
  rwa [← hm]

theorem apply_eq_zero_of_notMem_tensorSupport {T r : ℕ}
    {L : ContinuousMultilinearMap ℝ (fun _ : Fin r ↦ EuclideanSpace ℝ (Fin T)) ℝ} {i : Fin T}
    (hi : i ∉ tensorSupport L) {m : Fin r → EuclideanSpace ℝ (Fin T)} {k : Fin r}
    (hmk : m k = EuclideanSpace.single i 1) : L m = 0 := by
  by_contra hne
  exact hi (mem_tensorSupport.mpr ⟨m, k, hmk, hne⟩)

theorem mem_tensorSupport_iff_exists_basis {T r : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin r ↦ EuclideanSpace ℝ (Fin T)) ℝ) {i : Fin T} :
    i ∈ tensorSupport L ↔
      ∃ (j : Fin r → Fin T) (k : Fin r),
        j k = i ∧ L (fun s ↦ EuclideanSpace.single (j s) 1) ≠ 0 := by
  classical
  refine ⟨fun hi ↦ ?_, fun ⟨j, k, hjk, hL⟩ ↦ ?_⟩
  · obtain ⟨m, k, hmk, hLm⟩ := mem_tensorSupport.mp hi
    have hexp : m = fun s ↦ ∑ a ∈ (Finset.univ : Finset (Fin T)),
        (m s a) • EuclideanSpace.single a (1 : ℝ) := funext fun s ↦ by
      ext b; simp [Finset.sum_apply, Pi.single_apply]
    have hsum : L m = ∑ j : Fin r → Fin T,
        (∏ s : Fin r, m s (j s)) * L (fun s ↦ EuclideanSpace.single (j s) 1) := by
      conv_lhs => rw [hexp]
      change L.toMultilinearMap _ = _
      rw [L.toMultilinearMap.map_sum_finset, Fintype.piFinset_univ]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [L.toMultilinearMap.map_smul_univ, smul_eq_mul]; rfl
    rw [hsum] at hLm
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hLm
    have hprod_ne : (∏ s : Fin r, m s (j s)) ≠ 0 := left_ne_zero_of_mul hj
    have hL_ne : L (fun s ↦ EuclideanSpace.single (j s) 1) ≠ 0 := right_ne_zero_of_mul hj
    have hmkj : m k (j k) ≠ 0 :=
      Finset.prod_ne_zero_iff.mp hprod_ne k (Finset.mem_univ k)
    rw [hmk, PiLp.single_apply] at hmkj
    by_cases hjk : j k = i
    · exact ⟨j, k, hjk, hL_ne⟩
    · simp [hjk] at hmkj
  · exact mem_tensorSupport.mpr ⟨fun s ↦ EuclideanSpace.single (j s) 1, k, by simp [hjk], hL⟩

theorem mem_tensorSupport_symm_iff {T r : ℕ} (hr : 0 < r)
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin r ↦ EuclideanSpace ℝ (Fin T)) ℝ)
    (hsym : ∀ (σ : Equiv.Perm (Fin r)) (v : Fin r → EuclideanSpace ℝ (Fin T)),
      L (v ∘ σ) = L v) {i : Fin T} :
    i ∈ tensorSupport L ↔
      ∃ m : Fin r → EuclideanSpace ℝ (Fin T),
        L (Function.update m ⟨0, hr⟩ (EuclideanSpace.single i 1)) ≠ 0 := by
  classical
  refine ⟨fun hi ↦ ?_, fun ⟨m, hL⟩ ↦ ?_⟩
  · obtain ⟨m, k, hmk, hLm⟩ := mem_tensorSupport.mp hi
    let σ := Equiv.swap k ⟨0, hr⟩
    refine ⟨m ∘ σ, ?_⟩
    have hupd : Function.update (m ∘ σ) ⟨0, hr⟩ (EuclideanSpace.single i 1) = m ∘ σ := by
      rw [Function.update_eq_self_iff]; simp [σ, hmk]
    rw [hupd, hsym σ m]
    exact hLm
  · exact mem_tensorSupport.mpr
      ⟨Function.update m ⟨0, hr⟩ (EuclideanSpace.single i 1), ⟨0, hr⟩, by simp, hL⟩

/-- The 1-based coordinate progression `prog(L) = max {i + 1 | i ∈ tensorSupport L}` (or `0`
when empty) of a continuous multilinear form `L`. -/
def tensorProg {T r : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin r ↦ EuclideanSpace ℝ (Fin T)) ℝ) : ℕ :=
  (tensorSupport L).sup fun i : Fin T ↦ i.val + 1

theorem tensorProg_def {T r : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin r ↦ EuclideanSpace ℝ (Fin T)) ℝ) :
    tensorProg L = (tensorSupport L).sup fun i : Fin T ↦ i.val + 1 := by
  unfold tensorProg; rfl

@[simp, grind =]
theorem tensorProg_zero {T r : ℕ} :
    tensorProg (0 : ContinuousMultilinearMap ℝ (fun _ : Fin r ↦ EuclideanSpace ℝ (Fin T)) ℝ) =
      0 := by
  simp [tensorProg_def]

@[simp, grind =]
theorem tensorProg_order_zero {T : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin 0 ↦ EuclideanSpace ℝ (Fin T)) ℝ) :
    tensorProg L = 0 := by
  simp [tensorProg_def]

theorem tensorProg_le {T r : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin r ↦ EuclideanSpace ℝ (Fin T)) ℝ) :
    tensorProg L ≤ T := by
  rw [tensorProg_def, Finset.sup_le_iff]; intro i _; exact i.isLt

theorem tensorProg_le_of_tensorSupport_subset {T r : ℕ}
    {L : ContinuousMultilinearMap ℝ (fun _ : Fin r ↦ EuclideanSpace ℝ (Fin T)) ℝ} {k : ℕ}
    (h : ∀ i ∈ tensorSupport L, i.val + 1 ≤ k) : tensorProg L ≤ k := by
  rw [tensorProg_def, Finset.sup_le_iff]; exact h

theorem tensorProg_le_iff {T r : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin r ↦ EuclideanSpace ℝ (Fin T)) ℝ) {k : ℕ} :
    tensorProg L ≤ k ↔
      ∀ j : Fin r → Fin T, (∃ s : Fin r, k ≤ (j s).val) →
        L (fun s ↦ EuclideanSpace.single (j s) 1) = 0 := by
  rw [tensorProg_def, Finset.sup_le_iff]
  refine ⟨fun h j ⟨s, hs⟩ ↦ by_contra fun hne ↦ ?_, fun h i hi ↦ ?_⟩
  · have hmem : j s ∈ tensorSupport L :=
      (mem_tensorSupport_iff_exists_basis L).mpr ⟨j, s, rfl, hne⟩
    have := h (j s) hmem; omega
  · obtain ⟨j, s, rfl, hne⟩ := (mem_tensorSupport_iff_exists_basis L).mp hi
    by_contra hlt
    exact hne (h j ⟨s, by omega⟩)

/-- The 1-based coordinate progression of the `r`-th iterated Fréchet derivative of
`g : EuclideanSpace ℝ (Fin T) → ℝ` at `x`. -/
def fderivProg {T : ℕ} (r : ℕ) (g : EuclideanSpace ℝ (Fin T) → ℝ)
    (x : EuclideanSpace ℝ (Fin T)) : ℕ :=
  tensorProg (iteratedFDeriv ℝ r g x)

theorem fderivProg_def {T : ℕ} (r : ℕ) (g : EuclideanSpace ℝ (Fin T) → ℝ)
    (x : EuclideanSpace ℝ (Fin T)) :
    fderivProg r g x = tensorProg (iteratedFDeriv ℝ r g x) := by
  unfold fderivProg; rfl

@[simp, grind =]
theorem fderivProg_zero {T : ℕ} (g : EuclideanSpace ℝ (Fin T) → ℝ)
    (x : EuclideanSpace ℝ (Fin T)) : fderivProg 0 g x = 0 := by
  simp [fderivProg_def]

theorem fderivProg_le {T : ℕ} (r : ℕ) (g : EuclideanSpace ℝ (Fin T) → ℝ)
    (x : EuclideanSpace ℝ (Fin T)) : fderivProg r g x ≤ T :=
  tensorProg_le _

theorem fderivProg_one_eq_vecProg {T : ℕ} {g : EuclideanSpace ℝ (Fin T) → ℝ}
    {x : EuclideanSpace ℝ (Fin T)} (hg : DifferentiableAt ℝ g x) :
    fderivProg 1 g x = vecProg 0 (gradient g x) := by
  rw [fderivProg_def, tensorProg_def, vecProg_def]
  congr 1; ext i
  rw [tensorSupport_order_one_iff, mem_vecSupport]
  have hgrad : fderiv ℝ g x = innerSL ℝ (gradient g x) := hg.hasGradientAt.hasFDerivAt.fderiv
  rw [show iteratedFDeriv ℝ 1 g x (fun _ ↦ EuclideanSpace.single i 1) =
      fderiv ℝ g x (EuclideanSpace.single i 1) from by rw [iteratedFDeriv_one_apply],
    hgrad, innerSL_apply_apply, EuclideanSpace.inner_single_right]
  simp

theorem fderivProg_le_iff_iteratedPartialDeriv {T : ℕ} (r : ℕ)
    (g : EuclideanSpace ℝ (Fin T) → ℝ) (x : EuclideanSpace ℝ (Fin T)) {k : ℕ} :
    fderivProg r g x ≤ k ↔
      ∀ j : Fin r → Fin T, (∃ s : Fin r, k ≤ (j s).val) →
        iteratedPartialDeriv g r j x = 0 := by
  simp only [fderivProg_def, tensorProg_le_iff, iteratedPartialDeriv_def]

end SupportProg

/-! ### Section 2: Stochastic Oracles, Probability-`ρ` Zero-Chains, and Arjevani's Lemma -/

section ProbZeroChain

/-- Combined coordinate support of a `q`-th order derivative oracle output
`v : ∀ r : Fin (q + 1), (EuclideanSpace ℝ (Fin T)) [×r.val]→L[ℝ] ℝ`. -/
def oracleSupport {T q : ℕ}
    (v : ∀ r : Fin (q + 1),
      ContinuousMultilinearMap ℝ (fun _ : Fin r.val ↦ EuclideanSpace ℝ (Fin T)) ℝ) :
    Finset (Fin T) :=
  Finset.univ.biUnion fun r : Fin (q + 1) ↦ tensorSupport (v r)

theorem oracleSupport_def {T q : ℕ}
    (v : ∀ r : Fin (q + 1),
      ContinuousMultilinearMap ℝ (fun _ : Fin r.val ↦ EuclideanSpace ℝ (Fin T)) ℝ) :
    oracleSupport v = Finset.univ.biUnion fun r : Fin (q + 1) ↦ tensorSupport (v r) := by
  unfold oracleSupport; rfl

@[simp, grind =]
theorem mem_oracleSupport {T q : ℕ}
    {v : ∀ r : Fin (q + 1),
      ContinuousMultilinearMap ℝ (fun _ : Fin r.val ↦ EuclideanSpace ℝ (Fin T)) ℝ}
    {i : Fin T} :
    i ∈ oracleSupport v ↔ ∃ r : Fin (q + 1), i ∈ tensorSupport (v r) := by
  unfold oracleSupport; simp

@[simp, grind =]
theorem oracleSupport_zero {T q : ℕ} :
    oracleSupport
      (0 : ∀ r : Fin (q + 1),
        ContinuousMultilinearMap ℝ (fun _ : Fin r.val ↦ EuclideanSpace ℝ (Fin T)) ℝ) = ∅ := by
  ext i; simp

/-- 1-based coordinate progression `prog(v) = max_{r ≤ q} tensorProg (v r)` of a `q`-th order
derivative oracle output `v`. -/
def oracleProg {T q : ℕ}
    (v : ∀ r : Fin (q + 1),
      ContinuousMultilinearMap ℝ (fun _ : Fin r.val ↦ EuclideanSpace ℝ (Fin T)) ℝ) : ℕ :=
  (oracleSupport v).sup fun i : Fin T ↦ i.val + 1

theorem oracleProg_def {T q : ℕ}
    (v : ∀ r : Fin (q + 1),
      ContinuousMultilinearMap ℝ (fun _ : Fin r.val ↦ EuclideanSpace ℝ (Fin T)) ℝ) :
    oracleProg v = (oracleSupport v).sup fun i : Fin T ↦ i.val + 1 := by
  unfold oracleProg; rfl

@[simp, grind =]
theorem oracleProg_zero {T q : ℕ} :
    oracleProg
      (0 : ∀ r : Fin (q + 1),
        ContinuousMultilinearMap ℝ (fun _ : Fin r.val ↦ EuclideanSpace ℝ (Fin T)) ℝ) = 0 := by
  simp [oracleProg_def]

theorem oracleProg_eq_sup {T q : ℕ}
    (v : ∀ r : Fin (q + 1),
      ContinuousMultilinearMap ℝ (fun _ : Fin r.val ↦ EuclideanSpace ℝ (Fin T)) ℝ) :
    oracleProg v = Finset.univ.sup fun r : Fin (q + 1) ↦ tensorProg (v r) := by
  rw [oracleProg_def, oracleSupport_def, Finset.sup_biUnion]
  rfl

theorem oracleProg_le {T q : ℕ}
    (v : ∀ r : Fin (q + 1),
      ContinuousMultilinearMap ℝ (fun _ : Fin r.val ↦ EuclideanSpace ℝ (Fin T)) ℝ) :
    oracleProg v ≤ T := by
  rw [oracleProg_eq_sup, Finset.sup_le_iff]; intro r _; exact tensorProg_le _

theorem oracleProg_le_iff {T q : ℕ}
    (v : ∀ r : Fin (q + 1),
      ContinuousMultilinearMap ℝ (fun _ : Fin r.val ↦ EuclideanSpace ℝ (Fin T)) ℝ)
    {k : ℕ} :
    oracleProg v ≤ k ↔ ∀ r : Fin (q + 1), tensorProg (v r) ≤ k := by
  rw [oracleProg_eq_sup, Finset.sup_le_iff]
  simp only [Finset.mem_univ, forall_true_left]

theorem oracleProg_iteratedFDeriv_le_iff {T q : ℕ} (g : EuclideanSpace ℝ (Fin T) → ℝ)
    (x : EuclideanSpace ℝ (Fin T)) {k : ℕ} :
    oracleProg (fun r : Fin (q + 1) ↦ iteratedFDeriv ℝ r.val g x) ≤ k ↔
      ∀ r : Fin (q + 1), fderivProg r.val g x ≤ k :=
  oracleProg_le_iff _

/-- A stochastic `q`-th order oracle `O` on `EuclideanSpace ℝ (Fin T)` is a **probability-`ρ`
zero-chain** under measure `ν` if `0 ≤ ρ`, `ν`-almost surely
`oracleProg (O x ξ) ≤ vecProg (1 / 4) x + 1` for all `x`, and the event
`{ξ | ∃ x, vecProg (1 / 4) x < oracleProg (O x ξ)}` has `ν.real`-probability at most `ρ`. -/
def IsProbZeroChain {Ξ : Type*} [MeasurableSpace Ξ] {T q : ℕ}
    (O : EuclideanSpace ℝ (Fin T) → Ξ →
      ∀ r : Fin (q + 1),
        ContinuousMultilinearMap ℝ (fun _ : Fin r.val ↦ EuclideanSpace ℝ (Fin T)) ℝ)
    (ν : Measure Ξ) (ρ : ℝ) : Prop :=
  0 ≤ ρ ∧
    (∀ᵐ ξ ∂ν, ∀ x : EuclideanSpace ℝ (Fin T), oracleProg (O x ξ) ≤ vecProg (1 / 4) x + 1) ∧
    ν.real {ξ : Ξ | ∃ x : EuclideanSpace ℝ (Fin T), vecProg (1 / 4) x < oracleProg (O x ξ)} ≤
      ρ

theorem isProbZeroChain_def {Ξ : Type*} [MeasurableSpace Ξ] {T q : ℕ}
    (O : EuclideanSpace ℝ (Fin T) → Ξ →
      ∀ r : Fin (q + 1),
        ContinuousMultilinearMap ℝ (fun _ : Fin r.val ↦ EuclideanSpace ℝ (Fin T)) ℝ)
    (ν : Measure Ξ) (ρ : ℝ) :
    IsProbZeroChain O ν ρ =
      (0 ≤ ρ ∧
        (∀ᵐ ξ ∂ν, ∀ x : EuclideanSpace ℝ (Fin T),
          oracleProg (O x ξ) ≤ vecProg (1 / 4) x + 1) ∧
        ν.real {ξ : Ξ | ∃ x : EuclideanSpace ℝ (Fin T),
          vecProg (1 / 4) x < oracleProg (O x ξ)} ≤ ρ) := by
  unfold IsProbZeroChain; rfl

@[simp, grind =]
theorem isProbZeroChain_iff {Ξ : Type*} [MeasurableSpace Ξ] {T q : ℕ}
    (O : EuclideanSpace ℝ (Fin T) → Ξ →
      ∀ r : Fin (q + 1),
        ContinuousMultilinearMap ℝ (fun _ : Fin r.val ↦ EuclideanSpace ℝ (Fin T)) ℝ)
    (ν : Measure Ξ) (ρ : ℝ) :
    IsProbZeroChain O ν ρ ↔
      0 ≤ ρ ∧
        (∀ᵐ ξ ∂ν, ∀ x : EuclideanSpace ℝ (Fin T),
          oracleProg (O x ξ) ≤ vecProg (1 / 4) x + 1) ∧
        ν.real {ξ : Ξ | ∃ x : EuclideanSpace ℝ (Fin T),
          vecProg (1 / 4) x < oracleProg (O x ξ)} ≤ ρ := by
  rw [isProbZeroChain_def]

theorem IsProbZeroChain.nonneg {Ξ : Type*} [MeasurableSpace Ξ] {T q : ℕ}
    {O : EuclideanSpace ℝ (Fin T) → Ξ →
      ∀ r : Fin (q + 1),
        ContinuousMultilinearMap ℝ (fun _ : Fin r.val ↦ EuclideanSpace ℝ (Fin T)) ℝ}
    {ν : Measure Ξ} {ρ : ℝ} (hO : IsProbZeroChain O ν ρ) : 0 ≤ ρ := hO.1

theorem IsProbZeroChain.ae_prog_le {Ξ : Type*} [MeasurableSpace Ξ] {T q : ℕ}
    {O : EuclideanSpace ℝ (Fin T) → Ξ →
      ∀ r : Fin (q + 1),
        ContinuousMultilinearMap ℝ (fun _ : Fin r.val ↦ EuclideanSpace ℝ (Fin T)) ℝ}
    {ν : Measure Ξ} {ρ : ℝ} (hO : IsProbZeroChain O ν ρ) :
    ∀ᵐ ξ ∂ν, ∀ x : EuclideanSpace ℝ (Fin T), oracleProg (O x ξ) ≤ vecProg (1 / 4) x + 1 :=
  hO.2.1

theorem IsProbZeroChain.prob_gt_le {Ξ : Type*} [MeasurableSpace Ξ] {T q : ℕ}
    {O : EuclideanSpace ℝ (Fin T) → Ξ →
      ∀ r : Fin (q + 1),
        ContinuousMultilinearMap ℝ (fun _ : Fin r.val ↦ EuclideanSpace ℝ (Fin T)) ℝ}
    {ν : Measure Ξ} {ρ : ℝ} (hO : IsProbZeroChain O ν ρ) :
    ν.real {ξ : Ξ | ∃ x : EuclideanSpace ℝ (Fin T), vecProg (1 / 4) x < oracleProg (O x ξ)} ≤
      ρ :=
  hO.2.2

theorem IsProbZeroChain.mono {Ξ : Type*} [MeasurableSpace Ξ] {T q : ℕ}
    {O : EuclideanSpace ℝ (Fin T) → Ξ →
      ∀ r : Fin (q + 1),
        ContinuousMultilinearMap ℝ (fun _ : Fin r.val ↦ EuclideanSpace ℝ (Fin T)) ℝ}
    {ν : Measure Ξ} {ρ₁ ρ₂ : ℝ} (hO : IsProbZeroChain O ν ρ₁) (hρ : ρ₁ ≤ ρ₂) :
    IsProbZeroChain O ν ρ₂ :=
  ⟨hO.1.trans hρ, hO.2.1, hO.2.2.trans hρ⟩

theorem IsProbZeroChain.exists_measurable_event {Ξ : Type*} [MeasurableSpace Ξ] {T q : ℕ}
    {O : EuclideanSpace ℝ (Fin T) → Ξ →
      ∀ r : Fin (q + 1),
        ContinuousMultilinearMap ℝ (fun _ : Fin r.val ↦ EuclideanSpace ℝ (Fin T)) ℝ}
    {ν : Measure Ξ} {ρ : ℝ} (hO : IsProbZeroChain O ν ρ) :
    ∃ S : Set Ξ, MeasurableSet S ∧ ν.real S ≤ ρ ∧
      ∀ ξ ∉ S, ∀ x : EuclideanSpace ℝ (Fin T), oracleProg (O x ξ) ≤ vecProg (1 / 4) x := by
  let A : Set Ξ :=
    {ξ : Ξ | ∃ x : EuclideanSpace ℝ (Fin T), vecProg (1 / 4) x < oracleProg (O x ξ)}
  refine ⟨toMeasurable ν A, measurableSet_toMeasurable ν A, ?_, fun ξ hξ x ↦ ?_⟩
  · rw [measureReal_def, measure_toMeasurable A, ← measureReal_def]
    exact hO.2.2
  · by_contra hlt
    exact hξ (subset_toMeasurable ν A ⟨x, not_le.mp hlt⟩)

/-- An iterate sequence `x : ℕ → Ω → EuclideanSpace ℝ (Fin T)` interacting with stochastic
oracle `O` along draws `ξ : ℕ → Ω → Ξ` is **zero-respecting** (`IsZeroChainAlgorithm`) if
`μ`-almost surely, for every `t : ℕ`, `vecSupport 0 (x t ω)` lies in the union of
`oracleSupport (O (x i ω) (ξ i ω))` over `i < t`. -/
def IsZeroChainAlgorithm {Ω Ξ : Type*} {mΩ : MeasurableSpace Ω} {T q : ℕ}
    (O : EuclideanSpace ℝ (Fin T) → Ξ →
      ∀ r : Fin (q + 1),
        ContinuousMultilinearMap ℝ (fun _ : Fin r.val ↦ EuclideanSpace ℝ (Fin T)) ℝ)
    (ξ : ℕ → Ω → Ξ) (x : ℕ → Ω → EuclideanSpace ℝ (Fin T)) (μ : Measure Ω) : Prop :=
  ∀ᵐ ω ∂μ, ∀ t : ℕ,
    vecSupport 0 (x t ω) ⊆
      (Finset.range t).biUnion fun i ↦ oracleSupport (O (x i ω) (ξ i ω))

theorem isZeroChainAlgorithm_def {Ω Ξ : Type*} {mΩ : MeasurableSpace Ω} {T q : ℕ}
    (O : EuclideanSpace ℝ (Fin T) → Ξ →
      ∀ r : Fin (q + 1),
        ContinuousMultilinearMap ℝ (fun _ : Fin r.val ↦ EuclideanSpace ℝ (Fin T)) ℝ)
    (ξ : ℕ → Ω → Ξ) (x : ℕ → Ω → EuclideanSpace ℝ (Fin T)) (μ : Measure Ω) :
    IsZeroChainAlgorithm O ξ x μ =
      (∀ᵐ ω ∂μ, ∀ t : ℕ,
        vecSupport 0 (x t ω) ⊆
          (Finset.range t).biUnion fun i ↦ oracleSupport (O (x i ω) (ξ i ω))) := by
  unfold IsZeroChainAlgorithm; rfl

@[simp, grind =]
theorem isZeroChainAlgorithm_iff {Ω Ξ : Type*} {mΩ : MeasurableSpace Ω} {T q : ℕ}
    (O : EuclideanSpace ℝ (Fin T) → Ξ →
      ∀ r : Fin (q + 1),
        ContinuousMultilinearMap ℝ (fun _ : Fin r.val ↦ EuclideanSpace ℝ (Fin T)) ℝ)
    (ξ : ℕ → Ω → Ξ) (x : ℕ → Ω → EuclideanSpace ℝ (Fin T)) (μ : Measure Ω) :
    IsZeroChainAlgorithm O ξ x μ ↔
      ∀ᵐ ω ∂μ, ∀ t : ℕ,
        vecSupport 0 (x t ω) ⊆
          (Finset.range t).biUnion fun i ↦ oracleSupport (O (x i ω) (ξ i ω)) := by
  rw [isZeroChainAlgorithm_def]

theorem IsZeroChainAlgorithm.ae_vecProg_le_sup {Ω Ξ : Type*} {mΩ : MeasurableSpace Ω} {T q : ℕ}
    {O : EuclideanSpace ℝ (Fin T) → Ξ →
      ∀ r : Fin (q + 1),
        ContinuousMultilinearMap ℝ (fun _ : Fin r.val ↦ EuclideanSpace ℝ (Fin T)) ℝ}
    {ξ : ℕ → Ω → Ξ} {x : ℕ → Ω → EuclideanSpace ℝ (Fin T)} {μ : Measure Ω}
    (hx : IsZeroChainAlgorithm O ξ x μ) :
    ∀ᵐ ω ∂μ, ∀ t : ℕ,
      vecProg 0 (x t ω) ≤ (Finset.range t).sup fun i ↦ oracleProg (O (x i ω) (ξ i ω)) := by
  filter_upwards [hx] with ω hω t
  rw [vecProg_def]
  exact (Finset.sup_mono (hω t)).trans_eq (Finset.sup_biUnion _ _)

private lemma exp_one_sub_one_le_two : Real.exp 1 - 1 ≤ 2 := by
  linarith [Real.exp_one_lt_d9]

private lemma exp_tail_of_le_sub_log {T t : ℕ} {ρ δ : ℝ} (hδ : 0 < δ)
    (ht : 2 * ρ * (t : ℝ) ≤ (T : ℝ) - Real.log (1 / δ)) :
    Real.exp (-(T : ℝ) + 2 * ρ * (t : ℝ)) ≤ δ := by
  have hlog : Real.log (1 / δ) = -Real.log δ := by rw [one_div, Real.log_inv]
  have hexp : -(T : ℝ) + 2 * ρ * (t : ℝ) ≤ Real.log δ := by linarith
  calc Real.exp (-(T : ℝ) + 2 * ρ * (t : ℝ))
      ≤ Real.exp (Real.log δ) := Real.exp_le_exp.mpr hexp
    _ = δ := Real.exp_log hδ

/-- General filtration Chernoff bound: if `P : ℕ → Ω → ℕ` starts at `0` and grows by at most
`Z t ∈ {0, 1}` with `μ[Z t | ℱ t] ≤ᵐ[μ] ρ`, then for all `t, T : ℕ`,
`μ.real {ω | ∃ i ≤ t, T ≤ P i ω} ≤ Real.exp (-(T : ℝ) + 2 * ρ * (t : ℝ))`. -/
theorem filtration_prog_prob_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ) (P : ℕ → Ω → ℕ) (Z : ℕ → Ω → ℝ)
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hZ_meas : ∀ i : ℕ, StronglyMeasurable[ℱ (i + 1)] (Z i))
    (hZ_ind : ∀ i : ℕ, ∀ ω : Ω, Z i ω = 0 ∨ Z i ω = 1)
    (hZ_cond : ∀ i : ℕ, μ[Z i | ℱ i] ≤ᵐ[μ] fun _ ↦ ρ)
    (hP0 : ∀ᵐ ω ∂μ, P 0 ω = 0)
    (hP_step : ∀ᵐ ω ∂μ, ∀ t : ℕ, (P (t + 1) ω : ℝ) ≤ (P t ω : ℝ) + Z t ω)
    (t T : ℕ) :
    μ.real {ω : Ω | ∃ i ≤ t, T ≤ P i ω} ≤ Real.exp (-(T : ℝ) + 2 * ρ * (t : ℝ)) := by
  have hZ_bounds : ∀ i ω, 0 ≤ Z i ω ∧ Z i ω ≤ 1 := fun i ω ↦ by
    rcases hZ_ind i ω with h | h <;> simp [h]
  have hS_meas : ∀ k : ℕ,
      StronglyMeasurable[ℱ k] (fun ω ↦ ∑ i ∈ Finset.range k, Z i ω) := fun k ↦
    Finset.stronglyMeasurable_fun_sum (Finset.range k) fun i hi ↦
      (hZ_meas i).mono (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hi)))
  have hexp_int : ∀ k : ℕ,
      Integrable (fun ω ↦ Real.exp (∑ i ∈ Finset.range k, Z i ω)) μ := fun k ↦ by
    refine Integrable.of_mem_Icc (0 : ℝ) (Real.exp (k : ℝ))
      (((Real.continuous_exp.comp_stronglyMeasurable (hS_meas k)).mono (ℱ.le k)).aemeasurable)
      (ae_of_all _ fun ω ↦ ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr ?_⟩)
    calc ∑ i ∈ Finset.range k, Z i ω
        ≤ ∑ _i ∈ Finset.range k, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ (hZ_bounds i ω).2
      _ = (k : ℝ) := by simp
  have hmgf : ∀ k : ℕ,
      ∫ ω, Real.exp (∑ i ∈ Finset.range k, Z i ω) ∂μ ≤ Real.exp (2 * ρ * (k : ℝ)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      let expS : Ω → ℝ := fun ω ↦ Real.exp (∑ i ∈ Finset.range k, Z i ω)
      let g : Ω → ℝ := fun ω ↦ 1 + (Real.exp 1 - 1) * Z k ω
      have hexpS_meas : StronglyMeasurable[ℱ k] expS :=
        Real.continuous_exp.comp_stronglyMeasurable (hS_meas k)
      have hZk_int : Integrable (Z k) μ :=
        Integrable.of_mem_Icc 0 1 (((hZ_meas k).mono (ℱ.le (k + 1))).aemeasurable)
          (ae_of_all _ fun ω ↦ hZ_bounds k ω)
      have hg_int : Integrable g μ := (integrable_const (1 : ℝ)).add (hZk_int.const_mul _)
      have hprod_int : Integrable (expS * g) μ := by
        rw [mul_comm expS g]
        refine (hexp_int k).bdd_mul (c := Real.exp 1) hg_int.aestronglyMeasurable
          (ae_of_all _ fun ω ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg]
        · have h1 := Real.one_le_exp (zero_le_one' ℝ)
          nlinarith [(hZ_bounds k ω).1, (hZ_bounds k ω).2]
        · have h1 := Real.one_le_exp (zero_le_one' ℝ)
          nlinarith [(hZ_bounds k ω).1]
      have hstep_eq : ∀ ω,
          Real.exp (∑ i ∈ Finset.range (k + 1), Z i ω) = expS ω * g ω := fun ω ↦ by
        rw [Finset.sum_range_succ, Real.exp_add]
        dsimp only [expS, g]
        congr 1
        rcases hZ_ind k ω with h | h <;> simp [h]
      have hcond_g : μ[g | ℱ k] =ᵐ[μ] fun ω ↦ 1 + (Real.exp 1 - 1) * μ[Z k | ℱ k] ω := by
        have hadd := condExp_add (integrable_const (1 : ℝ)) (hZk_int.const_mul (Real.exp 1 - 1))
          (ℱ k)
        have hc1 : μ[fun _ : Ω ↦ (1 : ℝ) | ℱ k] =ᵐ[μ] fun _ ↦ (1 : ℝ) :=
          EventuallyEq.of_eq (condExp_const (ℱ.le k) (1 : ℝ))
        have hsm : μ[fun ω ↦ (Real.exp 1 - 1) * Z k ω | ℱ k] =ᵐ[μ]
            fun ω ↦ (Real.exp 1 - 1) * μ[Z k | ℱ k] ω := by
          simpa only [Pi.smul_def, smul_eq_mul] using condExp_smul (Real.exp 1 - 1) (Z k) (ℱ k)
        filter_upwards [hadd, hc1, hsm] with ω ha hb hs
        rw [show g = (fun _ : Ω ↦ (1 : ℝ)) + (fun ω ↦ (Real.exp 1 - 1) * Z k ω) from rfl,
          ha, Pi.add_apply, hb, hs]
      have hcond_prod : μ[expS * g | ℱ k] =ᵐ[μ] expS * μ[g | ℱ k] :=
        condExp_mul_of_stronglyMeasurable_left hexpS_meas hprod_int hg_int
      have hcond_bound : μ[expS * g | ℱ k] ≤ᵐ[μ] fun ω ↦ Real.exp (2 * ρ) * expS ω := by
        filter_upwards [hcond_prod, hcond_g, hZ_cond k] with ω hp hg hρk
        rw [hp, Pi.mul_apply, hg]
        have h1 : 0 ≤ Real.exp 1 - 1 := by linarith [Real.one_le_exp (zero_le_one' ℝ)]
        have h2 : 1 + (Real.exp 1 - 1) * μ[Z k | ℱ k] ω ≤ Real.exp (2 * ρ) := by
          calc 1 + (Real.exp 1 - 1) * μ[Z k | ℱ k] ω
              ≤ 1 + (Real.exp 1 - 1) * ρ := by gcongr
            _ ≤ 1 + 2 * ρ := by gcongr; exact exp_one_sub_one_le_two
            _ ≤ Real.exp (2 * ρ) := by linarith [Real.add_one_le_exp (2 * ρ)]
        calc expS ω * (1 + (Real.exp 1 - 1) * μ[Z k | ℱ k] ω)
            ≤ expS ω * Real.exp (2 * ρ) :=
              mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
          _ = Real.exp (2 * ρ) * expS ω := mul_comm _ _
      calc ∫ ω, Real.exp (∑ i ∈ Finset.range (k + 1), Z i ω) ∂μ
          = ∫ ω, (expS * g) ω ∂μ := integral_congr_ae (ae_of_all _ hstep_eq)
        _ = ∫ ω, μ[expS * g | ℱ k] ω ∂μ := (integral_condExp (ℱ.le k)).symm
        _ ≤ ∫ ω, Real.exp (2 * ρ) * expS ω ∂μ :=
            integral_mono_ae integrable_condExp ((hexp_int k).const_mul _) hcond_bound
        _ = Real.exp (2 * ρ) * ∫ ω, expS ω ∂μ := integral_const_mul _ _
        _ ≤ Real.exp (2 * ρ) * Real.exp (2 * ρ * (k : ℝ)) :=
            mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
        _ = Real.exp (2 * ρ * ((k + 1 : ℕ) : ℝ)) := by
            rw [← Real.exp_add]; congr 1; push_cast; ring
  have hP_le : ∀ᵐ ω ∂μ, ∀ i ≤ t, (P i ω : ℝ) ≤ ∑ j ∈ Finset.range t, Z j ω := by
    filter_upwards [hP0, hP_step] with ω h0 hstep i hit
    have hPi : (P i ω : ℝ) ≤ ∑ j ∈ Finset.range i, Z j ω := by
      clear hit
      induction i with
      | zero => simp [h0]
      | succ i ih =>
        rw [Finset.sum_range_succ]
        linarith [hstep i]
    exact hPi.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hit)
      fun j _ _ ↦ (hZ_bounds j ω).1)
  let N : Set Ω := {ω : Ω | ¬ ∀ i ≤ t, (P i ω : ℝ) ≤ ∑ j ∈ Finset.range t, Z j ω}
  have hN_zero : μ N = 0 := ae_iff.mp hP_le
  have hsub : {ω : Ω | ∃ i ≤ t, T ≤ P i ω} ⊆
      {ω : Ω | Real.exp (T : ℝ) ≤ Real.exp (∑ j ∈ Finset.range t, Z j ω)} ∪ N := by
    intro ω ⟨i, hit, hiT⟩
    by_cases hω : ∀ j ≤ t, (P j ω : ℝ) ≤ ∑ l ∈ Finset.range t, Z l ω
    · left
      rw [Set.mem_ofPred_eq, Real.exp_le_exp]
      exact (Nat.cast_le.mpr hiT).trans (hω i hit)
    · exact Or.inr hω
  have hmarkov :
      Real.exp (T : ℝ) *
          μ.real {ω : Ω | Real.exp (T : ℝ) ≤ Real.exp (∑ j ∈ Finset.range t, Z j ω)} ≤
        ∫ ω, Real.exp (∑ j ∈ Finset.range t, Z j ω) ∂μ :=
    mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
      (hexp_int t) (Real.exp (T : ℝ))
  have htail :
      μ.real {ω : Ω | Real.exp (T : ℝ) ≤ Real.exp (∑ j ∈ Finset.range t, Z j ω)} ≤
        Real.exp (-(T : ℝ) + 2 * ρ * (t : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left (hmarkov.trans (hmgf t)) (Real.exp_pos (-(T : ℝ))).le
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul,
      ← Real.exp_add] at hmul
    exact hmul
  have hN_real : μ.real N = 0 := by simp [measureReal_def, hN_zero]
  calc μ.real {ω : Ω | ∃ i ≤ t, T ≤ P i ω}
      ≤ μ.real ({ω : Ω | Real.exp (T : ℝ) ≤ Real.exp (∑ j ∈ Finset.range t, Z j ω)} ∪ N) :=
        measureReal_mono hsub
    _ ≤ μ.real {ω : Ω | Real.exp (T : ℝ) ≤ Real.exp (∑ j ∈ Finset.range t, Z j ω)} +
          μ.real N := measureReal_union_le _ _
    _ ≤ Real.exp (-(T : ℝ) + 2 * ρ * (t : ℝ)) := by linarith

/-- High-probability bound corresponding to `filtration_prog_prob_le`: with probability at least
`1 - δ`, the process `P` remains strictly below `T` through step `t` whenever
`2 * ρ * t ≤ T - Real.log (1 / δ)`. -/
theorem one_sub_le_prob_filtration_prog_lt {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ) (P : ℕ → Ω → ℕ) (Z : ℕ → Ω → ℝ)
    {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ : 0 < δ)
    (hZ_meas : ∀ i : ℕ, StronglyMeasurable[ℱ (i + 1)] (Z i))
    (hZ_ind : ∀ i : ℕ, ∀ ω : Ω, Z i ω = 0 ∨ Z i ω = 1)
    (hZ_cond : ∀ i : ℕ, μ[Z i | ℱ i] ≤ᵐ[μ] fun _ ↦ ρ)
    (hP0 : ∀ᵐ ω ∂μ, P 0 ω = 0)
    (hP_step : ∀ᵐ ω ∂μ, ∀ t : ℕ, (P (t + 1) ω : ℝ) ≤ (P t ω : ℝ) + Z t ω)
    {t T : ℕ} (ht : 2 * ρ * (t : ℝ) ≤ (T : ℝ) - Real.log (1 / δ)) :
    1 - δ ≤ μ.real {ω : Ω | ∀ i ≤ t, P i ω < T} := by
  have hbad : μ.real {ω : Ω | ∃ i ≤ t, T ≤ P i ω} ≤ δ :=
    (filtration_prog_prob_le ℱ P Z hρ hZ_meas hZ_ind hZ_cond hP0 hP_step t T).trans
      (exp_tail_of_le_sub_log hδ ht)
  have huniv :
      (Set.univ : Set Ω) ⊆
        {ω : Ω | ∀ i ≤ t, P i ω < T} ∪ {ω : Ω | ∃ i ≤ t, T ≤ P i ω} := by
    intro ω _; by_cases h : ∀ i ≤ t, P i ω < T
    · exact Or.inl h
    · push Not at h; exact Or.inr h
  have hsum :
      (1 : ℝ) ≤ μ.real {ω : Ω | ∀ i ≤ t, P i ω < T} + μ.real {ω : Ω | ∃ i ≤ t, T ≤ P i ω} := by
    have h1 := measureReal_mono huniv (μ := μ)
    rw [probReal_univ] at h1
    exact h1.trans (measureReal_union_le _ _)
  linarith

/-- Exponential coordinate-progression tail bound for an arbitrary `IsZeroChainAlgorithm`
interacting with a sequence of independent probability-`ρ` zero-chain draws `ξ`. -/
theorem arjevani_probZeroChain_prob_ge_le {Ω Ξ : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace Ξ] {μ : Measure Ω} [IsProbabilityMeasure μ] {T q : ℕ}
    (O : EuclideanSpace ℝ (Fin T) → Ξ →
      ∀ r : Fin (q + 1),
        ContinuousMultilinearMap ℝ (fun _ : Fin r.val ↦ EuclideanSpace ℝ (Fin T)) ℝ)
    (ξ : ℕ → Ω → Ξ) (x : ℕ → Ω → EuclideanSpace ℝ (Fin T)) {ρ : ℝ}
    (hξ_meas : ∀ i : ℕ, Measurable (ξ i)) (hξ_indep : iIndepFun ξ μ)
    (hO : ∀ i : ℕ, IsProbZeroChain O (Measure.map (ξ i) μ) ρ)
    (hx : IsZeroChainAlgorithm O ξ x μ) (t D : ℕ) :
    μ.real {ω : Ω | ∃ i ≤ t, D ≤ vecProg 0 (x i ω)} ≤
      Real.exp (-(D : ℝ) + 2 * ρ * (t : ℝ)) := by
  classical
  let A : Set Ξ :=
    {u : Ξ | ∃ y : EuclideanSpace ℝ (Fin T), vecProg (1 / 4) y < oracleProg (O y u)}
  let S : ℕ → Set Ξ := fun i ↦ toMeasurable (Measure.map (ξ i) μ) A
  let Z : ℕ → Ω → ℝ := fun i ω ↦ if ξ i ω ∈ S i then 1 else 0
  have hS_meas : ∀ i, MeasurableSet (S i) := fun i ↦ measurableSet_toMeasurable _ A
  have hZ_meas : ∀ i, Measurable (Z i) := fun i ↦
    Measurable.ite ((hS_meas i).preimage (hξ_meas i)) measurable_const measurable_const
  have hZ_indep : iIndepFun Z μ := by
    refine hξ_indep.comp (fun i u ↦ if u ∈ S i then (1 : ℝ) else 0) fun i ↦ ?_
    exact Measurable.ite (hS_meas i) measurable_const measurable_const
  have hZ_bounds : ∀ i ω, 0 ≤ Z i ω ∧ Z i ω ≤ 1 := fun i ω ↦ by
    dsimp [Z]; split_ifs <;> norm_num
  have hZ_mgf : ∀ i : ℕ, mgf (Z i) μ 1 ≤ Real.exp (2 * ρ) := fun i ↦ by
    have hZ_int : Integrable (Z i) μ :=
      Integrable.of_mem_Icc 0 1 (hZ_meas i).aemeasurable (ae_of_all _ fun ω ↦ hZ_bounds i ω)
    have hexp_eq : ∀ ω, Real.exp (1 * Z i ω) = 1 + (Real.exp 1 - 1) * Z i ω := fun ω ↦ by
      dsimp [Z]; split_ifs <;> simp
    rw [mgf, integral_congr_ae (ae_of_all _ hexp_eq),
      integral_add (integrable_const (1 : ℝ)) (hZ_int.const_mul _),
      integral_const, smul_eq_mul, probReal_univ, one_mul, integral_const_mul]
    have hZ_integral : ∫ ω, Z i ω ∂μ = (Measure.map (ξ i) μ).real (S i) := by
      have hind : Z i = ((ξ i) ⁻¹' S i).indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω; simp [Z, Set.indicator_apply]
      rw [hind, integral_indicator_const _ ((hS_meas i).preimage (hξ_meas i)), smul_eq_mul,
        mul_one]
      simp only [measureReal_def, Measure.map_apply (hξ_meas i) (hS_meas i)]
    have hS_prob : (Measure.map (ξ i) μ).real (S i) ≤ ρ := by
      rw [measureReal_def, measure_toMeasurable A, ← measureReal_def]
      exact (hO i).2.2
    have h1 : 0 ≤ Real.exp 1 - 1 := by linarith [Real.one_le_exp (zero_le_one' ℝ)]
    have hρ : 0 ≤ ρ := (hO 0).nonneg
    calc 1 + (Real.exp 1 - 1) * ∫ ω, Z i ω ∂μ
        = 1 + (Real.exp 1 - 1) * (Measure.map (ξ i) μ).real (S i) := by rw [hZ_integral]
      _ ≤ 1 + (Real.exp 1 - 1) * ρ := by gcongr
      _ ≤ 1 + 2 * ρ := by linarith [mul_le_mul_of_nonneg_right exp_one_sub_one_le_two hρ]
      _ ≤ Real.exp (2 * ρ) := by linarith [Real.add_one_le_exp (2 * ρ)]
  have hsum_mgf : mgf (∑ i ∈ Finset.range t, Z i) μ 1 ≤ Real.exp (2 * ρ * (t : ℝ)) := by
    rw [hZ_indep.mgf_sum hZ_meas (Finset.range t)]
    calc ∏ i ∈ Finset.range t, mgf (Z i) μ 1
        ≤ ∏ _i ∈ Finset.range t, Real.exp (2 * ρ) :=
          Finset.prod_le_prod₀ (fun i _ ↦ mgf_nonneg) fun i _ ↦ hZ_mgf i
      _ = (Real.exp (2 * ρ)) ^ t := by simp
      _ = Real.exp (2 * ρ * (t : ℝ)) := by rw [← Real.exp_natCast_mul]; ring_nf
  have hsum_meas : Measurable (fun ω ↦ Real.exp (1 * (∑ i ∈ Finset.range t, Z i) ω)) := by
    simp only [Finset.sum_apply]
    exact Real.continuous_exp.measurable.comp
      ((Finset.measurable_sum _ fun i _ ↦ hZ_meas i).const_mul 1)
  have hsum_int : Integrable (fun ω ↦ Real.exp (1 * (∑ i ∈ Finset.range t, Z i) ω)) μ := by
    refine Integrable.of_mem_Icc (0 : ℝ) (Real.exp (t : ℝ)) hsum_meas.aemeasurable
      (ae_of_all _ fun ω ↦ ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr ?_⟩)
    rw [one_mul, Finset.sum_apply]
    calc ∑ i ∈ Finset.range t, Z i ω
        ≤ ∑ _i ∈ Finset.range t, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ (hZ_bounds i ω).2
      _ = (t : ℝ) := by simp
  have hmarkov :
      μ.real {ω : Ω | (D : ℝ) ≤ (∑ i ∈ Finset.range t, Z i) ω} ≤
        Real.exp (-(D : ℝ) + 2 * ρ * (t : ℝ)) := by
    have hm := measure_ge_le_exp_mul_mgf (μ := μ) (X := ∑ i ∈ Finset.range t, Z i)
      (t := 1) (D : ℝ) (by norm_num) hsum_int
    refine hm.trans ?_
    calc Real.exp (-1 * (D : ℝ)) * mgf (∑ i ∈ Finset.range t, Z i) μ 1
        ≤ Real.exp (-1 * (D : ℝ)) * Real.exp (2 * ρ * (t : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_mgf (Real.exp_pos _).le
      _ = Real.exp (-(D : ℝ) + 2 * ρ * (t : ℝ)) := by
          rw [← Real.exp_add]; congr 1; ring
  let bad : Set Ξ :=
    {u : Ξ | ¬ ∀ y : EuclideanSpace ℝ (Fin T), oracleProg (O y u) ≤ vecProg (1 / 4) y + 1}
  let B : ℕ → Set Ξ := fun i ↦ toMeasurable (Measure.map (ξ i) μ) bad
  have hB_ae : ∀ᵐ ω ∂μ, ∀ i : ℕ, ξ i ω ∉ B i := by
    rw [ae_all_iff]
    intro i
    have hB_meas : MeasurableSet (B i) := measurableSet_toMeasurable _ bad
    have hB_zero : (Measure.map (ξ i) μ) (B i) = 0 := by
      rw [show B i = toMeasurable (Measure.map (ξ i) μ) bad from rfl, measure_toMeasurable]
      exact ae_iff.mp (hO i).2.1
    rw [Measure.map_apply (hξ_meas i) hB_meas] at hB_zero
    exact ae_iff.mpr (by simpa [Set.preimage] using hB_zero)
  have hae_good : ∀ᵐ ω ∂μ,
      (∀ k : ℕ, vecProg 0 (x k ω) ≤
        (Finset.range k).sup fun i ↦ oracleProg (O (x i ω) (ξ i ω))) ∧
      ∀ i : ℕ, ∀ y : EuclideanSpace ℝ (Fin T),
        oracleProg (O y (ξ i ω)) ≤ vecProg (1 / 4) y + 1 := by
    filter_upwards [hx.ae_vecProg_le_sup, hB_ae] with ω hω1 hω2
    refine ⟨hω1, fun i y ↦ ?_⟩
    by_contra hnot
    exact hω2 i (subset_toMeasurable _ bad (fun h ↦ hnot (h y)))
  let N : Set Ω := {ω : Ω | ¬ (
    (∀ k : ℕ, vecProg 0 (x k ω) ≤
      (Finset.range k).sup fun i ↦ oracleProg (O (x i ω) (ξ i ω))) ∧
    ∀ i : ℕ, ∀ y : EuclideanSpace ℝ (Fin T),
      oracleProg (O y (ξ i ω)) ≤ vecProg (1 / 4) y + 1)}
  have hN_zero : μ N = 0 := ae_iff.mp hae_good
  have hsub : {ω : Ω | ∃ i ≤ t, D ≤ vecProg 0 (x i ω)} ⊆
      {ω : Ω | (D : ℝ) ≤ (∑ i ∈ Finset.range t, Z i) ω} ∪ N := by
    intro ω ⟨i, hit, hiD⟩
    by_cases hω : ω ∈ N
    · exact Or.inr hω
    · left
      have hω' :
          (∀ k : ℕ, vecProg 0 (x k ω) ≤
            (Finset.range k).sup fun j ↦ oracleProg (O (x j ω) (ξ j ω))) ∧
          ∀ j : ℕ, ∀ y : EuclideanSpace ℝ (Fin T),
            oracleProg (O y (ξ j ω)) ≤ vecProg (1 / 4) y + 1 := by
        simpa [N] using hω
      let M : ℕ → ℕ := fun k ↦ ∑ j ∈ Finset.range k, if ξ j ω ∈ S j then 1 else 0
      have hM_mono : ∀ {a b : ℕ}, a ≤ b → M a ≤ M b := fun {a b} hab ↦
        Finset.sum_le_sum_of_subset (Finset.range_mono hab)
      have hprog_le : ∀ k : ℕ, vecProg 0 (x k ω) ≤ M k := by
        intro k
        induction k using Nat.strong_induction_on with
        | ind k ih =>
          refine (hω'.1 k).trans (Finset.sup_le fun j hj ↦ ?_)
          have hjk : j < k := Finset.mem_range.mp hj
          have hvp : vecProg (1 / 4) (x j ω) ≤ vecProg 0 (x j ω) :=
            vecProg_mono (by norm_num) (x j ω)
          have hj_le : oracleProg (O (x j ω) (ξ j ω)) ≤ M (j + 1) := by
            rw [show M (j + 1) = M j + if ξ j ω ∈ S j then 1 else 0 from
              Finset.sum_range_succ _ j]
            by_cases hS : ξ j ω ∈ S j
            · simp only [hS, ↓reduceIte]
              exact (hω'.2 j (x j ω)).trans (Nat.add_le_add_right (hvp.trans (ih j hjk)) 1)
            · simp only [hS, ↓reduceIte, add_zero]
              have hnotA : ξ j ω ∉ A := fun hA ↦ hS (subset_toMeasurable _ A hA)
              have hle : oracleProg (O (x j ω) (ξ j ω)) ≤ vecProg (1 / 4) (x j ω) :=
                not_lt.mp fun hlt ↦ hnotA ⟨x j ω, hlt⟩
              exact hle.trans (hvp.trans (ih j hjk))
          exact hj_le.trans (hM_mono hjk)
      have hD_le_M : D ≤ M t := hiD.trans ((hprog_le i).trans (hM_mono hit))
      have hM_real : (M t : ℝ) = (∑ j ∈ Finset.range t, Z j) ω := by
        rw [Finset.sum_apply]
        dsimp only [M, Z]
        push_cast
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> simp
      rw [Set.mem_ofPred_eq, ← hM_real]
      exact Nat.cast_le.mpr hD_le_M
  have hN_real : μ.real N = 0 := by simp [measureReal_def, hN_zero]
  calc μ.real {ω : Ω | ∃ i ≤ t, D ≤ vecProg 0 (x i ω)}
      ≤ μ.real ({ω : Ω | (D : ℝ) ≤ (∑ i ∈ Finset.range t, Z i) ω} ∪ N) :=
        measureReal_mono hsub
    _ ≤ μ.real {ω : Ω | (D : ℝ) ≤ (∑ i ∈ Finset.range t, Z i) ω} + μ.real N :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-(D : ℝ) + 2 * ρ * (t : ℝ)) := by linarith

/-- **Arjevani et al. (2023) Lemma 1 (simultaneous all-iterate version)**: for any
zero-respecting algorithm interacting with independent probability-`ρ` zero-chain oracle draws
`ξ`, every iterate `i ≤ t` simultaneously satisfies `vecProg 0 (x i ω) < T` with probability at
least `1 - δ` whenever `2 * ρ * t ≤ T - Real.log (1 / δ)`. -/
theorem arjevani_probZeroChain_forall_prog_lt {Ω Ξ : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace Ξ] {μ : Measure Ω} [IsProbabilityMeasure μ] {T q : ℕ}
    (O : EuclideanSpace ℝ (Fin T) → Ξ →
      ∀ r : Fin (q + 1),
        ContinuousMultilinearMap ℝ (fun _ : Fin r.val ↦ EuclideanSpace ℝ (Fin T)) ℝ)
    (ξ : ℕ → Ω → Ξ) (x : ℕ → Ω → EuclideanSpace ℝ (Fin T)) {ρ δ : ℝ}
    (hξ_meas : ∀ i : ℕ, Measurable (ξ i)) (hξ_indep : iIndepFun ξ μ)
    (hO : ∀ i : ℕ, IsProbZeroChain O (Measure.map (ξ i) μ) ρ)
    (hx : IsZeroChainAlgorithm O ξ x μ) (hδ : 0 < δ) {t : ℕ}
    (ht : 2 * ρ * (t : ℝ) ≤ (T : ℝ) - Real.log (1 / δ)) :
    1 - δ ≤ μ.real {ω : Ω | ∀ i ≤ t, vecProg 0 (x i ω) < T} := by
  have hbad : μ.real {ω : Ω | ∃ i ≤ t, T ≤ vecProg 0 (x i ω)} ≤ δ :=
    (arjevani_probZeroChain_prob_ge_le O ξ x hξ_meas hξ_indep hO hx t T).trans
      (exp_tail_of_le_sub_log hδ ht)
  have huniv :
      (Set.univ : Set Ω) ⊆
        {ω : Ω | ∀ i ≤ t, vecProg 0 (x i ω) < T} ∪
          {ω : Ω | ∃ i ≤ t, T ≤ vecProg 0 (x i ω)} := by
    intro ω _; by_cases h : ∀ i ≤ t, vecProg 0 (x i ω) < T
    · exact Or.inl h
    · push Not at h; exact Or.inr h
  have hsum :
      (1 : ℝ) ≤ μ.real {ω : Ω | ∀ i ≤ t, vecProg 0 (x i ω) < T} +
        μ.real {ω : Ω | ∃ i ≤ t, T ≤ vecProg 0 (x i ω)} := by
    have h1 := measureReal_mono huniv (μ := μ)
    rw [probReal_univ] at h1
    exact h1.trans (measureReal_union_le _ _)
  linarith

/-- Convenience wrapper for `arjevani_probZeroChain_forall_prog_lt` when all oracle draws `ξ i`
share a common law `ν` under `μ`. -/
theorem arjevani_probZeroChain_forall_prog_lt_of_map_eq {Ω Ξ : Type*}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure Ξ} {T q : ℕ}
    (O : EuclideanSpace ℝ (Fin T) → Ξ →
      ∀ r : Fin (q + 1),
        ContinuousMultilinearMap ℝ (fun _ : Fin r.val ↦ EuclideanSpace ℝ (Fin T)) ℝ)
    (ξ : ℕ → Ω → Ξ) (x : ℕ → Ω → EuclideanSpace ℝ (Fin T)) {ρ δ : ℝ}
    (hξ_meas : ∀ i : ℕ, Measurable (ξ i)) (hξ_indep : iIndepFun ξ μ)
    (hmap : ∀ i : ℕ, Measure.map (ξ i) μ = ν) (hO : IsProbZeroChain O ν ρ)
    (hx : IsZeroChainAlgorithm O ξ x μ) (hδ : 0 < δ) {t : ℕ}
    (ht : 2 * ρ * (t : ℝ) ≤ (T : ℝ) - Real.log (1 / δ)) :
    1 - δ ≤ μ.real {ω : Ω | ∀ i ≤ t, vecProg 0 (x i ω) < T} :=
  arjevani_probZeroChain_forall_prog_lt O ξ x hξ_meas hξ_indep
    (fun i ↦ (hmap i).symm ▸ hO) hx hδ ht

/-- **Arjevani et al. (2023) Lemma 1 (step-`t` version)**: if `1 ≤ T`, `0 < ρ`, `0 < δ`, and
`t ≤ (T - Real.log (1 / δ)) / (2 * ρ)`, then `1 - δ ≤ μ.real {ω | vecProg 0 (x t ω) < T}`. -/
theorem arjevani_probZeroChain_prog_lt {Ω Ξ : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace Ξ] {μ : Measure Ω} [IsProbabilityMeasure μ] {T q : ℕ}
    (O : EuclideanSpace ℝ (Fin T) → Ξ →
      ∀ r : Fin (q + 1),
        ContinuousMultilinearMap ℝ (fun _ : Fin r.val ↦ EuclideanSpace ℝ (Fin T)) ℝ)
    (ξ : ℕ → Ω → Ξ) (x : ℕ → Ω → EuclideanSpace ℝ (Fin T)) {ρ δ : ℝ}
    (hρ : 0 < ρ) (hδ : 0 < δ)
    (hξ_meas : ∀ i : ℕ, Measurable (ξ i)) (hξ_indep : iIndepFun ξ μ)
    (hO : ∀ i : ℕ, IsProbZeroChain O (Measure.map (ξ i) μ) ρ)
    (hx : IsZeroChainAlgorithm O ξ x μ) {t : ℕ}
    (ht : (t : ℝ) ≤ ((T : ℝ) - Real.log (1 / δ)) / (2 * ρ)) :
    1 - δ ≤ μ.real {ω : Ω | vecProg 0 (x t ω) < T} := by
  have ht' : 2 * ρ * (t : ℝ) ≤ (T : ℝ) - Real.log (1 / δ) := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ρ)).mp ht
    linarith
  have hforall :=
    arjevani_probZeroChain_forall_prog_lt O ξ x hξ_meas hξ_indep hO hx hδ ht'
  refine hforall.trans (measureReal_mono fun ω hω ↦ hω t le_rfl)

end ProbZeroChain

/-! ### Section 3: Nontrivial Positive and Negative Witnesses -/

section Witnesses

private def projForm {T : ℕ} (i : Fin T) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin T)) ℝ :=
  ContinuousMultilinearMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin T)) ℝ (0 : Fin 1)
    (EuclideanSpace.proj i)

private lemma tensorProg_projForm {T : ℕ} (i : Fin T) : tensorProg (projForm i) = i.val + 1 := by
  have hsupp : tensorSupport (projForm i) = {i} := by
    ext j
    rw [tensorSupport_order_one_iff, Finset.mem_singleton]
    change (EuclideanSpace.proj i) (EuclideanSpace.single j 1) ≠ 0 ↔ j = i
    simp [eq_comm]
  rw [tensorProg_def, hsupp, Finset.sup_singleton]

/-- Nontrivial positive and negative witnesses for `vecProg` and `tensorProg`. -/
theorem supportProg_witness :
    vecProg (1 / 2) (EuclideanSpace.single (1 : Fin 3) 1) = 2 ∧
      vecProg 1 (EuclideanSpace.single (1 : Fin 3) 1) = 0 ∧
      tensorProg (ContinuousMultilinearMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 2)) ℝ
        (0 : Fin 1) (EuclideanSpace.proj (0 : Fin 2))) ≤ 1 ∧
      ¬ tensorProg (ContinuousMultilinearMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 2)) ℝ
        (0 : Fin 1) (EuclideanSpace.proj (1 : Fin 2))) ≤ 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hle : vecProg (1 / 2) (EuclideanSpace.single (1 : Fin 3) 1) ≤ 2 := by
      rw [vecProg_le_iff]; intro i hi
      simp [show i ≠ 1 from Fin.ne_of_gt (by omega)]
    have hge : 2 ≤ vecProg (1 / 2) (EuclideanSpace.single (1 : Fin 3) 1) := by
      refine lt_vecProg_of_lt_abs (i := (1 : Fin 3)) ?_
      simp; norm_num
    omega
  · rw [vecProg_eq_zero_iff]; intro i
    fin_cases i <;> simp
  · change tensorProg (projForm (0 : Fin 2)) ≤ 1
    rw [tensorProg_projForm]; norm_num
  · change ¬ tensorProg (projForm (1 : Fin 2)) ≤ 1
    rw [tensorProg_projForm]; norm_num

private def bernoulliHalf : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private lemma isProb_bernoulliHalf : IsProbabilityMeasure bernoulliHalf := by
  refine ⟨?_⟩
  rw [bernoulliHalf, add_apply, smul_apply, smul_apply]
  simp [ENNReal.inv_two_add_inv_two]

private lemma bernoulliHalf_singleton_true : bernoulliHalf {true} = 1 / 2 := by
  rw [bernoulliHalf, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ (MeasurableSet.singleton true),
    Measure.dirac_apply' _ (MeasurableSet.singleton true)]
  simp

private def bernoulliOracle (T : ℕ) (hT : 0 < T) (x : EuclideanSpace ℝ (Fin T)) (b : Bool)
    (r : Fin 2) :
    ContinuousMultilinearMap ℝ (fun _ : Fin r.val ↦ EuclideanSpace ℝ (Fin T)) ℝ :=
  match r with
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => if b then projForm ⟨min (vecProg (1 / 4) x) (T - 1), by omega⟩ else 0

private lemma oracleProg_bernoulliOracle {T : ℕ} (hT : 0 < T)
    (x : EuclideanSpace ℝ (Fin T)) (b : Bool) :
    oracleProg (bernoulliOracle T hT x b) =
      if b then min (vecProg (1 / 4) x) (T - 1) + 1 else 0 := by
  rw [oracleProg_eq_sup]
  have hsup : (Finset.univ.sup fun r : Fin 2 ↦ tensorProg (bernoulliOracle T hT x b r)) =
      tensorProg (bernoulliOracle T hT x b 1) := by
    refine le_antisymm (Finset.sup_le fun r _ ↦ ?_)
      (Finset.le_sup (f := fun r : Fin 2 ↦ tensorProg (bernoulliOracle T hT x b r))
        (Finset.mem_univ (1 : Fin 2)))
    fin_cases r
    · simp [bernoulliOracle]
    · exact le_rfl
  rw [hsup]
  dsimp [bernoulliOracle]
  split_ifs <;> simp [tensorProg_projForm]

private lemma isProbZeroChain_bernoulliOracle {T : ℕ} (hT : 0 < T) :
    IsProbZeroChain (bernoulliOracle T hT) bernoulliHalf (1 / 2) := by
  refine ⟨by norm_num, ae_of_all _ fun b x ↦ ?_, ?_⟩
  · rw [oracleProg_bernoulliOracle]
    split_ifs <;> omega
  · have hev :
        {b : Bool | ∃ x : EuclideanSpace ℝ (Fin T),
          vecProg (1 / 4) x < oracleProg (bernoulliOracle T hT x b)} = {true} := by
      ext b
      cases b with
      | false => simp [oracleProg_bernoulliOracle]
      | true =>
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, iff_true]
        refine ⟨0, ?_⟩
        simp [oracleProg_bernoulliOracle]
    rw [hev, measureReal_def, bernoulliHalf_singleton_true]
    norm_num

/-- Nontrivial positive and negative witnesses for `IsProbZeroChain`. -/
theorem probZeroChain_witness :
    ∃ (ν : Measure Bool)
      (O : EuclideanSpace ℝ (Fin 2) → Bool → ∀ r : Fin 2,
        ContinuousMultilinearMap ℝ (fun _ : Fin r.val ↦ EuclideanSpace ℝ (Fin 2)) ℝ),
      IsProbabilityMeasure ν ∧ IsProbZeroChain O ν (1 / 2) ∧ ¬ IsProbZeroChain O ν (1 / 4) := by
  refine ⟨bernoulliHalf, bernoulliOracle 2 (by norm_num), isProb_bernoulliHalf,
    isProbZeroChain_bernoulliOracle (by norm_num), fun h ↦ ?_⟩
  have hev :
      {b : Bool | ∃ x : EuclideanSpace ℝ (Fin 2),
        vecProg (1 / 4) x < oracleProg (bernoulliOracle 2 (by norm_num) x b)} = {true} := by
    ext b
    cases b with
    | false => simp [oracleProg_bernoulliOracle]
    | true =>
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, iff_true]
      refine ⟨0, ?_⟩
      simp [oracleProg_bernoulliOracle]
  have hle := h.2.2
  rw [hev, measureReal_def, bernoulliHalf_singleton_true] at hle
  norm_num at hle

/-- Nontrivial positive and negative witnesses for `IsZeroChainAlgorithm` and
`arjevani_probZeroChain_prog_lt`. -/
theorem zeroChainAlgorithm_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (O : EuclideanSpace ℝ (Fin 4) → Bool → ∀ r : Fin 2,
        ContinuousMultilinearMap ℝ (fun _ : Fin r.val ↦ EuclideanSpace ℝ (Fin 4)) ℝ)
      (ξ : ℕ → Ω → Bool) (x y : ℕ → Ω → EuclideanSpace ℝ (Fin 4)),
      IsProbabilityMeasure P ∧ IsZeroChainAlgorithm O ξ x P ∧ ¬ IsZeroChainAlgorithm O ξ y P ∧
        1 / 2 ≤ P.real {ω : Ω | vecProg 0 (x 2 ω) < 4} := by
  have : IsProbabilityMeasure bernoulliHalf := isProb_bernoulliHalf
  obtain ⟨Ω, mΩ, P, ξ, hξ_meas, hξ_law, hξ_indep, hP_prob⟩ :=
    ProbabilityTheory.exists_iid ℕ bernoulliHalf
  let O := bernoulliOracle 4 (by norm_num)
  let x : ℕ → Ω → EuclideanSpace ℝ (Fin 4) := fun t ω ↦
    if ∃ i ∈ Finset.range t, ξ i ω = true then EuclideanSpace.single (0 : Fin 4) 1 else 0
  let y : ℕ → Ω → EuclideanSpace ℝ (Fin 4) := fun _ _ ↦ EuclideanSpace.single (0 : Fin 4) 1
  have hx : IsZeroChainAlgorithm O ξ x P := by
    refine ae_of_all _ fun ω t ↦ ?_
    dsimp only [x]
    split_ifs with hex
    · classical
      let s := (Finset.range t).filter fun i ↦ ξ i ω = true
      have hs : s.Nonempty := by
        obtain ⟨i, hi1, hi2⟩ := hex
        exact ⟨i, Finset.mem_filter.mpr ⟨hi1, hi2⟩⟩
      let i₀ := s.min' hs
      have hi₀_mem := Finset.min'_mem s hs
      have hi₀_range : i₀ ∈ Finset.range t := (Finset.mem_filter.mp hi₀_mem).1
      have hi₀_true : ξ i₀ ω = true := (Finset.mem_filter.mp hi₀_mem).2
      have hi₀_zero : x i₀ ω = 0 := by
        dsimp only [x]
        split_ifs with h0
        · exfalso
          obtain ⟨j, hj1, hj2⟩ := h0
          have hmem : j ∈ s := Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr
              (lt_trans (Finset.mem_range.mp hj1) (Finset.mem_range.mp hi₀_range)), hj2⟩
          have hlt := Finset.mem_range.mp hj1
          have := Finset.min'_le s j hmem
          omega
        · rfl
      have h0_mem : (0 : Fin 4) ∈ oracleSupport (O (x i₀ ω) (ξ i₀ ω)) := by
        rw [mem_oracleSupport]
        refine ⟨1, ?_⟩
        rw [tensorSupport_order_one_iff]
        simp only [O, bernoulliOracle, hi₀_true, ↓reduceIte, hi₀_zero,
          vecProg_zero_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4), Nat.zero_min]
        change (EuclideanSpace.proj (0 : Fin 4)) (EuclideanSpace.single (0 : Fin 4) 1) ≠ 0
        simp
      intro a ha
      have ha0 : a = 0 := by
        rw [mem_vecSupport] at ha
        by_contra hne
        simp [hne] at ha
      subst ha0
      exact Finset.mem_biUnion.mpr ⟨i₀, hi₀_range, h0_mem⟩
    · simp
  have hy : ¬ IsZeroChainAlgorithm O ξ y P := by
    intro h
    have hall : ∀ ω : Ω, ¬ ∀ t : ℕ, vecSupport 0 (y t ω) ⊆
        (Finset.range t).biUnion fun i ↦ oracleSupport (O (y i ω) (ξ i ω)) := fun ω hω ↦ by
      have hmem : (0 : Fin 4) ∈ vecSupport 0 (y 0 ω) := by
        rw [mem_vecSupport]; simp [y]
      have hbad := hω 0 hmem
      simp at hbad
    have hc : {ω : Ω | ∀ t : ℕ, vecSupport 0 (y t ω) ⊆
        (Finset.range t).biUnion fun i ↦ oracleSupport (O (y i ω) (ξ i ω))}ᶜ = Set.univ :=
      Set.eq_univ_iff_forall.mpr hall
    have h0 : P Set.univ = 0 := by rw [← hc]; exact ae_iff.mp h
    simp at h0
  have hprob := arjevani_probZeroChain_prog_lt (T := 4) (q := 1) (ρ := 1 / 2) (δ := 1 / 2)
    O ξ x (by norm_num) (by norm_num) hξ_meas hξ_indep
    (fun i ↦ by rw [(hξ_law i).map_eq]; exact isProbZeroChain_bernoulliOracle (by norm_num))
    hx (t := 2) (by
      have hlog : Real.log (1 / (1 / 2 : ℝ)) ≤ 1 := by
        norm_num
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith)
  norm_num at hprob
  exact ⟨Ω, mΩ, P, O, ξ, x, y, hP_prob, hx, hy, hprob⟩

end Witnesses

end Optimization

end
