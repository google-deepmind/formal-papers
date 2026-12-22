module

public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import TauCeti.Analysis.Normed.Operator.WeaklyCompact.Basic

import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.Analysis.Normed.Lp.Reflexive
import TauCeti.Analysis.Normed.Module.Dual.KreinSmulian
import TauCeti.Analysis.LocallyConvex.Mazur
import TauCeti.Analysis.Normed.Module.WeakDual.Metric
import TauCeti.Analysis.Normed.Module.WeakSpace.EberleinSmulian
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact

/-!
# Krein's theorem and balanced convex hulls in complex Banach spaces

This file develops complex balanced convex hulls (`NormedSpace.complexAbsConvexHull`) and
relatively weakly compact sets (`NormedSpace.IsWeaklyCompactSet`) in complex normed and Banach
spaces, proving **Krein's theorem**: the closed balanced convex hull of a relatively weakly compact
subset of a complex Banach space is again relatively weakly compact.

We also prove permanence of total boundedness, compactness of closures, and separability under
`NormedSpace.complexAbsConvexHull`, deduce operator-hull transfer criteria for compact operators,
weakly compact operators, and operators with separable unit-ball image, and provide concrete
infinite-dimensional witnesses on `lp (fun _ : ℕ ↦ ℂ) 2`.

## Main declarations

* `NormedSpace.complexAbsConvexHull`, `NormedSpace.complexAbsConvexHull_def`,
  `NormedSpace.subset_complexAbsConvexHull`, `NormedSpace.balanced_complexAbsConvexHull`,
  `NormedSpace.convex_complexAbsConvexHull`, `NormedSpace.complexAbsConvexHull_min`:
  definition and hull API for `convexHull ℝ (balancedHull ℂ s)`.
* `NormedSpace.totallyBounded_complexAbsConvexHull`,
  `NormedSpace.isCompact_closure_complexAbsConvexHull`,
  `NormedSpace.isSeparable_closure_complexAbsConvexHull`:
  permanence of total boundedness, compactness of the closure, and separability.
* `NormedSpace.IsWeaklyCompactSet`, `NormedSpace.isWeaklyCompactSet_def`,
  `NormedSpace.isWeaklyCompactSet_iff`:
  relative weak compactness in complex normed spaces.
* `NormedSpace.IsWeaklyCompactSet.closure_complexAbsConvexHull`:
  **Krein's theorem**, via Eberlein–Šmulian, separable reduction, weak-star metrizability of
  `C(K₀, ℝ)*` and `F₀*`, Riesz–Markov–Kakutani representation, dominated convergence, and
  Krein–Šmulian.
* `ContinuousLinearMap.isCompactOperator_iff_totallyBounded_of_hull`,
  `ContinuousLinearMap.isCompactOperator_iff_isCompact_closure_of_hull`,
  `ContinuousLinearMap.isWeaklyCompact_iff_isWeaklyCompactSet_of_hull`,
  `ContinuousLinearMap.isSeparable_image_closedBall_iff_of_hull`:
  operator-hull transfer equivalences.
* `ContinuousLinearMap.id_lp_two_isWeaklyCompact_hull_witness`,
  `ContinuousLinearMap.rankOne_lp_two_hull_witness`:
  concrete witnesses on `lp (fun _ : ℕ ↦ ℂ) 2`.

## References

* M. Fabian, P. Habala, P. Hájek, V. Montesinos, and V. Zizler,
  *Banach Space Theory*, Theorem 3.58 (Krein's theorem).
* J. B. Conway, *A Course in Functional Analysis*, Chapter V.
* M. G. Cabrera-Padilla, A. Jiménez-Vargas, D. Ruiz-Casternado, *On composition ideals and dual
  ideals of bounded holomorphic mappings*, arXiv:2209.02956 (2022) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped BigOperators Pointwise

namespace NormedSpace

section HullBasic

variable {F : Type*} [AddCommGroup F] [Module ℂ F]

/-- The **complex balanced convex hull** (absolutely convex hull) of a subset `s` of a complex
vector space, defined as the real convex hull of its `ℂ`-balanced hull. -/
noncomputable def complexAbsConvexHull (s : Set F) : Set F :=
  convexHull ℝ (balancedHull ℂ s)

/-- Unfolding equality for `NormedSpace.complexAbsConvexHull`. -/
theorem complexAbsConvexHull_def (s : Set F) :
    complexAbsConvexHull s = convexHull ℝ (balancedHull ℂ s) :=
  rfl

/-- Every set is contained in its complex balanced convex hull. -/
theorem subset_complexAbsConvexHull {s : Set F} : s ⊆ complexAbsConvexHull s :=
  (subset_balancedHull ℂ).trans (subset_convexHull ℝ _)

/-- The complex balanced convex hull of a set is balanced over `ℂ`. -/
theorem balanced_complexAbsConvexHull {s : Set F} : Balanced ℂ (complexAbsConvexHull s) := by
  let C : Set F := {x | ∀ a : ℂ, ‖a‖ ≤ 1 → a • x ∈ complexAbsConvexHull s}
  have hC : Convex ℝ C := by
    intro x hx y hy u v hu hv huv a ha
    rw [smul_add, ← smul_comm u, ← smul_comm v]
    exact convex_convexHull ℝ _ (hx a ha) (hy a ha) hu hv huv
  have hsub : balancedHull ℂ s ⊆ C := fun y hy a ha ↦
    subset_convexHull ℝ _ ((balancedHull.balanced s).smul_mem ha hy)
  rw [balanced_iff_smul_mem]
  exact fun a ha x hx ↦ convexHull_min hsub hC hx a ha

/-- The complex balanced convex hull of a set is convex over `ℝ`. -/
theorem convex_complexAbsConvexHull {s : Set F} : Convex ℝ (complexAbsConvexHull s) :=
  convex_convexHull ℝ _

/-- `complexAbsConvexHull s` is the smallest `ℂ`-balanced `ℝ`-convex set containing `s`. -/
theorem complexAbsConvexHull_min {s t : Set F} (hst : s ⊆ t) (hbal : Balanced ℂ t)
    (hconv : Convex ℝ t) : complexAbsConvexHull s ⊆ t :=
  convexHull_min (hbal.balancedHull_subset_of_subset hst) hconv

/-- Monotonicity of `NormedSpace.complexAbsConvexHull`. -/
@[mono, gcongr]
theorem complexAbsConvexHull_mono {s t : Set F} (hst : s ⊆ t) :
    complexAbsConvexHull s ⊆ complexAbsConvexHull t :=
  complexAbsConvexHull_min (hst.trans subset_complexAbsConvexHull)
    balanced_complexAbsConvexHull convex_complexAbsConvexHull

/-- The complex balanced convex hull of the empty set is empty. -/
@[simp]
theorem complexAbsConvexHull_empty : complexAbsConvexHull (∅ : Set F) = ∅ := by
  simp [complexAbsConvexHull, balancedHull_eq_iUnion]

/-- The complex balanced convex hull of `s` is empty iff `s` is empty. -/
@[simp]
theorem complexAbsConvexHull_eq_empty {s : Set F} :
    complexAbsConvexHull s = ∅ ↔ s = ∅ :=
  ⟨fun h ↦ eq_empty_of_subset_empty (subset_complexAbsConvexHull.trans_eq h),
    fun h ↦ by subst h; exact complexAbsConvexHull_empty⟩

/-- The complex balanced convex hull of `s` is nonempty iff `s` is nonempty. -/
@[simp]
theorem complexAbsConvexHull_nonempty {s : Set F} :
    (complexAbsConvexHull s).Nonempty ↔ s.Nonempty := by
  simp only [← ne_empty_iff_nonempty, ne_eq, complexAbsConvexHull_eq_empty]

/-- If `s` is nonempty, `0` lies in its complex balanced convex hull. -/
theorem zero_mem_complexAbsConvexHull {s : Set F} (hs : s.Nonempty) :
    (0 : F) ∈ complexAbsConvexHull s :=
  balanced_complexAbsConvexHull.zero_mem (complexAbsConvexHull_nonempty.mpr hs)

/-- The complex balanced convex hull of `s` is contained in the `ℂ`-linear span of `s`. -/
theorem complexAbsConvexHull_subset_span {s : Set F} :
    complexAbsConvexHull s ⊆ (Submodule.span ℂ s : Set F) := by
  refine complexAbsConvexHull_min Submodule.subset_span ?_
    ((Submodule.span ℂ s).restrictScalars ℝ).convex
  rw [balanced_iff_smul_mem]
  exact fun a _ x hx ↦ (Submodule.span ℂ s).smul_mem a hx

end HullBasic

section HullNormed

variable {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℂ F]

/-- The closure of the complex balanced convex hull of `s` is balanced over `ℂ`. -/
theorem balanced_closure_complexAbsConvexHull {s : Set F} :
    Balanced ℂ (closure (complexAbsConvexHull s)) :=
  balanced_complexAbsConvexHull.closure

/-- The closure of the complex balanced convex hull of `s` is convex over `ℝ`. -/
theorem convex_closure_complexAbsConvexHull {s : Set F} :
    Convex ℝ (closure (complexAbsConvexHull s)) :=
  convex_complexAbsConvexHull.closure

/-- Taking the closure before `complexAbsConvexHull` yields the same closed hull. -/
theorem closure_complexAbsConvexHull_closure {s : Set F} :
    closure (complexAbsConvexHull (closure s)) = closure (complexAbsConvexHull s) := by
  refine le_antisymm ?_ (closure_mono (complexAbsConvexHull_mono subset_closure))
  refine closure_minimal (complexAbsConvexHull_min (closure_mono subset_complexAbsConvexHull)
    balanced_closure_complexAbsConvexHull convex_closure_complexAbsConvexHull) isClosed_closure

private lemma totallyBounded_balancedHull {s : Set F} (hs : TotallyBounded s) :
    TotallyBounded (balancedHull ℂ s) := by
  refine Metric.totallyBounded_iff.mpr fun ε hε ↦ ?_
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hs.isBounded
  set R' : ℝ := max R 0 + 1
  have hR' : 0 < R' := by positivity
  obtain ⟨t₁, ht₁_sub, ht₁_fin, ht₁_cov⟩ := Metric.finite_approx_of_totallyBounded
    (isCompact_closedBall (0 : ℂ) 1).totallyBounded (ε / (2 * R')) (by positivity)
  obtain ⟨t₂, ht₂_fin, ht₂_cov⟩ := Metric.totallyBounded_iff.mp hs (ε / 2) (half_pos hε)
  refine ⟨(fun p : ℂ × F ↦ p.1 • p.2) '' (t₁ ×ˢ t₂), (ht₁_fin.prod ht₂_fin).image _,
    fun x hx ↦ ?_⟩
  obtain ⟨r, hr, y, hy, rfl⟩ := mem_balancedHull_iff.mp hx
  obtain ⟨c, hc, hrc⟩ := mem_iUnion₂.mp (ht₁_cov (mem_closedBall_zero_iff.mpr hr))
  obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.mp (ht₂_cov hy)
  refine mem_iUnion₂.mpr ⟨c • z, ⟨(c, z), ⟨hc, hz⟩, rfl⟩, ?_⟩
  have hc1 : ‖c‖ ≤ 1 := mem_closedBall_zero_iff.mp (ht₁_sub hc)
  have hyR' : ‖y‖ ≤ R' := (hR y hy).trans ((le_max_left R 0).trans (by linarith))
  rw [mem_ball, dist_eq_norm] at hrc hyz ⊢
  calc ‖r • y - c • z‖ = ‖(r - c) • y + c • (y - z)‖ := by
        congr 1; simp only [sub_smul, smul_sub]; abel
    _ ≤ ‖r - c‖ * ‖y‖ + ‖c‖ * ‖y - z‖ :=
        (norm_add_le _ _).trans (by simp only [norm_smul, le_rfl])
    _ ≤ ‖r - c‖ * R' + 1 * ‖y - z‖ := by gcongr
    _ < (ε / (2 * R')) * R' + 1 * (ε / 2) :=
        add_lt_add (mul_lt_mul_of_pos_right hrc hR') (by simpa using hyz)
    _ = ε := by field_simp; ring

/-- A subset of a complex seminormed space has totally bounded balanced convex hull iff it is
totally bounded. -/
@[simp]
theorem totallyBounded_complexAbsConvexHull {s : Set F} :
    TotallyBounded (complexAbsConvexHull s) ↔ TotallyBounded s := by
  refine ⟨fun h ↦ h.subset subset_complexAbsConvexHull, fun h ↦ ?_⟩
  rw [complexAbsConvexHull_def, totallyBounded_convexHull]
  exact totallyBounded_balancedHull h

/-- In a complex Banach space, the closure of the complex balanced convex hull of a totally
bounded set is compact. -/
theorem isCompact_closure_complexAbsConvexHull [CompleteSpace F] {s : Set F}
    (hs : TotallyBounded s) : IsCompact (closure (complexAbsConvexHull s)) :=
  (totallyBounded_complexAbsConvexHull.mpr hs).closure.isCompact_of_isClosed isClosed_closure

/-- In a complex Banach space, the closure of the complex balanced convex hull of a set is compact
iff the closure of the set itself is compact. -/
theorem isCompact_closure_complexAbsConvexHull_iff [CompleteSpace F] {s : Set F} :
    IsCompact (closure (complexAbsConvexHull s)) ↔ IsCompact (closure s) :=
  ⟨fun h ↦ h.of_isClosed_subset isClosed_closure (closure_mono subset_complexAbsConvexHull),
    fun h ↦ isCompact_closure_complexAbsConvexHull (h.totallyBounded.subset subset_closure)⟩

/-- A subset of a complex seminormed space has separable complex balanced convex hull iff it is
separable. -/
@[simp]
theorem isSeparable_complexAbsConvexHull {s : Set F} :
    IsSeparable (complexAbsConvexHull s) ↔ IsSeparable s :=
  ⟨fun h ↦ h.mono subset_complexAbsConvexHull,
    fun h ↦ (h.span (R := ℂ)).mono complexAbsConvexHull_subset_span⟩

/-- A subset of a complex seminormed space has separable closed balanced convex hull iff it is
separable. -/
theorem isSeparable_closure_complexAbsConvexHull {s : Set F} :
    IsSeparable (closure (complexAbsConvexHull s)) ↔ IsSeparable s := by
  rw [isSeparable_closure, isSeparable_complexAbsConvexHull]

end HullNormed

section WeaklyCompactSet

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- A subset `s` of a complex normed space is **relatively weakly compact** if its closure in
`WeakSpace ℂ F` is compact. -/
def IsWeaklyCompactSet (s : Set F) : Prop :=
  IsCompact (closure (toWeakSpace ℂ F '' s))

/-- Unfolding equality for `NormedSpace.IsWeaklyCompactSet`. -/
theorem isWeaklyCompactSet_def (s : Set F) :
    IsWeaklyCompactSet s = IsCompact (closure (toWeakSpace ℂ F '' s)) :=
  rfl

/-- Characterization of `NormedSpace.IsWeaklyCompactSet`. -/
@[simp, grind =]
theorem isWeaklyCompactSet_iff (s : Set F) :
    IsWeaklyCompactSet s ↔ IsCompact (closure (toWeakSpace ℂ F '' s)) :=
  Iff.rfl

/-- Relative weak compactness is monotone with respect to set inclusion. -/
theorem IsWeaklyCompactSet.mono {s t : Set F} (ht : IsWeaklyCompactSet t) (hst : s ⊆ t) :
    IsWeaklyCompactSet s :=
  ht.of_isClosed_subset isClosed_closure (closure_mono (image_mono hst))

/-- The empty set is relatively weakly compact. -/
theorem isWeaklyCompactSet_empty : IsWeaklyCompactSet (∅ : Set F) := by
  simp [isWeaklyCompactSet_iff]

/-- A set is relatively weakly compact iff its norm closure is relatively weakly compact. -/
theorem isWeaklyCompactSet_closure {s : Set F} :
    IsWeaklyCompactSet (closure s) ↔ IsWeaklyCompactSet s := by
  refine ⟨fun h ↦ h.mono subset_closure, fun h ↦ ?_⟩
  rw [isWeaklyCompactSet_iff] at h ⊢
  have hsub : toWeakSpace ℂ F '' closure s ⊆ closure (toWeakSpace ℂ F '' s) :=
    image_closure_subset_closure_image (toWeakSpaceCLM ℂ F).continuous
  exact h.of_isClosed_subset isClosed_closure (closure_minimal hsub isClosed_closure)

/-- Every relatively weakly compact set is norm bounded. -/
theorem IsWeaklyCompactSet.isBounded {s : Set F} (hs : IsWeaklyCompactSet s) :
    Bornology.IsBounded s := by
  have hcomp : IsCompact (closure (toWeakSpace ℂ F '' s)) := (isWeaklyCompactSet_iff s).mp hs
  have hb : IsBounded ((toWeakSpace ℂ F) ⁻¹' closure (toWeakSpace ℂ F '' s)) :=
    IsCompact.isBounded_toWeakSpace_preimage (𝕜 := ℂ) (E := F) hcomp
  exact hb.subset
    ((subset_preimage_image (toWeakSpace ℂ F) s).trans (Set.preimage_mono subset_closure))

/-- **Eberlein–Šmulian** characterization of `IsWeaklyCompactSet`. -/
theorem isWeaklyCompactSet_iff_forall_tendsto_subseq {s : Set F} :
    IsWeaklyCompactSet s ↔
      ∀ u : ℕ → F, (∀ n, u n ∈ s) → ∃ x : F, ∃ σ : ℕ → ℕ, StrictMono σ ∧
        Tendsto (fun n ↦ toWeakSpace ℂ F (u (σ n))) atTop (𝓝 (toWeakSpace ℂ F x)) :=
  TauCeti.isCompact_closure_toWeakSpace_iff

/-! ### Helper lemmas for Krein's theorem -/

private lemma exists_finset_decomp_complexAbsConvexHull {s : Set F} {x : F}
    (hx : x ∈ complexAbsConvexHull s) :
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (c : ι → ℂ) (y : ι → F),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∀ i, ‖c i‖ ≤ 1) ∧ (∀ i, y i ∈ s) ∧
        ∑ i, w i • (c i • y i) = x := by
  classical
  rw [complexAbsConvexHull_def, mem_convexHull_iff_exists_fintype] at hx
  obtain ⟨ι, _, w, v, hw₀, hw₁, hv, rfl⟩ := hx
  choose c hc y hy hcy using fun i ↦ mem_balancedHull_iff.mp (hv i)
  refine ⟨ι, inferInstance, w, c, y, hw₀, hw₁, hc, hy, Finset.sum_congr rfl fun i _ ↦ ?_⟩
  dsimp only at hcy
  rw [hcy i]

private lemma isCompact_weakClosure_of_submodule {s : Set F} (hs : IsWeaklyCompactSet s)
    (F₀ : Submodule ℂ F) (hF₀ : IsClosed (F₀ : Set F)) {s₁ : Set F₀}
    (hs₁ : ∀ x ∈ s₁, (x : F) ∈ s) :
    IsCompact (closure (toWeakSpace ℂ F₀ '' s₁)) := by
  refine TauCeti.isCompact_closure_toWeakSpace_iff.mpr fun v hv ↦ ?_
  obtain ⟨z, σ, hσ, hlim⟩ :=
    TauCeti.isCompact_closure_toWeakSpace_iff.mp hs (fun n ↦ (v n : F)) fun n ↦ hs₁ _ (hv n)
  have hz : z ∈ F₀ := (F₀.restrictScalars ℝ).convex.mem_of_tendsto_weak hF₀
    (fun k ↦ (v (σ k)).property) hlim
  refine ⟨⟨z, hz⟩, σ, hσ, TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun g ↦ ?_⟩
  obtain ⟨f, hf, -⟩ := exists_extension_norm_eq F₀ g
  have hfg (w : F₀) : g w = f w := (hf w).symm
  have hlim_f := ((LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℂ F) f).tendsto
    (toWeakSpace ℂ F z)).comp hlim
  change Tendsto (fun k ↦ f (v (σ k) : F)) atTop (𝓝 (f z)) at hlim_f
  simpa only [hfg] using hlim_f

private def complexPartWeight : Fin 4 → ℂ → ℝ
  | 0, z => max z.re 0
  | 1, z => max (-z.re) 0
  | 2, z => max z.im 0
  | 3, z => max (-z.im) 0

private lemma complexPartWeight_nonneg (j : Fin 4) (z : ℂ) : 0 ≤ complexPartWeight j z := by
  fin_cases j <;> exact le_max_right _ _

private lemma complexPartWeight_le_one (j : Fin 4) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    complexPartWeight j z ≤ 1 := by
  fin_cases j <;> refine max_le ?_ zero_le_one
  · exact (le_abs_self _).trans ((Complex.abs_re_le_norm z).trans hz)
  · exact (neg_le_abs _).trans ((Complex.abs_re_le_norm z).trans hz)
  · exact (le_abs_self _).trans ((Complex.abs_im_le_norm z).trans hz)
  · exact (neg_le_abs _).trans ((Complex.abs_im_le_norm z).trans hz)

private lemma complexPartWeight_eq (z : ℂ) :
    z = ((complexPartWeight 0 z - complexPartWeight 1 z : ℝ) : ℂ) +
      ((complexPartWeight 2 z - complexPartWeight 3 z : ℝ) : ℂ) * Complex.I := by
  have hre : complexPartWeight 0 z - complexPartWeight 1 z = z.re := by
    change max z.re 0 - max (-z.re) 0 = z.re
    rcases le_total 0 z.re with h | h <;> simp [h]
  have him : complexPartWeight 2 z - complexPartWeight 3 z = z.im := by
    change max z.im 0 - max (-z.im) 0 = z.im
    rcases le_total 0 z.im with h | h <;> simp [h]
  rw [hre, him, Complex.re_add_im]

private noncomputable def convexSumFunctional {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {ι : Type*} [Fintype ι] (p : ι → K) (α : ι → ℝ) (hα0 : ∀ i, 0 ≤ α i)
    (hα1 : ∑ i, α i ≤ 1) : StrongDual ℝ C(K, ℝ) :=
  LinearMap.mkContinuous
    { toFun h := ∑ i, α i * h (p i)
      map_add' h₁ h₂ := by simp only [add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' r h := by
        simp only [smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring }
    1 fun h ↦ by
      rw [one_mul, Real.norm_eq_abs]
      calc |∑ i, α i * h (p i)|
          ≤ ∑ i, |α i * h (p i)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i, α i * |h (p i)| := Finset.sum_congr rfl fun i _ ↦ by
            rw [abs_mul, abs_of_nonneg (hα0 i)]
        _ ≤ ∑ i, α i * ‖h‖ := by
            gcongr with i
            · exact hα0 i
            · simpa only [Real.norm_eq_abs] using h.norm_coe_le_norm (p i)
        _ ≤ 1 * ‖h‖ := by rw [← Finset.sum_mul]; gcongr
        _ = ‖h‖ := one_mul _

private lemma norm_convexSumFunctional_le_one {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {ι : Type*} [Fintype ι] (p : ι → K) (α : ι → ℝ) (hα0 : ∀ i, 0 ≤ α i)
    (hα1 : ∑ i, α i ≤ 1) :
    ‖convexSumFunctional p α hα0 hα1‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma exists_finite_regular_measure_of_nonneg {K : Type*} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
    (Λ : WeakDual ℝ C(K, ℝ)) (hΛ : ∀ h : C(K, ℝ), 0 ≤ h → 0 ≤ Λ h) :
    ∃ ν : Measure K, IsFiniteMeasure ν ∧ ∀ h : C(K, ℝ), ∫ x, h x ∂ν = Λ h := by
  obtain ⟨ν, hreg, hint⟩ :=
    LinearMap.exists_regular_integral_eq (WeakDual.toStrongDual Λ).toLinearMap hΛ
  exact ⟨ν, ⟨isCompact_univ.measure_lt_top⟩, hint⟩

private noncomputable def weakEvalPart {F₀ : Type*} [NormedAddCommGroup F₀] [NormedSpace ℂ F₀]
    {K₀ : Set (WeakSpace ℂ F₀)} (g : WeakDual ℂ F₀) (φ : ℂ →L[ℝ] ℝ) : C(K₀, ℝ) where
  toFun x := φ (g ((toWeakSpace ℂ F₀).symm x.val))
  continuous_toFun :=
    φ.continuous.comp ((LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℂ F₀)
      (WeakDual.toStrongDual g)).comp continuous_subtypeVal)

private lemma tendsto_integral_weakEvalPart {F₀ : Type*} [NormedAddCommGroup F₀] [NormedSpace ℂ F₀]
    {K₀ : Set (WeakSpace ℂ F₀)} (hK₀ : IsCompact K₀) [MeasurableSpace K₀] [BorelSpace K₀]
    (ν : Measure K₀) [IsFiniteMeasure ν] (φ : ℂ →L[ℝ] ℝ) (hφ : ‖φ‖ ≤ 1)
    {g : ℕ → WeakDual ℂ F₀} {g₀ : WeakDual ℂ F₀}
    (hg_norm : ∀ m, ‖WeakDual.toStrongDual (g m)‖ ≤ 1)
    (hg_lim : Tendsto g atTop (𝓝 g₀)) :
    Tendsto (fun m ↦ ∫ x : K₀, weakEvalPart (g m) φ x ∂ν) atTop
      (𝓝 (∫ x : K₀, weakEvalPart g₀ φ x ∂ν)) := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hK₀.isBounded_toWeakSpace_preimage
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ max M 0)
    (fun m ↦ (weakEvalPart (g m) φ).continuous.aestronglyMeasurable)
    (integrable_const (max M 0)) (fun m ↦ Eventually.of_forall fun x ↦ ?_)
    (Eventually.of_forall fun x ↦ ?_)
  · simp only [weakEvalPart, ContinuousMap.coe_mk, Real.norm_eq_abs]
    have hxM : ‖(toWeakSpace ℂ F₀).symm x.val‖ ≤ M := hM _ (by simp)
    calc |φ ((g m) ((toWeakSpace ℂ F₀).symm x.val))|
        ≤ ‖φ‖ * (‖WeakDual.toStrongDual (g m)‖ * ‖(toWeakSpace ℂ F₀).symm x.val‖) :=
          (φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left
            ((WeakDual.toStrongDual (g m)).le_opNorm _) (norm_nonneg _))
      _ ≤ 1 * (1 * max M 0) := by
          gcongr
          · exact hg_norm m
          · exact hxM.trans (le_max_left M 0)
      _ = max M 0 := by ring
  · exact (φ.continuous.tendsto _).comp
      (((WeakDual.continuous_eval continuous_id ((toWeakSpace ℂ F₀).symm x.val)).tendsto g₀).comp
        hg_lim)

private noncomputable def dualPairIntegral {F₀ : Type*} [NormedAddCommGroup F₀] [NormedSpace ℂ F₀]
    {K₀ : Set (WeakSpace ℂ F₀)} [MeasurableSpace K₀] (ν : Fin 4 → Measure K₀)
    (g : WeakDual ℂ F₀) : ℂ :=
  ((∫ x : K₀, weakEvalPart g Complex.reCLM x ∂ν 0 -
      ∫ x : K₀, weakEvalPart g Complex.reCLM x ∂ν 1 -
    (∫ x : K₀, weakEvalPart g Complex.imCLM x ∂ν 2 -
      ∫ x : K₀, weakEvalPart g Complex.imCLM x ∂ν 3)) : ℂ) +
  ((∫ x : K₀, weakEvalPart g Complex.imCLM x ∂ν 0 -
      ∫ x : K₀, weakEvalPart g Complex.imCLM x ∂ν 1 +
    (∫ x : K₀, weakEvalPart g Complex.reCLM x ∂ν 2 -
      ∫ x : K₀, weakEvalPart g Complex.reCLM x ∂ν 3)) : ℂ) * Complex.I

private lemma tendsto_dualPairIntegral {F₀ : Type*} [NormedAddCommGroup F₀] [NormedSpace ℂ F₀]
    {K₀ : Set (WeakSpace ℂ F₀)} (hK₀ : IsCompact K₀) [MeasurableSpace K₀] [BorelSpace K₀]
    (ν : Fin 4 → Measure K₀) [∀ j, IsFiniteMeasure (ν j)]
    {g : ℕ → WeakDual ℂ F₀} {g₀ : WeakDual ℂ F₀}
    (hg_norm : ∀ m, ‖WeakDual.toStrongDual (g m)‖ ≤ 1)
    (hg_lim : Tendsto g atTop (𝓝 g₀)) :
    Tendsto (fun m ↦ dualPairIntegral ν (g m)) atTop (𝓝 (dualPairIntegral ν g₀)) := by
  have ht (j : Fin 4) (φ : ℂ →L[ℝ] ℝ) (hφ : ‖φ‖ ≤ 1) :=
    tendsto_integral_weakEvalPart hK₀ (ν j) φ hφ hg_norm hg_lim
  have hre' := (Complex.continuous_ofReal.tendsto _).comp
    (((ht 0 Complex.reCLM Complex.reCLM_norm.le).sub
      (ht 1 Complex.reCLM Complex.reCLM_norm.le)).sub
      ((ht 2 Complex.imCLM Complex.imCLM_norm.le).sub
        (ht 3 Complex.imCLM Complex.imCLM_norm.le)))
  have him' := (Complex.continuous_ofReal.tendsto _).comp
    (((ht 0 Complex.imCLM Complex.imCLM_norm.le).sub
      (ht 1 Complex.imCLM Complex.imCLM_norm.le)).add
      ((ht 2 Complex.reCLM Complex.reCLM_norm.le).sub
        (ht 3 Complex.reCLM Complex.reCLM_norm.le)))
  simpa only [dualPairIntegral, Function.comp_def, Complex.ofReal_sub, Complex.ofReal_add] using
    hre'.add (him'.mul_const Complex.I)

private lemma complex_sum_apply_eq_dual {F₀ : Type*} [NormedAddCommGroup F₀] [NormedSpace ℂ F₀]
    {K₀ : Set (WeakSpace ℂ F₀)} {ι : Type} [Fintype ι] (w : ι → ℝ) (c : ι → ℂ) (y : ι → F₀)
    (p : ι → K₀) (hp : ∀ i, (p i).val = toWeakSpace ℂ F₀ (y i))
    (L : Fin 4 → StrongDual ℝ C(K₀, ℝ))
    (hL : ∀ j h, L j h = ∑ i, (w i * complexPartWeight j (c i)) * h (p i))
    (g : StrongDual ℂ F₀) :
    let e := weakEvalPart (K₀ := K₀) (StrongDual.toWeakDual g)
    g (∑ i, w i • (c i • y i)) =
      ((L 0 (e Complex.reCLM) - L 1 (e Complex.reCLM) -
        (L 2 (e Complex.imCLM) - L 3 (e Complex.imCLM))) : ℂ) +
      ((L 0 (e Complex.imCLM) - L 1 (e Complex.imCLM) +
        (L 2 (e Complex.reCLM) - L 3 (e Complex.reCLM))) : ℂ) * Complex.I := by
  dsimp only
  have hlin : g (∑ i, w i • (c i • y i)) = ∑ i, (w i : ℂ) * c i * g (y i) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Complex.coe_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_assoc]
  rw [hlin]
  simp only [hL, Complex.ofReal_sum, Complex.ofReal_mul, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hre : weakEvalPart (StrongDual.toWeakDual g) Complex.reCLM (p i) = (g (y i)).re := by
    simp [weakEvalPart, hp i]
  have him : weakEvalPart (StrongDual.toWeakDual g) Complex.imCLM (p i) = (g (y i)).im := by
    simp [weakEvalPart, hp i]
  rw [hre, him]
  conv_lhs => rw [complexPartWeight_eq (c i), ← Complex.re_add_im (g (y i))]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma firstCountable_weakStarClosedBall {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [ProperSpace 𝕜] [SeparableSpace E]
    (f : StrongDual 𝕜 E) (r : ℝ) :
    FirstCountableTopology (WeakDual.toStrongDual ⁻¹' closedBall f r : Set (WeakDual 𝕜 E)) := by
  let : Nonempty (closedBall (0 : E) 1) := ⟨⟨0, by simp⟩⟩
  let m₁ := StrongDual.weakStarClosedBallMetricSpace f r
  let m₂ := WeakDual.metricSpaceOfDenseSeq (WeakDual.isCompact_closedBall f r)
    (denseRange_denseSeq (closedBall (0 : E) 1))
  have hdist (g h) : @dist _ m₁.toDist g h = @dist _ m₂.toDist g h :=
    (StrongDual.weakStarClosedBallMetricSpace_dist f r g h).trans
      (WeakDual.metricSpaceOfDenseSeq_dist (WeakDual.isCompact_closedBall f r)
        (denseRange_denseSeq (closedBall (0 : E) 1)) g h).symm
  have htop₁₂ : m₁.toUniformSpace.toTopologicalSpace = m₂.toUniformSpace.toTopologicalSpace :=
    TopologicalSpace.ext_iff.mpr fun U ↦ by
      simp only [@Metric.isOpen_iff _ m₁.toPseudoMetricSpace,
        @Metric.isOpen_iff _ m₂.toPseudoMetricSpace, Set.subset_def,
        @Metric.mem_ball _ m₁.toPseudoMetricSpace, @Metric.mem_ball _ m₂.toPseudoMetricSpace, hdist]
  have htop : m₁.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace
        (WeakDual.toStrongDual ⁻¹' closedBall f r : Set (WeakDual 𝕜 E))) :=
    htop₁₂.trans (WeakDual.metricSpaceOfDenseSeq_toTopologicalSpace
      (WeakDual.isCompact_closedBall f r) (denseRange_denseSeq (closedBall (0 : E) 1)))
  let : MetricSpace (WeakDual.toStrongDual ⁻¹' closedBall f r : Set (WeakDual 𝕜 E)) := m₁
  have hfc : @FirstCountableTopology _ m₁.toUniformSpace.toTopologicalSpace :=
    @UniformSpace.firstCountableTopology _ m₁.toUniformSpace inferInstance
  exact (congrArg (@FirstCountableTopology _) htop).mp hfc

private lemma exists_dualPairIntegral_subseq {F₀ : Type*} [NormedAddCommGroup F₀]
    [NormedSpace ℂ F₀] [SeparableSpace F₀] {K₀ : Set (WeakSpace ℂ F₀)} (hK₀ : IsCompact K₀)
    [MeasurableSpace K₀] [BorelSpace K₀] {ι : ℕ → Type} [∀ n, Fintype (ι n)]
    (w : ∀ n, ι n → ℝ) (c : ∀ n, ι n → ℂ) (y₀ : ∀ n, ι n → F₀) (p : ∀ n, ι n → K₀)
    (hp : ∀ n i, (p n i).val = toWeakSpace ℂ F₀ (y₀ n i))
    (hw₀ : ∀ n i, 0 ≤ w n i) (hw₁ : ∀ n, ∑ i, w n i = 1) (hc : ∀ n i, ‖c n i‖ ≤ 1) :
    ∃ (σ : ℕ → ℕ) (ν : Fin 4 → Measure K₀),
      StrictMono σ ∧ (∀ j, IsFiniteMeasure (ν j)) ∧
        ∀ g : StrongDual ℂ F₀,
          Tendsto (fun k ↦ g (∑ i, w (σ k) i • (c (σ k) i • y₀ (σ k) i))) atTop
            (𝓝 (dualPairIntegral ν (StrongDual.toWeakDual g))) := by
  have : CompactSpace K₀ := isCompact_iff_compactSpace.mp hK₀
  have : MetrizableSpace K₀ := by
    have hK₀_eq : toWeakSpace ℂ F₀ '' ((toWeakSpace ℂ F₀) ⁻¹' K₀) = K₀ :=
      Set.image_preimage_eq K₀ (toWeakSpace ℂ F₀).surjective
    have hK₀' : IsCompact (toWeakSpace ℂ F₀ '' ((toWeakSpace ℂ F₀) ⁻¹' K₀)) := by rwa [hK₀_eq]
    rw [← hK₀_eq]
    exact TauCeti.metrizableSpace_toWeakSpace_of_isSeparable_of_isCompact
      (IsSeparable.of_separableSpace _) hK₀'
  have : SeparableSpace C(K₀, ℝ) := inferInstance
  have hα0 (j : Fin 4) (n : ℕ) (i : ι n) : 0 ≤ w n i * complexPartWeight j (c n i) :=
    mul_nonneg (hw₀ n i) (complexPartWeight_nonneg j (c n i))
  have hα1 (j : Fin 4) (n : ℕ) : ∑ i, w n i * complexPartWeight j (c n i) ≤ 1 := by
    calc ∑ i, w n i * complexPartWeight j (c n i) ≤ ∑ i, w n i * 1 := by
          gcongr with i
          · exact hw₀ n i
          · exact complexPartWeight_le_one j (hc n i)
      _ = 1 := by simp [hw₁ n]
  let L (n : ℕ) (j : Fin 4) := convexSumFunctional (p n) _ (hα0 j n) (hα1 j n)
  let B_C : Set (WeakDual ℝ C(K₀, ℝ)) := WeakDual.toStrongDual ⁻¹' closedBall 0 1
  have : CompactSpace B_C := isCompact_iff_compactSpace.mp (WeakDual.isCompact_closedBall 0 1)
  have : FirstCountableTopology B_C := firstCountable_weakStarClosedBall 0 1
  let seq (n : ℕ) (j : Fin 4) : B_C :=
    ⟨StrongDual.toWeakDual (L n j), by simpa [B_C] using norm_convexSumFunctional_le_one ..⟩
  obtain ⟨Λ, σ, hσ, hlim_seq⟩ := SeqCompactSpace.tendsto_subseq seq
  have hlim (j : Fin 4) : Tendsto (fun k ↦ StrongDual.toWeakDual (L (σ k) j)) atTop
      (𝓝 (Λ j : WeakDual ℝ C(K₀, ℝ))) :=
    (continuous_subtypeVal.comp
      (continuous_apply j : Continuous fun f : Fin 4 → B_C ↦ f j)).tendsto Λ |>.comp hlim_seq
  have hnonneg (j : Fin 4) (h : C(K₀, ℝ)) (hh : 0 ≤ h) : 0 ≤ (Λ j : WeakDual ℝ C(K₀, ℝ)) h := by
    have hev : Tendsto (fun k ↦ (L (σ k) j) h) atTop (𝓝 ((Λ j : WeakDual ℝ C(K₀, ℝ)) h)) := by
      simpa only [Function.comp_def, id_eq, StrongDual.toWeakDual_apply] using
        ((WeakDual.continuous_eval continuous_id h).tendsto
          (Λ j : WeakDual ℝ C(K₀, ℝ))).comp (hlim j)
    refine ge_of_tendsto hev (Eventually.of_forall fun k ↦ ?_)
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hα0 j (σ k) i) (hh _)
  choose ν hν hint using fun j : Fin 4 ↦
    exists_finite_regular_measure_of_nonneg (Λ j : WeakDual ℝ C(K₀, ℝ)) (hnonneg j)
  refine ⟨σ, ν, hσ, hν, fun g ↦ ?_⟩
  simp_rw [fun k ↦ complex_sum_apply_eq_dual (w (σ k)) (c (σ k)) (y₀ (σ k)) (p (σ k))
    (hp (σ k)) (L (σ k)) (fun _ _ ↦ rfl) g]
  have heval (j : Fin 4) (φ : ℂ →L[ℝ] ℝ) :
      Tendsto (fun k ↦ L (σ k) j (weakEvalPart (StrongDual.toWeakDual g) φ)) atTop
        (𝓝 (∫ x : K₀, weakEvalPart (StrongDual.toWeakDual g) φ x ∂ν j)) := by
    rw [hint j]
    have hev := (WeakDual.continuous_eval continuous_id
      (weakEvalPart (StrongDual.toWeakDual g) φ)).tendsto
        (Λ j : WeakDual ℝ C(K₀, ℝ)) |>.comp (hlim j)
    simpa only [Function.comp_def, id_eq, StrongDual.toWeakDual_apply] using hev
  have hre' := (Complex.continuous_ofReal.tendsto _).comp
    (((heval 0 Complex.reCLM).sub (heval 1 Complex.reCLM)).sub
      ((heval 2 Complex.imCLM).sub (heval 3 Complex.imCLM)))
  have him' := (Complex.continuous_ofReal.tendsto _).comp
    (((heval 0 Complex.imCLM).sub (heval 1 Complex.imCLM)).add
      ((heval 2 Complex.reCLM).sub (heval 3 Complex.reCLM)))
  simpa only [dualPairIntegral, Function.comp_def, Complex.ofReal_sub, Complex.ofReal_add] using
    hre'.add (him'.mul_const Complex.I)

private lemma exists_weak_limit_of_dualPairIntegral {F₀ : Type*} [NormedAddCommGroup F₀]
    [NormedSpace ℂ F₀] [CompleteSpace F₀] [SeparableSpace F₀]
    {K₀ : Set (WeakSpace ℂ F₀)} (hK₀ : IsCompact K₀) [MeasurableSpace K₀] [BorelSpace K₀]
    (ν : Fin 4 → Measure K₀) [∀ j, IsFiniteMeasure (ν j)] {v : ℕ → F₀}
    (hv : ∀ g : StrongDual ℂ F₀,
      Tendsto (fun k ↦ g (v k)) atTop (𝓝 (dualPairIntegral ν (StrongDual.toWeakDual g)))) :
    ∃ z₀ : F₀, Tendsto (fun k ↦ toWeakSpace ℂ F₀ (v k)) atTop (𝓝 (toWeakSpace ℂ F₀ z₀)) := by
  let Φ_weak : WeakDual ℂ F₀ →ₗ[ℂ] ℂ :=
    { toFun := dualPairIntegral ν
      map_add' g₁ g₂ := by
        have h12 := hv (WeakDual.toStrongDual (g₁ + g₂))
        change Tendsto (fun k ↦ (WeakDual.toStrongDual g₁) (v k) +
          (WeakDual.toStrongDual g₂) (v k)) atTop _ at h12
        exact tendsto_nhds_unique (by simpa using h12)
          ((hv (WeakDual.toStrongDual g₁)).add (hv (WeakDual.toStrongDual g₂)))
      map_smul' a g := by
        have hag := hv (WeakDual.toStrongDual (a • g))
        change Tendsto (fun k ↦ a * (WeakDual.toStrongDual g) (v k)) atTop _ at hag
        exact tendsto_nhds_unique (by simpa using hag)
          ((hv (WeakDual.toStrongDual g)).const_mul a) }
  let B : Set (WeakDual ℂ F₀) := WeakDual.toStrongDual ⁻¹' closedBall 0 1
  have hB_closed : IsClosed B := (WeakDual.isCompact_closedBall 0 1).isClosed
  have : FirstCountableTopology B := firstCountable_weakStarClosedBall 0 1
  have hslice_closed : IsClosed ((LinearMap.ker Φ_weak : Set (WeakDual ℂ F₀)) ∩ B) := by
    let S : Set B := Subtype.val ⁻¹' (LinearMap.ker Φ_weak : Set (WeakDual ℂ F₀))
    have hS_seq : IsSeqClosed S := by
      intro g g₀ hg hglim
      have hΦlim :=
        tendsto_dualPairIntegral hK₀ ν (fun m ↦ mem_closedBall_zero_iff.mp (g m).property)
        (continuous_subtypeVal.tendsto g₀ |>.comp hglim)
      have hΦ0 : Tendsto (fun m ↦ dualPairIntegral ν (g m : WeakDual ℂ F₀)) atTop (𝓝 0) := by
        simpa only [show ∀ m, dualPairIntegral ν (g m : WeakDual ℂ F₀) = 0 from hg] using
          tendsto_const_nhds (x := (0 : ℂ))
      exact tendsto_nhds_unique hΦlim hΦ0
    have himg : Subtype.val '' S = (LinearMap.ker Φ_weak : Set (WeakDual ℂ F₀)) ∩ B := by
      ext f; simp [S, and_comm]
    rw [← himg]
    exact hB_closed.isClosedEmbedding_subtypeVal.isClosedMap _ hS_seq.isClosed
  have hker_closed : IsClosed (LinearMap.ker Φ_weak : Set (WeakDual ℂ F₀)) :=
    (Submodule.isClosed_iff_isClosed_inter_closedBall_zero_one (LinearMap.ker Φ_weak)).mpr
      hslice_closed
  let Φ_clm : StrongDual ℂ (WeakDual ℂ F₀) :=
    ⟨Φ_weak, LinearMap.continuous_of_isClosed_ker Φ_weak hker_closed⟩
  obtain ⟨z₀, hz₀⟩ := WeakDual.exists_forall_apply_eq_apply Φ_clm
  refine ⟨z₀, TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun g ↦ ?_⟩
  have hgz : dualPairIntegral ν (StrongDual.toWeakDual g) = g z₀ := by
    simpa [Φ_clm, Φ_weak] using hz₀ (StrongDual.toWeakDual g)
  simpa [hgz] using hv g

/-- **Krein's theorem**: in a complex Banach space, the closed balanced convex hull of a relatively
weakly compact set is relatively weakly compact. -/
theorem IsWeaklyCompactSet.closure_complexAbsConvexHull [CompleteSpace F] {s : Set F}
    (hs : IsWeaklyCompactSet s) :
    IsWeaklyCompactSet (closure (complexAbsConvexHull s)) := by
  rw [isWeaklyCompactSet_closure, isWeaklyCompactSet_iff_forall_tendsto_subseq]
  intro u hu
  choose ι _ w c y hw₀ hw₁ hc hy hu_eq using
    fun n ↦ exists_finset_decomp_complexAbsConvexHull (hu n)
  let s₀ : Set F := range (fun q : (n : ℕ) × ι n ↦ y q.1 q.2)
  let F₀ : Submodule ℂ F := (Submodule.span ℂ s₀).topologicalClosure
  have hF₀_closed : IsClosed (F₀ : Set F) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace F₀ := hF₀_closed.completeSpace_coe
  have : SeparableSpace F₀ :=
    ((countable_range _).isSeparable.span (R := ℂ)).closure.separableSpace
  let y₀ (n : ℕ) (i : ι n) : F₀ :=
    ⟨y n i, Submodule.le_topologicalClosure _
      (Submodule.subset_span (mem_range_self (⟨n, i⟩ : (k : ℕ) × ι k)))⟩
  have hsum_coe (n : ℕ) : ((∑ i, w n i • (c n i • y₀ n i) : F₀) : F) = u n := by
    simpa [y₀] using hu_eq n
  let s₁ : Set F₀ := range (fun q : (n : ℕ) × ι n ↦ y₀ q.1 q.2)
  let K₀ : Set (WeakSpace ℂ F₀) := closure (toWeakSpace ℂ F₀ '' s₁)
  have hK₀ : IsCompact K₀ :=
    isCompact_weakClosure_of_submodule hs F₀ hF₀_closed
      (by rintro _ ⟨q, rfl⟩; exact hy q.1 q.2)
  let p (n : ℕ) (i : ι n) : K₀ :=
    ⟨toWeakSpace ℂ F₀ (y₀ n i),
      subset_closure (mem_image_of_mem _ (mem_range_self (⟨n, i⟩ : (k : ℕ) × ι k)))⟩
  let : MeasurableSpace K₀ := borel K₀
  have : BorelSpace K₀ := ⟨rfl⟩
  obtain ⟨σ, ν, hσ, hν, hv⟩ :=
    exists_dualPairIntegral_subseq hK₀ w c y₀ p (fun _ _ ↦ rfl) hw₀ hw₁ hc
  obtain ⟨z₀, hz₀⟩ := exists_weak_limit_of_dualPairIntegral hK₀ ν hv
  refine ⟨(z₀ : F), σ, hσ, ?_⟩
  have hsub := ((WeakSpace.map F₀.subtypeL).continuous.tendsto (toWeakSpace ℂ F₀ z₀)).comp hz₀
  have heq_fun :
      (fun k ↦ WeakSpace.map F₀.subtypeL
        (toWeakSpace ℂ F₀ (∑ i, w (σ k) i • (c (σ k) i • y₀ (σ k) i)))) =
      fun k ↦ toWeakSpace ℂ F (u (σ k)) :=
    funext fun k ↦ congrArg (toWeakSpace ℂ F) (hsum_coe (σ k))
  have hmap_z₀ :
      WeakSpace.map F₀.subtypeL (toWeakSpace ℂ F₀ z₀) = toWeakSpace ℂ F (z₀ : F) := rfl
  simpa only [Function.comp_def, heq_fun, hmap_z₀] using hsub

end WeaklyCompactSet

end NormedSpace

namespace ContinuousLinearMap

open NormedSpace

section HullTransfer

variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]

section SeminormedTarget

variable [SeminormedAddCommGroup F] [NormedSpace ℂ F]

/-- A continuous linear map into a complex Banach space is a compact operator iff a set `s` whose
closed balanced convex hull surrounds `T (closedBall 0 1)` is totally bounded. -/
theorem isCompactOperator_iff_totallyBounded_of_hull [CompleteSpace F]
    {T : E →L[ℂ] F} {s : Set F}
    (hs : s ⊆ T '' Metric.closedBall 0 1)
    (hT : T '' Metric.closedBall 0 1 ⊆ closure (complexAbsConvexHull s)) :
    IsCompactOperator T ↔ TotallyBounded s :=
  ⟨fun hc ↦ (hc.totallyBounded_image_closedBall 1).subset hs, fun htb ↦
    (isCompactOperator_iff_totallyBounded_image_closedBall (T : E →ₗ[ℂ] F) zero_lt_one).mpr
      ((totallyBounded_complexAbsConvexHull.mpr htb).closure.subset hT)⟩

/-- A continuous linear map into a complex Banach space is a compact operator iff the closure of a
set `s` whose closed balanced convex hull surrounds `T (closedBall 0 1)` is compact. -/
theorem isCompactOperator_iff_isCompact_closure_of_hull [CompleteSpace F]
    {T : E →L[ℂ] F} {s : Set F}
    (hs : s ⊆ T '' Metric.closedBall 0 1)
    (hT : T '' Metric.closedBall 0 1 ⊆ closure (complexAbsConvexHull s)) :
    IsCompactOperator T ↔ IsCompact (closure s) := by
  rw [isCompactOperator_iff_totallyBounded_of_hull hs hT]
  exact ⟨fun h ↦ h.closure.isCompact_of_isClosed isClosed_closure,
    fun h ↦ h.totallyBounded.subset subset_closure⟩

/-- The image of the closed unit ball under `T` is separable iff a set `s` whose closed balanced
convex hull surrounds `T (closedBall 0 1)` is separable. -/
theorem isSeparable_image_closedBall_iff_of_hull
    {T : E →L[ℂ] F} {s : Set F}
    (hs : s ⊆ T '' Metric.closedBall 0 1)
    (hT : T '' Metric.closedBall 0 1 ⊆ closure (complexAbsConvexHull s)) :
    IsSeparable (T '' Metric.closedBall 0 1) ↔ IsSeparable s :=
  ⟨fun h ↦ h.mono hs, fun h ↦ (isSeparable_closure_complexAbsConvexHull.mpr h).mono hT⟩

end SeminormedTarget

section NormedTarget

variable [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- A continuous linear map into a complex Banach space is weakly compact iff a set `s` whose
closed balanced convex hull surrounds `T (closedBall 0 1)` is relatively weakly compact. -/
theorem isWeaklyCompact_iff_isWeaklyCompactSet_of_hull [CompleteSpace F]
    {T : E →L[ℂ] F} {s : Set F}
    (hs : s ⊆ T '' Metric.closedBall 0 1)
    (hT : T '' Metric.closedBall 0 1 ⊆ closure (complexAbsConvexHull s)) :
    T.IsWeaklyCompact ↔ IsWeaklyCompactSet s := by
  refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
  · have hT_set : IsWeaklyCompactSet (T '' Metric.closedBall 0 1) := by
      rwa [isWeaklyCompactSet_iff, ← isWeaklyCompact_def]
    exact hT_set.mono hs
  · have h_hull : IsWeaklyCompactSet (closure (complexAbsConvexHull s)) :=
      hw.closure_complexAbsConvexHull
    rw [isWeaklyCompact_def, ← isWeaklyCompactSet_iff]
    exact h_hull.mono hT

end NormedTarget

end HullTransfer

section Witnesses

open scoped ENNReal

/-- Concrete infinite-dimensional witness on `lp (fun _ : ℕ ↦ ℂ) 2`: the unit sphere `s` and the
identity operator satisfy the hull conditions, so `IsWeaklyCompactSet` transfers to weak
compactness of `id` and `closure (complexAbsConvexHull s)`, while `¬ IsCompactOperator id` rules out
total boundedness of `s`, and separability transfers cleanly. -/
theorem id_lp_two_isWeaklyCompact_hull_witness :
    let H := lp (fun _ : ℕ ↦ ℂ) 2
    let T : H →L[ℂ] H := ContinuousLinearMap.id ℂ H
    let s : Set H := Metric.sphere 0 1
    (s ⊆ T '' Metric.closedBall 0 1) ∧
    (T '' Metric.closedBall 0 1 ⊆ closure (complexAbsConvexHull s)) ∧
    T.IsWeaklyCompact ∧
    IsWeaklyCompactSet s ∧
    IsWeaklyCompactSet (closure (complexAbsConvexHull s)) ∧
    ¬ IsCompactOperator T ∧
    ¬ TotallyBounded (complexAbsConvexHull s) ∧
    IsSeparable (T '' Metric.closedBall 0 1) := by
  dsimp only
  set H := lp (fun _ : ℕ ↦ ℂ) 2
  set T : H →L[ℂ] H := ContinuousLinearMap.id ℂ H
  set s : Set H := Metric.sphere (0 : H) 1
  let e (n : ℕ) : H := lp.single 2 n 1
  have he_norm (n : ℕ) : ‖e n‖ = 1 := by simp [e, lp.norm_single (p := 2) (by norm_num)]
  have hs_sub : s ⊆ T '' Metric.closedBall 0 1 := fun x hx ↦
    ⟨x, Metric.sphere_subset_closedBall hx, rfl⟩
  have hT_sub : T '' Metric.closedBall 0 1 ⊆ closure (complexAbsConvexHull s) := by
    rintro _ ⟨x, hx, rfl⟩
    refine subset_closure ?_
    by_cases hx0 : x = 0
    · rw [hx0, ContinuousLinearMap.coe_id', id_eq]
      exact zero_mem_complexAbsConvexHull ⟨e 0, by simp [s, he_norm]⟩
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      refine subset_convexHull ℝ _ (mem_balancedHull_iff.mpr ⟨(‖x‖ : ℂ), ?_, ((‖x‖ : ℂ)⁻¹) • x,
        ?_, ?_⟩)
      · simpa [Complex.norm_real, Real.norm_of_nonneg hnx.le] using mem_closedBall_zero_iff.mp hx
      · simp only [s, Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv,
          Complex.norm_real, Real.norm_of_nonneg hnx.le]
        exact inv_mul_cancel₀ hnx.ne'
      · dsimp only
        rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hnx.ne'), one_smul,
          ContinuousLinearMap.coe_id', id_eq]
  have hTw : T.IsWeaklyCompact :=
    isWeaklyCompact_id_iff.mpr (lp.surjective_inclusionInDoubleDual (𝕜 := ℂ) (ι := ℕ)
      (by norm_num : (1 : ℝ≥0∞) < 2) (by norm_num))
  have hsw : IsWeaklyCompactSet s :=
    (isWeaklyCompact_iff_isWeaklyCompactSet_of_hull hs_sub hT_sub).mp hTw
  have hnot_tb : ¬ TotallyBounded s := by
    intro htb
    obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.mp htb (1 / 2) (by norm_num)
    have hex (n : ℕ) : ∃ y ∈ t, e n ∈ Metric.ball y (1 / 2) := by
      simpa [Set.mem_iUnion₂] using ht_cov (by simp [s, he_norm] : e n ∈ s)
    choose φ hφt hφb using hex
    have : Finite t := ht_fin.to_subtype
    obtain ⟨m, n, hmn, hφeq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k ↦ (⟨φ k, hφt k⟩ : t))
    have hφ : φ m = φ n := congrArg Subtype.val hφeq
    have hdist : dist (e m) (e n) < 1 := by
      calc dist (e m) (e n) ≤ dist (e m) (φ m) + dist (φ m) (e n) := dist_triangle _ _ _
        _ = dist (e m) (φ m) + dist (e n) (φ n) := by rw [hφ, dist_comm (φ n)]
        _ < 1 / 2 + 1 / 2 := add_lt_add (Metric.mem_ball.mp (hφb m)) (Metric.mem_ball.mp (hφb n))
        _ = 1 := add_halves 1
    have h1 : (1 : ℝ) ≤ dist (e m) (e n) := by
      rw [dist_eq_norm]
      have hcoord : (e m - e n) m = 1 := by simp [H, e, lp.single_apply, hmn.symm]
      calc (1 : ℝ) = ‖(e m - e n) m‖ := by rw [hcoord, norm_one]
        _ ≤ ‖e m - e n‖ := lp.norm_apply_le_norm (by norm_num) _ m
    linarith
  have hnot_comp : ¬ IsCompactOperator T := fun hc ↦
    hnot_tb ((isCompactOperator_iff_totallyBounded_of_hull hs_sub hT_sub).mp hc)
  have hnot_hull_tb : ¬ TotallyBounded (complexAbsConvexHull s) := by
    rwa [totallyBounded_complexAbsConvexHull]
  have hsep_H : SeparableSpace H := lp.separableSpace (by norm_num)
  exact ⟨hs_sub, hT_sub, hTw, hsw, hsw.closure_complexAbsConvexHull, hnot_comp, hnot_hull_tb,
    IsSeparable.of_separableSpace _⟩

/-- Concrete compact rank-one witness on `lp (fun _ : ℕ ↦ ℂ) 2` illustrating the positive hull
transfer equivalences for compactness, weak compactness, and separability. -/
theorem rankOne_lp_two_hull_witness :
    let H := lp (fun _ : ℕ ↦ ℂ) 2
    let e₀ : H := lp.single 2 0 1
    let T : H →L[ℂ] H := (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 0).smulRight e₀
    let s : Set H := {e₀}
    (s ⊆ T '' Metric.closedBall 0 1) ∧
    (T '' Metric.closedBall 0 1 ⊆ closure (complexAbsConvexHull s)) ∧
    IsCompactOperator T ∧
    T.IsWeaklyCompact ∧
    IsWeaklyCompactSet (closure (complexAbsConvexHull s)) ∧
    IsSeparable (T '' Metric.closedBall 0 1) := by
  dsimp only
  let e₀ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 1
  let T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
    (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 0).smulRight e₀
  let s : Set (lp (fun _ : ℕ ↦ ℂ) 2) := {e₀}
  have hs_sub : s ⊆ T '' Metric.closedBall 0 1 := by
    rintro x rfl
    refine ⟨e₀, ?_, ?_⟩
    · simp only [e₀, Metric.mem_closedBall, dist_zero_right]
      rw [lp.norm_single (by norm_num), norm_one]
    · simp only [T, smulRight_apply, lp.evalCLM_apply, e₀, lp.single_apply_self, one_smul]
  have hT_sub : T '' Metric.closedBall 0 1 ⊆ closure (complexAbsConvexHull s) := by
    rintro _ ⟨x, hx, rfl⟩
    refine subset_closure (subset_convexHull ℝ _ (mem_balancedHull_iff.mpr ⟨x 0, ?_, e₀, rfl, ?_⟩))
    · exact (lp.norm_apply_le_norm (by norm_num) x 0).trans (mem_closedBall_zero_iff.mp hx)
    · simp only [T, smulRight_apply, lp.evalCLM_apply]
  have hcomp : IsCompactOperator T :=
    (isCompactOperator_iff_totallyBounded_of_hull hs_sub hT_sub).mpr
      (Set.finite_singleton e₀).totallyBounded
  have hTw : T.IsWeaklyCompact := hcomp.isWeaklyCompact
  have hsw : IsWeaklyCompactSet s :=
    (isWeaklyCompact_iff_isWeaklyCompactSet_of_hull hs_sub hT_sub).mp hTw
  exact ⟨hs_sub, hT_sub, hcomp, hTw, hsw.closure_complexAbsConvexHull,
    (isSeparable_image_closedBall_iff_of_hull hs_sub hT_sub).mpr
      (Set.finite_singleton e₀).isSeparable⟩

end Witnesses

end ContinuousLinearMap
