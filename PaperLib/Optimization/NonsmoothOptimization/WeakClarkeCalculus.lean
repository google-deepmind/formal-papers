module

public import PaperLib.Analysis.ODE.DifferentialInclusion
public import PaperLib.Optimization.NonsmoothOptimization.WeakConvexity

import PaperLib.Analysis.Convex.FenchelRockafellar
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Clarke Calculus, Marchaud/Lyapunov Theory, and Finite Maxima for Weakly Convex Functions

This module develops exact first-order Clarke calculus, set-valued dynamical properties, and
finite-maxima calculus for continuous weakly convex functions on real inner product and Hilbert
spaces:

1. **Exact Clarke sum rule for weakly convex functions**: `IsWeaklyConvex.finset_sum`,
   `clarkeGradSet_add_of_isWeaklyConvex`, and `clarkeGradSet_finset_sum_of_isWeaklyConvex`,
   establishing `clarkeGradSet (f₁ + f₂) x = clarkeGradSet f₁ x + clarkeGradSet f₂ x` (equality,
   not merely inclusion) via quadratic convexification and the Moreau--Rockafellar sum rule.
2. **Marchaud, conservative-field, and Lyapunov theory**:
   `IsWeaklyConvex.isLocallyBoundedSetValued_clarkeGradSet`,
   `IsWeaklyConvex.hasClosedGraphSetValued_clarkeGradSet`,
   `IsWeaklyConvex.isMarchaudMap_clarkeGradSet`,
   `IsWeaklyConvex.isConservativeField_clarkeGradSet`, and
   `IsWeaklyConvex.isDiffInclusionLyapunov_clarkeGradSet`.
3. **Finite maxima of smooth gradient-Lipschitz functions (Danskin--Clarke formula)**:
   `IsWeaklyConvex.finset_sup'`, `isWeaklyConvex_finset_sup'`, `clarkeDirDeriv_finset_sup'`, and
   `clarkeGradSet_finset_sup'`.
4. **Sharpness counterexample**: a concrete counterexample on `ℝ` (`|x| + (-|x|)`) showing that
   exact Clarke sum equality fails without weak convexity.

## Main declarations

- `NonsmoothOptimization.IsWeaklyConvex.finset_sum`,
  `NonsmoothOptimization.clarkeGradSet_add_of_isWeaklyConvex`,
  `NonsmoothOptimization.clarkeGradSet_finset_sum_of_isWeaklyConvex`: exact Clarke subdifferential
  sum rules for continuous weakly convex functions.
- `NonsmoothOptimization.IsWeaklyConvex.isLocallyBoundedSetValued_clarkeGradSet`,
  `NonsmoothOptimization.IsWeaklyConvex.hasClosedGraphSetValued_clarkeGradSet`,
  `NonsmoothOptimization.IsWeaklyConvex.isMarchaudMap_clarkeGradSet`: Marchaud map structure on
  arbitrary real Hilbert spaces.
- `NonsmoothOptimization.IsWeaklyConvex.isConservativeField_clarkeGradSet`,
  `NonsmoothOptimization.IsWeaklyConvex.isDiffInclusionLyapunov_clarkeGradSet`: Bolte--Pauwels
  path-differentiability and differential-inclusion Lyapunov descent relative to Clarke critical
  points.
- `NonsmoothOptimization.IsWeaklyConvex.finset_sup'`,
  `NonsmoothOptimization.isWeaklyConvex_finset_sup'`,
  `NonsmoothOptimization.clarkeDirDeriv_finset_sup'`,
  `NonsmoothOptimization.clarkeGradSet_finset_sup'`: weak convexity and exact Danskin--Clarke
  generalized gradient formula for finite maxima of $C^{1,1}$ functions.
- `NonsmoothOptimization.not_clarkeGradSet_add_eq_without_weaklyConvex`: sharpness counterexample
  showing exact Clarke sum equality fails without weak convexity.

## References

* Vyacheslav Kungurtsev, *Distributed Stochastic Nonsmooth Nonconvex Optimization*,
  arXiv:1911.00844 (2019) (source licensed under CC0 1.0).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace Gradient Pointwise

namespace NonsmoothOptimization

/-! ### Exact Clarke Subdifferential Sum Rule for Weakly Convex Functions -/

section WeaklyConvexSumRule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A finite sum of weakly convex functions is weakly convex with modulus equal to the sum of the
individual moduli. -/
theorem IsWeaklyConvex.finset_sum {ι : Type*} (s : Finset ι) {ρ : ι → ℝ} {f : ι → E → ℝ}
    (hf : ∀ i ∈ s, IsWeaklyConvex (ρ i) (f i)) :
    IsWeaklyConvex (∑ i ∈ s, ρ i) (fun y ↦ ∑ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine isWeaklyConvex_iff.2 ?_
    simpa using convexOn_const (0 : ℝ) (convex_univ : Convex ℝ (Set.univ : Set E))
  | insert a t hat ih =>
    rw [Finset.sum_insert hat]
    have hsum : (fun y ↦ ∑ i ∈ insert a t, f i y) = f a + (fun y ↦ ∑ i ∈ t, f i y) :=
      funext fun y ↦ Finset.sum_insert hat
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

variable [CompleteSpace E]

omit [CompleteSpace E] in
private lemma convex_epigraph_coe_of_convexOn {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    Convex ℝ {p : E × ℝ | (f p.1 : EReal) ≤ p.2} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul, EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
  have hc := hf.2 (mem_univ p₁.1) (mem_univ p₂.1) ha hb hab
  simp only [smul_eq_mul] at hc
  nlinarith [mul_le_mul_of_nonneg_left hp₁ ha, mul_le_mul_of_nonneg_left hp₂ hb]

/-- **Exact Clarke subdifferential sum rule for continuous weakly convex functions**: for
`IsWeaklyConvex ρ₁ f₁` and `IsWeaklyConvex ρ₂ f₂` with `Continuous f₁`, `Continuous f₂`, equality
`clarkeGradSet (f₁ + f₂) x = clarkeGradSet f₁ x + clarkeGradSet f₂ x` holds on any real Hilbert
space `E`. -/
theorem clarkeGradSet_add_of_isWeaklyConvex {ρ₁ ρ₂ : ℝ} {f₁ f₂ : E → ℝ}
    (hf₁ : IsWeaklyConvex ρ₁ f₁) (hf₂ : IsWeaklyConvex ρ₂ f₂)
    (hc₁ : Continuous f₁) (hc₂ : Continuous f₂) (x : E) :
    clarkeGradSet (f₁ + f₂) x = clarkeGradSet f₁ x + clarkeGradSet f₂ x := by
  let h₁ : E → ℝ := fun y ↦ f₁ y + (ρ₁ / 2) * ‖y‖ ^ 2
  let h₂ : E → ℝ := fun y ↦ f₂ y + (ρ₂ / 2) * ‖y‖ ^ 2
  have hh₁_conv : ConvexOn ℝ Set.univ h₁ := isWeaklyConvex_iff.1 hf₁
  have hh₂_conv : ConvexOn ℝ Set.univ h₂ := isWeaklyConvex_iff.1 hf₂
  have hh₁_cont : Continuous h₁ := hc₁.add (continuous_const.mul (continuous_norm.pow 2))
  have hh₂_cont : Continuous h₂ := hc₂.add (continuous_const.mul (continuous_norm.pow 2))
  have hqual : ∃ x₀ : E, (h₁ x₀ : EReal) ≠ ⊤ ∧ (h₂ x₀ : EReal) ≠ ⊤ ∧
      ∃ M : ℝ, ∀ᶠ w in 𝓝 x₀, (h₂ w : EReal) ≤ M :=
    ⟨x, EReal.coe_ne_top _, EReal.coe_ne_top _, h₂ x + 1,
      (hh₂_cont.continuousAt.eventually (isOpen_Iio.mem_nhds (lt_add_one (h₂ x)))).mono
        fun _ hw ↦ EReal.coe_le_coe_iff.2 hw.le⟩
  have hmr := TauCeti.subdifferential_innerₗ_add_eq
    (convex_epigraph_coe_of_convexOn hh₁_conv) (convex_epigraph_coe_of_convexOn hh₂_conv)
    (fun _ ↦ EReal.coe_ne_bot _) (fun _ ↦ EReal.coe_ne_bot _) hqual x
  have hsum_real : (fun y ↦ (f₁ + f₂) y + ((ρ₁ + ρ₂) / 2) * ‖y‖ ^ 2) = h₁ + h₂ := by
    ext y; simp only [Pi.add_apply, h₁, h₂]; ring
  have hsum_ereal : (fun z ↦ (h₁ z : EReal)) + (fun z ↦ (h₂ z : EReal)) =
      fun z ↦ (((h₁ + h₂) z : ℝ) : EReal) :=
    funext fun z ↦ (EReal.coe_add (h₁ z) (h₂ z)).symm
  rw [hsum_ereal, ← clarkeGradSet_eq_subdifferential_of_convexOn (hh₁_conv.add hh₂_conv)
      (hh₁_cont.add hh₂_cont).continuousAt,
    ← clarkeGradSet_eq_subdifferential_of_convexOn hh₁_conv hh₁_cont.continuousAt,
    ← clarkeGradSet_eq_subdifferential_of_convexOn hh₂_conv hh₂_cont.continuousAt] at hmr
  have h12_lip : VariationalAnalysis.IsLocallyLipschitzAt (f₁ + f₂) x :=
    IsWeaklyConvex.isLocallyLipschitzAt (hf₁.add hf₂) (hc₁.add hc₂) x
  have h1_lip : VariationalAnalysis.IsLocallyLipschitzAt f₁ x := hf₁.isLocallyLipschitzAt hc₁ x
  have h2_lip : VariationalAnalysis.IsLocallyLipschitzAt f₂ x := hf₂.isLocallyLipschitzAt hc₂ x
  ext v
  rw [clarkeGradSet_add_half_norm_sq (ρ₁ + ρ₂) h12_lip, hsum_real, hmr, Set.mem_add, Set.mem_add]
  constructor
  · rintro ⟨w₁, hw₁, w₂, hw₂, hsum⟩
    refine ⟨w₁ - ρ₁ • x, (clarkeGradSet_add_half_norm_sq ρ₁ h1_lip).2 (by simpa [h₁] using hw₁),
      w₂ - ρ₂ • x, (clarkeGradSet_add_half_norm_sq ρ₂ h2_lip).2 (by simpa [h₂] using hw₂), ?_⟩
    rw [show (w₁ - ρ₁ • x) + (w₂ - ρ₂ • x) = (w₁ + w₂) - (ρ₁ + ρ₂) • x by module, hsum]
    module
  · rintro ⟨v₁, hv₁, v₂, hv₂, rfl⟩
    refine ⟨v₁ + ρ₁ • x, (clarkeGradSet_add_half_norm_sq ρ₁ h1_lip).1 hv₁,
      v₂ + ρ₂ • x, (clarkeGradSet_add_half_norm_sq ρ₂ h2_lip).1 hv₂, ?_⟩
    module

/-- **Finite-sum Clarke subdifferential rule** for continuous weakly convex functions on any real
Hilbert space `E`. -/
theorem clarkeGradSet_finset_sum_of_isWeaklyConvex {ι : Type*} (s : Finset ι) {ρ : ι → ℝ}
    {f : ι → E → ℝ} (hf : ∀ i ∈ s, IsWeaklyConvex (ρ i) (f i))
    (hcont : ∀ i ∈ s, Continuous (f i)) (x : E) :
    clarkeGradSet (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, clarkeGradSet (f i) x := by
  suffices h : Continuous (fun y ↦ ∑ i ∈ s, f i y) ∧
      clarkeGradSet (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, clarkeGradSet (f i) x from h.2
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simpa using continuous_const, ?_⟩
    simp only [Finset.sum_empty]
    have h0 : HasStrictFDerivAt (fun _ : E ↦ (0 : ℝ)) (InnerProductSpace.toDual ℝ E 0) x := by
      simpa only [map_zero] using hasStrictFDerivAt_const (0 : ℝ) x
    change clarkeGradSet (fun _ : E ↦ (0 : ℝ)) x = {(0 : E)}
    exact h0.clarkeGradSet_eq_singleton
  | insert a t hat ih =>
    have hfa : IsWeaklyConvex (ρ a) (f a) := hf a (Finset.mem_insert_self a t)
    have hft : ∀ i ∈ t, IsWeaklyConvex (ρ i) (f i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hca : Continuous (f a) := hcont a (Finset.mem_insert_self a t)
    have hct : ∀ i ∈ t, Continuous (f i) := fun i hi ↦ hcont i (Finset.mem_insert_of_mem hi)
    obtain ⟨hct_sum, hclarke_t⟩ := ih hft hct
    have hfun : (fun y ↦ ∑ i ∈ insert a t, f i y) = f a + (fun y ↦ ∑ i ∈ t, f i y) :=
      funext fun y ↦ Finset.sum_insert hat
    rw [hfun]
    refine ⟨hca.add hct_sum, ?_⟩
    rw [clarkeGradSet_add_of_isWeaklyConvex hfa (IsWeaklyConvex.finset_sum t hft) hca
      hct_sum, hclarke_t, Finset.sum_insert hat]

end WeaklyConvexSumRule

/-! ### Marchaud Map, Conservative Field, and Lyapunov Properties -/

section MarchaudAndLyapunov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The Clarke subdifferential `clarkeGradSet f` of a continuous weakly convex function is locally
bounded on any real Hilbert space `E` (without requiring finite dimensionality). -/
theorem IsWeaklyConvex.isLocallyBoundedSetValued_clarkeGradSet {ρ : ℝ} {f : E → ℝ}
    (hf : IsWeaklyConvex ρ f) (hcont : Continuous f) :
    ODE.IsLocallyBoundedSetValued (clarkeGradSet f) := by
  intro x
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.1 (hcont.continuousAt (x := x)) 1 zero_lt_one
  set r : ℝ := δ / 2
  have hr_pos : 0 < r := half_pos hδ_pos
  refine ⟨Metric.ball x r, Metric.ball_mem_nhds x hr_pos, 2 / r + max 0 (ρ / 2) * r, ?_⟩
  intro y hy v hv
  by_cases hv0 : v = 0
  · rw [hv0, norm_zero]
    exact add_nonneg (div_nonneg zero_le_two hr_pos.le) (mul_nonneg (le_max_left _ _) hr_pos.le)
  have hvn_pos : 0 < ‖v‖ := norm_pos_iff.2 hv0
  set z : E := y + (r / ‖v‖) • v
  have hyδ : dist y x < δ := (Metric.mem_ball.1 hy).trans (half_lt_self hδ_pos)
  have hzy : dist z y = r := by
    rw [dist_eq_norm, show z - y = (r / ‖v‖) • v by simp [z], norm_smul,
      Real.norm_of_nonneg (div_nonneg hr_pos.le hvn_pos.le), div_mul_cancel₀ _ hvn_pos.ne']
  have hzδ : dist z x < δ := by
    calc dist z x ≤ dist z y + dist y x := dist_triangle z y x
      _ < r + r := add_lt_add_of_le_of_lt hzy.le (Metric.mem_ball.1 hy)
      _ = δ := add_halves δ
  have hfy : |f y - f x| < 1 := by simpa [Real.dist_eq] using hδ hyδ
  have hfz : |f z - f x| < 1 := by simpa [Real.dist_eq] using hδ hzδ
  have hsub := hf.subgradient_le hcont hv z
  rw [show z - y = (r / ‖v‖) • v by simp [z], real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_smul, Real.norm_of_nonneg (div_nonneg hr_pos.le hvn_pos.le),
    div_mul_cancel₀ _ hvn_pos.ne'] at hsub
  have hinner : (r / ‖v‖) * ‖v‖ ^ 2 = r * ‖v‖ := by field_simp [hvn_pos.ne']
  have hquad : (ρ / 2) * r ^ 2 ≤ max 0 (ρ / 2) * r ^ 2 :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg r)
  have hmul : r * ‖v‖ ≤ 2 + max 0 (ρ / 2) * r ^ 2 := by
    linarith [(abs_lt.1 hfy).1, (abs_lt.1 hfz).2]
  have hdiv := div_le_div_of_nonneg_right hmul hr_pos.le
  rw [mul_div_cancel_left₀ _ hr_pos.ne'] at hdiv
  refine hdiv.trans_eq ?_
  field_simp [hr_pos.ne']

/-- The Clarke subdifferential `clarkeGradSet f` of a continuous weakly convex function has a
norm-closed graph in `E × E`. -/
theorem IsWeaklyConvex.hasClosedGraphSetValued_clarkeGradSet {ρ : ℝ} {f : E → ℝ}
    (hf : IsWeaklyConvex ρ f) (hcont : Continuous f) :
    ODE.HasClosedGraphSetValued (clarkeGradSet f) := by
  refine IsSeqClosed.isClosed fun xs p hmem hlim ↦ ?_
  have hx_lim : Tendsto (fun n ↦ (xs n).1) atTop (𝓝 p.1) :=
    continuous_fst.continuousAt.tendsto.comp hlim
  have hv_lim : Tendsto (fun n ↦ (xs n).2) atTop (𝓝 p.2) :=
    continuous_snd.continuousAt.tendsto.comp hlim
  rw [mem_ofPred_eq, clarkeGradSet_eq_strongSubdifferential_of_isWeaklyConvex hf hcont p.1,
    TauCeti.mem_strongSubdifferential_iff]
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun y ↦ ?_⟩
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  have hle : ∀ n : ℕ, f (xs n).1 + ⟪(xs n).2, y - (xs n).1⟫ - (ρ / 2) * ‖y - (xs n).1‖ ^ 2 ≤
      f y := fun n ↦ hf.subgradient_le hcont (hmem n) y
  have hlim_lhs : Tendsto
      (fun n ↦ f (xs n).1 + ⟪(xs n).2, y - (xs n).1⟫ - (ρ / 2) * ‖y - (xs n).1‖ ^ 2)
      atTop (𝓝 (f p.1 + ⟪p.2, y - p.1⟫ - (ρ / 2) * ‖y - p.1‖ ^ 2)) :=
    ((hcont.continuousAt.tendsto.comp hx_lim).add
      (hv_lim.inner (tendsto_const_nhds.sub hx_lim))).sub
      ((((tendsto_const_nhds.sub hx_lim).norm).pow 2).const_mul (ρ / 2))
  have hlim_ineq := le_of_tendsto hlim_lhs (Eventually.of_forall hle)
  linarith

/-- For a continuous weakly convex function `f` on a real Hilbert space `E`, `clarkeGradSet f`
is a Marchaud set-valued map. -/
theorem IsWeaklyConvex.isMarchaudMap_clarkeGradSet {ρ : ℝ} {f : E → ℝ}
    (hf : IsWeaklyConvex ρ f) (hcont : Continuous f) :
    ODE.IsMarchaudMap (clarkeGradSet f) :=
  ⟨fun x ↦ nonempty_clarkeGradSet_of_isLocallyLipschitzAt (hf.isLocallyLipschitzAt hcont x),
    convex_clarkeGradSet f, hf.hasClosedGraphSetValued_clarkeGradSet hcont,
    hf.isLocallyBoundedSetValued_clarkeGradSet hcont⟩

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma exists_ball_lipschitzOnWith_of_isLocallyLipschitzAt {f : E → ℝ} {x : E}
    (hf : VariationalAnalysis.IsLocallyLipschitzAt f x) :
    ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L f (Metric.ball x r) := by
  obtain ⟨K, hK⟩ := hf
  have hcoe : VariationalAnalysis.IsLocallyLipschitzWithAt ((Real.toNNReal K : ℝ≥0) : ℝ) f x := by
    rwa [Real.coe_toNNReal K hK.nonneg]
  obtain ⟨U, hU, hlip⟩ :=
    VariationalAnalysis.isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.1 hcoe
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 hU
  exact ⟨r, hr, Real.toNNReal K, hlip.mono hsub⟩

private lemma hasStrictFDerivAt_half_norm_sq' (c : ℝ) (x : E) :
    HasStrictFDerivAt (fun w : E ↦ (c / 2) * ‖w‖ ^ 2) (InnerProductSpace.toDual ℝ E (c • x)) x := by
  convert (hasStrictFDerivAt_norm_sq x).const_mul (c / 2) using 1
  ext u
  simp only [InnerProductSpace.toDual_apply_apply, FunLike.coe_smul, Pi.smul_apply,
    innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
  ring

/-- For a continuous weakly convex function `f` on a real Hilbert space `E`, `clarkeGradSet f`
is a Bolte--Pauwels conservative set-valued field for `f`. -/
theorem IsWeaklyConvex.isConservativeField_clarkeGradSet {ρ : ℝ} {f : E → ℝ}
    (hf : IsWeaklyConvex ρ f) (hcont : Continuous f) :
    ODE.IsConservativeField f (clarkeGradSet f) := by
  let h : E → ℝ := fun y ↦ f y + (ρ / 2) * ‖y‖ ^ 2
  let q : E → ℝ := fun y ↦ ((-ρ) / 2) * ‖y‖ ^ 2
  have hh_conv : ConvexOn ℝ Set.univ h := isWeaklyConvex_iff.1 hf
  have hh_cont : Continuous h := hcont.add (continuous_const.mul (continuous_norm.pow 2))
  have hh_loc : ∀ x : E, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L h (Metric.ball x r) := fun x ↦
    exists_ball_lipschitzOnWith_of_isLocallyLipschitzAt
      (VariationalAnalysis.isLocallyLipschitzAt_of_convexOn_of_continuousAt
        hh_conv hh_cont.continuousAt)
  have hh_cons := ODE.isConservativeField_subdifferential_of_convex hh_loc
  have hq_grad : ∀ y : E, HasGradientAt q ((-ρ) • y) y := fun y ↦ by
    simpa using (hasStrictFDerivAt_half_norm_sq' (-ρ) y).hasFDerivAt.hasGradientAt
  have hq_cons := ODE.isConservativeField_of_hasGradientAt hq_grad
    (continuous_const.smul continuous_id)
  have hsum_cons := hh_cons.add hq_cons
  have hf_eq : (fun x ↦ h x + q x) = f := by ext y; simp only [h, q]; ring
  rw [hf_eq] at hsum_cons
  refine hsum_cons.mono fun x v hv ↦ ?_
  have hv_shift := (clarkeGradSet_add_half_norm_sq ρ (hf.isLocallyLipschitzAt hcont x)).1 hv
  rw [clarkeGradSet_eq_subdifferential_of_convexOn hh_conv hh_cont.continuousAt] at hv_shift
  exact Set.mem_add.2 ⟨v + ρ • x, hv_shift, (-ρ) • x, Set.mem_singleton _, by module⟩

/-- **Lyapunov theorem for weakly convex differential inclusions**: on a proper real Hilbert
space `E`, for any continuous `ρ`-weakly convex function `f`, `f` is a global Lyapunov function
for the differential inclusion `γ'(t) ∈ -clarkeGradSet f (γ t)` relative to the closed Clarke
stationary set `{x | 0 ∈ clarkeGradSet f x}`. -/
theorem IsWeaklyConvex.isDiffInclusionLyapunov_clarkeGradSet [ProperSpace E] {ρ : ℝ} {f : E → ℝ}
    (hf : IsWeaklyConvex ρ f) (hcont : Continuous f) :
    ODE.IsDiffInclusionLyapunov (clarkeGradSet f) {x | (0 : E) ∈ clarkeGradSet f x} f := by
  refine ⟨(hf.hasClosedGraphSetValued_clarkeGradSet hcont).isClosed_zeroSet, hcont, ?_, ?_⟩
  · intro T hT γ hγ h0
    obtain ⟨v, hv_int, hrep, hae⟩ := hγ
    have hγ_cont : ContinuousOn γ (Set.Icc 0 T) :=
      ODE.IsAbsolutelyContinuousOn.continuousOn hT.le ⟨v, hv_int, hrep⟩
    obtain ⟨M, _, hM⟩ :=
      (hf.isLocallyBoundedSetValued_clarkeGradSet hcont).exists_bound_on_isCompact
        (isCompact_Icc.image_of_continuousOn hγ_cont)
    have hM_ae : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), ‖v t‖ ≤ M := by
      filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with t ht htmem
      rw [← norm_neg]
      exact hM (γ t) (Set.mem_image_of_mem γ htmem) (-v t) ht
    obtain ⟨h_int_in, h_eq⟩ := (hf.isConservativeField_clarkeGradSet hcont).integral_eq_sub hT
      ⟨M, hM_ae⟩ hv_int hrep hae
    have h_int_norm : IntervalIntegrable (fun t ↦ ‖v t‖ ^ 2) volume 0 T := by
      have heq : (fun t ↦ ‖v t‖ ^ 2) = fun t ↦ -⟪-v t, v t⟫ := by
        ext t; rw [inner_neg_left, real_inner_self_eq_norm_sq, neg_neg]
      exact heq ▸ h_int_in.neg
    have hfT : f (γ T) = f (γ 0) - ∫ s in (0 : ℝ)..T, ‖v s‖ ^ 2 := by
      have hT_eq := h_eq T ⟨hT.le, le_rfl⟩
      have heq : ∫ s in (0 : ℝ)..T, ⟪-v s, v s⟫ = - ∫ s in (0 : ℝ)..T, ‖v s‖ ^ 2 := by
        rw [← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun s _ ↦ by
          rw [inner_neg_left, real_inner_self_eq_norm_sq]
      linarith
    have hnot_mem : (0 : E) ∉ clarkeGradSet f (γ 0) := h0
    obtain ⟨r, hr_pos, hr_ball⟩ :=
      Metric.isOpen_iff.1 (isClosed_clarkeGradSet f (γ 0)).isOpen_compl 0 hnot_mem
    obtain ⟨δ, hδ_pos, hthick⟩ :=
      (hf.isMarchaudMap_clarkeGradSet hcont).exists_delta_subset_thickening (γ 0) (half_pos hr_pos)
    obtain ⟨η, hη_pos, hη⟩ :=
      Metric.continuousWithinAt_iff.1 (hγ_cont 0 ⟨le_rfl, hT.le⟩) δ hδ_pos
    set ε : ℝ := min T (η / 2)
    have hε_pos : 0 < ε := lt_min hT (half_pos hη_pos)
    have hε_le_T : ε ≤ T := min_le_left _ _
    have hsub_ε : Set.Icc (0 : ℝ) ε ⊆ Set.Icc (0 : ℝ) T := Set.Icc_subset_Icc_right hε_le_T
    have hae_ε : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 ε)), -v t ∈ clarkeGradSet f (γ t) :=
      ae_restrict_of_ae_restrict_of_subset hsub_ε hae
    have hbd_ε : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 ε)), (r / 2) ^ 2 ≤ ‖v t‖ ^ 2 := by
      filter_upwards [hae_ε, ae_restrict_mem measurableSet_Icc] with t ht htmem
      have htη : dist t 0 < η := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg htmem.1]
        exact htmem.2.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hη_pos))
      have hy_dist : dist (γ t) (γ 0) < δ := hη (hsub_ε htmem) htη
      obtain ⟨u, hu, hwu⟩ := Metric.mem_thickening_iff.1 (hthick (γ t) hy_dist ht)
      have hu_ge : r ≤ ‖u‖ := by
        by_contra hlt; push Not at hlt
        exact hr_ball (by simpa [Metric.mem_ball, dist_zero_right] using hlt) hu
      have hw_gt : r / 2 < ‖v t‖ := by
        have htri : dist u 0 ≤ dist (-v t) u + dist (-v t) 0 := by
          rw [dist_comm (-v t) u]; exact dist_triangle u (-v t) 0
        rw [dist_zero_right, dist_zero_right, norm_neg] at htri
        linarith
      exact pow_le_pow_left₀ (by positivity) hw_gt.le 2
    have hsub_0ε : Set.uIcc 0 ε ⊆ Set.uIcc 0 T := by
      rw [Set.uIcc_of_le hε_pos.le, Set.uIcc_of_le hT.le]; exact hsub_ε
    have hsub_εT : Set.uIcc ε T ⊆ Set.uIcc 0 T := by
      rw [Set.uIcc_of_le hε_le_T, Set.uIcc_of_le hT.le]
      exact Set.Icc_subset_Icc_left hε_pos.le
    have h_split : ∫ s in (0 : ℝ)..T, ‖v s‖ ^ 2 =
        (∫ s in (0 : ℝ)..ε, ‖v s‖ ^ 2) + ∫ s in ε..T, ‖v s‖ ^ 2 :=
      (intervalIntegral.integral_add_adjacent_intervals
        (h_int_norm.mono_set hsub_0ε) (h_int_norm.mono_set hsub_εT)).symm
    have h_first : ε * (r / 2) ^ 2 ≤ ∫ s in (0 : ℝ)..ε, ‖v s‖ ^ 2 := by
      have hconst := intervalIntegral.integral_mono_ae_restrict hε_pos.le
        intervalIntegrable_const (h_int_norm.mono_set hsub_0ε) hbd_ε
      simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using hconst
    have h_second : 0 ≤ ∫ s in ε..T, ‖v s‖ ^ 2 :=
      intervalIntegral.integral_nonneg hε_le_T fun _ _ ↦ sq_nonneg _
    have h_pos_int : 0 < ∫ s in (0 : ℝ)..T, ‖v s‖ ^ 2 := by
      nlinarith [mul_pos hε_pos (sq_pos_of_pos (half_pos hr_pos))]
    linarith
  · intro T hT γ hγ _
    obtain ⟨v, hv_int, hrep, hae⟩ := hγ
    have hγ_cont : ContinuousOn γ (Set.Icc 0 T) :=
      ODE.IsAbsolutelyContinuousOn.continuousOn hT.le ⟨v, hv_int, hrep⟩
    obtain ⟨M, _, hM⟩ :=
      (hf.isLocallyBoundedSetValued_clarkeGradSet hcont).exists_bound_on_isCompact
        (isCompact_Icc.image_of_continuousOn hγ_cont)
    have hM_ae : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), ‖v t‖ ≤ M := by
      filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with t ht htmem
      rw [← norm_neg]
      exact hM (γ t) (Set.mem_image_of_mem γ htmem) (-v t) ht
    obtain ⟨_, h_eq⟩ := (hf.isConservativeField_clarkeGradSet hcont).integral_eq_sub hT
      ⟨M, hM_ae⟩ hv_int hrep hae
    have hT_eq := h_eq T ⟨hT.le, le_rfl⟩
    have hnonneg : 0 ≤ ∫ s in (0 : ℝ)..T, ‖v s‖ ^ 2 :=
      intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _
    have heq : ∫ s in (0 : ℝ)..T, ⟪-v s, v s⟫ = - ∫ s in (0 : ℝ)..T, ‖v s‖ ^ 2 := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun s _ ↦ by
        rw [inner_neg_left, real_inner_self_eq_norm_sq]
    linarith

end MarchaudAndLyapunov

/-! ### Finite Maxima of Smooth Gradient-Lipschitz Functions and Danskin--Clarke Theorem -/

section FinsetSupDanskin

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pointwise finite nonempty maximum of `ρ`-weakly convex functions is `ρ`-weakly convex. -/
theorem IsWeaklyConvex.finset_sup' {ι : Type*} {ρ : ℝ} (s : Finset ι) (hs : s.Nonempty)
    {f : ι → E → ℝ} (hf : ∀ j ∈ s, IsWeaklyConvex ρ (f j)) :
    IsWeaklyConvex ρ (fun y ↦ s.sup' hs (fun j ↦ f j y)) := by
  rw [isWeaklyConvex_iff_secant]
  intro x y a b ha hb hab
  refine Finset.sup'_le hs _ fun j hj ↦ ?_
  have hsec := (isWeaklyConvex_iff_secant.1 (hf j hj)) x y ha hb hab
  have hx : f j x ≤ s.sup' hs (fun k ↦ f k x) := Finset.le_sup' (fun k ↦ f k x) hj
  have hy : f j y ≤ s.sup' hs (fun k ↦ f k y) := Finset.le_sup' (fun k ↦ f k y) hj
  nlinarith

variable [CompleteSpace E]

/-- A finite nonempty maximum of Fréchet differentiable functions with `L`-Lipschitz gradients
is `L`-weakly convex. -/
theorem isWeaklyConvex_finset_sup' {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {f : ι → E → ℝ} {g : ι → E → E} {L : ℝ}
    (hgrad : ∀ j ∈ s, ∀ x, HasGradientAt (f j) (g j x) x)
    (hlip : ∀ j ∈ s, ∀ x y, ‖g j x - g j y‖ ≤ L * ‖x - y‖) :
    IsWeaklyConvex L (fun y ↦ s.sup' hs (fun j ↦ f j y)) :=
  IsWeaklyConvex.finset_sup' s hs fun j hj ↦
    isWeaklyConvex_of_lipschitz_grad (hgrad j hj) (hlip j hj)

/-- **Clarke directional derivative of a finite maximum of $C^{1,1}$ functions**:
`clarkeDirDeriv (fun y ↦ s.sup' hs (fun j ↦ f j y)) x d` equals the supremum of `⟪g j x, d⟫`
over active indices `j ∈ s` attaining `f j x = s.sup' hs (fun k ↦ f k x)`. -/
theorem clarkeDirDeriv_finset_sup' {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {f : ι → E → ℝ} {g : ι → E → E} {L : ℝ}
    (hgrad : ∀ j ∈ s, ∀ x, HasGradientAt (f j) (g j x) x)
    (hlip : ∀ j ∈ s, ∀ x y, ‖g j x - g j y‖ ≤ L * ‖x - y‖) (x d : E) :
    VariationalAnalysis.clarkeDirDeriv (fun y ↦ s.sup' hs (fun j ↦ f j y)) x d =
      ((sSup ((fun j ↦ ⟪g j x, d⟫) ''
        {j ∈ s | f j x = s.sup' hs (fun k ↦ f k x)}) : ℝ) : EReal) := by
  classical
  let F : E → ℝ := fun y ↦ s.sup' hs (fun j ↦ f j y)
  have hf_cont : ∀ j ∈ s, Continuous (f j) := fun j hj ↦
    continuous_iff_continuousAt.2 fun y ↦ (hgrad j hj y).hasFDerivAt.continuousAt
  have hF_cont : Continuous F := Continuous.finset_sup'_apply hs hf_cont
  have hF_wc : IsWeaklyConvex L F := isWeaklyConvex_finset_sup' s hs hgrad hlip
  obtain ⟨KF, hKF⟩ := hF_wc.isLocallyLipschitzAt hF_cont x
  let A : Finset ι := s.filter (fun j ↦ f j x = F x)
  have hA_ne : A.Nonempty := by
    obtain ⟨j₀, hj₀, hj₀_eq⟩ := s.exists_mem_eq_sup' hs (fun j ↦ f j x)
    exact ⟨j₀, Finset.mem_filter.2 ⟨hj₀, hj₀_eq.symm⟩⟩
  let M : ℝ := A.sup' hA_ne (fun j ↦ ⟪g j x, d⟫)
  have himg_eq : (fun j ↦ ⟪g j x, d⟫) '' {j ∈ s | f j x = F x} =
      (fun j ↦ ⟪g j x, d⟫) '' (A : Set ι) := by
    ext r; simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, A]
  have hM_eq : sSup ((fun j ↦ ⟪g j x, d⟫) '' {j ∈ s | f j x = F x}) = M := by
    rw [himg_eq]
    refine le_antisymm (csSup_le ((Finset.Nonempty.to_set hA_ne).image _) ?_) ?_
    · rintro _ ⟨j, hjA, rfl⟩; exact Finset.le_sup' (fun k ↦ ⟪g k x, d⟫) hjA
    · obtain ⟨j₀, hj₀A, hj₀_eq⟩ := A.exists_mem_eq_sup' hA_ne (fun j ↦ ⟪g j x, d⟫)
      dsimp only [M]
      rw [hj₀_eq]
      exact le_csSup ((A.finite_toSet.image _).bddAbove) ⟨j₀, hj₀A, rfl⟩
  rw [hM_eq]
  have hlower : (M : EReal) ≤ VariationalAnalysis.clarkeDirDeriv F x d := by
    rw [← hKF.coe_toReal_clarkeDirDeriv d, EReal.coe_le_coe_iff]
    refine Finset.sup'_le hA_ne _ fun j hjA ↦ ?_
    have hj_s : j ∈ s := (Finset.mem_filter.1 hjA).1
    have hj_eq : f j x = F x := (Finset.mem_filter.1 hjA).2
    have hline : HasDerivAt (fun t : ℝ ↦ f j (x + t • d)) ⟪g j x, d⟫ 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ x + t • d) d 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x
      have hgrad0 : HasFDerivAt (f j) (InnerProductSpace.toDual ℝ E (g j x)) (x + (0 : ℝ) • d) := by
        simpa using (hgrad j hj_s x).hasFDerivAt
      have h2 := hgrad0.comp_hasDerivAt 0 h1
      rw [InnerProductSpace.toDual_apply_apply] at h2
      exact h2
    have hslope := hasDerivAt_iff_tendsto_slope.1 hline
    have hlim_pos : Tendsto (fun t : ℝ ↦ (f j (x + t • d) - f j x) / t)
        (𝓝[>] (0 : ℝ)) (𝓝 ⟪g j x, d⟫) := by
      have h0 : Tendsto (fun t : ℝ ↦ t) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) :=
        tendsto_id.mono_left (nhdsWithin_mono 0 fun t (ht : 0 < t) ↦ ne_of_gt ht)
      exact (hslope.comp h0).congr fun t ↦ by
        simp [slope, vsub_eq_sub, div_eq_inv_mul]
    have hslice : Filter.limsup
        (fun t : ℝ ↦ (((F (x + t • d) - F x) / t : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) ≤
        VariationalAnalysis.clarkeDirDeriv F x d := by
      rw [VariationalAnalysis.clarkeDirDeriv_def, Filter.limsup_eq, Filter.limsup_eq]
      refine sInf_le_sInf fun b hb ↦ ?_
      have hcomp : Tendsto (fun t : ℝ ↦ (x, t)) (𝓝[>] (0 : ℝ)) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) :=
        tendsto_const_nhds.prodMk tendsto_id
      exact hcomp.eventually hb
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have h_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        (((⟪g j x, d⟫ - ε : ℝ) : EReal)) ≤
          (((F (x + t • d) - F x) / t : ℝ) : EReal) := by
      filter_upwards [hlim_pos.eventually (lt_mem_nhds (sub_lt_self ⟪g j x, d⟫ hε)),
        self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht ht_pos
      rw [EReal.coe_le_coe_iff]
      have hle_t : (f j (x + t • d) - f j x) / t ≤ (F (x + t • d) - F x) / t :=
        div_le_div_of_nonneg_right
          (sub_le_sub (Finset.le_sup' (fun k ↦ f k (x + t • d)) hj_s) hj_eq.symm.le) ht_pos.le
      linarith
    have h_lim_le : (((⟪g j x, d⟫ - ε : ℝ) : EReal)) ≤
        Filter.limsup (fun t : ℝ ↦ (((F (x + t • d) - F x) / t : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) := by
      refine le_of_eq_of_le (Filter.limsup_const (f := 𝓝[>] (0 : ℝ)) _).symm ?_
      rw [Filter.limsup_eq, Filter.limsup_eq]
      exact sInf_le_sInf fun b hb ↦ (h_ev.and hb).mono fun _ ⟨h1, h2⟩ ↦ h1.trans h2
    have hfinal := (h_lim_le.trans hslice).trans_eq (hKF.coe_toReal_clarkeDirDeriv d).symm
    rw [EReal.coe_le_coe_iff] at hfinal
    linarith
  have hupper : VariationalAnalysis.clarkeDirDeriv F x d ≤ (M : EReal) := by
    rw [← hKF.coe_toReal_clarkeDirDeriv d, EReal.coe_le_coe_iff]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [← EReal.coe_le_coe_iff, hKF.coe_toReal_clarkeDirDeriv d]
    let I : Finset ι := s.filter (fun j ↦ f j x ≠ F x)
    have hI_open : ∀ j ∈ I, ∀ᶠ z in 𝓝 x, f j z < F z := fun j hjI ↦ by
      have hj_s : j ∈ s := (Finset.mem_filter.1 hjI).1
      have hj_ne : f j x ≠ F x := (Finset.mem_filter.1 hjI).2
      have hj_lt : f j x < F x := lt_of_le_of_ne (Finset.le_sup' (fun k ↦ f k x) hj_s) hj_ne
      exact (isOpen_lt (hf_cont j hj_s) hF_cont).mem_nhds hj_lt
    have hI_nhds : ∀ᶠ z in 𝓝 x, ∀ j ∈ I, f j z < F z := by
      simpa using (Filter.eventually_all_finset I).2 hI_open
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.1 hI_nhds
    let δ₀ : ℝ := ε / ((|L| + 1) * (‖d‖ + 1))
    have hδ₀_pos : 0 < δ₀ := by positivity
    let δ : ℝ := min δ₁ δ₀
    have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₀_pos
    have h_ev : ∀ᶠ p : E × ℝ in 𝓝 x ×ˢ 𝓝[>] (0 : ℝ),
        (((F (p.1 + p.2 • d) - F p.1) / p.2 : ℝ) : EReal) ≤ ((M + ε : ℝ) : EReal) := by
      filter_upwards [prod_mem_prod (Metric.ball_mem_nhds x (half_pos hδ_pos))
        (Ioo_mem_nhdsGT (div_pos hδ_pos (by positivity : 0 < 2 * (‖d‖ + 1))))]
        with p ⟨hy, ht₀, ht₁⟩
      have hy_dist : ‖p.1 - x‖ < δ / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      have htd : ‖p.2 • d‖ < δ / 2 := by
        rw [norm_smul, Real.norm_of_nonneg ht₀.le]
        calc p.2 * ‖d‖ ≤ p.2 * (‖d‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) ht₀.le
          _ < (δ / (2 * (‖d‖ + 1))) * (‖d‖ + 1) := mul_lt_mul_of_pos_right ht₁ (by positivity)
          _ = δ / 2 := by field_simp
      have hyt_dist : dist (p.1 + p.2 • d) x < δ := by
        rw [dist_eq_norm, show p.1 + p.2 • d - x = p.2 • d + (p.1 - x) by abel]
        exact (norm_add_le _ _).trans_lt ((add_lt_add htd hy_dist).trans_eq (add_halves δ))
      have hyt_δ₁ : dist (p.1 + p.2 • d) x < δ₁ := hyt_dist.trans_le (min_le_left _ _)
      obtain ⟨jstar, hjstar_s, hjstar_eq⟩ := s.exists_mem_eq_sup' hs (fun j ↦ f j (p.1 + p.2 • d))
      have hjstar_A : jstar ∈ A := by
        rw [Finset.mem_filter]
        refine ⟨hjstar_s, ?_⟩
        by_contra hne
        have hjstar_I : jstar ∈ I := Finset.mem_filter.2 ⟨hjstar_s, hne⟩
        have hlt := hδ₁ hyt_δ₁ jstar hjstar_I
        change f jstar (p.1 + p.2 • d) < F (p.1 + p.2 • d) at hlt
        linarith
      have hsub_num : F (p.1 + p.2 • d) - F p.1 ≤ f jstar (p.1 + p.2 • d) - f jstar p.1 := by
        have h1 : F (p.1 + p.2 • d) = f jstar (p.1 + p.2 • d) := by
          dsimp only [F]; exact hjstar_eq
        have h2 : f jstar p.1 ≤ F p.1 := Finset.le_sup' (fun k ↦ f k p.1) hjstar_s
        linarith
      have hderiv_line : ∀ τ ∈ Set.Icc (0 : ℝ) p.2,
          HasDerivAt (fun τ' : ℝ ↦ f jstar (p.1 + τ' • d)) ⟪g jstar (p.1 + τ • d), d⟫ τ := by
        intro τ _
        have h1 : HasDerivAt (fun t : ℝ ↦ p.1 + t • d) d τ := by
          simpa using ((hasDerivAt_id τ).smul_const d).const_add p.1
        have h2 := (hgrad jstar hjstar_s (p.1 + τ • d)).hasFDerivAt.comp_hasDerivAt τ h1
        rw [InnerProductSpace.toDual_apply_apply] at h2
        exact h2
      have hcont_line : ContinuousOn (fun τ : ℝ ↦ f jstar (p.1 + τ • d)) (Set.Icc 0 p.2) :=
        (hf_cont jstar hjstar_s).comp
          (continuous_const.add (continuous_id.smul continuous_const)) |>.continuousOn
      obtain ⟨θ, ⟨hθ0, hθt⟩, hslope⟩ := exists_hasDerivAt_eq_slope
        (fun τ : ℝ ↦ f jstar (p.1 + τ • d)) (fun τ : ℝ ↦ ⟪g jstar (p.1 + τ • d), d⟫)
        ht₀ hcont_line (fun τ hτ ↦ hderiv_line τ (Set.Ioo_subset_Icc_self hτ))
      simp only [zero_smul, add_zero, sub_zero] at hslope
      have hθ_dist : dist (p.1 + θ • d) x < δ₀ := by
        rw [dist_eq_norm, show p.1 + θ • d - x = θ • d + (p.1 - x) by abel]
        have hθd : ‖θ • d‖ < δ / 2 := by
          rw [norm_smul, Real.norm_of_nonneg hθ0.le]
          calc θ * ‖d‖ ≤ p.2 * ‖d‖ := mul_le_mul_of_nonneg_right hθt.le (norm_nonneg d)
            _ ≤ p.2 * (‖d‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) ht₀.le
            _ < (δ / (2 * (‖d‖ + 1))) * (‖d‖ + 1) := mul_lt_mul_of_pos_right ht₁ (by positivity)
            _ = δ / 2 := by field_simp
        exact ((norm_add_le _ _).trans_lt
          ((add_lt_add hθd hy_dist).trans_eq (add_halves δ))).trans_le (min_le_right _ _)
      have hlip_j := hlip jstar hjstar_s (p.1 + θ • d) x
      have hnorm_diff : ‖g jstar (p.1 + θ • d) - g jstar x‖ ≤ |L| * δ₀ := by
        refine hlip_j.trans ?_
        rw [← dist_eq_norm]
        exact mul_le_mul (le_abs_self L) hθ_dist.le dist_nonneg (abs_nonneg L)
      have hinner_diff : ⟪g jstar (p.1 + θ • d), d⟫ - ⟪g jstar x, d⟫ ≤ ε := by
        rw [← inner_sub_left]
        calc ⟪g jstar (p.1 + θ • d) - g jstar x, d⟫
            ≤ ‖g jstar (p.1 + θ • d) - g jstar x‖ * ‖d‖ := real_inner_le_norm _ _
          _ ≤ (|L| * δ₀) * ‖d‖ := mul_le_mul_of_nonneg_right hnorm_diff (norm_nonneg d)
          _ ≤ (|L| + 1) * (‖d‖ + 1) * δ₀ := by
              nlinarith [abs_nonneg L, norm_nonneg d, hδ₀_pos.le]
          _ = ε := by dsimp [δ₀]; field_simp
      have hgj_le_M : ⟪g jstar x, d⟫ ≤ M := Finset.le_sup' (fun k ↦ ⟪g k x, d⟫) hjstar_A
      rw [EReal.coe_le_coe_iff]
      calc (F (p.1 + p.2 • d) - F p.1) / p.2
          ≤ (f jstar (p.1 + p.2 • d) - f jstar p.1) / p.2 :=
            div_le_div_of_nonneg_right hsub_num ht₀.le
        _ = ⟪g jstar (p.1 + θ • d), d⟫ := hslope.symm
        _ ≤ ⟪g jstar x, d⟫ + ε := by linarith
        _ ≤ M + ε := add_le_add_left hgj_le_M ε
    rw [VariationalAnalysis.clarkeDirDeriv_def]
    refine le_of_le_of_eq ?_
      (Filter.limsup_const (f := 𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) ((M + ε : ℝ) : EReal))
    rw [Filter.limsup_eq, Filter.limsup_eq]
    exact sInf_le_sInf fun b hb ↦ (h_ev.and hb).mono fun _ ⟨h1, h2⟩ ↦ h1.trans h2
  exact le_antisymm hupper hlower

/-- **Danskin--Clarke theorem for finite maxima of $C^{1,1}$ functions**: on an arbitrary real
Hilbert space `E`, the Riesz-identified Clarke generalized gradient of
`x ↦ s.sup' hs (fun j ↦ f j x)` equals the convex hull of the active gradients
`{g j x | j ∈ s, f j x = s.sup' hs (fun k ↦ f k x)}`. -/
theorem clarkeGradSet_finset_sup' {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {f : ι → E → ℝ} {g : ι → E → E} {L : ℝ}
    (hgrad : ∀ j ∈ s, ∀ x, HasGradientAt (f j) (g j x) x)
    (hlip : ∀ j ∈ s, ∀ x y, ‖g j x - g j y‖ ≤ L * ‖x - y‖) (x : E) :
    clarkeGradSet (fun y ↦ s.sup' hs (fun j ↦ f j y)) x =
      convexHull ℝ ((fun j ↦ g j x) ''
        {j ∈ s | f j x = s.sup' hs (fun k ↦ f k x)}) := by
  classical
  let F : E → ℝ := fun y ↦ s.sup' hs (fun j ↦ f j y)
  let act : Set ι := {j ∈ s | f j x = F x}
  let G : Set E := (fun j ↦ g j x) '' act
  have hact_ne : act.Nonempty := by
    obtain ⟨j₀, hj₀, hj₀_eq⟩ := s.exists_mem_eq_sup' hs (fun j ↦ f j x)
    exact ⟨j₀, hj₀, hj₀_eq.symm⟩
  have hact_fin : act.Finite := s.finite_toSet.subset fun _ hj ↦ hj.1
  have hG_fin : G.Finite := hact_fin.image _
  have hG_sub : G ⊆ clarkeGradSet F x := by
    rintro _ ⟨j, hj, rfl⟩
    rw [mem_clarkeGradSet_iff_forall_inner_le]
    intro d
    rw [clarkeDirDeriv_finset_sup' s hs hgrad hlip x d, EReal.coe_le_coe_iff]
    exact le_csSup (hG_fin.image (fun w ↦ ⟪w, d⟫) |>.bddAbove.mono (by
      rintro r ⟨k, hk, rfl⟩; exact ⟨g k x, ⟨k, hk, rfl⟩, rfl⟩)) ⟨j, hj, rfl⟩
  refine Set.Subset.antisymm ?_ (convexHull_min hG_sub (convex_clarkeGradSet F x))
  intro v hv
  by_contra hvK
  obtain ⟨ℓ, u, hK_lt, hv_gt⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ G) (hG_fin.isClosed_convexHull ℝ) hvK
  let d : E := (InnerProductSpace.toDual ℝ E).symm ℓ
  have hdir := mem_clarkeGradSet_iff_forall_inner_le.1 hv d
  rw [clarkeDirDeriv_finset_sup' s hs hgrad hlip x d, EReal.coe_le_coe_iff] at hdir
  have hsSup_lt : sSup ((fun j ↦ ⟪g j x, d⟫) '' act) < u := by
    let A : Finset ι := s.filter (fun j ↦ f j x = F x)
    have hA_ne : A.Nonempty := by
      obtain ⟨j₀, hj₀⟩ := hact_ne
      exact ⟨j₀, Finset.mem_filter.2 hj₀⟩
    obtain ⟨j₁, hj₁, hj₁_eq⟩ := A.exists_mem_eq_sup' hA_ne (fun j ↦ ⟪g j x, d⟫)
    have hsup_eq : sSup ((fun j ↦ ⟪g j x, d⟫) '' act) = ⟪g j₁ x, d⟫ := by
      rw [← hj₁_eq]
      refine le_antisymm (csSup_le ?_ ?_) ?_
      · obtain ⟨j₀, hj₀⟩ := hact_ne; exact ⟨_, j₀, hj₀, rfl⟩
      · rintro _ ⟨j, hj, rfl⟩
        exact Finset.le_sup' (fun k ↦ ⟪g k x, d⟫) (Finset.mem_filter.2 hj)
      · exact le_csSup ((hact_fin.image _).bddAbove)
          ⟨j₁, Finset.mem_filter.1 hj₁, hj₁_eq.symm⟩
    rw [hsup_eq]
    have hlt := hK_lt (g j₁ x) (subset_convexHull ℝ G ⟨j₁, Finset.mem_filter.1 hj₁, rfl⟩)
    dsimp only [d]
    rwa [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  have hv_eq : ℓ v = ⟪v, d⟫ := by
    dsimp only [d]
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  linarith

end FinsetSupDanskin

/-! ### Sharpness Counterexample -/

section Counterexamples

private lemma convexOn_abs_real : ConvexOn ℝ Set.univ (fun x : ℝ ↦ |x|) :=
  ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    simp only [smul_eq_mul]
    calc |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
      _ = a * |x| + b * |y| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]⟩

private lemma isWeaklyConvex_abs_real : IsWeaklyConvex (0 : ℝ) (fun x : ℝ ↦ |x|) := by
  rw [isWeaklyConvex_iff]
  simpa using convexOn_abs_real

private lemma clarkeGradSet_abs_zero_real :
    clarkeGradSet (fun x : ℝ ↦ |x|) (0 : ℝ) = Set.Icc (-1) 1 := by
  ext v
  rw [clarkeGradSet_eq_subdifferential_of_convexOn convexOn_abs_real continuous_abs.continuousAt,
    TauCeti.mem_subdifferential_coe_iff, Set.mem_Icc]
  refine ⟨fun h ↦ ?_, fun ⟨hlo, hhi⟩ y ↦ ?_⟩
  · have h1 := h 1; have hm1 := h (-1)
    simp only [abs_zero, sub_zero, innerₗ_apply_apply, RCLike.inner_apply, conj_trivial,
      abs_one, abs_neg] at h1 hm1
    exact ⟨by linarith, by linarith⟩
  · simp only [abs_zero, sub_zero, zero_add, innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]
    calc v * y ≤ |v * y| := le_abs_self _
      _ = |v| * |y| := abs_mul v y
      _ ≤ 1 * |y| := mul_le_mul_of_nonneg_right (abs_le.2 ⟨hlo, hhi⟩) (abs_nonneg y)
      _ = |y| := one_mul _

/-- **Sharpness counterexample on `ℝ`**: exact Clarke sum equality fails without weak convexity.
For `f₁(x) = |x|` (`0`-weakly convex) and `f₂(x) = -|x|` (not weakly convex for any modulus `ρ`),
`clarkeGradSet (f₁ + f₂) 0 = {0}`, whereas `clarkeGradSet f₁ 0 + clarkeGradSet f₂ 0 = [-2, 2]`,
which contains `2 ∉ {0}`. -/
theorem not_clarkeGradSet_add_eq_without_weaklyConvex :
    let f₁ : ℝ → ℝ := fun x ↦ |x|
    let f₂ : ℝ → ℝ := fun x ↦ -|x|
    IsWeaklyConvex 0 f₁ ∧ (∀ ρ : ℝ, ¬ IsWeaklyConvex ρ f₂) ∧
      clarkeGradSet (f₁ + f₂) 0 = {0} ∧
      clarkeGradSet f₁ 0 + clarkeGradSet f₂ 0 = Set.Icc (-2) 2 ∧
      (2 : ℝ) ∈ clarkeGradSet f₁ 0 + clarkeGradSet f₂ 0 ∧
      (2 : ℝ) ∉ clarkeGradSet (f₁ + f₂) 0 ∧
      clarkeGradSet (f₁ + f₂) 0 ≠ clarkeGradSet f₁ 0 + clarkeGradSet f₂ 0 := by
  intro f₁ f₂
  have hnot_wc : ∀ ρ : ℝ, ¬ IsWeaklyConvex ρ f₂ := fun ρ hρ ↦ by
    let t : ℝ := 1 / (|ρ| + 1)
    have ht_pos : 0 < t := by positivity
    have hsec := (isWeaklyConvex_iff_secant.1 hρ) t (-t) (a := 1 / 2) (b := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    rw [show (1 / 2 : ℝ) • t + (1 / 2 : ℝ) • (-t) = 0 by ring,
      show t - (-t) = 2 * t by ring, Real.norm_eq_abs, abs_mul, abs_two, abs_of_pos ht_pos]
      at hsec
    simp only [f₂, abs_zero, neg_zero, abs_neg, abs_of_pos ht_pos] at hsec
    have hle : ρ / 2 * t ≤ 1 / 2 := by
      have h1 : |ρ| * t ≤ 1 := by
        dsimp [t]; rw [mul_one_div, div_le_one (by positivity)]; linarith [abs_nonneg ρ]
      nlinarith [le_abs_self ρ]
    nlinarith
  have hsum0 : clarkeGradSet (f₁ + f₂) 0 = {0} := by
    have h0 : f₁ + f₂ = fun _ ↦ (0 : ℝ) := by ext x; simp [f₁, f₂]
    rw [h0]
    have hstrict : HasStrictFDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (InnerProductSpace.toDual ℝ ℝ 0) 0 := by
      simpa only [map_zero] using hasStrictFDerivAt_const (0 : ℝ) (0 : ℝ)
    exact hstrict.clarkeGradSet_eq_singleton
  have h2_eq : clarkeGradSet f₂ 0 = Set.Icc (-1) 1 := by
    change clarkeGradSet (-f₁) 0 = Set.Icc (-1) 1
    rw [clarkeGradSet_neg, clarkeGradSet_abs_zero_real]
    ext v; simp only [Set.mem_neg, Set.mem_Icc]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hsum_set : clarkeGradSet f₁ 0 + clarkeGradSet f₂ 0 = Set.Icc (-2) 2 := by
    rw [clarkeGradSet_abs_zero_real, h2_eq]
    ext v; rw [Set.mem_add, Set.mem_Icc]
    refine ⟨?_, fun ⟨hlo, hhi⟩ ↦
      ⟨v / 2, ⟨by linarith, by linarith⟩, v / 2, ⟨by linarith, by linarith⟩, by ring⟩⟩
    rintro ⟨a, ⟨ha1, ha2⟩, b, ⟨hb1, hb2⟩, rfl⟩
    exact ⟨by linarith, by linarith⟩
  have h2_mem : (2 : ℝ) ∈ clarkeGradSet f₁ 0 + clarkeGradSet f₂ 0 := by
    rw [hsum_set]; norm_num
  have h2_nmem : (2 : ℝ) ∉ clarkeGradSet (f₁ + f₂) 0 := by
    rw [hsum0]; norm_num
  exact ⟨isWeaklyConvex_abs_real, hnot_wc, hsum0, hsum_set, h2_mem, h2_nmem,
    fun heq ↦ h2_nmem (heq ▸ h2_mem)⟩

end Counterexamples

end NonsmoothOptimization
