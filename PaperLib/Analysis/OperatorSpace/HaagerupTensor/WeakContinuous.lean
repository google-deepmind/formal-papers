module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Mathlib.Topology.Compactification.OnePoint.Basic

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Basic
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Operator.Dense
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Weakly Continuous Hilbert Realizations and Countable Haagerup Expansions

Hilbert-space infrastructure for weakly continuous kernel factorizations, weak-limit boundary
extension, countable orthonormal series expansions, and closed-subspace lifting:

1. **Weak continuity and separability**: inner-product characterizations of `WeakSpace 𝕜 H`
   continuity and convergence, bounded weak continuity from a dense span, and separability from a
   weakly continuous map on a separable domain.
2. **Aleksandrov--Peller realization**: given a separately continuous kernel `Φ : α → β → 𝕜`
   represented as `⟪u x, v y⟫_𝕜` with norm bounds, constructs a closed subspace `H' : Submodule 𝕜 H`
   and weakly continuous families `u' : α → H'`, `v' : β → H'` with dense spans in `H'` and
   `SeparableSpace H'` whenever `α` or `β` is separable.
3. **Weak-limit boundary extension**: extends eventually norm-bounded convergence on a dense
   spanning set to a weak limit via `LinearMap.extendOfNorm` and `InnerProductSpace.toDual`.
4. **Countable ONB / Haagerup series and closed-subspace lifting**: padded countable ONBs on
   separable Hilbert spaces, series factorization `Φ x y = ∑' n, φ n x * ψ n y` with Parseval
   identities, and lifting membership in uniformly closed subspaces from a dense span.
5. **Positive and negative witnesses**: subspace reduction on `EuclideanSpace ℂ (Fin 3)`, weak vs.
   norm continuity sharpness on `OnePoint ℕ` and `ℓ²(ℕ, ℂ)`, failure without separate continuity or
   norm bounds, and non-separable failure on `ℓ²(Set ℕ, ℂ)`.

## Main declarations

* `InnerProductSpace.continuous_toWeakSpace_iff_forall_eval`,
  `InnerProductSpace.continuous_toWeakSpace_iff_forall_inner_right`,
  `InnerProductSpace.continuous_toWeakSpace_iff_forall_inner_left`,
  `InnerProductSpace.tendsto_toWeakSpace_iff_forall_inner_right`,
  `InnerProductSpace.tendsto_toWeakSpace_iff_forall_inner_left`,
  `InnerProductSpace.continuous_toWeakSpace_of_bounded_of_dense_span`,
  `InnerProductSpace.separableSpace_of_continuous_toWeakSpace_of_dense_span`.
* `InnerProductSpace.exists_weaklyContinuous_dense_inner_eq_of_norm_le`,
  `InnerProductSpace.exists_weaklyContinuous_dense_inner_eq`,
  `InnerProductSpace.exists_weakLimit_left`, `InnerProductSpace.exists_weakLimit_right`,
  `InnerProductSpace.exists_tendsto_toWeakSpace_of_dense_span`.
* `InnerProductSpace.exists_nat_orthonormal_or_zero`,
  `InnerProductSpace.exists_nat_series_of_hilbert_inner_eq`,
  `InnerProductSpace.inner_left_mem_of_dense_span`,
  `InnerProductSpace.inner_right_mem_of_dense_span`,
  `InnerProductSpace.exists_nat_series_mem_of_hilbert_inner_eq`,
  `InnerProductSpace.exists_nat_series_of_separatelyContinuous_mem`.
* `InnerProductSpace.witness_rankOne_subspace_reduction_finThree`,
  `InnerProductSpace.witness_onePointNat_separatelyContinuous_weak_not_norm`,
  `InnerProductSpace.witness_not_separatelyContinuous_no_weakContinuous_realization`,
  `InnerProductSpace.witness_unbounded_no_weakLimit_of_dense_span`,
  `InnerProductSpace.witness_unbounded_not_mem_c0_of_dense_span`,
  `InnerProductSpace.witness_nonseparable_lp_setNat_no_nat_parseval`.

## References

* Aleksei Aleksandrov, Vladimir Peller, *Analytic Schur multipliers*, arXiv:2506.15173 (2025)
  (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter Metric Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace InnerProductSpace

/-! ### Private Helpers -/

private lemma inner_eq_zero_of_span_range {α 𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {f : α → H} {h : H}
    (hf : ∀ x, ⟪f x, h⟫_𝕜 = 0) {w : H} (hw : w ∈ Submodule.span 𝕜 (Set.range f)) :
    ⟪w, h⟫_𝕜 = 0 := by
  induction hw using Submodule.span_induction with
  | mem _ hx => obtain ⟨x, rfl⟩ := hx; exact hf x
  | zero => exact inner_zero_left _
  | add _ _ _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
  | smul _ _ _ ha => rw [inner_smul_left, ha, mul_zero]

private lemma inner_right_eq_zero_of_span_range {α 𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {f : α → H} {h : H}
    (hf : ∀ x, ⟪h, f x⟫_𝕜 = 0) {w : H} (hw : w ∈ Submodule.span 𝕜 (Set.range f)) :
    ⟪h, w⟫_𝕜 = 0 := by
  induction hw using Submodule.span_induction with
  | mem _ hx => obtain ⟨x, rfl⟩ := hx; exact hf x
  | zero => exact inner_zero_right _
  | add _ _ _ _ ha hb => rw [inner_add_right, ha, hb, add_zero]
  | smul _ _ _ ha => rw [inner_smul_right, ha, mul_zero]

private lemma inner_eq_zero_of_mem_topologicalClosure_span {α 𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {f : α → H} {h : H}
    (hf : ∀ x, ⟪f x, h⟫_𝕜 = 0) {w : H}
    (hw : w ∈ (Submodule.span 𝕜 (Set.range f)).topologicalClosure) : ⟪w, h⟫_𝕜 = 0 :=
  (isClosed_eq (continuous_id.inner continuous_const) continuous_const).closure_subset_iff.mpr
    (fun _ hz ↦ inner_eq_zero_of_span_range hf hz) hw

private lemma mem_of_dense_span_linear_sub_bound {α β 𝕜 H : Type*} [NormedField 𝕜]
    [NormedAddCommGroup H] [Module 𝕜 H] (B : α → H → 𝕜) (σ : 𝕜 → 𝕜) {M : ℝ}
    (hB_zero : ∀ x, B x 0 = 0) (hB_add : ∀ x a b, B x (a + b) = B x a + B x b)
    (hB_sub : ∀ x a b, B x a - B x b = B x (a - b)) (hB_smul : ∀ c x a, B x (c • a) = σ c * B x a)
    (hB_le : ∀ x z, ‖B x z‖ ≤ M * ‖z‖)
    {v : β → H} (hv_dense : Dense (Submodule.span 𝕜 (Set.range v) : Set H))
    {X : Set (α → 𝕜)}
    (hX0 : (0 : α → 𝕜) ∈ X) (hXadd : ∀ f ∈ X, ∀ g ∈ X, f + g ∈ X)
    (hXsmul : ∀ (c : 𝕜) f, f ∈ X → c • f ∈ X)
    (hXunif : ∀ (f : ℕ → α → 𝕜) (g : α → 𝕜),
      (∀ n, f n ∈ X) → TendstoUniformly f g atTop → g ∈ X)
    (hv_mem : ∀ y, (fun x ↦ B x (v y)) ∈ X) (h : H) : (fun x ↦ B x h) ∈ X := by
  let W : Submodule 𝕜 H :=
    { carrier := {w : H | (fun x ↦ B x w) ∈ X}
      zero_mem' := by
        have h0 : (fun x ↦ B x 0) = 0 := funext hB_zero
        rwa [Set.mem_ofPred_eq, h0]
      add_mem' := fun {a b} ha hb ↦ by
        have hadd : (fun x ↦ B x (a + b)) = (fun x ↦ B x a) + fun x ↦ B x b :=
          funext fun x ↦ hB_add x a b
        rw [Set.mem_ofPred_eq, hadd]; exact hXadd _ ha _ hb
      smul_mem' := fun c a ha ↦ by
        have hsmul : (fun x ↦ B x (c • a)) = σ c • fun x ↦ B x a :=
          funext fun x ↦ hB_smul c x a
        rw [Set.mem_ofPred_eq, hsmul]; exact hXsmul (σ c) _ ha }
  have hspan_le : Submodule.span 𝕜 (Set.range v) ≤ W :=
    Submodule.span_le.mpr fun _ ⟨y, hy⟩ ↦ hy ▸ hv_mem y
  have hex : ∀ n : ℕ, ∃ w ∈ (Submodule.span 𝕜 (Set.range v) : Set H),
      dist h w < 1 / ((n : ℝ) + 1) := fun n ↦
    Metric.mem_closure_iff.mp (hv_dense h) (1 / ((n : ℝ) + 1)) (by positivity)
  choose w hw_mem hw_dist using hex
  have hw_tendsto : Tendsto w atTop (𝓝 h) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun _ ↦ dist_nonneg) fun n ↦ ?_
    rw [dist_comm]; exact (hw_dist n).le
  have hunif : TendstoUniformly (fun n x ↦ B x (w n)) (fun x ↦ B x h) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    set M' : ℝ := max M 0 + 1
    have hM'_pos : 0 < M' := by positivity
    have hev : ∀ᶠ n in atTop, dist (w n) h < ε / M' :=
      tendsto_iff_dist_tendsto_zero.mp hw_tendsto (Iio_mem_nhds (by positivity))
    filter_upwards [hev] with n hn x
    rw [dist_eq_norm, hB_sub]
    calc ‖B x (h - w n)‖ ≤ M * ‖h - w n‖ := hB_le x (h - w n)
      _ ≤ M' * ‖h - w n‖ := mul_le_mul_of_nonneg_right (by linarith [le_max_left M 0])
          (norm_nonneg _)
      _ < M' * (ε / M') := by gcongr; simpa only [dist_comm, dist_eq_norm] using hn
      _ = ε := mul_div_cancel₀ ε hM'_pos.ne'
  exact hXunif _ _ (fun n ↦ hspan_le (hw_mem n)) hunif

/-! ### Weak Continuity, Dense Spans, and Separability -/

section WeakContinuity

variable {α 𝕜 E H : Type*}

/-- A map into a topological vector space is weakly continuous if and only if its composition with
every continuous linear functional is continuous. -/
theorem continuous_toWeakSpace_iff_forall_eval [CommSemiring 𝕜] [TopologicalSpace 𝕜]
    [ContinuousAdd 𝕜] [ContinuousConstSMul 𝕜 𝕜] [AddCommMonoid E] [Module 𝕜 E]
    [TopologicalSpace E] [TopologicalSpace α] {f : α → E} :
    Continuous (fun x ↦ toWeakSpace 𝕜 E (f x)) ↔
      ∀ φ : StrongDual 𝕜 E, Continuous (fun x ↦ φ (f x)) :=
  (WeakSpace.isWeak (𝕜 := 𝕜) (E := E)).continuous_iff

section Hilbert

variable [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- A map into a Hilbert space is weakly continuous if and only if pairing on the left with every
fixed vector gives a continuous scalar function. -/
theorem continuous_toWeakSpace_iff_forall_inner_right [TopologicalSpace α] {f : α → H} :
    Continuous (fun x ↦ toWeakSpace 𝕜 H (f x)) ↔
      ∀ w : H, Continuous (fun x ↦ ⟪w, f x⟫_𝕜) := by
  rw [continuous_toWeakSpace_iff_forall_eval]
  refine ⟨fun h w ↦ h (innerSL 𝕜 w), fun h φ ↦ ?_⟩
  obtain ⟨w, rfl⟩ := (InnerProductSpace.toDual 𝕜 H).surjective φ
  simpa using h w

/-- A map into a Hilbert space is weakly continuous if and only if pairing on the right with every
fixed vector gives a continuous scalar function. -/
theorem continuous_toWeakSpace_iff_forall_inner_left [TopologicalSpace α] {f : α → H} :
    Continuous (fun x ↦ toWeakSpace 𝕜 H (f x)) ↔
      ∀ w : H, Continuous (fun x ↦ ⟪f x, w⟫_𝕜) := by
  rw [continuous_toWeakSpace_iff_forall_inner_right]
  refine ⟨fun h w ↦ ?_, fun h w ↦ ?_⟩ <;>
    exact (RCLike.continuous_conj.comp (h w)).congr fun x ↦ inner_conj_symm _ _

/-- Convergence in the weak topology of a Hilbert space is equivalent to convergence of inner
products against every vector on the left. -/
theorem tendsto_toWeakSpace_iff_forall_inner_right {ι : Type*} {l : Filter ι} {u : ι → H}
    {u₀ : H} :
    Tendsto (fun i ↦ toWeakSpace 𝕜 H (u i)) l (𝓝 (toWeakSpace 𝕜 H u₀)) ↔
      ∀ w : H, Tendsto (fun i ↦ ⟪w, u i⟫_𝕜) l (𝓝 ⟪w, u₀⟫_𝕜) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  refine ⟨fun h w ↦ h (innerSL 𝕜 w), fun h φ ↦ ?_⟩
  obtain ⟨w, rfl⟩ := (InnerProductSpace.toDual 𝕜 H).surjective φ
  simpa using h w

/-- Convergence in the weak topology of a Hilbert space is equivalent to convergence of inner
products against every vector on the right. -/
theorem tendsto_toWeakSpace_iff_forall_inner_left {ι : Type*} {l : Filter ι} {u : ι → H}
    {u₀ : H} :
    Tendsto (fun i ↦ toWeakSpace 𝕜 H (u i)) l (𝓝 (toWeakSpace 𝕜 H u₀)) ↔
      ∀ w : H, Tendsto (fun i ↦ ⟪u i, w⟫_𝕜) l (𝓝 ⟪u₀, w⟫_𝕜) := by
  rw [tendsto_toWeakSpace_iff_forall_inner_right]
  refine ⟨fun h w ↦ ?_, fun h w ↦ ?_⟩ <;>
    simpa only [Function.comp_def, inner_conj_symm] using
      RCLike.continuous_conj.continuousAt.tendsto.comp (h w)

/-- A norm-bounded map into a Hilbert space is weakly continuous as soon as its inner products with
all vectors of a set having dense linear span are continuous. -/
theorem continuous_toWeakSpace_of_bounded_of_dense_span [TopologicalSpace α]
    {f : α → H} {M : ℝ} (hf_bdd : ∀ x, ‖f x‖ ≤ M) {S : Set H}
    (hS : Dense (Submodule.span 𝕜 S : Set H))
    (hf_cont : ∀ s ∈ S, Continuous fun x ↦ ⟪s, f x⟫_𝕜) :
    Continuous fun x ↦ toWeakSpace 𝕜 H (f x) := by
  rw [continuous_toWeakSpace_iff_forall_inner_right]
  have hspan : ∀ w ∈ Submodule.span 𝕜 S, Continuous fun x ↦ ⟪w, f x⟫_𝕜 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem s hs => exact hf_cont s hs
    | zero => simpa only [inner_zero_left] using continuous_const
    | add _ _ _ _ hu hv => exact (hu.add hv).congr fun x ↦ (inner_add_left _ _ _).symm
    | smul c _ _ hu => exact (continuous_const.mul hu).congr fun x ↦ (inner_smul_left _ _ _).symm
  intro w
  rw [continuous_iff_continuousAt]
  intro x₀; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  set M' : ℝ := max M 0 + 1
  have hM'_pos : 0 < M' := by positivity
  have hfx_le (x : α) : ‖f x‖ ≤ M' := (hf_bdd x).trans (by linarith [le_max_left M 0])
  obtain ⟨w₀, hw₀_dist, hw₀_mem⟩ := Metric.dense_iff.mp hS w (ε / (3 * M')) (by positivity)
  rw [SetLike.mem_coe] at hw₀_mem; rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hw₀_dist
  filter_upwards [(hspan w₀ hw₀_mem).continuousAt.eventually
    (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 3))] with x hx
  have hx_norm : ‖⟪w₀, f x⟫_𝕜 - ⟪w₀, f x₀⟫_𝕜‖ < ε / 3 := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hx
  have hdecomp : ⟪w, f x⟫_𝕜 - ⟪w, f x₀⟫_𝕜 =
      ⟪w - w₀, f x⟫_𝕜 + (⟪w₀, f x⟫_𝕜 - ⟪w₀, f x₀⟫_𝕜) - ⟪w - w₀, f x₀⟫_𝕜 := by
    rw [inner_sub_left, inner_sub_left]; ring
  rw [dist_eq_norm, hdecomp]
  have h1 : ‖⟪w - w₀, f x⟫_𝕜‖ ≤ ‖w - w₀‖ * M' :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hfx_le x) (norm_nonneg _))
  have h2 : ‖⟪w - w₀, f x₀⟫_𝕜‖ ≤ ‖w - w₀‖ * M' :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hfx_le x₀) (norm_nonneg _))
  calc ‖⟪w - w₀, f x⟫_𝕜 + (⟪w₀, f x⟫_𝕜 - ⟪w₀, f x₀⟫_𝕜) - ⟪w - w₀, f x₀⟫_𝕜‖
      ≤ ‖⟪w - w₀, f x⟫_𝕜‖ + ‖⟪w₀, f x⟫_𝕜 - ⟪w₀, f x₀⟫_𝕜‖ + ‖⟪w - w₀, f x₀⟫_𝕜‖ := by
        linarith [norm_sub_le (⟪w - w₀, f x⟫_𝕜 + (⟪w₀, f x⟫_𝕜 - ⟪w₀, f x₀⟫_𝕜))
          ⟪w - w₀, f x₀⟫_𝕜, norm_add_le ⟪w - w₀, f x⟫_𝕜 (⟪w₀, f x⟫_𝕜 - ⟪w₀, f x₀⟫_𝕜)]
    _ < (ε / (3 * M')) * M' + ε / 3 + (ε / (3 * M')) * M' := by
        nlinarith [mul_lt_mul_of_pos_right hw₀_dist hM'_pos]
    _ = ε := by field_simp [hM'_pos.ne']; ring

/-- If a weakly continuous map from a separable space `α` into a Hilbert space `H` has dense linear
span in `H`, then `H` is norm-separable. -/
theorem separableSpace_of_continuous_toWeakSpace_of_dense_span [TopologicalSpace α]
    [TopologicalSpace.SeparableSpace α] {f : α → H}
    (hf_weak : Continuous fun x ↦ toWeakSpace 𝕜 H (f x))
    (hf_dense : Dense (Submodule.span 𝕜 (Set.range f) : Set H)) :
    TopologicalSpace.SeparableSpace H := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense α
  let W : Submodule 𝕜 H := Submodule.span 𝕜 (f '' D)
  have hW_orth : Wᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro h hh
    have hD_zero : ∀ d ∈ D, ⟪f d, h⟫_𝕜 = 0 := fun d hd ↦
      (W.mem_orthogonal h).mp hh (f d) (Submodule.subset_span ⟨d, hd, rfl⟩)
    have hcont := continuous_toWeakSpace_iff_forall_inner_left.mp hf_weak h
    have hall_zero : ∀ x : α, ⟪f x, h⟫_𝕜 = 0 := fun x ↦
      congrFun (hcont.ext_on hDd continuous_const hD_zero) x
    exact hf_dense.eq_zero_of_inner_right 𝕜 fun _ hw ↦ inner_eq_zero_of_span_range hall_zero hw
  have hW_top : W.topologicalClosure = ⊤ := Submodule.topologicalClosure_eq_top_iff.mpr hW_orth
  have hW_sep : TopologicalSpace.IsSeparable (W : Set H) := (hDc.image f).isSeparable.span
  have hclosure_univ : closure (W : Set H) = Set.univ := by
    rw [← W.topologicalClosure_coe, hW_top, Submodule.top_coe]
  exact TopologicalSpace.isSeparable_univ_iff.mp (hclosure_univ ▸ hW_sep.closure)

end Hilbert

end WeakContinuity

/-! ### Aleksandrov--Peller Weak-Continuity Realization -/

section AleksandrovPeller

/-- **Aleksandrov--Peller weak-continuity realization (pointwise norm-bound form)**: given a
separately continuous kernel `Φ : α → β → 𝕜` represented as `Φ x y = ⟪u x, v y⟫_𝕜` in a Hilbert
space `H` with uniform norm bounds `‖u x‖ ≤ M₁` and `‖v y‖ ≤ M₂`, constructs a closed subspace
`H' : Submodule 𝕜 H` and maps `u' : α → H'`, `v' : β → H'` representing `Φ` with `‖u' x‖ ≤ ‖u x‖`,
`‖v' y‖ ≤ ‖v y‖`, weak continuity of `u'` and `v'`, density of both `span 𝕜 (range u')` and
`span 𝕜 (range v')` in `H'`, and `SeparableSpace H'` whenever `α` or `β` is separable. -/
theorem exists_weaklyContinuous_dense_inner_eq_of_norm_le
    {α β 𝕜 H : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    {Φ : α → β → 𝕜} {u : α → H} {v : β → H} {M₁ M₂ : ℝ}
    (hΦ₁ : ∀ y, Continuous fun x ↦ Φ x y) (hΦ₂ : ∀ x, Continuous fun y ↦ Φ x y)
    (hΦ_eq : ∀ x y, Φ x y = ⟪u x, v y⟫_𝕜) (hu : ∀ x, ‖u x‖ ≤ M₁) (hv : ∀ y, ‖v y‖ ≤ M₂) :
    ∃ (H' : Submodule 𝕜 H) (u' : α → H') (v' : β → H'),
      IsClosed (H' : Set H) ∧ (∀ x y, Φ x y = ⟪u' x, v' y⟫_𝕜) ∧
      (∀ x, ‖u' x‖ ≤ ‖u x‖) ∧ (∀ y, ‖v' y‖ ≤ ‖v y‖) ∧
      Continuous (fun x ↦ toWeakSpace 𝕜 H' (u' x)) ∧
      Continuous (fun y ↦ toWeakSpace 𝕜 H' (v' y)) ∧
      Dense (Submodule.span 𝕜 (Set.range u') : Set H') ∧
      Dense (Submodule.span 𝕜 (Set.range v') : Set H') ∧
      (TopologicalSpace.SeparableSpace α → TopologicalSpace.SeparableSpace H') ∧
      (TopologicalSpace.SeparableSpace β → TopologicalSpace.SeparableSpace H') := by
  let H₁ : Submodule 𝕜 H := (Submodule.span 𝕜 (Set.range u)).topologicalClosure
  have hH₁_closed : IsClosed (H₁ : Set H) := Submodule.isClosed_topologicalClosure _
  have hH₁_complete : CompleteSpace H₁ := hH₁_closed.completeSpace_coe
  let v₁ : β → H := fun y ↦ H₁.starProjection (v y)
  let H' : Submodule 𝕜 H := (Submodule.span 𝕜 (Set.range v₁)).topologicalClosure
  have hH'_closed : IsClosed (H' : Set H) := Submodule.isClosed_topologicalClosure _
  have hH'_complete : CompleteSpace H' := hH'_closed.completeSpace_coe
  have hH'_le : H' ≤ H₁ := (Submodule.span 𝕜 (Set.range v₁)).topologicalClosure_minimal
    (Submodule.span_le.mpr fun _ ⟨y, hy⟩ ↦ hy ▸ H₁.starProjection_apply_mem (v y)) hH₁_closed
  let u' : α → H' := fun x ↦ H'.orthogonalProjectionOnto (u x)
  let v' : β → H' := fun y ↦
    ⟨v₁ y, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨y, rfl⟩)⟩
  have h_inner : ∀ x y, Φ x y = ⟪u' x, v' y⟫_𝕜 := fun x y ↦ by
    have hu_mem : u x ∈ H₁ := Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨x, rfl⟩)
    rw [hΦ_eq x y]; symm
    calc ⟪u' x, v' y⟫_𝕜 = ⟪u x, (v' y : H)⟫_𝕜 :=
          Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right (v' y) (u x)
      _ = ⟪u x, H₁.starProjection (v y)⟫_𝕜 := rfl
      _ = ⟪H₁.starProjection (u x), v y⟫_𝕜 :=
          (Submodule.inner_starProjection_left_eq_right H₁ (u x) (v y)).symm
      _ = ⟪u x, v y⟫_𝕜 := by rw [H₁.starProjection_eq_self_iff.mpr hu_mem]
  have hu'_norm : ∀ x, ‖u' x‖ ≤ ‖u x‖ := fun x ↦ H'.norm_orthogonalProjectionOnto_apply_le (u x)
  have hv'_norm : ∀ y, ‖v' y‖ ≤ ‖v y‖ := fun y ↦ H₁.norm_starProjection_apply_le (v y)
  have hv'_dense : Dense (Submodule.span 𝕜 (Set.range v') : Set H') := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
      Submodule.eq_bot_iff]
    intro h hh
    exact Subtype.ext (inner_self_eq_zero.mp (inner_eq_zero_of_mem_topologicalClosure_span
      (f := v₁) (fun y ↦ (Submodule.mem_orthogonal _ h).mp hh (v' y)
        (Submodule.subset_span ⟨y, rfl⟩)) h.property))
  have hu'_dense : Dense (Submodule.span 𝕜 (Set.range u') : Set H') := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
      Submodule.eq_bot_iff]
    intro h hh
    have hu_zero : ∀ x : α, ⟪u x, (h : H)⟫_𝕜 = 0 := fun x ↦ by
      have h1 : ⟪u' x, h⟫_𝕜 = 0 :=
        (Submodule.mem_orthogonal _ h).mp hh (u' x) (Submodule.subset_span ⟨x, rfl⟩)
      simpa only [u', Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right] using h1
    exact Subtype.ext (inner_self_eq_zero.mp
      (inner_eq_zero_of_mem_topologicalClosure_span hu_zero (hH'_le h.property)))
  have hu'_cont : Continuous (fun x ↦ toWeakSpace 𝕜 H' (u' x)) := by
    refine continuous_toWeakSpace_of_bounded_of_dense_span
      (fun x ↦ (hu'_norm x).trans (hu x)) hv'_dense ?_
    rintro _ ⟨y, rfl⟩
    rw [show (fun x ↦ ⟪v' y, u' x⟫_𝕜) = fun x ↦ starRingEnd 𝕜 (Φ x y) from
      funext fun x ↦ by rw [h_inner x y, inner_conj_symm]]
    exact RCLike.continuous_conj.comp (hΦ₁ y)
  have hv'_cont : Continuous (fun y ↦ toWeakSpace 𝕜 H' (v' y)) := by
    refine continuous_toWeakSpace_of_bounded_of_dense_span
      (fun y ↦ (hv'_norm y).trans (hv y)) hu'_dense ?_
    rintro _ ⟨x, rfl⟩
    rw [show (fun y ↦ ⟪u' x, v' y⟫_𝕜) = fun y ↦ Φ x y from funext fun y ↦ (h_inner x y).symm]
    exact hΦ₂ x
  exact ⟨H', u', v', hH'_closed, h_inner, hu'_norm, hv'_norm, hu'_cont, hv'_cont, hu'_dense,
    hv'_dense,
    fun _ ↦ separableSpace_of_continuous_toWeakSpace_of_dense_span hu'_cont hu'_dense,
    fun _ ↦ separableSpace_of_continuous_toWeakSpace_of_dense_span hv'_cont hv'_dense⟩

/-- **Aleksandrov--Peller weak-continuity realization**: given a separately continuous kernel
`Φ : α → β → 𝕜` represented as `Φ x y = ⟪u x, v y⟫_𝕜` in a Hilbert space `H` with quadratic norm
bounds `‖u x‖ ^ 2 ≤ C` and `‖v y‖ ^ 2 ≤ C`, constructs a closed subspace `H' : Submodule 𝕜 H` and
maps `u' : α → H'`, `v' : β → H'` representing `Φ` with `‖u' x‖ ^ 2 ≤ C`, `‖v' y‖ ^ 2 ≤ C`, weak
continuity of both `u'` and `v'`, density of both `span 𝕜 (range u')` and `span 𝕜 (range v')` in
`H'`, and `SeparableSpace H'` whenever `α` or `β` is separable. -/
theorem exists_weaklyContinuous_dense_inner_eq
    {α β 𝕜 H : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    {Φ : α → β → 𝕜} {u : α → H} {v : β → H} {C : ℝ}
    (hΦ₁ : ∀ y, Continuous fun x ↦ Φ x y) (hΦ₂ : ∀ x, Continuous fun y ↦ Φ x y)
    (hΦ_eq : ∀ x y, Φ x y = ⟪u x, v y⟫_𝕜) (hu : ∀ x, ‖u x‖ ^ 2 ≤ C) (hv : ∀ y, ‖v y‖ ^ 2 ≤ C) :
    ∃ (H' : Submodule 𝕜 H) (u' : α → H') (v' : β → H'),
      IsClosed (H' : Set H) ∧ (∀ x y, Φ x y = ⟪u' x, v' y⟫_𝕜) ∧
      (∀ x, ‖u' x‖ ^ 2 ≤ C) ∧ (∀ y, ‖v' y‖ ^ 2 ≤ C) ∧
      Continuous (fun x ↦ toWeakSpace 𝕜 H' (u' x)) ∧
      Continuous (fun y ↦ toWeakSpace 𝕜 H' (v' y)) ∧
      Dense (Submodule.span 𝕜 (Set.range u') : Set H') ∧
      Dense (Submodule.span 𝕜 (Set.range v') : Set H') ∧
      (TopologicalSpace.SeparableSpace α → TopologicalSpace.SeparableSpace H') ∧
      (TopologicalSpace.SeparableSpace β → TopologicalSpace.SeparableSpace H') := by
  have hu' : ∀ x, ‖u x‖ ≤ √(max C 0) := fun x ↦
    Real.le_sqrt_of_sq_le ((hu x).trans (le_max_left C 0))
  have hv' : ∀ y, ‖v y‖ ≤ √(max C 0) := fun y ↦
    Real.le_sqrt_of_sq_le ((hv y).trans (le_max_left C 0))
  obtain ⟨H', u', v', hclosed, heq, hu_le, hv_le, huc, hvc, hud, hvd, hsa, hsb⟩ :=
    exists_weaklyContinuous_dense_inner_eq_of_norm_le hΦ₁ hΦ₂ hΦ_eq hu' hv'
  exact ⟨H', u', v', hclosed, heq,
    fun x ↦ (pow_le_pow_left₀ (norm_nonneg _) (hu_le x) 2).trans (hu x),
    fun y ↦ (pow_le_pow_left₀ (norm_nonneg _) (hv_le y) 2).trans (hv y),
    huc, hvc, hud, hvd, hsa, hsb⟩

end AleksandrovPeller

/-! ### Weak-Limit Boundary Extension -/

section WeakLimit

variable {ι 𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

/-- **Weak-limit boundary extension (left slot)**: if `u : ι → H` is eventually norm-bounded by
`M` along a nontrivial filter `l` and `⟪u i, s⟫_𝕜` converges along `l` for every `s` in a set
`S` whose linear span is dense in `H`, then there exists `u₀ : H` with `‖u₀‖ ≤ M` such that
`⟪u i, h⟫_𝕜` converges to `⟪u₀, h⟫_𝕜` along `l` for every `h : H`. -/
theorem exists_weakLimit_left {l : Filter ι} [l.NeBot] {u : ι → H} {M : ℝ}
    (hu : ∀ᶠ i in l, ‖u i‖ ≤ M) {S : Set H}
    (hS : Dense (Submodule.span 𝕜 S : Set H))
    (hconv : ∀ s ∈ S, ∃ c : 𝕜, Tendsto (fun i ↦ ⟪u i, s⟫_𝕜) l (𝓝 c)) :
    ∃ u₀ : H, ‖u₀‖ ≤ M ∧ ∀ h : H, Tendsto (fun i ↦ ⟪u i, h⟫_𝕜) l (𝓝 ⟪u₀, h⟫_𝕜) := by
  have hM : 0 ≤ M := let ⟨_, hi⟩ := hu.exists; (norm_nonneg _).trans hi
  let D : Submodule 𝕜 H := Submodule.span 𝕜 S
  have hD : ∀ w ∈ D, ∃ c : 𝕜, Tendsto (fun i ↦ ⟪u i, w⟫_𝕜) l (𝓝 c) := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem s hs => exact hconv s hs
    | zero => exact ⟨0, by simpa only [inner_zero_right] using tendsto_const_nhds⟩
    | add _ _ _ _ hx hy =>
      obtain ⟨cx, hcx⟩ := hx; obtain ⟨cy, hcy⟩ := hy
      exact ⟨cx + cy, by simpa only [inner_add_right] using hcx.add hcy⟩
    | smul c _ _ hx =>
      obtain ⟨cx, hcx⟩ := hx
      exact ⟨c * cx, by simpa only [inner_smul_right] using hcx.const_mul c⟩
  let L₀ : D →ₗ[𝕜] 𝕜 :=
    { toFun := fun w ↦ Classical.choose (hD w.val w.property)
      map_add' := fun x y ↦ tendsto_nhds_unique (Classical.choose_spec (hD (x + y).val (x +
        y).property))
        (by simpa only [Submodule.coe_add, inner_add_right] using
          (Classical.choose_spec (hD x.val x.property)).add (Classical.choose_spec
            (hD y.val y.property)))
      map_smul' := fun c x ↦ by
        simpa only [RingHom.id_apply, smul_eq_mul] using tendsto_nhds_unique
          (Classical.choose_spec (hD (c • x).val (c • x).property))
          (by simpa only [Submodule.coe_smul, inner_smul_right] using
            (Classical.choose_spec (hD x.val x.property)).const_mul c) }
  have hL₀_bound : ∀ w : D, ‖L₀ w‖ ≤ M * ‖D.subtype w‖ := fun w ↦ by
    refine le_of_tendsto (Classical.choose_spec (hD w.val w.property)).norm ?_
    filter_upwards [hu] with i hi
    exact (norm_inner_le_norm (u i) (w : H)).trans (mul_le_mul_of_nonneg_right hi (norm_nonneg _))
  have hd_sub : DenseRange (D.subtype : D →ₗ[𝕜] H) := by
    rwa [DenseRange, Submodule.coe_subtype, Subtype.range_coe]
  let L : StrongDual 𝕜 H := L₀.extendOfNorm D.subtype
  let u₀ : H := (InnerProductSpace.toDual 𝕜 H).symm L
  have h_on_D : ∀ w ∈ (D : Set H),
      Tendsto (fun i ↦ toDualMap 𝕜 H (u i) w) l (𝓝 (toDualMap 𝕜 H u₀ w)) := fun w hw ↦ by
    have hL_eq : L w = Classical.choose (hD w hw) :=
      LinearMap.extendOfNorm_eq hd_sub ⟨M, hL₀_bound⟩ ⟨w, hw⟩
    simpa only [u₀, toDualMap_apply_apply, InnerProductSpace.toDual_symm_apply, hL_eq] using
      Classical.choose_spec (hD w hw)
  have hu_op : ∀ᶠ i in l, ‖toDualMap 𝕜 H (u i)‖ ≤ M := by
    filter_upwards [hu] with i hi; simpa only [LinearIsometry.norm_map] using hi
  refine ⟨u₀, ?_, fun h ↦ ?_⟩
  · simpa only [u₀, LinearIsometryEquiv.norm_map] using
      LinearMap.opNorm_extendOfNorm_le hd_sub hM hL₀_bound
  · simpa only [toDualMap_apply_apply] using
      ContinuousLinearMap.tendsto_apply_of_dense hS hu_op h_on_D h

/-- **Weak-limit boundary extension (right slot)**: if `v : ι → H` is eventually norm-bounded by
`M` along a nontrivial filter `l` and `⟪s, v i⟫_𝕜` converges along `l` for every `s` in a set
`S` whose linear span is dense in `H`, then there exists `v₀ : H` with `‖v₀‖ ≤ M` such that
`⟪h, v i⟫_𝕜` converges to `⟪h, v₀⟫_𝕜` along `l` for every `h : H`. -/
theorem exists_weakLimit_right {l : Filter ι} [l.NeBot] {v : ι → H} {M : ℝ}
    (hv : ∀ᶠ i in l, ‖v i‖ ≤ M) {S : Set H}
    (hS : Dense (Submodule.span 𝕜 S : Set H))
    (hconv : ∀ s ∈ S, ∃ c : 𝕜, Tendsto (fun i ↦ ⟪s, v i⟫_𝕜) l (𝓝 c)) :
    ∃ v₀ : H, ‖v₀‖ ≤ M ∧ ∀ h : H, Tendsto (fun i ↦ ⟪h, v i⟫_𝕜) l (𝓝 ⟪h, v₀⟫_𝕜) := by
  have hconv_left : ∀ s ∈ S, ∃ c : 𝕜, Tendsto (fun i ↦ ⟪v i, s⟫_𝕜) l (𝓝 c) := by
    intro s hs; obtain ⟨c, hc⟩ := hconv s hs
    exact ⟨starRingEnd 𝕜 c, by simpa only [Function.comp_def, inner_conj_symm] using
      RCLike.continuous_conj.continuousAt.tendsto.comp hc⟩
  obtain ⟨v₀, hv₀_norm, hv₀_lim⟩ := exists_weakLimit_left hv hS hconv_left
  exact ⟨v₀, hv₀_norm, fun h ↦ by simpa only [Function.comp_def, inner_conj_symm] using
    RCLike.continuous_conj.continuousAt.tendsto.comp (hv₀_lim h)⟩

/-- Weak-limit boundary extension packaged as convergence in `WeakSpace 𝕜 H`. -/
theorem exists_tendsto_toWeakSpace_of_dense_span {l : Filter ι} [l.NeBot] {u : ι → H} {M : ℝ}
    (hu : ∀ᶠ i in l, ‖u i‖ ≤ M) {S : Set H}
    (hS : Dense (Submodule.span 𝕜 S : Set H))
    (hconv : ∀ s ∈ S, ∃ c : 𝕜, Tendsto (fun i ↦ ⟪u i, s⟫_𝕜) l (𝓝 c)) :
    ∃ u₀ : H, ‖u₀‖ ≤ M ∧ Tendsto (fun i ↦ toWeakSpace 𝕜 H (u i)) l (𝓝 (toWeakSpace 𝕜 H u₀)) := by
  obtain ⟨u₀, hu₀_norm, hu₀_lim⟩ := exists_weakLimit_left hu hS hconv
  exact ⟨u₀, hu₀_norm, tendsto_toWeakSpace_iff_forall_inner_left.mpr hu₀_lim⟩

end WeakLimit

/-! ### Countable ONB Series Expansion and Closed-Subspace Lifting -/

section CountableExpansion

/-- Every separable Hilbert space admits a `ℕ`-indexed sequence `e : ℕ → H` consisting of a
countable orthonormal basis (padded with `0` if finite-dimensional) satisfying the unconditional
inner-product and Parseval series identities. -/
theorem exists_nat_orthonormal_or_zero (𝕜 H : Type*) [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] :
    ∃ e : ℕ → H,
      (∀ n, ‖e n‖ = 1 ∨ e n = 0) ∧
      Pairwise (fun m n ↦ ⟪e m, e n⟫_𝕜 = 0) ∧
      Dense (Submodule.span 𝕜 (Set.range e) : Set H) ∧
      (∀ x y : H, HasSum (fun n ↦ ⟪x, e n⟫_𝕜 * ⟪e n, y⟫_𝕜) ⟪x, y⟫_𝕜) ∧
      (∀ x : H, HasSum (fun n ↦ ‖⟪x, e n⟫_𝕜‖ ^ 2) (‖x‖ ^ 2)) := by
  classical
  obtain ⟨w, b, -⟩ := exists_hilbertBasis 𝕜 H
  have hw_count : Countable w := b.orthonormal.countable_of_separableSpace
  obtain ⟨g, hg⟩ := Countable.exists_injective_nat w
  let e : ℕ → H := Function.extend g b (fun _ ↦ 0)
  have he_apply (i : w) : e (g i) = b i := hg.extend_apply b (fun _ ↦ 0) i
  have he_off {n : ℕ} (hn : n ∉ Set.range g) : e n = 0 :=
    Function.extend_apply' b (fun _ ↦ 0) n hn
  refine ⟨e, fun n ↦ ?_, fun m n hmn ↦ ?_, ?_, fun x y ↦ ?_, fun x ↦ ?_⟩
  · by_cases hn : n ∈ Set.range g
    · obtain ⟨i, rfl⟩ := hn; exact Or.inl (by rw [he_apply]; exact b.orthonormal.1 i)
    · exact Or.inr (he_off hn)
  · dsimp only
    by_cases hm : m ∈ Set.range g <;> by_cases hn : n ∈ Set.range g
    · obtain ⟨i, rfl⟩ := hm; obtain ⟨j, rfl⟩ := hn
      rw [he_apply, he_apply]; exact b.orthonormal.2 fun h ↦ hmn (congrArg g h)
    · rw [he_off hn, inner_zero_right]
    · rw [he_off hm, inner_zero_left]
    · rw [he_off hm, inner_zero_left]
  · rw [Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff]
    refine b.dense_span.ge.trans (Submodule.topologicalClosure_mono (Submodule.span_mono ?_))
    rintro _ ⟨i, rfl⟩; exact ⟨g i, he_apply i⟩
  · refine (hg.hasSum_iff (f := fun n ↦ ⟪x, e n⟫_𝕜 * ⟪e n, y⟫_𝕜) ?_).mp ?_
    · intro n hn; simp only [he_off hn, inner_zero_right, zero_mul]
    · simpa only [Function.comp_def, he_apply] using b.hasSum_inner_mul_inner x y
  · refine (hg.hasSum_iff (f := fun n ↦ ‖⟪x, e n⟫_𝕜‖ ^ 2) ?_).mp ?_
    · intro n hn; simp only [he_off hn, inner_zero_right, norm_zero, sq, mul_zero]
    · simpa only [Function.comp_def, he_apply, norm_inner_symm] using b.hasSum_norm_inner_sq x

/-- **Countable ONB / Haagerup series expansion**: on a separable complex Hilbert space `H`, any
two families `u : α → H` and `v : β → H` admit sequences `φ : ℕ → α → ℂ` and `ψ : ℕ → β → ℂ`
defined by `φ n x = ⟪u x, e n⟫_ℂ` and `ψ n y = ⟪e n, v y⟫_ℂ` against a countable orthonormal
basis `e : ℕ → H` (padded with `0` if finite-dimensional) satisfying
`HasSum (fun n ↦ φ n x * ψ n y) ⟪u x, v y⟫_ℂ` and the Parseval identities
`HasSum (fun n ↦ ‖φ n x‖ ^ 2) (‖u x‖ ^ 2)` and `HasSum (fun n ↦ ‖ψ n y‖ ^ 2) (‖v y‖ ^ 2)`. -/
theorem exists_nat_series_of_hilbert_inner_eq
    {α β H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (u : α → H) (v : β → H) :
    ∃ (φ : ℕ → α → ℂ) (ψ : ℕ → β → ℂ) (e : ℕ → H),
      (∀ n x, φ n x = ⟪u x, e n⟫_ℂ) ∧ (∀ n y, ψ n y = ⟪e n, v y⟫_ℂ) ∧
      (∀ n, ‖e n‖ = 1 ∨ e n = 0) ∧ Pairwise (fun m n ↦ ⟪e m, e n⟫_ℂ = 0) ∧
      (∀ x y, HasSum (fun n ↦ φ n x * ψ n y) ⟪u x, v y⟫_ℂ) ∧
      (∀ x, HasSum (fun n ↦ ‖φ n x‖ ^ 2) (‖u x‖ ^ 2)) ∧
      (∀ y, HasSum (fun n ↦ ‖ψ n y‖ ^ 2) (‖v y‖ ^ 2)) := by
  obtain ⟨e, he_norm, he_orth, -, he_inner, he_parseval⟩ :=
    exists_nat_orthonormal_or_zero ℂ H
  refine ⟨fun n x ↦ ⟪u x, e n⟫_ℂ, fun n y ↦ ⟪e n, v y⟫_ℂ, e,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl, he_norm, he_orth,
    fun x y ↦ he_inner (u x) (v y), fun x ↦ he_parseval (u x), fun y ↦ ?_⟩
  simpa only [norm_inner_symm] using he_parseval (v y)

/-- **Closed-subspace lifting lemma (left slot)**: if `X : Set (α → 𝕜)` is closed under `0`, `+`,
`•`, and uniform convergence on `α`, `u : α → H` is norm-bounded, `span 𝕜 (range v)` is dense in
`H`, and `(fun x ↦ ⟪u x, v y⟫_𝕜) ∈ X` for every `y`, then `(fun x ↦ ⟪u x, h⟫_𝕜) ∈ X` for every
`h : H`. -/
theorem inner_left_mem_of_dense_span
    {α β 𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    {u : α → H} {v : β → H} {M : ℝ} (hu : ∀ x, ‖u x‖ ≤ M)
    (hv_dense : Dense (Submodule.span 𝕜 (Set.range v) : Set H))
    {X : Set (α → 𝕜)}
    (hX0 : (0 : α → 𝕜) ∈ X) (hXadd : ∀ f ∈ X, ∀ g ∈ X, f + g ∈ X)
    (hXsmul : ∀ (c : 𝕜) f, f ∈ X → c • f ∈ X)
    (hXunif : ∀ (f : ℕ → α → 𝕜) (g : α → 𝕜),
      (∀ n, f n ∈ X) → TendstoUniformly f g atTop → g ∈ X)
    (huv : ∀ y, (fun x ↦ ⟪u x, v y⟫_𝕜) ∈ X) (h : H) :
    (fun x ↦ ⟪u x, h⟫_𝕜) ∈ X :=
  mem_of_dense_span_linear_sub_bound (fun x z ↦ ⟪u x, z⟫_𝕜) (id : 𝕜 → 𝕜)
    (fun x ↦ inner_zero_right (u x)) (fun x a b ↦ inner_add_right (u x) a b)
    (fun x a b ↦ (inner_sub_right (u x) a b).symm) (fun c x a ↦ inner_smul_right (u x) a c)
    (fun x z ↦ (norm_inner_le_norm (u x) z).trans (mul_le_mul_of_nonneg_right (hu x)
      (norm_nonneg z)))
    hv_dense hX0 hXadd hXsmul hXunif huv h

/-- **Closed-subspace lifting lemma (right slot)**: if `Y : Set (β → 𝕜)` is closed under `0`, `+`,
`•`, and uniform convergence on `β`, `v : β → H` is norm-bounded, `span 𝕜 (range u)` is dense in
`H`, and `(fun y ↦ ⟪u x, v y⟫_𝕜) ∈ Y` for every `x`, then `(fun y ↦ ⟪h, v y⟫_𝕜) ∈ Y` for every
`h : H`. -/
theorem inner_right_mem_of_dense_span
    {α β 𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    {u : α → H} {v : β → H} {M : ℝ} (hv : ∀ y, ‖v y‖ ≤ M)
    (hu_dense : Dense (Submodule.span 𝕜 (Set.range u) : Set H))
    {Y : Set (β → 𝕜)}
    (hY0 : (0 : β → 𝕜) ∈ Y) (hYadd : ∀ f ∈ Y, ∀ g ∈ Y, f + g ∈ Y)
    (hYsmul : ∀ (c : 𝕜) f, f ∈ Y → c • f ∈ Y)
    (hYunif : ∀ (f : ℕ → β → 𝕜) (g : β → 𝕜),
      (∀ n, f n ∈ Y) → TendstoUniformly f g atTop → g ∈ Y)
    (huv : ∀ x, (fun y ↦ ⟪u x, v y⟫_𝕜) ∈ Y) (h : H) :
    (fun y ↦ ⟪h, v y⟫_𝕜) ∈ Y :=
  mem_of_dense_span_linear_sub_bound (fun y z ↦ ⟪z, v y⟫_𝕜) (starRingEnd 𝕜)
    (fun y ↦ inner_zero_left (v y)) (fun y a b ↦ inner_add_left a b (v y))
    (fun y a b ↦ (inner_sub_left a b (v y)).symm) (fun c y a ↦ inner_smul_left a (v y) c)
    (fun y z ↦ (norm_inner_le_norm z (v y)).trans
      ((mul_le_mul_of_nonneg_left (hv y) (norm_nonneg z)).trans_eq (mul_comm _ _)))
    hu_dense hY0 hYadd hYsmul hYunif huv h

/-- Countable ONB / Haagerup series expansion preserving membership in uniformly closed subspaces
`X ⊆ (α → ℂ)` and `Y ⊆ (β → ℂ)`. -/
theorem exists_nat_series_mem_of_hilbert_inner_eq
    {α β H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {u : α → H} {v : β → H} {M₁ M₂ : ℝ}
    (hu : ∀ x, ‖u x‖ ≤ M₁) (hv : ∀ y, ‖v y‖ ≤ M₂)
    (hu_dense : Dense (Submodule.span ℂ (Set.range u) : Set H))
    (hv_dense : Dense (Submodule.span ℂ (Set.range v) : Set H))
    {X : Set (α → ℂ)} {Y : Set (β → ℂ)}
    (hX0 : (0 : α → ℂ) ∈ X) (hXadd : ∀ f ∈ X, ∀ g ∈ X, f + g ∈ X)
    (hXsmul : ∀ (c : ℂ) f, f ∈ X → c • f ∈ X)
    (hXunif : ∀ (f : ℕ → α → ℂ) (g : α → ℂ),
      (∀ n, f n ∈ X) → TendstoUniformly f g atTop → g ∈ X)
    (hY0 : (0 : β → ℂ) ∈ Y) (hYadd : ∀ f ∈ Y, ∀ g ∈ Y, f + g ∈ Y)
    (hYsmul : ∀ (c : ℂ) f, f ∈ Y → c • f ∈ Y)
    (hYunif : ∀ (f : ℕ → β → ℂ) (g : β → ℂ),
      (∀ n, f n ∈ Y) → TendstoUniformly f g atTop → g ∈ Y)
    (huvX : ∀ y, (fun x ↦ ⟪u x, v y⟫_ℂ) ∈ X)
    (huvY : ∀ x, (fun y ↦ ⟪u x, v y⟫_ℂ) ∈ Y) :
    ∃ (φ : ℕ → α → ℂ) (ψ : ℕ → β → ℂ),
      (∀ n, φ n ∈ X ∧ ψ n ∈ Y) ∧
      (∀ x y, HasSum (fun n ↦ φ n x * ψ n y) ⟪u x, v y⟫_ℂ) ∧
      (∀ x, HasSum (fun n ↦ ‖φ n x‖ ^ 2) (‖u x‖ ^ 2)) ∧
      (∀ y, HasSum (fun n ↦ ‖ψ n y‖ ^ 2) (‖v y‖ ^ 2)) := by
  obtain ⟨φ, ψ, e, hφ_eq, hψ_eq, -, -, hsum, hφ_sum, hψ_sum⟩ :=
    exists_nat_series_of_hilbert_inner_eq u v
  refine ⟨φ, ψ, fun n ↦ ⟨?_, ?_⟩, hsum, hφ_sum, hψ_sum⟩
  · rw [show φ n = fun x ↦ ⟪u x, e n⟫_ℂ from funext (hφ_eq n)]
    exact inner_left_mem_of_dense_span hu hv_dense hX0 hXadd hXsmul hXunif huvX (e n)
  · rw [show ψ n = fun y ↦ ⟪e n, v y⟫_ℂ from funext (hψ_eq n)]
    exact inner_right_mem_of_dense_span hv hu_dense hY0 hYadd hYsmul hYunif huvY (e n)

/-- Combined Aleksandrov--Peller realization and countable Haagerup series expansion in uniformly
closed subspaces. -/
theorem exists_nat_series_of_separatelyContinuous_mem
    {α β H : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hsep : TopologicalSpace.SeparableSpace α ∨ TopologicalSpace.SeparableSpace β)
    {Φ : α → β → ℂ} {u : α → H} {v : β → H} {C : ℝ}
    (hΦ₁ : ∀ y, Continuous fun x ↦ Φ x y) (hΦ₂ : ∀ x, Continuous fun y ↦ Φ x y)
    (hΦ_eq : ∀ x y, Φ x y = ⟪u x, v y⟫_ℂ)
    (hu : ∀ x, ‖u x‖ ^ 2 ≤ C) (hv : ∀ y, ‖v y‖ ^ 2 ≤ C)
    {X : Set (α → ℂ)} {Y : Set (β → ℂ)}
    (hX0 : (0 : α → ℂ) ∈ X) (hXadd : ∀ f ∈ X, ∀ g ∈ X, f + g ∈ X)
    (hXsmul : ∀ (c : ℂ) f, f ∈ X → c • f ∈ X)
    (hXunif : ∀ (f : ℕ → α → ℂ) (g : α → ℂ),
      (∀ n, f n ∈ X) → TendstoUniformly f g atTop → g ∈ X)
    (hY0 : (0 : β → ℂ) ∈ Y) (hYadd : ∀ f ∈ Y, ∀ g ∈ Y, f + g ∈ Y)
    (hYsmul : ∀ (c : ℂ) f, f ∈ Y → c • f ∈ Y)
    (hYunif : ∀ (f : ℕ → β → ℂ) (g : β → ℂ),
      (∀ n, f n ∈ Y) → TendstoUniformly f g atTop → g ∈ Y)
    (hΦX : ∀ y, (fun x ↦ Φ x y) ∈ X) (hΦY : ∀ x, (fun y ↦ Φ x y) ∈ Y) :
    ∃ (φ : ℕ → α → ℂ) (ψ : ℕ → β → ℂ),
      (∀ n, φ n ∈ X ∧ ψ n ∈ Y) ∧
      (∀ x y, HasSum (fun n ↦ φ n x * ψ n y) (Φ x y)) ∧
      (∀ x, ∃ s₁ ≤ C, HasSum (fun n ↦ ‖φ n x‖ ^ 2) s₁) ∧
      (∀ y, ∃ s₂ ≤ C, HasSum (fun n ↦ ‖ψ n y‖ ^ 2) s₂) := by
  obtain ⟨H', u', v', hH'_closed, hΦ', hu', hv', _, _, hu'_dense, hv'_dense, hsα, hsβ⟩ :=
    exists_weaklyContinuous_dense_inner_eq hΦ₁ hΦ₂ hΦ_eq hu hv
  have hH'_complete : CompleteSpace H' := hH'_closed.completeSpace_coe
  have hH'_sep : TopologicalSpace.SeparableSpace H' := hsep.elim hsα hsβ
  have hu'_bound : ∀ x, ‖u' x‖ ≤ √(max C 0) := fun x ↦
    Real.le_sqrt_of_sq_le ((hu' x).trans (le_max_left C 0))
  have hv'_bound : ∀ y, ‖v' y‖ ≤ √(max C 0) := fun y ↦
    Real.le_sqrt_of_sq_le ((hv' y).trans (le_max_left C 0))
  obtain ⟨φ, ψ, hmem, hsum, hφ_sum, hψ_sum⟩ :=
    exists_nat_series_mem_of_hilbert_inner_eq hu'_bound hv'_bound hu'_dense hv'_dense
      hX0 hXadd hXsmul hXunif hY0 hYadd hYsmul hYunif
      (fun y ↦ by simpa only [← hΦ'] using hΦX y) (fun x ↦ by simpa only [← hΦ'] using hΦY x)
  exact ⟨φ, ψ, hmem, fun x y ↦ hΦ' x y ▸ hsum x y,
    fun x ↦ ⟨‖u' x‖ ^ 2, hu' x, hφ_sum x⟩, fun y ↦ ⟨‖v' y‖ ^ 2, hv' y, hψ_sum y⟩⟩

end CountableExpansion

/-! ### Positive and Negative Witnesses -/

section Witnesses

private lemma inner_unbounded_basis_geom :
    let H := lp (fun _ : ℕ ↦ ℂ) 2
    ∃ h : H, ∀ n : ℕ, ⟪(2 : ℂ) ^ n • lp.single 2 n (1 : ℂ), h⟫_ℂ = 1 := by
  intro H
  have hmem : Memℓp (fun k : ℕ ↦ ((2 : ℂ)⁻¹) ^ k) 2 :=
    Memℓp.of_norm_le_geometric (r := (2 : ℝ)⁻¹) (C := 1) (by norm_num) (by norm_num)
      (fun k ↦ by simp [norm_pow]) (by norm_num)
  refine ⟨⟨fun k ↦ ((2 : ℂ)⁻¹) ^ k, hmem⟩, fun n ↦ ?_⟩
  rw [inner_smul_left, lp.inner_single_left]
  change starRingEnd ℂ ((2 : ℂ) ^ n) * ⟪(1 : ℂ), ((2 : ℂ)⁻¹) ^ n⟫_ℂ = 1
  simp only [RCLike.inner_apply, starRingEnd_apply, star_one, mul_one, star_pow, star_ofNat]
  rw [← mul_pow]; norm_num

/-- Positive witness on `EuclideanSpace ℂ (Fin 3)`: an ambient rank-one kernel
`Φ x y = ⟪u x, v y⟫_ℂ` where `u` carries an orthogonal component in coordinate `2` projects down
to a proper `1`-dimensional closed subspace `H' < ⊤`. -/
theorem witness_rankOne_subspace_reduction_finThree :
    let u : ℝ → EuclideanSpace ℂ (Fin 3) := fun x ↦
      WithLp.toLp 2 ![((Real.cos x : ℂ)), 0, (Real.sin x : ℂ)]
    let v : ℝ → EuclideanSpace ℂ (Fin 3) := fun y ↦
      WithLp.toLp 2 ![((Real.cos y : ℂ)), 0, 0]
    let Φ : ℝ → ℝ → ℂ := fun x y ↦ ⟪u x, v y⟫_ℂ
    ∃ (H' : Submodule ℂ (EuclideanSpace ℂ (Fin 3))) (u' : ℝ → H') (v' : ℝ → H'),
      H' < ⊤ ∧ IsClosed (H' : Set (EuclideanSpace ℂ (Fin 3))) ∧
      (∀ x y, Φ x y = ⟪u' x, v' y⟫_ℂ) ∧ (∀ x, ‖u' x‖ ^ 2 ≤ 1) ∧ (∀ y, ‖v' y‖ ^ 2 ≤ 1) ∧
      Continuous (fun x ↦ toWeakSpace ℂ H' (u' x)) ∧
      Continuous (fun y ↦ toWeakSpace ℂ H' (v' y)) ∧
      Dense (Submodule.span ℂ (Set.range u') : Set H') ∧
      Dense (Submodule.span ℂ (Set.range v') : Set H') ∧
      TopologicalSpace.SeparableSpace H' := by
  intro u v Φ
  have hu_norm : ∀ x, ‖u x‖ ^ 2 ≤ 1 := fun x ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    dsimp only [u, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, Real.cos_sq_add_sin_sq, le_refl]
  have hv_norm : ∀ y, ‖v y‖ ^ 2 ≤ 1 := fun y ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    dsimp only [v, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, Real.cos_sq_le_one]
  have hΦ_eq : ∀ x y, Φ x y = (Real.cos x : ℂ) * (Real.cos y : ℂ) := fun x y ↦ by
    simp only [Φ, u, v, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_three, dotProduct,
      Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      RCLike.star_def, Complex.conj_ofReal]
    ring
  have hΦ₁ : ∀ y, Continuous fun x ↦ Φ x y := fun y ↦ by
    simp_rw [hΦ_eq]; exact (Complex.continuous_ofReal.comp Real.continuous_cos).mul continuous_const
  have hΦ₂ : ∀ x, Continuous fun y ↦ Φ x y := fun x ↦ by
    simp_rw [hΦ_eq]; exact continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_cos)
  obtain ⟨H', u', v', hH'_closed, hΦ'_eq, hu', hv', huc, hvc, hud, hvd, hsα, -⟩ :=
    exists_weaklyContinuous_dense_inner_eq hΦ₁ hΦ₂ (fun _ _ ↦ rfl) hu_norm hv_norm
  have hH'_lt : H' < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun htop ↦ ?_
    have hv'_collinear : ∀ y : ℝ, v' y = (Real.cos y : ℂ) • v' 0 := fun y ↦ by
      have horth : ∀ x : ℝ, ⟪u' x, (Real.cos y : ℂ) • v' 0 - v' y⟫_ℂ = 0 := fun x ↦ by
        rw [inner_sub_right, inner_smul_right, ← hΦ'_eq x 0, ← hΦ'_eq x y, hΦ_eq x 0, hΦ_eq x y,
          Real.cos_zero, Complex.ofReal_one, mul_one, mul_comm, sub_self]
      exact (sub_eq_zero.mp (hud.eq_zero_of_inner_right ℂ fun _ hz ↦
        inner_eq_zero_of_span_range horth hz)).symm
    have htop_le : (⊤ : Submodule ℂ H') ≤ ℂ ∙ v' 0 := by
      rw [← SetLike.coe_subset_coe, Submodule.top_coe, ← hvd.closure_eq]
      refine (Submodule.isClosed_of_finiteDimensional _).closure_subset_iff.mpr
        (Submodule.span_le.mpr ?_)
      rintro _ ⟨y, rfl⟩; rw [hv'_collinear y]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    have hfin_le : Module.finrank ℂ H' ≤ 1 := by
      have h1 : Module.finrank ℂ H' ≤ Module.finrank ℂ (ℂ ∙ v' 0) := by
        rw [← finrank_top ℂ H']; exact Submodule.finrank_mono htop_le
      by_cases hv0 : v' 0 = 0
      · rw [hv0, Submodule.span_zero_singleton, finrank_bot] at h1; omega
      · rw [finrank_span_singleton hv0] at h1; exact h1
    have hfin_three : Module.finrank ℂ H' = 3 := by
      rw [htop, finrank_top]; exact finrank_euclideanSpace_fin
    omega
  exact ⟨H', u', v', hH'_lt, hH'_closed, hΦ'_eq, hu', hv', huc, hvc, hud, hvd, hsα inferInstance⟩

/-- Positive and negative sharpness witness on `OnePoint ℕ` and `ℓ²(ℕ, ℂ)`: the kernel
`Φ x y = ⟪u₀ x, u₀ y⟫_ℂ` (`u₀ n = lp.single 2 n 1`, `u₀ ∞ = 0`) is separately continuous and
bounded, so it admits a separable weakly continuous dense realization, yet **no** dense bounded
realization `(H', u', v')` can have norm-continuous `u'` or norm-continuous `v'`. -/
theorem witness_onePointNat_separatelyContinuous_weak_not_norm :
    let u₀ : OnePoint ℕ → lp (fun _ : ℕ ↦ ℂ) 2 :=
      fun x ↦ x.elim 0 fun n ↦ lp.single 2 n (1 : ℂ)
    let Φ : OnePoint ℕ → OnePoint ℕ → ℂ := fun x y ↦ ⟪u₀ x, u₀ y⟫_ℂ
    (∀ y, Continuous fun x ↦ Φ x y) ∧ (∀ x, Continuous fun y ↦ Φ x y) ∧
    ¬ Continuous (Function.uncurry Φ) ∧
    (∃ (H' : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) (u' v' : OnePoint ℕ → H'),
      IsClosed (H' : Set (lp (fun _ : ℕ ↦ ℂ) 2)) ∧ (∀ x y, Φ x y = ⟪u' x, v' y⟫_ℂ) ∧
      Continuous (fun x ↦ toWeakSpace ℂ H' (u' x)) ∧
      Continuous (fun y ↦ toWeakSpace ℂ H' (v' y)) ∧
      Dense (Submodule.span ℂ (Set.range u') : Set H') ∧
      Dense (Submodule.span ℂ (Set.range v') : Set H') ∧ TopologicalSpace.SeparableSpace H') ∧
    (∀ (H' : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) (u' v' : OnePoint ℕ → H'),
      IsClosed (H' : Set (lp (fun _ : ℕ ↦ ℂ) 2)) → (∀ x y, Φ x y = ⟪u' x, v' y⟫_ℂ) →
      (∀ x, ‖u' x‖ ^ 2 ≤ 1) → (∀ y, ‖v' y‖ ^ 2 ≤ 1) →
      Dense (Submodule.span ℂ (Set.range u') : Set H') →
      Dense (Submodule.span ℂ (Set.range v') : Set H') →
      ¬ Continuous u' ∧ ¬ Continuous v') := by
  intro u₀ Φ
  have hΦ_coe (m n : ℕ) : Φ (m : OnePoint ℕ) (n : OnePoint ℕ) = if m = n then 1 else 0 := by
    simp only [Φ, u₀, OnePoint.elim_some, lp.inner_single_left, lp.single_apply,
      Pi.single_apply, eq_comm]
    split_ifs <;> simp
  have hΦ_symm (x y : OnePoint ℕ) : Φ x y = Φ y x := by
    cases x <;> cases y <;>
      simp [Φ, u₀, inner_zero_left, inner_zero_right, lp.inner_single_left, lp.single_apply,
        Pi.single_apply, eq_comm]
  have hΦ_il (y : OnePoint ℕ) : Φ OnePoint.infty y = 0 := by simp [Φ, u₀, inner_zero_left]
  have hΦ₁ : ∀ y, Continuous fun x ↦ Φ x y := fun y ↦ by
    rw [OnePoint.continuous_iff_from_nat]
    refine y.rec (by simp [hΦ_symm, hΦ_il]) fun m ↦ ?_
    rw [hΦ_il]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (m + 1)] with n hn
    have hne : n ≠ m := by omega
    simp [hΦ_coe, hne]
  have hΦ₂ : ∀ x, Continuous fun y ↦ Φ x y := fun x ↦ by
    simpa only [hΦ_symm x] using hΦ₁ x
  have hnot_joint : ¬ Continuous (Function.uncurry Φ) := fun hjoint ↦ by
    have hdiag : Continuous fun x : OnePoint ℕ ↦ Φ x x :=
      hjoint.comp (continuous_id.prodMk continuous_id)
    rw [OnePoint.continuous_iff_from_nat] at hdiag
    have hev : (fun n : ℕ ↦ Φ n n) = fun _ ↦ (1 : ℂ) := funext fun n ↦ by simp [hΦ_coe]
    rw [hev, hΦ_il] at hdiag
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hdiag)
  have hu₀_norm : ∀ x, ‖u₀ x‖ ^ 2 ≤ 1 := fun x ↦
    x.rec (by simp [u₀]) fun n ↦ by simp [u₀, lp.norm_single]
  have hsep_onePoint : TopologicalSpace.SeparableSpace (OnePoint ℕ) := by
    have : Countable (OnePoint ℕ) := inferInstanceAs (Countable (Option ℕ)); infer_instance
  obtain ⟨H', u', v', hclosed, h_eq, -, -, huc, hvc, hud, hvd, hsα, -⟩ :=
    exists_weaklyContinuous_dense_inner_eq hΦ₁ hΦ₂ (fun _ _ ↦ rfl) hu₀_norm hu₀_norm
  refine ⟨hΦ₁, hΦ₂, hnot_joint,
    ⟨H', u', v', hclosed, h_eq, huc, hvc, hud, hvd, hsα hsep_onePoint⟩, ?_⟩
  intro H₁ u₁ v₁ _ h_eq₁ hu₁_sq hv₁_sq hud₁ hvd₁
  have hu₁_le (x : OnePoint ℕ) : ‖u₁ x‖ ≤ 1 :=
    (Real.le_sqrt_of_sq_le (hu₁_sq x)).trans_eq Real.sqrt_one
  have hv₁_le (y : OnePoint ℕ) : ‖v₁ y‖ ≤ 1 :=
    (Real.le_sqrt_of_sq_le (hv₁_sq y)).trans_eq Real.sqrt_one
  have hu₁_infty : u₁ OnePoint.infty = 0 := hvd₁.eq_zero_of_inner_left ℂ fun _ hw ↦
    inner_right_eq_zero_of_span_range (fun y ↦ by rw [← h_eq₁ OnePoint.infty y, hΦ_il]) hw
  have hv₁_infty : v₁ OnePoint.infty = 0 := hud₁.eq_zero_of_inner_right ℂ fun _ hw ↦
    inner_eq_zero_of_span_range (fun x ↦ by rw [← h_eq₁ x OnePoint.infty, hΦ_symm, hΦ_il]) hw
  have hnorm_one (n : ℕ) : ‖u₁ n‖ = 1 ∧ ‖v₁ n‖ = 1 := by
    have h1 : (1 : ℝ) ≤ ‖u₁ n‖ * ‖v₁ n‖ :=
      (by simp [← h_eq₁ n n, hΦ_coe] : ‖⟪u₁ n, v₁ n⟫_ℂ‖ = 1) ▸ norm_inner_le_norm (u₁ n) (v₁ n)
    have h2 : ‖u₁ n‖ * ‖v₁ n‖ ≤ ‖u₁ n‖ * 1 := mul_le_mul_of_nonneg_left (hv₁_le n) (norm_nonneg _)
    have h3 : ‖u₁ n‖ * ‖v₁ n‖ ≤ 1 * ‖v₁ n‖ := mul_le_mul_of_nonneg_right (hu₁_le n) (norm_nonneg _)
    exact ⟨by linarith [hu₁_le n], by linarith [hv₁_le n]⟩
  refine ⟨fun hcu ↦ ?_, fun hcv ↦ ?_⟩
  · have hnorm := (OnePoint.continuous_iff_from_nat _ |>.mp hcu).norm
    simp_rw [fun n ↦ (hnorm_one n).1, hu₁_infty, norm_zero] at hnorm
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hnorm)
  · have hnorm := (OnePoint.continuous_iff_from_nat _ |>.mp hcv).norm
    simp_rw [fun n ↦ (hnorm_one n).2, hv₁_infty, norm_zero] at hnorm
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hnorm)

/-- Negative witness for Aleksandrov--Peller realization: without separate continuity of `Φ`, a
bounded kernel `Φ x y = ⟪u x, v y⟫_ℂ` on `ℝ × ℝ` admits no representation with weakly continuous
`u'` into any closed subspace `H'`. -/
theorem witness_not_separatelyContinuous_no_weakContinuous_realization :
    let u : ℝ → ℂ := fun x ↦ if x = 0 then 1 else 0
    let v : ℝ → ℂ := fun _ ↦ 1
    let Φ : ℝ → ℝ → ℂ := fun x y ↦ ⟪u x, v y⟫_ℂ
    (∀ x, ‖u x‖ ^ 2 ≤ 1) ∧ (∀ y, ‖v y‖ ^ 2 ≤ 1) ∧
    ¬ ∃ (H' : Submodule ℂ ℂ) (u' v' : ℝ → H'),
      IsClosed (H' : Set ℂ) ∧ (∀ x y, Φ x y = ⟪u' x, v' y⟫_ℂ) ∧
      Continuous (fun x ↦ toWeakSpace ℂ H' (u' x)) := by
  intro u v Φ
  refine ⟨fun x ↦ by by_cases hx : x = 0 <;> simp [u, hx], fun y ↦ by simp [v], ?_⟩
  rintro ⟨H', u', v', hclosed, heq, hu'c⟩
  have hcomplete : CompleteSpace H' := hclosed.completeSpace_coe
  have hcont : Continuous fun x : ℝ ↦ Φ x 0 := by
    rw [show (fun x : ℝ ↦ Φ x 0) = fun x ↦ ⟪u' x, v' 0⟫_ℂ from funext fun x ↦ heq x 0]
    exact (continuous_toWeakSpace_iff_forall_inner_left.mp hu'c) (v' 0)
  have hlim : Tendsto (fun n : ℕ ↦ Φ (1 / ((n : ℝ) + 1)) 0) atTop (𝓝 (Φ 0 0)) :=
    hcont.continuousAt.tendsto.comp (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0)))
  have hzero : (fun n : ℕ ↦ Φ (1 / ((n : ℝ) + 1)) 0) = fun _ ↦ (0 : ℂ) := funext fun n ↦ by
    have hne : (n : ℝ) + 1 ≠ 0 := by positivity
    simp [Φ, u, v, hne]
  have hone : Φ 0 0 = 1 := by simp [Φ, u, v]
  rw [hzero, hone] at hlim
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hlim)

/-- Negative witness for weak-limit boundary extension: without the uniform norm bound, a
sequence `u : ℕ → ℓ²(ℕ, ℂ)` can converge weakly on a dense spanning set `S` while admitting no
weak limit in `ℓ²(ℕ, ℂ)`. -/
theorem witness_unbounded_no_weakLimit_of_dense_span :
    let H := lp (fun _ : ℕ ↦ ℂ) 2
    let S : Set H := Set.range fun k : ℕ ↦ lp.single 2 k (1 : ℂ)
    let u : ℕ → H := fun n ↦ (2 : ℂ) ^ n • lp.single 2 n (1 : ℂ)
    Dense (Submodule.span ℂ S : Set H) ∧
    (∀ s ∈ S, Tendsto (fun n ↦ ⟪u n, s⟫_ℂ) atTop (𝓝 0)) ∧
    ¬ ∃ u₀ : H, ∀ h : H, Tendsto (fun n ↦ ⟪u n, h⟫_ℂ) atTop (𝓝 ⟪u₀, h⟫_ℂ) := by
  intro H S u
  let b : HilbertBasis ℕ ℂ H := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ H)
  have hb_range : Set.range b = S := Set.ext fun x ↦
    ⟨fun ⟨k, hk⟩ ↦ ⟨k, hk ▸ HilbertBasis.repr_symm_single b k⟩,
      fun ⟨k, hk⟩ ↦ ⟨k, hk ▸ (HilbertBasis.repr_symm_single b k).symm⟩⟩
  have hS_dense : Dense (Submodule.span ℂ S : Set H) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top, ← hb_range]; exact b.dense_span
  have hS_conv : ∀ s ∈ S, Tendsto (fun n ↦ ⟪u n, s⟫_ℂ) atTop (𝓝 0) := by
    rintro _ ⟨k, rfl⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (k + 1)] with n hn
    have hne : n ≠ k := by omega
    rw [show u n = (2 : ℂ) ^ n • lp.single 2 n (1 : ℂ) from rfl, inner_smul_left,
      lp.inner_single_left, lp.single_apply, Pi.single_eq_of_ne hne, inner_zero_right, mul_zero]
  refine ⟨hS_dense, hS_conv, ?_⟩
  rintro ⟨u₀, hu₀⟩
  have hu₀_zero : u₀ = 0 := hS_dense.eq_zero_of_inner_left ℂ fun _ hw ↦
    inner_right_eq_zero_of_span_range
      (fun k ↦ tendsto_nhds_unique (hu₀ _) (hS_conv _ ⟨k, rfl⟩)) hw
  obtain ⟨h, hh⟩ := inner_unbounded_basis_geom
  have hlim_one : Tendsto (fun n ↦ ⟪u n, h⟫_ℂ) atTop (𝓝 1) :=
    (tendsto_const_nhds (x := (1 : ℂ))).congr fun n ↦ (hh n).symm
  have hlim_zero : Tendsto (fun n ↦ ⟪u n, h⟫_ℂ) atTop (𝓝 0) := by
    simpa only [hu₀_zero, inner_zero_left] using hu₀ h
  exact one_ne_zero (tendsto_nhds_unique hlim_one hlim_zero)

/-- Negative witness for closed-subspace lifting: without the uniform norm bound on `u`, the
linearly closed and uniformly closed subspace `c₀(ℕ)` can contain `(fun n ↦ ⟪u n, v m⟫_ℂ)` for a
spanning sequence `v` while failing to contain `(fun n ↦ ⟪u n, h⟫_ℂ)` for some `h ∈ H`. -/
theorem witness_unbounded_not_mem_c0_of_dense_span :
    let H := lp (fun _ : ℕ ↦ ℂ) 2
    let u : ℕ → H := fun n ↦ (2 : ℂ) ^ n • lp.single 2 n (1 : ℂ)
    let v : ℕ → H := fun m ↦ lp.single 2 m (1 : ℂ)
    let X : Set (ℕ → ℂ) := {f : ℕ → ℂ | Tendsto f atTop (𝓝 0)}
    ((0 : ℕ → ℂ) ∈ X) ∧ (∀ f ∈ X, ∀ g ∈ X, f + g ∈ X) ∧
    (∀ (c : ℂ) f, f ∈ X → c • f ∈ X) ∧
    (∀ (f : ℕ → ℕ → ℂ) (g : ℕ → ℂ), (∀ k, f k ∈ X) → TendstoUniformly f g atTop → g ∈ X) ∧
    Dense (Submodule.span ℂ (Set.range v) : Set H) ∧
    (∀ m, (fun n ↦ ⟪u n, v m⟫_ℂ) ∈ X) ∧
    ∃ h : H, (fun n ↦ ⟪u n, h⟫_ℂ) ∉ X := by
  intro H u v X
  refine ⟨tendsto_const_nhds,
    fun f hf g hg ↦ (by simpa only [add_zero] using hf.add hg :
      Tendsto (fun n ↦ f n + g n) atTop (𝓝 0)),
    fun c f hf ↦ (by simpa only [smul_zero] using hf.const_smul c :
      Tendsto (fun n ↦ c • f n) atTop (𝓝 0)),
    fun f g hf hfg ↦ ?_, witness_unbounded_no_weakLimit_of_dense_span.1,
    fun m ↦ witness_unbounded_no_weakLimit_of_dense_span.2.1 (v m) ⟨m, rfl⟩, ?_⟩
  · rw [Set.mem_ofPred_eq, Metric.tendsto_atTop]
    intro ε hε
    rw [Metric.tendstoUniformly_iff] at hfg
    obtain ⟨k, hk⟩ := (hfg (ε / 2) (half_pos hε)).exists
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hf k) (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    calc dist (g n) 0 ≤ dist (g n) (f k n) + dist (f k n) 0 := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (hk n) (hN n hn)
      _ = ε := add_halves ε
  · obtain ⟨h, hh⟩ := inner_unbounded_basis_geom
    refine ⟨h, fun hhX ↦ ?_⟩
    have hlim_one : Tendsto (fun n ↦ ⟪u n, h⟫_ℂ) atTop (𝓝 1) :=
      (tendsto_const_nhds (x := (1 : ℂ))).congr fun n ↦ (hh n).symm
    exact one_ne_zero (tendsto_nhds_unique hlim_one hhX)

/-- Negative witness for countable ONB expansion: on the non-separable Hilbert space
`ℓ²(Set ℕ, ℂ)`, no `ℕ`-indexed sequence `e : ℕ → ℓ²(Set ℕ, ℂ)` can satisfy the Parseval identity
for all vectors. -/
theorem witness_nonseparable_lp_setNat_no_nat_parseval :
    ¬ ∃ e : ℕ → lp (fun _ : Set ℕ ↦ ℂ) 2,
      ∀ x : lp (fun _ : Set ℕ ↦ ℂ) 2, HasSum (fun n ↦ ‖⟪x, e n⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
  rintro ⟨e, he⟩
  have hsupp_count (n : ℕ) : {s : Set ℕ | e n s ≠ 0}.Countable := by
    have hs : Summable fun s : Set ℕ ↦ ‖e n s‖ ^ (2 : ℝ≥0∞).toReal :=
      (lp.memℓp (e n)).summable (by norm_num)
    exact hs.countable_support.mono fun s hs_ne ↦ by simpa [Function.mem_support] using hs_ne
  have hne_univ : (⋃ n : ℕ, {s : Set ℕ | e n s ≠ 0}) ≠ Set.univ := fun huniv ↦ by
    have : Countable (Set ℕ) :=
      Set.countable_univ_iff.mp (huniv ▸ Set.countable_iUnion hsupp_count)
    obtain ⟨f, hf⟩ := Countable.exists_injective_nat (Set ℕ)
    exact Function.cantor_surjective _ (Function.invFun_surjective hf)
  obtain ⟨s, hs⟩ := Set.ne_univ_iff_exists_notMem _ |>.mp hne_univ
  have he_zero (n : ℕ) : e n s = 0 := by_contra fun hne ↦ hs (Set.mem_iUnion.mpr ⟨n, hne⟩)
  let x : lp (fun _ : Set ℕ ↦ ℂ) 2 := lp.single 2 s (1 : ℂ)
  have hsum := he x
  have hzero (n : ℕ) : ‖⟪x, e n⟫_ℂ‖ ^ 2 = 0 := by simp [x, lp.inner_single_left, he_zero n]
  have hxnorm : ‖x‖ ^ 2 = 1 := by simp [x, lp.norm_single]
  simp_rw [hzero, hxnorm] at hsum
  exact one_ne_zero (hsum.unique hasSum_zero)

end Witnesses

end InnerProductSpace
