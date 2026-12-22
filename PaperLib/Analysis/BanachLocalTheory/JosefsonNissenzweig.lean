module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Dual
import PaperLib.Analysis.Normed.L1BlockStabilization
import PaperLib.Analysis.Normed.PointwiseDichotomy
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.RCLike.Extend
import Mathlib.Analysis.Normed.Module.RieszLemma
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Compactness.Compact

/-!
# The Josefson–Nissenzweig Theorem

This module proves the Josefson–Nissenzweig theorem under standard Lean axioms: every
infinite-dimensional Banach space over `ℝ` or `ℂ` admits a weak*-null sequence of norm-one
continuous linear functionals.

## Main declarations

- `NormedSpace.IsWeakStarNullUnitDualSeq`: predicate for a sequence `(f n)` in `StrongDual 𝕜 E`
  with `‖f n‖ = 1` for all `n` and `f n x → 0` for every `x : E`.
- `NormedSpace.exists_isWeakStarNullUnitDualSeq_of_separableSpace`: unconditional proof under
  standard Lean axioms for every infinite-dimensional separable normed space.
- `NormedSpace.not_exists_isWeakStarNullUnitDualSeq_of_finiteDimensional` and
  `NormedSpace.not_exists_isWeakStarNullUnitDualSeq_euclidean_fin_two`: unconditional sharpness
  witnesses under standard Lean axioms showing that infinite-dimensionality cannot be dropped.
- `NormedSpace.josefson_nissenzweig`: the full Josefson–Nissenzweig theorem for arbitrary
  infinite-dimensional Banach spaces over `ℝ` or `ℂ`, proved unconditionally under standard Lean
  axioms via Rosenthal's pointwise-convergence vs. Boolean-independence dichotomy
  (`PaperLib.Analysis.Normed.PointwiseDichotomy`), `ℓ¹`-block asymptotic-norm stabilization,
  dyadic Rademacher blocks (`PaperLib.Analysis.Normed.L1BlockStabilization`), and Bessel's
  inequality for ultrafilter weak* limits.

## References

- B. Josefson, *Weak sequential convergence in the dual of a Banach space does not imply norm
  convergence*, Ark. Mat. 13 (1975), 79–89.
- A. Nissenzweig, *$w^*$ sequential convergence*, Israel J. Math. 22 (1975), 266–272.
- H. P. Rosenthal, *A characterization of Banach spaces containing `ℓ¹`*, Proc. Nat. Acad. Sci.
  U.S.A. 71 (1974), 2411–2413.
* Damian Sobota, *A small remark on small-dimensional normed barrelled spaces*, arXiv:2511.13355
  (2026) (source licensed under CC BY 4.0).
-/

open Filter Topology PaperLib.NormedSpace

universe u v

namespace NormedSpace

public section

/-- A sequence `f : ℕ → StrongDual 𝕜 E` is a weak*-null unit dual sequence if each functional has
operator norm `1` and converges pointwise to `0` on `E`. -/
def IsWeakStarNullUnitDualSeq
    {𝕜 : Type*} {E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (f : ℕ → StrongDual 𝕜 E) : Prop :=
  (∀ n : ℕ, ‖f n‖ = 1) ∧ ∀ x : E, Tendsto (fun n ↦ f n x) atTop (𝓝 0)

/-- Definitional unfolding of `IsWeakStarNullUnitDualSeq`. -/
theorem isWeakStarNullUnitDualSeq_def
    {𝕜 : Type*} {E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {f : ℕ → StrongDual 𝕜 E} :
    IsWeakStarNullUnitDualSeq f =
      ((∀ n : ℕ, ‖f n‖ = 1) ∧ ∀ x : E, Tendsto (fun n ↦ f n x) atTop (𝓝 0)) := by
  rfl

/-- Characterization of `IsWeakStarNullUnitDualSeq`. -/
theorem isWeakStarNullUnitDualSeq_iff
    {𝕜 : Type*} {E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {f : ℕ → StrongDual 𝕜 E} :
    IsWeakStarNullUnitDualSeq f ↔
      (∀ n : ℕ, ‖f n‖ = 1) ∧ ∀ x : E, Tendsto (fun n ↦ f n x) atTop (𝓝 0) := by
  rfl

private theorem finiteDimensional_strongDual_of_finiteDimensional
    {𝕜 : Type*} {E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] :
    FiniteDimensional 𝕜 (StrongDual 𝕜 E) :=
  Module.Finite.of_injective (ContinuousLinearMap.coeLM 𝕜 : StrongDual 𝕜 E →ₗ[𝕜] (E →ₗ[𝕜] 𝕜))
    ContinuousLinearMap.coe_injective

private theorem not_finiteDimensional_strongDual
    {𝕜 : Type*} {E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (hinf : ¬ FiniteDimensional 𝕜 E) :
    ¬ FiniteDimensional 𝕜 (StrongDual 𝕜 E) := by
  intro hfin
  have : FiniteDimensional 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 E)) :=
    finiteDimensional_strongDual_of_finiteDimensional
  exact hinf (Module.Finite.of_injective (inclusionInDoubleDualLi 𝕜 : E →ₗᵢ[𝕜] _).toLinearMap
    (inclusionInDoubleDualLi 𝕜 : E →ₗᵢ[𝕜] _).injective)

private theorem exists_unit_half_separated_seq
    {𝕜 : Type*} {F : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (hinf : ¬ FiniteDimensional 𝕜 F) :
    ∃ g : ℕ → F, (∀ n : ℕ, ‖g n‖ = 1) ∧ ∀ m n : ℕ, m < n → (1 / 2 : ℝ) ≤ ‖g n - g m‖ := by
  have hstep : ∀ (n : ℕ) (v : Fin n → F),
      ∃ x₀ : F, ‖x₀‖ = 1 ∧ ∀ i : Fin n, (1 / 2 : ℝ) ≤ ‖x₀ - v i‖ := by
    intro n v
    let S : Submodule 𝕜 F := Submodule.span 𝕜 (Set.range v)
    have hSfin : FiniteDimensional 𝕜 S := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range v)
    have hSclosed : IsClosed (S : Set F) := Submodule.isClosed_of_finiteDimensional S
    have hSnotTop : ∃ x : F, x ∉ S := by
      by_contra h
      push Not at h
      have htop : S = ⊤ := eq_top_iff.mpr fun x _ ↦ h x
      have htopFin : FiniteDimensional 𝕜 (⊤ : Submodule 𝕜 F) := htop ▸ hSfin
      exact hinf (Module.Finite.equiv Submodule.topEquiv)
    obtain ⟨x₀, _, hnorm, hdist⟩ :=
      riesz_lemma_of_lt_one hSclosed hSnotTop (show (1 / 2 : ℝ) < 1 by norm_num)
    exact ⟨x₀, hnorm, fun i ↦ hdist (v i) (Submodule.subset_span ⟨i, rfl⟩)⟩
  let nextVec : ∀ n : ℕ, (Fin n → F) → F := fun n v ↦ Classical.choose (hstep n v)
  have hnext_norm : ∀ (n : ℕ) (v : Fin n → F), ‖nextVec n v‖ = 1 :=
    fun n v ↦ (Classical.choose_spec (hstep n v)).1
  have hnext_dist : ∀ (n : ℕ) (v : Fin n → F) (i : Fin n),
      (1 / 2 : ℝ) ≤ ‖nextVec n v - v i‖ :=
    fun n v ↦ (Classical.choose_spec (hstep n v)).2
  let prefixSeq : ∀ n : ℕ, Fin n → F :=
    Nat.rec Fin.elim0 (fun n prev ↦ Fin.snoc prev (nextVec n prev))
  let g : ℕ → F := fun n ↦ nextVec n (prefixSeq n)
  have hprefix : ∀ (n : ℕ) (i : Fin n), prefixSeq n i = g i.val := by
    intro n
    induction n with
    | zero => intro i; exact Fin.elim0 i
    | succ n ih =>
      intro i
      refine Fin.lastCases ?_ ?_ i
      · simp [prefixSeq, g]
      · intro j
        simpa [prefixSeq] using ih j
  refine ⟨g, fun n ↦ hnext_norm n (prefixSeq n), fun m n hmn ↦ ?_⟩
  simpa [g, hprefix n ⟨m, hmn⟩] using hnext_dist n (prefixSeq n) ⟨m, hmn⟩

/-- Base case of the Josefson–Nissenzweig theorem under standard Lean axioms: every
infinite-dimensional separable normed space over `ℝ` or `ℂ` admits a weak*-null sequence of
norm-one continuous linear functionals. -/
theorem exists_isWeakStarNullUnitDualSeq_of_separableSpace
    {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [TopologicalSpace.SeparableSpace E]
    (hinf : ¬ FiniteDimensional 𝕜 E) :
    ∃ f : ℕ → StrongDual 𝕜 E, IsWeakStarNullUnitDualSeq f := by
  obtain ⟨g, hg_norm, hg_sep⟩ :=
    exists_unit_half_separated_seq (not_finiteDimensional_strongDual hinf)
  have hmem : ∀ n : ℕ,
      StrongDual.toWeakDual (g n) ∈
        (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 E) 1 :
          Set (WeakDual 𝕜 E)) := by
    intro n
    simp [Metric.mem_closedBall, dist_zero_right, hg_norm n]
  obtain ⟨g₀, -, φ, hφ_mono, hφ_tendsto⟩ :=
    WeakDual.isSeqCompact_closedBall 𝕜 E (0 : StrongDual 𝕜 E) 1 hmem
  let g₀' : StrongDual 𝕜 E := WeakDual.toStrongDual g₀
  have hnot_norm : ¬ Tendsto (fun k ↦ g (φ k)) atTop (𝓝 g₀') := by
    intro hconv
    rw [Metric.tendsto_atTop] at hconv
    obtain ⟨N, hN⟩ := hconv (1 / 4) (by norm_num)
    have h1 : dist (g (φ N)) g₀' < 1 / 4 := hN N le_rfl
    have h2 : dist (g (φ (N + 1))) g₀' < 1 / 4 := hN (N + 1) (Nat.le_succ N)
    have hsep : (1 / 2 : ℝ) ≤ dist (g (φ (N + 1))) (g (φ N)) := by
      rw [dist_eq_norm]
      exact hg_sep (φ N) (φ (N + 1)) (hφ_mono (Nat.lt_succ_self N))
    have htri : dist (g (φ (N + 1))) (g (φ N)) ≤
        dist (g (φ (N + 1))) g₀' + dist g₀' (g (φ N)) := dist_triangle _ _ _
    rw [dist_comm g₀'] at htri
    linarith
  rw [Metric.tendsto_atTop] at hnot_norm
  push Not at hnot_norm
  obtain ⟨δ, hδ_pos, hδ_freq⟩ := hnot_norm
  obtain ⟨ψ, hψ_mono, hψ_ge⟩ :
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ m : ℕ, δ ≤ ‖g (φ (ψ m)) - g₀'‖ := by
    have hfreq : ∃ᶠ k in atTop, δ ≤ ‖g (φ k) - g₀'‖ := by
      rw [Filter.frequently_atTop]
      intro N
      obtain ⟨k, hkN, hk⟩ := hδ_freq N
      exact ⟨k, hkN, by simpa [dist_eq_norm] using hk⟩
    exact Filter.extraction_of_frequently_atTop hfreq
  let h : ℕ → StrongDual 𝕜 E := fun m ↦ g (φ (ψ m)) - g₀'
  let f : ℕ → StrongDual 𝕜 E := fun m ↦ ((‖h m‖⁻¹ : ℝ) : 𝕜) • h m
  refine ⟨f, ?_, ?_⟩
  · intro m
    have hhm_pos : 0 < ‖h m‖ := lt_of_lt_of_le hδ_pos (hψ_ge m)
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hhm_pos),
      inv_mul_cancel₀ hhm_pos.ne']
  · intro x
    have hweak_x : Tendsto (fun k ↦ g (φ k) x) atTop (𝓝 (g₀' x)) := by
      exact (WeakDual.continuous_eval (𝕜 := 𝕜) continuous_id x).continuousAt.tendsto.comp
        hφ_tendsto
    have hh_x : Tendsto (fun m ↦ h m x) atTop (𝓝 0) := by
      have hsub : Tendsto (fun m ↦ g (φ (ψ m)) x - g₀' x) atTop (𝓝 (g₀' x - g₀' x)) :=
        (hweak_x.comp hψ_mono.tendsto_atTop).sub_const (g₀' x)
      simpa [h, sub_self] using hsub
    have hbound : ∀ m : ℕ, ‖f m x‖ ≤ δ⁻¹ * ‖h m x‖ := by
      intro m
      have hhm_pos : 0 < ‖h m‖ := lt_of_lt_of_le hδ_pos (hψ_ge m)
      have hinv_le : ‖h m‖⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ_pos (hψ_ge m)
      calc
        ‖f m x‖ = ‖((‖h m‖⁻¹ : ℝ) : 𝕜) * h m x‖ := by simp [f]
        _ = ‖h m‖⁻¹ * ‖h m x‖ := by
          rw [norm_mul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hhm_pos)]
        _ ≤ δ⁻¹ * ‖h m x‖ := by gcongr
    have hzero : Tendsto (fun m ↦ δ⁻¹ * ‖h m x‖) atTop (𝓝 0) := by
      simpa using (hh_x.norm.const_mul δ⁻¹)
    exact squeeze_zero_norm hbound hzero

/-- Sharpness of the infinite-dimensionality hypothesis under standard Lean axioms: no
finite-dimensional normed space over `ℝ` or `ℂ` admits a weak*-null unit dual sequence. -/
theorem not_exists_isWeakStarNullUnitDualSeq_of_finiteDimensional
    {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] :
    ¬ ∃ f : ℕ → StrongDual 𝕜 E, IsWeakStarNullUnitDualSeq f := by
  rintro ⟨f, hf_norm, hf_weak⟩
  let b := Module.finBasis 𝕜 E
  let c : Fin (Module.finrank 𝕜 E) → StrongDual 𝕜 E :=
    fun i ↦ LinearMap.toContinuousLinearMap (b.coord i)
  have hle : ∀ n : ℕ, (1 : ℝ) ≤ ∑ i, ‖c i‖ * ‖f n (b i)‖ := by
    intro n
    rw [← hf_norm n]
    refine ContinuousLinearMap.opNorm_le_bound (f n)
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) ?_
    intro x
    have hx : x = ∑ i, (c i x) • b i := by
      simp [c]
    calc
      ‖f n x‖ = ‖∑ i, c i x * f n (b i)‖ := by
        conv_lhs => rw [hx]
        simp [map_sum, map_smul, smul_eq_mul]
      _ ≤ ∑ i, ‖c i x * f n (b i)‖ := norm_sum_le _ _
      _ = ∑ i, ‖c i x‖ * ‖f n (b i)‖ := by simp [norm_mul]
      _ ≤ ∑ i, (‖c i‖ * ‖x‖) * ‖f n (b i)‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact mul_le_mul_of_nonneg_right ((c i).le_opNorm x) (norm_nonneg _)
      _ = (∑ i, ‖c i‖ * ‖f n (b i)‖) * ‖x‖ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
  have hlim : Tendsto (fun n ↦ ∑ i, ‖c i‖ * ‖f n (b i)‖) atTop (𝓝 0) := by
    have hsum : Tendsto (fun n ↦ ∑ i, ‖c i‖ * ‖f n (b i)‖) atTop
        (𝓝 (∑ _i : Fin (Module.finrank 𝕜 E), (0 : ℝ))) :=
      tendsto_finsetSum Finset.univ fun i _ ↦ by
        simpa only [norm_zero, mul_zero] using (hf_weak (b i)).norm.const_mul ‖c i‖
    simpa using hsum
  have h10 : (1 : ℝ) ≤ 0 := ge_of_tendsto' hlim hle
  linarith

/-- Concrete sharpness witness under standard Lean axioms: `EuclideanSpace ℝ (Fin 2)` is
nontrivial and admits no weak*-null unit dual sequence. -/
theorem not_exists_isWeakStarNullUnitDualSeq_euclidean_fin_two :
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      ¬ ∃ f : ℕ → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)), IsWeakStarNullUnitDualSeq f :=
  ⟨inferInstance, not_exists_isWeakStarNullUnitDualSeq_of_finiteDimensional⟩

/-! ### Full Josefson–Nissenzweig theorem under standard Lean axioms -/

private lemma normalize_weakStarNull_of_lowerBound
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : ℕ → StrongDual ℝ E} {c : ℝ} (hc : 0 < c)
    (hnorm : ∀ n, c ≤ ‖h n‖) (hweak : ∀ x : E, Tendsto (fun n ↦ h n x) atTop (𝓝 0)) :
    ∃ f : ℕ → StrongDual ℝ E, IsWeakStarNullUnitDualSeq f := by
  let f : ℕ → StrongDual ℝ E := fun n ↦ (‖h n‖⁻¹ : ℝ) • h n
  refine ⟨f, ?_, ?_⟩
  · intro n
    have hpos : 0 < ‖h n‖ := lt_of_lt_of_le hc (hnorm n)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
  · intro x
    have hbound : ∀ n, ‖f n x‖ ≤ c⁻¹ * ‖h n x‖ := by
      intro n
      have hinv : ‖h n‖⁻¹ ≤ c⁻¹ := inv_anti₀ hc (hnorm n)
      calc
        ‖f n x‖ = ‖h n‖⁻¹ * ‖h n x‖ := by
          simp [f, Real.norm_eq_abs]
        _ ≤ c⁻¹ * ‖h n x‖ := by gcongr
    have hzero : Tendsto (fun n ↦ c⁻¹ * ‖h n x‖) atTop (𝓝 0) := by
      simpa using (hweak x).norm.const_mul c⁻¹
    exact squeeze_zero_norm hbound hzero

private lemma norm_le_one_of_mem_closedBall {E : Type v} [NormedAddCommGroup E]
    {x : E} (hx : x ∈ Metric.closedBall (0 : E) 1) : ‖x‖ ≤ 1 := by
  have h := Metric.mem_closedBall.mp hx
  rwa [dist_zero_right] at h

/-- Real Josefson–Nissenzweig theorem under standard Lean axioms (valid for every
infinite-dimensional real normed space). -/
private theorem josefson_nissenzweig_real
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hinf : ¬ FiniteDimensional ℝ E) :
    ∃ f : ℕ → StrongDual ℝ E, IsWeakStarNullUnitDualSeq f := by
  obtain ⟨g, hg_norm, hg_sep⟩ :=
    exists_unit_half_separated_seq (not_finiteDimensional_strongDual hinf)
  have hg_bdd : ∀ (n : ℕ) (x : Metric.closedBall (0 : E) 1), |g n x.val| ≤ 1 := by
    intro n x
    calc
      |g n x.val| = ‖g n x.val‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖g n‖ * ‖x.val‖ := (g n).le_opNorm x.val
      _ ≤ 1 * 1 := mul_le_mul (hg_norm n).le (norm_le_one_of_mem_closedBall x.property)
          (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  rcases PaperLib.Set.exists_subseq_cauchySeq_or_pairIndependent
      (fun n (x : Metric.closedBall (0 : E) 1) ↦ g n x.val) hg_bdd with
      ⟨φ, hφ_mono, hφ_cauchy⟩ | ⟨φ, r, s, -, hrs, hind⟩
  · -- Branch 1: `(g ∘ φ)` is weak*-Cauchy, so consecutive differences give a weak*-null sequence.
    let h : ℕ → StrongDual ℝ E := fun k ↦ g (φ (2 * k + 1)) - g (φ (2 * k))
    refine normalize_weakStarNull_of_lowerBound (h := h) (c := 1 / 2) (by norm_num) ?_ ?_
    · intro k
      exact hg_sep (φ (2 * k)) (φ (2 * k + 1)) (hφ_mono (by omega))
    · intro x
      by_cases hx0 : x = 0
      · subst hx0; simp [h]
      · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        let y : Metric.closedBall (0 : E) 1 := ⟨‖x‖⁻¹ • x, by
          simp [Metric.mem_closedBall, dist_zero_right, norm_smul, inv_mul_cancel₀ hx_pos.ne']⟩
        obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (hφ_cauchy y)
        have h1 : Tendsto (fun k ↦ g (φ (2 * k + 1)) y.val) atTop (𝓝 L) :=
          hL.comp (strictMono_nat_of_lt_succ fun k ↦ by omega).tendsto_atTop
        have h2 : Tendsto (fun k ↦ g (φ (2 * k)) y.val) atTop (𝓝 L) :=
          hL.comp (strictMono_nat_of_lt_succ fun k ↦ by omega).tendsto_atTop
        have hdiff : Tendsto (fun k ↦ h k y.val) atTop (𝓝 0) := by
          simpa [h, sub_self] using h1.sub h2
        have hscale : ∀ k, h k x = ‖x‖ * h k y.val := by
          intro k
          have : x = ‖x‖ • y.val := by
            simp [y, smul_smul, mul_inv_cancel₀ hx_pos.ne']
          conv_lhs => rw [this]
          simp [map_smul, smul_eq_mul]
        simpa [hscale] using hdiff.const_mul ‖x‖
  · -- Branch 2: Boolean independence yields an `ℓ¹`-equivalent sequence `u` in `B_{E*}`.
    let u : ℕ → StrongDual ℝ E := fun k ↦ (1 / 2 : ℝ) • (g (φ (2 * k)) - g (φ (2 * k + 1)))
    let δ : ℝ := (s - r) / 2
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith
    have hu_le : ∀ k, ‖u k‖ ≤ 1 := by
      intro k
      calc
        ‖u k‖ = |(1 / 2 : ℝ)| * ‖g (φ (2 * k)) - g (φ (2 * k + 1))‖ := by
          rw [norm_smul, Real.norm_eq_abs]
        _ ≤ (1 / 2 : ℝ) * (‖g (φ (2 * k))‖ + ‖g (φ (2 * k + 1))‖) := by
          rw [abs_of_pos (by norm_num)]
          gcongr
          exact norm_sub_le _ _
        _ = 1 := by rw [hg_norm, hg_norm]; norm_num
    have hu_ell1 : ∀ c : ℕ →₀ ℝ,
        δ * (c.support.sum fun k ↦ |c k|) ≤ ‖c.support.sum fun k ↦ c k • u k‖ := by
      intro c
      let P := c.support.filter (fun k ↦ 0 ≤ c k)
      let Q := c.support.filter (fun k ↦ c k < 0)
      let I := Q.image (fun k ↦ 2 * k) ∪ P.image (fun k ↦ 2 * k + 1)
      let J := P.image (fun k ↦ 2 * k) ∪ Q.image (fun k ↦ 2 * k + 1)
      have hIJ : Disjoint I J := by
        rw [Finset.disjoint_left]
        intro m hmI hmJ
        simp only [I, J, Finset.mem_union, Finset.mem_image, P, Q, Finset.mem_filter] at hmI hmJ
        rcases hmI with ⟨k₁, ⟨_, hk₁⟩, rfl⟩ | ⟨k₁, ⟨_, hk₁⟩, rfl⟩ <;>
          rcases hmJ with ⟨k₂, ⟨_, hk₂⟩, heq⟩ | ⟨k₂, ⟨_, hk₂⟩, heq⟩
        · have : k₁ = k₂ := by omega
          subst this; linarith
        · omega
        · omega
        · have : k₁ = k₂ := by omega
          subst this; linarith
      obtain ⟨x, hxI, hxJ⟩ := hind I J hIJ
      have hx_norm : ‖x.val‖ ≤ 1 := norm_le_one_of_mem_closedBall x.property
      have hterm : ∀ k ∈ c.support, δ * |c k| ≤ c k * u k x.val := by
        intro k hk
        by_cases hck : 0 ≤ c k
        · have hkP : k ∈ P := Finset.mem_filter.mpr ⟨hk, hck⟩
          have h2k : 2 * k ∈ J := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hkP)
          have h2k1 : 2 * k + 1 ∈ I := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hkP)
          have hs_le : s ≤ g (φ (2 * k)) x.val := by
            simpa using Set.mem_iInter.mp (Set.mem_iInter.mp hxJ (2 * k)) h2k
          have hr_ge : g (φ (2 * k + 1)) x.val ≤ r := by
            simpa using Set.mem_iInter.mp (Set.mem_iInter.mp hxI (2 * k + 1)) h2k1
          have huk : δ ≤ u k x.val := by
            change (s - r) / 2 ≤ (1 / 2 : ℝ) * (g (φ (2 * k)) x.val - g (φ (2 * k + 1)) x.val)
            linarith
          rw [abs_of_nonneg hck, mul_comm]
          exact mul_le_mul_of_nonneg_left huk hck
        · have hck_lt : c k < 0 := not_le.mp hck
          have hkQ : k ∈ Q := Finset.mem_filter.mpr ⟨hk, hck_lt⟩
          have h2k : 2 * k ∈ I := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hkQ)
          have h2k1 : 2 * k + 1 ∈ J := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hkQ)
          have hr_ge : g (φ (2 * k)) x.val ≤ r := by
            simpa using Set.mem_iInter.mp (Set.mem_iInter.mp hxI (2 * k)) h2k
          have hs_le : s ≤ g (φ (2 * k + 1)) x.val := by
            simpa using Set.mem_iInter.mp (Set.mem_iInter.mp hxJ (2 * k + 1)) h2k1
          have huk : u k x.val ≤ -δ := by
            change (1 / 2 : ℝ) * (g (φ (2 * k)) x.val - g (φ (2 * k + 1)) x.val) ≤ -((s - r) / 2)
            linarith
          rw [abs_of_neg hck_lt]
          nlinarith
      calc
        δ * (c.support.sum fun k ↦ |c k|) = c.support.sum fun k ↦ δ * |c k| := Finset.mul_sum _ _ _
        _ ≤ c.support.sum fun k ↦ c k * u k x.val := Finset.sum_le_sum hterm
        _ = (c.support.sum fun k ↦ c k • u k) x.val := by simp [smul_eq_mul]
        _ ≤ ‖(c.support.sum fun k ↦ c k • u k) x.val‖ := le_abs_self _
        _ ≤ ‖c.support.sum fun k ↦ c k • u k‖ * ‖x.val‖ :=
          (c.support.sum fun k ↦ c k • u k).le_opNorm x.val
        _ ≤ ‖c.support.sum fun k ↦ c k • u k‖ * 1 :=
          mul_le_mul_of_nonneg_left hx_norm (norm_nonneg _)
        _ = ‖c.support.sum fun k ↦ c k • u k‖ := mul_one _
    -- Stabilize `asympNorm` over `ℓ¹`-normalized block subsequences of `u`.
    obtain ⟨d, hd_stab⟩ := exists_stabilized_l1BlockSeq u hu_le
    set γ₀ := d.asympNorm u
    have hγ₀_nonneg : 0 ≤ γ₀ := d.asympNorm_nonneg hu_le
    rcases eq_or_lt_of_le hγ₀_nonneg with hγ₀_zero | hγ₀_pos
    · -- Subcase 2a: `γ₀ = 0`, so `d.evalBlock u` is already weak*-null with norm `≥ δ`.
      refine normalize_weakStarNull_of_lowerBound (h := d.evalBlock u) hδ_pos ?_ ?_
      · intro k
        have heq : d.evalBlock u k = (d.coeff k).support.sum fun n ↦ d.coeff k n • u n := by
          ext x
          simp [L1BlockSeq.evalBlock_apply, smul_eq_mul]
        have h1 := hu_ell1 (d.coeff k)
        rw [d.l1_eq_one k, mul_one, ← heq] at h1
        exact h1
      · intro x
        by_cases hx0 : x = 0
        · subst hx0; simp
        · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
          let y : Metric.closedBall (0 : E) 1 := ⟨‖x‖⁻¹ • x, by
            simp [Metric.mem_closedBall, dist_zero_right, norm_smul, inv_mul_cancel₀ hx_pos.ne']⟩
          have hbdd : BddAbove (Set.range fun z : Metric.closedBall (0 : E) 1 ↦
              Filter.limsup (fun k ↦ |d.evalBlock u k z.val|) atTop) :=
            ⟨1, by rintro _ ⟨z, rfl⟩; exact d.limsup_abs_evalBlock_le_one hu_le z⟩
          have hlim_le : Filter.limsup (fun k ↦ |d.evalBlock u k y.val|) atTop ≤ 0 := by
            have hle := le_csSup hbdd ⟨y, rfl⟩
            rw [← L1BlockSeq.asympNorm_def u d] at hle
            linarith
          have hy_tendsto : Tendsto (fun k ↦ d.evalBlock u k y.val) atTop (𝓝 0) := by
            rw [Metric.tendsto_atTop]
            intro ε hε
            have hev := Filter.eventually_lt_of_limsup_lt (lt_of_le_of_lt hlim_le hε)
              (Filter.isBoundedUnder_of ⟨1, fun k ↦ d.abs_evalBlock_le_one hu_le k y.property⟩)
            obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
            refine ⟨N, fun k hk ↦ ?_⟩
            simpa [Real.dist_eq] using hN k hk
          have hscale : ∀ k, d.evalBlock u k x = ‖x‖ * d.evalBlock u k y.val := by
            intro k
            have : x = ‖x‖ • y.val := by simp [y, smul_smul, mul_inv_cancel₀ hx_pos.ne']
            conv_lhs => rw [this]
            simp [map_smul, smul_eq_mul]
          simpa [hscale] using hy_tendsto.const_mul ‖x‖
    · -- Subcase 2b: `γ₀ > 0`; build dyadic Rademacher blocks, nested infinite index sets, and an
      -- ultrafilter weak* limit satisfying Bessel's inequality.
      let R : ℕ → ℕ → StrongDual ℝ E := fun i k ↦
        (2 ^ k : ℝ)⁻¹ • ∑ t ∈ Finset.range (2 ^ k), rademacher i t • d.evalBlock u (2 ^ k + t)
      have hR_apply : ∀ i k x, R i k x =
          (2 ^ k : ℝ)⁻¹ * ∑ t ∈ Finset.range (2 ^ k),
            rademacher i t * d.evalBlock u (2 ^ k + t) x := fun i k x ↦ by
        simp [R, smul_eq_mul]
      have hR_norm : ∀ i k, ‖R i k‖ ≤ 1 := by
        intro i k
        have h2k_pos : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
        calc
          ‖R i k‖ = (2 ^ k : ℝ)⁻¹ *
              ‖∑ t ∈ Finset.range (2 ^ k), rademacher i t • d.evalBlock u (2 ^ k + t)‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h2k_pos)]
          _ ≤ (2 ^ k : ℝ)⁻¹ *
              ∑ t ∈ Finset.range (2 ^ k), ‖rademacher i t • d.evalBlock u (2 ^ k + t)‖ := by
            gcongr; exact norm_sum_le _ _
          _ ≤ (2 ^ k : ℝ)⁻¹ * ∑ _t ∈ Finset.range (2 ^ k), (1 : ℝ) := by
            gcongr with t _
            rw [norm_smul, Real.norm_eq_abs, abs_rademacher, one_mul]
            exact d.norm_evalBlock_le_one hu_le (2 ^ k + t)
          _ = 1 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
              Nat.cast_pow, Nat.cast_ofNat]
            exact inv_mul_cancel₀ h2k_pos.ne'
      have hshrink : ∀ (i : ℕ) (S : Set ℕ), S.Infinite →
          ∃ (x : Metric.closedBall (0 : E) 1) (S' : Set ℕ),
            S' ⊆ S ∧ S'.Infinite ∧ ∀ k ∈ S', i < k ∧ γ₀ / 2 < |R i k x.val| := by
        intro i S hS_inf
        let T : Set ℕ := S ∩ Set.Ioi i
        have hT_inf : T.Infinite :=
          (hS_inf.sdiff (Set.finite_le_nat i)).mono
            (show S \ {k : ℕ | k ≤ i} ⊆ T from
              fun k hk ↦ ⟨hk.1, Set.mem_Ioi.mpr (not_le.mp hk.2)⟩)
        have : Infinite T := hT_inf.to_subtype
        let s : ℕ → ℕ := fun m ↦ (Nat.Subtype.orderIsoOfNat T m).val
        have hs_mono : StrictMono s := fun _ _ h ↦ (Nat.Subtype.orderIsoOfNat T).strictMono h
        have hs_mem : ∀ m, s m ∈ T := fun m ↦ (Nat.Subtype.orderIsoOfNat T m).property
        let w : L1BlockSeq := d.compose (radBlockSeq i hs_mono)
        have hw_asymp : w.asympNorm u = γ₀ :=
          hd_stab w (L1BlockSeq.isSubseq_iff.mpr ⟨radBlockSeq i hs_mono, rfl⟩)
        have hlt : γ₀ / 2 < w.asympNorm u := by rw [hw_asymp]; linarith
        rw [L1BlockSeq.asympNorm_def] at hlt
        have hne : (Set.range fun z : Metric.closedBall (0 : E) 1 ↦
            Filter.limsup (fun m ↦ |w.evalBlock u m z.val|) atTop).Nonempty :=
          ⟨_, ⟨⟨0, by simp⟩, rfl⟩⟩
        obtain ⟨_, ⟨x, rfl⟩, hx_gt⟩ := exists_lt_of_lt_csSup hne hlt
        have hfreq : ∃ᶠ m in atTop, γ₀ / 2 < |w.evalBlock u m x.val| :=
          Filter.frequently_lt_of_lt_limsup
            (Filter.isCoboundedUnder_le_of_le atTop (fun m ↦ abs_nonneg _)) hx_gt
        let S' : Set ℕ := {k ∈ T | γ₀ / 2 < |R i k x.val|}
        refine ⟨x, S', fun k hk ↦ hk.1.1, ?_, fun k hk ↦ ⟨hk.1.2, hk.2⟩⟩
        rw [Set.infinite_iff_exists_gt]
        intro N
        obtain ⟨m, hmN, hm_gt⟩ := Filter.frequently_atTop.mp hfreq (N + 1)
        have heq : w.evalBlock u m x.val = R i (s m) x.val := by
          rw [evalBlock_radBlockSeq, hR_apply]
        rw [heq] at hm_gt
        refine ⟨s m, ⟨hs_mem m, hm_gt⟩, ?_⟩
        have hms : m ≤ s m := hs_mono.id_le m
        omega
      let Kstep : ℕ → {S : Set ℕ // S.Infinite} → {S : Set ℕ // S.Infinite} :=
        fun i S ↦ ⟨(hshrink i S.val S.property).choose_spec.choose,
          (hshrink i S.val S.property).choose_spec.choose_spec.2.1⟩
      let K : ℕ → {S : Set ℕ // S.Infinite} :=
        Nat.rec ⟨Set.univ, Set.infinite_univ⟩ (fun i prev ↦ Kstep i prev)
      let xVec : ℕ → Metric.closedBall (0 : E) 1 :=
        fun i ↦ (hshrink i (K i).val (K i).property).choose
      have hK_sub : ∀ i, (K (i + 1)).val ⊆ (K i).val :=
        fun i ↦ (hshrink i (K i).val (K i).property).choose_spec.choose_spec.1
      have hK_prop : ∀ i k, k ∈ (K (i + 1)).val → i < k ∧ γ₀ / 2 < |R i k (xVec i).val| :=
        fun i k hk ↦ (hshrink i (K i).val (K i).property).choose_spec.choose_spec.2.2 k hk
      have hK_anti : ∀ {i j}, i ≤ j → (K j).val ⊆ (K i).val := by
        intro i j hij
        induction hij with
        | refl => exact Set.Subset.rfl
        | step _ ih => exact (hK_sub _).trans ih
      let kSeq : ℕ → ℕ := Nat.rec
        (K 1).property.nonempty.some
        (fun m prev ↦ (Set.infinite_iff_exists_gt.mp (K (m + 2)).property prev).choose)
      have hkSeq_mem : ∀ m, kSeq m ∈ (K (m + 1)).val := by
        intro m
        cases m with
        | zero => exact (K 1).property.nonempty.some_mem
        | succ m =>
          exact (Set.infinite_iff_exists_gt.mp (K (m + 2)).property (kSeq m)).choose_spec.1
      have hkSeq_gt : ∀ {i m}, i ≤ m → i < kSeq m ∧ γ₀ / 2 < |R i (kSeq m) (xVec i).val| := by
        intro i m him
        exact hK_prop i (kSeq m) (hK_anti (Nat.succ_le_succ him) (hkSeq_mem m))
      have hkSeq_id_lt : ∀ m, m < kSeq m := fun m ↦ (hkSeq_gt le_rfl).1
      -- Take ultrafilter weak* limits of `m ↦ R i (kSeq m)` along a non-principal ultrafilter.
      let 𝒰 : Ultrafilter ℕ := Ultrafilter.of (atTop : Filter ℕ)
      have h𝒰_le : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le (atTop : Filter ℕ)
      have hlim_ex : ∀ (i : ℕ) (x : E), ∃ L ∈ Set.Icc (-‖x‖) ‖x‖,
          Tendsto (fun m ↦ R i (kSeq m) x) (𝒰 : Filter ℕ) (𝓝 L) := by
        intro i x
        have hmem_Icc : ∀ m, R i (kSeq m) x ∈ Set.Icc (-‖x‖) ‖x‖ := by
          intro m
          rw [Set.mem_Icc, ← abs_le]
          calc
            |R i (kSeq m) x| = ‖R i (kSeq m) x‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖R i (kSeq m)‖ * ‖x‖ := (R i (kSeq m)).le_opNorm x
            _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right (hR_norm i (kSeq m)) (norm_nonneg x)
            _ = ‖x‖ := one_mul _
        have hmem_uf : Set.Icc (-‖x‖) ‖x‖ ∈ 𝒰.map (fun m ↦ R i (kSeq m) x) := by
          rw [Ultrafilter.mem_map]
          have : (fun m ↦ R i (kSeq m) x) ⁻¹' Set.Icc (-‖x‖) ‖x‖ = Set.univ :=
            Set.eq_univ_of_forall hmem_Icc
          rw [this]
          exact Filter.univ_mem
        obtain ⟨L, hLmem, hLlim⟩ :=
          isCompact_iff_ultrafilter_le_nhds'.mp isCompact_Icc _ hmem_uf
        exact ⟨L, hLmem, hLlim⟩
      let hFun : ℕ → E → ℝ := fun i x ↦ (hlim_ex i x).choose
      have hFun_mem : ∀ i x, hFun i x ∈ Set.Icc (-‖x‖) ‖x‖ :=
        fun i x ↦ (hlim_ex i x).choose_spec.1
      have hFun_tendsto : ∀ i x, Tendsto (fun m ↦ R i (kSeq m) x) (𝒰 : Filter ℕ) (𝓝 (hFun i x)) :=
        fun i x ↦ (hlim_ex i x).choose_spec.2
      let h : ℕ → StrongDual ℝ E := fun i ↦
        LinearMap.mkContinuous
          { toFun := hFun i
            map_add' := fun x y ↦ by
              have h1 := (hFun_tendsto i x).add (hFun_tendsto i y)
              have h2 := hFun_tendsto i (x + y)
              simp only [map_add] at h2
              exact tendsto_nhds_unique h2 h1
            map_smul' := fun c x ↦ by
              have h1 := (hFun_tendsto i x).const_mul c
              have h2 := hFun_tendsto i (c • x)
              simp only [map_smul, smul_eq_mul] at h2
              exact tendsto_nhds_unique h2 h1 }
          1
          (fun x ↦ by
            rw [one_mul, Real.norm_eq_abs]
            exact abs_le.mpr (hFun_mem i x))
      have hh_tendsto : ∀ i x, Tendsto (fun m ↦ R i (kSeq m) x) (𝒰 : Filter ℕ) (𝓝 (h i x)) :=
        fun i x ↦ hFun_tendsto i x
      refine normalize_weakStarNull_of_lowerBound (h := h) (c := γ₀ / 2) (by linarith) ?_ ?_
      · intro i
        have hev : ∀ᶠ m in (𝒰 : Filter ℕ), γ₀ / 2 ≤ |R i (kSeq m) (xVec i).val| :=
          h𝒰_le (Filter.eventually_atTop.mpr ⟨i, fun m hm ↦ (hkSeq_gt hm).2.le⟩)
        have habs_lim : Tendsto (fun m ↦ |R i (kSeq m) (xVec i).val|) (𝒰 : Filter ℕ)
            (𝓝 |h i (xVec i).val|) := (hh_tendsto i (xVec i).val).abs
        have hge : γ₀ / 2 ≤ |h i (xVec i).val| := ge_of_tendsto habs_lim hev
        have hx_norm : ‖(xVec i).val‖ ≤ 1 := norm_le_one_of_mem_closedBall (xVec i).property
        calc
          γ₀ / 2 ≤ ‖h i (xVec i).val‖ := hge
          _ ≤ ‖h i‖ * ‖(xVec i).val‖ := (h i).le_opNorm (xVec i).val
          _ ≤ ‖h i‖ * 1 := mul_le_mul_of_nonneg_left hx_norm (norm_nonneg _)
          _ = ‖h i‖ := mul_one _
      · intro x
        have hsum_le : ∀ M : ℕ, ∑ i ∈ Finset.range M, (h i x) ^ 2 ≤ ‖x‖ ^ 2 := by
          intro M
          have hlim_sum : Tendsto (fun m ↦ ∑ i ∈ Finset.range M, (R i (kSeq m) x) ^ 2)
              (𝒰 : Filter ℕ) (𝓝 (∑ i ∈ Finset.range M, (h i x) ^ 2)) :=
            tendsto_finsetSum (Finset.range M) fun i _ ↦ (hh_tendsto i x).pow 2
          have hev_le : ∀ᶠ m in (𝒰 : Filter ℕ),
              ∑ i ∈ Finset.range M, (R i (kSeq m) x) ^ 2 ≤ ‖x‖ ^ 2 := by
            refine h𝒰_le (Filter.eventually_atTop.mpr ⟨M, fun m hm ↦ ?_⟩)
            have hMk : M ≤ kSeq m := le_trans hm (hkSeq_id_lt m).le
            have hbessel := sum_rademacher_avg_sq_le
              (fun t ↦ d.evalBlock u (2 ^ kSeq m + t) x) hMk
            simp_rw [← hR_apply] at hbessel
            refine le_trans hbessel ?_
            have h2k_pos : (0 : ℝ) < (2 ^ kSeq m : ℝ) := by positivity
            calc
              (2 ^ kSeq m : ℝ)⁻¹ * ∑ t ∈ Finset.range (2 ^ kSeq m),
                  (d.evalBlock u (2 ^ kSeq m + t) x) ^ 2
                  ≤ (2 ^ kSeq m : ℝ)⁻¹ * ∑ _t ∈ Finset.range (2 ^ kSeq m), ‖x‖ ^ 2 := by
                    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ ?_)
                      (inv_nonneg.mpr h2k_pos.le)
                    have hle : |d.evalBlock u (2 ^ kSeq m + t) x| ≤ ‖x‖ := by
                      calc
                        |d.evalBlock u (2 ^ kSeq m + t) x| =
                            ‖d.evalBlock u (2 ^ kSeq m + t) x‖ := (Real.norm_eq_abs _).symm
                        _ ≤ ‖d.evalBlock u (2 ^ kSeq m + t)‖ * ‖x‖ :=
                          (d.evalBlock u (2 ^ kSeq m + t)).le_opNorm x
                        _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right
                          (d.norm_evalBlock_le_one hu_le _) (norm_nonneg x)
                        _ = ‖x‖ := one_mul _
                    calc
                      (d.evalBlock u (2 ^ kSeq m + t) x) ^ 2 =
                          |d.evalBlock u (2 ^ kSeq m + t) x| ^ 2 := (sq_abs _).symm
                      _ ≤ ‖x‖ ^ 2 := by gcongr
              _ = ‖x‖ ^ 2 := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow,
                  Nat.cast_ofNat, ← mul_assoc, inv_mul_cancel₀ h2k_pos.ne', one_mul]
          exact le_of_tendsto hlim_sum hev_le
        have hsummable : Summable (fun i ↦ (h i x) ^ 2) :=
          summable_of_sum_range_le (fun i ↦ sq_nonneg _) hsum_le
        have hsq_zero : Tendsto (fun i ↦ (h i x) ^ 2) atTop (𝓝 0) :=
          hsummable.tendsto_atTop_zero
        rw [Metric.tendsto_atTop] at hsq_zero ⊢
        intro ε hε
        obtain ⟨N, hN⟩ := hsq_zero (ε ^ 2) (sq_pos_of_pos hε)
        refine ⟨N, fun i hi ↦ ?_⟩
        have hlt := hN i hi
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hlt
        rw [Real.dist_eq, sub_zero]
        nlinarith [sq_abs (h i x), abs_nonneg (h i x)]

/-- **Josefson–Nissenzweig Theorem** (B. Josefson, *Weak sequential convergence in the dual of a
Banach space does not imply norm convergence*, Ark. Mat. 13 (1975), 79–89; A. Nissenzweig,
*$w^*$ sequential convergence*, Israel J. Math. 22 (1975), 266–272): every infinite-dimensional
normed space (and in particular every Banach space) over `ℝ` or `ℂ` admits a weak*-null sequence
of norm-one continuous linear functionals. -/
theorem josefson_nissenzweig
    {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (hinf : ¬ FiniteDimensional 𝕜 E) :
    ∃ f : ℕ → StrongDual 𝕜 E, IsWeakStarNullUnitDualSeq f := by
  let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  have _ : IsScalarTower ℝ 𝕜 E := RestrictScalars.isScalarTower ℝ 𝕜 E
  have hinfR : ¬ FiniteDimensional ℝ E := by
    intro hfinR
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℝ) (M := E)
    have hs_𝕜 : Submodule.span 𝕜 (s : Set E) = ⊤ := by
      refine eq_top_iff.mpr fun x _ ↦ ?_
      have hx : x ∈ Submodule.span ℝ (s : Set E) := hs.symm ▸ Submodule.mem_top
      have hsub : Submodule.span ℝ (s : Set E) ≤
          (Submodule.span 𝕜 (s : Set E)).restrictScalars ℝ :=
        Submodule.span_le.mpr (Submodule.subset_span (R := 𝕜))
      exact hsub hx
    exact hinf (Module.Finite.of_fg_top ⟨s, hs_𝕜⟩)
  obtain ⟨g, hg_norm, hg_weak⟩ := josefson_nissenzweig_real hinfR
  let f : ℕ → StrongDual 𝕜 E := fun n ↦ (g n).extendRCLike
  refine ⟨f, ?_, ?_⟩
  · intro n
    rw [StrongDual.norm_extendRCLike, hg_norm n]
  · intro x
    have happly : ∀ n, f n x =
        ((g n x : ℝ) : 𝕜) - (RCLike.I : 𝕜) * ((g n ((RCLike.I : 𝕜) • x) : ℝ) : 𝕜) :=
      fun n ↦ Module.Dual.extendRCLike_apply (g n).toLinearMap x
    simp_rw [happly]
    have h1 : Tendsto (fun n ↦ ((g n x : ℝ) : 𝕜)) atTop (𝓝 ((0 : ℝ) : 𝕜)) :=
      (RCLike.continuous_ofReal.tendsto 0).comp (hg_weak x)
    have h2 : Tendsto (fun n ↦ ((g n ((RCLike.I : 𝕜) • x) : ℝ) : 𝕜)) atTop (𝓝 ((0 : ℝ) : 𝕜)) :=
      (RCLike.continuous_ofReal.tendsto 0).comp (hg_weak ((RCLike.I : 𝕜) • x))
    simpa using h1.sub (h2.const_mul (RCLike.I : 𝕜))

end

end NormedSpace
