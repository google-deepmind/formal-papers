module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Reflexive
import TauCeti.Analysis.Normed.Lp.Schur
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.LocallyConvex.Mazur
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact

/-!
# Weakly Sequentially Complete Spaces and the Orlicz--Pettis Theorem

Theory of weakly Cauchy sequences, weakly sequentially complete spaces, weakly unconditionally
Cauchy (WUC) series, and subseries weakly convergent series over real or complex seminormed spaces,
culminating in the Orlicz--Pettis theorem (with no completeness hypothesis on `E`) and Orlicz's
1929 theorem.

## Main declarations

* `NormedSpace.IsWeaklyCauchySeq`: weakly Cauchy sequences (`∀ f : StrongDual 𝕜 E, ∃ l, ...`).
* `NormedSpace.IsWeaklySeqComplete`: weakly sequentially complete spaces, equivalence transfer
  (`ContinuousLinearEquiv.isWeaklySeqComplete_iff`), closed subspaces (`closedSubmodule`),
  reflexivity (`isWeaklySeqComplete_of_surjective_inclusionInDoubleDual`), finite-dimensional
  spaces (`isWeaklySeqComplete_of_finiteDimensional`), `ℓᵖ` for `1 < p < ∞`
  (`isWeaklySeqComplete_lp`), and `C₀(ℕ, 𝕜)` (`not_isWeaklySeqComplete_zeroAtInftyContinuousMap`).
* `NormedSpace.IsWeaklyUnconditionallyCauchy`: WUC series with the Banach--Steinhaus uniform bound
  (`exists_tsum_norm_apply_le`) and bridge to weak subseries convergence
  (`isSubseriesWeaklyConvergent`).
* `NormedSpace.IsSubseriesWeaklyConvergent`: subseries weakly convergent series.
* `NormedSpace.tendsto_zero_lp_one_of_forall_indicator_tsum`: indicator-density + Schur criterion.
* `NormedSpace.IsSubseriesWeaklyConvergent.hasSum` / `.summable`: **Orlicz--Pettis theorem**.
* `NormedSpace.IsWeaklyUnconditionallyCauchy.hasSum_of_isWeaklySeqComplete` /
  `.summable_of_isWeaklySeqComplete`: **Orlicz's theorem (1929)**.
* Non-degenerate `[Nontrivial]` positive and negative witnesses on `ℓ²(ℕ, 𝕜)`, `C₀(ℕ, 𝕜)`, and `ℝ`.

## References

* Samir Kabbaj, Rafik Karkri, Hicham Zoubeir, *Perturbation of Schauder frames and besselian
  Schauder frames in Banach spaces*, arXiv:2311.10758 (2023) (source licensed under CC BY 4.0).
-/

public section

open Bornology Filter Metric Set Topology
open scoped ENNReal ZeroAtInfty

namespace NormedSpace

/-! ### Weakly Cauchy sequences -/

section WeaklyCauchy

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

variable (𝕜) in
/-- A sequence `u : ℕ → E` is *weakly Cauchy* if `(f (u n))` converges in `𝕜` for every
continuous linear functional `f : StrongDual 𝕜 E`. -/
def IsWeaklyCauchySeq (u : ℕ → E) : Prop :=
  ∀ f : StrongDual 𝕜 E, ∃ l : 𝕜, Tendsto (fun n ↦ f (u n)) atTop (𝓝 l)

theorem isWeaklyCauchySeq_def {u : ℕ → E} :
    IsWeaklyCauchySeq 𝕜 u ↔
      ∀ f : StrongDual 𝕜 E, ∃ l : 𝕜, Tendsto (fun n ↦ f (u n)) atTop (𝓝 l) := Iff.rfl

@[simp, grind =]
theorem isWeaklyCauchySeq_iff {u : ℕ → E} :
    IsWeaklyCauchySeq 𝕜 u ↔
      ∀ f : StrongDual 𝕜 E, ∃ l : 𝕜, Tendsto (fun n ↦ f (u n)) atTop (𝓝 l) := Iff.rfl

/-- Over a complete scalar field, a sequence is weakly Cauchy iff every dual evaluation is
Cauchy. -/
theorem isWeaklyCauchySeq_iff_cauchySeq [CompleteSpace 𝕜] {u : ℕ → E} :
    IsWeaklyCauchySeq 𝕜 u ↔ ∀ f : StrongDual 𝕜 E, CauchySeq (fun n ↦ f (u n)) :=
  forall_congr' fun _ ↦ ⟨fun ⟨_, hl⟩ ↦ hl.cauchySeq, fun h ↦ cauchySeq_tendsto_of_complete h⟩

/-- Every weakly convergent sequence is weakly Cauchy. -/
theorem IsWeaklyCauchySeq.of_tendsto_toWeakSpace {u : ℕ → E} {x : E}
    (hu : Tendsto (fun n ↦ toWeakSpace 𝕜 E (u n)) atTop (𝓝 (toWeakSpace 𝕜 E x))) :
    IsWeaklyCauchySeq 𝕜 u := fun f ↦
  ⟨f x, TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hu f⟩

/-- A subsequence of a weakly Cauchy sequence is weakly Cauchy. -/
theorem IsWeaklyCauchySeq.comp_strictMono {u : ℕ → E} (hu : IsWeaklyCauchySeq 𝕜 u)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : IsWeaklyCauchySeq 𝕜 (u ∘ φ) := fun f ↦
  let ⟨l, hl⟩ := hu f; ⟨l, hl.comp hφ.tendsto_atTop⟩

/-- Continuous linear maps preserve weakly Cauchy sequences. -/
theorem IsWeaklyCauchySeq.map {u : ℕ → E} (hu : IsWeaklyCauchySeq 𝕜 u) (T : E →L[𝕜] F) :
    IsWeaklyCauchySeq 𝕜 (fun n ↦ T (u n)) := fun f ↦ hu (f.comp T)

/-- Every constant sequence is weakly Cauchy. -/
theorem isWeaklyCauchySeq_const (x : E) : IsWeaklyCauchySeq 𝕜 (fun _ : ℕ ↦ x) := fun f ↦
  ⟨f x, tendsto_const_nhds⟩

/-- The sum of two weakly Cauchy sequences is weakly Cauchy. -/
theorem IsWeaklyCauchySeq.add {u v : ℕ → E} (hu : IsWeaklyCauchySeq 𝕜 u)
    (hv : IsWeaklyCauchySeq 𝕜 v) : IsWeaklyCauchySeq 𝕜 (fun n ↦ u n + v n) := fun f ↦
  let ⟨lu, hlu⟩ := hu f; let ⟨lv, hlv⟩ := hv f
  ⟨lu + lv, by simpa only [map_add] using hlu.add hlv⟩

/-- Scalar multiples of a weakly Cauchy sequence are weakly Cauchy. -/
theorem IsWeaklyCauchySeq.smul {u : ℕ → E} (hu : IsWeaklyCauchySeq 𝕜 u) (c : 𝕜) :
    IsWeaklyCauchySeq 𝕜 (fun n ↦ c • u n) := fun f ↦
  let ⟨l, hl⟩ := hu f; ⟨c * l, by simpa only [map_smul, smul_eq_mul] using hl.const_mul c⟩

/-- The negation of a weakly Cauchy sequence is weakly Cauchy. -/
theorem IsWeaklyCauchySeq.neg {u : ℕ → E} (hu : IsWeaklyCauchySeq 𝕜 u) :
    IsWeaklyCauchySeq 𝕜 (fun n ↦ -u n) := fun f ↦
  let ⟨l, hl⟩ := hu f; ⟨-l, by simpa only [map_neg] using hl.neg⟩

/-- The difference of two weakly Cauchy sequences is weakly Cauchy. -/
theorem IsWeaklyCauchySeq.sub {u v : ℕ → E} (hu : IsWeaklyCauchySeq 𝕜 u)
    (hv : IsWeaklyCauchySeq 𝕜 v) : IsWeaklyCauchySeq 𝕜 (fun n ↦ u n - v n) := fun f ↦
  let ⟨lu, hlu⟩ := hu f; let ⟨lv, hlv⟩ := hv f
  ⟨lu - lv, by simpa only [map_sub] using hlu.sub hlv⟩

end WeaklyCauchy

section WeaklyCauchyBounded

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Every weakly Cauchy sequence in a real or complex seminormed space is norm bounded. -/
theorem IsWeaklyCauchySeq.isBounded_range {u : ℕ → E} (hu : IsWeaklyCauchySeq 𝕜 u) :
    IsBounded (range u) :=
  (TauCeti.NormedSpace.isBounded_iff_forall_dual_isBounded 𝕜).2 fun f ↦ by
    obtain ⟨_, hl⟩ := hu f
    rw [← range_comp]
    exact isBounded_range_of_tendsto (fun n ↦ f (u n)) hl

end WeaklyCauchyBounded

/-! ### Weakly sequentially complete spaces -/

section WeaklySeqComplete

variable (𝕜 E : Type*) [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- A seminormed space `E` is *weakly sequentially complete* over `𝕜` if every weakly Cauchy
sequence in `E` converges weakly to some element of `E`. -/
def IsWeaklySeqComplete : Prop :=
  ∀ u : ℕ → E, IsWeaklyCauchySeq 𝕜 u →
    ∃ x : E, Tendsto (fun n ↦ toWeakSpace 𝕜 E (u n)) atTop (𝓝 (toWeakSpace 𝕜 E x))

theorem isWeaklySeqComplete_def :
    IsWeaklySeqComplete 𝕜 E ↔
      ∀ u : ℕ → E, IsWeaklyCauchySeq 𝕜 u →
        ∃ x : E, Tendsto (fun n ↦ toWeakSpace 𝕜 E (u n)) atTop (𝓝 (toWeakSpace 𝕜 E x)) := Iff.rfl

@[simp, grind =]
theorem isWeaklySeqComplete_iff :
    IsWeaklySeqComplete 𝕜 E ↔
      ∀ u : ℕ → E,
        (∀ f : StrongDual 𝕜 E, ∃ l : 𝕜, Tendsto (fun n ↦ f (u n)) atTop (𝓝 l)) →
        ∃ x : E, Tendsto (fun n ↦ toWeakSpace 𝕜 E (u n)) atTop (𝓝 (toWeakSpace 𝕜 E x)) := Iff.rfl

/-- Characterization of weak sequential completeness via continuous linear functionals. -/
theorem isWeaklySeqComplete_iff_forall_eval :
    IsWeaklySeqComplete 𝕜 E ↔
      ∀ u : ℕ → E, IsWeaklyCauchySeq 𝕜 u →
        ∃ x : E, ∀ f : StrongDual 𝕜 E, Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f x)) := by
  simp_rw [isWeaklySeqComplete_def, TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]

end WeaklySeqComplete

end NormedSpace

namespace ContinuousLinearEquiv

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

private theorem isWeaklySeqComplete_of_equiv (e : E ≃L[𝕜] F)
    (hE : NormedSpace.IsWeaklySeqComplete 𝕜 E) : NormedSpace.IsWeaklySeqComplete 𝕜 F := by
  intro u hu
  obtain ⟨x, hx⟩ := hE (fun n ↦ e.symm (u n)) (hu.map e.symm.toContinuousLinearMap)
  refine ⟨e x, TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.2 fun f ↦ ?_⟩
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] using
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hx (f.comp e.toContinuousLinearMap)

/-- Weak sequential completeness is invariant under continuous linear equivalence. -/
theorem isWeaklySeqComplete_iff (e : E ≃L[𝕜] F) :
    NormedSpace.IsWeaklySeqComplete 𝕜 E ↔ NormedSpace.IsWeaklySeqComplete 𝕜 F :=
  ⟨e.isWeaklySeqComplete_of_equiv, e.symm.isWeaklySeqComplete_of_equiv⟩

end ContinuousLinearEquiv

namespace NormedSpace

section WeaklySeqCompleteInstances

variable {𝕜 E : Type*} [RCLike 𝕜]

/-- A norm-closed subspace of a weakly sequentially complete real or complex seminormed space is
weakly sequentially complete. -/
theorem IsWeaklySeqComplete.closedSubmodule [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    (hE : IsWeaklySeqComplete 𝕜 E) {S : Submodule 𝕜 E} (hS : IsClosed (S : Set E)) :
    IsWeaklySeqComplete 𝕜 S := by
  intro u hu
  obtain ⟨x, hx⟩ := hE (fun n ↦ (u n : E)) (hu.map S.subtypeL)
  have hxS : x ∈ S := by
    let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
    have : IsScalarTower ℝ 𝕜 E := RestrictScalars.isScalarTower ℝ 𝕜 E
    exact (S.restrictScalars ℝ).convex.mem_of_tendsto_weak hS (fun n ↦ (u n).property) hx
  refine ⟨⟨x, hxS⟩, TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.2 fun g ↦ ?_⟩
  obtain ⟨G, hG, -⟩ := exists_extension_norm_eq S g
  have hlim := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hx G
  rw [show G x = g ⟨x, hxS⟩ from hG ⟨x, hxS⟩] at hlim
  simpa only [hG] using hlim

/-- Every reflexive normed space over `ℝ` or `ℂ` is weakly sequentially complete. -/
theorem isWeaklySeqComplete_of_surjective_inclusionInDoubleDual
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (hE : Function.Surjective (inclusionInDoubleDual 𝕜 E)) : IsWeaklySeqComplete 𝕜 E := by
  intro u hu
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hu.isBounded_range
  have hseq := TauCeti.isSeqCompact_toWeakSpace_of_isCompact
    (TauCeti.isCompact_toWeakSpace_closedBall hE 0 R)
  have hmem (n : ℕ) : toWeakSpace 𝕜 E (u n) ∈ toWeakSpace 𝕜 E '' closedBall (0 : E) R :=
    mem_image_of_mem _ (by simpa [mem_closedBall, dist_zero_right] using hR _ (mem_range_self n))
  obtain ⟨-, ⟨x, -, rfl⟩, φ, hφ, hlim⟩ := hseq hmem
  refine ⟨x, TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.2 fun f ↦ ?_⟩
  obtain ⟨l, hl⟩ := hu f
  have hEq : l = f x := tendsto_nhds_unique (hl.comp hφ.tendsto_atTop)
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hlim f)
  exact hEq ▸ hl

/-- Every finite-dimensional normed space over `ℝ` or `ℂ` is weakly sequentially complete. -/
theorem isWeaklySeqComplete_of_finiteDimensional
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] :
    IsWeaklySeqComplete 𝕜 E :=
  isWeaklySeqComplete_of_surjective_inclusionInDoubleDual
    TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional

/-- The sequence space `ℓᵖ(ι, 𝕜)` is weakly sequentially complete for every `1 < p < ∞`. -/
theorem isWeaklySeqComplete_lp {ι : Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp₁ : 1 < p) (hp : p ≠ ∞) : IsWeaklySeqComplete 𝕜 (lp (fun _ : ι ↦ 𝕜) p) :=
  isWeaklySeqComplete_of_surjective_inclusionInDoubleDual
    (lp.surjective_inclusionInDoubleDual hp₁ hp)

/-- The space `C₀(ℕ, 𝕜)` of scalar sequences vanishing at infinity is not weakly sequentially
complete: the partial sums `∑ k ∈ range n, e_k` form a weakly Cauchy sequence with no weak limit
in `C₀(ℕ, 𝕜)`. -/
theorem not_isWeaklySeqComplete_zeroAtInftyContinuousMap : ¬ IsWeaklySeqComplete 𝕜 C₀(ℕ, 𝕜) := by
  intro hwsc
  let u : ℕ → C₀(ℕ, 𝕜) := fun n ↦ ∑ k ∈ Finset.range n, ZeroAtInftyContinuousMap.single k (1 : 𝕜)
  have hu : IsWeaklyCauchySeq 𝕜 u := fun Λ ↦
    ⟨∑' k : ℕ, Λ (ZeroAtInftyContinuousMap.single k (1 : 𝕜)), by
      simpa only [u, map_sum] using
        (ZeroAtInftyContinuousMap.summable_norm_apply_single_one Λ).of_norm.hasSum.tendsto_sum_nat⟩
  obtain ⟨f, hf⟩ := hwsc u hu
  have hone (m : ℕ) : f m = 1 := by
    have hev := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hf
      (ZeroAtInftyContinuousMap.evalCLM 𝕜 m)
    simp only [ZeroAtInftyContinuousMap.evalCLM_apply] at hev
    have hconst : ∀ᶠ n in atTop, u n m = 1 := (eventually_gt_atTop m).mono fun n hn ↦ by
      rw [FunLike.coe_sum, Finset.sum_apply, Finset.sum_eq_single m]
      · simp [ZeroAtInftyContinuousMap.single_apply]
      · intro k _ hkm; simp [ZeroAtInftyContinuousMap.single_apply, Ne.symm hkm]
      · intro hnot; exact absurd (Finset.mem_range.2 hn) hnot
    exact tendsto_nhds_unique hev (tendsto_const_nhds.congr' (hconst.mono fun _ h ↦ h.symm))
  have hlim := f.tendsto_cofinite
  rw [(funext hone : ⇑f = fun _ ↦ (1 : 𝕜))] at hlim
  exact one_ne_zero (tendsto_const_nhds_iff.1 hlim)

end WeaklySeqCompleteInstances

/-! ### Weakly unconditionally Cauchy series -/

section WeaklyUnconditionallyCauchy

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

variable (𝕜) in
/-- A series `∑ x n` is *weakly unconditionally Cauchy* (WUC) if `∑ ‖f (x n)‖ < ∞` for every
continuous linear functional `f : StrongDual 𝕜 E`. -/
def IsWeaklyUnconditionallyCauchy (x : ℕ → E) : Prop :=
  ∀ f : StrongDual 𝕜 E, Summable (fun n ↦ ‖f (x n)‖)

theorem isWeaklyUnconditionallyCauchy_def {x : ℕ → E} :
    IsWeaklyUnconditionallyCauchy 𝕜 x ↔ ∀ f : StrongDual 𝕜 E, Summable (fun n ↦ ‖f (x n)‖) :=
  Iff.rfl

@[simp, grind =]
theorem isWeaklyUnconditionallyCauchy_iff {x : ℕ → E} :
    IsWeaklyUnconditionallyCauchy 𝕜 x ↔ ∀ f : StrongDual 𝕜 E, Summable (fun n ↦ ‖f (x n)‖) :=
  Iff.rfl

/-- Over a complete scalar field, every dual evaluation of a WUC series is summable. -/
theorem IsWeaklyUnconditionallyCauchy.summable_apply [CompleteSpace 𝕜] {x : ℕ → E}
    (hx : IsWeaklyUnconditionallyCauchy 𝕜 x) (f : StrongDual 𝕜 E) : Summable (fun n ↦ f (x n)) :=
  (hx f).of_norm

/-- Continuous linear maps preserve WUC series. -/
theorem IsWeaklyUnconditionallyCauchy.map {x : ℕ → E} (hx : IsWeaklyUnconditionallyCauchy 𝕜 x)
    (T : E →L[𝕜] F) : IsWeaklyUnconditionallyCauchy 𝕜 (fun n ↦ T (x n)) := fun f ↦ hx (f.comp T)

/-- Restricting a WUC series to any subset preserves absolute summability under every functional. -/
theorem IsWeaklyUnconditionallyCauchy.summable_indicator {x : ℕ → E}
    (hx : IsWeaklyUnconditionallyCauchy 𝕜 x) (A : Set ℕ) (f : StrongDual 𝕜 E) :
    Summable (fun n ↦ ‖f (A.indicator x n)‖) := by
  classical
  exact (hx f).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by by_cases hn : n ∈ A <;> simp [hn]

/-- Restricting a WUC series to any subset of indices yields a WUC series. -/
theorem IsWeaklyUnconditionallyCauchy.indicator {x : ℕ → E}
    (hx : IsWeaklyUnconditionallyCauchy 𝕜 x) (A : Set ℕ) :
    IsWeaklyUnconditionallyCauchy 𝕜 (A.indicator x) := fun f ↦ hx.summable_indicator A f

/-- The partial sums of a WUC series over a complete scalar field form a weakly Cauchy sequence. -/
theorem IsWeaklyUnconditionallyCauchy.isWeaklyCauchySeq_partialSum [CompleteSpace 𝕜]
    {x : ℕ → E} (hx : IsWeaklyUnconditionallyCauchy 𝕜 x) :
    IsWeaklyCauchySeq 𝕜 (fun N ↦ ∑ n ∈ Finset.range N, x n) := fun f ↦
  ⟨∑' n, f (x n), by simpa only [map_sum] using (hx.summable_apply f).hasSum.tendsto_sum_nat⟩

end WeaklyUnconditionallyCauchy

section WUCUniformBound

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **Uniform bound for WUC series**: by Banach--Steinhaus on the Banach space `StrongDual 𝕜 E`,
a weakly unconditionally Cauchy series satisfies `∑' n, ‖f (x n)‖ ≤ C * ‖f‖`. No completeness of
`E` is needed. -/
theorem IsWeaklyUnconditionallyCauchy.exists_tsum_norm_apply_le {x : ℕ → E}
    (hx : IsWeaklyUnconditionallyCauchy 𝕜 x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : StrongDual 𝕜 E, ∑' n, ‖f (x n)‖ ≤ C * ‖f‖ := by
  let T : ℕ → StrongDual 𝕜 E →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1 := fun N ↦
    ∑ n ∈ Finset.range N,
      (lp.singleContinuousLinearMap 𝕜 (fun _ : ℕ ↦ 𝕜) 1 n).comp
        (inclusionInDoubleDual 𝕜 E (x n))
  have hnorm (N : ℕ) (f : StrongDual 𝕜 E) : ‖T N f‖ = ∑ n ∈ Finset.range N, ‖f (x n)‖ := by
    have hval : T N f = ∑ n ∈ Finset.range N, lp.single 1 n (f (x n)) := by simp [T]
    rw [hval]
    simpa only [ENNReal.toReal_one, Real.rpow_one] using
      lp.norm_sum_single (E := fun _ : ℕ ↦ 𝕜) (p := 1) (by simp)
        (fun n ↦ f (x n)) (Finset.range N)
  obtain ⟨C, hC⟩ := banach_steinhaus (g := T) fun f ↦
    ⟨∑' n, ‖f (x n)‖, fun N ↦ hnorm N f ▸ (hx f).sum_le_tsum _ fun _ _ ↦ norm_nonneg _⟩
  refine ⟨C, (norm_nonneg (T 0)).trans (hC 0), fun f ↦
    le_of_tendsto (hx f).hasSum.tendsto_sum_nat (Eventually.of_forall fun N ↦ ?_)⟩
  calc ∑ n ∈ Finset.range N, ‖f (x n)‖ = ‖T N f‖ := (hnorm N f).symm
    _ ≤ ‖T N‖ * ‖f‖ := (T N).le_opNorm f
    _ ≤ C * ‖f‖ := mul_le_mul_of_nonneg_right (hC N) (norm_nonneg f)

end WUCUniformBound

/-! ### Subseries weakly convergent series -/

section SubseriesWeaklyConvergent

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

variable (𝕜) in
/-- A series `∑ x n` is *subseries weakly convergent* if for every subset `A : Set ℕ`, the
partial sums `∑ n ∈ range N, A.indicator x n` converge weakly to some element of `E`. -/
def IsSubseriesWeaklyConvergent (x : ℕ → E) : Prop :=
  ∀ A : Set ℕ, ∃ s : E, ∀ f : StrongDual 𝕜 E,
    Tendsto (fun N ↦ ∑ n ∈ Finset.range N, A.indicator (fun k ↦ f (x k)) n) atTop (𝓝 (f s))

theorem isSubseriesWeaklyConvergent_def {x : ℕ → E} :
    IsSubseriesWeaklyConvergent 𝕜 x ↔
      ∀ A : Set ℕ, ∃ s : E, ∀ f : StrongDual 𝕜 E,
        Tendsto (fun N ↦ ∑ n ∈ Finset.range N, A.indicator (fun k ↦ f (x k)) n)
          atTop (𝓝 (f s)) := Iff.rfl

@[simp, grind =]
theorem isSubseriesWeaklyConvergent_iff {x : ℕ → E} :
    IsSubseriesWeaklyConvergent 𝕜 x ↔
      ∀ A : Set ℕ, ∃ s : E, ∀ f : StrongDual 𝕜 E,
        Tendsto (fun N ↦ ∑ n ∈ Finset.range N, A.indicator (fun k ↦ f (x k)) n)
          atTop (𝓝 (f s)) := Iff.rfl

/-- Characterization of subseries weak convergence via convergence in `WeakSpace 𝕜 E`. -/
theorem isSubseriesWeaklyConvergent_iff_toWeakSpace {x : ℕ → E} :
    IsSubseriesWeaklyConvergent 𝕜 x ↔
      ∀ A : Set ℕ, ∃ s : E,
        Tendsto (fun N ↦ toWeakSpace 𝕜 E (∑ n ∈ Finset.range N, A.indicator x n))
          atTop (𝓝 (toWeakSpace 𝕜 E s)) := by
  classical
  refine forall_congr' fun A ↦ exists_congr fun s ↦ ?_
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  refine forall_congr' fun f ↦ ?_
  have heq (N : ℕ) : f (∑ n ∈ Finset.range N, A.indicator x n) =
      ∑ n ∈ Finset.range N, A.indicator (fun k ↦ f (x k)) n := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by by_cases hn : n ∈ A <;> simp [hn]
  simp_rw [heq]

/-- If every subseries has an unconditional weak sum (`HasSum` in `WeakSpace 𝕜 E`), then the
series is subseries weakly convergent. -/
theorem IsSubseriesWeaklyConvergent.of_forall_hasSum {x : ℕ → E}
    (h : ∀ A : Set ℕ, ∃ s : E,
      HasSum (fun n ↦ toWeakSpace 𝕜 E (A.indicator x n)) (toWeakSpace 𝕜 E s)) :
    IsSubseriesWeaklyConvergent 𝕜 x := by
  rw [isSubseriesWeaklyConvergent_iff_toWeakSpace]
  intro A
  obtain ⟨s, hs⟩ := h A
  exact ⟨s, by simpa only [map_sum] using hs.tendsto_sum_nat⟩

/-- Continuous linear maps preserve subseries weak convergence. -/
theorem IsSubseriesWeaklyConvergent.map {x : ℕ → E} (hx : IsSubseriesWeaklyConvergent 𝕜 x)
    (T : E →L[𝕜] F) : IsSubseriesWeaklyConvergent 𝕜 (fun n ↦ T (x n)) := fun A ↦
  let ⟨s, hs⟩ := hx A; ⟨T s, fun f ↦ hs (f.comp T)⟩

/-- In a weakly sequentially complete space over a complete scalar field, every WUC series is
subseries weakly convergent. -/
theorem IsWeaklyUnconditionallyCauchy.isSubseriesWeaklyConvergent [CompleteSpace 𝕜]
    (hE : IsWeaklySeqComplete 𝕜 E) {x : ℕ → E} (hx : IsWeaklyUnconditionallyCauchy 𝕜 x) :
    IsSubseriesWeaklyConvergent 𝕜 x := by
  rw [isSubseriesWeaklyConvergent_iff_toWeakSpace]
  exact fun A ↦ hE _ (hx.indicator A).isWeaklyCauchySeq_partialSum

end SubseriesWeaklyConvergent

/-! ### Auxiliary lemmas for Orlicz--Pettis -/

section Helpers

variable {𝕜 : Type*} [RCLike 𝕜]

private theorem norm_ofReal_add_ofReal_mul_I_le (r s : ℝ) :
    ‖(r : 𝕜) + (s : 𝕜) * RCLike.I‖ ≤ |r| + |s| := by
  have hI : ‖(RCLike.I : 𝕜)‖ ≤ 1 := by rw [RCLike.norm_I]; split_ifs <;> norm_num
  calc ‖(r : 𝕜) + (s : 𝕜) * RCLike.I‖
      ≤ ‖(r : 𝕜)‖ + ‖(s : 𝕜) * RCLike.I‖ := norm_add_le _ _
    _ = |r| + |s| * ‖(RCLike.I : 𝕜)‖ := by rw [RCLike.norm_ofReal, norm_mul, RCLike.norm_ofReal]
    _ ≤ |r| + |s| := by linarith [mul_le_of_le_one_right (abs_nonneg s) hI]

private theorem summable_abs_of_forall_subseries_tendsto {a : ℕ → ℝ}
    (ha : ∀ A : Set ℕ, ∃ l : ℝ,
      Tendsto (fun N ↦ ∑ n ∈ Finset.range N, A.indicator a n) atTop (𝓝 l)) :
    Summable fun n ↦ |a n| := by
  classical
  have hpos : Summable fun n ↦ ({k : ℕ | 0 ≤ a k} : Set ℕ).indicator a n := by
    obtain ⟨l, hl⟩ := ha {k : ℕ | 0 ≤ a k}
    have hnn (n : ℕ) : 0 ≤ ({k : ℕ | 0 ≤ a k} : Set ℕ).indicator a n := by
      by_cases h : 0 ≤ a n <;> simp [indicator, h]
    exact summable_of_sum_range_le hnn fun N ↦ (monotone_nat_of_le_succ fun k ↦ by
      rw [Finset.sum_range_succ]; linarith [hnn k]).ge_of_tendsto hl N
  have hneg : Summable fun n ↦ -({k : ℕ | a k < 0} : Set ℕ).indicator a n := by
    obtain ⟨l, hl⟩ := ha {k : ℕ | a k < 0}
    have hnn (n : ℕ) : 0 ≤ -({k : ℕ | a k < 0} : Set ℕ).indicator a n := by
      by_cases h : a n < 0
      · simp [indicator, h, h.le]
      · simp [indicator, h]
    have hlim : Tendsto (fun N ↦ ∑ n ∈ Finset.range N,
        -({k : ℕ | a k < 0} : Set ℕ).indicator a n) atTop (𝓝 (-l)) := by
      simpa only [Finset.sum_neg_distrib] using hl.neg
    exact summable_of_sum_range_le hnn fun N ↦ (monotone_nat_of_le_succ fun k ↦ by
      rw [Finset.sum_range_succ]; linarith [hnn k]).ge_of_tendsto hlim N
  refine (hpos.add hneg).congr fun n ↦ ?_
  by_cases h : 0 ≤ a n
  · simp [indicator, h, not_lt.2 h, abs_of_nonneg h]
  · simp [indicator, h, not_le.1 h, abs_of_neg (not_le.1 h)]

/-- Subseries weak convergence implies the weakly unconditionally Cauchy property. -/
theorem IsSubseriesWeaklyConvergent.isWeaklyUnconditionallyCauchy {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {x : ℕ → E}
    (hx : IsSubseriesWeaklyConvergent 𝕜 x) : IsWeaklyUnconditionallyCauchy 𝕜 x := by
  classical
  intro f
  have hproj (L : 𝕜 →L[ℝ] ℝ) : Summable fun n ↦ |L (f (x n))| :=
    summable_abs_of_forall_subseries_tendsto fun A ↦ by
      obtain ⟨s, hs⟩ := hx A
      refine ⟨L (f s), ((L.continuous.tendsto (f s)).comp (hs f)).congr fun N ↦ ?_⟩
      change L (∑ n ∈ Finset.range N, A.indicator (fun k ↦ f (x k)) n) = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by by_cases hn : n ∈ A <;> simp [hn]
  refine ((hproj (RCLike.reCLM (K := 𝕜))).add (hproj (RCLike.imCLM (K := 𝕜)))).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  calc ‖f (x n)‖ = ‖(RCLike.re (f (x n)) : 𝕜) + (RCLike.im (f (x n)) : 𝕜) * RCLike.I‖ := by
        rw [RCLike.re_add_im]
    _ ≤ |RCLike.re (f (x n))| + |RCLike.im (f (x n))| :=
        norm_ofReal_add_ofReal_mul_I_le (𝕜 := 𝕜) _ _

private theorem exists_simple_real_approx {r : ℕ → ℝ} {B : ℝ} (hB : ∀ j, |r j| ≤ B)
    {η : ℝ} (hη : 0 < η) :
    ∃ (I : Finset ℤ) (E : ℤ → Set ℕ),
      ∀ j : ℕ, |r j - ∑ z ∈ I, ((z : ℝ) * η) * (E z).indicator (fun _ ↦ (1 : ℝ)) j| ≤ η := by
  classical
  let q (j : ℕ) : ℤ := ⌊r j / η⌋
  let I : Finset ℤ := Finset.Icc ⌊-B / η⌋ ⌈B / η⌉
  let E (z : ℤ) : Set ℕ := {j : ℕ | q j = z}
  refine ⟨I, E, fun j ↦ ?_⟩
  have hmem : q j ∈ I := Finset.mem_Icc.2
    ⟨Int.floor_mono (div_le_div_of_nonneg_right (neg_le_of_abs_le (hB j)) hη.le),
      (Int.floor_le_ceil _).trans
        (Int.ceil_mono (div_le_div_of_nonneg_right (le_of_abs_le (hB j)) hη.le))⟩
  have hsum : ∑ z ∈ I, ((z : ℝ) * η) * (E z).indicator (fun _ ↦ (1 : ℝ)) j = (q j : ℝ) * η := by
    rw [Finset.sum_eq_single (q j)]
    · simp [E]
    · intro z _ hzq; simp [E, Ne.symm hzq]
    · intro hnot; exact absurd hmem hnot
  rw [hsum, abs_of_nonneg (sub_nonneg.2 ((le_div_iff₀ hη).1 (Int.floor_le (r j / η))))]
  linarith [(div_lt_iff₀ hη).1 (Int.lt_floor_add_one (r j / η))]

private theorem tsum_finset_indicator_mul {I : Finset ℤ} {E : ℤ → Set ℕ} {c : ℤ → 𝕜}
    {y : lp (fun _ : ℕ ↦ 𝕜) 1} :
    Summable (fun j ↦ (∑ z ∈ I, c z * (E z).indicator (fun _ ↦ (1 : 𝕜)) j) * y j) ∧
      (∑' j, (∑ z ∈ I, c z * (E z).indicator (fun _ ↦ (1 : 𝕜)) j) * y j) =
        ∑ z ∈ I, c z * ∑' j, (E z).indicator (fun i ↦ y i) j := by
  classical
  have hy : Summable fun j ↦ ‖y j‖ := (lp.hasSum_norm_one y).summable
  have hterm (z : ℤ) : Summable fun j ↦ (c z * (E z).indicator (fun _ ↦ (1 : 𝕜)) j) * y j :=
    Summable.of_norm_bounded (hy.mul_left ‖c z‖) fun j ↦ by
      rw [norm_mul, norm_mul]
      by_cases hj : j ∈ E z <;> simp [hj, mul_nonneg (norm_nonneg (c z)) (norm_nonneg _)]
  have hrew : (fun j ↦ (∑ z ∈ I, c z * (E z).indicator (fun _ ↦ (1 : 𝕜)) j) * y j) =
      fun j ↦ ∑ z ∈ I, (c z * (E z).indicator (fun _ ↦ (1 : 𝕜)) j) * y j := by
    ext j; exact Finset.sum_mul ..
  rw [hrew]
  refine ⟨summable_sum fun z _ ↦ hterm z, ?_⟩
  rw [Summable.tsum_finsetSum fun z _ ↦ hterm z]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [← tsum_mul_left]
  congr 1 with j
  by_cases hj : j ∈ E z <;> simp [hj]

/-- **Indicator-density + Schur criterion in `ℓ¹(ℕ, 𝕜)`**: if a norm-bounded sequence in `ℓ¹(ℕ, 𝕜)`
has vanishing subseries sums along every subset `A : Set ℕ`, then it converges to `0` in norm. -/
theorem tendsto_zero_lp_one_of_forall_indicator_tsum {v : ℕ → lp (fun _ : ℕ ↦ 𝕜) 1}
    (hbdd : ∃ M : ℝ, ∀ k, ‖v k‖ ≤ M)
    (hind : ∀ A : Set ℕ, Tendsto (fun k ↦ ∑' j, A.indicator (fun i ↦ v k i) j) atTop (𝓝 0)) :
    Tendsto v atTop (𝓝 0) := by
  classical
  refine lp.tendsto_of_tendsto_toWeakSpace_one
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.2 fun φ ↦ ?_)
  obtain ⟨M, hM⟩ := hbdd
  have hM0 : 0 ≤ M := (norm_nonneg (v 0)).trans (hM 0)
  let a : lp (fun _ : ℕ ↦ 𝕜) ∞ := (lp.dualEquiv 𝕜 ℕ ∞ 1 ENNReal.one_ne_top).symm φ
  have hφ (k : ℕ) : φ (v k) = ∑' j, a j * v k j := by
    have h := congrArg (fun g : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) ↦ g (v k))
      ((lp.dualEquiv 𝕜 ℕ ∞ 1 ENNReal.one_ne_top).apply_symm_apply φ)
    rw [lp.dualEquiv_apply] at h; exact h.symm
  have ha_le (j : ℕ) : ‖a j‖ ≤ ‖a‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero a j
  rw [Metric.tendsto_atTop]
  intro ε hε
  let η : ℝ := ε / (4 * (M + 1))
  have hη : 0 < η := by positivity
  obtain ⟨I, E, hE⟩ :=
    exists_simple_real_approx (fun j ↦ (RCLike.abs_re_le_norm (a j)).trans (ha_le j)) hη
  obtain ⟨J, F, hF⟩ :=
    exists_simple_real_approx (fun j ↦ (RCLike.abs_im_le_norm (a j)).trans (ha_le j)) hη
  let r' (j : ℕ) : ℝ := ∑ z ∈ I, ((z : ℝ) * η) * (E z).indicator (fun _ ↦ (1 : ℝ)) j
  let s' (j : ℕ) : ℝ := ∑ w ∈ J, ((w : ℝ) * η) * (F w).indicator (fun _ ↦ (1 : ℝ)) j
  let cI (z : ℤ) : 𝕜 := ((z : ℝ) * η : ℝ)
  let cJ (w : ℤ) : 𝕜 := (((w : ℝ) * η : ℝ) : 𝕜) * RCLike.I
  let a' (j : ℕ) : 𝕜 := (r' j : 𝕜) + (s' j : 𝕜) * RCLike.I
  have hr'_cast (j : ℕ) :
      (r' j : 𝕜) = ∑ z ∈ I, cI z * (E z).indicator (fun _ ↦ (1 : 𝕜)) j := by
    simp only [r', cI, map_sum, map_mul]
    exact Finset.sum_congr rfl fun z _ ↦ by by_cases hj : j ∈ E z <;> simp [hj]
  have hs'_cast (j : ℕ) :
      (s' j : 𝕜) * RCLike.I = ∑ w ∈ J, cJ w * (F w).indicator (fun _ ↦ (1 : 𝕜)) j := by
    simp only [s', cJ, map_sum, map_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun w _ ↦ by by_cases hj : j ∈ F w <;> simp [hj]
  have ha_approx (j : ℕ) : ‖a j - a' j‖ ≤ 2 * η := by
    have hdiff : a j - a' j = ((RCLike.re (a j) - r' j : ℝ) : 𝕜) +
        ((RCLike.im (a j) - s' j : ℝ) : 𝕜) * RCLike.I := by
      conv_lhs => rw [← RCLike.re_add_im (a j)]
      simp only [a', map_sub]; ring
    rw [hdiff]
    exact (norm_ofReal_add_ofReal_mul_I_le (𝕜 := 𝕜) _ _).trans (by linarith [hE j, hF j])
  have htsum_a' (k : ℕ) : Summable (fun j ↦ a' j * v k j) ∧ ∑' j, a' j * v k j =
      (∑ z ∈ I, cI z * ∑' j, (E z).indicator (fun i ↦ v k i) j) +
      (∑ w ∈ J, cJ w * ∑' j, (F w).indicator (fun i ↦ v k i) j) := by
    obtain ⟨h1s, h1e⟩ := tsum_finset_indicator_mul (I := I) (E := E) (c := cI) (y := v k)
    obtain ⟨h2s, h2e⟩ := tsum_finset_indicator_mul (I := J) (E := F) (c := cJ) (y := v k)
    have hrew : (fun j ↦ a' j * v k j) = fun j ↦
        (∑ z ∈ I, cI z * (E z).indicator (fun _ ↦ (1 : 𝕜)) j) * v k j +
        (∑ w ∈ J, cJ w * (F w).indicator (fun _ ↦ (1 : 𝕜)) j) * v k j := by
      ext j; simp only [a', hr'_cast, hs'_cast, add_mul]
    rw [hrew]
    exact ⟨h1s.add h2s, by rw [h1s.tsum_add h2s, h1e, h2e]⟩
  have ha'_zero : Tendsto (fun k ↦ ∑' j, a' j * v k j) atTop (𝓝 0) := by
    simp_rw [fun k ↦ (htsum_a' k).2]
    have h1 := tendsto_finsetSum I fun z _ ↦ (hind (E z)).const_mul (cI z)
    have h2 := tendsto_finsetSum J fun w _ ↦ (hind (F w)).const_mul (cJ w)
    simpa using h1.add h2
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 ha'_zero) (ε / 2) (half_pos hε)
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [map_zero, dist_zero_right, hφ k]
  have hv_sum : Summable fun j ↦ ‖v k j‖ := (lp.hasSum_norm_one (v k)).summable
  have hsum_a : Summable fun j ↦ a j * v k j :=
    Summable.of_norm_bounded (hv_sum.mul_left ‖a‖) fun j ↦ by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (ha_le j) (norm_nonneg _)
  have hnorm_diff : Summable fun j ↦ ‖(a j - a' j) * v k j‖ :=
    (hv_sum.mul_left (2 * η)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (ha_approx j) (norm_nonneg _)
  have hdiff_le : ‖(∑' j, a j * v k j) - ∑' j, a' j * v k j‖ ≤ 2 * η * M := by
    rw [← hsum_a.tsum_sub (htsum_a' k).1]
    have heq : (fun j ↦ a j * v k j - a' j * v k j) = fun j ↦ (a j - a' j) * v k j := by
      ext j; ring
    rw [heq]
    calc ‖∑' j, (a j - a' j) * v k j‖
        ≤ ∑' j, ‖(a j - a' j) * v k j‖ := norm_tsum_le_tsum_norm hnorm_diff
      _ ≤ ∑' j, (2 * η) * ‖v k j‖ := hnorm_diff.tsum_le_tsum
            (fun j ↦ by
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_right (ha_approx j) (norm_nonneg _))
            (hv_sum.mul_left (2 * η))
      _ = (2 * η) * ‖v k‖ := by rw [tsum_mul_left, (lp.hasSum_norm_one (v k)).tsum_eq]
      _ ≤ 2 * η * M := mul_le_mul_of_nonneg_left (hM k) (by positivity)
  have h2ηM : 2 * η * M < ε / 2 := by
    have hpos : 0 < M + 1 := by linarith
    calc 2 * η * M = ε / 2 * (M / (M + 1)) := by dsimp [η]; field_simp; ring
      _ < ε / 2 * 1 := by gcongr; exact (div_lt_one hpos).2 (by linarith)
      _ = ε / 2 := mul_one _
  calc ‖∑' j, a j * v k j‖
      = ‖((∑' j, a j * v k j) - ∑' j, a' j * v k j) + ∑' j, a' j * v k j‖ := by ring_nf
    _ ≤ ‖(∑' j, a j * v k j) - ∑' j, a' j * v k j‖ + ‖∑' j, a' j * v k j‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hdiff_le.trans_lt h2ηM)
        (by simpa [dist_zero_right] using hN k hk)
    _ = ε := add_halves ε

private theorem hasSum_block_indicator {α : Type*} [AddCommGroup α] [TopologicalSpace α]
    {F : ℕ → Finset ℕ} (hF : Pairwise (Function.onFun Disjoint F))
    {A : Set ℕ} {g : ℕ → α} {s : α}
    (hs : HasSum ((⋃ j ∈ A, (F j : Set ℕ)).indicator g) s) :
    HasSum (fun j ↦ A.indicator (fun i ↦ ∑ m ∈ F i, g m) j) s := by
  classical
  set B : Set ℕ := ⋃ j ∈ A, (F j : Set ℕ)
  rw [HasSum, SummationFilter.unconditional_filter, _root_.tendsto_nhds] at hs ⊢
  intro U hU hsU
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hs U hU hsU)
  have hpick (m : ℕ) : ∃ j : ℕ, m ∈ B → j ∈ A ∧ m ∈ F j := by
    by_cases hm : m ∈ B
    · obtain ⟨j, hjA, hmj⟩ := mem_iUnion₂.1 hm; exact ⟨j, fun _ ↦ ⟨hjA, hmj⟩⟩
    · exact ⟨0, fun h ↦ absurd h hm⟩
  choose idx hidx using hpick
  refine eventually_atTop.2 ⟨(K.filter (· ∈ B)).image idx, fun S hS ↦ ?_⟩
  let T : Finset ℕ := (S.filter (· ∈ A)).biUnion F
  have hsum_eq : ∑ j ∈ S, A.indicator (fun i ↦ ∑ m ∈ F i, g m) j = ∑ m ∈ T, B.indicator g m := by
    calc ∑ j ∈ S, A.indicator (fun i ↦ ∑ m ∈ F i, g m) j
        = ∑ j ∈ S.filter (· ∈ A), ∑ m ∈ F j, g m := by
          simp_rw [indicator_apply]; exact (Finset.sum_filter ..).symm
      _ = ∑ m ∈ T, g m := (Finset.sum_biUnion fun i _ j _ hij ↦ hF hij).symm
      _ = ∑ m ∈ T, B.indicator g m := Finset.sum_congr rfl fun m hm ↦ by
          obtain ⟨j, hj, hmj⟩ := Finset.mem_biUnion.1 hm
          have hmB : m ∈ B := mem_biUnion (Finset.mem_filter.1 hj).2 (Finset.mem_coe.2 hmj)
          simp [hmB]
  let T' : Finset ℕ := T ∪ K.filter (· ∉ B)
  have hKT' : K ⊆ T' := fun m hmK ↦ by
    by_cases hmB : m ∈ B
    · obtain ⟨hjA, hmj⟩ := hidx m hmB
      have hjS := hS (Finset.mem_image_of_mem idx (Finset.mem_filter.2 ⟨hmK, hmB⟩))
      exact Finset.mem_union_left _
        (Finset.mem_biUnion.2 ⟨idx m, Finset.mem_filter.2 ⟨hjS, hjA⟩, hmj⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hmK, hmB⟩)
  have hsum_T' : ∑ m ∈ T, B.indicator g m = ∑ m ∈ T', B.indicator g m :=
    Finset.sum_subset Finset.subset_union_left fun m hmT' hmT ↦ by
      rcases Finset.mem_union.1 hmT' with h | h
      · exact absurd h hmT
      · simp [(Finset.mem_filter.1 h).2]
  change ∑ j ∈ S, A.indicator (fun i ↦ ∑ m ∈ F i, g m) j ∈ U
  rw [hsum_eq, hsum_T']
  exact hK T' hKT'

private theorem exists_pairwise_disjoint_blocks {E : Type*} [SeminormedAddCommGroup E]
    {x : ℕ → E} {ε : ℝ}
    (hstep : ∀ s₀ : Finset ℕ, ∃ t : Finset ℕ, Disjoint t s₀ ∧ ε ≤ ‖∑ n ∈ t, x n‖) :
    ∃ F : ℕ → Finset ℕ, Pairwise (Function.onFun Disjoint F) ∧
      ∀ k, ε ≤ ‖∑ n ∈ F k, x n‖ := by
  choose pick hdisj hnorm using hstep
  let U : ℕ → Finset ℕ := fun k ↦ (fun s ↦ s ∪ pick s)^[k] ∅
  let F : ℕ → Finset ℕ := fun k ↦ pick (U k)
  have hU_succ (k : ℕ) : U (k + 1) = U k ∪ F k := by simp only [U, F, Function.iterate_succ_apply']
  have hU_mono : Monotone U := monotone_nat_of_le_succ fun k ↦ by
    rw [hU_succ]; exact Finset.subset_union_left
  have hF_sub (k : ℕ) : F k ⊆ U (k + 1) := by rw [hU_succ]; exact Finset.subset_union_right
  refine ⟨F, fun j k hjk ↦ ?_, fun k ↦ hnorm (U k)⟩
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · exact (hdisj (U k)).symm.mono_left ((hF_sub j).trans (hU_mono hlt))
  · exact (hdisj (U j)).mono_right ((hF_sub k).trans (hU_mono hgt))

end Helpers

/-! ### The Orlicz--Pettis theorem and Orlicz's theorem (1929) -/

section OrliczPettis

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

private theorem mem_closure_span_of_subseries_limit {x : ℕ → E} {A : Set ℕ} {s : E}
    (hs : ∀ f : StrongDual 𝕜 E,
      Tendsto (fun N ↦ ∑ n ∈ Finset.range N, A.indicator (fun k ↦ f (x k)) n) atTop (𝓝 (f s))) :
    s ∈ (Submodule.span 𝕜 (range x)).topologicalClosure := by
  classical
  let X := (Submodule.span 𝕜 (range x)).topologicalClosure
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  have : IsScalarTower ℝ 𝕜 E := RestrictScalars.isScalarTower ℝ 𝕜 E
  have hlim : Tendsto (fun N ↦ toWeakSpace 𝕜 E (∑ n ∈ Finset.range N, A.indicator x n))
      atTop (𝓝 (toWeakSpace 𝕜 E s)) :=
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.2 fun f ↦
      (hs f).congr fun N ↦ by
        rw [map_sum]
        exact Finset.sum_congr rfl fun n _ ↦ by by_cases hn : n ∈ A <;> simp [hn]
  refine (X.restrictScalars ℝ).convex.mem_of_tendsto_weak (Submodule.isClosed_topologicalClosure _)
    (fun N ↦ Submodule.sum_mem X fun n _ ↦ ?_) hlim
  by_cases hn : n ∈ A
  · simpa [hn] using Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self n))
  · simp [hn]

private theorem cauchy_of_isSubseriesWeaklyConvergent {x : ℕ → E}
    (hx : IsSubseriesWeaklyConvergent 𝕜 x) :
    ∀ ε > 0, ∃ s₀ : Finset ℕ, ∀ t : Finset ℕ, Disjoint t s₀ → ‖∑ n ∈ t, x n‖ < ε := by
  classical
  by_contra hnot
  push Not at hnot
  obtain ⟨ε, hε, hstep⟩ := hnot
  obtain ⟨F, hF_pair, hF_norm⟩ := exists_pairwise_disjoint_blocks hstep
  let X : Submodule 𝕜 E := (Submodule.span 𝕜 (range x)).topologicalClosure
  have : TopologicalSpace.SeparableSpace X :=
    (by simpa [X] using (countable_range x).isSeparable.span.closure :
      TopologicalSpace.IsSeparable (X : Set E)).separableSpace
  have hx_mem (n : ℕ) : x n ∈ X :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self n))
  let xX : ℕ → X := fun n ↦ ⟨x n, hx_mem n⟩
  let uX : ℕ → X := fun k ↦ ∑ n ∈ F k, xX n
  have huX_norm (k : ℕ) : ε ≤ ‖uX k‖ := by
    simpa [show (uX k : E) = ∑ n ∈ F k, x n by simp [uX, xX]] using hF_norm k
  have hwucE : IsWeaklyUnconditionallyCauchy 𝕜 x := hx.isWeaklyUnconditionallyCauchy
  have hwucX : IsWeaklyUnconditionallyCauchy 𝕜 xX := fun f ↦ by
    obtain ⟨G, hG, -⟩ := exists_extension_norm_eq X f
    exact (hwucE G).congr fun n ↦ by simp [hG (xX n), xX]
  obtain ⟨C, hC0, hC⟩ := hwucX.exists_tsum_norm_apply_le
  choose g hg_norm hg_apply using fun k ↦ exists_dual_vector'' 𝕜 (uX k)
  let K : Set (WeakDual 𝕜 X) := WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual 𝕜 X) 1
  have hK : IsCompact K := WeakDual.isCompact_closedBall (0 : StrongDual 𝕜 X) 1
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : TopologicalSpace.MetrizableSpace K := WeakDual.metrizable_of_isCompact 𝕜 X K hK
  have hgK (k : ℕ) : StrongDual.toWeakDual (g k) ∈ K := by
    simpa [K, mem_closedBall, dist_zero_right] using hg_norm k
  obtain ⟨glimK, σ, hσ, hglim⟩ := SeqCompactSpace.tendsto_subseq
    (fun k ↦ (⟨StrongDual.toWeakDual (g k), hgK k⟩ : K))
  let glim : StrongDual 𝕜 X := WeakDual.toStrongDual glimK.val
  have hglim_norm : ‖glim‖ ≤ 1 := by
    have hmem : glimK.val ∈ K := glimK.property
    simpa only [K, glim, mem_preimage, mem_closedBall, dist_zero_right] using hmem
  have hglim_eval (y : X) : Tendsto (fun k ↦ g (σ k) y) atTop (𝓝 (glim y)) :=
    (WeakDual.continuous_eval continuous_id y).continuousAt.tendsto.comp
      ((continuous_subtypeVal.tendsto glimK).comp hglim)
  let h : ℕ → StrongDual 𝕜 X := fun k ↦ g (σ k) - glim
  have hh_norm (k : ℕ) : ‖h k‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by linarith [hg_norm (σ k), hglim_norm])
  have hh_eval (y : X) : Tendsto (fun k ↦ h k y) atTop (𝓝 0) := by
    simpa [h] using (hglim_eval y).sub_const (glim y)
  have hFσ_pair : Pairwise (Function.onFun Disjoint (F ∘ σ)) :=
    fun i j hij ↦ hF_pair (hσ.injective.ne hij)
  have hblock_sum (f : StrongDual 𝕜 X) :
      Summable (fun j ↦ ‖f (uX (σ j))‖) ∧ ∑' j, ‖f (uX (σ j))‖ ≤ C * ‖f‖ := by
    have hfin (S : Finset ℕ) : ∑ j ∈ S, ‖f (uX (σ j))‖ ≤ ∑' n, ‖f (xX n)‖ :=
      calc ∑ j ∈ S, ‖f (uX (σ j))‖
          = ∑ j ∈ S, ‖∑ n ∈ F (σ j), f (xX n)‖ := by simp [uX, map_sum]
        _ ≤ ∑ j ∈ S, ∑ n ∈ F (σ j), ‖f (xX n)‖ := Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _
        _ = ∑ n ∈ S.biUnion (F ∘ σ), ‖f (xX n)‖ :=
            (Finset.sum_biUnion fun i _ j _ hij ↦ hFσ_pair hij).symm
        _ ≤ ∑' n, ‖f (xX n)‖ := (hwucX f).sum_le_tsum _ fun _ _ ↦ norm_nonneg _
    have hsum := summable_of_sum_le (fun _ ↦ norm_nonneg _) hfin
    exact ⟨hsum, (hsum.tsum_le_of_sum_le hfin).trans (hC f)⟩
  let v : ℕ → lp (fun _ : ℕ ↦ 𝕜) 1 := fun k ↦
    ⟨fun j ↦ h k (uX (σ j)), memℓp_gen (by simpa using (hblock_sum (h k)).1)⟩
  have hv_bdd : ∃ M : ℝ, ∀ k, ‖v k‖ ≤ M := ⟨2 * C, fun k ↦ by
    rw [← (lp.hasSum_norm_one (v k)).tsum_eq]
    calc ∑' j, ‖h k (uX (σ j))‖ ≤ C * ‖h k‖ := (hblock_sum (h k)).2
      _ ≤ C * 2 := mul_le_mul_of_nonneg_left (hh_norm k) hC0
      _ = 2 * C := mul_comm _ _⟩
  have hv_ind (A : Set ℕ) :
      Tendsto (fun k ↦ ∑' j, A.indicator (fun i ↦ v k i) j) atTop (𝓝 0) := by
    set B : Set ℕ := ⋃ j ∈ A, (F (σ j) : Set ℕ)
    obtain ⟨sB, hsB⟩ := hx B
    let sBX : X := ⟨sB, mem_closure_span_of_subseries_limit hsB⟩
    have hEq (k : ℕ) : (∑' j, A.indicator (fun i ↦ v k i) j) = h k sBX := by
      obtain ⟨G, hG, -⟩ := exists_extension_norm_eq X (h k)
      have hsumB : Summable (B.indicator (fun n ↦ G (x n))) :=
        ((hwucE.summable_indicator B G).congr fun n ↦ by
          by_cases hn : n ∈ B <;> simp [hn]).of_norm
      have htsum : ∑' n, B.indicator (fun n ↦ G (x n)) n = G sB :=
        tendsto_nhds_unique hsumB.hasSum.tendsto_sum_nat (hsB G)
      have hBsumG : HasSum (B.indicator (fun n ↦ G (x n))) (G sB) := by
        rw [← htsum]; exact hsumB.hasSum
      have hBsum : HasSum (B.indicator (fun n ↦ h k (xX n))) (h k sBX) := by
        have hfun : B.indicator (fun n ↦ h k (xX n)) = B.indicator (fun n ↦ G (x n)) := by
          ext n; by_cases hn : n ∈ B <;> simp [hn, hG (xX n), xX]
        rw [hfun, ← hG sBX]; exact hBsumG
      have hreg := hasSum_block_indicator hFσ_pair hBsum
      have hsimp : (fun j ↦ A.indicator (fun i ↦ ∑ m ∈ F (σ i), h k (xX m)) j) =
          fun j ↦ A.indicator (fun i ↦ v k i) j := by
        ext j; by_cases hj : j ∈ A <;> simp [hj, v, uX, map_sum]
      exact (hsimp ▸ hreg).tsum_eq
    simp_rw [hEq]; exact hh_eval sBX
  have hv_zero := tendsto_zero_lp_one_of_forall_indicator_tsum hv_bdd hv_ind
  have hdiag : Tendsto (fun k ↦ ‖h k (uX (σ k))‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ lp.norm_apply_le_norm one_ne_zero (v k) k) (by simpa using hv_zero.norm)
  have hsum_zero : Tendsto (fun k ↦ ‖h k (uX (σ k))‖ + ‖glim (uX (σ k))‖) atTop (𝓝 0) := by
    simpa using hdiag.add (hblock_sum glim).1.tendsto_atTop_zero
  obtain ⟨k, hk⟩ := (hsum_zero.eventually (gt_mem_nhds hε)).exists
  have hge : ε ≤ ‖h k (uX (σ k))‖ + ‖glim (uX (σ k))‖ :=
    calc ε ≤ ‖uX (σ k)‖ := huX_norm (σ k)
      _ = ‖((‖uX (σ k)‖ : ℝ) : 𝕜)‖ := by rw [RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
      _ = ‖g (σ k) (uX (σ k))‖ := by rw [← hg_apply (σ k)]
      _ = ‖h k (uX (σ k)) + glim (uX (σ k))‖ := by simp [h]
      _ ≤ ‖h k (uX (σ k))‖ + ‖glim (uX (σ k))‖ := norm_add_le _ _
  exact hge.not_gt hk

/-- **Orlicz--Pettis theorem** (`HasSum` form): in any real or complex seminormed space (with no
completeness assumption), if a series is subseries weakly convergent and `s` is the weak limit of
its full partial sums, then `HasSum x s` in the norm topology. -/
theorem IsSubseriesWeaklyConvergent.hasSum {x : ℕ → E}
    (hx : IsSubseriesWeaklyConvergent 𝕜 x) {s : E}
    (hs : Tendsto (fun N ↦ toWeakSpace 𝕜 E (∑ n ∈ Finset.range N, x n))
      atTop (𝓝 (toWeakSpace 𝕜 E s))) : HasSum x s := by
  classical
  rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨s₀, hs₀⟩ := cauchy_of_isSubseriesWeaklyConvergent hx (ε / 2) (half_pos hε)
  refine ⟨s₀, fun t ht ↦ ?_⟩
  let M : ℕ := t.sup id + 1
  have ht_sub (k : ℕ) : t ⊆ Finset.range (M + k) := fun n hn ↦ by
    have hle : n ≤ t.sup id := Finset.le_sup (f := id) hn
    exact Finset.mem_range.2 (by omega)
  have hball (k : ℕ) : ∑ n ∈ Finset.range (M + k), x n ∈ closedBall (∑ n ∈ t, x n) (ε / 2) := by
    rw [mem_closedBall, dist_eq_norm, ← Finset.sum_sdiff_eq_sub (ht_sub k)]
    exact (hs₀ _ (Finset.sdiff_disjoint.mono_right ht)).le
  have hlim : Tendsto (fun k ↦ toWeakSpace 𝕜 E (∑ n ∈ Finset.range (M + k), x n))
      atTop (𝓝 (toWeakSpace 𝕜 E s)) :=
    hs.comp ((tendsto_add_atTop_nat M).congr fun k ↦ Nat.add_comm k M)
  have hs_mem : s ∈ closedBall (∑ n ∈ t, x n) (ε / 2) := by
    let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
    have : IsScalarTower ℝ 𝕜 E := RestrictScalars.isScalarTower ℝ 𝕜 E
    exact (convex_closedBall _ _).mem_of_tendsto_weak isClosed_closedBall hball hlim
  have hdist : dist (∑ n ∈ t, x n) s ≤ ε / 2 := by simpa [mem_closedBall, dist_comm] using hs_mem
  linarith

/-- **Orlicz--Pettis theorem** (`Summable` form): every subseries weakly convergent series in a
real or complex seminormed space is unconditionally (norm) summable. No completeness hypothesis on
`E` is required. -/
theorem IsSubseriesWeaklyConvergent.summable {x : ℕ → E}
    (hx : IsSubseriesWeaklyConvergent 𝕜 x) : Summable x := by
  obtain ⟨s, hs⟩ := (isSubseriesWeaklyConvergent_iff_toWeakSpace.1 hx) univ
  exact ⟨s, hx.hasSum (by simpa only [indicator_univ] using hs)⟩

/-- **Orlicz's theorem (1929)** (`HasSum` existence form): in a weakly sequentially complete real
or complex seminormed space, every weakly unconditionally Cauchy series has an unconditional norm
sum. -/
theorem IsWeaklyUnconditionallyCauchy.hasSum_of_isWeaklySeqComplete
    (hE : IsWeaklySeqComplete 𝕜 E) {x : ℕ → E} (hx : IsWeaklyUnconditionallyCauchy 𝕜 x) :
    ∃ s : E, HasSum x s :=
  (hx.isSubseriesWeaklyConvergent hE).summable

/-- **Orlicz's theorem (1929)** (`Summable` form): in a weakly sequentially complete real or
complex seminormed space, every weakly unconditionally Cauchy series is unconditionally summable
in norm. -/
theorem IsWeaklyUnconditionallyCauchy.summable_of_isWeaklySeqComplete
    (hE : IsWeaklySeqComplete 𝕜 E) {x : ℕ → E} (hx : IsWeaklyUnconditionallyCauchy 𝕜 x) :
    Summable x :=
  (hx.isSubseriesWeaklyConvergent hE).summable

end OrliczPettis

/-! ### Positive and negative nontrivial witnesses -/

section Witnesses

/-- Positive witness: the Hilbert sequence space `ℓ²(ℕ, 𝕜)` is weakly sequentially complete. -/
theorem isWeaklySeqComplete_lp_two (𝕜 : Type*) [RCLike 𝕜] :
    IsWeaklySeqComplete 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) :=
  isWeaklySeqComplete_lp (by norm_num) (by simp)

/-- Positive witness: the geometric coordinate series `n ↦ 2⁻ⁿ e_n` in `ℓ²(ℕ, 𝕜)` is weakly
unconditionally Cauchy. -/
theorem isWeaklyUnconditionallyCauchy_geometric_lp_two (𝕜 : Type*) [RCLike 𝕜] :
    IsWeaklyUnconditionallyCauchy 𝕜
      (fun n : ℕ ↦ ((2 : 𝕜)⁻¹ ^ n) • lp.single (E := fun _ : ℕ ↦ 𝕜) 2 n (1 : 𝕜)) := by
  intro f
  refine (summable_geometric_two.mul_left ‖f‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  let v : lp (fun _ : ℕ ↦ 𝕜) 2 := lp.single 2 n (1 : 𝕜)
  have hv : ‖v‖ = 1 := by simp [v, lp.norm_single]
  have h2 : ‖(2 : 𝕜)‖ = 2 := by
    simpa only [RCLike.norm_ofReal, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] using
      congrArg norm (show (2 : 𝕜) = ((2 : ℝ) : 𝕜) by norm_cast)
  calc ‖f (((2 : 𝕜)⁻¹ ^ n) • v)‖ ≤ ‖f‖ * ‖((2 : 𝕜)⁻¹ ^ n) • v‖ := f.le_opNorm _
    _ = ‖f‖ * (1 / 2 : ℝ) ^ n := by
        rw [norm_smul, hv, mul_one, norm_pow, norm_inv, h2, one_div]

/-- Positive witness: the partial sums of the geometric coordinate series in `ℓ²(ℕ, 𝕜)` form a
weakly Cauchy sequence. -/
theorem isWeaklyCauchySeq_partialSum_geometric_lp_two (𝕜 : Type*) [RCLike 𝕜] :
    IsWeaklyCauchySeq 𝕜 (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
      ((2 : 𝕜)⁻¹ ^ n) • lp.single (E := fun _ : ℕ ↦ 𝕜) 2 n (1 : 𝕜)) :=
  (isWeaklyUnconditionallyCauchy_geometric_lp_two 𝕜).isWeaklyCauchySeq_partialSum

/-- Positive witness: the geometric coordinate series in `ℓ²(ℕ, 𝕜)` is subseries weakly
convergent. -/
theorem isSubseriesWeaklyConvergent_geometric_lp_two (𝕜 : Type*) [RCLike 𝕜] :
    IsSubseriesWeaklyConvergent 𝕜
      (fun n : ℕ ↦ ((2 : 𝕜)⁻¹ ^ n) • lp.single (E := fun _ : ℕ ↦ 𝕜) 2 n (1 : 𝕜)) :=
  (isWeaklyUnconditionallyCauchy_geometric_lp_two 𝕜).isSubseriesWeaklyConvergent
    (isWeaklySeqComplete_lp_two 𝕜)

/-- Positive witness: the geometric coordinate series in `ℓ²(ℕ, 𝕜)` is summable in norm. -/
theorem summable_geometric_lp_two (𝕜 : Type*) [RCLike 𝕜] :
    Summable (fun n : ℕ ↦ ((2 : 𝕜)⁻¹ ^ n) • lp.single (E := fun _ : ℕ ↦ 𝕜) 2 n (1 : 𝕜)) :=
  (isSubseriesWeaklyConvergent_geometric_lp_two 𝕜).summable

/-- Negative witness: the alternating sequence `n ↦ (-1)^n` in `ℝ` is not weakly Cauchy. -/
theorem not_isWeaklyCauchySeq_neg_one_pow :
    ¬ IsWeaklyCauchySeq ℝ (fun n : ℕ ↦ (-1 : ℝ) ^ n) := by
  intro h
  obtain ⟨l, hl⟩ := h (ContinuousLinearMap.id ℝ ℝ)
  have heven : Tendsto (fun k : ℕ ↦ (-1 : ℝ) ^ (2 * k)) atTop (𝓝 l) :=
    hl.comp (strictMono_mul_left_of_pos two_pos).tendsto_atTop
  have hodd : Tendsto (fun k : ℕ ↦ (-1 : ℝ) ^ (2 * k + 1)) atTop (𝓝 l) :=
    hl.comp ((strictMono_mul_left_of_pos two_pos).add_const 1).tendsto_atTop
  have h1 : (1 : ℝ) = l := tendsto_nhds_unique (by simp [pow_mul]) heven
  have h2 : (-1 : ℝ) = l := tendsto_nhds_unique (by simp [pow_add, pow_mul]) hodd
  linarith

/-- Negative witness: the constant sequence `1` in `ℝ` is not weakly unconditionally Cauchy. -/
theorem not_isWeaklyUnconditionallyCauchy_const_one :
    ¬ IsWeaklyUnconditionallyCauchy ℝ (fun _ : ℕ ↦ (1 : ℝ)) := by
  intro h
  have hsum : Summable (fun _ : ℕ ↦ (1 : ℝ)) := by simpa using h (ContinuousLinearMap.id ℝ ℝ)
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hsum.tendsto_atTop_zero)

/-- Negative witness: the constant sequence `1` in `ℝ` is not subseries weakly convergent. -/
theorem not_isSubseriesWeaklyConvergent_const_one :
    ¬ IsSubseriesWeaklyConvergent ℝ (fun _ : ℕ ↦ (1 : ℝ)) := fun h ↦
  not_isWeaklyUnconditionallyCauchy_const_one h.isWeaklyUnconditionallyCauchy

end Witnesses

end NormedSpace
