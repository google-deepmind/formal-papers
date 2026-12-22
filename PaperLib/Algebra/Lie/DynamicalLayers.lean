module

public import PaperLib.Algebra.Lie.DynamicalDecomposition

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Seminorm.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Contraction Bounds and Unit-Circle Layers for Dynamical Lie Automorphisms

This module complements `PaperLib.Algebra.Lie.DynamicalDecomposition` with asymptotic
contraction estimates on the stable (`𝔤⁻`) and unstable (`𝔤⁺`) subalgebras, together with the
real unit-circle polynomial filtration (`unitCircleLayer`) and induced complex scalar action
(`unitCircleComplexAction`) on the center subalgebra (`𝔤⁰`).

## Main declarations

* `LieEquiv.tendsto_pow_zero_of_mem_stable`: `ξ ^ k X → 0` for `X ∈ 𝔤⁻`.
* `LieEquiv.tendsto_symm_pow_zero_of_mem_unstable`: `(ξ⁻¹) ^ k X → 0` for `X ∈ 𝔤⁺`.
* `LieEquiv.exists_norm_pow_le_of_stable`: exponential operator norm bound on `𝔤⁻`.
* `LieEquiv.exists_norm_pow_le_of_unstable`: exponential operator norm bound on `𝔤⁺`.
* `LieEquiv.unitCirclePolyEnd`, `LieEquiv.unitCircleLayer`: real polynomial filtration of `𝔤⁰`.
* `LieEquiv.unitCircleComplexAction`: real-linear map representing complex scaling on each layer
  quotient `unitCircleLayer ξ α (j + 1) / unitCircleLayer ξ α j`.
* `LieEquiv.pow_sub_unitCircleComplexAction_mem`,
  `LieEquiv.pow_sub_real_smul_mem_unitCircleLayer`: exact congruence modulo lower layers.
* `LieEquiv.center_le_iSup_unitCircleLayer`: decomposition of `𝔤⁰` into unit-circle layers.

## References

* Thiago Cavalheiro, Alexandre Santana, João Cossich, Victor Ayala, *Controllability of
  discrete-time linear systems on solvable Lie groups*, arXiv:2302.00145 (2023) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Module.End TensorProduct
open scoped Topology

namespace LieEquiv

section Contraction

private theorem pow_apply_mem_norm_lt_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (f : Module.End ℂ V) {α : ℂ} {r : ℝ} (hr : ‖α‖ < r)
    {m : ℕ} {u : V} (hu : ((f - α • 1) ^ m) u = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ‖(f ^ k) u‖ ≤ C * r ^ k := by
  have hdecomp : f = α • (1 : Module.End ℂ V) + (f - α • 1) := by ext v; simp
  have hcomm : Commute (α • (1 : Module.End ℂ V)) (f - α • 1) := by
    ext v; simp [smul_sub]
  have hpow : ∀ k : ℕ, (f ^ k) u =
      ∑ j ∈ Finset.range (min m (k + 1)),
        (k.choose j : ℂ) • ((α ^ (k - j)) • (((f - α • 1) ^ j) u)) := by
    intro k
    nth_rw 1 [hdecomp, add_comm]
    rw [hcomm.symm.add_pow, LinearMap.sum_apply]
    calc ∑ j ∈ Finset.range (k + 1),
          ((((f - α • 1) ^ j * (α • (1 : Module.End ℂ V)) ^ (k - j)) *
            (k.choose j : Module.End ℂ V))) u
        = ∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℂ) • ((α ^ (k - j)) • (((f - α • 1) ^ j) u)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [mul_apply_eq_comp, smul_pow, smul_smul, mul_comm]
          module
      _ = ∑ j ∈ Finset.range (min m (k + 1)),
          (k.choose j : ℂ) • ((α ^ (k - j)) • (((f - α • 1) ^ j) u)) := by
          symm
          refine Finset.sum_subset (Finset.range_mono (min_le_right m (k + 1))) fun j hj hjn ↦ ?_
          rw [Finset.mem_range] at hj hjn
          have hle : m ≤ j := by omega
          simp [Module.End.pow_map_zero_of_le hle hu]
  have hrpos : 0 < r := (norm_nonneg α).trans_lt hr
  have hterm : ∀ j : ℕ, ∃ Cj : ℝ, 0 ≤ Cj ∧
      ∀ k : ℕ, (k.choose j : ℝ) * ‖α‖ ^ (k - j) * ‖(((f - α • 1) ^ j) u)‖ ≤ Cj * r ^ k := by
    intro j
    let q : ℝ := ‖α‖ / r
    have hq0 : 0 ≤ q := div_nonneg (norm_nonneg α) hrpos.le
    have hq1 : q < 1 := (div_lt_one hrpos).mpr hr
    have hlim : Tendsto (fun k : ℕ ↦ ((k + j).choose j : ℝ) * q ^ k) atTop (𝓝 0) := by
      have hle : ∀ k : ℕ,
          ((k + j).choose j : ℝ) * q ^ k ≤ ((k + j : ℝ) ^ j) * q ^ k := fun k ↦ by
        gcongr
        exact_mod_cast Nat.choose_le_pow (k + j) j
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
        (fun k ↦ by positivity) hle
      have hpow_lim : Tendsto (fun k : ℕ ↦ ((k : ℝ) ^ j) * q ^ k) atTop (𝓝 0) := by
        simpa using tendsto_pow_const_mul_const_pow_of_lt_one j hq0 hq1
      have hshift :
          Tendsto (fun k : ℕ ↦ (((k + j : ℕ) : ℝ) ^ j) * q ^ (k + j)) atTop (𝓝 0) :=
        hpow_lim.comp (tendsto_add_atTop_nat j)
      by_cases hq0' : q = 0
      · simp only [hq0']
        exact tendsto_const_nhds.congr' (by
          filter_upwards [eventually_ge_atTop 1] with k hk
          have hk0 : k ≠ 0 := by omega
          simp [hk0])
      · have hqpow : q ^ j ≠ 0 := pow_ne_zero j hq0'
        have hlim0 :
            Tendsto (fun k : ℕ ↦ (((k + j : ℕ) : ℝ) ^ j) * q ^ (k + j) / q ^ j) atTop (𝓝 0) := by
          simpa using hshift.div_const (q ^ j)
        exact hlim0.congr fun k ↦ by
          rw [pow_add, mul_div_assoc, mul_div_cancel_right₀ _ hqpow]; norm_cast
    have hbdd : BddAbove (Set.range fun k : ℕ ↦ ((k + j).choose j : ℝ) * q ^ k) :=
      hlim.bddAbove_range
    obtain ⟨B, hB⟩ := hbdd
    let B' := max B 0
    refine ⟨B' * r⁻¹ ^ j * ‖(((f - α • 1) ^ j) u)‖, by positivity, fun k ↦ ?_⟩
    by_cases hjk : k < j
    · rw [Nat.choose_eq_zero_of_lt hjk, Nat.cast_zero, zero_mul, zero_mul]
      positivity
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hjk)
      rw [Nat.add_sub_cancel_left]
      have hBd : ((j + d).choose j : ℝ) * q ^ d ≤ B' :=
        (hB ⟨d, by rw [add_comm j d]⟩).trans (le_max_left B 0)
      have hstep : ((j + d).choose j : ℝ) * ‖α‖ ^ d ≤ B' * r⁻¹ ^ j * r ^ (j + d) := by
        have hqpow : ‖α‖ ^ d = q ^ d * r ^ d := by
          rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero d hrpos.ne')]
        rw [hqpow, ← mul_assoc, pow_add r j d, inv_pow]
        have hmul : (B' * (r ^ j)⁻¹) * (r ^ j * r ^ d) = B' * r ^ d := by
          rw [mul_assoc, ← mul_assoc (r ^ j)⁻¹, inv_mul_cancel₀ (pow_ne_zero j hrpos.ne'),
            one_mul]
        rw [hmul]
        exact mul_le_mul_of_nonneg_right hBd (pow_nonneg hrpos.le d)
      rw [add_comm j d] at hstep ⊢
      calc ((d + j).choose j : ℝ) * ‖α‖ ^ d * ‖(((f - α • 1) ^ j) u)‖
          ≤ (B' * r⁻¹ ^ j * r ^ (d + j)) * ‖(((f - α • 1) ^ j) u)‖ :=
            mul_le_mul_of_nonneg_right hstep (norm_nonneg _)
        _ = (B' * r⁻¹ ^ j * ‖(((f - α • 1) ^ j) u)‖) * r ^ (d + j) := by ring
  choose Cj hCj0 hCjb using hterm
  refine ⟨∑ j ∈ Finset.range m, Cj j, Finset.sum_nonneg fun j _ ↦ hCj0 j, fun k ↦ ?_⟩
  rw [hpow k]
  calc ‖∑ j ∈ Finset.range (min m (k + 1)),
        (k.choose j : ℂ) • ((α ^ (k - j)) • (((f - α • 1) ^ j) u))‖
      ≤ ∑ j ∈ Finset.range (min m (k + 1)),
        ‖(k.choose j : ℂ) • ((α ^ (k - j)) • (((f - α • 1) ^ j) u))‖ := norm_sum_le _ _
    _ = ∑ j ∈ Finset.range (min m (k + 1)),
        (k.choose j : ℝ) * ‖α‖ ^ (k - j) * ‖(((f - α • 1) ^ j) u)‖ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [norm_smul, Complex.norm_natCast, Complex.norm_pow, mul_assoc]
    _ ≤ ∑ j ∈ Finset.range (min m (k + 1)), Cj j * r ^ k :=
        Finset.sum_le_sum fun j _ ↦ hCjb j k
    _ ≤ ∑ j ∈ Finset.range m, Cj j * r ^ k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (min_le_left m (k + 1)))
          (fun j _ _ ↦ mul_nonneg (hCj0 j) (pow_nonneg hrpos.le k))
    _ = (∑ j ∈ Finset.range m, Cj j) * r ^ k := (Finset.sum_mul _ _ _).symm

section ContractionTVS

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]
  [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [FiniteDimensional ℝ L]

/-- For `X ∈ 𝔤⁻` and any compatible topological vector space topology on `L`, `ξ ^ k X → 0`
as `k → ∞`. -/
theorem tendsto_pow_zero_of_mem_stable
    (ξ : L ≃ₗ⁅ℝ⁆ L) {X : L} (hX : X ∈ ξ.stableSubalgebra) :
    Tendsto (fun k : ℕ ↦ (((ξ : L →ₗ⁅ℝ⁆ L) : Module.End ℝ L) ^ k) X) atTop (𝓝 0) := by
  classical
  let bℂ := Module.Free.chooseBasis ℂ (ℂ ⊗[ℝ] L)
  let eℂ := bℂ.repr.trans (Finsupp.linearEquivFunOnFinite ℂ ℂ _)
  let f : Module.End ℂ (ℂ ⊗[ℝ] L) :=
    ((complexifiedMap ξ : ℂ ⊗[ℝ] L →ₗ⁅ℂ⁆ ℂ ⊗[ℝ] L) : Module.End ℂ (ℂ ⊗[ℝ] L))
  let f' : Module.End ℂ (Module.Free.ChooseBasisIndex ℂ (ℂ ⊗[ℝ] L) → ℂ) := eℂ.conj f
  have hf'_sub_pow : ∀ (α : ℂ) (m : ℕ) (u : ℂ ⊗[ℝ] L),
      ((f' - α • 1) ^ m) (eℂ u) = eℂ (((f - α • 1) ^ m) u) := fun α m u ↦ by
    induction m generalizing u with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ih]
      simp [f', LinearEquiv.conj_apply]
  have hf'_pow : ∀ (k : ℕ) (u : ℂ ⊗[ℝ] L), (f' ^ k) (eℂ u) = eℂ ((f ^ k) u) := fun k u ↦ by
    induction k generalizing u with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ih]
      simp [f', LinearEquiv.conj_apply]
  have htmul_pow : ∀ k : ℕ,
      (1 : ℂ) ⊗ₜ[ℝ] ((((ξ : L →ₗ⁅ℝ⁆ L) : Module.End ℝ L) ^ k) X) = (f ^ k) (1 ⊗ₜ[ℝ] X) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ← ih]
      change (1 : ℂ) ⊗ₜ[ℝ] (ξ ((((ξ : L →ₗ⁅ℝ⁆ L) : Module.End ℝ L) ^ k) X)) =
        f ((1 : ℂ) ⊗ₜ[ℝ] ((((ξ : L →ₗ⁅ℝ⁆ L) : Module.End ℝ L) ^ k) X))
      dsimp only [f]
      change (1 : ℂ) ⊗ₜ[ℝ] _ = complexifiedMap ξ _
      simp
  have htendℂ : Tendsto (fun k : ℕ ↦ (f' ^ k) (eℂ (1 ⊗ₜ[ℝ] X))) atTop (𝓝 0) := by
    rw [stableSubalgebra_def] at hX
    generalize hu : (1 : ℂ) ⊗ₜ[ℝ] X = u at hX
    clear hu
    induction hX using Submodule.iSup_induction' with
    | zero => simp
    | add a b _ _ ha hb => simpa only [map_add, zero_add] using ha.add hb
    | mem α a ha =>
      rw [Module.End.mem_maxGenEigenspace] at ha
      obtain ⟨m, hm⟩ := ha
      have hm' : ((f' - α.val • 1) ^ m) (eℂ a) = 0 := by rw [hf'_sub_pow, hm, map_zero]
      obtain ⟨r, hr1, hr2⟩ := exists_between α.property
      obtain ⟨C, _, hCb⟩ := pow_apply_mem_norm_lt_bound f' hr1 hm'
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
        (fun k ↦ norm_nonneg _) hCb
      simpa only [mul_zero] using tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one ((norm_nonneg _).trans_lt hr1).le hr2)
  have : Module.Finite ℝ (ℂ ⊗[ℝ] L) := Module.Finite.trans ℂ (ℂ ⊗[ℝ] L)
  have : FiniteDimensional ℝ (Module.Free.ChooseBasisIndex ℂ (ℂ ⊗[ℝ] L) → ℂ) :=
    Module.Finite.equiv (eℂ.restrictScalars ℝ)
  let R : (Module.Free.ChooseBasisIndex ℂ (ℂ ⊗[ℝ] L) → ℂ) →ₗ[ℝ] L :=
    (TauCeti.realPart L).comp (eℂ.symm.restrictScalars ℝ).toLinearMap
  have hR_cont : Continuous R := R.continuous_of_finiteDimensional
  have htend := (hR_cont.tendsto 0).comp htendℂ
  simp only [map_zero] at htend
  refine htend.congr fun k ↦ ?_
  rw [Function.comp_apply, hf'_pow, ← htmul_pow]
  simp [R]

/-- For `X ∈ 𝔤⁺` and any compatible topological vector space topology on `L`, `(ξ⁻¹) ^ k X → 0`
as `k → ∞`. -/
theorem tendsto_symm_pow_zero_of_mem_unstable
    (ξ : L ≃ₗ⁅ℝ⁆ L) {X : L} (hX : X ∈ ξ.unstableSubalgebra) :
    Tendsto (fun k : ℕ ↦ (((ξ.symm : L →ₗ⁅ℝ⁆ L) : Module.End ℝ L) ^ k) X) atTop (𝓝 0) := by
  apply tendsto_pow_zero_of_mem_stable ξ.symm
  rwa [stableSubalgebra_symm]

end ContractionTVS

private theorem seminorm_sum_le {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    (p : Seminorm ℝ V) (s : Finset ι) (f : ι → V) :
    p (∑ i ∈ s, f i) ≤ ∑ i ∈ s, p (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (map_add_le_add p _ _).trans (add_le_add_right ih _)

private theorem exists_coord_le_seminorm
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ V)
    (p : Seminorm ℝ V) (hp : ∀ v : V, p v = 0 → v = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ v : V, ‖fun i : ι ↦ b.repr v i‖ ≤ M * p v := by
  classical
  let e : V ≃ₗ[ℝ] (ι → ℝ) := b.repr.trans (Finsupp.linearEquivFunOnFinite ℝ ℝ ι)
  by_cases hnt : Nontrivial (ι → ℝ)
  · let φ : (ι → ℝ) → ℝ := fun c ↦ p (e.symm c)
    have hφ_cont : Continuous φ := by
      let B : ℝ := ∑ i : ι, p (b i)
      refine Metric.continuous_iff.mpr fun c ε hε ↦ ⟨ε / (B + 1), div_pos hε (by
        have hB : 0 ≤ B := Finset.sum_nonneg fun i _ ↦ apply_nonneg p (b i)
        linarith), fun c' hc' ↦ ?_⟩
      have hdiff : e.symm (c' - c) = ∑ i : ι, (c' i - c i) • b i := by
        rw [map_sub]
        have heq : ∀ x : ι → ℝ, e.symm x = ∑ i : ι, x i • b i := fun x ↦ by
          dsimp only [e]
          rw [LinearEquiv.trans_symm, LinearEquiv.trans_apply]
          exact b.equivFun_symm_apply x
        rw [heq c', heq c, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [sub_smul]
      have hle_sum : p (e.symm (c' - c)) ≤ B * dist c' c := by
        rw [hdiff]
        calc p (∑ i : ι, (c' i - c i) • b i)
            ≤ ∑ i : ι, p ((c' i - c i) • b i) := seminorm_sum_le p _ _
          _ = ∑ i : ι, |c' i - c i| * p (b i) := by
              refine Finset.sum_congr rfl fun i _ ↦ by rw [map_smul_eq_mul p, Real.norm_eq_abs]
          _ ≤ ∑ i : ι, dist c' c * p (b i) := by
              refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (apply_nonneg p _)
              simpa only [Real.norm_eq_abs, dist_eq_norm, Pi.sub_apply] using
                norm_le_pi_norm (c' - c) i
          _ = B * dist c' c := by
              rw [← Finset.mul_sum, mul_comm]
      have hsub : φ c' - φ c = p (e.symm c') - p (e.symm c) := rfl
      rw [Real.dist_eq, hsub]
      calc |p (e.symm c') - p (e.symm c)|
          ≤ p (e.symm c' - e.symm c) := by
            simpa only [Real.norm_eq_abs] using p.norm_sub_map_le_sub (e.symm c') (e.symm c)
        _ = p (e.symm (c' - c)) := by rw [← map_sub]
        _ ≤ B * dist c' c := hle_sum
        _ ≤ B * (ε / (B + 1)) := by
            have hB : 0 ≤ B := Finset.sum_nonneg fun i _ ↦ apply_nonneg p (b i)
            exact mul_le_mul_of_nonneg_left hc'.le hB
        _ < B * (ε / (B + 1)) + (ε / (B + 1)) := lt_add_of_pos_right _ (div_pos hε (by
            have hB : 0 ≤ B := Finset.sum_nonneg fun i _ ↦ apply_nonneg p (b i)
            linarith))
        _ = ε := by
            have hB : 0 ≤ B := Finset.sum_nonneg fun i _ ↦ apply_nonneg p (b i)
            field_simp [show B + 1 ≠ 0 by linarith]
    have hS_ne : (Metric.sphere (0 : ι → ℝ) 1).Nonempty :=
      NormedSpace.sphere_nonempty.mpr zero_le_one
    obtain ⟨c₀, hc₀_mem, hc₀_min⟩ :=
      (isCompact_sphere (0 : ι → ℝ) 1).exists_isMinOn hS_ne hφ_cont.continuousOn
    have hm_pos : 0 < φ c₀ := by
      have hnn : 0 ≤ φ c₀ := apply_nonneg p (e.symm c₀)
      refine lt_of_le_of_ne hnn fun h0 ↦ ?_
      have he0 : e.symm c₀ = 0 := hp _ h0.symm
      have hc0 : c₀ = 0 := by simpa using congrArg e he0
      rw [hc0, mem_sphere_zero_iff_norm, norm_zero] at hc₀_mem
      norm_num at hc₀_mem
    refine ⟨(φ c₀)⁻¹, (inv_pos.mpr hm_pos).le, fun v ↦ ?_⟩
    by_cases hv : e v = 0
    · change ‖e v‖ ≤ (φ c₀)⁻¹ * p v
      rw [hv, norm_zero]
      exact mul_nonneg (inv_pos.mpr hm_pos).le (apply_nonneg p v)
    · have hnv_pos : 0 < ‖e v‖ := norm_pos_iff.mpr hv
      let u : ι → ℝ := ‖e v‖⁻¹ • e v
      have hu_mem : u ∈ Metric.sphere (0 : ι → ℝ) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ hnv_pos.ne']
      have hm_le : φ c₀ ≤ φ u := hc₀_min hu_mem
      have hfu : φ u = ‖e v‖⁻¹ * p v := by
        dsimp [φ, u]
        rw [map_smul, map_smul_eq_mul p, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnv_pos),
          e.symm_apply_apply]
      rw [hfu] at hm_le
      have hle : φ c₀ * ‖e v‖ ≤ p v := by
        have := mul_le_mul_of_nonneg_left hm_le hnv_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hnv_pos.ne', one_mul, mul_comm] at this
      have hfin : ‖e v‖ ≤ (φ c₀)⁻¹ * p v := by
        have := mul_le_mul_of_nonneg_left hle (inv_pos.mpr hm_pos).le
        rwa [← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul] at this
      exact hfin
  · rw [not_nontrivial_iff_subsingleton] at hnt
    refine ⟨0, le_rfl, fun v ↦ ?_⟩
    have hv : (fun i : ι ↦ b.repr v i) = 0 := Subsingleton.elim _ _
    rw [hv, norm_zero, zero_mul]

private theorem seminorm_map_le_of_finiteDimensional
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (p : Seminorm ℝ V) (hp : ∀ v : V, p v = 0 → v = 0) (f : V →ₗ[ℝ] V) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v : V, p (f v) ≤ K * p v := by
  classical
  let b := Module.Free.chooseBasis ℝ V
  obtain ⟨M, hM0, hM⟩ := exists_coord_le_seminorm b p hp
  let B : ℝ := ∑ i, p (f (b i))
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ ↦ apply_nonneg p (f (b i))
  refine ⟨B * M, mul_nonneg hB0 hM0, fun v ↦ ?_⟩
  have hrep : f v = ∑ i, (b.repr v i) • f (b i) := by
    conv_lhs => rw [← b.sum_repr v]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul]
  rw [hrep]
  calc p (∑ i, (b.repr v i) • f (b i))
      ≤ ∑ i, p ((b.repr v i) • f (b i)) := seminorm_sum_le p _ _
    _ = ∑ i, |b.repr v i| * p (f (b i)) := by
        refine Finset.sum_congr rfl fun i _ ↦ by rw [map_smul_eq_mul p, Real.norm_eq_abs]
    _ ≤ ∑ i, (M * p v) * p (f (b i)) := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (apply_nonneg p _)
        exact (norm_le_pi_norm (fun j ↦ b.repr v j) i).trans (hM v)
    _ = (B * M) * p v := by
        rw [← Finset.mul_sum]; dsimp only [B]; ring

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]

/-- Exponential operator norm bound on `𝔤⁻`: for any definite seminorm `p` on `L`, there exist
`C > 0` and `σ ∈ (0, 1)` such that `p (ξ ^ k X) ≤ C * σ ^ k * p X` for all `k : ℕ` and
`X ∈ 𝔤⁻`. -/
theorem exists_norm_pow_le_of_stable
    (ξ : L ≃ₗ⁅ℝ⁆ L) (p : Seminorm ℝ L) (hp : ∀ x : L, p x = 0 → x = 0) :
    ∃ C > 0, ∃ σ ∈ Set.Ioo (0 : ℝ) 1, ∀ (k : ℕ) (X : L),
      X ∈ ξ.stableSubalgebra →
        p ((((ξ : L →ₗ⁅ℝ⁆ L) : Module.End ℝ L) ^ k) X) ≤ C * σ ^ k * p X := by
  classical
  let bℂ := Module.Free.chooseBasis ℂ (ℂ ⊗[ℝ] L)
  let eℂ := bℂ.repr.trans (Finsupp.linearEquivFunOnFinite ℂ ℂ _)
  let f : Module.End ℂ (ℂ ⊗[ℝ] L) :=
    ((complexifiedMap ξ : ℂ ⊗[ℝ] L →ₗ⁅ℂ⁆ ℂ ⊗[ℝ] L) : Module.End ℂ (ℂ ⊗[ℝ] L))
  let f' : Module.End ℂ (Module.Free.ChooseBasisIndex ℂ (ℂ ⊗[ℝ] L) → ℂ) := eℂ.conj f
  have hf'_sub_pow : ∀ (α : ℂ) (m : ℕ) (u : ℂ ⊗[ℝ] L),
      ((f' - α • 1) ^ m) (eℂ u) = eℂ (((f - α • 1) ^ m) u) := fun α m u ↦ by
    induction m generalizing u with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ih]
      simp [f', LinearEquiv.conj_apply]
  have hf'_pow : ∀ (k : ℕ) (u : ℂ ⊗[ℝ] L), (f' ^ k) (eℂ u) = eℂ ((f ^ k) u) := fun k u ↦ by
    induction k generalizing u with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ih]
      simp [f', LinearEquiv.conj_apply]
  have hfin : {α : ℂ | maxGenEigenspace f α ≠ ⊥}.Finite := by
    have hli : LinearIndependent ℂ (fun α : {α : ℂ // maxGenEigenspace f α ≠ ⊥} ↦
        (Classical.choose (Submodule.exists_mem_ne_zero_of_ne_bot α.property) : ℂ ⊗[ℝ] L)) :=
      (Module.End.independent_maxGenEigenspace f).comp Subtype.coe_injective
        |>.linearIndependent _ (fun α ↦ Classical.choose_spec
          (Submodule.exists_mem_ne_zero_of_ne_bot α.property) |>.1)
        (fun α ↦ (Classical.choose_spec
          (Submodule.exists_mem_ne_zero_of_ne_bot α.property)).2)
    let _ : Finite {α : ℂ // maxGenEigenspace f α ≠ ⊥} := hli.finite
    exact Set.toFinite _
  let S₀ : Finset ℂ := hfin.toFinset.filter (fun α ↦ ‖α‖ < 1)
  let ρ : ℝ := if hS : S₀.Nonempty then
    ((S₀.image norm).max' (hS.image norm) + 1) / 2 else 1 / 2
  have hρ_mem : ρ ∈ Set.Ioo (0 : ℝ) 1 := by
    dsimp only [ρ]
    split_ifs with hS
    · have hnn : 0 ≤ (S₀.image norm).max' (hS.image norm) :=
        (norm_nonneg _).trans (Finset.le_max' _ _ (Finset.mem_image_of_mem _ hS.choose_spec))
      have hlt : (S₀.image norm).max' (hS.image norm) < 1 := by
        rw [Finset.max'_lt_iff]
        intro y hy
        obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hy
        exact (Finset.mem_filter.mp hα).2
      exact ⟨by linarith, by linarith⟩
    · exact ⟨by norm_num, by norm_num⟩
  have hρ_gt : ∀ α ∈ S₀, ‖α‖ < ρ := fun α hα ↦ by
    have hS : S₀.Nonempty := ⟨α, hα⟩
    have hρ_eq : ρ = ((S₀.image norm).max' (hS.image norm) + 1) / 2 :=
      dite_eq_left_of_eq_true (eq_true hS)
    rw [hρ_eq]
    have hle : ‖α‖ ≤ (S₀.image norm).max' (hS.image norm) :=
      Finset.le_max' _ _ (Finset.mem_image_of_mem _ hα)
    have hlt : (S₀.image norm).max' (hS.image norm) < 1 := by
      rw [Finset.max'_lt_iff]
      intro y hy
      obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_filter.mp hβ).2
    linarith
  let b := Module.Free.chooseBasis ℝ ξ.stableSubalgebra
  let ι := Module.Free.ChooseBasisIndex ℝ ξ.stableSubalgebra
  have : Module.Finite ℝ (ℂ ⊗[ℝ] L) := Module.Finite.trans ℂ (ℂ ⊗[ℝ] L)
  have : FiniteDimensional ℝ (Module.Free.ChooseBasisIndex ℂ (ℂ ⊗[ℝ] L) → ℂ) :=
    Module.Finite.equiv (eℂ.restrictScalars ℝ)
  let R : (Module.Free.ChooseBasisIndex ℂ (ℂ ⊗[ℝ] L) → ℂ) →ₗ[ℝ] L :=
    (TauCeti.realPart L).comp (eℂ.symm.restrictScalars ℝ).toLinearMap
  let bD := Module.Free.chooseBasis ℝ (Module.Free.ChooseBasisIndex ℂ (ℂ ⊗[ℝ] L) → ℂ)
  let eD : (Module.Free.ChooseBasisIndex ℂ (ℂ ⊗[ℝ] L) → ℂ) →L[ℝ]
      (Module.Free.ChooseBasisIndex ℝ (Module.Free.ChooseBasisIndex ℂ (ℂ ⊗[ℝ] L) → ℂ) → ℝ) :=
    (bD.repr.trans (Finsupp.linearEquivFunOnFinite ℝ ℝ _)).toLinearMap.toContinuousLinearMap
  let Rop : ℝ := ∑ j, p (R (bD j))
  have hRop : ∀ u : Module.Free.ChooseBasisIndex ℂ (ℂ ⊗[ℝ] L) → ℂ,
      p (R u) ≤ (Rop * ‖eD‖) * ‖u‖ := fun u ↦ by
    have hrep : R u = ∑ j, (eD u j) • R (bD j) := by
      conv_lhs => rw [← bD.sum_repr u]
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by simp only [eD, LinearMap.coe_toContinuousLinearMap',
        LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, Finsupp.linearEquivFunOnFinite_apply,
        map_smul]
    rw [hrep]
    calc p (∑ j, (eD u j) • R (bD j))
        ≤ ∑ j, p ((eD u j) • R (bD j)) := seminorm_sum_le p _ _
      _ = ∑ j, |eD u j| * p (R (bD j)) := by
          refine Finset.sum_congr rfl fun j _ ↦ by rw [map_smul_eq_mul p, Real.norm_eq_abs]
      _ ≤ ∑ j, (‖eD‖ * ‖u‖) * p (R (bD j)) := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (apply_nonneg p _)
          exact (norm_le_pi_norm (eD u) j).trans (eD.le_opNorm u)
      _ = (Rop * ‖eD‖) * ‖u‖ := by
          rw [← Finset.mul_sum]; dsimp only [Rop]; ring
  let MR : ℝ := Rop * ‖eD‖
  have hMR0 : 0 ≤ MR := mul_nonneg (Finset.sum_nonneg fun j _ ↦ apply_nonneg p _) (norm_nonneg _)
  have hbasis_bound : ∀ i : ι, ∃ Ci : ℝ, 0 ≤ Ci ∧
      ∀ k : ℕ, p ((((ξ : L →ₗ⁅ℝ⁆ L) : Module.End ℝ L) ^ k) (b i : L)) ≤ Ci * ρ ^ k := by
    intro i
    have hi : (b i : L) ∈ ξ.stableSubalgebra := (b i).property
    rw [stableSubalgebra_def] at hi
    have htmul_pow : ∀ k : ℕ,
        (1 : ℂ) ⊗ₜ[ℝ] ((((ξ : L →ₗ⁅ℝ⁆ L) : Module.End ℝ L) ^ k) (b i : L)) =
          (f ^ k) (1 ⊗ₜ[ℝ] (b i : L)) := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ← ih]
        dsimp only [f]
        change (1 : ℂ) ⊗ₜ[ℝ] (ξ _) = complexifiedMap ξ _
        simp
    have hCℂ : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ‖(f' ^ k) (eℂ (1 ⊗ₜ[ℝ] (b i : L)))‖ ≤ C * ρ ^ k := by
      generalize hu : (1 : ℂ) ⊗ₜ[ℝ] (b i : L) = u at hi
      clear hu
      induction hi using Submodule.iSup_induction' with
      | zero => exact ⟨0, le_rfl, fun k ↦ by simp⟩
      | add x y _ _ hx hy =>
        obtain ⟨C₁, hC₁, hb₁⟩ := hx
        obtain ⟨C₂, hC₂, hb₂⟩ := hy
        refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun k ↦ ?_⟩
        rw [map_add, map_add]
        exact (norm_add_le _ _).trans (by
          rw [add_mul]; exact add_le_add (hb₁ k) (hb₂ k))
      | mem α a ha =>
        by_cases hne : maxGenEigenspace f α.val = ⊥
        · rw [hne, Submodule.mem_bot] at ha
          exact ⟨0, le_rfl, fun k ↦ by simp [ha]⟩
        · have hmemS : α.val ∈ S₀ := Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hne, α.property⟩
          rw [Module.End.mem_maxGenEigenspace] at ha
          obtain ⟨m, hm⟩ := ha
          have hm' : ((f' - α.val • 1) ^ m) (eℂ a) = 0 := by rw [hf'_sub_pow, hm, map_zero]
          exact pow_apply_mem_norm_lt_bound f' (hρ_gt α.val hmemS) hm'
    obtain ⟨C, hC0, hCb⟩ := hCℂ
    refine ⟨MR * C, mul_nonneg hMR0 hC0, fun k ↦ ?_⟩
    have heq : (((ξ : L →ₗ⁅ℝ⁆ L) : Module.End ℝ L) ^ k) (b i : L) =
        R ((f' ^ k) (eℂ (1 ⊗ₜ[ℝ] (b i : L)))) := by
      rw [hf'_pow, ← htmul_pow]
      simp [R]
    rw [heq]
    have h1 : (Rop * ‖eD‖) * ‖(f' ^ k) (eℂ (1 ⊗ₜ[ℝ] (b i : L)))‖ =
        MR * ‖(f' ^ k) (eℂ (1 ⊗ₜ[ℝ] (b i : L)))‖ := rfl
    exact (hRop _).trans
      (h1 ▸ (mul_le_mul_of_nonneg_left (hCb k) hMR0).trans_eq (mul_assoc _ _ _).symm)
  choose Ci hCi0 hCib using hbasis_bound
  let pSub : Seminorm ℝ ξ.stableSubalgebra := p.comp ξ.stableSubalgebra.subtype
  have hpSub : ∀ x : ξ.stableSubalgebra, pSub x = 0 → x = 0 := fun x hx ↦
    Subtype.ext (hp x.val hx)
  obtain ⟨M, hM0, hM⟩ := exists_coord_le_seminorm b pSub hpSub
  have hsum_le : ∀ X : ξ.stableSubalgebra,
      (∑ i : ι, ‖(b.repr X) i‖ * Ci i) ≤ (∑ i : ι, M * Ci i) * p (X : L) := fun X ↦ by
    calc ∑ i : ι, ‖(b.repr X) i‖ * Ci i
        ≤ ∑ i : ι, (M * p (X : L)) * Ci i := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (hCi0 i)
          exact (norm_le_pi_norm (fun j ↦ b.repr X j) i).trans (hM X)
      _ = (∑ i : ι, M * Ci i) * p (X : L) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
  let Ctot := max (∑ i : ι, M * Ci i) 1
  refine ⟨Ctot, by positivity, ρ, hρ_mem, fun k X hX ↦ ?_⟩
  let X' : ξ.stableSubalgebra := ⟨X, hX⟩
  have hrep : X = ∑ i : ι, (b.repr X' i) • (b i : L) := by
    have h1 := congrArg ξ.stableSubalgebra.subtype (b.sum_repr X').symm
    simp only [map_sum, map_smul] at h1
    exact h1
  have hpowX : (((ξ : L →ₗ⁅ℝ⁆ L) : Module.End ℝ L) ^ k) X =
      ∑ i : ι, (b.repr X' i) • (((ξ : L →ₗ⁅ℝ⁆ L) : Module.End ℝ L) ^ k) (b i : L) := by
    conv_lhs => rw [hrep]
    simp [map_sum, map_smul]
  rw [hpowX]
  calc p (∑ i : ι, (b.repr X' i) • (((ξ : L →ₗ⁅ℝ⁆ L) : Module.End ℝ L) ^ k) (b i : L))
      ≤ ∑ i : ι, p ((b.repr X' i) • (((ξ : L →ₗ⁅ℝ⁆ L) : Module.End ℝ L) ^ k) (b i : L)) :=
        seminorm_sum_le p _ _
    _ = ∑ i : ι, ‖b.repr X' i‖ * p ((((ξ : L →ₗ⁅ℝ⁆ L) : Module.End ℝ L) ^ k) (b i : L)) := by
        refine Finset.sum_congr rfl fun i _ ↦ map_smul_eq_mul p _ _
    _ ≤ ∑ i : ι, ‖b.repr X' i‖ * (Ci i * ρ ^ k) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hCib i k) (norm_nonneg _)
    _ = (∑ i : ι, ‖b.repr X' i‖ * Ci i) * ρ ^ k := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ ((∑ i : ι, M * Ci i) * p (X' : L)) * ρ ^ k :=
        mul_le_mul_of_nonneg_right (hsum_le X') (pow_nonneg hρ_mem.1.le k)
    _ ≤ (Ctot * p X) * ρ ^ k :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (apply_nonneg p X))
          (pow_nonneg hρ_mem.1.le k)
    _ = Ctot * ρ ^ k * p X := by ring

/-- Exponential operator norm bound on `𝔤⁺`: for any definite seminorm `p` on `L`, there exist
`C > 0` and `σ ∈ (0, 1)` such that `p ((ξ⁻¹) ^ k X) ≤ C * σ ^ k * p X` for all `k : ℕ` and
`X ∈ 𝔤⁺`. -/
theorem exists_norm_pow_le_of_unstable
    (ξ : L ≃ₗ⁅ℝ⁆ L) (p : Seminorm ℝ L) (hp : ∀ x : L, p x = 0 → x = 0) :
    ∃ C > 0, ∃ σ ∈ Set.Ioo (0 : ℝ) 1, ∀ (k : ℕ) (X : L),
      X ∈ ξ.unstableSubalgebra →
        p ((((ξ.symm : L →ₗ⁅ℝ⁆ L) : Module.End ℝ L) ^ k) X) ≤ C * σ ^ k * p X := by
  obtain ⟨C, hC, σ, hσ, hbound⟩ := exists_norm_pow_le_of_stable ξ.symm p hp
  exact ⟨C, hC, σ, hσ, fun k X hX ↦ hbound k X (by rwa [stableSubalgebra_symm])⟩

end Contraction

section UnitCircleLayers

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- For `α ∈ ℂ`, the real operator `ξ - α.re • 1` when `α ∈ ℝ` (`α.im = 0`), or
`ξ ^ 2 - (2 * α.re) • ξ + 1` when `α ∉ ℝ`. When `‖α‖ = 1`, this agrees with
`P_α(ξ) = (ξ - α)(ξ - conj α)` on the complexification. Its powers define the real-valued layer
filtration `unitCircleLayer ξ α j`. -/
noncomputable def unitCirclePolyEnd (ξ : L ≃ₗ⁅ℝ⁆ L) (α : ℂ) : Module.End ℝ L :=
  if α.im = 0 then ((ξ : L →ₗ⁅ℝ⁆ L) : Module.End ℝ L) - α.re • 1
  else ((ξ : L →ₗ⁅ℝ⁆ L) : Module.End ℝ L) ^ 2 -
    (2 * α.re) • ((ξ : L →ₗ⁅ℝ⁆ L) : Module.End ℝ L) + 1

/-- Definitional identity for `LieEquiv.unitCirclePolyEnd`. -/
theorem unitCirclePolyEnd_def (ξ : L ≃ₗ⁅ℝ⁆ L) (α : ℂ) :
    unitCirclePolyEnd ξ α =
      if α.im = 0 then ((ξ : L →ₗ⁅ℝ⁆ L) : Module.End ℝ L) - α.re • 1
      else ((ξ : L →ₗ⁅ℝ⁆ L) : Module.End ℝ L) ^ 2 -
        (2 * α.re) • ((ξ : L →ₗ⁅ℝ⁆ L) : Module.End ℝ L) + 1 := by
  simp only [unitCirclePolyEnd]

/-- Real filtration layer `E_α^j = ker (unitCirclePolyEnd ξ α ^ j)` inside `L`. -/
noncomputable def unitCircleLayer (ξ : L ≃ₗ⁅ℝ⁆ L) (α : ℂ) (j : ℕ) : Submodule ℝ L :=
  LinearMap.ker (unitCirclePolyEnd ξ α ^ j)

/-- Definitional identity for `LieEquiv.unitCircleLayer`. -/
theorem unitCircleLayer_def (ξ : L ≃ₗ⁅ℝ⁆ L) (α : ℂ) (j : ℕ) :
    unitCircleLayer ξ α j = LinearMap.ker (unitCirclePolyEnd ξ α ^ j) := by
  simp only [unitCircleLayer]

@[simp]
theorem unitCircleLayer_zero (ξ : L ≃ₗ⁅ℝ⁆ L) (α : ℂ) :
    unitCircleLayer ξ α 0 = ⊥ := by
  ext x
  simp [unitCircleLayer_def]

theorem unitCircleLayer_mono (ξ : L ≃ₗ⁅ℝ⁆ L) (α : ℂ) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    unitCircleLayer ξ α j₁ ≤ unitCircleLayer ξ α j₂ := by
  intro x hx
  simp only [unitCircleLayer_def, LinearMap.mem_ker] at hx ⊢
  exact Module.End.pow_map_zero_of_le h hx

theorem unitCirclePolyEnd_mem_pred (ξ : L ≃ₗ⁅ℝ⁆ L) (α : ℂ) {j : ℕ} {x : L}
    (hx : x ∈ unitCircleLayer ξ α (j + 1)) :
    unitCirclePolyEnd ξ α x ∈ unitCircleLayer ξ α j := by
  simp only [unitCircleLayer_def, LinearMap.mem_ker] at hx ⊢
  rwa [← mul_apply_eq_comp, ← pow_succ]

/-- `unitCircleLayer ξ α j` is `ξ`-invariant and `ξ⁻¹`-invariant. -/
theorem map_mem_unitCircleLayer_iff (ξ : L ≃ₗ⁅ℝ⁆ L) (α : ℂ) (j : ℕ) (x : L) :
    ξ x ∈ unitCircleLayer ξ α j ↔ x ∈ unitCircleLayer ξ α j := by
  have hcomm : Commute (((ξ : L →ₗ⁅ℝ⁆ L) : Module.End ℝ L)) (unitCirclePolyEnd ξ α) := by
    rw [unitCirclePolyEnd_def]
    split_ifs <;> ext v <;> simp [mul_apply_eq_comp, pow_apply_eq_iterate, map_add, map_smul,
      sub_eq_add_neg, add_assoc]
  have hcomm_pow : Commute (((ξ : L →ₗ⁅ℝ⁆ L) : Module.End ℝ L)) (unitCirclePolyEnd ξ α ^ j) :=
    hcomm.pow_right j
  simp only [unitCircleLayer_def, LinearMap.mem_ker]
  have heq : (unitCirclePolyEnd ξ α ^ j) (ξ x) = ξ ((unitCirclePolyEnd ξ α ^ j) x) :=
    congrArg (fun f : Module.End ℝ L ↦ f x) hcomm_pow.eq.symm
  rw [heq]
  exact ⟨fun h ↦ ξ.injective (by simpa using h), fun h ↦ by simp [h]⟩

/-- For `‖α‖ = 1` with `α.im ≠ 0`, `unitCircleComplexAction ξ α c` defines the real-linear
operator corresponding to complex scalar multiplication by `c ∈ ℂ` on
`unitCircleLayer ξ α (j + 1) / unitCircleLayer ξ α j`. -/
noncomputable def unitCircleComplexAction (ξ : L ≃ₗ⁅ℝ⁆ L) (α : ℂ) (c : ℂ) : L →ₗ[ℝ] L :=
  (c.re - c.im * α.re / α.im) • LinearMap.id + (c.im / α.im) • (ξ : L →ₗ[ℝ] L)

/-- Definitional identity for `LieEquiv.unitCircleComplexAction`. -/
theorem unitCircleComplexAction_def (ξ : L ≃ₗ⁅ℝ⁆ L) (α c : ℂ) :
    unitCircleComplexAction ξ α c =
      (c.re - c.im * α.re / α.im) • LinearMap.id + (c.im / α.im) • (ξ : L →ₗ[ℝ] L) := by
  simp only [unitCircleComplexAction]

/-- `c ↦ unitCircleComplexAction ξ α c` is `ℝ`-linear in `c`. -/
theorem unitCircleComplexAction_add (ξ : L ≃ₗ⁅ℝ⁆ L) (α c₁ c₂ : ℂ) (x : L) :
    unitCircleComplexAction ξ α (c₁ + c₂) x =
      unitCircleComplexAction ξ α c₁ x + unitCircleComplexAction ξ α c₂ x := by
  simp only [unitCircleComplexAction_def, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.id_apply, Complex.add_re, Complex.add_im]
  rw [show (c₁.re + c₂.re - (c₁.im + c₂.im) * α.re / α.im) =
      (c₁.re - c₁.im * α.re / α.im) + (c₂.re - c₂.im * α.re / α.im) by ring,
    show (c₁.im + c₂.im) / α.im = c₁.im / α.im + c₂.im / α.im by ring]
  simp only [add_smul]
  abel

theorem unitCircleComplexAction_smul (ξ : L ≃ₗ⁅ℝ⁆ L) (α : ℂ) (r : ℝ) (c : ℂ) (x : L) :
    unitCircleComplexAction ξ α ((r : ℂ) * c) x =
      r • unitCircleComplexAction ξ α c x := by
  simp only [unitCircleComplexAction_def, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.id_apply, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero]
  rw [show r * c.re - (r * c.im) * α.re / α.im = r * (c.re - c.im * α.re / α.im) by ring,
    show (r * c.im) / α.im = r * (c.im / α.im) by ring, smul_add, smul_smul, smul_smul]

theorem unitCircleComplexAction_one (ξ : L ≃ₗ⁅ℝ⁆ L) (α : ℂ) (x : L) :
    unitCircleComplexAction ξ α 1 x = x := by
  simp [unitCircleComplexAction_def]

theorem unitCircleComplexAction_alpha (ξ : L ≃ₗ⁅ℝ⁆ L) {α : ℂ} (hα : α.im ≠ 0) (x : L) :
    unitCircleComplexAction ξ α α x = ξ x := by
  simp only [unitCircleComplexAction_def, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.id_apply]
  rw [mul_comm α.im α.re, mul_div_cancel_right₀ _ hα, sub_self, zero_smul, zero_add,
    div_self hα, one_smul]
  rfl

omit [LieRing L] [LieAlgebra ℝ L] in
theorem unitCircleComplexAction_norm_le {E : Type*} [LieRing E] [LieAlgebra ℝ E]
    [FiniteDimensional ℝ E] (ξ : E ≃ₗ⁅ℝ⁆ E) (p : Seminorm ℝ E) (hp : ∀ x : E, p x = 0 → x = 0)
    {α : ℂ} (hα : α.im ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : ℂ) (x : E),
      p (unitCircleComplexAction ξ α c x) ≤ C * ‖c‖ * p x := by
  obtain ⟨ξop, hξop0, hξop⟩ := seminorm_map_le_of_finiteDimensional p hp (ξ : E →ₗ[ℝ] E)
  let K : ℝ := (1 + |α.re| / |α.im|) + 1 / |α.im| * ξop
  refine ⟨K, by positivity, fun c x ↦ ?_⟩
  rw [unitCircleComplexAction_def, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    LinearMap.smul_apply]
  have hre : |c.re| ≤ ‖c‖ := Complex.abs_re_le_norm c
  have him : |c.im| ≤ ‖c‖ := Complex.abs_im_le_norm c
  have h1 : |c.re - c.im * α.re / α.im| ≤ (1 + |α.re| / |α.im|) * ‖c‖ := by
    calc |c.re - c.im * α.re / α.im|
        ≤ |c.re| + |c.im * α.re / α.im| := abs_sub _ _
      _ = |c.re| + |c.im| * (|α.re| / |α.im|) := by rw [abs_div, abs_mul, mul_div_assoc]
      _ ≤ ‖c‖ + ‖c‖ * (|α.re| / |α.im|) := by gcongr
      _ = (1 + |α.re| / |α.im|) * ‖c‖ := by ring
  have h2 : |c.im / α.im| ≤ (1 / |α.im|) * ‖c‖ := by
    rw [abs_div, div_eq_mul_inv, mul_comm, one_div]
    exact mul_le_mul_of_nonneg_left him (inv_nonneg.mpr (abs_nonneg _))
  calc p ((c.re - c.im * α.re / α.im) • x + (c.im / α.im) • ξ x)
      ≤ p ((c.re - c.im * α.re / α.im) • x) + p ((c.im / α.im) • ξ x) := map_add_le_add p _ _
    _ = |c.re - c.im * α.re / α.im| * p x + |c.im / α.im| * p (ξ x) := by
        rw [map_smul_eq_mul p, map_smul_eq_mul p, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ ((1 + |α.re| / |α.im|) * ‖c‖) * p x +
        ((1 / |α.im|) * ‖c‖) * (ξop * p x) := by
        gcongr; exact hξop x
    _ = K * ‖c‖ * p x := by dsimp only [K]; ring

/-- On `unitCircleLayer ξ α (j + 1)`, `unitCircleComplexAction` is multiplicative modulo
`unitCircleLayer ξ α j`. -/
theorem unitCircleComplexAction_mul_sub_mem (ξ : L ≃ₗ⁅ℝ⁆ L) {α : ℂ} (hnorm : ‖α‖ = 1)
    (hα : α.im ≠ 0) {j : ℕ} {x : L} (hx : x ∈ unitCircleLayer ξ α (j + 1)) (c₁ c₂ : ℂ) :
    unitCircleComplexAction ξ α c₁ (unitCircleComplexAction ξ α c₂ x) -
        unitCircleComplexAction ξ α (c₁ * c₂) x ∈ unitCircleLayer ξ α j := by
  have hαsq : α.re ^ 2 + α.im ^ 2 = 1 := by
    have hnsq := congrArg (· ^ 2) hnorm
    rw [Complex.sq_norm, Complex.normSq_apply, one_pow] at hnsq
    linarith [sq α.re, sq α.im]
  let f : Module.End ℝ L := ((ξ : L →ₗ⁅ℝ⁆ L) : Module.End ℝ L)
  let P : Module.End ℝ L := unitCirclePolyEnd ξ α
  have hPdef : P = f ^ 2 - (2 * α.re) • f + 1 := by
    simp [P, f, unitCirclePolyEnd_def, hα]
  let a₁ := c₁.re - c₁.im * α.re / α.im
  let b₁ := c₁.im / α.im
  let a₂ := c₂.re - c₂.im * α.re / α.im
  let b₂ := c₂.im / α.im
  have hc₁ : c₁ = (a₁ : ℂ) + (b₁ : ℂ) * α := by
    apply Complex.ext <;> simp only [a₁, b₁, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.mul_im, zero_mul, sub_zero, add_zero]
    · field_simp [hα]; ring
    · field_simp [hα]; simp
  have hc₂ : c₂ = (a₂ : ℂ) + (b₂ : ℂ) * α := by
    apply Complex.ext <;> simp only [a₂, b₂, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.mul_im, zero_mul, sub_zero, add_zero]
    · field_simp [hα]; ring
    · field_simp [hα]; simp
  have hre_mul : (c₁ * c₂).re - (c₁ * c₂).im * α.re / α.im = a₁ * a₂ - b₁ * b₂ := by
    rw [hc₁, hc₂]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    field_simp [hα]
    linear_combination -b₁ * b₂ * α.im * hαsq
  have him_mul : (c₁ * c₂).im / α.im = a₁ * b₂ + b₁ * a₂ + b₁ * b₂ * (2 * α.re) := by
    rw [hc₁, hc₂]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    field_simp [hα]
    ring
  have hid : unitCircleComplexAction ξ α c₁ (unitCircleComplexAction ξ α c₂ x) -
      unitCircleComplexAction ξ α (c₁ * c₂) x = (b₁ * b₂) • (P x) := by
    simp only [unitCircleComplexAction_def, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.id_apply, map_add, map_smul, hre_mul, him_mul]
    change (a₂ • (a₁ • x + b₁ • f x) + b₂ • (a₁ • f x + b₁ • f (f x))) -
      ((a₁ * a₂ - b₁ * b₂) • x + (a₁ * b₂ + b₁ * a₂ + b₁ * b₂ * (2 * α.re)) • f x) =
      (b₁ * b₂) • (P x)
    have hPf : P x = f (f x) - (2 * α.re) • f x + x := by
      simp [P, f, hPdef, pow_apply_eq_iterate]
    rw [hPf]
    module
  rw [hid]
  exact Submodule.smul_mem _ _ (unitCirclePolyEnd_mem_pred ξ α hx)

theorem pow_sub_unitCircleComplexAction_mem (ξ : L ≃ₗ⁅ℝ⁆ L) {α : ℂ} (hnorm : ‖α‖ = 1)
    (hα : α.im ≠ 0) {j : ℕ} {x : L} (hx : x ∈ unitCircleLayer ξ α (j + 1)) (k : ℕ) :
    (((ξ : L →ₗ⁅ℝ⁆ L) : Module.End ℝ L) ^ k) x - unitCircleComplexAction ξ α (α ^ k) x ∈
      unitCircleLayer ξ α j := by
  induction k with
  | zero =>
    simp only [pow_zero, one_apply_eq_self, unitCircleComplexAction_one, sub_self,
      Submodule.zero_mem]
  | succ k ih =>
    have hstep1 : (((ξ : L →ₗ⁅ℝ⁆ L) : Module.End ℝ L) ^ (k + 1)) x -
        unitCircleComplexAction ξ α α ((((ξ : L →ₗ⁅ℝ⁆ L) : Module.End ℝ L) ^ k) x) = 0 := by
      rw [pow_succ', mul_apply_eq_comp]
      change ξ ((((ξ : L →ₗ⁅ℝ⁆ L) : Module.End ℝ L) ^ k) x) -
        unitCircleComplexAction ξ α α ((((ξ : L →ₗ⁅ℝ⁆ L) : Module.End ℝ L) ^ k) x) = 0
      rw [unitCircleComplexAction_alpha ξ hα, sub_self]
    have hinv : unitCircleComplexAction ξ α α ((((ξ : L →ₗ⁅ℝ⁆ L) : Module.End ℝ L) ^ k) x -
        unitCircleComplexAction ξ α (α ^ k) x) ∈ unitCircleLayer ξ α j := by
      rw [unitCircleComplexAction_alpha ξ hα]
      exact (map_mem_unitCircleLayer_iff ξ α j _).mpr ih
    have hmul : unitCircleComplexAction ξ α α (unitCircleComplexAction ξ α (α ^ k) x) -
        unitCircleComplexAction ξ α (α ^ (k + 1)) x ∈ unitCircleLayer ξ α j := by
      rw [pow_succ']
      exact unitCircleComplexAction_mul_sub_mem ξ hnorm hα hx α (α ^ k)
    have hsplit : (((ξ : L →ₗ⁅ℝ⁆ L) : Module.End ℝ L) ^ (k + 1)) x -
          unitCircleComplexAction ξ α (α ^ (k + 1)) x =
        ((((ξ : L →ₗ⁅ℝ⁆ L) : Module.End ℝ L) ^ (k + 1)) x -
          unitCircleComplexAction ξ α α ((((ξ : L →ₗ⁅ℝ⁆ L) : Module.End ℝ L) ^ k) x)) +
        unitCircleComplexAction ξ α α ((((ξ : L →ₗ⁅ℝ⁆ L) : Module.End ℝ L) ^ k) x -
          unitCircleComplexAction ξ α (α ^ k) x) +
        (unitCircleComplexAction ξ α α (unitCircleComplexAction ξ α (α ^ k) x) -
          unitCircleComplexAction ξ α (α ^ (k + 1)) x) := by
      rw [map_sub]; abel
    rw [hsplit, hstep1, zero_add]
    exact Submodule.add_mem _ hinv hmul

/-- For `α ∈ ℝ` (`α.im = 0`), `ξ ^ k x - (α.re ^ k) • x ∈ unitCircleLayer ξ α j`. -/
theorem pow_sub_real_smul_mem_unitCircleLayer (ξ : L ≃ₗ⁅ℝ⁆ L) {α : ℂ} (hα : α.im = 0)
    {j : ℕ} {x : L} (hx : x ∈ unitCircleLayer ξ α (j + 1)) (k : ℕ) :
    (((ξ : L →ₗ⁅ℝ⁆ L) : Module.End ℝ L) ^ k) x - (α.re ^ k) • x ∈ unitCircleLayer ξ α j := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hP : unitCirclePolyEnd ξ α x = ξ x - α.re • x := by
      simp [unitCirclePolyEnd_def, hα]
    have hpx : ξ x - α.re • x ∈ unitCircleLayer ξ α j := by
      rw [← hP]; exact unitCirclePolyEnd_mem_pred ξ α hx
    have h1 : (((ξ : L →ₗ⁅ℝ⁆ L) : Module.End ℝ L) ^ (k + 1)) x - (α.re ^ (k + 1)) • x =
        ξ ((((ξ : L →ₗ⁅ℝ⁆ L) : Module.End ℝ L) ^ k) x - (α.re ^ k) • x) +
          (α.re ^ k) • (ξ x - α.re • x) := by
      rw [pow_succ', mul_apply_eq_comp]
      change ξ ((((ξ : L →ₗ⁅ℝ⁆ L) : Module.End ℝ L) ^ k) x) - (α.re ^ (k + 1)) • x = _
      rw [map_sub, map_smul, pow_succ, mul_smul, smul_sub, smul_smul]
      abel
    rw [h1]
    exact Submodule.add_mem _ ((map_mem_unitCircleLayer_iff ξ α j _).mpr ih)
      (Submodule.smul_mem _ _ hpx)

private theorem baseChange_unitCirclePolyEnd_eq (ξ : L ≃ₗ⁅ℝ⁆ L) {α : ℂ} (hnorm : ‖α‖ = 1) :
    (unitCirclePolyEnd ξ α).baseChange ℂ =
      if α.im = 0 then
        ((complexifiedMap ξ : ℂ ⊗[ℝ] L →ₗ⁅ℂ⁆ ℂ ⊗[ℝ] L) : Module.End ℂ (ℂ ⊗[ℝ] L)) - α • 1
      else
        (((complexifiedMap ξ : ℂ ⊗[ℝ] L →ₗ⁅ℂ⁆ ℂ ⊗[ℝ] L) : Module.End ℂ (ℂ ⊗[ℝ] L)) -
            (starRingEnd ℂ α) • 1) *
          (((complexifiedMap ξ : ℂ ⊗[ℝ] L →ₗ⁅ℂ⁆ ℂ ⊗[ℝ] L) : Module.End ℂ (ℂ ⊗[ℝ] L)) -
            α • 1) := by
  let f : Module.End ℂ (ℂ ⊗[ℝ] L) :=
    ((complexifiedMap ξ : ℂ ⊗[ℝ] L →ₗ⁅ℂ⁆ ℂ ⊗[ℝ] L) : Module.End ℂ (ℂ ⊗[ℝ] L))
  have hf_tmul : ∀ w : L, f (1 ⊗ₜ[ℝ] w) = 1 ⊗ₜ[ℝ] ξ w := fun w ↦ by
    dsimp only [f]
    change complexifiedMap ξ (1 ⊗ₜ[ℝ] w) = 1 ⊗ₜ[ℝ] ξ w
    simp
  by_cases him : α.im = 0
  · simp only [him, ↓reduceIte]
    have hαre : α = (α.re : ℂ) := Complex.ext rfl (by simp [him])
    apply LinearMap.ext
    intro u
    induction u with
    | tmul c w =>
      rw [LinearMap.baseChange_tmul]
      simp only [unitCirclePolyEnd_def, him, ↓reduceIte, LinearMap.sub_apply,
        LinearMap.smul_apply, one_apply_eq_self, LieHom.coe_toLinearMap, LieEquiv.coe_toLieHom,
        TensorProduct.tmul_sub, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      have h1 : (c : ℂ) ⊗ₜ[ℝ] ξ w = c • f (1 ⊗ₜ[ℝ] w) := by
        rw [hf_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      have h2 : (α.re • c) ⊗ₜ[ℝ] w = α • (c ⊗ₜ[ℝ] w) := by
        rw [hαre]
        change (α.re • c) ⊗ₜ[ℝ] w = ((α.re : ℂ) • c) ⊗ₜ[ℝ] w
        rfl
      rw [h1, h2]
      change c • f (1 ⊗ₜ[ℝ] w) - α • (c ⊗ₜ[ℝ] w) = f (c ⊗ₜ[ℝ] w) - α • (c ⊗ₜ[ℝ] w)
      rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    | add u v hu hv => simp only [map_add, hu, hv]
  · simp only [him, ↓reduceIte]
    have hconj_add : α + starRingEnd ℂ α = ((2 * α.re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [two_mul]
    have hconj_mul : starRingEnd ℂ α * α = (‖α‖ : ℂ) ^ 2 := Complex.conj_mul' α
    rw [hnorm, Complex.ofReal_one, one_pow] at hconj_mul
    apply LinearMap.ext
    intro u
    induction u with
    | tmul c w =>
      rw [LinearMap.baseChange_tmul, unitCirclePolyEnd_def]
      simp only [him, ↓reduceIte, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        one_apply_eq_self, pow_apply_eq_iterate, Function.iterate_succ_apply',
        Function.iterate_zero, id_eq, LieHom.coe_toLinearMap, LieEquiv.coe_toLieHom,
        mul_apply_eq_comp]
      have hfw : ∀ y : L, c ⊗ₜ[ℝ] ξ y = f (c ⊗ₜ[ℝ] y) := fun y ↦ by
        dsimp only [f]
        change c ⊗ₜ[ℝ] ξ y = complexifiedMap ξ (c ⊗ₜ[ℝ] y)
        simp
      have hf2w : c ⊗ₜ[ℝ] ξ (ξ w) = f (f (c ⊗ₜ[ℝ] w)) := by
        rw [← hfw, ← hfw]
      have h2re : c ⊗ₜ[ℝ] ((2 * α.re) • ξ w) = ((2 * α.re : ℝ) : ℂ) • f (c ⊗ₜ[ℝ] w) := by
        rw [← TensorProduct.smul_tmul, ← Complex.coe_smul, ← TensorProduct.smul_tmul', hfw]
      simp only [TensorProduct.tmul_add, TensorProduct.tmul_sub, hf2w, h2re]
      change f (f (c ⊗ₜ[ℝ] w)) - ((2 * α.re : ℝ) : ℂ) • f (c ⊗ₜ[ℝ] w) + c ⊗ₜ[ℝ] w =
        f (f (c ⊗ₜ[ℝ] w) - α • c ⊗ₜ[ℝ] w) - (starRingEnd ℂ) α • (f (c ⊗ₜ[ℝ] w) - α • c ⊗ₜ[ℝ] w)
      rw [f.map_sub, f.map_smul, smul_sub, smul_smul, hconj_mul, one_smul, ← hconj_add, add_smul]
      module
    | add u v hu hv => simp only [map_add, hu, hv]

/-- Every element of `𝔤⁰` lies in the supremum of `unitCircleLayer ξ α j`. -/
theorem center_le_iSup_unitCircleLayer (ξ : L ≃ₗ⁅ℝ⁆ L) :
    (ξ.centerSubalgebra : Submodule ℝ L) ≤
      ⨆ (p : {α : ℂ // ‖α‖ = 1} × ℕ), unitCircleLayer ξ p.1.val p.2 := by
  let f : Module.End ℂ (ℂ ⊗[ℝ] L) :=
    ((complexifiedMap ξ : ℂ ⊗[ℝ] L →ₗ⁅ℂ⁆ ℂ ⊗[ℝ] L) : Module.End ℂ (ℂ ⊗[ℝ] L))
  intro x hx
  rw [LieSubalgebra.mem_toSubmodule, centerSubalgebra_def] at hx
  have hmemℂ : ∀ u : ℂ ⊗[ℝ] L,
      u ∈ ⨆ (α : {α : ℂ // ‖α‖ = 1}), maxGenEigenspace f α.val →
      TauCeti.realPart L u ∈ ⨆ (p : {α : ℂ // ‖α‖ = 1} × ℕ), unitCircleLayer ξ p.1.val p.2 := by
    intro u hu
    induction hu using Submodule.iSup_induction' with
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | mem α a ha =>
      rw [Module.End.mem_maxGenEigenspace] at ha
      obtain ⟨j, hj⟩ := ha
      have hpow_base : ∀ (k : ℕ) (v : ℂ ⊗[ℝ] L),
          ((unitCirclePolyEnd ξ α.val).baseChange ℂ ^ k) v =
            (((unitCirclePolyEnd ξ α.val) ^ k).baseChange ℂ) v := by
        intro k v
        induction k generalizing v with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', mul_apply_eq_comp, ih, pow_succ',
            ← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
          rfl
      have hreal : ∀ (v : ℂ ⊗[ℝ] L), ((f - α.val • 1) ^ j) v = 0 →
          TauCeti.realPart L v ∈ unitCircleLayer ξ α.val j := by
        intro v hv
        rw [unitCircleLayer_def, LinearMap.mem_ker]
        have hvan : (((unitCirclePolyEnd ξ α.val) ^ j).baseChange ℂ) v = 0 := by
          rw [← hpow_base j v, baseChange_unitCirclePolyEnd_eq ξ α.property]
          by_cases him : α.val.im = 0
          · simp only [him, ↓reduceIte]; exact hv
          · simp only [him, ↓reduceIte]
            have hcomm : Commute (f - (starRingEnd ℂ α.val) • 1) (f - α.val • 1) := by
              refine LinearMap.ext fun w ↦ ?_
              change (f - (starRingEnd ℂ α.val) • 1) ((f - α.val • 1) w) =
                (f - α.val • 1) ((f - (starRingEnd ℂ α.val) • 1) w)
              simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
                map_sub, map_smul]
              module
            rw [hcomm.mul_pow, mul_apply_eq_comp, hv, map_zero]
        have hres := congrArg (TauCeti.realPart L) hvan
        rwa [TauCeti.realPart_baseChange, map_zero] at hres
      exact Submodule.mem_iSup_of_mem (α, j) (hreal a hj)
  have hres := hmemℂ (1 ⊗ₜ[ℝ] x) hx
  simpa only [TauCeti.realPart_one_tmul] using hres

end UnitCircleLayers

end LieEquiv
