module

public import TauCeti.Analysis.Semigroups.Generator.Closed
public import TauCeti.Analysis.Semigroups.Generator.SmoothVectors

import PaperLib.Analysis.Semigroups.Approximation
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Semigroups.Generator.ExponentialShift
import TauCeti.Analysis.Semigroups.Generator.SmoothDensity
import TauCeti.LinearAlgebra.LinearPMap.Basic
import TauCeti.Topology.Algebra.Module.LinearPMap.GraphCore

/-!
# Generator Cores, Watanabe's Theorem, and Chernoff's Product Formula

This module develops generator cores and Chernoff approximations for `StronglyContinuousSemigroup`
and `ContractionSemigroup` on real Banach spaces:
1. **Watanabe's theorem & core uniqueness**: dense `S`-invariant submodules `D ≤ S.domain` are
   cores (`LinearPMap.HasCore`) for `S.generator`, including `S.smoothVectors` and `domainPow k`.
2. **Poisson exponential-to-power bound**: for `T : X →L[ℝ] X` with `∀ k, ‖T ^ k‖ ≤ M`,
   `‖exp (n • (T - id)) x - (T ^ n) x‖ ≤ M * √n * ‖(T - id) x‖`.
3. **Chernoff's product formula**: for `(ω, M)`-power-bounded `V` consistent with `S.generator` on a
   core `D`, `chernoffApprox V n t x → S.realOperator t x` uniformly on `Set.Icc 0 r`.
4. **Backward-Euler & Lie–Trotter formulas**: Post–Widder resolvent powers, Lie–Trotter products on
   cores, and domain-authentic nontrivial positive and negative witnesses.

## Main declarations

* `StronglyContinuousSemigroup.hasCore_generator_of_dense_invariant`, `hasCore_generator_domainPow`,
  `hasCore_generator_smoothVectors`, `dense_of_hasCore_generator`, `generator_eq_of_hasCore`,
  `eq_of_hasCore_generator`: Watanabe's theorem and core uniqueness.
* `TauCeti.Semigroups.norm_exp_natCast_smul_sub_id_sub_pow_le`: Poisson exponential-power bound.
* `TauCeti.Semigroups.IsChernoffPowerBounded`, `TauCeti.Semigroups.IsChernoffConsistentOn`,
  `TauCeti.Semigroups.chernoffApprox`: Chernoff stability, derivative consistency, and approximants.
* `StronglyContinuousSemigroup.tendstoUniformlyOn_chernoffApprox`,
  `StronglyContinuousSemigroup.tendsto_chernoffApprox`: Chernoff's product theorem.
* `TauCeti.Semigroups.backwardEulerStep`, `ContractionSemigroup.tendsto_backwardEuler_pos`,
  `ContractionSemigroup.tendsto_lieTrotter_of_hasCore`: backward-Euler and Lie–Trotter formulas.

## References

* Chien-Hong Cho, Hisashi Okamoto, *A discretization for the nonlinear parabolic evolution
  equation of fractional order in space*, arXiv:2603.28155 (2026) (source licensed under CC BY
  4.0).
-/

public section
noncomputable section

open Filter MeasureTheory NormedSpace Set
open ContinuousLinearMap (id)
open scoped NNReal Topology

namespace TauCeti.Semigroups

/-! ### 1. Watanabe's invariant core theorem and core uniqueness -/

section CoreHelpers
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem hasCore_subScalar {A : X →ₗ.[ℝ] X} (hA : A.IsClosed) {D : Submodule ℝ X}
    (hcore : A.HasCore D) (ω : ℝ) : (LinearPMap.subScalar A ω).HasCore D := by
  have hD : D ≤ (LinearPMap.subScalar A ω).domain := by
    rw [LinearPMap.subScalar_domain]; exact hcore.le_domain
  have hclosed : (LinearPMap.subScalar A ω).IsClosed := by
    have heq : ((LinearPMap.subScalar A ω).graph : Set (X × X)) =
        (fun p : X × X ↦ (p.1, p.2 + ω • p.1)) ⁻¹' (A.graph : Set (X × X)) := by
      ext ⟨x, y⟩; simp only [SetLike.mem_coe, LinearPMap.mem_graph_iff, mem_preimage]
      refine ⟨fun ⟨u, hx, hy⟩ ↦ ?_, fun ⟨u, hx, hAu⟩ ↦ ?_⟩
      · subst hx hy; exact ⟨⟨u, by simpa only [LinearPMap.subScalar_domain] using u.property⟩, rfl,
          by rw [LinearPMap.subScalar_apply]; abel⟩
      · subst hx; let u' : (LinearPMap.subScalar A ω).domain :=
          ⟨u, by simpa only [LinearPMap.subScalar_domain] using u.property⟩
        refine ⟨u', rfl, ?_⟩
        rw [LinearPMap.subScalar_apply, show (⟨(u' : X), _⟩ : A.domain) = u from Subtype.ext rfl,
          hAu]; abel
    rw [LinearPMap.IsClosed, heq]
    exact hA.preimage (continuous_fst.prodMk (continuous_snd.add (continuous_fst.const_smul ω)))
  refine (hclosed.hasCore_iff_graph_subset_closure hD).mpr ?_
  let s : Set (X × X) := (fun p : X × X ↦ (p.1, p.2 - ω • p.1)) ⁻¹'
    closure (((LinearPMap.subScalar A ω).domRestrict D).graph : Set (X × X))
  have hs : IsClosed s := isClosed_closure.preimage
    (continuous_fst.prodMk (continuous_snd.sub (continuous_fst.const_smul ω)))
  have hsub : ((A.domRestrict D).graph : Set (X × X)) ⊆ s := fun p hp ↦ by
    obtain ⟨u, rfl⟩ := (A.domRestrict D).mem_graph_iff'.mp hp
    let v : ((LinearPMap.subScalar A ω).domRestrict D).domain := ⟨u, u.property.1, hD u.property.1⟩
    refine subset_closure (((LinearPMap.subScalar A ω).domRestrict D).mem_graph_iff'.mpr
      ⟨v, Prod.ext rfl ?_⟩)
    rw [LinearPMap.domRestrict_apply (x := v) (y :=
        ⟨u, hD u.property.1⟩) rfl, LinearPMap.subScalar_apply,
      LinearPMap.domRestrict_apply (x := u) (y := ⟨u, u.property.2⟩) rfl]
  intro q hq; obtain ⟨u, rfl⟩ := (LinearPMap.subScalar A ω).mem_graph_iff'.mp hq
  have huA : (u : X) ∈ A.domain := by simpa only [LinearPMap.subScalar_domain] using u.property
  simpa only [s, mem_preimage, LinearPMap.subScalar_apply] using
    hcore.graph_subset_of_isClosed hs hsub (A.mem_graph ⟨u, huA⟩)
end CoreHelpers

section Watanabe
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private theorem continuous_setIntegral_realOperator (S : StronglyContinuousSemigroup X)
    {t : ℝ} (ht : 0 < t) : Continuous fun w : X ↦ ∫ s in Ioc 0 t, S.realOperator s w := by
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound; let B : ℝ := M * Real.exp (max ω 0 * t)
  have hB : 0 ≤ B := mul_nonneg (zero_le_one.trans hb.one_le) (Real.exp_nonneg _)
  let C : ℝ := B * t + 1; have hC : 0 < C := by dsimp only [C]; nlinarith
  rw [Metric.continuous_iff]; refine fun x ε hε ↦ ⟨ε / C, div_pos hε hC, fun w hw ↦ ?_⟩
  rw [dist_eq_norm] at hw ⊢
  have hdiff : (∫ s in Ioc 0 t, S.realOperator s w) - ∫ s in Ioc 0 t, S.realOperator s x =
      ∫ s in Ioc 0 t, S.realOperator s (w - x) := by
    rw [← integral_sub (S.continuous_realOperator_apply w).integrableOn_Ioc
      (S.continuous_realOperator_apply x).integrableOn_Ioc]
    exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ (map_sub _ _ _).symm
  have hnorm_le : ∀ s ∈ Ioc 0 t, ‖S.realOperator s (w - x)‖ ≤ B * ‖w - x‖ := fun s hs ↦
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hb.norm_le_mul_exp_max_zero_mul_of_le hs.1.le hs.2)
        (norm_nonneg _))
  rw [hdiff]; calc ‖∫ s in Ioc 0 t, S.realOperator s (w - x)‖
      ≤ B * ‖w - x‖ * volume.real (Ioc 0 t) :=
        norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top hnorm_le
    _ = (B * t) * ‖w - x‖ := by simp [Real.volume_real_Ioc_of_le ht.le]; ring
    _ ≤ C * ‖w - x‖ := mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (norm_nonneg _)
    _ < ε := (mul_lt_mul_of_pos_left hw hC).trans_eq (mul_div_cancel₀ ε hC.ne')

namespace StronglyContinuousSemigroup

/-- **Watanabe's invariant core theorem**: on a real Banach space `X`, if `D ≤ S.domain` is dense
in `X` and invariant under every `S t` (`t : ℝ≥0`), then `S.generator.HasCore D`. -/
theorem hasCore_generator_of_dense_invariant (S : StronglyContinuousSemigroup X)
    {D : Submodule ℝ X} (hD_le : D ≤ S.domain) (hD_dense : Dense (D : Set X))
    (hD_inv : ∀ t : ℝ≥0, ∀ x ∈ D, S t x ∈ D) : S.generator.HasCore D := by
  have hD_gen : D ≤ S.generator.domain := by rwa [S.generator_domain]
  refine (S.isClosed_generator.hasCore_iff_graph_subset_closure hD_gen).mpr ?_
  let Gbar : Submodule ℝ (X × X) := (S.generator.domRestrict D).graph.topologicalClosure
  have hGbar_closed : IsClosed (Gbar : Set (X × X)) :=
    (S.generator.domRestrict D).graph.isClosed_topologicalClosure
  have : CompleteSpace Gbar := hGbar_closed.completeSpace_coe
  have horbit_D : ∀ {u : X}, u ∈ D → ∀ {t : ℝ}, 0 < t →
      (∫ s in Ioc 0 t, S.realOperator s u, S.realOperator t u - u) ∈ Gbar := by
    intro u hu t ht; have hu_dom : u ∈ S.domain := hD_le hu
    let Au : X := S.generator ⟨u, hD_gen hu⟩
    have hmem_s : ∀ s : ℝ, (S.realOperator s u, S.realOperator s Au) ∈ Gbar := fun s ↦ by
      refine (S.generator.domRestrict D).graph.le_topologicalClosure ?_
      have hsu_D : S.realOperator s u ∈ D := S.realOperator_def s ▸ hD_inv s.toNNReal u hu
      let v : (S.generator.domRestrict D).domain := ⟨S.realOperator s u, hsu_D, hD_gen hsu_D⟩
      refine SetLike.mem_coe.mp
        ((S.generator.domRestrict D).mem_graph_iff'.mpr ⟨v, Prod.ext rfl ?_⟩)
      rw [LinearPMap.domRestrict_apply (x := v) (y := ⟨S.realOperator s u, hD_gen hsu_D⟩) rfl]
      exact S.realOperator_generator_map ⟨u, hu_dom⟩
    let γ : ℝ → Gbar := fun s ↦ ⟨(S.realOperator s u, S.realOperator s Au), hmem_s s⟩
    have hpair_cont :=
      (S.continuous_realOperator_apply u).prodMk (S.continuous_realOperator_apply Au)
    have hval := Gbar.subtypeL.intervalIntegral_comp_comm
      ((Continuous.subtype_mk hpair_cont hmem_s).intervalIntegrable (μ := volume) 0 t)
    have hfst := (ContinuousLinearMap.fst ℝ X X).intervalIntegral_comp_comm
      (hpair_cont.intervalIntegrable (μ := volume) 0 t)
    have hsnd := (ContinuousLinearMap.snd ℝ X X).intervalIntegral_comp_comm
      (hpair_cont.intervalIntegrable (μ := volume) 0 t)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.le
      ((S.realOperator_continuousOn_Ici u).mono Icc_subset_Ici_self)
      (fun s hs ↦ (S.realOperator_hasDerivWithinAt_map_generator ⟨u, hu_dom⟩ hs.1.le).mono
        Ioi_subset_Ici_self)
      ((S.continuous_realOperator_apply Au).intervalIntegrable (μ := volume) 0 t)
    rw [S.realOperator_zero_apply] at hftc
    have hprod : ∫ s in (0 : ℝ)..t, Gbar.subtypeL (γ s) =
        (∫ s in Ioc 0 t, S.realOperator s u, S.realOperator t u - u) := by
      change ∫ s in (0 : ℝ)..t, (S.realOperator s u, S.realOperator s Au) = _
      refine Prod.ext ?_ ?_
      · change (ContinuousLinearMap.fst ℝ X X) (∫ s in (0 : ℝ)..t, _) = _
        rw [← hfst, ← intervalIntegral.integral_of_le ht.le]; rfl
      · change (ContinuousLinearMap.snd ℝ X X) (∫ s in (0 : ℝ)..t, _) = _
        rw [← hsnd, ← hftc]; rfl
    have hmem_int : Gbar.subtypeL (∫ s in (0 : ℝ)..t, γ s) ∈ Gbar := Subtype.prop _
    rwa [← hval, hprod] at hmem_int
  have horbit_all : ∀ (x : X) {t : ℝ}, 0 < t →
      (∫ s in Ioc 0 t, S.realOperator s x, S.realOperator t x - x) ∈ Gbar := fun x t ht ↦
    closure_minimal (fun u hu ↦ horbit_D hu ht)
      (hGbar_closed.preimage ((continuous_setIntegral_realOperator S ht).prodMk
        ((S.realOperator t).continuous.sub continuous_id))) (hD_dense x)
  intro p hp; obtain ⟨x, rfl⟩ := S.generator.mem_graph_iff'.mp hp
  have hxS : (x : X) ∈ S.domain := by simpa only [S.generator_domain] using x.property
  rw [← Submodule.topologicalClosure_coe]; refine hGbar_closed.mem_of_tendsto
    ((S.tendsto_average_orbit_zero (x : X)).prodMk_nhds (S.generator_tendsto ⟨x, hxS⟩)) ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  exact Gbar.smul_mem (1 / t) (horbit_all (x : X) ht)

/-- The smooth-vector submodule `S.smoothVectors = ⨅ m, S.generator.domainPow m` is a core. -/
theorem hasCore_generator_smoothVectors (S : StronglyContinuousSemigroup X) :
    S.generator.HasCore S.smoothVectors :=
  S.hasCore_generator_of_dense_invariant (fun _ hx ↦ (S.mem_smoothVectors.mp hx).mem_domain)
    S.dense_smoothVectors fun t _ hx ↦ S.mem_smoothVectors.mpr <| by
      simpa only [S.realOperator_coe] using (S.mem_smoothVectors.mp hx).realOperator (t := t)

/-- For every `k ≥ 1`, the iterated generator domain `S.generator.domainPow k` is a core. -/
theorem hasCore_generator_domainPow (S : StronglyContinuousSemigroup X) {k : ℕ} (hk : 1 ≤ k) :
    S.generator.HasCore (S.generator.domainPow k) :=
  S.hasCore_generator_of_dense_invariant
    (by simpa only [LinearPMap.domainPow_one, S.generator_domain] using
      S.generator.domainPow_antitone hk) (S.dense_domainPow k)
    fun t _ hx ↦ by simpa only [S.realOperator_coe] using S.realOperator_mem_domainPow (t := t) hx

/-- Every graph core `D` of `S.generator` is dense in the Banach space `X`. -/
theorem dense_of_hasCore_generator (S : StronglyContinuousSemigroup X) {D : Submodule ℝ X}
    (hcore : S.generator.HasCore D) : Dense (D : Set X) := by
  have hsub : ((S.generator.domRestrict D).graph : Set (X × X)) ⊆
      Prod.fst ⁻¹' closure (D : Set X) := fun p hp ↦ by
    obtain ⟨u, rfl⟩ :=
        (S.generator.domRestrict D).mem_graph_iff'.mp hp; exact subset_closure u.property.1
  have hgraph := hcore.graph_subset_of_isClosed (isClosed_closure.preimage continuous_fst) hsub
  have hdom : (S.domain : Set X) ⊆ closure (D : Set X) := fun v hv ↦
    hgraph (S.generator.mem_graph ⟨v, by rwa [S.generator_domain]⟩)
  exact fun x ↦ closure_minimal hdom isClosed_closure (S.dense_domain x)

/-- **Generator uniqueness from a core**: if `D` is a core for `S.generator` contained in
`T.generator.domain` on which `T.generator` and `S.generator` agree, then
`T.generator = S.generator`. -/
theorem generator_eq_of_hasCore {S T : StronglyContinuousSemigroup X} {D : Submodule ℝ X}
    (hcore : S.generator.HasCore D) (hDT : D ≤ T.generator.domain)
    (heq : ∀ (x : X) (hx : x ∈ D), T.generator ⟨x, hDT hx⟩ = S.generator ⟨x, hcore.le_domain hx⟩) :
    T.generator = S.generator := by
  have hST : S.generator ≤ T.generator := LinearPMap.le_of_le_graph <|
    hcore.graph_subset_of_isClosed T.isClosed_generator fun p hp ↦ by
      obtain ⟨u, rfl⟩ := (S.generator.domRestrict D).mem_graph_iff'.mp hp
      refine T.generator.mem_graph_iff'.mpr ⟨⟨u, hDT u.property.1⟩, Prod.ext rfl ?_⟩
      rw [LinearPMap.domRestrict_apply (x := u) (y := ⟨u, u.property.2⟩) rfl, heq u u.property.1]
  obtain ⟨ωS, MS, hbS⟩ := S.existsGrowthBound; obtain ⟨ωT, MT, hbT⟩ := T.existsGrowthBound
  exact (LinearPMap.eq_of_le_of_mem_continuousResolventSet hST
    (S.mem_continuousResolventSet_generator hbS
      (by linarith [le_max_left ωS ωT] : ωS < max ωS ωT + 1))
    (T.mem_continuousResolventSet_generator hbT
      (by linarith [le_max_right ωS ωT] : ωT < max ωS ωT + 1))).symm

/-- **Semigroup uniqueness from a generator core**: if `D` is a core for `S.generator` contained in
`T.generator.domain` on which `T.generator` and `S.generator` agree, then `T = S`. -/
theorem eq_of_hasCore_generator {S T : StronglyContinuousSemigroup X} {D : Submodule ℝ X}
    (hcore : S.generator.HasCore D) (hDT : D ≤ T.generator.domain)
    (heq : ∀ (x : X) (hx : x ∈ D), T.generator ⟨x, hDT hx⟩ = S.generator ⟨x, hcore.le_domain hx⟩) :
    T = S :=
  eq_of_generator_eq (generator_eq_of_hasCore hcore hDT heq)
end StronglyContinuousSemigroup
end Watanabe

/-! ### 2. Poisson exponential-to-power operator norm estimate -/

section PoissonBound
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem norm_pow_apply_sub_pow_apply_le_of_le {T : X →L[ℝ] X} {M : ℝ}
    (hpow : ∀ k : ℕ, ‖T ^ k‖ ≤ M) {n k : ℕ} (hnk : n ≤ k) (x : X) :
    ‖(T ^ k) x - (T ^ n) x‖ ≤ ((k : ℝ) - (n : ℝ)) * M * ‖(T - id ℝ X) x‖ := by
  induction k with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hnk; simp
  | succ k ih =>
    rcases hnk.eq_or_lt with rfl | hlt
    · simp
    · have hsplit : (T ^ (k + 1)) x - (T ^ n) x =
          (T ^ k) ((T - id ℝ X) x) + ((T ^ k) x - (T ^ n) x) := by
        rw [pow_succ, mul_apply_eq_comp, sub_apply, ContinuousLinearMap.id_apply, map_sub]; abel
      have hstep : ‖(T ^ k) ((T - id ℝ X) x)‖ ≤ M * ‖(T - id ℝ X) x‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hpow k) (norm_nonneg _))
      calc ‖(T ^ (k + 1)) x - (T ^ n) x‖
          ≤ ‖(T ^ k) ((T - id ℝ X) x)‖ + ‖(T ^ k) x - (T ^ n) x‖ := hsplit ▸ norm_add_le _ _
        _ ≤ M * ‖(T - id ℝ X) x‖ + ((k : ℝ) - (n : ℝ)) * M * ‖(T - id ℝ X) x‖ :=
            add_le_add hstep (ih (Nat.le_of_lt_succ hlt))
        _ = (((k + 1 : ℕ) : ℝ) - (n : ℝ)) * M * ‖(T - id ℝ X) x‖ := by push_cast; ring

private theorem hasSum_poisson_sq_centered (r : ℝ) :
    HasSum (fun k : ℕ ↦ Real.exp (-r) * ((k.factorial : ℝ)⁻¹ * r ^ k) * ((k : ℝ) - r) ^ 2) r := by
  let q : ℕ → ℝ := fun k ↦ (k.factorial : ℝ)⁻¹ * r ^ k
  have hq0 : HasSum q (Real.exp r) := by
    simpa only [Real.exp_eq_exp_ℝ, smul_eq_mul] using NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) r
  have hq1 : HasSum (fun k : ℕ ↦ (k : ℝ) * q k) (r * Real.exp r) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
    refine (hq0.mul_left r).congr_fun fun k ↦ ?_; dsimp only [q]
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    rw [Nat.factorial_succ, pow_succ]; push_cast; field_simp
  have hq2 : HasSum (fun k : ℕ ↦ (k : ℝ) * ((k : ℝ) - 1) * q k) (r ^ 2 * Real.exp r) := by
    rw [← hasSum_nat_add_iff' 2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, zero_mul, add_zero,
      Nat.cast_one, sub_self, mul_zero, sub_zero]
    refine (hq0.mul_left (r ^ 2)).congr_fun fun k ↦ ?_; dsimp only [q]
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hk2 : (k : ℝ) + 1 + 1 ≠ 0 := by positivity
    rw [Nat.factorial_succ (k + 1), Nat.factorial_succ k, pow_add]; push_cast; field_simp; ring
  have hcomb : HasSum (fun k : ℕ ↦ ((k : ℝ) - r) ^ 2 * q k) (r * Real.exp r) := by
    have hsum := (hq2.add (hq1.mul_left (1 - 2 * r))).add (hq0.mul_left (r ^ 2))
    rw [show r ^ 2 * Real.exp r + (1 - 2 * r) * (r * Real.exp r) + r ^ 2 * Real.exp r =
      r * Real.exp r by ring] at hsum; exact hsum.congr_fun fun k ↦ by ring
  have hscaled := hcomb.mul_left (Real.exp (-r))
  rw [show Real.exp (-r) * (r * Real.exp r) = r by
    rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]] at hscaled
  exact hscaled.congr_fun fun k ↦ by dsimp only [q]; ring

variable [CompleteSpace X]

/-- **Poisson exponential-to-power operator norm estimate**: on a real Banach space `X`, if
`T : X →L[ℝ] X` satisfies `‖T ^ k‖ ≤ M` for all `k : ℕ`, then for every `n : ℕ` and `x : X`,
`‖exp ((n : ℝ) • (T - id)) x - (T ^ n) x‖ ≤ M * √n * ‖(T - id) x‖`. -/
theorem norm_exp_natCast_smul_sub_id_sub_pow_le {T : X →L[ℝ] X} {M : ℝ}
    (hpow : ∀ k : ℕ, ‖T ^ k‖ ≤ M) (n : ℕ) (x : X) :
    ‖NormedSpace.exp ((n : ℝ) • (T - id ℝ X)) x - (T ^ n) x‖ ≤
      M * Real.sqrt (n : ℝ) * ‖(T - id ℝ X) x‖ := by
  have hM0 : 0 ≤ M := (norm_nonneg (T ^ 0)).trans (hpow 0)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  let r : ℝ := (n : ℝ); have hr : 0 < r := Nat.cast_pos.mpr hn
  let s : ℝ := Real.sqrt r; have hs : 0 < s := Real.sqrt_pos.mpr hr
  let p : ℕ → ℝ := fun k ↦ Real.exp (-r) * ((k.factorial : ℝ)⁻¹ * r ^ k)
  have hp_nonneg : ∀ k, 0 ≤ p k := fun k ↦ by dsimp only [p]; positivity
  have hp0 : HasSum p 1 := by
    have hq0 : HasSum (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ * r ^ k) (Real.exp r) := by
      simpa only [Real.exp_eq_exp_ℝ, smul_eq_mul] using
        NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) r
    simpa only [p, ← Real.exp_add, neg_add_cancel, Real.exp_zero] using hq0.mul_left (Real.exp (-r))
  let b : ℕ → ℝ := fun k ↦ (s / 2) * p k + (2 * s)⁻¹ * (p k * ((k : ℝ) - r) ^ 2)
  have hb : HasSum b s := by
    have hsum := (hp0.mul_left (s / 2)).add ((hasSum_poisson_sq_centered r).mul_left (2 * s)⁻¹)
    have hs_ne : s ≠ 0 := hs.ne'
    rwa [show s / 2 * 1 + (2 * s)⁻¹ * r = s by rw [← Real.sq_sqrt hr.le]; field_simp; ring] at hsum
  have hpb_le : ∀ k : ℕ, p k * |(k : ℝ) - r| ≤ b k := fun k ↦ by
    have hsq : 2 * s * |(k : ℝ) - r| ≤ s ^ 2 + ((k : ℝ) - r) ^ 2 := by
      nlinarith [sq_nonneg (|(k : ℝ) - r| - s), sq_abs ((k : ℝ) - r)]
    have hdiv : |(k : ℝ) - r| ≤ s / 2 + (2 * s)⁻¹ * ((k : ℝ) - r) ^ 2 := by
      rw [← le_div_iff₀' (by positivity : 0 < 2 * s)] at hsq
      have hs_ne : s ≠ 0 := hs.ne'; exact hsq.trans_eq (by field_simp)
    exact (mul_le_mul_of_nonneg_left hdiv (hp_nonneg k)).trans_eq (by dsimp only [b]; ring)
  have hexp_split :
      NormedSpace.exp (r • (T - id ℝ X)) = Real.exp (-r) • NormedSpace.exp (r • T) := by
    let +nondep : NormedAlgebra ℚ (X →L[ℝ] X) := .restrictScalars ℚ ℝ _
    rw [show r • (T - id ℝ X) = (-r) • (1 : X →L[ℝ] X) + r • T by
      rw [← ContinuousLinearMap.one_def, smul_sub, neg_smul, sub_eq_neg_add],
      NormedSpace.exp_add_of_commute (Commute.one_left _ |>.smul_left _ |>.smul_right _),
      NormedSpace.exp_real_smul_one, smul_mul_assoc, one_mul]
  have hvec : HasSum (fun k : ℕ ↦ p k • ((T ^ k) x - (T ^ n) x))
      (NormedSpace.exp (r • (T - id ℝ X)) x - (T ^ n) x) := by
    have hT_ser : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹ * r ^ k) • (T ^ k) x)
        (NormedSpace.exp (r • T) x) := by
      refine ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (r • T)).mapL
        (ContinuousLinearMap.apply ℝ X x)).congr_fun fun k ↦ ?_
      simp only [ContinuousLinearMap.apply_apply, smul_pow, smul_apply, smul_smul]
    have hpT : HasSum (fun k : ℕ ↦ p k • (T ^ k) x) (Real.exp (-r) • NormedSpace.exp (r • T) x) :=
      (hT_ser.const_smul (Real.exp (-r))).congr_fun fun k ↦ by dsimp only [p]; rw [smul_smul]
    rw [hexp_split, smul_apply]
    exact (hpT.sub (by simpa only [one_smul] using hp0.smul_const ((T ^ n) x))).congr_fun
      fun k ↦ smul_sub _ _ _
  have htel : ∀ k : ℕ, ‖(T ^ k) x - (T ^ n) x‖ ≤ |(k : ℝ) - r| * M * ‖(T - id ℝ X) x‖ := fun k ↦ by
    rcases le_total n k with hnk | hkn
    · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hnk))]
      exact norm_pow_apply_sub_pow_apply_le_of_le hpow hnk x
    · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hkn))]
      exact norm_pow_apply_sub_pow_apply_le_of_le hpow hkn x
  rw [← hvec.tsum_eq]; let D : ℝ := M * ‖(T - id ℝ X) x‖
  have hD0 : 0 ≤ D := by dsimp only [D]; positivity
  calc ‖∑' k : ℕ, p k • ((T ^ k) x - (T ^ n) x)‖
      ≤ s * D := tsum_of_norm_bounded (hb.mul_right D) fun k ↦ by
        rw [norm_smul, Real.norm_of_nonneg (hp_nonneg k)]
        exact (mul_le_mul_of_nonneg_left (htel k) (hp_nonneg k)).trans
          ((by dsimp only [D]; ring : p k * (|(k : ℝ) - r| * M * _) = _).le.trans
            (mul_le_mul_of_nonneg_right (hpb_le k) hD0))
    _ = M * Real.sqrt (n : ℝ) * ‖(T - id ℝ X) x‖ := by dsimp only [s, r, D]; ring
end PoissonBound

/-! ### 3. Chernoff stability, consistency, and discrete approximants -/

section ChernoffDefs
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A nonnegative-time operator family `V : ℝ≥0 → X →L[ℝ] X` is **Chernoff `(ω, M)`-power-bounded**
if `V 0 = id`, `1 ≤ M`, and `‖V t ^ m‖ ≤ M * exp (m * ω * t)` for all `t : ℝ≥0` and `m : ℕ`. -/
def IsChernoffPowerBounded (V : ℝ≥0 → X →L[ℝ] X) (ω M : ℝ) : Prop :=
  V 0 = id ℝ X ∧ 1 ≤ M ∧ ∀ (t : ℝ≥0) (m : ℕ), ‖V t ^ m‖ ≤ M * Real.exp ((m : ℝ) * ω * (t : ℝ))

/-- Definitional equality for `IsChernoffPowerBounded V ω M`. -/
theorem isChernoffPowerBounded_def (V : ℝ≥0 → X →L[ℝ] X) (ω M : ℝ) :
    IsChernoffPowerBounded V ω M = (V 0 = id ℝ X ∧ 1 ≤ M ∧
      ∀ (t : ℝ≥0) (m : ℕ), ‖V t ^ m‖ ≤ M * Real.exp ((m : ℝ) * ω * (t : ℝ))) :=
  by rw [IsChernoffPowerBounded]

/-- `IsChernoffPowerBounded V ω M` holds iff `V 0 = id`, `1 ≤ M`, and
`‖V t ^ m‖ ≤ M * exp (m * ω * t)` for all `t : ℝ≥0` and `m : ℕ`. -/
@[grind =] theorem isChernoffPowerBounded_iff {V : ℝ≥0 → X →L[ℝ] X} {ω M : ℝ} :
    IsChernoffPowerBounded V ω M ↔ V 0 = id ℝ X ∧ 1 ≤ M ∧
      ∀ (t : ℝ≥0) (m : ℕ), ‖V t ^ m‖ ≤ M * Real.exp ((m : ℝ) * ω * (t : ℝ)) := Iff.rfl

/-- Single-step criterion: if `V 0 = id` and `‖V t‖ ≤ exp (ω * t)` for all `t : ℝ≥0`, then
`IsChernoffPowerBounded V ω 1`. -/
theorem IsChernoffPowerBounded.of_norm_le_exp {V : ℝ≥0 → X →L[ℝ] X} {ω : ℝ}
    (hV0 : V 0 = id ℝ X) (hbound : ∀ t : ℝ≥0, ‖V t‖ ≤ Real.exp (ω * (t : ℝ))) :
    IsChernoffPowerBounded V ω 1 := by
  refine ⟨hV0, le_rfl, fun t m ↦ ?_⟩; rw [one_mul]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa only [pow_zero, ContinuousLinearMap.one_def, Nat.cast_zero, zero_mul, Real.exp_zero]
      using ContinuousLinearMap.norm_id_le
  · calc ‖V t ^ m‖ ≤ ‖V t‖ ^ m := norm_pow_le' (V t) hm
      _ ≤ (Real.exp (ω * (t : ℝ))) ^ m := pow_le_pow_left₀ (norm_nonneg _) (hbound t) m
      _ = Real.exp ((m : ℝ) * ω * (t : ℝ)) := by rw [← Real.exp_natCast_mul]; congr 1; ring

/-- Contraction criterion: if `V 0 = id` and `‖V t‖ ≤ 1` for all `t : ℝ≥0`, then
`IsChernoffPowerBounded V 0 1`. -/
theorem IsChernoffPowerBounded.of_norm_le_one {V : ℝ≥0 → X →L[ℝ] X}
    (hV0 : V 0 = id ℝ X) (hbound : ∀ t : ℝ≥0, ‖V t‖ ≤ 1) : IsChernoffPowerBounded V 0 1 :=
  IsChernoffPowerBounded.of_norm_le_exp hV0 fun t ↦ by simpa using hbound t

private theorem IsChernoffPowerBounded.exp_neg_smul {V : ℝ≥0 → X →L[ℝ] X} {ω M : ℝ}
    (hV : IsChernoffPowerBounded V ω M) :
    IsChernoffPowerBounded (fun t : ℝ≥0 ↦ Real.exp (-(ω * (t : ℝ))) • V t) 0 M := by
  refine ⟨by simp [hV.1], hV.2.1, fun t m ↦ ?_⟩
  rw [smul_pow, norm_smul, Real.norm_eq_abs, abs_pow, abs_of_pos (Real.exp_pos _),
    ← Real.exp_natCast_mul]
  calc Real.exp ((m : ℝ) * -(ω * (t : ℝ))) * ‖V t ^ m‖
      ≤ Real.exp ((m : ℝ) * -(ω * (t : ℝ))) * (M * Real.exp ((m : ℝ) * ω * (t : ℝ))) :=
        mul_le_mul_of_nonneg_left (hV.2.2 t m) (Real.exp_nonneg _)
    _ = M * (Real.exp ((m : ℝ) * -(ω * (t : ℝ))) * Real.exp ((m : ℝ) * ω * (t : ℝ))) := by ring
    _ = M * Real.exp ((m : ℝ) * 0 * (t : ℝ)) := by rw [← Real.exp_add]; congr 2; ring

/-- A family `V : ℝ≥0 → X →L[ℝ] X` is **Chernoff consistent** with `A : X →ₗ.[ℝ] X` on `D` if
`V 0 = id`, `D ≤ A.domain`, and `h⁻¹ • (V h.toNNReal x - x) → A x` as `h → 0⁺` on `D`. -/
def IsChernoffConsistentOn (V : ℝ≥0 → X →L[ℝ] X) (A : X →ₗ.[ℝ] X) (D : Submodule ℝ X) : Prop :=
  V 0 = id ℝ X ∧ D ≤ A.domain ∧ ∀ x : A.domain, (x : X) ∈ D →
    Tendsto (fun h : ℝ ↦ h⁻¹ • (V h.toNNReal (x : X) - (x : X))) (𝓝[>] 0) (𝓝 (A x))

/-- Definitional equality for `IsChernoffConsistentOn V A D`. -/
theorem isChernoffConsistentOn_def (V : ℝ≥0 → X →L[ℝ] X) (A : X →ₗ.[ℝ] X) (D : Submodule ℝ X) :
    IsChernoffConsistentOn V A D = (V 0 = id ℝ X ∧ D ≤ A.domain ∧ ∀ x : A.domain, (x : X) ∈ D →
      Tendsto (fun h : ℝ ↦ h⁻¹ • (V h.toNNReal (x : X) - (x : X))) (𝓝[>] 0) (𝓝 (A x))) :=
  by rw [IsChernoffConsistentOn]

/-- `IsChernoffConsistentOn V A D` holds iff `V 0 = id`, `D ≤ A.domain`, and
`h⁻¹ • (V h.toNNReal x - x) → A x` as `h → 0⁺` for every `x ∈ A.domain` with `(x : X) ∈ D`. -/
@[grind =] theorem isChernoffConsistentOn_iff {V : ℝ≥0 → X →L[ℝ] X} {A : X →ₗ.[ℝ] X}
    {D : Submodule ℝ X} : IsChernoffConsistentOn V A D ↔ V 0 = id ℝ X ∧ D ≤ A.domain ∧
      ∀ x : A.domain, (x : X) ∈ D →
        Tendsto (fun h : ℝ ↦ h⁻¹ • (V h.toNNReal (x : X) - (x : X))) (𝓝[>] 0) (𝓝 (A x)) := Iff.rfl

private theorem IsChernoffConsistentOn.subScalar {V : ℝ≥0 → X →L[ℝ] X} {A : X →ₗ.[ℝ] X}
    {D : Submodule ℝ X} (hV : IsChernoffConsistentOn V A D) (ω : ℝ) :
    IsChernoffConsistentOn (fun t : ℝ≥0 ↦ Real.exp (-(ω * (t : ℝ))) • V t)
      (LinearPMap.subScalar A ω) D := by
  refine ⟨by simp [hV.1], by rw [LinearPMap.subScalar_domain]; exact hV.2.1, fun x hx ↦ ?_⟩
  have hexp1 : Tendsto (fun h : ℝ ↦ Real.exp (-(ω * h))) (𝓝[>] 0) (𝓝 1) := by
    simpa using (by fun_prop : ContinuousAt (fun h : ℝ ↦ Real.exp (-(ω * h))) 0).tendsto.mono_left
      nhdsWithin_le_nhds
  have hslope : Tendsto (fun h : ℝ ↦ (Real.exp (-(ω * h)) - 1) / h) (𝓝[>] 0) (𝓝 (-ω)) := by
    simpa only [neg_mul] using
      (Real.tendsto_exp_mul_sub_one_div (-ω)).mono_left (nhdsGT_le_nhdsNE 0)
  let xA : A.domain := ⟨x, by simpa only [LinearPMap.subScalar_domain] using x.property⟩
  have hlim := (hexp1.smul (hV.2.2 xA hx)).add (hslope.smul (tendsto_const_nhds (x := (x : X))))
  rw [show LinearPMap.subScalar A ω x = A xA - ω • (x : X) by rw [LinearPMap.subScalar_apply]]
  refine (by simpa only [one_smul, neg_smul, sub_eq_add_neg] using hlim : Tendsto _ _ _).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  rw [smul_apply, Real.coe_toNNReal h hh.le, div_eq_inv_mul, mul_smul]; module

/-- The `n`-th **Chernoff approximant** `chernoffApprox V n t` of `V : ℝ≥0 → X →L[ℝ] X` at `t : ℝ`:
`id` when `n = 0` or `t ≤ 0`, and `V (t / n).toNNReal ^ n` when `0 < n` and `0 < t`. -/
def chernoffApprox (V : ℝ≥0 → X →L[ℝ] X) (n : ℕ) (t : ℝ) : X →L[ℝ] X :=
  if n = 0 ∨ t ≤ 0 then id ℝ X else V (t / (n : ℝ)).toNNReal ^ n

/-- Definitional equality for `chernoffApprox V n t`. -/
theorem chernoffApprox_def (V : ℝ≥0 → X →L[ℝ] X) (n : ℕ) (t : ℝ) : chernoffApprox V n t =
    if n = 0 ∨ t ≤ 0 then id ℝ X else V (t / (n : ℝ)).toNNReal ^ n := by rw [chernoffApprox]

/-- The `0`-th Chernoff approximant `chernoffApprox V 0 t` is the identity operator. -/
@[simp, grind =] theorem chernoffApprox_zero_left (V : ℝ≥0 → X →L[ℝ] X) (t : ℝ) :
    chernoffApprox V 0 t = id ℝ X := by simp [chernoffApprox]

/-- At time `t = 0`, every Chernoff approximant `chernoffApprox V n 0` is the identity operator. -/
@[simp, grind =] theorem chernoffApprox_zero_right (V : ℝ≥0 → X →L[ℝ] X) (n : ℕ) :
    chernoffApprox V n 0 = id ℝ X := by simp [chernoffApprox]

/-- For nonpositive time `t ≤ 0`, `chernoffApprox V n t` is the identity operator. -/
theorem chernoffApprox_of_nonpos (V : ℝ≥0 → X →L[ℝ] X) (n : ℕ) {t : ℝ} (ht : t ≤ 0) :
    chernoffApprox V n t = id ℝ X := by
  rw [chernoffApprox, ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr ht) h]

/-- For `0 < n` and `0 < t`, `chernoffApprox V n t` equals `V (t / n).toNNReal ^ n`. -/
theorem chernoffApprox_of_pos (V : ℝ≥0 → X →L[ℝ] X) {n : ℕ} {t : ℝ} (hn : 0 < n) (ht : 0 < t) :
    chernoffApprox V n t = V (t / (n : ℝ)).toNNReal ^ n := by
  have hcond : ¬ (n = 0 ∨ t ≤ 0) := by push Not; exact ⟨hn.ne', ht⟩
  rw [chernoffApprox, ite_eq_right_iff.mpr fun h ↦ absurd h hcond]

/-- When `V 0 = id` and `0 < n`, evaluating `chernoffApprox V n` at any `t : ℝ≥0` agrees
unconditionally with `V (t / n) ^ n` (including at `t = 0`). -/
theorem chernoffApprox_coe_of_pos {V : ℝ≥0 → X →L[ℝ] X} (hV0 : V 0 = id ℝ X)
    {n : ℕ} (hn : 0 < n) (t : ℝ≥0) : chernoffApprox V n (t : ℝ) = V (t / (n : ℝ≥0)) ^ n := by
  rcases eq_or_ne t 0 with rfl | ht0
  · rw [NNReal.coe_zero, chernoffApprox_zero_right, zero_div, hV0, ← ContinuousLinearMap.one_def,
      one_pow]
  · rw [chernoffApprox_of_pos V hn (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht0))]
    rw [← show ((t / (n : ℝ≥0) : ℝ≥0) : ℝ) = (t : ℝ) / (n : ℝ) by
      rw [NNReal.coe_div, NNReal.coe_natCast], Real.toNNReal_coe]

private theorem norm_chernoffApprox_le_on_Icc_zero {V : ℝ≥0 → X →L[ℝ] X} {M r : ℝ}
    (hV : IsChernoffPowerBounded V 0 M) (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 r) :
    ‖chernoffApprox V n t‖ ≤ M := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [chernoffApprox_zero_left]; exact ContinuousLinearMap.norm_id_le.trans hV.2.1
  · rcases ht.1.eq_or_lt with rfl | ht_pos
    · rw [chernoffApprox_zero_right]; exact ContinuousLinearMap.norm_id_le.trans hV.2.1
    · rw [chernoffApprox_of_pos V hn ht_pos]
      simpa only [mul_zero, zero_mul, Real.exp_zero, mul_one] using hV.2.2 _ n
end ChernoffDefs

/-! ### 4. Chernoff's product formula -/

section ChernoffProduct
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private def chernoffGenApprox (V : ℝ≥0 → X →L[ℝ] X) (h : ℝ) : X →L[ℝ] X :=
  if 0 < h then h⁻¹ • (V h.toNNReal - id ℝ X) else 0

private theorem hasGrowthBound_ofBounded_chernoffGenApprox {V : ℝ≥0 → X →L[ℝ] X} {M : ℝ}
    (hV : IsChernoffPowerBounded V 0 M) (h : ℝ) :
    (StronglyContinuousSemigroup.ofBounded (chernoffGenApprox V h)).HasGrowthBound 0 M := by
  refine StronglyContinuousSemigroup.hasGrowthBound_of_bound hV.2.1 fun t ht ↦ ?_
  rw [zero_mul, Real.exp_zero, mul_one,
    StronglyContinuousSemigroup.ofBounded_realOperator_of_nonneg _ ht]
  by_cases hh : 0 < h
  · rw [chernoffGenApprox, ite_eq_left_iff.mpr fun h' ↦ absurd hh h']
    let +nondep : NormedAlgebra ℚ (X →L[ℝ] X) := .restrictScalars ℚ ℝ _
    let s : ℝ := t / h; have hs : 0 ≤ s := div_nonneg ht hh.le
    have hsplit :
        t • (h⁻¹ • (V h.toNNReal - id ℝ X)) = (-s) • (1 : X →L[ℝ] X) + s • V h.toNNReal := by
      dsimp only [s]; rw [← ContinuousLinearMap.one_def, div_eq_mul_inv, smul_smul, smul_sub]
      module
    have hpow : ∀ m : ℕ, ‖V h.toNNReal ^ m‖ ≤ M := fun m ↦ by
      simpa only [mul_zero, zero_mul, Real.exp_zero, mul_one] using hV.2.2 h.toNNReal m
    calc ‖NormedSpace.exp (t • (h⁻¹ • (V h.toNNReal - id ℝ X)))‖
        ≤ ‖NormedSpace.exp ((-s) • (1 : X →L[ℝ] X))‖ * ‖NormedSpace.exp (s • V h.toNNReal)‖ := by
          rw [hsplit,
            NormedSpace.exp_add_of_commute (Commute.one_left _ |>.smul_left _ |>.smul_right _)]
          exact norm_mul_le _ _
      _ ≤ Real.exp (-s) * (M * Real.exp s) :=
          mul_le_mul (TauCeti.norm_exp_smul_one_le ContinuousLinearMap.norm_id_le (-s))
            (by simpa only [Real.norm_of_nonneg hs] using
              TauCeti.norm_exp_smul_le_mul_exp_of_norm_pow_le s hpow)
            (norm_nonneg _) (Real.exp_nonneg _)
      _ = M := by rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  · rw [chernoffGenApprox, ite_eq_right_iff.mpr fun h' ↦ absurd h' hh, smul_zero,
      NormedSpace.exp_zero, ContinuousLinearMap.one_def]
    exact ContinuousLinearMap.norm_id_le.trans hV.2.1

private theorem tendsto_resolvent_ofBounded_chernoffGenApprox (S : StronglyContinuousSemigroup X)
    {M_S M : ℝ} (hbS : S.HasGrowthBound 0 M_S) {V : ℝ≥0 → X →L[ℝ] X}
    (hV_pow : IsChernoffPowerBounded V 0 M) {D : Submodule ℝ X}
    (hcore : S.generator.HasCore D) (hV_cons : IsChernoffConsistentOn V S.generator D) (z : X) :
    Tendsto (fun h : ℝ ↦ LinearPMap.resolvent
      (StronglyContinuousSemigroup.ofBounded (chernoffGenApprox V h)).generator 1 z)
      (𝓝[>] 0) (𝓝 (LinearPMap.resolvent S.generator 1 z)) := by
  let T := fun h : ℝ ↦ StronglyContinuousSemigroup.ofBounded (chernoffGenApprox V h)
  have hbT : ∀ h : ℝ, (T h).HasGrowthBound 0 M :=
    fun h ↦ hasGrowthBound_ofBounded_chernoffGenApprox hV_pow h
  have hresS : (1 : ℝ) ∈ LinearPMap.continuousResolventSet S.generator :=
    S.mem_continuousResolventSet_generator hbS zero_lt_one
  let W : Set X := {w : X | ∃ u : X, ∃ hu : u ∈ D, u - S.generator ⟨u, hcore.le_domain hu⟩ = w}
  have hdenseW : Dense W := by
    let s : Set (X × X) := (fun p : X × X ↦ p.1 - p.2) ⁻¹' closure W
    have hsub : ((S.generator.domRestrict D).graph : Set (X × X)) ⊆ s := fun p hp ↦ by
      obtain ⟨u, rfl⟩ := (S.generator.domRestrict D).mem_graph_iff'.mp hp
      exact subset_closure ⟨u, u.property.1, by
        dsimp only; rw [LinearPMap.domRestrict_apply (x := u) (y := ⟨u, u.property.2⟩) rfl]⟩
    have hgraph := hcore.graph_subset_of_isClosed
      (isClosed_closure.preimage (continuous_fst.sub continuous_snd)) hsub
    intro y; let x₀ : X := LinearPMap.resolvent S.generator 1 y
    have hx₀ : x₀ ∈ S.generator.domain := LinearPMap.resolvent_mem_domain hresS y
    have hid : x₀ - S.generator ⟨x₀, hx₀⟩ = y := by
      simpa only [one_smul] using LinearPMap.smul_sub_apply_resolvent hresS y
    have hmem : x₀ - S.generator ⟨x₀, hx₀⟩ ∈ closure W := hgraph (S.generator.mem_graph ⟨x₀, hx₀⟩)
    rwa [hid] at hmem
  have hbound : ∀ᶠ h : ℝ in 𝓝[>] 0, ‖LinearPMap.resolvent (T h).generator 1‖ ≤ M :=
    Eventually.of_forall fun h ↦ by
      simpa only [sub_zero, div_one] using (T h).norm_generator_resolvent_le (hbT h) zero_lt_one
  refine ContinuousLinearMap.tendsto_apply_of_dense hdenseW hbound (fun w hw ↦ ?_) z
  obtain ⟨u, huD, rfl⟩ := hw; let Au : X := S.generator ⟨u, hcore.le_domain huD⟩
  rw [show LinearPMap.resolvent S.generator 1 (u - Au) = u by
    simpa only [one_smul] using LinearPMap.resolvent_smul_sub_apply hresS ⟨u, hcore.le_domain huD⟩]
  have hdiff_eq : ∀ h : ℝ, LinearPMap.resolvent (T h).generator 1 (u - Au) - u =
      LinearPMap.resolvent (T h).generator 1 (chernoffGenApprox V h u - Au) := fun h ↦ by
    have hresT := (T h).mem_continuousResolventSet_generator (hbT h) zero_lt_one
    let uT : (T h).generator.domain := ⟨u, by
      rw [(T h).generator_domain]; exact StronglyContinuousSemigroup.mem_ofBounded_domain _ u⟩
    have hgenT : (T h).generator uT = chernoffGenApprox V h u :=
      LinearPMap.congr_fun (StronglyContinuousSemigroup.ofBounded_generator _) uT.property
        Submodule.mem_top
    have hRT : LinearPMap.resolvent (T h).generator 1 (u - chernoffGenApprox V h u) = u := by
      simpa only [one_smul, hgenT] using LinearPMap.resolvent_smul_sub_apply hresT uT
    calc LinearPMap.resolvent (T h).generator 1 (u - Au) - u
        = LinearPMap.resolvent (T h).generator 1 (u - Au) -
            LinearPMap.resolvent (T h).generator 1 (u - chernoffGenApprox V h u) := by rw [hRT]
      _ = LinearPMap.resolvent (T h).generator 1 (chernoffGenApprox V h u - Au) := by
            rw [← map_sub]; congr 1; abel
  have hcons : Tendsto (fun h : ℝ ↦ ‖chernoffGenApprox V h u - Au‖) (𝓝[>] 0) (𝓝 0) := by
    refine (tendsto_zero_iff_norm_tendsto_zero.mp
      (tendsto_sub_nhds_zero_iff.mpr (hV_cons.2.2 ⟨u, hV_cons.2.1 huD⟩ huD))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    rw [chernoffGenApprox, ite_eq_left_iff.mpr fun h' ↦ absurd hh h', smul_apply, sub_apply,
      ContinuousLinearMap.id_apply]
  have hzero : Tendsto
      (fun h : ℝ ↦ LinearPMap.resolvent (T h).generator 1 (u - Au) - u) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm (fun h ↦ ?_) (by simpa only [mul_zero] using hcons.const_mul M)
    rw [hdiff_eq h]
    have hRh : ‖LinearPMap.resolvent (T h).generator 1‖ ≤ M := by
      simpa only [sub_zero, div_one] using (T h).norm_generator_resolvent_le (hbT h) zero_lt_one
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right hRh (norm_nonneg _))
  simpa only [sub_add_cancel, zero_add] using hzero.add_const u

private theorem tendstoUniformlyOn_chernoffApprox_zero (S : StronglyContinuousSemigroup X)
    {M_S M : ℝ} (hbS : S.HasGrowthBound 0 M_S) {V : ℝ≥0 → X →L[ℝ] X}
    (hV_pow : IsChernoffPowerBounded V 0 M) {D : Submodule ℝ X}
    (hcore : S.generator.HasCore D) (hV_cons : IsChernoffConsistentOn V S.generator D)
    (x : X) (r : ℝ) :
    TendstoUniformlyOn (fun (n : ℕ) (t : ℝ) ↦ chernoffApprox V n t x)
      (fun t : ℝ ↦ S.realOperator t x) atTop (Icc 0 r) := by
  rcases lt_or_ge r 0 with hr_lt | hr0
  · rw [Icc_eq_empty (not_le.mpr hr_lt)]; exact tendstoUniformlyOn_empty
  rcases hr0.eq_or_lt with rfl | hr
  · rw [Icc_self, tendstoUniformlyOn_singleton_iff_tendsto]; simp
  let C : ℝ := max M M_S
  have hS_le : ∀ t ∈ Icc (0 : ℝ) r, ‖S.realOperator t‖ ≤ C := fun _ ht ↦
    (by simpa only [max_self, zero_mul, Real.exp_zero, mul_one] using
      hbS.norm_le_mul_exp_max_zero_mul_of_le ht.1 ht.2 : _ ≤ M_S).trans (le_max_right M M_S)
  refine tendstoUniformlyOn_apply_of_dense (S.dense_of_hasCore_generator hcore) (s := Icc 0 r)
    (C := C) (Eventually.of_forall fun n _ ht ↦
      (norm_chernoffApprox_le_on_Icc_zero hV_pow n ht).trans (le_max_left M M_S))
    hS_le (fun u huD ↦ ?_) x
  let T := fun h : ℝ ↦ StronglyContinuousSemigroup.ofBounded (chernoffGenApprox V h)
  have hbT_C : ∀ h : ℝ, (T h).HasGrowthBound 0 C := fun h ↦
    (hasGrowthBound_ofBounded_chernoffGenApprox hV_pow h).mono_const (le_max_left M M_S)
  have hunif_T := S.tendstoUniformlyOn_realOperator_of_tendsto_resolvent
    (hbS.mono_const (le_max_right M M_S)) hbT_C zero_lt_one
    (tendsto_resolvent_ofBounded_chernoffGenApprox S hbS hV_pow hcore hV_cons) u r
  let Au : X := S.generator ⟨u, hcore.le_domain huD⟩; let K : ℝ := ‖Au‖ + 1
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (hV_cons.2.2 ⟨u, hcore.le_domain huD⟩ huD) 1 zero_lt_one
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  obtain ⟨U₂, hU₂_open, hU₂_zero, hU₂⟩ := mem_nhdsWithin.mp
    ((Metric.tendstoUniformlyOn_iff.mp hunif_T) (ε / 2) (half_pos hε))
  obtain ⟨δ₂, hδ₂_pos, hball₂⟩ := Metric.isOpen_iff.mp hU₂_open 0 hU₂_zero
  let δ : ℝ := min δ₁ δ₂
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ ↦ r / (n : ℝ))
      atTop (𝓝 0)).eventually (gt_mem_nhds (lt_min hδ₁_pos hδ₂_pos)),
    (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) :
      Tendsto (fun n : ℕ ↦ M * r * K / Real.sqrt (n : ℝ)) atTop (𝓝 0)).eventually
      (gt_mem_nhds (half_pos hε))] with n hn hrn hsqrtn t ht
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · simp [hε]
  let h : ℝ := t / (n : ℝ); have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hh_pos : 0 < h := div_pos ht_pos hn_pos
  have hdist_δ : dist h 0 < δ := by
    rw [Real.dist_0_eq_abs, abs_of_pos hh_pos]
    exact (div_le_div_of_nonneg_right ht.2 hn_pos.le).trans_lt hrn
  have hquot_le : ‖h⁻¹ • (V h.toNNReal u - u)‖ ≤ K := by
    have hclose := hδ₁ hh_pos (hdist_δ.trans_le (min_le_left δ₁ δ₂))
    rw [dist_eq_norm] at hclose; dsimp only [K, Au] at hclose ⊢
    linarith [norm_le_insert' (h⁻¹ • (V h.toNNReal u - u)) Au]
  have hT_close : ‖(T h).realOperator t u - S.realOperator t u‖ < ε / 2 := by
    have hval := hU₂ ⟨hball₂ (hdist_δ.trans_le (min_le_right δ₁ δ₂)), hh_pos⟩ t ht
    rwa [dist_eq_norm, norm_sub_rev] at hval
  have hTh_eq : (T h).realOperator t u = NormedSpace.exp ((n : ℝ) • (V h.toNNReal - id ℝ X)) u := by
    rw [StronglyContinuousSemigroup.ofBounded_realOperator_apply_of_nonneg _ ht.1,
      chernoffGenApprox, ite_eq_left_iff.mpr fun h' ↦ absurd hh_pos h', smul_smul]
    have ht_ne : t ≠ 0 := ht_pos.ne'; have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    rw [show t * h⁻¹ = (n : ℝ) by dsimp only [h]; field_simp]
  have hpow_Vh : ∀ k : ℕ, ‖V h.toNNReal ^ k‖ ≤ M := fun k ↦ by
    simpa only [mul_zero, zero_mul, Real.exp_zero, mul_one] using hV_pow.2.2 h.toNNReal k
  have hpoiss := norm_exp_natCast_smul_sub_id_sub_pow_le hpow_Vh n u
  have hstep_norm : ‖(V h.toNNReal - id ℝ X) u‖ = h * ‖h⁻¹ • (V h.toNNReal u - u)‖ := by
    rw [sub_apply, ContinuousLinearMap.id_apply, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos hh_pos, mul_inv_cancel_left₀ hh_pos.ne']
  have hM0 : 0 ≤ M := zero_le_one.trans hV_pow.2.1
  have hsqrt_id : Real.sqrt (n : ℝ) * h = t / Real.sqrt (n : ℝ) := by
    dsimp only [h]; have hsq := Real.mul_self_sqrt hn_pos.le
    have hsqrt_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'; field_simp; nlinarith
  have hC_close : ‖(T h).realOperator t u - chernoffApprox V n t u‖ < ε / 2 := by
    rw [hTh_eq, chernoffApprox_of_pos V hn ht_pos]
    calc ‖NormedSpace.exp ((n : ℝ) • (V h.toNNReal - id ℝ X)) u - (V h.toNNReal ^ n) u‖
        ≤ M * (Real.sqrt (n : ℝ) * h) * ‖h⁻¹ • (V h.toNNReal u - u)‖ := by
          rw [← mul_assoc, mul_assoc (M * _), ← hstep_norm]; exact hpoiss
      _ = (M * t / Real.sqrt (n : ℝ)) * ‖h⁻¹ • (V h.toNNReal u - u)‖ := by rw [hsqrt_id]; ring
      _ ≤ M * r * K / Real.sqrt (n : ℝ) :=
          (mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 hM0)
            (Real.sqrt_nonneg _)) hquot_le (norm_nonneg _) (by positivity)).trans_eq (by ring)
      _ < ε / 2 := hsqrtn
  rw [dist_eq_norm, norm_sub_rev]
  have htri := norm_sub_le_norm_sub_add_norm_sub (chernoffApprox V n t u)
    ((T h).realOperator t u) (S.realOperator t u)
  rw [norm_sub_rev (chernoffApprox V n t u) ((T h).realOperator t u)] at htri; linarith

namespace StronglyContinuousSemigroup

/-- **Chernoff's product theorem** (compact-time uniform convergence): on a real Banach space `X`,
let `S` be a $C_0$-semigroup with growth bound `(ω, M_S)`, let `V : ℝ≥0 → X →L[ℝ] X` be Chernoff
`(ω, M)`-power-bounded, and let `D` be a graph core for `S.generator` on which `V` is Chernoff
consistent with `S.generator`. Then for every `x : X` and `r : ℝ`, `chernoffApprox V n t x`
converges to `S.realOperator t x` uniformly on `Set.Icc 0 r` as `n → ∞`. -/
theorem tendstoUniformlyOn_chernoffApprox (S : StronglyContinuousSemigroup X)
    {ω M_S M : ℝ} (hbS : S.HasGrowthBound ω M_S) {V : ℝ≥0 → X →L[ℝ] X}
    (hV_pow : IsChernoffPowerBounded V ω M) {D : Submodule ℝ X}
    (hcore : S.generator.HasCore D) (hV_cons : IsChernoffConsistentOn V S.generator D)
    (x : X) (r : ℝ) :
    TendstoUniformlyOn (fun (n : ℕ) (t : ℝ) ↦ chernoffApprox V n t x)
      (fun t : ℝ ↦ S.realOperator t x) atTop (Icc 0 r) := by
  rcases lt_or_ge r 0 with hr_lt | hr0
  · rw [Icc_eq_empty (not_le.mpr hr_lt)]; exact tendstoUniformlyOn_empty
  let S' : StronglyContinuousSemigroup X := S.expShift ω
  let V' : ℝ≥0 → X →L[ℝ] X := fun h ↦ Real.exp (-(ω * (h : ℝ))) • V h
  have hbS' : S'.HasGrowthBound 0 M_S := by simpa only [sub_self] using hbS.expShift (lambda := ω)
  have hcore' : S'.generator.HasCore D :=
    S.generator_expShift ω ▸ hasCore_subScalar S.isClosed_generator hcore ω
  have hV'_cons : IsChernoffConsistentOn V' S'.generator D :=
    S.generator_expShift ω ▸ hV_cons.subScalar ω
  have hunif' := tendstoUniformlyOn_chernoffApprox_zero S' hbS' hV_pow.exp_neg_smul hcore'
    hV'_cons x r
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  let B : ℝ := Real.exp (|ω| * r); have hB : 0 < B := Real.exp_pos _
  filter_upwards [eventually_gt_atTop 0,
    (Metric.tendstoUniformlyOn_iff.mp hunif') (ε / B) (div_pos hε hB)] with n hn hn_close t ht
  have hfactor : chernoffApprox V n t x - S.realOperator t x =
      Real.exp (ω * t) • (chernoffApprox V' n t x - S'.realOperator t x) := by
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · simp [S']
    · have hdiv_pos : 0 < t / (n : ℝ) := div_pos ht_pos (Nat.cast_pos.mpr hn)
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hC' : chernoffApprox V' n t = Real.exp (-(ω * t)) • chernoffApprox V n t := by
        rw [chernoffApprox_of_pos V' hn ht_pos, chernoffApprox_of_pos V hn ht_pos]
        dsimp only [V']; rw [smul_pow, Real.coe_toNNReal _ hdiv_pos.le, ← Real.exp_natCast_mul]
        congr 2; field_simp
      rw [hC', S.expShift_realOperator_of_nonneg ω t ht.1, smul_apply, smul_apply, ← smul_sub,
        smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  have hexp_le : Real.exp (ω * t) ≤ B := Real.exp_le_exp.mpr <|
    (mul_le_mul_of_nonneg_right (le_abs_self ω) ht.1).trans
      (mul_le_mul_of_nonneg_left ht.2 (abs_nonneg ω))
  have hmid : ‖chernoffApprox V' n t x - S'.realOperator t x‖ < ε / B := by
    simpa [dist_eq_norm, norm_sub_rev] using hn_close t ht
  rw [dist_eq_norm, norm_sub_rev, hfactor, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  calc Real.exp (ω * t) * ‖chernoffApprox V' n t x - S'.realOperator t x‖
      ≤ B * ‖chernoffApprox V' n t x - S'.realOperator t x‖ :=
        mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _)
    _ < ε := (mul_lt_mul_of_pos_left hmid hB).trans_eq (mul_div_cancel₀ ε hB.ne')

/-- **Pointwise Chernoff product formula**: under `tendstoUniformlyOn_chernoffApprox` hypotheses,
for every `t : ℝ≥0` and `x : X`, `(V (t / n) ^ n) x → S t x` as `n → ∞`. -/
theorem tendsto_chernoffApprox (S : StronglyContinuousSemigroup X)
    {ω M_S M : ℝ} (hbS : S.HasGrowthBound ω M_S) {V : ℝ≥0 → X →L[ℝ] X}
    (hV_pow : IsChernoffPowerBounded V ω M) {D : Submodule ℝ X}
    (hcore : S.generator.HasCore D) (hV_cons : IsChernoffConsistentOn V S.generator D)
    (t : ℝ≥0) (x : X) : Tendsto (fun n : ℕ ↦ (V (t / (n : ℝ≥0)) ^ n) x) atTop (𝓝 (S t x)) := by
  have hpt : Tendsto (fun n : ℕ ↦ chernoffApprox V n (t : ℝ) x) atTop (𝓝 (S t x)) := by
    simpa only [S.realOperator_coe] using
      (S.tendstoUniformlyOn_chernoffApprox hbS hV_pow hcore hV_cons x (t : ℝ)).tendsto_at
        (right_mem_Icc.mpr t.coe_nonneg)
  refine hpt.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [chernoffApprox_coe_of_pos hV_pow.1 hn t]
end StronglyContinuousSemigroup
end ChernoffProduct

/-! ### 5. Backward-Euler (Post–Widder) and Lie–Trotter product formulas -/

section EulerAndLieTrotter
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Single **backward-Euler** (normalized resolvent) step of `A : X →ₗ.[ℝ] X` at step size
`h : ℝ≥0`: `id` at `h = 0` and `(h : ℝ)⁻¹ • LinearPMap.resolvent A (h : ℝ)⁻¹` when `0 < h`. -/
def backwardEulerStep (A : X →ₗ.[ℝ] X) (h : ℝ≥0) : X →L[ℝ] X :=
  if h = 0 then id ℝ X else (h : ℝ)⁻¹ • LinearPMap.resolvent A (h : ℝ)⁻¹

/-- Definitional equality for `backwardEulerStep A h`. -/
theorem backwardEulerStep_def (A : X →ₗ.[ℝ] X) (h : ℝ≥0) : backwardEulerStep A h =
    if h = 0 then id ℝ X else (h : ℝ)⁻¹ • LinearPMap.resolvent A (h : ℝ)⁻¹ :=
  by rw [backwardEulerStep]

/-- At step size `h = 0`, `backwardEulerStep A 0` is the identity operator. -/
@[simp, grind =] theorem backwardEulerStep_zero (A : X →ₗ.[ℝ] X) :
    backwardEulerStep A 0 = id ℝ X := by simp [backwardEulerStep]

/-- For positive step size `0 < h`, `backwardEulerStep A h` equals
`(h : ℝ)⁻¹ • LinearPMap.resolvent A (h : ℝ)⁻¹`. -/
theorem backwardEulerStep_of_pos (A : X →ₗ.[ℝ] X) {h : ℝ≥0} (hh : 0 < h) :
    backwardEulerStep A h = (h : ℝ)⁻¹ • LinearPMap.resolvent A (h : ℝ)⁻¹ := by
  rw [backwardEulerStep, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hh.ne']

private theorem isChernoffPowerBounded_comp (S₁ S₂ : ContractionSemigroup X) :
    IsChernoffPowerBounded (fun h : ℝ≥0 ↦ (S₁ h).comp (S₂ h)) 0 1 := by
  have h0 : (S₁ 0).comp (S₂ 0) = id ℝ X := by
    rw [← S₁.toStronglyContinuousSemigroup_apply, ← S₂.toStronglyContinuousSemigroup_apply,
      StronglyContinuousSemigroup.map_zero, StronglyContinuousSemigroup.map_zero,
      ContinuousLinearMap.id_comp]
  exact IsChernoffPowerBounded.of_norm_le_one h0 fun h ↦
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (S₁.contracting h) (S₂.contracting h) (norm_nonneg _) zero_le_one).trans_eq
        (one_mul 1))

variable [CompleteSpace X]

/-- For a contraction semigroup `S`, `backwardEulerStep` of its generator is `(0, 1)`-bounded. -/
theorem ContractionSemigroup.isChernoffPowerBounded_backwardEulerStep
    (S : ContractionSemigroup X) :
    IsChernoffPowerBounded (backwardEulerStep S.toStronglyContinuousSemigroup.generator) 0 1 := by
  refine IsChernoffPowerBounded.of_norm_le_one (backwardEulerStep_zero _) fun h ↦ ?_
  rcases eq_or_ne h 0 with rfl | hh0
  · rw [backwardEulerStep_zero]; exact ContinuousLinearMap.norm_id_le
  · have hh : 0 < h := pos_iff_ne_zero.mpr hh0
    have hinv_pos : 0 < (h : ℝ)⁻¹ := inv_pos.mpr (NNReal.coe_pos.mpr hh)
    rw [backwardEulerStep_of_pos _ hh]
    exact norm_smul_resolvent_le hinv_pos (by simpa only [sub_zero] using
      S.toStronglyContinuousSemigroup.norm_generator_resolvent_le S.hasGrowthBound hinv_pos)

/-- For a contraction semigroup `S`, `backwardEulerStep` is consistent on its generator domain. -/
theorem ContractionSemigroup.isChernoffConsistentOn_backwardEulerStep
    (S : ContractionSemigroup X) :
    IsChernoffConsistentOn (backwardEulerStep S.toStronglyContinuousSemigroup.generator)
      S.toStronglyContinuousSemigroup.generator
      S.toStronglyContinuousSemigroup.generator.domain := by
  let A := S.toStronglyContinuousSemigroup.generator
  refine ⟨backwardEulerStep_zero A, le_rfl, fun x _ ↦ ?_⟩
  refine ((S.toStronglyContinuousSemigroup.tendsto_yosidaApproximation_generator
    ⟨x, by simpa only [StronglyContinuousSemigroup.generator_domain] using x.property⟩).comp
    tendsto_inv_nhdsGT_zero).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  rw [Function.comp_apply, backwardEulerStep_of_pos A (Real.toNNReal_pos.mpr hh),
    Real.coe_toNNReal h hh.le, smul_apply, LinearPMap.yosidaApproximation_apply, smul_sub,
    smul_smul, pow_two]

/-- **Post–Widder / backward-Euler compact-time uniform convergence** on `Set.Icc 0 r`. -/
theorem ContractionSemigroup.tendstoUniformlyOn_backwardEuler
    (S : ContractionSemigroup X) (x : X) (r : ℝ) :
    TendstoUniformlyOn (fun (n : ℕ) (t : ℝ) ↦
      chernoffApprox (backwardEulerStep S.toStronglyContinuousSemigroup.generator) n t x)
      (fun t : ℝ ↦ S.realOperator t x) atTop (Icc 0 r) :=
  S.toStronglyContinuousSemigroup.tendstoUniformlyOn_chernoffApprox S.hasGrowthBound
    S.isChernoffPowerBounded_backwardEulerStep
    S.toStronglyContinuousSemigroup.isClosed_generator.hasCore_domain
    S.isChernoffConsistentOn_backwardEulerStep x r

/-- **Post–Widder / backward-Euler exponential formula**: for a contraction semigroup `S` on a real
Banach space `X`, `0 < t`, and `x : X`, `(((n / t) • R(n / t, A)) ^ n) x → S t x` as `n → ∞`. -/
theorem ContractionSemigroup.tendsto_backwardEuler_pos
    (S : ContractionSemigroup X) {t : ℝ≥0} (ht : 0 < t) (x : X) :
    Tendsto (fun n : ℕ ↦ ((((n : ℝ) / (t : ℝ)) • LinearPMap.resolvent
      S.toStronglyContinuousSemigroup.generator ((n : ℝ) / (t : ℝ))) ^ n) x)
      atTop (𝓝 (S t x)) := by
  refine (S.toStronglyContinuousSemigroup.tendsto_chernoffApprox S.hasGrowthBound
    S.isChernoffPowerBounded_backwardEulerStep
    S.toStronglyContinuousSemigroup.isClosed_generator.hasCore_domain
    S.isChernoffConsistentOn_backwardEulerStep t x).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [backwardEulerStep_of_pos _ (div_pos ht (Nat.cast_pos.mpr hn)), NNReal.coe_div,
    NNReal.coe_natCast, inv_div]

private theorem isChernoffConsistentOn_comp_of_sum_eq (S₁ S₂ : StronglyContinuousSemigroup X)
    {A₃ : X →ₗ.[ℝ] X} {D : Submodule ℝ X} (hD₁ : D ≤ S₁.generator.domain)
    (hD₂ : D ≤ S₂.generator.domain) (hD₃ : D ≤ A₃.domain)
    (hsum : ∀ (u : X) (hu : u ∈ D),
      A₃ ⟨u, hD₃ hu⟩ = S₁.generator ⟨u, hD₁ hu⟩ + S₂.generator ⟨u, hD₂ hu⟩) :
    IsChernoffConsistentOn (fun h : ℝ≥0 ↦ (S₁ h).comp (S₂ h)) A₃ D := by
  refine ⟨by simp, hD₃, fun x hxD ↦ ?_⟩; let u : X := x
  have hq₂ : Tendsto (fun h : ℝ ↦ h⁻¹ • (S₂.realOperator h u - u)) (𝓝[>] 0)
      (𝓝 (S₂.generator ⟨u, hD₂ hxD⟩)) := by
    simpa only [one_div] using S₂.generator_tendsto ⟨u, S₂.generator_domain ▸ hD₂ hxD⟩
  have hq₁ : Tendsto (fun h : ℝ ↦ h⁻¹ • (S₁.realOperator h u - u)) (𝓝[>] 0)
      (𝓝 (S₁.generator ⟨u, hD₁ hxD⟩)) := by
    simpa only [one_div] using S₁.generator_tendsto ⟨u, S₁.generator_domain ▸ hD₁ hxD⟩
  have hjoint : Tendsto (fun h : ℝ ↦ S₁.realOperator h (h⁻¹ • (S₂.realOperator h u - u)))
      (𝓝[>] 0) (𝓝 (S₂.generator ⟨u, hD₂ hxD⟩)) := by
    simpa only [id_eq, S₁.realOperator_zero_apply] using
      S₁.tendsto_realOperator_apply (tendsto_id.mono_left nhdsWithin_le_nhds) hq₂
  rw [show A₃ x = S₁.generator ⟨u, hD₁ hxD⟩ + S₂.generator ⟨u, hD₂ hxD⟩ from hsum u hxD]
  refine (hq₁.add hjoint).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h _
  rw [ContinuousLinearMap.comp_apply, ← S₁.realOperator_def, ← S₂.realOperator_def,
    map_smul, map_sub, ← smul_add]; congr 1; abel

/-- **Lie–Trotter product formula on cores** (compact-time uniform convergence): let `S₁, S₂, S₃`
be contraction semigroups on a real Banach space `X`, and let `D` be a graph core for
`S₃.toStronglyContinuousSemigroup.generator` contained in the generator domains of `S₁` and `S₂`
such that `A₃ u = A₁ u + A₂ u` on `D`. Then `chernoffApprox (fun h ↦ (S₁ h).comp (S₂ h)) n t x`
converges to `S₃.realOperator t x` uniformly on `Set.Icc 0 r`. -/
theorem ContractionSemigroup.tendstoUniformlyOn_lieTrotter_of_hasCore
    {S₁ S₂ S₃ : ContractionSemigroup X} {D : Submodule ℝ X}
    (hcore : S₃.toStronglyContinuousSemigroup.generator.HasCore D)
    (hD₁ : D ≤ S₁.toStronglyContinuousSemigroup.generator.domain)
    (hD₂ : D ≤ S₂.toStronglyContinuousSemigroup.generator.domain)
    (hsum : ∀ (u : X) (hu : u ∈ D), S₃.toStronglyContinuousSemigroup.generator
      ⟨u, hcore.le_domain hu⟩ = S₁.toStronglyContinuousSemigroup.generator ⟨u, hD₁ hu⟩ +
        S₂.toStronglyContinuousSemigroup.generator ⟨u, hD₂ hu⟩) (x : X) (r : ℝ) :
    TendstoUniformlyOn (fun (n : ℕ) (t : ℝ) ↦
      chernoffApprox (fun h : ℝ≥0 ↦ (S₁ h).comp (S₂ h)) n t x)
      (fun t : ℝ ↦ S₃.realOperator t x) atTop (Icc 0 r) :=
  S₃.toStronglyContinuousSemigroup.tendstoUniformlyOn_chernoffApprox S₃.hasGrowthBound
    (isChernoffPowerBounded_comp S₁ S₂) hcore
    (isChernoffConsistentOn_comp_of_sum_eq S₁.toStronglyContinuousSemigroup
      S₂.toStronglyContinuousSemigroup hD₁ hD₂ hcore.le_domain hsum) x r

/-- **Pointwise Lie–Trotter product formula on cores**: under the hypotheses of
`tendstoUniformlyOn_lieTrotter_of_hasCore`, `(((S₁ (t / n)).comp (S₂ (t / n))) ^ n) x → S₃ t x`. -/
theorem ContractionSemigroup.tendsto_lieTrotter_of_hasCore
    {S₁ S₂ S₃ : ContractionSemigroup X} {D : Submodule ℝ X}
    (hcore : S₃.toStronglyContinuousSemigroup.generator.HasCore D)
    (hD₁ : D ≤ S₁.toStronglyContinuousSemigroup.generator.domain)
    (hD₂ : D ≤ S₂.toStronglyContinuousSemigroup.generator.domain)
    (hsum : ∀ (u : X) (hu : u ∈ D), S₃.toStronglyContinuousSemigroup.generator
      ⟨u, hcore.le_domain hu⟩ = S₁.toStronglyContinuousSemigroup.generator ⟨u, hD₁ hu⟩ +
        S₂.toStronglyContinuousSemigroup.generator ⟨u, hD₂ hu⟩) (t : ℝ≥0) (x : X) :
    Tendsto (fun n : ℕ ↦ (((S₁ (t / (n : ℝ≥0))).comp (S₂ (t / (n : ℝ≥0)))) ^ n) x)
      atTop (𝓝 (S₃ t x)) :=
  S₃.toStronglyContinuousSemigroup.tendsto_chernoffApprox S₃.hasGrowthBound
    (isChernoffPowerBounded_comp S₁ S₂) hcore
    (isChernoffConsistentOn_comp_of_sum_eq S₁.toStronglyContinuousSemigroup
      S₂.toStronglyContinuousSemigroup hD₁ hD₂ hcore.le_domain hsum) t x
end EulerAndLieTrotter

/-! ### 6. Domain-authentic nontrivial witnesses -/

section Witnesses
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Nontrivial X]

/-- Positive and negative witnesses for `IsChernoffPowerBounded` on any nontrivial real normed
space `X`: `h ↦ (1 + (h : ℝ)) • id` satisfies `IsChernoffPowerBounded V 1 1`, yet fails
`IsChernoffPowerBounded V 0 M` for every `M : ℝ`. -/
theorem exists_isChernoffPowerBounded_and_not_zero :
    ∃ V : ℝ≥0 → X →L[ℝ] X, V 0 = id ℝ X ∧
      IsChernoffPowerBounded V 1 1 ∧ ∀ M : ℝ, ¬ IsChernoffPowerBounded V 0 M := by
  let V : ℝ≥0 → X →L[ℝ] X := fun h ↦ (1 + (h : ℝ)) • id ℝ X
  have hpos : IsChernoffPowerBounded V 1 1 := IsChernoffPowerBounded.of_norm_le_exp (by simp [V])
    fun t ↦ by
      rw [one_mul, norm_smul, ContinuousLinearMap.norm_id, mul_one,
        Real.norm_of_nonneg (by positivity : 0 ≤ 1 + (t : ℝ)), add_comm]
      exact Real.add_one_le_exp (t : ℝ)
  refine ⟨V, by simp [V], hpos, fun M hM ↦ ?_⟩
  have hM_pos : 0 < M := zero_lt_one.trans_le hM.2.1
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hM_pos) (by norm_num : (2⁻¹ : ℝ) < 1)
  have hpow_norm : ‖V 1 ^ m‖ = (2 : ℝ) ^ m := by
    have h1 : V 1 = (2 : ℝ) • (1 : X →L[ℝ] X) := by
      dsimp only [V]; rw [NNReal.coe_one, ContinuousLinearMap.one_def]; norm_num
    rw [h1, smul_pow, one_pow, ContinuousLinearMap.one_def, norm_smul,
      ContinuousLinearMap.norm_id, mul_one, Real.norm_of_nonneg (by positivity)]
  have hbound := hM.2.2 1 m; rw [hpow_norm, mul_zero, zero_mul, Real.exp_zero, mul_one] at hbound
  rw [inv_pow] at hm; linarith [(inv_lt_inv₀ (pow_pos zero_lt_two m) hM_pos).mp hm]

/-- Positive and negative witnesses for `IsChernoffConsistentOn` on any nontrivial real normed
space `X`: `h ↦ (1 + (h : ℝ)) • id` is Chernoff consistent with `id` on `⊤`, yet is not Chernoff
consistent with `0` on `⊤`. -/
theorem exists_isChernoffConsistentOn_and_not_zero :
    ∃ V : ℝ≥0 → X →L[ℝ] X, IsChernoffConsistentOn V ((id ℝ X : X →ₗ[ℝ] X).toPMap ⊤) ⊤ ∧
      ¬ IsChernoffConsistentOn V ((0 : X →ₗ[ℝ] X).toPMap ⊤) ⊤ := by
  let V : ℝ≥0 → X →L[ℝ] X := fun h ↦ (1 + (h : ℝ)) • id ℝ X
  have hquot : ∀ u : X, ∀ᶠ h : ℝ in 𝓝[>] 0, h⁻¹ • (V h.toNNReal u - u) = u := fun u ↦ by
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h); dsimp only [V]
    rw [smul_apply, ContinuousLinearMap.id_apply, Real.coe_toNNReal h hh.le, add_smul, one_smul,
      add_sub_cancel_left, inv_smul_smul₀ hh.ne']
  refine ⟨V, ⟨by simp [V], le_rfl, fun x _ ↦
    tendsto_const_nhds.congr' ((hquot x).mono fun _ h ↦ h.symm)⟩, fun h0 ↦ ?_⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  exact hv (tendsto_nhds_unique (tendsto_const_nhds.congr' ((hquot v).mono fun _ h ↦ h.symm))
    (h0.2.2 ⟨v, Submodule.mem_top⟩ Submodule.mem_top))
end Witnesses

end TauCeti.Semigroups
end
end
