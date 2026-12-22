module

public import PaperLib.Probability.StochasticProcess.ContinuousGaussianMoments
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import PaperLib.Probability.FunctionalLimit.PathConvergence
import PaperLib.Probability.Martingale.BanachLevyUpward
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Process.Filtration
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# Itô–Nisio Almost-Sure Uniform Convergence for Independent Continuous-Process Series

This module establishes the Itô–Nisio almost-sure uniform convergence theorem for series of
independent centered random variables with continuous sample paths on a compact pseudometrizable
space, proved via the Banach-valued almost-sure Lévy upward martingale convergence theorem on
`C(T, ℝ)`, together with specializations to continuous-path Gaussian processes and `ℕ+`-indexed
Karhunen–Loève expansions.

## Main declarations

* `ProbabilityTheory.ae_tendstoUniformly_of_indepFun_continuousMap`: Itô–Nisio almost-sure uniform
  convergence on `C(T, ℝ)` for any Bochner-integrable continuous process `X : Ω → C(T, ℝ)` whose
  one-dimensional marginals `X(·)(t)` are `L¹(P)`-approximated by partial sums
  `∑_{j < N} Z_j(ω) ψ_j(t)` of independent centered measurable real random variables `Z_j` with
  continuous modes `ψ_j ∈ C(T, ℝ)`.
* `ProbabilityTheory.ae_tendstoUniformly_of_indepFun_isGaussianProcess`: specialization to a
  continuous-path Gaussian process `X : Ω → C(T, ℝ)` with `L²(P)`-convergent partial sums,
  using Fernique integrability (`IsGaussianProcess.integrable_continuousMap`) to obtain
  `Integrable X P` automatically.
* `ProbabilityTheory.ae_tendstoUniformly_pnat_of_indepFun_isGaussianProcess`: `ℕ+`-indexed
  counterpart tailored to Karhunen–Loève expansions `∑_{k < N} Z_{k + 1}(ω) ψ_{k + 1}(t)`.

## References

* K. Itô and M. Nisio, *On the convergence of sums of independent Banach space valued random
  variables*, Osaka J. Math. 5 (1968), 35–48.
* G. Pisier, *Martingales in Banach Spaces*, Cambridge University Press, 2016, Section 1.4.
* Uwe Hassler, Mehdi Hosseinkouchack, *New Proofs of the Basel Problem using Stochastic
  Processes*, arXiv:2103.13249 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory TopologicalSpace
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace ProbabilityTheory

section Helpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

private lemma stronglyMeasurable_partialSum_natural
    {Z : ℕ → Ω → ℝ} (hZ_meas : ∀ j, Measurable (Z j)) (c : ℕ → ℝ) (n : ℕ) :
    StronglyMeasurable[Filtration.natural Z (fun j ↦ (hZ_meas j).stronglyMeasurable) n]
      (fun ω ↦ ∑ j ∈ Finset.range (n + 1), Z j ω * c j) := by
  let ℱ := Filtration.natural Z (fun j ↦ (hZ_meas j).stronglyMeasurable)
  have hterm : ∀ j ∈ Finset.range (n + 1),
      StronglyMeasurable[ℱ n] (fun ω ↦ Z j ω * c j) := fun j hj ↦ by
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hle : MeasurableSpace.comap (Z j) inferInstance ≤ ℱ n :=
      le_iSup₂_of_le j hjn le_rfl
    exact (((measurable_iff_comap_le.mpr le_rfl).stronglyMeasurable).mono hle).mul_const (c j)
  suffices h : ∀ s : Finset ℕ, (∀ j ∈ s, StronglyMeasurable[ℱ n] (fun ω ↦ Z j ω * c j)) →
      StronglyMeasurable[ℱ n] (fun ω ↦ ∑ j ∈ s, Z j ω * c j) from h _ hterm
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _
    have hzero : (fun _ : Ω ↦ ∑ j ∈ (∅ : Finset ℕ), Z j ‹_› * c j) = 0 := by ext ω; simp
    rw [hzero]
    exact stronglyMeasurable_zero
  | insert a s ha ih =>
    intro hs
    have hfun : (fun ω ↦ ∑ j ∈ insert a s, Z j ω * c j) =
        (fun ω ↦ Z a ω * c a) + (fun ω ↦ ∑ j ∈ s, Z j ω * c j) := by
      ext ω
      simp [Finset.sum_insert ha]
    rw [hfun]
    exact (hs a (Finset.mem_insert_self a s)).add
      (ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj))

private lemma integrable_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = f a + fun ω ↦ ∑ i ∈ s, f i ω := by
      ext ω
      simp [Finset.sum_insert ha]
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_partialSum
    {Z : ℕ → Ω → ℝ} (hZ_int : ∀ j, Integrable (Z j) P) (c : ℕ → ℝ) (N : ℕ) :
    Integrable (fun ω ↦ ∑ j ∈ Finset.range N, Z j ω * c j) P :=
  integrable_finset_sum_real _ fun j _ ↦ (hZ_int j).mul_const (c j)

private lemma condExp_finset_sum_real {ι : Type*}
    {m : MeasurableSpace Ω} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) P) :
    P[(fun ω ↦ ∑ i ∈ s, f i ω) | m] =ᵐ[P] fun ω ↦ ∑ i ∈ s, P[f i | m] ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hzero : (fun _ : Ω ↦ ∑ i ∈ (∅ : Finset ι), f i ‹_›) = (0 : Ω → ℝ) := by
      ext ω; simp
    rw [hzero, condExp_zero]
    exact ae_of_all _ fun ω ↦ by simp
  | insert a s ha ih =>
    have hfun : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = f a + fun ω ↦ ∑ i ∈ s, f i ω := by
      ext ω
      simp [Finset.sum_insert ha]
    have hfa : Integrable (f a) P := hf a (Finset.mem_insert_self a s)
    have hfs : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P :=
      integrable_finset_sum_real s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [hfun]
    filter_upwards [condExp_add hfa hfs m,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)] with ω hadd hsum
    simp only [Pi.add_apply, Finset.sum_insert ha] at hadd ⊢
    rw [hadd, hsum]

private lemma condExp_partialSum_natural_eq [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℝ} (hZ_meas : ∀ j, Measurable (Z j))
    (hZ_indep : iIndepFun Z P) (hZ_int : ∀ j, Integrable (Z j) P)
    (hZ_zero : ∀ j, ∫ ω, Z j ω ∂P = 0)
    (c : ℕ → ℝ) (n N : ℕ) (hN : n + 1 ≤ N) :
    P[(fun ω ↦ ∑ j ∈ Finset.range N, Z j ω * c j) |
      Filtration.natural Z (fun j ↦ (hZ_meas j).stronglyMeasurable) n] =ᵐ[P]
      fun ω ↦ ∑ j ∈ Finset.range (n + 1), Z j ω * c j := by
  let ℱ := Filtration.natural Z (fun j ↦ (hZ_meas j).stronglyMeasurable)
  let H : Ω → ℝ := fun ω ↦ ∑ j ∈ Finset.range (n + 1), Z j ω * c j
  let R : Ω → ℝ := fun ω ↦ ∑ j ∈ Finset.Ico (n + 1) N, Z j ω * c j
  have hsplit : (fun ω ↦ ∑ j ∈ Finset.range N, Z j ω * c j) = H + R := by
    ext ω
    exact (Finset.sum_range_add_sum_Ico (fun j ↦ Z j ω * c j) hN).symm
  have hH_meas : StronglyMeasurable[ℱ n] H :=
    stronglyMeasurable_partialSum_natural hZ_meas c n
  have hH_int : Integrable H P := integrable_partialSum hZ_int c (n + 1)
  have hR_int : Integrable R P :=
    integrable_finset_sum_real _ fun j _ ↦ (hZ_int j).mul_const (c j)
  have hH_ce : P[H | ℱ n] = H := condExp_of_stronglyMeasurable (ℱ.le n) hH_meas hH_int
  have hterm_ce : ∀ j ∈ Finset.Ico (n + 1) N,
      P[(fun ω ↦ Z j ω * c j) | ℱ n] =ᵐ[P] 0 := by
    intro j hj
    have hgt : n < j := Nat.lt_of_succ_le (Finset.mem_Ico.mp hj).1
    have hdisj : Disjoint ({j} : Set ℕ) {k : ℕ | k ≤ n} := by
      rw [Set.disjoint_singleton_left]
      exact Nat.not_le.mpr hgt
    have hindep_sup : Indep (⨆ i ∈ ({j} : Set ℕ), MeasurableSpace.comap (Z i) inferInstance)
        (⨆ k ∈ {k : ℕ | k ≤ n}, MeasurableSpace.comap (Z k) inferInstance) P :=
      indep_iSup_of_disjoint (fun i ↦ (hZ_meas i).comap_le) hZ_indep hdisj
    have hindep : Indep (MeasurableSpace.comap (Z j) inferInstance) (ℱ n) P := by
      dsimp only [ℱ, Filtration.natural]
      simpa only [iSup_singleton, Set.mem_ofPred_eq] using hindep_sup
    have hterm_meas : StronglyMeasurable[MeasurableSpace.comap (Z j) inferInstance]
        (fun ω ↦ Z j ω * c j) :=
      ((measurable_iff_comap_le.mpr le_rfl).stronglyMeasurable).mul_const (c j)
    have hce := condExp_indep_eq (hZ_meas j).comap_le (ℱ.le n) hterm_meas hindep
    filter_upwards [hce] with ω hω
    rw [hω, integral_mul_const, hZ_zero j, zero_mul, Pi.zero_apply]
  have hR_ce : P[R | ℱ n] =ᵐ[P] 0 := by
    have hsum := condExp_finset_sum_real (P := P) (m := ℱ n) (Finset.Ico (n + 1) N)
      fun j _ ↦ (hZ_int j).mul_const (c j)
    have hall : ∀ᵐ ω ∂P, ∀ j ∈ Finset.Ico (n + 1) N,
        P[(fun ω' ↦ Z j ω' * c j) | ℱ n] ω = 0 :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr hterm_ce
    filter_upwards [hsum, hall] with ω hω_sum hω_term
    change P[R | ℱ n] ω = 0
    rw [hω_sum]
    exact Finset.sum_eq_zero fun j hj ↦ hω_term j hj
  rw [hsplit]
  filter_upwards [condExp_add hH_int hR_int (ℱ n), hR_ce] with ω hadd hR0
  rw [hadd, Pi.add_apply, hH_ce, hR0, Pi.zero_apply, add_zero]

private lemma condExp_eval_natural_eq_partialSum [IsProbabilityMeasure P]
    {f : Ω → ℝ} (hf : Integrable f P)
    {Z : ℕ → Ω → ℝ} (hZ_meas : ∀ j, Measurable (Z j))
    (hZ_indep : iIndepFun Z P) (hZ_int : ∀ j, Integrable (Z j) P)
    (hZ_zero : ∀ j, ∫ ω, Z j ω ∂P = 0)
    (c : ℕ → ℝ)
    (h_conv : Tendsto (fun N : ℕ ↦
      eLpNorm (fun ω ↦ f ω - ∑ j ∈ Finset.range N, Z j ω * c j) 1 P) atTop (𝓝 0))
    (n : ℕ) :
    P[f | Filtration.natural Z (fun j ↦ (hZ_meas j).stronglyMeasurable) n] =ᵐ[P]
      fun ω ↦ ∑ j ∈ Finset.range (n + 1), Z j ω * c j := by
  let ℱ := Filtration.natural Z (fun j ↦ (hZ_meas j).stronglyMeasurable)
  let H : Ω → ℝ := fun ω ↦ ∑ j ∈ Finset.range (n + 1), Z j ω * c j
  let S : ℕ → Ω → ℝ := fun N ω ↦ ∑ j ∈ Finset.range N, Z j ω * c j
  have hH_int : Integrable H P := integrable_partialSum hZ_int c (n + 1)
  have hnorm_zero : eLpNorm (P[f | ℱ n] - H) 1 P = 0 := by
    refine le_antisymm ?_ bot_le
    refine le_of_tendsto_of_tendsto tendsto_const_nhds h_conv ?_
    refine Filter.eventually_atTop.mpr ⟨n + 1, fun N hN ↦ ?_⟩
    have hS_int : Integrable (S N) P := integrable_partialSum hZ_int c N
    have hae_eq : P[f | ℱ n] - H =ᵐ[P] P[f - S N | ℱ n] := by
      filter_upwards [condExp_sub hf hS_int (ℱ n),
        condExp_partialSum_natural_eq hZ_meas hZ_indep hZ_int hZ_zero c n N hN] with ω hsub hSN
      simp only [Pi.sub_apply] at hsub ⊢
      rw [hsub, hSN]
    calc eLpNorm (P[f | ℱ n] - H) 1 P
        = eLpNorm (P[f - S N | ℱ n]) 1 P := eLpNorm_congr_ae hae_eq
      _ ≤ eLpNorm (f - S N) 1 P := eLpNorm_condExp_le_eLpNorm (f - S N) le_rfl
  have hsub_ae : P[f | ℱ n] - H =ᵐ[P] 0 :=
    (eLpNorm_eq_zero_iff one_ne_zero).mp hnorm_zero
  filter_upwards [hsub_ae] with ω hω
  exact sub_eq_zero.mp hω

private lemma condExp_eval_iSup_natural_eq_self [IsProbabilityMeasure P]
    {f : Ω → ℝ} (hf : Integrable f P)
    {Z : ℕ → Ω → ℝ} (hZ_meas : ∀ j, Measurable (Z j))
    (c : ℕ → ℝ)
    (h_conv : Tendsto (fun N : ℕ ↦
      eLpNorm (fun ω ↦ f ω - ∑ j ∈ Finset.range N, Z j ω * c j) 1 P) atTop (𝓝 0)) :
    P[f | ⨆ k, Filtration.natural Z (fun j ↦ (hZ_meas j).stronglyMeasurable) k] =ᵐ[P] f := by
  let ℱ := Filtration.natural Z (fun j ↦ (hZ_meas j).stronglyMeasurable)
  let ℱinf := ⨆ k, ℱ k
  let S : ℕ → Ω → ℝ := fun N ω ↦ ∑ j ∈ Finset.range N, Z j ω * c j
  have hS_conv : Tendsto (fun N : ℕ ↦ eLpNorm (S N - f) 1 P) atTop (𝓝 0) := by
    refine h_conv.congr fun N ↦ ?_
    have hneg : S N - f = -(f - S N) := (neg_sub f (S N)).symm
    rw [hneg, eLpNorm_neg]
    rfl
  have hmeas_conv : TendstoInMeasure P S atTop f :=
    tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hS_conv
  obtain ⟨φ, _, hφ_ae⟩ := hmeas_conv.exists_seq_tendsto_ae
  let g : Ω → ℝ := fun ω ↦ liminf (fun m ↦ S (φ m) ω) atTop
  have hS_meas_inf : ∀ m : ℕ, Measurable[ℱinf] (S (φ m)) := by
    intro m
    have hm : StronglyMeasurable[ℱ (φ m)] (S (φ m)) := by
      cases hφm : φ m with
      | zero =>
        have hzero : S 0 = 0 := by ext ω; simp [S]
        rw [hzero]
        exact stronglyMeasurable_zero
      | succ k =>
        exact (stronglyMeasurable_partialSum_natural hZ_meas c k).mono (ℱ.mono (Nat.le_succ k))
    exact hm.measurable.mono (le_iSup ℱ (φ m)) le_rfl
  have hg_meas : StronglyMeasurable[ℱinf] g :=
    (Measurable.liminf hS_meas_inf).stronglyMeasurable
  have hgf : g =ᵐ[P] f := by
    filter_upwards [hφ_ae] with ω hω
    exact hω.liminf_eq
  have hg_int : Integrable g P := hf.congr hgf.symm
  have hle : ℱinf ≤ mΩ := iSup_le fun k ↦ ℱ.le k
  filter_upwards [condExp_congr_ae (μ := P) (m := ℱinf) hgf.symm, hgf] with ω hce hω
  rw [hce, condExp_of_stronglyMeasurable hle hg_meas hg_int, hω]

end Helpers

section MainTheorems

/-- **Itô–Nisio almost-sure uniform convergence theorem** for independent centered series in
`C(T, ℝ)`: if `X : Ω → C(T, ℝ)` is Bochner integrable, `(Z_j)_{j ∈ ℕ}` are independent
measurable mean-zero real random variables, and `(ψ_j)_{j ∈ ℕ}` are continuous functions in
`C(T, ℝ)` whose partial sums `∑_{j < N} Z_j(ω) ψ_j(t)` converge to `X(ω)(t)` in `L¹(P)` for
every `t ∈ T`, then `∑_{j < N} Z_j(ω) ψ_j` converges uniformly on `T` to `X(ω)` for `P`-almost
every `ω ∈ Ω`. -/
theorem ae_tendstoUniformly_of_indepFun_continuousMap
    {Ω T : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    [TopologicalSpace T] [CompactSpace T] [PseudoMetrizableSpace T]
    {X : Ω → C(T, ℝ)} (hX_int : Integrable X P)
    {Z : ℕ → Ω → ℝ} (hZ_meas : ∀ j, Measurable (Z j))
    (hZ_indep : iIndepFun Z P) (hZ_int : ∀ j, Integrable (Z j) P)
    (hZ_zero : ∀ j, ∫ ω, Z j ω ∂P = 0)
    (ψ : ℕ → C(T, ℝ))
    (h_conv : ∀ t : T, Tendsto (fun N : ℕ ↦
      eLpNorm (fun ω ↦ X ω t - ∑ j ∈ Finset.range N, Z j ω * ψ j t) 1 P) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, TendstoUniformly
      (fun (N : ℕ) (t : T) ↦ ∑ j ∈ Finset.range N, Z j ω * ψ j t) (X ω) atTop := by
  let ℱ := Filtration.natural Z (fun j ↦ (hZ_meas j).stronglyMeasurable)
  let ℱinf := ⨆ k, ℱ k
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense T
  have : Countable D := hD_count.to_subtype
  have hce_n : ∀ᵐ ω ∂P, ∀ (n : ℕ) (t : D),
      P[X | ℱ n] ω t.val = (∑ j ∈ Finset.range (n + 1), Z j ω • ψ j) t.val := by
    refine ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun t ↦ ?_
    have hcomm := (ContinuousMap.evalCLM ℝ t.val).comp_condExp_comm (m := ℱ n) hX_int
    have heval := condExp_eval_natural_eq_partialSum
      ((ContinuousMap.evalCLM ℝ t.val).integrable_comp hX_int)
      hZ_meas hZ_indep hZ_int hZ_zero (fun j ↦ ψ j t.val) (h_conv t.val) n
    filter_upwards [hcomm, heval] with ω hω_comm hω_eval
    have h1 : (P[X | ℱ n] ω) t.val = P[⇑(ContinuousMap.evalCLM ℝ t.val) ∘ X | ℱ n] ω := hω_comm
    have h2 : P[⇑(ContinuousMap.evalCLM ℝ t.val) ∘ X | ℱ n] ω =
        ∑ j ∈ Finset.range (n + 1), Z j ω * ψ j t.val := hω_eval
    rw [h1, h2]
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul]
  have hce_sup : ∀ᵐ ω ∂P, ∀ t : D, P[X | ℱinf] ω t.val = X ω t.val := by
    refine ae_all_iff.mpr fun t ↦ ?_
    have hcomm := (ContinuousMap.evalCLM ℝ t.val).comp_condExp_comm (m := ℱinf) hX_int
    have heval := condExp_eval_iSup_natural_eq_self
      ((ContinuousMap.evalCLM ℝ t.val).integrable_comp hX_int)
      hZ_meas (fun j ↦ ψ j t.val) (h_conv t.val)
    filter_upwards [hcomm, heval] with ω hω_comm hω_eval
    have h1 : (P[X | ℱinf] ω) t.val = P[⇑(ContinuousMap.evalCLM ℝ t.val) ∘ X | ℱinf] ω := hω_comm
    exact h1.trans hω_eval
  filter_upwards [MeasureTheory.tendsto_ae_condExp_banach (μ := P) (ℱ := ℱ) X, hce_n, hce_sup]
    with ω hbanach hω_n hω_sup
  have hlim_eq : P[X | ℱinf] ω = X ω := by
    ext t
    have hcl : IsClosed {s : T | (P[X | ℱinf] ω) s = (X ω) s} :=
      isClosed_eq (P[X | ℱinf] ω).continuous (X ω).continuous
    have hsub : D ⊆ {s : T | (P[X | ℱinf] ω) s = (X ω) s} := fun s hs ↦ hω_sup ⟨s, hs⟩
    exact (hcl.closure_subset_iff.mpr hsub) (hD_dense t)
  have hseq_eq : ∀ n : ℕ, P[X | ℱ n] ω = ∑ j ∈ Finset.range (n + 1), Z j ω • ψ j := by
    intro n
    ext t
    have hcl : IsClosed {s : T | (P[X | ℱ n] ω) s = (∑ j ∈ Finset.range (n + 1), Z j ω • ψ j) s} :=
      isClosed_eq (P[X | ℱ n] ω).continuous
        (∑ j ∈ Finset.range (n + 1), Z j ω • ψ j).continuous
    have hsub : D ⊆ {s : T | (P[X | ℱ n] ω) s = (∑ j ∈ Finset.range (n + 1), Z j ω • ψ j) s} :=
      fun s hs ↦ hω_n n ⟨s, hs⟩
    exact (hcl.closure_subset_iff.mpr hsub) (hD_dense t)
  have htend_succ : Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range (n + 1), Z j ω • ψ j)
      atTop (𝓝 (X ω)) := by
    rw [← hlim_eq]
    exact hbanach.congr hseq_eq
  have htend_C : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, Z j ω • ψ j) atTop (𝓝 (X ω)) :=
    (tendsto_add_atTop_iff_nat 1).mp htend_succ
  convert ContinuousMap.tendsto_iff_tendstoUniformly.mp htend_C using 2
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul]

/-- **Itô–Nisio almost-sure uniform convergence theorem for continuous-path Gaussian processes**:
for a continuous-path real-valued Gaussian process `X : Ω → C(T, ℝ)` on a compact pseudometrizable
space `T`, if `(Z_j)_{j ∈ ℕ}` are independent measurable mean-zero real random variables and
`(ψ_j)_{j ∈ ℕ}` are continuous functions in `C(T, ℝ)` whose partial sums `∑_{j < N} Z_j(ω) ψ_j(t)`
converge to `X(ω)(t)` in `L²(P)` for every `t ∈ T`, then `∑_{j < N} Z_j(ω) ψ_j` converges
uniformly on `T` to `X(ω)` for `P`-almost every `ω ∈ Ω`. -/
theorem ae_tendstoUniformly_of_indepFun_isGaussianProcess
    {Ω T : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    [TopologicalSpace T] [CompactSpace T] [PseudoMetrizableSpace T]
    {X : Ω → C(T, ℝ)} (hX : IsGaussianProcess (fun t ω ↦ X ω t) P)
    {Z : ℕ → Ω → ℝ} (hZ_meas : ∀ j, Measurable (Z j))
    (hZ_indep : iIndepFun Z P) (hZ_int : ∀ j, Integrable (Z j) P)
    (hZ_zero : ∀ j, ∫ ω, Z j ω ∂P = 0)
    (ψ : ℕ → C(T, ℝ))
    (h_conv : ∀ t : T, Tendsto (fun N : ℕ ↦
      eLpNorm (fun ω ↦ X ω t - ∑ j ∈ Finset.range N, Z j ω * ψ j t) 2 P) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, TendstoUniformly
      (fun (N : ℕ) (t : T) ↦ ∑ j ∈ Finset.range N, Z j ω * ψ j t) (X ω) atTop := by
  refine ae_tendstoUniformly_of_indepFun_continuousMap hX.integrable_continuousMap
    hZ_meas hZ_indep hZ_int hZ_zero ψ fun t ↦ ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h_conv t)
    (fun _ ↦ bot_le) (fun _ ↦ ?_)
  exact eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)

/-- **`ℕ+`-indexed Itô–Nisio / Karhunen–Loève almost-sure uniform convergence theorem**: for a
continuous-path Gaussian process `X : Ω → C(T, ℝ)` on a compact pseudometrizable space `T`, if
`(Z_j)_{j ∈ ℕ+}` are independent measurable mean-zero real random variables and `(ψ_j)_{j ∈ ℕ+}`
are continuous functions in `C(T, ℝ)` whose `N`-term partial sums
`∑_{k < N} Z_{k + 1}(ω) ψ_{k + 1}(t)` converge to `X(ω)(t)` in `L²(P)` for every `t ∈ T`, then
they converge uniformly on `T` to `X(ω)` for `P`-almost every `ω ∈ Ω`. -/
theorem ae_tendstoUniformly_pnat_of_indepFun_isGaussianProcess
    {Ω T : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    [TopologicalSpace T] [CompactSpace T] [PseudoMetrizableSpace T]
    {X : Ω → C(T, ℝ)} (hX : IsGaussianProcess (fun t ω ↦ X ω t) P)
    {Z : ℕ+ → Ω → ℝ} (hZ_meas : ∀ j, Measurable (Z j))
    (hZ_indep : iIndepFun Z P) (hZ_int : ∀ j, Integrable (Z j) P)
    (hZ_zero : ∀ j, ∫ ω, Z j ω ∂P = 0)
    (ψ : ℕ+ → C(T, ℝ))
    (h_conv : ∀ t : T, Tendsto (fun N : ℕ ↦
      eLpNorm (fun ω ↦ X ω t -
        ∑ k ∈ Finset.range N, Z ⟨k + 1, Nat.succ_pos k⟩ ω * ψ ⟨k + 1, Nat.succ_pos k⟩ t) 2 P)
      atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, TendstoUniformly
      (fun (N : ℕ) (t : T) ↦
        ∑ k ∈ Finset.range N, Z ⟨k + 1, Nat.succ_pos k⟩ ω * ψ ⟨k + 1, Nat.succ_pos k⟩ t)
      (X ω) atTop := by
  let succPNat : ℕ ↪ ℕ+ := ⟨fun k ↦ ⟨k + 1, Nat.succ_pos k⟩, fun a b hab ↦
    Nat.add_right_cancel (congrArg PNat.val hab)⟩
  exact ae_tendstoUniformly_of_indepFun_isGaussianProcess hX
    (fun k ↦ hZ_meas (succPNat k)) (hZ_indep.precomp succPNat.injective)
    (fun k ↦ hZ_int (succPNat k)) (fun k ↦ hZ_zero (succPNat k))
    (fun k ↦ ψ (succPNat k)) h_conv

end MainTheorems

end ProbabilityTheory
