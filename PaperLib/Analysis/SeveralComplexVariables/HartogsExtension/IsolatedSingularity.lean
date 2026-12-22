module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic

import PaperLib.Analysis.SeveralComplexVariables.HartogsExtension.Kugelsatz
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Removable Isolated Singularities and Non-Isolation of Zeros

This module develops the isolated-point consequences of Hartogs's Kugelsatz in complex dimension
`2 ≤ n`: the canonical extension operator `Complex.extendAcrossSingleton`, automatic removability
of isolated singularities for Banach-valued holomorphic maps, non-isolation of zeros of scalar
holomorphic functions, and the contrasting dimension-one counterexamples on `Fin 1 → ℂ`.

## Main declarations

* `Complex.extendAcrossSingleton`, `Complex.extendAcrossSingleton_def`,
  `Complex.extendAcrossSingleton_apply_of_ne`, `Complex.extendAcrossSingleton_self`,
  `Complex.eqOn_extendAcrossSingleton_sdiff_singleton`: canonical singleton extension operator.
* `Complex.eqOn_of_differentiableOn_of_eqOn_sdiff_singleton`,
  `Complex.differentiableOn_extendAcrossSingleton`,
  `Complex.exists_differentiableOn_eqOn_sdiff_singleton`: uniqueness and removability of isolated
  point singularities (`2 ≤ n`).
* `Complex.exists_mem_nhds_inter_sdiff_singleton_eq_zero`,
  `Complex.not_exists_nhds_forall_ne_zero`: non-isolation of scalar zeros (`2 ≤ n`).
* `Complex.differentiableOn_apply_zero_inv_ball_sdiff_zero`,
  `Complex.not_exists_continuousAt_zero_eqOn_apply_zero_inv`,
  `Complex.fin_one_isolated_singularity_and_zero`: dimension-one contrast on `Fin 1 → ℂ`.
-/

public section

open Metric Set
open scoped Topology

namespace Complex

/-! ### Canonical extension operator across an isolated point -/

section ExtendAcrossSingletonDefs

variable {E : Type*} [TopologicalSpace E] [Nonempty E] {n : ℕ}

/-- Canonical extension operator across an isolated point `p ∈ Fin n → ℂ`: leaves `f` unchanged
away from `p` and assigns `Filter.limUnder (𝓝[≠] p) f` at `p`. -/
noncomputable def extendAcrossSingleton (p : Fin n → ℂ) (f : (Fin n → ℂ) → E) :
    (Fin n → ℂ) → E :=
  Function.update f p (Filter.limUnder (𝓝[≠] p) f)

/-- Definitional unfolding of `Complex.extendAcrossSingleton`. -/
theorem extendAcrossSingleton_def (p : Fin n → ℂ) (f : (Fin n → ℂ) → E) :
    extendAcrossSingleton p f = Function.update f p (Filter.limUnder (𝓝[≠] p) f) := by rfl

/-- Away from `p`, `extendAcrossSingleton p f` agrees with `f`. -/
@[simp, grind =]
theorem extendAcrossSingleton_apply_of_ne {p z : Fin n → ℂ} {f : (Fin n → ℂ) → E} (hz : z ≠ p) :
    extendAcrossSingleton p f z = f z := Function.update_of_ne hz _ _

/-- At `p`, `extendAcrossSingleton p f` evaluates to the punctured-neighborhood limit of `f`. -/
@[simp, grind =]
theorem extendAcrossSingleton_self (p : Fin n → ℂ) (f : (Fin n → ℂ) → E) :
    extendAcrossSingleton p f p = Filter.limUnder (𝓝[≠] p) f := Function.update_self p _ f

/-- `extendAcrossSingleton p f` agrees with `f` on `U \ {p}` for every subset `U`. -/
theorem eqOn_extendAcrossSingleton_sdiff_singleton (p : Fin n → ℂ) (U : Set (Fin n → ℂ))
    (f : (Fin n → ℂ) → E) : EqOn (extendAcrossSingleton p f) f (U \ {p}) :=
  fun _ hz ↦ extendAcrossSingleton_apply_of_ne hz.2

end ExtendAcrossSingletonDefs

/-! ### Removable isolated singularities, non-isolation of zeros, and dimension-one contrast -/

section IsolatedSingularitiesAndZeros

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}

private lemma punctured_nhds_pi_neBot (hn : 1 ≤ n) (p : Fin n → ℂ) : (𝓝[≠] p).NeBot := by
  have : Nontrivial (Fin n → ℂ) := by
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    infer_instance
  exact Module.punctured_nhds_neBot ℂ (Fin n → ℂ) p

/-- Uniqueness of holomorphic extensions across a singleton in dimension `1 ≤ n`. -/
theorem eqOn_of_differentiableOn_of_eqOn_sdiff_singleton
    {U : Set (Fin n → ℂ)} {p : Fin n → ℂ} {f F G : (Fin n → ℂ) → E}
    (hn : 1 ≤ n) (hUo : IsOpen U) (hp : p ∈ U)
    (hFd : DifferentiableOn ℂ F U) (hGd : DifferentiableOn ℂ G U)
    (hFf : EqOn F f (U \ {p})) (hGf : EqOn G f (U \ {p})) :
    EqOn G F U := fun z hzU ↦ by
  rcases eq_or_ne z p with rfl | hne
  · have hneBot : (𝓝[≠] z).NeBot := punctured_nhds_pi_neBot hn z
    have hFc : Filter.Tendsto F (𝓝[≠] z) (𝓝 (F z)) :=
      (hFd.continuousOn.continuousAt (hUo.mem_nhds hp)).tendsto.mono_left nhdsWithin_le_nhds
    have hGc : Filter.Tendsto G (𝓝[≠] z) (𝓝 (G z)) :=
      (hGd.continuousOn.continuousAt (hUo.mem_nhds hp)).tendsto.mono_left nhdsWithin_le_nhds
    have hev : G =ᶠ[𝓝[≠] z] F := by
      filter_upwards [nhdsWithin_le_nhds (hUo.mem_nhds hp), self_mem_nhdsWithin] with w hwU hwne
      exact (hGf ⟨hwU, hwne⟩).trans (hFf ⟨hwU, hwne⟩).symm
    exact tendsto_nhds_unique hGc (hFc.congr' hev.symm)
  · exact (hGf ⟨hzU, hne⟩).trans (hFf ⟨hzU, hne⟩).symm

section CompleteSpace

variable [CompleteSpace E]

/-- **Removability of isolated point singularities** (`2 ≤ n`, explicit operator form): if `U` is
open in `Fin n → ℂ`, `p ∈ U`, and `f : (Fin n → ℂ) → E` into a complex Banach space is complex
differentiable on `U \ {p}`, then `extendAcrossSingleton p f` is complex differentiable on `U`. -/
theorem differentiableOn_extendAcrossSingleton
    {U : Set (Fin n → ℂ)} {p : Fin n → ℂ} {f : (Fin n → ℂ) → E}
    (hn : 2 ≤ n) (hUo : IsOpen U) (hp : p ∈ U) (hf : DifferentiableOn ℂ f (U \ {p})) :
    DifferentiableOn ℂ (extendAcrossSingleton p f) U := by
  obtain ⟨R, hR_pos, hR_sub⟩ := Metric.mem_nhds_iff.mp (hUo.mem_nhds hp)
  have hΔU : (univ.pi fun j ↦ ball (p j) R) ⊆ U := ball_pi p hR_pos ▸ hR_sub
  have hconn := isConnected_pi_ball_diff_singleton (c := p) (by omega) fun _ ↦ hR_pos
  obtain ⟨F₀, hF₀d, hF₀f, -⟩ := exists_differentiableOn_eqOn_sdiff (r := fun _ ↦ 0)
    hn hUo (fun _ ↦ le_rfl) (fun _ ↦ hR_pos) hΔU isClosed_singleton
    (singleton_subset_iff.mpr (mem_univ_pi.mpr fun j ↦ mem_closedBall_self (x := p j) le_rfl))
    hconn hf
  have hneBot : (𝓝[≠] p).NeBot := punctured_nhds_pi_neBot (by omega) p
  have hF₀_lim : Filter.Tendsto f (𝓝[≠] p) (𝓝 (F₀ p)) := by
    refine ((hF₀d.continuousOn.continuousAt (hUo.mem_nhds hp)).tendsto.mono_left
      nhdsWithin_le_nhds).congr' ?_
    filter_upwards [nhdsWithin_le_nhds (hUo.mem_nhds hp), self_mem_nhdsWithin] with w hwU hwne
    exact hF₀f ⟨hwU, hwne⟩
  refine hF₀d.congr fun z hzU ↦ ?_
  rcases eq_or_ne z p with rfl | hne
  · rw [extendAcrossSingleton_self, hF₀_lim.limUnder_eq]
  · rw [extendAcrossSingleton_apply_of_ne hne, hF₀f ⟨hzU, hne⟩]

/-- **Removability of isolated point singularities** (`2 ≤ n`, existence and uniqueness): every
map `f : (Fin n → ℂ) → E` into a complex Banach space complex differentiable on `U \ {p}` extends
uniquely on `U` to a map complex differentiable on `U`. -/
theorem exists_differentiableOn_eqOn_sdiff_singleton
    {U : Set (Fin n → ℂ)} {p : Fin n → ℂ} {f : (Fin n → ℂ) → E}
    (hn : 2 ≤ n) (hUo : IsOpen U) (hp : p ∈ U) (hf : DifferentiableOn ℂ f (U \ {p})) :
    ∃ F : (Fin n → ℂ) → E, DifferentiableOn ℂ F U ∧ EqOn F f (U \ {p}) ∧
      ∀ G : (Fin n → ℂ) → E, DifferentiableOn ℂ G U → EqOn G f (U \ {p}) → EqOn G F U :=
  ⟨extendAcrossSingleton p f, differentiableOn_extendAcrossSingleton hn hUo hp hf,
    eqOn_extendAcrossSingleton_sdiff_singleton p U f, fun G hGd hGf ↦
      eqOn_of_differentiableOn_of_eqOn_sdiff_singleton (G := G) (by omega) hUo hp
        (differentiableOn_extendAcrossSingleton hn hUo hp hf) hGd
        (eqOn_extendAcrossSingleton_sdiff_singleton p U f) hGf⟩

end CompleteSpace

/-- **Non-isolation of zeros of holomorphic functions** (`2 ≤ n`): if `f : (Fin n → ℂ) → ℂ` is
complex differentiable on an open set `U` and vanishes at `p ∈ U`, then every neighborhood `W` of
`p` meets `U \ {p}` at another zero of `f`. -/
theorem exists_mem_nhds_inter_sdiff_singleton_eq_zero
    {U : Set (Fin n → ℂ)} {p : Fin n → ℂ} {f : (Fin n → ℂ) → ℂ}
    (hn : 2 ≤ n) (hUo : IsOpen U) (hp : p ∈ U) (hf : DifferentiableOn ℂ f U) (hfp : f p = 0)
    {W : Set (Fin n → ℂ)} (hW : W ∈ 𝓝 p) : ∃ z ∈ (W ∩ U) \ {p}, f z = 0 := by
  by_contra hnone; push Not at hnone
  set U₀ := interior (W ∩ U)
  have hp₀ : p ∈ U₀ := mem_interior_iff_mem_nhds.mpr (Filter.inter_mem hW (hUo.mem_nhds hp))
  have hgd : DifferentiableOn ℂ (fun z ↦ (f z)⁻¹) (U₀ \ {p}) :=
    (hf.mono (sdiff_subset.trans (interior_subset.trans inter_subset_right))).inv
      fun z hz ↦ hnone z ⟨interior_subset hz.1, hz.2⟩
  let G := extendAcrossSingleton p (fun z ↦ (f z)⁻¹)
  have hGd := differentiableOn_extendAcrossSingleton hn isOpen_interior hp₀ hgd
  have hneBot : (𝓝[≠] p).NeBot := punctured_nhds_pi_neBot (by omega) p
  have hprod_cont : ContinuousAt (fun z ↦ f z * G z) p :=
    (hf.continuousOn.continuousAt (hUo.mem_nhds hp)).mul
      (hGd.continuousOn.continuousAt (isOpen_interior.mem_nhds hp₀))
  have hlim_zero : Filter.Tendsto (fun z ↦ f z * G z) (𝓝[≠] p) (𝓝 0) := by
    simpa only [hfp, zero_mul] using hprod_cont.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_one : Filter.Tendsto (fun z ↦ f z * G z) (𝓝[≠] p) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (isOpen_interior.mem_nhds hp₀), self_mem_nhdsWithin]
      with z hzU₀ hzne
    simp only [G, extendAcrossSingleton_apply_of_ne hzne,
      mul_inv_cancel₀ (hnone z ⟨interior_subset hzU₀, hzne⟩)]
  exact zero_ne_one (tendsto_nhds_unique hlim_zero hlim_one)

/-- Negated-isolation form of non-isolation of zeros in dimension `2 ≤ n`: if `f : (Fin n → ℂ) → ℂ`
is complex differentiable on an open set `U` and `f p = 0` at `p ∈ U`, then there is no
neighborhood `W` of `p` on which `f` is nonvanishing throughout `(W ∩ U) \ {p}`. -/
theorem not_exists_nhds_forall_ne_zero
    {U : Set (Fin n → ℂ)} {p : Fin n → ℂ} {f : (Fin n → ℂ) → ℂ}
    (hn : 2 ≤ n) (hUo : IsOpen U) (hp : p ∈ U) (hf : DifferentiableOn ℂ f U) (hfp : f p = 0) :
    ¬ ∃ W ∈ 𝓝 p, ∀ z ∈ (W ∩ U) \ {p}, f z ≠ 0 := fun ⟨_, hW, hne⟩ ↦ by
  obtain ⟨z, hz, hfz⟩ := exists_mem_nhds_inter_sdiff_singleton_eq_zero hn hUo hp hf hfp hW
  exact hne z hz hfz

/-- On `Fin 1 → ℂ`, `z ↦ (z 0)⁻¹` is complex differentiable on `ball 0 1 \ {0}`. -/
theorem differentiableOn_apply_zero_inv_ball_sdiff_zero :
    DifferentiableOn ℂ (fun z : Fin 1 → ℂ ↦ (z 0)⁻¹) (ball 0 1 \ {0}) :=
  (differentiable_apply 0).differentiableOn.inv fun z hz h0 ↦ by
    have hz_eq : z = 0 := funext fun j ↦ Subsingleton.elim j 0 ▸ h0
    exact hz.2 hz_eq

/-- On `Fin 1 → ℂ`, `z ↦ (z 0)⁻¹` on `ball 0 1 \ {0}` admits no extension continuous at `0`. -/
theorem not_exists_continuousAt_zero_eqOn_apply_zero_inv :
    ¬ ∃ F : (Fin 1 → ℂ) → ℂ,
      ContinuousAt F 0 ∧ EqOn F (fun z ↦ (z 0)⁻¹) (ball 0 1 \ {0}) := by
  rintro ⟨F, hFc, hFeq⟩
  let φ : ℝ → (Fin 1 → ℂ) := fun t _ ↦ (t : ℂ)
  have hφ_cont : ContinuousAt φ 0 :=
    (continuous_pi fun _ ↦ Complex.continuous_ofReal).continuousAt
  have hφ0 : φ 0 = 0 := by ext; simp [φ]
  have hg_cont : ContinuousAt (fun t : ℝ ↦ (t : ℂ) * F (φ t)) 0 :=
    Complex.continuous_ofReal.continuousAt.mul (hFc.comp_of_eq hφ_cont hφ0)
  have hlim0 : Filter.Tendsto (fun t : ℝ ↦ (t : ℂ) * F (φ t)) (𝓝[>] 0) (𝓝 0) := by
    simpa using hg_cont.tendsto.mono_left nhdsWithin_le_nhds
  have hlim1 : Filter.Tendsto (fun t : ℝ ↦ (t : ℂ) * F (φ t)) (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
    have hmem : φ t ∈ ball (0 : Fin 1 → ℂ) 1 \ {0} := by
      refine ⟨?_, fun h0 ↦ ht0.ne' (Complex.ofReal_eq_zero.mp (congr_fun h0 0))⟩
      rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one]
      intro j; simpa [φ, Real.norm_eq_abs, abs_of_pos ht0] using ht1
    have htℂ : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
    simp only [hFeq hmem, φ, mul_inv_cancel₀ htℂ]
  exact zero_ne_one (tendsto_nhds_unique hlim0 hlim1)

/-- **Dimension-one contrast** (`n = 1`): on `Fin 1 → ℂ`, `z ↦ (z 0)⁻¹` is complex differentiable
on `ball 0 1 \ {0}` with no extension continuous at `0`, while `z ↦ z 0` is complex differentiable
everywhere on `Fin 1 → ℂ` with isolated zero set `{0}`. -/
theorem fin_one_isolated_singularity_and_zero :
    DifferentiableOn ℂ (fun z : Fin 1 → ℂ ↦ (z 0)⁻¹) (ball 0 1 \ {0}) ∧
      (¬ ∃ F : (Fin 1 → ℂ) → ℂ,
        ContinuousAt F 0 ∧ EqOn F (fun z ↦ (z 0)⁻¹) (ball 0 1 \ {0})) ∧
      Differentiable ℂ (fun z : Fin 1 → ℂ ↦ z 0) ∧
      {z : Fin 1 → ℂ | z 0 = 0} = {0} := by
  refine ⟨differentiableOn_apply_zero_inv_ball_sdiff_zero,
    not_exists_continuousAt_zero_eqOn_apply_zero_inv, differentiable_apply 0, ?_⟩
  ext z
  simp only [Set.mem_ofPred_eq, mem_singleton_iff, funext_iff, Pi.zero_apply]
  exact ⟨fun h j ↦ Subsingleton.elim j 0 ▸ h, fun h ↦ h 0⟩

end IsolatedSingularitiesAndZeros

end Complex
