module

public import PaperLib.Dynamics.NonautonomousDichotomy.SackerSell

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Carathéodory Smooth Nonlinearities and Smooth Equivalence of Nonautonomous Flows

This module develops $C^k$-Carathéodory nonlinearities (`IsCaratheodoryContDiff`), growth-scaled
Carathéodory classes $\mathcal{O}_\mu^k$ (`MemCaratheodoryClass`) and $\mathcal{O}^k$
(`MemExpCaratheodoryClass`), global nonlinear whole-line evolution families
(`IsNonlinearWholeLineEvol`), mild Carathéodory flows (`IsMildCaratheodoryFlow`), local
$C^\ell$-equivalence (`AreLocallyContDiffEquivFlows`, `AreLocallyContDiffEquiv`) and its endpoint
and strong-linear variants (`AreEndpointLocallyContDiffEquivFlows`,
`AreEndpointLocallyContDiffEquiv`, `AreStrongLinearLocallyContDiffEquiv`), time-rescaling
invariances along whole-line growth rates, and `[Nontrivial]` witnesses.

## Main declarations

- `Dynamics.IsCaratheodoryContDiff`, `Dynamics.MemCaratheodoryClass`,
  `Dynamics.MemExpCaratheodoryClass`, `Dynamics.rescaledNonlinearity`: $C^k$-Carathéodory
  nonlinearities, classes $\mathcal{O}_\mu^k$ and $\mathcal{O}^k$, measurability of iterated
  Fréchet derivatives, derivative-bound criterion, and time-rescaling theorems.
- `Dynamics.IsNonlinearWholeLineEvol`, `Dynamics.rescaledNonlinearEvol`,
  `Dynamics.IsMildCaratheodoryFlow`, `Dynamics.IsMildCaratheodoryFlow.rescaled`: global continuous
  nonlinear evolution families, mild Carathéodory flows, and $C^1$ time-rescaling invariance.
- `Dynamics.AreLocallyContDiffEquivFlows`, `Dynamics.AreLocallyContDiffEquiv`: local
  $C^\ell$-equivalence (S1)–(S5) with intermediate-trajectory tube intertwining on `uIcc s t`,
  monotonicity, reflexivity, symmetry, transitivity, and time-rescaling invariance.
- `Dynamics.AreEndpointLocallyContDiffEquivFlows`, `Dynamics.AreEndpointLocallyContDiffEquiv`,
  `Dynamics.AreStrongLinearLocallyContDiffEquiv`: endpoint-intertwining and strong-linear-endpoint
  variants of local $C^\ell$-equivalence, implication bridges, and time-rescaling invariance.

## References

* Davor Dragicevic, Cesar M. Silva, *Nonuniform dichotomies via time rescaling*,
  arXiv:2610.18329 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ContDiff NNReal Pointwise Topology

namespace Dynamics

/-! ### 1. Carathéodory $C^k$ nonlinearities and rescaling of $\mathcal{O}_\mu^k$ -/

section CaratheodoryDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A nonautonomous nonlinearity $f : \mathbb{R} \to E \to E$ is *$C^k$-Carathéodory*
(`IsCaratheodoryContDiff k f`) if $t \mapsto f(t, x)$ is Lebesgue a.e. strongly measurable for
every $x \in E$, $x \mapsto f(t, x)$ is of class $C^k$ on $E$ for Lebesgue-almost every
$t \in \mathbb{R}$, and for every $0 \le j \le k$ and every compact set $K \subseteq E$, the
supremum norm $t \mapsto \sup_{x \in K} \|D_x^j f(t, x)\|$ is locally integrable on $\mathbb{R}$. -/
def IsCaratheodoryContDiff (k : ℕ) (f : ℝ → E → E) : Prop :=
  (∀ x : E, AEStronglyMeasurable (fun t ↦ f t x) volume) ∧
  (∀ᵐ t ∂volume, ContDiff ℝ (k : ℕ∞) (f t)) ∧
  (∀ j ≤ k, ∀ K : Set E, IsCompact K →
    LocallyIntegrable (fun t ↦ sSup ((fun x ↦ ‖iteratedFDeriv ℝ j (f t) x‖) '' K)) volume)

lemma isCaratheodoryContDiff_def (k : ℕ) (f : ℝ → E → E) :
    IsCaratheodoryContDiff k f =
      ((∀ x : E, AEStronglyMeasurable (fun t ↦ f t x) volume) ∧
       (∀ᵐ t ∂volume, ContDiff ℝ (k : ℕ∞) (f t)) ∧ (∀ j ≤ k, ∀ K : Set E, IsCompact K →
         LocallyIntegrable (fun t ↦ sSup ((fun x ↦ ‖iteratedFDeriv ℝ j (f t) x‖) '' K)) volume)) :=
  rfl

@[simp, grind =] lemma isCaratheodoryContDiff_iff {k : ℕ} {f : ℝ → E → E} :
    IsCaratheodoryContDiff k f ↔
      (∀ x : E, AEStronglyMeasurable (fun t ↦ f t x) volume) ∧
      (∀ᵐ t ∂volume, ContDiff ℝ (k : ℕ∞) (f t)) ∧ (∀ j ≤ k, ∀ K : Set E, IsCompact K →
        LocallyIntegrable (fun t ↦ sSup ((fun x ↦ ‖iteratedFDeriv ℝ j (f t) x‖) '' K)) volume) :=
  Iff.rfl

lemma IsCaratheodoryContDiff.aestronglyMeasurable {k : ℕ} {f : ℝ → E → E}
    (hf : IsCaratheodoryContDiff k f) (x : E) : AEStronglyMeasurable (fun t ↦ f t x) volume :=
  hf.1 x

lemma IsCaratheodoryContDiff.ae_contDiff {k : ℕ} {f : ℝ → E → E}
    (hf : IsCaratheodoryContDiff k f) : ∀ᵐ t ∂volume, ContDiff ℝ (k : ℕ∞) (f t) := hf.2.1

lemma IsCaratheodoryContDiff.locallyIntegrable_sSup {k : ℕ} {f : ℝ → E → E}
    (hf : IsCaratheodoryContDiff k f) {j : ℕ} (hj : j ≤ k) {K : Set E} (hK : IsCompact K) :
    LocallyIntegrable (fun t ↦ sSup ((fun x ↦ ‖iteratedFDeriv ℝ j (f t) x‖) '' K)) volume :=
  hf.2.2 j hj K hK

/-- Monotonicity of `IsCaratheodoryContDiff` in the smoothness order $k$. -/
theorem IsCaratheodoryContDiff.mono {k₁ k₂ : ℕ} {f : ℝ → E → E}
    (hf : IsCaratheodoryContDiff k₂ f) (hk : k₁ ≤ k₂) : IsCaratheodoryContDiff k₁ f :=
  ⟨hf.aestronglyMeasurable, hf.ae_contDiff.mono fun _ ht ↦ ht.of_le (mod_cast hk),
    fun _ hj _ hK ↦ hf.locallyIntegrable_sSup (hj.trans hk) hK⟩

/-- Growth-scaled Carathéodory smooth class $\mathcal{O}_\mu^k$ (`MemCaratheodoryClass μ k f`):
$f$ is $C^k$-Carathéodory with $f(t, 0) = 0$, $D_x f(t, 0) = 0$, and
$\|D_x^j f(t, x)\| \le M (\mu'(t) / \mu(t))$ a.e. for some $M > 0$ and all $x \in E$,
$0 \le j \le k$. -/
def MemCaratheodoryClass (μ : ℝ → ℝ) (k : ℕ) (f : ℝ → E → E) : Prop :=
  IsCaratheodoryContDiff k f ∧ (∀ t : ℝ, f t 0 = 0) ∧ (∀ t : ℝ, fderiv ℝ (f t) 0 = 0) ∧
  (∃ M : ℝ, 0 < M ∧ ∀ᵐ t ∂volume, ∀ x : E, ∀ j ≤ k,
    ‖iteratedFDeriv ℝ j (f t) x‖ ≤ M * (deriv μ t / μ t))

lemma memCaratheodoryClass_def (μ : ℝ → ℝ) (k : ℕ) (f : ℝ → E → E) :
    MemCaratheodoryClass μ k f = (IsCaratheodoryContDiff k f ∧ (∀ t : ℝ, f t 0 = 0) ∧
      (∀ t : ℝ, fderiv ℝ (f t) 0 = 0) ∧ (∃ M : ℝ, 0 < M ∧ ∀ᵐ t ∂volume, ∀ x : E, ∀ j ≤ k,
        ‖iteratedFDeriv ℝ j (f t) x‖ ≤ M * (deriv μ t / μ t))) := rfl

@[simp, grind =] lemma memCaratheodoryClass_iff {μ : ℝ → ℝ} {k : ℕ} {f : ℝ → E → E} :
    MemCaratheodoryClass μ k f ↔ IsCaratheodoryContDiff k f ∧ (∀ t : ℝ, f t 0 = 0) ∧
      (∀ t : ℝ, fderiv ℝ (f t) 0 = 0) ∧ (∃ M : ℝ, 0 < M ∧ ∀ᵐ t ∂volume, ∀ x : E, ∀ j ≤ k,
        ‖iteratedFDeriv ℝ j (f t) x‖ ≤ M * (deriv μ t / μ t)) := Iff.rfl

lemma MemCaratheodoryClass.isCaratheodoryContDiff {μ : ℝ → ℝ} {k : ℕ} {f : ℝ → E → E}
    (hf : MemCaratheodoryClass μ k f) : IsCaratheodoryContDiff k f := hf.1

lemma MemCaratheodoryClass.apply_zero {μ : ℝ → ℝ} {k : ℕ} {f : ℝ → E → E}
    (hf : MemCaratheodoryClass μ k f) (t : ℝ) : f t 0 = 0 := hf.2.1 t

lemma MemCaratheodoryClass.fderiv_zero {μ : ℝ → ℝ} {k : ℕ} {f : ℝ → E → E}
    (hf : MemCaratheodoryClass μ k f) (t : ℝ) : fderiv ℝ (f t) 0 = 0 := hf.2.2.1 t

lemma MemCaratheodoryClass.exists_bound {μ : ℝ → ℝ} {k : ℕ} {f : ℝ → E → E}
    (hf : MemCaratheodoryClass μ k f) : ∃ M : ℝ, 0 < M ∧ ∀ᵐ t ∂volume, ∀ x : E, ∀ j ≤ k,
      ‖iteratedFDeriv ℝ j (f t) x‖ ≤ M * (deriv μ t / μ t) := hf.2.2.2

/-- Monotonicity of `MemCaratheodoryClass` in the smoothness order $k$. -/
theorem MemCaratheodoryClass.mono {μ : ℝ → ℝ} {k₁ k₂ : ℕ} {f : ℝ → E → E}
    (hf : MemCaratheodoryClass μ k₂ f) (hk : k₁ ≤ k₂) : MemCaratheodoryClass μ k₁ f :=
  let ⟨M, hM, hb⟩ := hf.exists_bound
  ⟨hf.isCaratheodoryContDiff.mono hk, hf.apply_zero, hf.fderiv_zero,
    M, hM, hb.mono fun _ ht x j hj ↦ ht x j (hj.trans hk)⟩

/-- Exponential-scale Carathéodory smooth class $\mathcal{O}^k := \mathcal{O}_{\exp}^k$. -/
def MemExpCaratheodoryClass (k : ℕ) (f : ℝ → E → E) : Prop := MemCaratheodoryClass Real.exp k f

lemma memExpCaratheodoryClass_def (k : ℕ) (f : ℝ → E → E) :
    MemExpCaratheodoryClass k f = MemCaratheodoryClass Real.exp k f := rfl

private lemma deriv_exp_div_exp (t : ℝ) : deriv Real.exp t / Real.exp t = 1 := by
  rw [(Real.hasDerivAt_exp t).deriv, div_self (Real.exp_ne_zero t)]

@[simp, grind =] lemma memExpCaratheodoryClass_iff {k : ℕ} {f : ℝ → E → E} :
    MemExpCaratheodoryClass k f ↔ IsCaratheodoryContDiff k f ∧ (∀ t : ℝ, f t 0 = 0) ∧
      (∀ t : ℝ, fderiv ℝ (f t) 0 = 0) ∧
      (∃ M : ℝ, 0 < M ∧ ∀ᵐ t ∂volume, ∀ x : E, ∀ j ≤ k, ‖iteratedFDeriv ℝ j (f t) x‖ ≤ M) := by
  simp [MemExpCaratheodoryClass]

/-- Monotonicity of `MemExpCaratheodoryClass` in the smoothness order $k$. -/
theorem MemExpCaratheodoryClass.mono {k₁ k₂ : ℕ} {f : ℝ → E → E}
    (hf : MemExpCaratheodoryClass k₂ f) (hk : k₁ ≤ k₂) : MemExpCaratheodoryClass k₁ f :=
  MemCaratheodoryClass.mono hf hk

/-- Time-rescaled nonlinearity $f_\mu(z, x) = \frac{e^z}{\mu'(\mu^{-1}(e^z))} f(\mu^{-1}(e^z), x)$
reducing a $\mu$-scaled Carathéodory ODE to the exponential scale. -/
noncomputable def rescaledNonlinearity (μ : ℝ → ℝ) (f : ℝ → E → E) (z : ℝ) (x : E) : E :=
  (Real.exp z / deriv μ (wholeLineTimeChangeFromExp μ z)) • f (wholeLineTimeChangeFromExp μ z) x

lemma rescaledNonlinearity_def (μ : ℝ → ℝ) (f : ℝ → E → E) (z : ℝ) (x : E) :
    rescaledNonlinearity μ f z x = (Real.exp z / deriv μ (wholeLineTimeChangeFromExp μ z)) •
      f (wholeLineTimeChangeFromExp μ z) x := rfl

@[simp, grind =] lemma rescaledNonlinearity_apply (μ : ℝ → ℝ) (f : ℝ → E → E) (z : ℝ) (x : E) :
    rescaledNonlinearity μ f z x = (Real.exp z / deriv μ (wholeLineTimeChangeFromExp μ z)) •
      f (wholeLineTimeChangeFromExp μ z) x := rfl

@[simp] lemma rescaledNonlinearity_exp (f : ℝ → E → E) :
    rescaledNonlinearity Real.exp f = f := by
  ext z x; rw [rescaledNonlinearity_def, wholeLineTimeChangeFromExp_exp,
    (Real.hasDerivAt_exp z).deriv, div_self (Real.exp_ne_zero z), one_smul]

end CaratheodoryDefs

section CaratheodoryHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma aestronglyMeasurable_pi_of_eval {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [Finite ι] {G : ι → Type*} [∀ i, NormedAddCommGroup (G i)]
    {g : α → ∀ i, G i} (hg : ∀ i, AEStronglyMeasurable (fun a ↦ g a i) μ) :
    AEStronglyMeasurable g μ := by
  classical
  cases nonempty_fintype ι
  have hsum : g = fun a ↦ ∑ i, Pi.single i (g a i) := by ext a i; simp
  rw [hsum]; exact Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
    (continuous_pi fun j ↦ by
      by_cases h : j = i
      · subst h; simpa using continuous_id'
      · simpa [Pi.single_eq_of_ne h] using continuous_const).comp_aestronglyMeasurable (hg i)

private lemma aestronglyMeasurable_clm_of_apply {α F G : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : α → F →L[ℝ] G} (hg : ∀ v : F, AEStronglyMeasurable (fun a ↦ g a v) μ) :
    AEStronglyMeasurable g μ := by
  let d := Module.finrank ℝ F
  let e₁ : F ≃L[ℝ] Fin d → ℝ := ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm
  let e₂ : (F →L[ℝ] G) ≃L[ℝ] Fin d → G :=
    (e₁.arrowCongr (ContinuousLinearEquiv.refl ℝ G)).trans (ContinuousLinearEquiv.piRing (Fin d))
  have hcomp : g = fun a ↦ e₂.symm (e₂ (g a)) := by ext a v; simp
  rw [hcomp]
  refine e₂.symm.continuous.comp_aestronglyMeasurable (aestronglyMeasurable_pi_of_eval fun i ↦ ?_)
  have heval : (fun a ↦ e₂ (g a) i) = fun a ↦ g a (e₁.symm (Pi.single i 1)) := by ext a; rfl
  rw [heval]; exact hg (e₁.symm (Pi.single i 1))

/-- On a finite-dimensional real normed space, pointwise a.e. strong measurability in time and a.e.
spatial $C^k$ regularity imply a.e. strong measurability of all spatial iterated Fréchet derivatives
up to order $k$. -/
theorem aestronglyMeasurable_iteratedFDeriv_of_contDiff_ae [FiniteDimensional ℝ E]
    {k : ℕ} {f : ℝ → E → E} {μ : Measure ℝ}
    (hmeas : ∀ x : E, AEStronglyMeasurable (fun t ↦ f t x) μ)
    (hdiff : ∀ᵐ t ∂μ, ContDiff ℝ (k : ℕ∞) (f t)) {j : ℕ} (hjk : j ≤ k) (x : E) :
    AEStronglyMeasurable (fun t ↦ iteratedFDeriv ℝ j (f t) x) μ := by
  induction j generalizing x with
  | zero =>
      exact (continuousMultilinearCurryFin0 ℝ E E).symm.continuous.comp_aestronglyMeasurable
        (hmeas x)
  | succ j ih =>
      have hj_lt : (j : ℕ∞) < (k : ℕ∞) := Nat.cast_lt.mpr (Nat.lt_of_succ_le hjk)
      have ih' : ∀ y : E, AEStronglyMeasurable (fun t ↦ iteratedFDeriv ℝ j (f t) y) μ :=
        fun y ↦ ih (Nat.le_of_succ_le hjk) y
      have hfd_meas : AEStronglyMeasurable (fun t ↦ fderiv ℝ (iteratedFDeriv ℝ j (f t)) x) μ := by
        refine aestronglyMeasurable_clm_of_apply fun v ↦ ?_
        have hseq : ∀ n : ℕ, AEStronglyMeasurable (fun t ↦ ((n : ℝ) + 1) •
            (iteratedFDeriv ℝ j (f t) (x + ((n : ℝ) + 1)⁻¹ • v) -
              iteratedFDeriv ℝ j (f t) x)) μ := fun n ↦
          ((ih' (x + ((n : ℝ) + 1)⁻¹ • v)).sub (ih' x)).const_smul ((n : ℝ) + 1)
        refine aestronglyMeasurable_of_tendsto_ae atTop hseq ?_
        filter_upwards [hdiff] with t ht
        have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ j (f t)) x :=
          (ht.differentiable_iteratedFDeriv (mod_cast hj_lt)) x
        have hline := (hd.hasFDerivAt.comp_hasDerivAt_of_eq 0
          (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x) (by simp)).tendsto_slope_zero
        rw [one_smul] at hline
        have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) :=
          tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
            Eventually.of_forall fun _ ↦ inv_ne_zero (by positivity)⟩
        exact (hline.comp hinv).congr fun n ↦ by simp
      have heq : (fun t ↦ iteratedFDeriv ℝ (j + 1) (f t) x) =
          fun t ↦ (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ E) E).symm
            (fderiv ℝ (iteratedFDeriv ℝ j (f t)) x) := by
        ext t; rw [iteratedFDeriv_succ_eq_comp_left]; rfl
      rw [heq]; exact (continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (j + 1) ↦ E) E).symm.continuous.comp_aestronglyMeasurable hfd_meas

/-- Criterion for `IsCaratheodoryContDiff` on finite-dimensional spaces from an a.e. locally
integrable bound on spatial derivatives. -/
theorem isCaratheodoryContDiff_of_locallyIntegrable_bound [FiniteDimensional ℝ E]
    {k : ℕ} {f : ℝ → E → E} {g : ℝ → ℝ}
    (hmeas : ∀ x : E, AEStronglyMeasurable (fun t ↦ f t x) volume)
    (hdiff : ∀ᵐ t ∂volume, ContDiff ℝ (k : ℕ∞) (f t)) (hg : LocallyIntegrable g volume)
    (hbound : ∀ᵐ t ∂volume, ∀ x : E, ∀ j ≤ k, ‖iteratedFDeriv ℝ j (f t) x‖ ≤ g t) :
    IsCaratheodoryContDiff k f := by
  refine ⟨hmeas, hdiff, fun j hj K hK ↦ ?_⟩
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp [locallyIntegrable_zero]
  obtain ⟨D, hDK, hDcount, hKcl⟩ := hK.exists_countable_dense_subset
  have hDne : D.Nonempty := by
    by_contra hD0; rw [not_nonempty_iff_eq_empty.mp hD0, closure_empty, subset_empty_iff] at hKcl
    exact hKne.ne_empty hKcl
  have hae_eq : (fun t ↦ sSup ((fun x ↦ ‖iteratedFDeriv ℝ j (f t) x‖) '' K)) =ᵐ[volume]
      fun t ↦ ⨆ x : D, ‖iteratedFDeriv ℝ j (f t) x.val‖ := by
    filter_upwards [hdiff] with t ht
    have hcont : Continuous (fun x : E ↦ ‖iteratedFDeriv ℝ j (f t) x‖) :=
      continuous_norm.comp (ht.continuous_iteratedFDeriv (mod_cast hj))
    have hbddK : BddAbove ((fun x ↦ ‖iteratedFDeriv ℝ j (f t) x‖) '' K) :=
      (hK.image hcont).bddAbove
    have hbddD : BddAbove (range fun x : D ↦ ‖iteratedFDeriv ℝ j (f t) x.val‖) :=
      hbddK.mono (by rintro _ ⟨x, rfl⟩; exact mem_image_of_mem _ (hDK x.property))
    have : Nonempty D := hDne.to_subtype
    refine le_antisymm (csSup_le (hKne.image _) ?_)
      (ciSup_le fun x ↦ le_csSup hbddK (mem_image_of_mem _ (hDK x.property)))
    rintro _ ⟨x, hxK, rfl⟩
    exact closure_minimal (fun z hz ↦ le_ciSup hbddD ⟨z, hz⟩)
      (isClosed_le hcont continuous_const) (hKcl hxK)
  have : Countable D := hDcount.to_subtype
  have hmeas_iSup : AEStronglyMeasurable (fun t ↦ ⨆ x : D, ‖iteratedFDeriv ℝ j
      (f t) x.val‖) volume :=
    (AEMeasurable.iSup fun x : D ↦
      ((aestronglyMeasurable_iteratedFDeriv_of_contDiff_ae hmeas hdiff hj x.val).norm).aemeasurable)
      |>.aestronglyMeasurable
  refine LocallyIntegrable.mono hg (hmeas_iSup.congr hae_eq.symm) ?_
  filter_upwards [hbound] with t ht
  have h0 : 0 ≤ sSup ((fun x ↦ ‖iteratedFDeriv ℝ j (f t) x‖) '' K) :=
    Real.sSup_nonneg fun _ ⟨_, _, hx⟩ ↦ hx ▸ norm_nonneg _
  rw [Real.norm_of_nonneg h0]
  exact (csSup_le (hKne.image _) fun _ ⟨x, _, hx⟩ ↦ hx ▸ ht x j hj).trans (le_abs_self (g t))

/-- Time-rescaling theorem for `IsCaratheodoryContDiff` along a $C^1$ whole-line growth rate $\mu$
with strictly positive derivative. -/
theorem IsCaratheodoryContDiff.rescaled {μ : ℝ → ℝ} {k : ℕ} {f : ℝ → E → E}
    (hμ : IsWholeLineGrowthRate μ) (hc1 : ContDiff ℝ 1 μ) (hpos : ∀ t, 0 < deriv μ t)
    (hf : IsCaratheodoryContDiff k f) :
    IsCaratheodoryContDiff k (rescaledNonlinearity μ f) := by
  obtain ⟨hdiff_μ, hcont_dμ⟩ := contDiff_one_iff_deriv.mp hc1
  set φ := wholeLineTimeChangeFromExp μ; set w : ℝ → ℝ := fun z ↦ Real.exp z / deriv μ (φ z)
  have hφ_qmp := quasiMeasurePreserving_wholeLineTimeChangeFromExp hμ hdiff_μ
  have hφ_cont : Continuous φ := continuous_wholeLineTimeChangeFromExp hμ
  have hw_pos : ∀ z, 0 < w z := fun z ↦ div_pos (Real.exp_pos z) (hpos (φ z))
  have hw_cont : Continuous w :=
    Real.continuous_exp.div (hcont_dμ.comp hφ_cont) fun z ↦ (hpos (φ z)).ne'
  refine ⟨fun x ↦ hw_cont.aestronglyMeasurable.smul
    ((hf.aestronglyMeasurable x).comp_quasiMeasurePreserving hφ_qmp), ?_, fun j hj K hK ↦ ?_⟩
  · filter_upwards [ae_comp_wholeLineTimeChangeFromExp hμ hdiff_μ hf.ae_contDiff] with z hz
    exact hz.const_smul (w z)
  · rw [← locallyIntegrableOn_univ, locallyIntegrableOn_iff isOpen_univ.isLocallyClosed]
    intro C _ hC; rcases C.eq_empty_or_nonempty with rfl | hCne
    · simp
    obtain ⟨a, b, hab, hCab⟩ : ∃ a b : ℝ, a ≤ b ∧ C ⊆ Icc a b :=
      ⟨sInf C, sSup C, Real.sInf_le_sSup C hC.bddBelow hC.bddAbove,
        fun z hz ↦ ⟨csInf_le hC.bddBelow hz, le_csSup hC.bddAbove hz⟩⟩
    refine IntegrableOn.mono_set ?_ hCab
    set g : ℝ → ℝ := fun t ↦ sSup ((fun x ↦ ‖iteratedFDeriv ℝ j (f t) x‖) '' K)
    have hw_int : IntegrableOn (fun z ↦ w z • g (φ z)) (Icc a b) volume :=
      (integrableOn_Icc_deriv_smul_iff_of_deriv_nonneg hφ_cont.continuousOn
        (fun z _ ↦ hasDerivAt_wholeLineTimeChangeFromExp hμ hdiff_μ hpos z)
        (fun z _ ↦ (hw_pos z).le) hab).mpr
        ((hf.locallyIntegrable_sSup hj hK).integrableOn_isCompact isCompact_Icc)
    refine hw_int.congr_fun_ae ?_
    filter_upwards [ae_restrict_of_ae
      (ae_comp_wholeLineTimeChangeFromExp hμ hdiff_μ hf.ae_contDiff)] with z hz
    change w z • sSup ((fun x ↦ ‖iteratedFDeriv ℝ j (f (φ z)) x‖) '' K) =
      sSup ((fun x ↦ ‖iteratedFDeriv ℝ j (fun y ↦ w z • f (φ z) y) x‖) '' K)
    have hnorm : ∀ x : E, ‖iteratedFDeriv ℝ j (fun y ↦ w z • f (φ z) y) x‖ =
        w z * ‖iteratedFDeriv ℝ j (f (φ z)) x‖ := fun x ↦ by
      have hclm := (ContinuousLinearMap.lsmul ℝ ℝ (w z)).iteratedFDeriv_comp_left
        (f := f (φ z)) (x := x) (i := j) (hz.contDiffAt.of_le (mod_cast hj)) le_rfl
      change ‖iteratedFDeriv ℝ j ((ContinuousLinearMap.lsmul ℝ ℝ (w z)) ∘ f (φ z)) x‖ = _
      rw [hclm]; change ‖w z • iteratedFDeriv ℝ j (f (φ z)) x‖ = _
      rw [norm_smul, Real.norm_of_nonneg (hw_pos z).le]
    simp_rw [hnorm]
    have himg : (fun x ↦ w z * ‖iteratedFDeriv ℝ j (f (φ z)) x‖) '' K =
        w z • ((fun x ↦ ‖iteratedFDeriv ℝ j (f (φ z)) x‖) '' K) := by ext y; simp [Set.mem_smul_set]
    rw [himg, Real.sSup_smul_of_nonneg (hw_pos z).le]

/-- Rescaling theorem for $\mathcal{O}_\mu^k$: if $\mu$ is a $C^1$ whole-line growth rate with
$\mu' > 0$ and $f \in \mathcal{O}_\mu^k$, then `rescaledNonlinearity μ f` belongs to the
exponential Carathéodory class $\mathcal{O}^k$. -/
theorem MemCaratheodoryClass.rescaled {μ : ℝ → ℝ} {k : ℕ} {f : ℝ → E → E}
    (hμ : IsWholeLineGrowthRate μ) (hc1 : ContDiff ℝ 1 μ) (hpos : ∀ t, 0 < deriv μ t)
    (hf : MemCaratheodoryClass μ k f) :
    MemExpCaratheodoryClass k (rescaledNonlinearity μ f) := by
  obtain ⟨hdiff_μ, -⟩ := contDiff_one_iff_deriv.mp hc1
  obtain ⟨M, hM, hbound⟩ := hf.exists_bound
  rw [memExpCaratheodoryClass_iff]
  refine ⟨hf.isCaratheodoryContDiff.rescaled hμ hc1 hpos, fun z ↦ by simp [hf.apply_zero],
    fun z ↦ ?_, M, hM, ?_⟩
  · change fderiv ℝ (((Real.exp z / deriv μ (wholeLineTimeChangeFromExp μ z)) •
        f (wholeLineTimeChangeFromExp μ z)) : E → E) 0 = 0
    rw [fderiv_const_smul_field]; simp [hf.fderiv_zero]
  · filter_upwards [ae_comp_wholeLineTimeChangeFromExp hμ hdiff_μ
        hf.isCaratheodoryContDiff.ae_contDiff,
      ae_comp_wholeLineTimeChangeFromExp hμ hdiff_μ hbound] with z hz hbz x j hj
    set φz := wholeLineTimeChangeFromExp μ z; set wz := Real.exp z / deriv μ φz
    have hwz_pos : 0 < wz := div_pos (Real.exp_pos z) (hpos φz)
    have hclm := (ContinuousLinearMap.lsmul ℝ ℝ wz).iteratedFDeriv_comp_left
      (f := f φz) (x := x) (i := j) (hz.contDiffAt.of_le (mod_cast hj)) le_rfl
    change ‖iteratedFDeriv ℝ j ((ContinuousLinearMap.lsmul ℝ ℝ wz) ∘ f φz) x‖ ≤ M
    rw [hclm]; change ‖wz • iteratedFDeriv ℝ j (f φz) x‖ ≤ M
    rw [norm_smul, Real.norm_of_nonneg hwz_pos.le]
    calc wz * ‖iteratedFDeriv ℝ j (f φz) x‖
      _ ≤ wz * (M * (deriv μ φz / μ φz)) := mul_le_mul_of_nonneg_left (hbz x j hj) hwz_pos.le
      _ = M := by
          dsimp only [wz]; rw [apply_wholeLineTimeChangeFromExp hμ z]
          field_simp [(hpos φz).ne', Real.exp_ne_zero z]

end CaratheodoryHelpers

/-! ### 2. Nonlinear evolution families, mild Carathéodory flows, and local $C^\ell$-equivalence -/

section NonlinearWholeLineEvol

variable {E : Type*} [TopologicalSpace E]

/-- A global continuous-time nonlinear evolution family $U : \mathbb{R} \to \mathbb{R} \to E \to E$:
$U(t, t)(x) = x$, $U(t, s)(U(s, r)(x)) = U(t, r)(x)$ for all $t, s, r \in \mathbb{R}$ and $x \in E$,
and $t \mapsto U(t, s)(x)$ is continuous on $\mathbb{R}$ for every $s \in \mathbb{R}$ and
$x \in E$. -/
def IsNonlinearWholeLineEvol (U : ℝ → ℝ → E → E) : Prop :=
  (∀ t : ℝ, ∀ x : E, U t t x = x) ∧ (∀ t s r : ℝ, ∀ x : E, U t s (U s r x) = U t r x) ∧
  (∀ s : ℝ, ∀ x : E, Continuous (fun t ↦ U t s x))

lemma isNonlinearWholeLineEvol_def (U : ℝ → ℝ → E → E) :
    IsNonlinearWholeLineEvol U = ((∀ t : ℝ, ∀ x : E, U t t x = x) ∧
      (∀ t s r : ℝ, ∀ x : E, U t s (U s r x) = U t r x) ∧
      (∀ s : ℝ, ∀ x : E, Continuous (fun t ↦ U t s x))) := rfl

@[simp, grind =] lemma isNonlinearWholeLineEvol_iff {U : ℝ → ℝ → E → E} :
    IsNonlinearWholeLineEvol U ↔ (∀ t : ℝ, ∀ x : E, U t t x = x) ∧
      (∀ t s r : ℝ, ∀ x : E, U t s (U s r x) = U t r x) ∧
      (∀ s : ℝ, ∀ x : E, Continuous (fun t ↦ U t s x)) := Iff.rfl

lemma IsNonlinearWholeLineEvol.diag {U : ℝ → ℝ → E → E}
    (hU : IsNonlinearWholeLineEvol U) (t : ℝ) (x : E) : U t t x = x := hU.1 t x

lemma IsNonlinearWholeLineEvol.comp_apply {U : ℝ → ℝ → E → E}
    (hU : IsNonlinearWholeLineEvol U) (t s r : ℝ) (x : E) : U t s (U s r x) = U t r x :=
  hU.2.1 t s r x

lemma IsNonlinearWholeLineEvol.continuous {U : ℝ → ℝ → E → E}
    (hU : IsNonlinearWholeLineEvol U) (s : ℝ) (x : E) : Continuous (fun t ↦ U t s x) :=
  hU.2.2 s x

end NonlinearWholeLineEvol

section RescaledNonlinearEvol

variable {E : Type*}

/-- Time-rescaled nonlinear evolution family $U_\mu(z, w)(x) = U(\mu^{-1}(e^z), \mu^{-1}(e^w))(x)$
associated to a whole-line growth rate $\mu$. -/
noncomputable def rescaledNonlinearEvol (μ : ℝ → ℝ) (U : ℝ → ℝ → E → E) (z w : ℝ) (x : E) : E :=
  U (wholeLineTimeChangeFromExp μ z) (wholeLineTimeChangeFromExp μ w) x

lemma rescaledNonlinearEvol_def (μ : ℝ → ℝ) (U : ℝ → ℝ → E → E) (z w : ℝ) (x : E) :
    rescaledNonlinearEvol μ U z w x =
      U (wholeLineTimeChangeFromExp μ z) (wholeLineTimeChangeFromExp μ w) x := rfl

@[simp, grind =] lemma rescaledNonlinearEvol_apply (μ : ℝ → ℝ) (U : ℝ → ℝ → E → E)
    (z w : ℝ) (x : E) : rescaledNonlinearEvol μ U z w x =
      U (wholeLineTimeChangeFromExp μ z) (wholeLineTimeChangeFromExp μ w) x := rfl

@[simp] lemma rescaledNonlinearEvol_exp (U : ℝ → ℝ → E → E) :
    rescaledNonlinearEvol Real.exp U = U := by
  ext z w x; rw [rescaledNonlinearEvol_def, wholeLineTimeChangeFromExp_exp,
    wholeLineTimeChangeFromExp_exp]

/-- Time-rescaling a nonlinear whole-line evolution family along a whole-line growth rate yields a
nonlinear whole-line evolution family. -/
theorem IsNonlinearWholeLineEvol.rescaled [TopologicalSpace E] {μ : ℝ → ℝ} {U : ℝ → ℝ → E → E}
    (hμ : IsWholeLineGrowthRate μ) (hU : IsNonlinearWholeLineEvol U) :
    IsNonlinearWholeLineEvol (rescaledNonlinearEvol μ U) :=
  ⟨fun z x ↦ hU.diag (wholeLineTimeChangeFromExp μ z) x,
    fun z w v x ↦ hU.comp_apply (wholeLineTimeChangeFromExp μ z)
      (wholeLineTimeChangeFromExp μ w) (wholeLineTimeChangeFromExp μ v) x,
    fun w x ↦ (hU.continuous (wholeLineTimeChangeFromExp μ w) x).comp
      (continuous_wholeLineTimeChangeFromExp hμ)⟩

end RescaledNonlinearEvol

section MildFlowsAndEquivalence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every invertible whole-line linear evolution family defines a nonlinear whole-line evolution
family via evaluation. -/
theorem IsInvertibleWholeLineEvol.isNonlinearWholeLineEvol {T : ℝ → ℝ → E →L[ℝ] E}
    (hT : IsInvertibleWholeLineEvol T) : IsNonlinearWholeLineEvol (fun t s x ↦ T t s x) :=
  ⟨fun t x ↦ by simp [hT.diag t], fun t s r x ↦ hT.comp_apply t s r x, hT.continuous⟩

/-- `IsMildCaratheodoryFlow T f U` states that $U$ is a global nonlinear evolution family solving
the variation-of-constants equation $U(t, s)(x) = T(t, s)x + \int_s^t T(t, r) f(r, U(r, s)(x))\,dr$
for all $t, s \in \mathbb{R}$ and $x \in E$. -/
def IsMildCaratheodoryFlow (T : ℝ → ℝ → E →L[ℝ] E) (f : ℝ → E → E) (U : ℝ → ℝ → E → E) : Prop :=
  IsNonlinearWholeLineEvol U ∧ ∀ t s : ℝ, ∀ x : E,
    IntervalIntegrable (fun r ↦ T t r (f r (U r s x))) volume s t ∧
    U t s x = T t s x + ∫ r in s..t, T t r (f r (U r s x))

lemma isMildCaratheodoryFlow_def (T : ℝ → ℝ → E →L[ℝ] E) (f : ℝ → E → E) (U : ℝ → ℝ → E → E) :
    IsMildCaratheodoryFlow T f U = (IsNonlinearWholeLineEvol U ∧ ∀ t s : ℝ, ∀ x : E,
      IntervalIntegrable (fun r ↦ T t r (f r (U r s x))) volume s t ∧
      U t s x = T t s x + ∫ r in s..t, T t r (f r (U r s x))) := rfl

@[simp, grind =] lemma isMildCaratheodoryFlow_iff {T : ℝ → ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    {U : ℝ → ℝ → E → E} : IsMildCaratheodoryFlow T f U ↔ IsNonlinearWholeLineEvol U ∧
      ∀ t s : ℝ, ∀ x : E, IntervalIntegrable (fun r ↦ T t r (f r (U r s x))) volume s t ∧
        U t s x = T t s x + ∫ r in s..t, T t r (f r (U r s x)) := Iff.rfl

lemma IsMildCaratheodoryFlow.isNonlinearWholeLineEvol {T : ℝ → ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    {U : ℝ → ℝ → E → E} (hU : IsMildCaratheodoryFlow T f U) : IsNonlinearWholeLineEvol U := hU.1

lemma IsMildCaratheodoryFlow.intervalIntegrable {T : ℝ → ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    {U : ℝ → ℝ → E → E} (hU : IsMildCaratheodoryFlow T f U) (t s : ℝ) (x : E) :
    IntervalIntegrable (fun r ↦ T t r (f r (U r s x))) volume s t := (hU.2 t s x).1

lemma IsMildCaratheodoryFlow.eq_add_intervalIntegral {T : ℝ → ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    {U : ℝ → ℝ → E → E} (hU : IsMildCaratheodoryFlow T f U) (t s : ℝ) (x : E) :
    U t s x = T t s x + ∫ r in s..t, T t r (f r (U r s x)) := (hU.2 t s x).2

/-- Time-rescaling theorem for mild Carathéodory flows: under the $C^1$ time change
$\varphi(z) = \mu^{-1}(e^z)$ with $\mu' > 0$, any mild Carathéodory flow $U$ of $(T, f)$ transforms
into a mild Carathéodory flow `rescaledNonlinearEvol μ U` of
`(rescaledWholeLineEvol T μ Real.exp, rescaledNonlinearity μ f)`. -/
theorem IsMildCaratheodoryFlow.rescaled {T : ℝ → ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    {U : ℝ → ℝ → E → E} {μ : ℝ → ℝ} (hμ : IsWholeLineGrowthRate μ) (hc1 : ContDiff ℝ 1 μ)
    (hpos : ∀ t, 0 < deriv μ t) (hU : IsMildCaratheodoryFlow T f U) :
    IsMildCaratheodoryFlow (rescaledWholeLineEvol T μ Real.exp) (rescaledNonlinearity μ f)
      (rescaledNonlinearEvol μ U) := by
  obtain ⟨hdiff_μ, -⟩ := contDiff_one_iff_deriv.mp hc1
  set φ := wholeLineTimeChangeFromExp μ; set φ' : ℝ → ℝ := fun u ↦ Real.exp u / deriv μ (φ u)
  have hφ_cont : Continuous φ := continuous_wholeLineTimeChangeFromExp hμ
  have hφ_deriv := hasDerivAt_wholeLineTimeChangeFromExp hμ hdiff_μ hpos
  have hφ'_nn : ∀ u, 0 ≤ φ' u := fun u ↦ (div_pos (Real.exp_pos u) (hpos (φ u))).le
  refine ⟨hU.isNonlinearWholeLineEvol.rescaled hμ, fun z w x ↦ ?_⟩
  set g : ℝ → E := fun r ↦ T (φ z) r (f r (U r (φ w) x))
  have hsmul_eq : (fun u ↦ rescaledWholeLineEvol T μ Real.exp z u
        (rescaledNonlinearity μ f u (rescaledNonlinearEvol μ U u w x))) =
      fun u ↦ φ' u • (g ∘ φ) u := by
    ext u; simp only [rescaledWholeLineEvol_apply, rescaledNonlinearity_apply,
      rescaledNonlinearEvol_apply, wholeLineTimeChangeFromExp_def, map_smul, Function.comp_apply,
      φ, φ', g]
  rw [hsmul_eq]
  exact ⟨(intervalIntegral.integrable_deriv_smul_comp_iff_of_deriv_nonneg hφ_cont.continuousOn
      (fun u _ ↦ hφ_deriv u) (fun u _ ↦ hφ'_nn u)).mpr (hU.intervalIntegrable (φ z) (φ w) x), by
    rw [intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg hφ_cont.continuousOn
      (fun u _ ↦ hφ_deriv u) (fun u _ ↦ hφ'_nn u)]
    simpa [rescaledWholeLineEvol_apply, rescaledNonlinearEvol_apply, wholeLineTimeChangeFromExp_def,
      φ, g] using hU.eq_add_intervalIntegral (φ z) (φ w) x⟩

end MildFlowsAndEquivalence

section LocalContDiffEquiv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def IsLocalContDiffConjugacyPair (ℓ : ℕ) (p p' r r' : ℝ) (H₁ H₂ : ℝ → E → E) : Prop :=
  0 < p ∧ 0 < p' ∧ 0 < r ∧ r < p ∧ 0 < r' ∧ r' < p' ∧
  ContinuousOn (Function.uncurry H₁) (univ ×ˢ Metric.ball 0 r) ∧
  ContinuousOn (Function.uncurry H₂) (univ ×ˢ Metric.ball 0 r') ∧
  (∀ t : ℝ, H₁ t 0 = 0) ∧ (∀ t : ℝ, H₂ t 0 = 0) ∧
  (∀ t : ℝ, ∀ x ∈ Metric.ball (0 : E) r, H₁ t x ∈ Metric.ball (0 : E) p') ∧
  (∀ t : ℝ, ∀ x ∈ Metric.ball (0 : E) r', H₂ t x ∈ Metric.ball (0 : E) p) ∧
  (∀ t, ContDiffOn ℝ (ℓ : ℕ∞) (H₁ t) (Metric.ball 0 r)) ∧
  (∀ t, ContDiffOn ℝ (ℓ : ℕ∞) (H₂ t) (Metric.ball 0 r')) ∧
  (∀ t : ℝ, ∀ x ∈ Metric.ball (0 : E) r', H₂ t x ∈ Metric.ball (0 : E) r → H₁ t (H₂ t x) = x) ∧
  (∀ t : ℝ, ∀ x ∈ Metric.ball (0 : E) r, H₁ t x ∈ Metric.ball (0 : E) r' → H₂ t (H₁ t x) = x) ∧
  (∀ ε > 0, ∃ δ > 0, ∀ t : ℝ, ∀ x ∈ Metric.ball (0 : E) r, ‖x‖ < δ → ‖H₁ t x‖ < ε) ∧
  (∀ ε > 0, ∃ δ > 0, ∀ t : ℝ, ∀ x ∈ Metric.ball (0 : E) r', ‖x‖ < δ → ‖H₂ t x‖ < ε)

private lemma IsLocalContDiffConjugacyPair.comp_time {ℓ : ℕ} {p p' r r' : ℝ} {H₁ H₂ : ℝ → E → E}
    (h : IsLocalContDiffConjugacyPair ℓ p p' r r' H₁ H₂) {θ : ℝ → ℝ} (hθ : Continuous θ) :
    IsLocalContDiffConjugacyPair ℓ p p' r r' (fun t x ↦ H₁ (θ t) x) (fun t x ↦ H₂ (θ t) x) := by
  obtain ⟨hp, hp', hr, hrp, hr', hr'p', hc₁, hc₂, hz₁, hz₂, hb₁, hb₂, hd₁, hd₂, hinv₁, hinv₂,
    hlim₁, hlim₂⟩ := h
  exact ⟨hp, hp', hr, hrp, hr', hr'p',
    hc₁.comp ((hθ.comp continuous_fst).continuousOn.prodMk continuousOn_snd)
      (fun _ hq ↦ ⟨mem_univ _, hq.2⟩),
    hc₂.comp ((hθ.comp continuous_fst).continuousOn.prodMk continuousOn_snd)
      (fun _ hq ↦ ⟨mem_univ _, hq.2⟩),
    fun t ↦ hz₁ (θ t), fun t ↦ hz₂ (θ t), fun t x hx ↦ hb₁ (θ t) x hx, fun t x hx ↦ hb₂ (θ t) x hx,
    fun t ↦ hd₁ (θ t), fun t ↦ hd₂ (θ t),
    fun t x hx hHx ↦ hinv₁ (θ t) x hx hHx, fun t x hx hHx ↦ hinv₂ (θ t) x hx hHx,
    fun ε hε ↦ let ⟨δ, hδ, h⟩ := hlim₁ ε hε; ⟨δ, hδ, fun t x hx hδx ↦ h (θ t) x hx hδx⟩,
    fun ε hε ↦ let ⟨δ, hδ, h⟩ := hlim₂ ε hε; ⟨δ, hδ, fun t x hx hδx ↦ h (θ t) x hx hδx⟩⟩

private lemma isLocalContDiffConjugacyPair_pack {ℓ : ℕ} {p p' r r' : ℝ} {H₁ H₂ : ℝ → E → E}
    {P₁ P₂ : Prop} :
    (0 < p ∧ 0 < p' ∧ 0 < r ∧ r < p ∧ 0 < r' ∧ r' < p' ∧
     ContinuousOn (Function.uncurry H₁) (univ ×ˢ Metric.ball 0 r) ∧
     ContinuousOn (Function.uncurry H₂) (univ ×ˢ Metric.ball 0 r') ∧
     (∀ t : ℝ, H₁ t 0 = 0) ∧ (∀ t : ℝ, H₂ t 0 = 0) ∧
     (∀ t : ℝ, ∀ x ∈ Metric.ball (0 : E) r, H₁ t x ∈ Metric.ball (0 : E) p') ∧
     (∀ t : ℝ, ∀ x ∈ Metric.ball (0 : E) r', H₂ t x ∈ Metric.ball (0 : E) p) ∧
     (∀ t : ℝ, ContDiffOn ℝ (ℓ : ℕ∞) (H₁ t) (Metric.ball 0 r)) ∧
     (∀ t : ℝ, ContDiffOn ℝ (ℓ : ℕ∞) (H₂ t) (Metric.ball 0 r')) ∧
     (∀ t : ℝ, ∀ x ∈ Metric.ball (0 : E) r', H₂ t x ∈ Metric.ball (0 : E) r → H₁ t (H₂ t x) = x) ∧
     (∀ t : ℝ, ∀ x ∈ Metric.ball (0 : E) r, H₁ t x ∈ Metric.ball (0 : E) r' → H₂ t (H₁ t x) = x) ∧
     P₁ ∧ P₂ ∧
     (∀ ε > 0, ∃ δ > 0, ∀ t : ℝ, ∀ x ∈ Metric.ball (0 : E) r, ‖x‖ < δ → ‖H₁ t x‖ < ε) ∧
     (∀ ε > 0, ∃ δ > 0, ∀ t : ℝ, ∀ x ∈ Metric.ball (0 : E) r', ‖x‖ < δ → ‖H₂ t x‖ < ε)) ↔
    IsLocalContDiffConjugacyPair ℓ p p' r r' H₁ H₂ ∧ P₁ ∧ P₂ := by
  dsimp only [IsLocalContDiffConjugacyPair]; tauto

/-- Local $C^\ell$-equivalence (`AreLocallyContDiffEquivFlows ℓ U₁ U₂`) between two global
nonautonomous evolution families $U_1, U_2$ around the origin, matching conditions (S1)–(S5) of the
Carathéodory smooth equivalence definition with the intermediate-trajectory tube condition on
`uIcc s t` in (S4). -/
def AreLocallyContDiffEquivFlows (ℓ : ℕ) (U₁ U₂ : ℝ → ℝ → E → E) : Prop :=
  ∃ (p p' r r' : ℝ) (H₁ H₂ : ℝ → E → E), 0 < p ∧ 0 < p' ∧ 0 < r ∧ r < p ∧ 0 < r' ∧ r' < p' ∧
    ContinuousOn (Function.uncurry H₁) (univ ×ˢ Metric.ball 0 r) ∧
    ContinuousOn (Function.uncurry H₂) (univ ×ˢ Metric.ball 0 r') ∧
    (∀ t : ℝ, H₁ t 0 = 0) ∧ (∀ t : ℝ, H₂ t 0 = 0) ∧
    (∀ t : ℝ, ∀ x ∈ Metric.ball (0 : E) r, H₁ t x ∈ Metric.ball (0 : E) p') ∧
    (∀ t : ℝ, ∀ x ∈ Metric.ball (0 : E) r', H₂ t x ∈ Metric.ball (0 : E) p) ∧
    (∀ t : ℝ, ContDiffOn ℝ (ℓ : ℕ∞) (H₁ t) (Metric.ball 0 r)) ∧
    (∀ t : ℝ, ContDiffOn ℝ (ℓ : ℕ∞) (H₂ t) (Metric.ball 0 r')) ∧
    (∀ t : ℝ, ∀ x ∈ Metric.ball (0 : E) r', H₂ t x ∈ Metric.ball (0 : E) r → H₁ t (H₂ t x) = x) ∧
    (∀ t : ℝ, ∀ x ∈ Metric.ball (0 : E) r, H₁ t x ∈ Metric.ball (0 : E) r' → H₂ t (H₁ t x) = x) ∧
    (∀ t s : ℝ, ∀ x ∈ Metric.ball (0 : E) r,
      (∀ τ ∈ uIcc s t, U₁ τ s x ∈ Metric.ball (0 : E) r) → H₁ t (U₁ t s x) = U₂ t s (H₁ s x)) ∧
    (∀ t s : ℝ, ∀ x ∈ Metric.ball (0 : E) r',
      (∀ τ ∈ uIcc s t, U₂ τ s x ∈ Metric.ball (0 : E) r') → U₁ t s (H₂ s x) = H₂ t (U₂ t s x)) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ t : ℝ, ∀ x ∈ Metric.ball (0 : E) r, ‖x‖ < δ → ‖H₁ t x‖ < ε) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ t : ℝ, ∀ x ∈ Metric.ball (0 : E) r', ‖x‖ < δ → ‖H₂ t x‖ < ε)

lemma areLocallyContDiffEquivFlows_def (ℓ : ℕ) (U₁ U₂ : ℝ → ℝ → E → E) :
    AreLocallyContDiffEquivFlows ℓ U₁ U₂ = ∃ (p p' r r' : ℝ) (H₁ H₂ : ℝ → E → E),
      0 < p ∧ 0 < p' ∧ 0 < r ∧ r < p ∧ 0 < r' ∧ r' < p' ∧
      ContinuousOn (Function.uncurry H₁) (univ ×ˢ Metric.ball 0 r) ∧
      ContinuousOn (Function.uncurry H₂) (univ ×ˢ Metric.ball 0 r') ∧
      (∀ t : ℝ, H₁ t 0 = 0) ∧ (∀ t : ℝ, H₂ t 0 = 0) ∧
      (∀ t : ℝ, ∀ x ∈ Metric.ball (0 : E) r, H₁ t x ∈ Metric.ball (0 : E) p') ∧
      (∀ t : ℝ, ∀ x ∈ Metric.ball (0 : E) r', H₂ t x ∈ Metric.ball (0 : E) p) ∧
      (∀ t : ℝ, ContDiffOn ℝ (ℓ : ℕ∞) (H₁ t) (Metric.ball 0 r)) ∧
      (∀ t : ℝ, ContDiffOn ℝ (ℓ : ℕ∞) (H₂ t) (Metric.ball 0 r')) ∧
      (∀ t : ℝ, ∀ x ∈ Metric.ball (0 : E) r', H₂ t x ∈ Metric.ball (0 : E) r → H₁ t (H₂ t x) = x) ∧
      (∀ t : ℝ, ∀ x ∈ Metric.ball (0 : E) r, H₁ t x ∈ Metric.ball (0 : E) r' → H₂ t (H₁ t x) = x) ∧
      (∀ t s : ℝ, ∀ x ∈ Metric.ball (0 : E) r,
        (∀ τ ∈ uIcc s t, U₁ τ s x ∈ Metric.ball (0 : E) r) → H₁ t (U₁ t s x) = U₂ t s (H₁ s x)) ∧
      (∀ t s : ℝ, ∀ x ∈ Metric.ball (0 : E) r',
        (∀ τ ∈ uIcc s t, U₂ τ s x ∈ Metric.ball (0 : E) r') → U₁ t s (H₂ s x) = H₂ t (U₂ t s x)) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ t : ℝ, ∀ x ∈ Metric.ball (0 : E) r, ‖x‖ < δ → ‖H₁ t x‖ < ε) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ t : ℝ, ∀ x ∈ Metric.ball (0 : E) r', ‖x‖ < δ → ‖H₂ t x‖ < ε) := rfl

@[simp, grind =] lemma areLocallyContDiffEquivFlows_iff {ℓ : ℕ} {U₁ U₂ : ℝ → ℝ → E → E} :
    AreLocallyContDiffEquivFlows ℓ U₁ U₂ ↔ ∃ (p p' r r' : ℝ) (H₁ H₂ : ℝ → E → E),
      0 < p ∧ 0 < p' ∧ 0 < r ∧ r < p ∧ 0 < r' ∧ r' < p' ∧
      ContinuousOn (Function.uncurry H₁) (univ ×ˢ Metric.ball 0 r) ∧
      ContinuousOn (Function.uncurry H₂) (univ ×ˢ Metric.ball 0 r') ∧
      (∀ t : ℝ, H₁ t 0 = 0) ∧ (∀ t : ℝ, H₂ t 0 = 0) ∧
      (∀ t : ℝ, ∀ x ∈ Metric.ball (0 : E) r, H₁ t x ∈ Metric.ball (0 : E) p') ∧
      (∀ t : ℝ, ∀ x ∈ Metric.ball (0 : E) r', H₂ t x ∈ Metric.ball (0 : E) p) ∧
      (∀ t : ℝ, ContDiffOn ℝ (ℓ : ℕ∞) (H₁ t) (Metric.ball 0 r)) ∧
      (∀ t : ℝ, ContDiffOn ℝ (ℓ : ℕ∞) (H₂ t) (Metric.ball 0 r')) ∧
      (∀ t : ℝ, ∀ x ∈ Metric.ball (0 : E) r', H₂ t x ∈ Metric.ball (0 : E) r → H₁ t (H₂ t x) = x) ∧
      (∀ t : ℝ, ∀ x ∈ Metric.ball (0 : E) r, H₁ t x ∈ Metric.ball (0 : E) r' → H₂ t (H₁ t x) = x) ∧
      (∀ t s : ℝ, ∀ x ∈ Metric.ball (0 : E) r,
        (∀ τ ∈ uIcc s t, U₁ τ s x ∈ Metric.ball (0 : E) r) → H₁ t (U₁ t s x) = U₂ t s (H₁ s x)) ∧
      (∀ t s : ℝ, ∀ x ∈ Metric.ball (0 : E) r',
        (∀ τ ∈ uIcc s t, U₂ τ s x ∈ Metric.ball (0 : E) r') → U₁ t s (H₂ s x) = H₂ t (U₂ t s x)) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ t : ℝ, ∀ x ∈ Metric.ball (0 : E) r, ‖x‖ < δ → ‖H₁ t x‖ < ε) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ t : ℝ, ∀ x ∈ Metric.ball (0 : E) r', ‖x‖ < δ → ‖H₂ t x‖ < ε) := Iff.rfl

/-- Local $C^\ell$-equivalence (`AreLocallyContDiffEquiv ℓ T U`) between a linear evolution family
$T$ and a nonlinear evolution family $U$, matching (iii). -/
def AreLocallyContDiffEquiv (ℓ : ℕ) (T : ℝ → ℝ → E →L[ℝ] E) (U : ℝ → ℝ → E → E) : Prop :=
  AreLocallyContDiffEquivFlows ℓ (fun t s x ↦ T t s x) U

lemma areLocallyContDiffEquiv_def (ℓ : ℕ) (T : ℝ → ℝ → E →L[ℝ] E) (U : ℝ → ℝ → E → E) :
    AreLocallyContDiffEquiv ℓ T U = AreLocallyContDiffEquivFlows ℓ (fun t s x ↦ T t s x) U := rfl

@[simp, grind =] lemma areLocallyContDiffEquiv_iff {ℓ : ℕ} {T : ℝ → ℝ → E →L[ℝ] E}
    {U : ℝ → ℝ → E → E} :
    AreLocallyContDiffEquiv ℓ T U ↔ AreLocallyContDiffEquivFlows ℓ (fun t s x ↦ T t s x) U :=
  Iff.rfl

/-- Monotonicity of `AreLocallyContDiffEquivFlows` in the smoothness order $\ell$. -/
theorem AreLocallyContDiffEquivFlows.mono {ℓ₁ ℓ₂ : ℕ} {U₁ U₂ : ℝ → ℝ → E → E}
    (h : AreLocallyContDiffEquivFlows ℓ₂ U₁ U₂) (hℓ : ℓ₁ ≤ ℓ₂) :
    AreLocallyContDiffEquivFlows ℓ₁ U₁ U₂ := by
  obtain ⟨p, p', r, r', H₁, H₂, hp, hp', hr, hrp, hr', hr'p', hc₁, hc₂, hz₁, hz₂,
    hb₁, hb₂, hd₁, hd₂, hinv₁, hinv₂, hconj₁, hconj₂, hlim₁, hlim₂⟩ := h
  exact ⟨p, p', r, r', H₁, H₂, hp, hp', hr, hrp, hr', hr'p', hc₁, hc₂, hz₁, hz₂,
    hb₁, hb₂, fun t ↦ (hd₁ t).of_le (mod_cast hℓ), fun t ↦ (hd₂ t).of_le (mod_cast hℓ),
    hinv₁, hinv₂, hconj₁, hconj₂, hlim₁, hlim₂⟩

/-- Reflexivity of local $C^\ell$-equivalence of flows. -/
theorem AreLocallyContDiffEquivFlows.refl (ℓ : ℕ) (U : ℝ → ℝ → E → E) :
    AreLocallyContDiffEquivFlows ℓ U U :=
  ⟨2, 2, 1, 1, fun _ x ↦ x, fun _ x ↦ x,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    continuous_snd.continuousOn, continuous_snd.continuousOn, fun _ ↦ rfl, fun _ ↦ rfl,
    fun _ _ hx ↦ Metric.ball_subset_ball (by norm_num) hx,
    fun _ _ hx ↦ Metric.ball_subset_ball (by norm_num) hx, fun _ ↦ contDiffOn_id,
    fun _ ↦ contDiffOn_id, fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl,
    fun _ _ _ _ _ ↦ rfl, fun ε hε ↦ ⟨ε, hε, fun _ _ _ hx ↦ hx⟩,
    fun ε hε ↦ ⟨ε, hε, fun _ _ _ hx ↦ hx⟩⟩

/-- Reflexivity of `AreLocallyContDiffEquiv` for any linear evolution family $T$. -/
theorem AreLocallyContDiffEquiv.refl (ℓ : ℕ) (T : ℝ → ℝ → E →L[ℝ] E) :
    AreLocallyContDiffEquiv ℓ T (fun t s x ↦ T t s x) := AreLocallyContDiffEquivFlows.refl ℓ _

/-- Symmetry of local $C^\ell$-equivalence of flows. -/
theorem AreLocallyContDiffEquivFlows.symm {ℓ : ℕ} {U₁ U₂ : ℝ → ℝ → E → E}
    (h : AreLocallyContDiffEquivFlows ℓ U₁ U₂) : AreLocallyContDiffEquivFlows ℓ U₂ U₁ := by
  obtain ⟨p, p', r, r', H₁, H₂, hp, hp', hr, hrp, hr', hr'p', hc₁, hc₂, hz₁, hz₂,
    hb₁, hb₂, hd₁, hd₂, hinv₁, hinv₂, hconj₁, hconj₂, hlim₁, hlim₂⟩ := h
  exact ⟨p', p, r', r, H₂, H₁, hp', hp, hr', hr'p', hr, hrp, hc₂, hc₁, hz₂, hz₁, hb₂, hb₁, hd₂, hd₁,
    hinv₂, hinv₁, fun t s x hx hUx ↦ (hconj₂ t s x hx hUx).symm,
    fun t s x hx hUx ↦ (hconj₁ t s x hx hUx).symm, hlim₂, hlim₁⟩

/-- Transitivity of local $C^\ell$-equivalence of flows: composing two local $C^\ell$-equivalences
and shrinking the inner balls via uniform continuity at $0$ (S5) yields a local $C^\ell$-equivalence
preserving the intermediate-trajectory tube condition on `uIcc s t`. -/
theorem AreLocallyContDiffEquivFlows.trans {ℓ : ℕ} {U₁ U₂ U₃ : ℝ → ℝ → E → E}
    (h₁₂ : AreLocallyContDiffEquivFlows ℓ U₁ U₂) (h₂₃ : AreLocallyContDiffEquivFlows ℓ U₂ U₃) :
    AreLocallyContDiffEquivFlows ℓ U₁ U₃ := by
  obtain ⟨p₁, _, r₁, r₁', H₁, H₂, hp₁, _, hr₁, hr₁p₁, hr₁', _, hc₁, hc₂, hz₁, hz₂,
    _, hb₂, hd₁, hd₂, hinv₁₂_1, hinv₁₂_2, hconj₁₂_1, hconj₁₂_2, hlim₁, hlim₂⟩ := h₁₂
  obtain ⟨_, p₂', r₂, r₂', G₁, G₂, _, hp₂', hr₂, _, hr₂', hr₂'p₂', gc₁, gc₂, gz₁, gz₂,
    gb₁, _, gd₁, gd₂, ginv₂₃_1, ginv₂₃_2, gconj₂₃_1, gconj₂₃_2, glim₁, glim₂⟩ := h₂₃
  obtain ⟨δ₁, hδ₁, hH₁_lt⟩ := hlim₁ (min r₁' r₂) (lt_min hr₁' hr₂)
  obtain ⟨δ₂, hδ₂, hG₂_lt⟩ := glim₂ (min r₁' r₂) (lt_min hr₁' hr₂)
  set ρ := min r₁ δ₁; set ρ' := min r₂' δ₂
  have hsub₁ := Metric.ball_subset_ball (x := (0 : E)) (min_le_left r₁ δ₁)
  have hsub₂' := Metric.ball_subset_ball (x := (0 : E)) (min_le_left r₂' δ₂)
  have hH₁_mem : ∀ t, ∀ x ∈ Metric.ball (0 : E) ρ,
      H₁ t x ∈ Metric.ball (0 : E) r₁' ∧ H₁ t x ∈ Metric.ball (0 : E) r₂ := fun t x hx ↦ by
    have hlt := hH₁_lt t x (hsub₁ hx)
      ((by simpa [mem_ball_zero_iff] using hx : ‖x‖ < ρ).trans_le (min_le_right _ _))
    exact ⟨by simpa [mem_ball_zero_iff] using hlt.trans_le (min_le_left _ _),
      by simpa [mem_ball_zero_iff] using hlt.trans_le (min_le_right _ _)⟩
  have hG₂_mem : ∀ t, ∀ x ∈ Metric.ball (0 : E) ρ',
      G₂ t x ∈ Metric.ball (0 : E) r₁' ∧ G₂ t x ∈ Metric.ball (0 : E) r₂ := fun t x hx ↦ by
    have hlt := hG₂_lt t x (hsub₂' hx)
      ((by simpa [mem_ball_zero_iff] using hx : ‖x‖ < ρ').trans_le (min_le_right _ _))
    exact ⟨by simpa [mem_ball_zero_iff] using hlt.trans_le (min_le_left _ _),
      by simpa [mem_ball_zero_iff] using hlt.trans_le (min_le_right _ _)⟩
  refine ⟨p₁, p₂', ρ, ρ', fun t x ↦ G₁ t (H₁ t x), fun t x ↦ H₂ t (G₂ t x),
    hp₁, hp₂', lt_min hr₁ hδ₁, (min_le_left r₁ δ₁).trans_lt hr₁p₁,
    lt_min hr₂' hδ₂, (min_le_left r₂' δ₂).trans_lt hr₂'p₂',
    gc₁.comp (continuousOn_fst.prodMk (hc₁.mono (prod_mono_right hsub₁)))
      (fun q hq ↦ ⟨mem_univ _, (hH₁_mem q.1 q.2 hq.2).2⟩),
    hc₂.comp (continuousOn_fst.prodMk (gc₂.mono (prod_mono_right hsub₂')))
      (fun q hq ↦ ⟨mem_univ _, (hG₂_mem q.1 q.2 hq.2).1⟩),
    fun t ↦ by simp [hz₁, gz₁], fun t ↦ by simp [hz₂, gz₂],
    fun t x hx ↦ gb₁ t _ (hH₁_mem t x hx).2, fun t x hx ↦ hb₂ t _ (hG₂_mem t x hx).1,
    fun t ↦ (gd₁ t).comp ((hd₁ t).mono hsub₁) (fun x hx ↦ (hH₁_mem t x hx).2),
    fun t ↦ (hd₂ t).comp ((gd₂ t).mono hsub₂') (fun x hx ↦ (hG₂_mem t x hx).1),
    fun t x hx hK₂x ↦ (congrArg (G₁ t) (hinv₁₂_1 t _ (hG₂_mem t x hx).1 (hsub₁ hK₂x))).trans
      (ginv₂₃_1 t x (hsub₂' hx) (hG₂_mem t x hx).2),
    fun t x hx hK₁x ↦ (congrArg (H₂ t) (ginv₂₃_2 t _ (hH₁_mem t x hx).2 (hsub₂' hK₁x))).trans
      (hinv₁₂_2 t x (hsub₁ hx) (hH₁_mem t x hx).1), ?_, ?_,
    fun ε hε ↦ let ⟨η₁, hη₁, hG⟩ := glim₁ ε hε; let ⟨η₂, hη₂, hH⟩ := hlim₁ η₁ hη₁
      ⟨η₂, hη₂, fun t x hx hxη ↦ hG t _ (hH₁_mem t x hx).2 (hH t x (hsub₁ hx) hxη)⟩,
    fun ε hε ↦ let ⟨η₁, hη₁, hH⟩ := hlim₂ ε hε; let ⟨η₂, hη₂, hG⟩ := glim₂ η₁ hη₁
      ⟨η₂, hη₂, fun t x hx hxη ↦ hH t _ (hG₂_mem t x hx).1 (hG t x (hsub₂' hx) hxη)⟩⟩
  · intro t s x hx hU₁_tube
    have hstep1 := hconj₁₂_1 t s x (hsub₁ hx) (fun τ hτ ↦ hsub₁ (hU₁_tube τ hτ))
    have hU₂_tube : ∀ τ ∈ uIcc s t, U₂ τ s (H₁ s x) ∈ Metric.ball (0 : E) r₂ := fun τ hτ ↦
      (hconj₁₂_1 τ s x (hsub₁ hx) fun σ hσ ↦
        hsub₁ (hU₁_tube σ (uIcc_subset_uIcc left_mem_uIcc hτ hσ))) ▸
        (hH₁_mem τ (U₁ τ s x) (hU₁_tube τ hτ)).2
    exact (congrArg (G₁ t) hstep1).trans (gconj₂₃_1 t s (H₁ s x) (hH₁_mem s x hx).2 hU₂_tube)
  · intro t s x hx hU₃_tube
    have hstep2 := gconj₂₃_2 t s x (hsub₂' hx) (fun τ hτ ↦ hsub₂' (hU₃_tube τ hτ))
    have hU₂_tube : ∀ τ ∈ uIcc s t, U₂ τ s (G₂ s x) ∈ Metric.ball (0 : E) r₁' := fun τ hτ ↦
      (gconj₂₃_2 τ s x (hsub₂' hx) fun σ hσ ↦
        hsub₂' (hU₃_tube σ (uIcc_subset_uIcc left_mem_uIcc hτ hσ))).symm ▸
        (hG₂_mem τ (U₃ τ s x) (hU₃_tube τ hτ)).1
    exact (hconj₁₂_2 t s (G₂ s x) (hG₂_mem s x hx).1 hU₂_tube).trans (congrArg (H₂ t) hstep2)

/-- Transitivity bridge for `AreLocallyContDiffEquiv` and `AreLocallyContDiffEquivFlows`. -/
theorem AreLocallyContDiffEquiv.trans_flows {ℓ : ℕ} {T : ℝ → ℝ → E →L[ℝ] E}
    {U₁ U₂ : ℝ → ℝ → E → E} (h₁ : AreLocallyContDiffEquiv ℓ T U₁)
    (h₂ : AreLocallyContDiffEquivFlows ℓ U₁ U₂) : AreLocallyContDiffEquiv ℓ T U₂ :=
  AreLocallyContDiffEquivFlows.trans h₁ h₂

omit [NormedSpace ℝ E] in
private lemma rescaled_tube_mem {U : ℝ → ℝ → E → E} {μ : ℝ → ℝ} (hμ : IsWholeLineGrowthRate μ)
    {t s r : ℝ} {x : E} (hU : ∀ τ ∈ uIcc s t, U τ s x ∈ Metric.ball (0 : E) r)
    {z : ℝ} (hz : z ∈ uIcc (Real.log (μ s)) (Real.log (μ t))) :
    rescaledNonlinearEvol μ U z (Real.log (μ s)) x ∈ Metric.ball (0 : E) r := by
  have hφ_mono := (strictMono_wholeLineTimeChangeFromExp hμ).monotone
  have hφψ := wholeLineTimeChangeFromExp_log_apply hμ
  simpa only [rescaledNonlinearEvol_apply, hφψ] using hU (wholeLineTimeChangeFromExp μ z)
    (by simpa only [hφψ] using hφ_mono.image_uIcc_subset ⟨z, hz, rfl⟩)

omit [NormedSpace ℝ E] in
private lemma unrescaled_tube_mem {U : ℝ → ℝ → E → E} {μ : ℝ → ℝ} (hμ : IsWholeLineGrowthRate μ)
    {z w r : ℝ} {x : E}
    (hU : ∀ u ∈ uIcc w z, rescaledNonlinearEvol μ U u w x ∈ Metric.ball (0 : E) r)
    {τ : ℝ} (hτ : τ ∈ uIcc (wholeLineTimeChangeFromExp μ w) (wholeLineTimeChangeFromExp μ z)) :
    U τ (wholeLineTimeChangeFromExp μ w) x ∈ Metric.ball (0 : E) r := by
  have hψ_mono : Monotone (fun t ↦ Real.log (μ t)) := fun _ _ ht ↦
    Real.log_le_log (hμ.pos _) (hμ.strictMono.monotone ht)
  simpa only [rescaledNonlinearEvol_apply, wholeLineTimeChangeFromExp_log_apply hμ] using
    hU (Real.log (μ τ))
      (by simpa only [log_apply_wholeLineTimeChangeFromExp hμ] using
        hψ_mono.image_uIcc_subset ⟨τ, hτ, rfl⟩)

/-- Time-rescaling invariance of `AreLocallyContDiffEquivFlows` along any whole-line growth rate
$\mu$. -/
theorem areLocallyContDiffEquivFlows_rescaled_iff {ℓ : ℕ} {U₁ U₂ : ℝ → ℝ → E → E} {μ : ℝ → ℝ}
    (hμ : IsWholeLineGrowthRate μ) :
    AreLocallyContDiffEquivFlows ℓ (rescaledNonlinearEvol μ U₁) (rescaledNonlinearEvol μ U₂) ↔
      AreLocallyContDiffEquivFlows ℓ U₁ U₂ := by
  set φ := wholeLineTimeChangeFromExp μ; set ψ : ℝ → ℝ := fun t ↦ Real.log (μ t)
  have hφ_cont : Continuous φ := continuous_wholeLineTimeChangeFromExp hμ
  have hψ_cont : Continuous ψ := Continuous.log hμ.continuous fun t ↦ (hμ.pos t).ne'
  have hφψ : ∀ t, φ (ψ t) = t := wholeLineTimeChangeFromExp_log_apply hμ
  simp only [areLocallyContDiffEquivFlows_iff]; simp_rw [isLocalContDiffConjugacyPair_pack]
  refine ⟨fun ⟨p, p', r, r', H₁, H₂, hpair, hconj₁, hconj₂⟩ ↦
      ⟨p, p', r, r', fun t x ↦ H₁ (ψ t) x, fun t x ↦ H₂ (ψ t) x, hpair.comp_time hψ_cont, ?_, ?_⟩,
    fun ⟨p, p', r, r', H₁, H₂, hpair, hconj₁, hconj₂⟩ ↦
      ⟨p, p', r, r', fun z x ↦ H₁ (φ z) x, fun z x ↦ H₂ (φ z) x, hpair.comp_time hφ_cont,
        fun z w x hx hU ↦ hconj₁ (φ z) (φ w) x hx fun τ hτ ↦ unrescaled_tube_mem hμ hU hτ,
        fun z w x hx hU ↦ hconj₂ (φ z) (φ w) x hx fun τ hτ ↦ unrescaled_tube_mem hμ hU hτ⟩⟩
  · intro t s x hx hU; simpa only [rescaledNonlinearEvol_apply, φ, hφψ] using
      hconj₁ (ψ t) (ψ s) x hx fun z hz ↦ rescaled_tube_mem hμ hU hz
  · intro t s x hx hU; simpa only [rescaledNonlinearEvol_apply, φ, hφψ] using
      hconj₂ (ψ t) (ψ s) x hx fun z hz ↦ rescaled_tube_mem hμ hU hz

/-- Time-rescaling invariance of `AreLocallyContDiffEquiv` along any whole-line growth rate $\mu$:
$T$ and $U$ are locally $C^\ell$-equivalent iff `rescaledWholeLineEvol T μ Real.exp` and
`rescaledNonlinearEvol μ U` are locally $C^\ell$-equivalent. -/
theorem areLocallyContDiffEquiv_rescaled_iff {ℓ : ℕ} {T : ℝ → ℝ → E →L[ℝ] E}
    {U : ℝ → ℝ → E → E} {μ : ℝ → ℝ} (hμ : IsWholeLineGrowthRate μ) :
    AreLocallyContDiffEquiv ℓ (rescaledWholeLineEvol T μ Real.exp) (rescaledNonlinearEvol μ U) ↔
      AreLocallyContDiffEquiv ℓ T U := by
  have heq : (fun z w x ↦ rescaledWholeLineEvol T μ Real.exp z w x) =
      rescaledNonlinearEvol μ (fun t s x ↦ T t s x) := by ext z w x; simp
  rw [areLocallyContDiffEquiv_def, heq, areLocallyContDiffEquivFlows_rescaled_iff hμ,
    ← areLocallyContDiffEquiv_def]

/-! ### 3. Endpoint-intertwining and strong-linear variants of local $C^\ell$-equivalence -/

/-- Endpoint-only local $C^\ell$-equivalence (`AreEndpointLocallyContDiffEquivFlows ℓ U₁ U₂`)
between global nonautonomous evolution families $U_1, U_2$ around $0$, where (S4) assumes only
endpoint containment $U_1(t, s)(x) \in B_r(0)$ and $U_2(t, s)(x) \in B_{r'}(0)$. -/
def AreEndpointLocallyContDiffEquivFlows (ℓ : ℕ) (U₁ U₂ : ℝ → ℝ → E → E) : Prop :=
  ∃ (p p' r r' : ℝ) (H₁ H₂ : ℝ → E → E), 0 < p ∧ 0 < p' ∧ 0 < r ∧ r < p ∧ 0 < r' ∧ r' < p' ∧
    ContinuousOn (Function.uncurry H₁) (univ ×ˢ Metric.ball 0 r) ∧
    ContinuousOn (Function.uncurry H₂) (univ ×ˢ Metric.ball 0 r') ∧
    (∀ t : ℝ, H₁ t 0 = 0) ∧ (∀ t : ℝ, H₂ t 0 = 0) ∧
    (∀ t : ℝ, ∀ x ∈ Metric.ball (0 : E) r, H₁ t x ∈ Metric.ball (0 : E) p') ∧
    (∀ t : ℝ, ∀ x ∈ Metric.ball (0 : E) r', H₂ t x ∈ Metric.ball (0 : E) p) ∧
    (∀ t : ℝ, ContDiffOn ℝ (ℓ : ℕ∞) (H₁ t) (Metric.ball 0 r)) ∧
    (∀ t : ℝ, ContDiffOn ℝ (ℓ : ℕ∞) (H₂ t) (Metric.ball 0 r')) ∧
    (∀ t : ℝ, ∀ x ∈ Metric.ball (0 : E) r', H₂ t x ∈ Metric.ball (0 : E) r → H₁ t (H₂ t x) = x) ∧
    (∀ t : ℝ, ∀ x ∈ Metric.ball (0 : E) r, H₁ t x ∈ Metric.ball (0 : E) r' → H₂ t (H₁ t x) = x) ∧
    (∀ t s : ℝ, ∀ x ∈ Metric.ball (0 : E) r, U₁ t s x ∈ Metric.ball (0 : E) r →
      H₁ t (U₁ t s x) = U₂ t s (H₁ s x)) ∧
    (∀ t s : ℝ, ∀ x ∈ Metric.ball (0 : E) r', U₂ t s x ∈ Metric.ball (0 : E) r' →
      U₁ t s (H₂ s x) = H₂ t (U₂ t s x)) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ t : ℝ, ∀ x ∈ Metric.ball (0 : E) r, ‖x‖ < δ → ‖H₁ t x‖ < ε) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ t : ℝ, ∀ x ∈ Metric.ball (0 : E) r', ‖x‖ < δ → ‖H₂ t x‖ < ε)

lemma areEndpointLocallyContDiffEquivFlows_def (ℓ : ℕ) (U₁ U₂ : ℝ → ℝ → E → E) :
    AreEndpointLocallyContDiffEquivFlows ℓ U₁ U₂ = ∃ (p p' r r' : ℝ) (H₁ H₂ : ℝ → E → E),
      0 < p ∧ 0 < p' ∧ 0 < r ∧ r < p ∧ 0 < r' ∧ r' < p' ∧
      ContinuousOn (Function.uncurry H₁) (univ ×ˢ Metric.ball 0 r) ∧
      ContinuousOn (Function.uncurry H₂) (univ ×ˢ Metric.ball 0 r') ∧
      (∀ t : ℝ, H₁ t 0 = 0) ∧ (∀ t : ℝ, H₂ t 0 = 0) ∧
      (∀ t : ℝ, ∀ x ∈ Metric.ball (0 : E) r, H₁ t x ∈ Metric.ball (0 : E) p') ∧
      (∀ t : ℝ, ∀ x ∈ Metric.ball (0 : E) r', H₂ t x ∈ Metric.ball (0 : E) p) ∧
      (∀ t : ℝ, ContDiffOn ℝ (ℓ : ℕ∞) (H₁ t) (Metric.ball 0 r)) ∧
      (∀ t : ℝ, ContDiffOn ℝ (ℓ : ℕ∞) (H₂ t) (Metric.ball 0 r')) ∧
      (∀ t : ℝ, ∀ x ∈ Metric.ball (0 : E) r', H₂ t x ∈ Metric.ball (0 : E) r → H₁ t (H₂ t x) = x) ∧
      (∀ t : ℝ, ∀ x ∈ Metric.ball (0 : E) r, H₁ t x ∈ Metric.ball (0 : E) r' → H₂ t (H₁ t x) = x) ∧
      (∀ t s : ℝ, ∀ x ∈ Metric.ball (0 : E) r, U₁ t s x ∈ Metric.ball (0 : E) r →
        H₁ t (U₁ t s x) = U₂ t s (H₁ s x)) ∧
      (∀ t s : ℝ, ∀ x ∈ Metric.ball (0 : E) r', U₂ t s x ∈ Metric.ball (0 : E) r' →
        U₁ t s (H₂ s x) = H₂ t (U₂ t s x)) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ t : ℝ, ∀ x ∈ Metric.ball (0 : E) r, ‖x‖ < δ → ‖H₁ t x‖ < ε) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ t : ℝ, ∀ x ∈ Metric.ball (0 : E) r', ‖x‖ < δ → ‖H₂ t x‖ < ε) := rfl

@[simp, grind =] lemma areEndpointLocallyContDiffEquivFlows_iff {ℓ : ℕ} {U₁ U₂ : ℝ → ℝ → E → E} :
    AreEndpointLocallyContDiffEquivFlows ℓ U₁ U₂ ↔ ∃ (p p' r r' : ℝ) (H₁ H₂ : ℝ → E → E),
      0 < p ∧ 0 < p' ∧ 0 < r ∧ r < p ∧ 0 < r' ∧ r' < p' ∧
      ContinuousOn (Function.uncurry H₁) (univ ×ˢ Metric.ball 0 r) ∧
      ContinuousOn (Function.uncurry H₂) (univ ×ˢ Metric.ball 0 r') ∧
      (∀ t : ℝ, H₁ t 0 = 0) ∧ (∀ t : ℝ, H₂ t 0 = 0) ∧
      (∀ t : ℝ, ∀ x ∈ Metric.ball (0 : E) r, H₁ t x ∈ Metric.ball (0 : E) p') ∧
      (∀ t : ℝ, ∀ x ∈ Metric.ball (0 : E) r', H₂ t x ∈ Metric.ball (0 : E) p) ∧
      (∀ t : ℝ, ContDiffOn ℝ (ℓ : ℕ∞) (H₁ t) (Metric.ball 0 r)) ∧
      (∀ t : ℝ, ContDiffOn ℝ (ℓ : ℕ∞) (H₂ t) (Metric.ball 0 r')) ∧
      (∀ t : ℝ, ∀ x ∈ Metric.ball (0 : E) r', H₂ t x ∈ Metric.ball (0 : E) r → H₁ t (H₂ t x) = x) ∧
      (∀ t : ℝ, ∀ x ∈ Metric.ball (0 : E) r, H₁ t x ∈ Metric.ball (0 : E) r' → H₂ t (H₁ t x) = x) ∧
      (∀ t s : ℝ, ∀ x ∈ Metric.ball (0 : E) r, U₁ t s x ∈ Metric.ball (0 : E) r →
        H₁ t (U₁ t s x) = U₂ t s (H₁ s x)) ∧
      (∀ t s : ℝ, ∀ x ∈ Metric.ball (0 : E) r', U₂ t s x ∈ Metric.ball (0 : E) r' →
        U₁ t s (H₂ s x) = H₂ t (U₂ t s x)) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ t : ℝ, ∀ x ∈ Metric.ball (0 : E) r, ‖x‖ < δ → ‖H₁ t x‖ < ε) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ t : ℝ, ∀ x ∈ Metric.ball (0 : E) r', ‖x‖ < δ → ‖H₂ t x‖ < ε) := Iff.rfl

/-- Endpoint-only local $C^\ell$-equivalence (`AreEndpointLocallyContDiffEquiv ℓ T U`) between a
linear evolution family $T$ and a nonlinear evolution family $U$. -/
def AreEndpointLocallyContDiffEquiv (ℓ : ℕ) (T : ℝ → ℝ → E →L[ℝ] E) (U : ℝ → ℝ → E → E) : Prop :=
  AreEndpointLocallyContDiffEquivFlows ℓ (fun t s x ↦ T t s x) U

lemma areEndpointLocallyContDiffEquiv_def (ℓ : ℕ) (T : ℝ → ℝ → E →L[ℝ] E) (U : ℝ → ℝ → E → E) :
    AreEndpointLocallyContDiffEquiv ℓ T U =
      AreEndpointLocallyContDiffEquivFlows ℓ (fun t s x ↦ T t s x) U := rfl

@[simp, grind =] lemma areEndpointLocallyContDiffEquiv_iff {ℓ : ℕ} {T : ℝ → ℝ → E →L[ℝ] E}
    {U : ℝ → ℝ → E → E} : AreEndpointLocallyContDiffEquiv ℓ T U ↔
      AreEndpointLocallyContDiffEquivFlows ℓ (fun t s x ↦ T t s x) U := Iff.rfl

/-- Endpoint-only local $C^\ell$-equivalence implies tube local $C^\ell$-equivalence for flows. -/
theorem AreEndpointLocallyContDiffEquivFlows.areLocallyContDiffEquivFlows {ℓ : ℕ}
    {U₁ U₂ : ℝ → ℝ → E → E} (h : AreEndpointLocallyContDiffEquivFlows ℓ U₁ U₂) :
    AreLocallyContDiffEquivFlows ℓ U₁ U₂ := by
  rw [areEndpointLocallyContDiffEquivFlows_iff] at h; rw [areLocallyContDiffEquivFlows_iff]
  simp_rw [isLocalContDiffConjugacyPair_pack] at h ⊢
  obtain ⟨p, p', r, r', H₁, H₂, hpair, hconj₁, hconj₂⟩ := h
  exact ⟨p, p', r, r', H₁, H₂, hpair,
    fun t s x hx htube ↦ hconj₁ t s x hx (htube t right_mem_uIcc),
    fun t s x hx htube ↦ hconj₂ t s x hx (htube t right_mem_uIcc)⟩

/-- Endpoint-only local $C^\ell$-equivalence implies tube local $C^\ell$-equivalence for linear and
nonlinear evolution families. -/
theorem AreEndpointLocallyContDiffEquiv.areLocallyContDiffEquiv {ℓ : ℕ}
    {T : ℝ → ℝ → E →L[ℝ] E} {U : ℝ → ℝ → E → E} (h : AreEndpointLocallyContDiffEquiv ℓ T U) :
    AreLocallyContDiffEquiv ℓ T U := h.areLocallyContDiffEquivFlows

/-- Time-rescaling invariance of `AreEndpointLocallyContDiffEquivFlows` along any whole-line
growth rate $\mu$. -/
theorem areEndpointLocallyContDiffEquivFlows_rescaled_iff {ℓ : ℕ} {U₁ U₂ : ℝ → ℝ → E → E}
    {μ : ℝ → ℝ} (hμ : IsWholeLineGrowthRate μ) :
    AreEndpointLocallyContDiffEquivFlows ℓ (rescaledNonlinearEvol μ U₁)
        (rescaledNonlinearEvol μ U₂) ↔ AreEndpointLocallyContDiffEquivFlows ℓ U₁ U₂ := by
  set φ := wholeLineTimeChangeFromExp μ; set ψ : ℝ → ℝ := fun t ↦ Real.log (μ t)
  have hφ_cont : Continuous φ := continuous_wholeLineTimeChangeFromExp hμ
  have hψ_cont : Continuous ψ := Continuous.log hμ.continuous fun t ↦ (hμ.pos t).ne'
  have hφψ : ∀ t, φ (ψ t) = t := wholeLineTimeChangeFromExp_log_apply hμ
  simp only [areEndpointLocallyContDiffEquivFlows_iff]; simp_rw [isLocalContDiffConjugacyPair_pack]
  refine ⟨fun ⟨p, p', r, r', H₁, H₂, hpair, hconj₁, hconj₂⟩ ↦
      ⟨p, p', r, r', fun t x ↦ H₁ (ψ t) x, fun t x ↦ H₂ (ψ t) x, hpair.comp_time hψ_cont, ?_, ?_⟩,
    fun ⟨p, p', r, r', H₁, H₂, hpair, hconj₁, hconj₂⟩ ↦
      ⟨p, p', r, r', fun z x ↦ H₁ (φ z) x, fun z x ↦ H₂ (φ z) x, hpair.comp_time hφ_cont,
        fun z w x hx hUx ↦ hconj₁ (φ z) (φ w) x hx hUx,
        fun z w x hx hUx ↦ hconj₂ (φ z) (φ w) x hx hUx⟩⟩
  · intro t s x hx hUx; simpa only [rescaledNonlinearEvol_apply, φ, hφψ] using
      hconj₁ (ψ t) (ψ s) x hx (by simpa only [rescaledNonlinearEvol_apply, φ, hφψ] using hUx)
  · intro t s x hx hUx; simpa only [rescaledNonlinearEvol_apply, φ, hφψ] using
      hconj₂ (ψ t) (ψ s) x hx (by simpa only [rescaledNonlinearEvol_apply, φ, hφψ] using hUx)

/-- Time-rescaling invariance of `AreEndpointLocallyContDiffEquiv` along any whole-line growth
rate $\mu$. -/
theorem areEndpointLocallyContDiffEquiv_rescaled_iff {ℓ : ℕ} {T : ℝ → ℝ → E →L[ℝ] E}
    {U : ℝ → ℝ → E → E} {μ : ℝ → ℝ} (hμ : IsWholeLineGrowthRate μ) :
    AreEndpointLocallyContDiffEquiv ℓ (rescaledWholeLineEvol T μ Real.exp)
        (rescaledNonlinearEvol μ U) ↔ AreEndpointLocallyContDiffEquiv ℓ T U := by
  have heq : (fun z w x ↦ rescaledWholeLineEvol T μ Real.exp z w x) =
      rescaledNonlinearEvol μ (fun t s x ↦ T t s x) := by ext z w x; simp
  rw [areEndpointLocallyContDiffEquiv_def, heq,
    areEndpointLocallyContDiffEquivFlows_rescaled_iff hμ, ← areEndpointLocallyContDiffEquiv_def]

/-- Strong-linear local $C^\ell$-equivalence (`AreStrongLinearLocallyContDiffEquiv ℓ T U`), where
$H_1$-intertwining requires $T(t, s) x \in B_r(0)$ and $H_2$-intertwining requires the nonlinear
tube condition $\forall \tau \in [s, t] \cup [t, s],\ U(\tau, s)(x) \in B_{r'}(0)$. -/
def AreStrongLinearLocallyContDiffEquiv (ℓ : ℕ) (T : ℝ → ℝ → E →L[ℝ] E)
    (U : ℝ → ℝ → E → E) : Prop :=
  ∃ (p p' r r' : ℝ) (H₁ H₂ : ℝ → E → E), 0 < p ∧ 0 < p' ∧ 0 < r ∧ r < p ∧ 0 < r' ∧ r' < p' ∧
    ContinuousOn (Function.uncurry H₁) (univ ×ˢ Metric.ball 0 r) ∧
    ContinuousOn (Function.uncurry H₂) (univ ×ˢ Metric.ball 0 r') ∧
    (∀ t : ℝ, H₁ t 0 = 0) ∧ (∀ t : ℝ, H₂ t 0 = 0) ∧
    (∀ t : ℝ, ∀ x ∈ Metric.ball (0 : E) r, H₁ t x ∈ Metric.ball (0 : E) p') ∧
    (∀ t : ℝ, ∀ x ∈ Metric.ball (0 : E) r', H₂ t x ∈ Metric.ball (0 : E) p) ∧
    (∀ t : ℝ, ContDiffOn ℝ (ℓ : ℕ∞) (H₁ t) (Metric.ball 0 r)) ∧
    (∀ t : ℝ, ContDiffOn ℝ (ℓ : ℕ∞) (H₂ t) (Metric.ball 0 r')) ∧
    (∀ t : ℝ, ∀ x ∈ Metric.ball (0 : E) r', H₂ t x ∈ Metric.ball (0 : E) r → H₁ t (H₂ t x) = x) ∧
    (∀ t : ℝ, ∀ x ∈ Metric.ball (0 : E) r, H₁ t x ∈ Metric.ball (0 : E) r' → H₂ t (H₁ t x) = x) ∧
    (∀ t s : ℝ, ∀ x ∈ Metric.ball (0 : E) r, T t s x ∈ Metric.ball (0 : E) r →
      H₁ t (T t s x) = U t s (H₁ s x)) ∧
    (∀ t s : ℝ, ∀ x ∈ Metric.ball (0 : E) r',
      (∀ τ ∈ uIcc s t, U τ s x ∈ Metric.ball (0 : E) r') → T t s (H₂ s x) = H₂ t (U t s x)) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ t : ℝ, ∀ x ∈ Metric.ball (0 : E) r, ‖x‖ < δ → ‖H₁ t x‖ < ε) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ t : ℝ, ∀ x ∈ Metric.ball (0 : E) r', ‖x‖ < δ → ‖H₂ t x‖ < ε)

lemma areStrongLinearLocallyContDiffEquiv_def (ℓ : ℕ) (T : ℝ → ℝ → E →L[ℝ] E)
    (U : ℝ → ℝ → E → E) : AreStrongLinearLocallyContDiffEquiv ℓ T U =
      ∃ (p p' r r' : ℝ) (H₁ H₂ : ℝ → E → E),
      0 < p ∧ 0 < p' ∧ 0 < r ∧ r < p ∧ 0 < r' ∧ r' < p' ∧
      ContinuousOn (Function.uncurry H₁) (univ ×ˢ Metric.ball 0 r) ∧
      ContinuousOn (Function.uncurry H₂) (univ ×ˢ Metric.ball 0 r') ∧
      (∀ t : ℝ, H₁ t 0 = 0) ∧ (∀ t : ℝ, H₂ t 0 = 0) ∧
      (∀ t : ℝ, ∀ x ∈ Metric.ball (0 : E) r, H₁ t x ∈ Metric.ball (0 : E) p') ∧
      (∀ t : ℝ, ∀ x ∈ Metric.ball (0 : E) r', H₂ t x ∈ Metric.ball (0 : E) p) ∧
      (∀ t : ℝ, ContDiffOn ℝ (ℓ : ℕ∞) (H₁ t) (Metric.ball 0 r)) ∧
      (∀ t : ℝ, ContDiffOn ℝ (ℓ : ℕ∞) (H₂ t) (Metric.ball 0 r')) ∧
      (∀ t : ℝ, ∀ x ∈ Metric.ball (0 : E) r', H₂ t x ∈ Metric.ball (0 : E) r → H₁ t (H₂ t x) = x) ∧
      (∀ t : ℝ, ∀ x ∈ Metric.ball (0 : E) r, H₁ t x ∈ Metric.ball (0 : E) r' → H₂ t (H₁ t x) = x) ∧
      (∀ t s : ℝ, ∀ x ∈ Metric.ball (0 : E) r, T t s x ∈ Metric.ball (0 : E) r →
        H₁ t (T t s x) = U t s (H₁ s x)) ∧
      (∀ t s : ℝ, ∀ x ∈ Metric.ball (0 : E) r',
        (∀ τ ∈ uIcc s t, U τ s x ∈ Metric.ball (0 : E) r') → T t s (H₂ s x) = H₂ t (U t s x)) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ t : ℝ, ∀ x ∈ Metric.ball (0 : E) r, ‖x‖ < δ → ‖H₁ t x‖ < ε) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ t : ℝ, ∀ x ∈ Metric.ball (0 : E) r', ‖x‖ < δ → ‖H₂ t x‖ < ε) := rfl

@[simp, grind =] lemma areStrongLinearLocallyContDiffEquiv_iff {ℓ : ℕ} {T : ℝ → ℝ → E →L[ℝ] E}
    {U : ℝ → ℝ → E → E} : AreStrongLinearLocallyContDiffEquiv ℓ T U ↔
      ∃ (p p' r r' : ℝ) (H₁ H₂ : ℝ → E → E),
      0 < p ∧ 0 < p' ∧ 0 < r ∧ r < p ∧ 0 < r' ∧ r' < p' ∧
      ContinuousOn (Function.uncurry H₁) (univ ×ˢ Metric.ball 0 r) ∧
      ContinuousOn (Function.uncurry H₂) (univ ×ˢ Metric.ball 0 r') ∧
      (∀ t : ℝ, H₁ t 0 = 0) ∧ (∀ t : ℝ, H₂ t 0 = 0) ∧
      (∀ t : ℝ, ∀ x ∈ Metric.ball (0 : E) r, H₁ t x ∈ Metric.ball (0 : E) p') ∧
      (∀ t : ℝ, ∀ x ∈ Metric.ball (0 : E) r', H₂ t x ∈ Metric.ball (0 : E) p) ∧
      (∀ t : ℝ, ContDiffOn ℝ (ℓ : ℕ∞) (H₁ t) (Metric.ball 0 r)) ∧
      (∀ t : ℝ, ContDiffOn ℝ (ℓ : ℕ∞) (H₂ t) (Metric.ball 0 r')) ∧
      (∀ t : ℝ, ∀ x ∈ Metric.ball (0 : E) r', H₂ t x ∈ Metric.ball (0 : E) r → H₁ t (H₂ t x) = x) ∧
      (∀ t : ℝ, ∀ x ∈ Metric.ball (0 : E) r, H₁ t x ∈ Metric.ball (0 : E) r' → H₂ t (H₁ t x) = x) ∧
      (∀ t s : ℝ, ∀ x ∈ Metric.ball (0 : E) r, T t s x ∈ Metric.ball (0 : E) r →
        H₁ t (T t s x) = U t s (H₁ s x)) ∧
      (∀ t s : ℝ, ∀ x ∈ Metric.ball (0 : E) r',
        (∀ τ ∈ uIcc s t, U τ s x ∈ Metric.ball (0 : E) r') → T t s (H₂ s x) = H₂ t (U t s x)) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ t : ℝ, ∀ x ∈ Metric.ball (0 : E) r, ‖x‖ < δ → ‖H₁ t x‖ < ε) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ t : ℝ, ∀ x ∈ Metric.ball (0 : E) r', ‖x‖ < δ → ‖H₂ t x‖ < ε) := Iff.rfl

/-- Strong-linear local $C^\ell$-equivalence implies tube local $C^\ell$-equivalence. -/
theorem AreStrongLinearLocallyContDiffEquiv.areLocallyContDiffEquiv {ℓ : ℕ}
    {T : ℝ → ℝ → E →L[ℝ] E} {U : ℝ → ℝ → E → E} (h : AreStrongLinearLocallyContDiffEquiv ℓ T U) :
    AreLocallyContDiffEquiv ℓ T U := by
  rw [areStrongLinearLocallyContDiffEquiv_iff] at h
  rw [areLocallyContDiffEquiv_iff, areLocallyContDiffEquivFlows_iff]
  simp_rw [isLocalContDiffConjugacyPair_pack] at h ⊢
  obtain ⟨p, p', r, r', H₁, H₂, hpair, hconj₁, hconj₂⟩ := h
  exact ⟨p, p', r, r', H₁, H₂, hpair,
    fun t s x hx htube ↦ hconj₁ t s x hx (htube t right_mem_uIcc), hconj₂⟩

/-- Endpoint-only local $C^\ell$-equivalence implies strong-linear local $C^\ell$-equivalence. -/
theorem AreEndpointLocallyContDiffEquiv.areStrongLinearLocallyContDiffEquiv {ℓ : ℕ}
    {T : ℝ → ℝ → E →L[ℝ] E} {U : ℝ → ℝ → E → E} (h : AreEndpointLocallyContDiffEquiv ℓ T U) :
    AreStrongLinearLocallyContDiffEquiv ℓ T U := by
  rw [areEndpointLocallyContDiffEquiv_iff, areEndpointLocallyContDiffEquivFlows_iff] at h
  rw [areStrongLinearLocallyContDiffEquiv_iff]; simp_rw [isLocalContDiffConjugacyPair_pack] at h ⊢
  obtain ⟨p, p', r, r', H₁, H₂, hpair, hconj₁, hconj₂⟩ := h
  exact ⟨p, p', r, r', H₁, H₂, hpair, hconj₁,
    fun t s x hx htube ↦ hconj₂ t s x hx (htube t right_mem_uIcc)⟩

/-- Time-rescaling invariance of `AreStrongLinearLocallyContDiffEquiv` along $\mu$. -/
theorem areStrongLinearLocallyContDiffEquiv_rescaled_iff {ℓ : ℕ} {T : ℝ → ℝ → E →L[ℝ] E}
    {U : ℝ → ℝ → E → E} {μ : ℝ → ℝ} (hμ : IsWholeLineGrowthRate μ) :
    AreStrongLinearLocallyContDiffEquiv ℓ (rescaledWholeLineEvol T μ Real.exp)
        (rescaledNonlinearEvol μ U) ↔ AreStrongLinearLocallyContDiffEquiv ℓ T U := by
  set φ := wholeLineTimeChangeFromExp μ; set ψ : ℝ → ℝ := fun t ↦ Real.log (μ t)
  have hφ_cont : Continuous φ := continuous_wholeLineTimeChangeFromExp hμ
  have hψ_cont : Continuous ψ := Continuous.log hμ.continuous fun t ↦ (hμ.pos t).ne'
  have hφψ : ∀ t, φ (ψ t) = t := wholeLineTimeChangeFromExp_log_apply hμ
  have hT_eq : ∀ t s, rescaledWholeLineEvol T μ Real.exp (ψ t) (ψ s) = T t s := fun t s ↦ by
    rw [rescaledWholeLineEvol_def, Real.exp_log (hμ.pos t), Real.exp_log (hμ.pos s),
      wholeLineGrowthInv_inv_apply hμ, wholeLineGrowthInv_inv_apply hμ]
  simp only [areStrongLinearLocallyContDiffEquiv_iff]; simp_rw [isLocalContDiffConjugacyPair_pack]
  refine ⟨fun ⟨p, p', r, r', H₁, H₂, hpair, hconj₁, hconj₂⟩ ↦
      ⟨p, p', r, r', fun t x ↦ H₁ (ψ t) x, fun t x ↦ H₂ (ψ t) x, hpair.comp_time hψ_cont, ?_, ?_⟩,
    fun ⟨p, p', r, r', H₁, H₂, hpair, hconj₁, hconj₂⟩ ↦
      ⟨p, p', r, r', fun z x ↦ H₁ (φ z) x, fun z x ↦ H₂ (φ z) x, hpair.comp_time hφ_cont,
        fun z w x hx hTx ↦ hconj₁ (φ z) (φ w) x hx hTx,
        fun z w x hx hU ↦ hconj₂ (φ z) (φ w) x hx fun τ hτ ↦ unrescaled_tube_mem hμ hU hτ⟩⟩
  · intro t s x hx hTx; simpa only [hT_eq, rescaledNonlinearEvol_apply, φ, hφψ] using
      hconj₁ (ψ t) (ψ s) x hx (by simpa only [hT_eq] using hTx)
  · intro t s x hx hU; simpa only [hT_eq, rescaledNonlinearEvol_apply, φ, hφψ] using
      hconj₂ (ψ t) (ψ s) x hx fun z hz ↦ rescaled_tube_mem hμ hU hz

end LocalContDiffEquiv

/-! ### 4. Positive and negative witnesses -/

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Positive `[Nontrivial]` witness: the zero nonlinearity is $C^k$-Carathéodory on `E`. -/
theorem isCaratheodoryContDiff_zero (k : ℕ) :
    IsCaratheodoryContDiff k (fun _ (_ : E) ↦ (0 : E)) := by
  refine ⟨fun _ ↦ aestronglyMeasurable_const, Eventually.of_forall fun _ ↦ contDiff_const,
    fun j _ K _ ↦ ?_⟩
  have hconst : (fun _ : ℝ ↦ sSup ((fun x : E ↦ ‖iteratedFDeriv ℝ j (fun _ : E ↦ (0 : E)) x‖) ''
      K)) = fun _ ↦ 0 := by
    ext t; rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · simp
    · rw [(by ext y; exact ⟨by rintro ⟨_, _, rfl⟩; simp, by rintro rfl; exact ⟨x₀, hx₀, by simp⟩⟩ :
          (fun x : E ↦ ‖iteratedFDeriv ℝ j (fun _ : E ↦ (0 : E)) x‖) '' K = {0}), csSup_singleton]
  rw [hconst]; exact locallyIntegrable_zero

/-- Negative `[Nontrivial]` witness: for $v_0 \ne 0$, $f(t, x) = \|x\| v_0$ fails
`IsCaratheodoryContDiff 1` since $x \mapsto \|x\| v_0$ is not differentiable at $0$. -/
theorem not_isCaratheodoryContDiff_norm_smul {v₀ : E} (hv₀ : v₀ ≠ 0) :
    ¬ IsCaratheodoryContDiff 1 (fun (_ : ℝ) (x : E) ↦ ‖x‖ • v₀) := by
  intro hf; obtain ⟨_, ht⟩ := hf.ae_contDiff.exists
  have hdiff : DifferentiableAt ℝ (fun x : E ↦ ‖x‖ • v₀) 0 := (ht.differentiable one_ne_zero) 0
  set u : E := ‖v₀‖⁻¹ • v₀
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)]
  have hcomp : DifferentiableAt ℝ (fun s : ℝ ↦ |s| • v₀) 0 :=
    ((hdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 ((hasDerivAt_id (0 : ℝ)).smul_const u)
      (zero_smul ℝ u).symm).differentiableAt).congr_of_eventuallyEq (Eventually.of_forall fun s ↦
        by change |s| • v₀ = ‖s • u‖ • v₀; rw [norm_smul, Real.norm_eq_abs, hu_norm, mul_one])
  set d := deriv (fun s : ℝ ↦ |s| • v₀) 0
  have hpos : d = v₀ := by
    refine tendsto_nhds_unique (by simpa only [slope_def_module, zero_add] using
      hcomp.hasDerivAt.tendsto_slope_zero_right) (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp [abs_of_pos ht, smul_smul, inv_mul_cancel₀ ht.ne']
  have hneg : d = -v₀ := by
    refine tendsto_nhds_unique (by simpa only [slope_def_module, zero_add] using
      hcomp.hasDerivAt.tendsto_slope_zero_left) (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
    simp [abs_of_neg ht, smul_smul, inv_mul_cancel₀ ht.ne]
  have hv2 : (2 : ℝ) • v₀ = 0 := by rw [two_smul]; nth_rw 1 [← hpos]; rw [hneg, neg_add_cancel]
  exact hv₀ ((smul_eq_zero.mp hv2).resolve_left (by norm_num))

/-- Existential negative `[Nontrivial]` witness for `IsCaratheodoryContDiff 1`. -/
theorem exists_not_isCaratheodoryContDiff [Nontrivial E] :
    ∃ f : ℝ → E → E, ¬ IsCaratheodoryContDiff 1 f :=
  let ⟨v₀, hv₀⟩ := exists_ne (0 : E); ⟨fun _ x ↦ ‖x‖ • v₀, not_isCaratheodoryContDiff_norm_smul hv₀⟩

/-- Positive `[Nontrivial]` witness: for $\mu > 0$ with $\mu' \ge 0$ a.e., the zero nonlinearity
belongs to `MemCaratheodoryClass μ k`. -/
theorem memCaratheodoryClass_zero {μ : ℝ → ℝ} (hμ_pos : ∀ t, 0 < μ t)
    (hμ_deriv : ∀ᵐ t ∂volume, 0 ≤ deriv μ t) (k : ℕ) :
    MemCaratheodoryClass μ k (fun _ (_ : E) ↦ (0 : E)) := by
  refine ⟨isCaratheodoryContDiff_zero k, fun _ ↦ rfl, fun _ ↦ by simp, 1, one_pos, ?_⟩
  filter_upwards [hμ_deriv] with t ht x j _; simp [div_nonneg ht (hμ_pos t).le]

/-- Negative `[Nontrivial]` witness: a nonzero constant map is not in `MemCaratheodoryClass μ k`. -/
theorem not_memCaratheodoryClass_const {μ : ℝ → ℝ} (k : ℕ) {v₀ : E} (hv₀ : v₀ ≠ 0) :
    ¬ MemCaratheodoryClass μ k (fun _ (_ : E) ↦ v₀) := fun h ↦ hv₀ (h.apply_zero 0)

/-- Existential negative `[Nontrivial]` witness for `MemCaratheodoryClass μ k`. -/
theorem exists_not_memCaratheodoryClass [Nontrivial E] (μ : ℝ → ℝ) (k : ℕ) :
    ∃ f : ℝ → E → E, ¬ MemCaratheodoryClass μ k f :=
  let ⟨v₀, hv₀⟩ := exists_ne (0 : E); ⟨fun _ _ ↦ v₀, not_memCaratheodoryClass_const k hv₀⟩

/-- Positive `[Nontrivial]` witness: `expContractionEvol` is a mild flow for $f = 0$. -/
theorem isMildCaratheodoryFlow_expContractionEvol :
    IsMildCaratheodoryFlow (expContractionEvol (X := E)) (fun _ _ ↦ 0)
      (fun t s x ↦ expContractionEvol t s x) :=
  ⟨isInvertibleWholeLineEvol_expContractionEvol.isNonlinearWholeLineEvol,
    fun _ _ _ ↦ ⟨by simp only [map_zero]; exact IntervalIntegrable.zero, by simp⟩⟩

/-- Negative `[Nontrivial]` witness: on nontrivial `E`, `fun _ _ x ↦ x` is not a mild Carathéodory
flow for `(expContractionEvol, 0)`. -/
theorem not_isMildCaratheodoryFlow_id [Nontrivial E] :
    ¬ IsMildCaratheodoryFlow (expContractionEvol (X := E)) (fun _ _ ↦ 0) (fun _ _ x ↦ x) := by
  intro h; obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  have heq := h.eq_add_intervalIntegral 1 0 v₀
  simp only [map_zero, intervalIntegral.integral_zero, add_zero, expContractionEvol_apply,
    sub_zero] at heq
  have h1 : (Real.exp (-1) - 1) • v₀ = 0 := by rw [sub_smul, one_smul, ← heq, sub_self]
  exact hv₀ ((smul_eq_zero.mp h1).resolve_left
    (sub_ne_zero.mpr (by linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)])))

/-- Positive `[Nontrivial]` witness: `expContractionEvol` is locally $C^\ell$-equivalent to self. -/
theorem areLocallyContDiffEquiv_expContractionEvol (ℓ : ℕ) :
    AreLocallyContDiffEquiv ℓ (expContractionEvol (X := E))
      (fun t s x ↦ expContractionEvol t s x) := AreLocallyContDiffEquiv.refl ℓ _

/-- Negative `[Nontrivial]` witness: on nontrivial `E`, `expContractionEvol` and
`fun _ _ ↦ ContinuousLinearMap.id ℝ E` are NOT `AreLocallyContDiffEquiv 0`. -/
theorem not_areLocallyContDiffEquiv_expContractionEvol_id [Nontrivial E] :
    ¬ AreLocallyContDiffEquiv 0 (expContractionEvol (X := E))
      (fun _ _ x ↦ ContinuousLinearMap.id ℝ E x) := by
  rintro ⟨_, _, r, r', H₁, H₂, -, -, hr, -, hr', -, -, -, -, -, -, -, -, -, hinv₁, -, hconj₁, -,
    hlim₁, hlim₂⟩
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E); obtain ⟨δ₂, hδ₂, hH₂_lt⟩ := hlim₂ r hr
  have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
  set c : ℝ := min (r' / 2) (δ₂ / 2)
  have hc_pos : 0 < c := lt_min (half_pos hr') (half_pos hδ₂)
  set y : E := (c / ‖v₀‖) • v₀
  have hy_norm : ‖y‖ = c := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hc_pos.le hv₀_pos.le),
      div_mul_cancel₀ _ hv₀_pos.ne']
  have hy_ball : y ∈ Metric.ball (0 : E) r' :=
    mem_ball_zero_iff.mpr (hy_norm ▸ (min_le_left _ _).trans_lt (half_lt_self hr'))
  have hH₂_ball : H₂ 0 y ∈ Metric.ball (0 : E) r :=
    mem_ball_zero_iff.mpr (hH₂_lt 0 y hy_ball
      (hy_norm ▸ (min_le_right _ _).trans_lt (half_lt_self hδ₂)))
  obtain ⟨δ₁, hδ₁, hH₁_lt⟩ := hlim₁ (‖y‖ / 2) (half_pos (hy_norm ▸ hc_pos))
  obtain ⟨t, ht0, ht_lt⟩ : ∃ t : ℝ, 0 ≤ t ∧ Real.exp (-t) * ‖H₂ 0 y‖ < min r δ₁ := by
    have htend : Tendsto (fun t : ℝ ↦ Real.exp (-t) * ‖H₂ 0 y‖) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).mul_const ‖H₂ 0 y‖
    obtain ⟨T, hT⟩ := (htend.eventually (gt_mem_nhds (lt_min hr hδ₁))).exists_forall_of_atTop
    exact ⟨max T 0, le_max_right _ _, hT _ (le_max_left _ _)⟩
  have htube : ∀ τ ∈ uIcc 0 t, expContractionEvol τ 0 (H₂ 0 y) ∈ Metric.ball (0 : E) r := by
    intro τ hτ; have hτ0 : 0 ≤ τ := (uIcc_of_le ht0 ▸ hτ).1
    rw [mem_ball_zero_iff, expContractionEvol_apply, sub_zero, norm_smul,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by linarith))
      (norm_nonneg _)).trans_lt (by rw [one_mul]; simpa [mem_ball_zero_iff] using hH₂_ball)
  have hT_norm : ‖expContractionEvol t 0 (H₂ 0 y)‖ < min r δ₁ := by
    simpa [expContractionEvol_apply, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] using ht_lt
  have hbound : ‖y‖ < ‖y‖ / 2 := by
    calc ‖y‖ = ‖H₁ t (expContractionEvol t 0 (H₂ 0 y))‖ := by
            rw [hconj₁ t 0 (H₂ 0 y) hH₂_ball htube]; dsimp only [ContinuousLinearMap.id_apply]
            rw [hinv₁ 0 y hy_ball hH₂_ball]
      _ < ‖y‖ / 2 := hH₁_lt t _ (mem_ball_zero_iff.mpr (hT_norm.trans_le (min_le_left _ _)))
            (hT_norm.trans_le (min_le_right _ _))
  linarith [hy_norm ▸ hc_pos]

/-- Symmetric negative `[Nontrivial]` witness: `fun _ _ ↦ ContinuousLinearMap.id ℝ E` and
`expContractionEvol` are NOT `AreLocallyContDiffEquiv 0`. -/
theorem not_areLocallyContDiffEquiv_id_expContractionEvol [Nontrivial E] :
    ¬ AreLocallyContDiffEquiv 0 (fun _ _ ↦ ContinuousLinearMap.id ℝ E)
      (fun t s x ↦ expContractionEvol t s x) :=
  fun h ↦ not_areLocallyContDiffEquiv_expContractionEvol_id h.symm

end Witnesses

end Dynamics
