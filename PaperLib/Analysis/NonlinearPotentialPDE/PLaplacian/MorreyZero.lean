module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Sobolev.W1p.Extension
public import TauCeti.Analysis.Sobolev.W1p.HolderEmbedding

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Morrey Embedding on `W^{1,p}_0`, `L^q` to `L^∞` Convergence, and Lipschitz Pre-Compactness

This module establishes the supercritical (`p > n`) Morrey embedding for zero-boundary Sobolev
functions `W^{1,p}_0(Ω, m)` via zero extension to the whole space, proves explicit `p`-uniform
Morrey Hölder and `L^∞` bounds as `p → ∞`, establishes `L^q(Ω) → L^∞(Ω)` norm convergence for
continuous functions on bounded open domains, and proves Arzelà–Ascoli uniform pre-compactness
with Lipschitz limit regularity for families of Hölder functions with exponents tending to `1` and
for sequences in `W^{1,p_k}_0(Ω, m)` as `p_k → ∞`.

## Main declarations

* `TauCeti.PDE.W1p0.morreyRep`, `TauCeti.PDE.W1p0.morreyRep_def`,
  `TauCeti.PDE.W1p0.continuous_morreyRep`, `TauCeti.PDE.W1p0.value_ae_eq_morreyRep`,
  `TauCeti.PDE.W1p0.morreyRep_eq_zero_of_notMem`, `TauCeti.PDE.W1p0.morreyRep_zero`,
  `TauCeti.PDE.W1p0.morreyRep_add`, `TauCeti.PDE.W1p0.morreyRep_smul`,
  `TauCeti.PDE.W1p0.morreyRep_neg`.
* `TauCeti.PDE.morreyConst`, `TauCeti.PDE.morreyConst_def`,
  `TauCeti.PDE.W1p0.holderWith_morreyRep`, `TauCeti.PDE.W1p0.abs_morreyRep_sub_le`,
  `TauCeti.PDE.morreyUniformConst`, `TauCeti.PDE.morreyUniformConst_def`,
  `TauCeti.PDE.morreyConst_le_morreyUniformConst`, `TauCeti.PDE.W1p0.abs_morreyRep_le_infDist`,
  `TauCeti.PDE.W1p0.abs_morreyRep_le_diam`,
  `TauCeti.PDE.W1p0.abs_morreyRep_le_uniform_diam`.
* `TauCeti.PDE.eLpNorm_le_mul_sSup`, `TauCeti.PDE.tendsto_eLpNorm_toReal_atTop`.
* `TauCeti.PDE.exists_subseq_tendstoUniformlyOn_lipschitz_of_holder`,
  `TauCeti.PDE.W1p0.exists_subseq_tendstoUniformlyOn_lipschitz`.
* `TauCeti.PDE.unitIntervalBallR1`, `TauCeti.PDE.exists_w1p0_morreyRep_witness_unitIntervalBallR1`.
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory Metric Module Set TopologicalSpace
open scoped BoundedContinuousFunction Distributions ENNReal NNReal Topology

namespace TauCeti.PDE

/-! ### 1. Canonical Morrey representative on `W^{1,p}_0(Ω, m)` -/

section MorreyZeroRep

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {m : Measure E} [m.IsAddHaarMeasure]
  {Ω : Opens E} {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]

/-- The canonical continuous Morrey representative of `u ∈ W^{1,p}_0(Ω, m)` in the supercritical
regime `finrank ℝ E < p`, obtained by taking the whole-space Morrey representative of the
zero-extension `W1p0.extendByZeroL le_top u`. -/
def W1p0.morreyRep (hp : (finrank ℝ E : ℝ≥0) < p) (u : W1p0 m Ω (p : ℝ≥0∞)) : E → ℝ :=
  W1p.morreyRepresentative (W1p0.extendByZeroL le_top u : W1p m ⊤ (p : ℝ≥0∞)) hp

/-- Definitional unfolding of `W1p0.morreyRep`. -/
theorem W1p0.morreyRep_def (hp : (finrank ℝ E : ℝ≥0) < p) (u : W1p0 m Ω (p : ℝ≥0∞)) :
    W1p0.morreyRep hp u =
      W1p.morreyRepresentative (W1p0.extendByZeroL le_top u : W1p m ⊤ (p : ℝ≥0∞)) hp := by
  rfl

/-- The canonical Morrey representative of `u ∈ W^{1,p}_0(Ω, m)` is continuous on all of `E`. -/
theorem W1p0.continuous_morreyRep (hp : (finrank ℝ E : ℝ≥0) < p) (u : W1p0 m Ω (p : ℝ≥0∞)) :
    Continuous (W1p0.morreyRep hp u) :=
  W1p.continuous_morreyRepresentative _ hp

/-- The canonical Morrey representative of `u ∈ W^{1,p}_0(Ω, m)` agrees almost everywhere on `Ω`
with the Sobolev value `W1p.value u`. -/
theorem W1p0.value_ae_eq_morreyRep (hp : (finrank ℝ E : ℝ≥0) < p) (u : W1p0 m Ω (p : ℝ≥0∞)) :
    W1p.value (u : W1p m Ω (p : ℝ≥0∞)) =ᵐ[m.restrict (Ω : Set E)] W1p0.morreyRep hp u := by
  have hrep : W1p.value (W1p0.extendByZeroL le_top u : W1p m ⊤ (p : ℝ≥0∞))
      =ᵐ[m.restrict (Ω : Set E)] W1p0.morreyRep hp u :=
    (W1p.value_ae_eq_morreyRepresentative _ hp).filter_mono (ae_mono Measure.restrict_le_self)
  have hval : W1p.value (W1p0.extendByZeroL le_top u : W1p m ⊤ (p : ℝ≥0∞))
      =ᵐ[m.restrict (Ω : Set E)] W1p.value (u : W1p m Ω (p : ℝ≥0∞)) := by
    rw [W1p0.value_extendByZeroL]
    exact coeFn_extendByZeroLpₗᵢ_restrict ℝ Ω.isOpen.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr (le_top : Ω ≤ ⊤)) (W1p.value (u : W1p m Ω (p : ℝ≥0∞)))
  exact hval.symm.trans hrep

/-- The Morrey representative of an embedded test function equals the test function everywhere. -/
private lemma morreyRep_ofTestFunctionₗ (hp : (finrank ℝ E : ℝ≥0) < p) (φ : 𝓓(Ω, ℝ)) :
    W1p0.morreyRep hp
      (⟨W1p.ofTestFunctionₗ m Ω (p : ℝ≥0∞) φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩ :
        W1p0 m Ω (p : ℝ≥0∞)) = (φ : E → ℝ) := by
  set uφ : W1p0 m Ω (p : ℝ≥0∞) :=
    ⟨W1p.ofTestFunctionₗ m Ω (p : ℝ≥0∞) φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
  refine (Continuous.ae_eq_iff_eq m (W1p0.continuous_morreyRep hp uφ) φ.contDiff.continuous).1 ?_
  have hext : (W1p0.extendByZeroL le_top uφ : W1p m ⊤ (p : ℝ≥0∞)) =
      W1p.ofTestFunctionₗ m ⊤ (p : ℝ≥0∞) (TestFunction.monoCLM ℝ φ) := by
    apply Subtype.ext
    simpa only [W1p0.coe_extendByZeroL] using
      Sobolev1JetLp.extendByZeroₗᵢ_ofTestFunctionₗ (mu := m) (p := (p : ℝ≥0∞))
        (le_top : Ω ≤ ⊤) φ
  have hmono : ((TestFunction.monoCLM ℝ φ : 𝓓((⊤ : Opens E), ℝ)) : E → ℝ) = (φ : E → ℝ) := by
    ext x
    rw [TestFunction.monoCLM_apply]
    simp
  refine (W1p.value_ae_eq_morreyRepresentative _ hp).symm.trans ?_
  rw [hext]
  filter_upwards [W1p.value_ofTestFunctionₗ_top_ae (mu := m) (p := (p : ℝ≥0∞))
    (TestFunction.monoCLM ℝ φ)] with x hx
  rw [hx, hmono]

/-- The canonical Morrey representative of any `u ∈ W^{1,p}_0(Ω, m)` vanishes at every point
outside `Ω`, including every boundary point `x ∈ frontier Ω`. -/
theorem W1p0.morreyRep_eq_zero_of_notMem (hp : (finrank ℝ E : ℝ≥0) < p)
    (u : W1p0 m Ω (p : ℝ≥0∞)) {x : E} (hx : x ∉ (Ω : Set E)) :
    W1p0.morreyRep hp u x = 0 := by
  have hu_mem : (u : W1p m Ω (p : ℝ≥0∞)) ∈
      closure (Set.range (W1p.ofTestFunctionₗ m Ω (p : ℝ≥0∞))) := by
    rw [← coe_w1p0Submodule]; exact u.property
  obtain ⟨v, hv_mem, hv_lim⟩ := mem_closure_iff_seq_limit.1 hu_mem
  choose φ hφ using hv_mem
  let uφ : ℕ → W1p0 m Ω (p : ℝ≥0∞) := fun k ↦
    ⟨W1p.ofTestFunctionₗ m Ω (p : ℝ≥0∞) (φ k), W1p.ofTestFunctionₗ_mem_w1p0Submodule (φ k)⟩
  have huφ_lim : Tendsto uφ atTop (𝓝 u) :=
    tendsto_subtype_rng.2 (hv_lim.congr fun k ↦ (hφ k).symm)
  let evalF : W1p m ⊤ (p : ℝ≥0∞) →L[ℝ] ℝ :=
    (HolderSpace.evalCLM x).comp (W1p.morreyEmbedding (mu := m) hp)
  have hext_lim : Tendsto (fun k ↦ (W1p0.extendByZeroL le_top (uφ k) : W1p m ⊤ (p : ℝ≥0∞)))
      atTop (𝓝 (W1p0.extendByZeroL le_top u : W1p m ⊤ (p : ℝ≥0∞))) :=
    (continuous_subtypeVal.tendsto _).comp
      (((W1p0.extendByZeroL (mu := m) (p := (p : ℝ≥0∞)) (le_top : Ω ≤ ⊤)).continuous.tendsto u).comp
        huφ_lim)
  have hpt : Tendsto (fun k ↦ W1p0.morreyRep hp (uφ k) x) atTop (𝓝 (W1p0.morreyRep hp u x)) := by
    have h := (evalF.continuous.tendsto _).comp hext_lim
    simpa only [Function.comp_def, evalF, ContinuousLinearMap.comp_apply, HolderSpace.evalCLM_apply,
      W1p.morreyEmbedding_apply_apply, W1p0.morreyRep_def] using h
  have hzero : ∀ k, W1p0.morreyRep hp (uφ k) x = 0 := fun k ↦ by
    rw [morreyRep_ofTestFunctionₗ]
    by_contra hne
    exact hx ((φ k).tsupport_subset (subset_tsupport _ hne))
  exact tendsto_nhds_unique hpt (by simpa only [hzero] using tendsto_const_nhds)

@[simp]
theorem W1p0.morreyRep_zero (hp : (finrank ℝ E : ℝ≥0) < p) :
    W1p0.morreyRep hp (0 : W1p0 m Ω (p : ℝ≥0∞)) = 0 := by
  rw [W1p0.morreyRep_def, map_zero]
  exact W1p.morreyRepresentative_zero hp

@[simp]
theorem W1p0.morreyRep_add (hp : (finrank ℝ E : ℝ≥0) < p) (u v : W1p0 m Ω (p : ℝ≥0∞)) :
    W1p0.morreyRep hp (u + v) = W1p0.morreyRep hp u + W1p0.morreyRep hp v := by
  rw [W1p0.morreyRep_def, map_add]
  exact W1p.morreyRepresentative_add hp _ _

@[simp]
theorem W1p0.morreyRep_smul (hp : (finrank ℝ E : ℝ≥0) < p) (c : ℝ)
    (u : W1p0 m Ω (p : ℝ≥0∞)) :
    W1p0.morreyRep hp (c • u) = c • W1p0.morreyRep hp u := by
  rw [W1p0.morreyRep_def, map_smul]
  exact W1p.morreyRepresentative_smul hp c _

@[simp]
theorem W1p0.morreyRep_neg (hp : (finrank ℝ E : ℝ≥0) < p) (u : W1p0 m Ω (p : ℝ≥0∞)) :
    W1p0.morreyRep hp (-u) = -W1p0.morreyRep hp u := by
  rw [← neg_one_smul ℝ u, W1p0.morreyRep_smul, neg_one_smul]

end MorreyZeroRep

/-! ### 2. Explicit `p`-uniform Morrey Hölder and `L^∞` bounds -/

section MorreyConstDefs

/-- The explicit Morrey Hölder constant matching `TauCeti.W1p.holderWith_morreyRepresentative`:
`2^(n+1) / (n ω) * (n ω (p - 1) / (p - n))^(1 - 1/p) * 2^(1 - n/p)` where `n = finrank ℝ E` and
`ω = m.real (ball 0 1)`. -/
def morreyConst (E : Type*) [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m : Measure E) (p : ℝ≥0) : ℝ≥0 :=
  Real.toNNReal (2 ^ (finrank ℝ E + 1) / (finrank ℝ E * m.real (ball (0 : E) 1)) *
    (finrank ℝ E * m.real (ball (0 : E) 1) * (p - 1) / (p - finrank ℝ E)) ^ (1 - 1 / (p : ℝ)) *
      2 ^ (1 - finrank ℝ E / (p : ℝ)))

/-- An explicit `p`-independent upper bound on `morreyConst E m p` valid for all `p ≥ p₀ > n`. -/
def morreyUniformConst (E : Type*) [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (m : Measure E) (p₀ : ℝ≥0) : ℝ≥0 :=
  Real.toNNReal (2 ^ (finrank ℝ E + 2) / (finrank ℝ E * m.real (ball (0 : E) 1)) *
    max 1 (finrank ℝ E * m.real (ball (0 : E) 1) * (p₀ - 1) / (p₀ - finrank ℝ E)))

/-- Definitional unfolding of `morreyConst`. -/
theorem morreyConst_def {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (m : Measure E) (p : ℝ≥0) :
    morreyConst E m p =
      Real.toNNReal (2 ^ (finrank ℝ E + 1) / (finrank ℝ E * m.real (ball (0 : E) 1)) *
        (finrank ℝ E * m.real (ball (0 : E) 1) * (p - 1) / (p - finrank ℝ E)) ^ (1 - 1 / (p : ℝ)) *
          2 ^ (1 - finrank ℝ E / (p : ℝ))) := by
  rfl

/-- Definitional unfolding of `morreyUniformConst`. -/
theorem morreyUniformConst_def {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (m : Measure E) (p₀ : ℝ≥0) :
    morreyUniformConst E m p₀ =
      Real.toNNReal (2 ^ (finrank ℝ E + 2) / (finrank ℝ E * m.real (ball (0 : E) 1)) *
        max 1 (finrank ℝ E * m.real (ball (0 : E) 1) * (p₀ - 1) / (p₀ - finrank ℝ E))) := by
  rfl

end MorreyConstDefs

section MorreyUniformBounds

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {m : Measure E} [m.IsAddHaarMeasure]

omit [BorelSpace E] in
/-- The Morrey constant `morreyConst E m p` is bounded uniformly for all `p ≥ p₀ > finrank ℝ E`
by `morreyUniformConst E m p₀`. -/
theorem morreyConst_le_morreyUniformConst {p₀ p : ℝ≥0}
    (hp₀ : (finrank ℝ E : ℝ≥0) < p₀) (hp₀p : p₀ ≤ p) :
    morreyConst E m p ≤ morreyUniformConst E m p₀ := by
  rw [morreyConst_def, morreyUniformConst_def]
  apply Real.toNNReal_le_toNNReal
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp [finrank_zero_of_subsingleton]
  set n : ℕ := finrank ℝ E
  set ω : ℝ := m.real (ball (0 : E) 1)
  have hn_pos : (1 : ℝ) ≤ n := by exact_mod_cast (Module.finrank_pos (R := ℝ) (M := E))
  have hω_pos : 0 < ω :=
    ENNReal.toReal_pos (measure_ball_pos m 0 one_pos).ne' measure_ball_lt_top.ne
  have hnω_pos : 0 < (n : ℝ) * ω := by positivity
  have hp₀_gt : (n : ℝ) < p₀ := by exact_mod_cast hp₀
  have hp₀p_r : (p₀ : ℝ) ≤ p := by exact_mod_cast hp₀p
  have hp_gt : (n : ℝ) < p := hp₀_gt.trans_le hp₀p_r
  have hp_pos : (0 : ℝ) < p := by linarith
  have h1p_nonneg : 0 ≤ 1 - 1 / (p : ℝ) := by
    have : 1 / (p : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) hp_pos.le
    linarith
  have h1p_le : 1 - 1 / (p : ℝ) ≤ 1 := by
    have : 0 ≤ 1 / (p : ℝ) := by positivity
    linarith
  have hratio : ((p : ℝ) - 1) / ((p : ℝ) - n) ≤ ((p₀ : ℝ) - 1) / ((p₀ : ℝ) - n) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have hdiff : ((p₀ : ℝ) - 1) * ((p : ℝ) - n) - ((p : ℝ) - 1) * ((p₀ : ℝ) - n) =
        ((n : ℝ) - 1) * ((p : ℝ) - p₀) := by ring
    nlinarith
  have hK_le : (n : ℝ) * ω * ((p : ℝ) - 1) / ((p : ℝ) - n) ≤
      (n : ℝ) * ω * ((p₀ : ℝ) - 1) / ((p₀ : ℝ) - n) := by
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hratio hnω_pos.le
  have hK_nonneg : 0 ≤ (n : ℝ) * ω * ((p : ℝ) - 1) / ((p : ℝ) - n) :=
    div_nonneg (mul_nonneg hnω_pos.le (by linarith)) (by linarith)
  set M : ℝ := max 1 ((n : ℝ) * ω * ((p₀ : ℝ) - 1) / ((p₀ : ℝ) - n))
  have hM_ge1 : 1 ≤ M := le_max_left _ _
  have hK_le_M : (n : ℝ) * ω * ((p : ℝ) - 1) / ((p : ℝ) - n) ≤ M :=
    hK_le.trans (le_max_right _ _)
  have hpow1 : ((n : ℝ) * ω * ((p : ℝ) - 1) / ((p : ℝ) - n)) ^ (1 - 1 / (p : ℝ)) ≤ M :=
    (Real.rpow_le_rpow hK_nonneg hK_le_M h1p_nonneg).trans <|
      (Real.rpow_le_rpow_of_exponent_le hM_ge1 h1p_le).trans_eq (Real.rpow_one M)
  have hpow2 : (2 : ℝ) ^ (1 - (n : ℝ) / (p : ℝ)) ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
      have : 0 ≤ (n : ℝ) / (p : ℝ) := by positivity
      linarith)).trans_eq (Real.rpow_one 2)
  have hpref_nonneg : 0 ≤ (2 : ℝ) ^ (n + 1) / ((n : ℝ) * ω) := by positivity
  calc
    (2 : ℝ) ^ (n + 1) / ((n : ℝ) * ω) *
        ((n : ℝ) * ω * ((p : ℝ) - 1) / ((p : ℝ) - n)) ^ (1 - 1 / (p : ℝ)) *
        (2 : ℝ) ^ (1 - (n : ℝ) / (p : ℝ))
      ≤ (2 : ℝ) ^ (n + 1) / ((n : ℝ) * ω) * M * 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpow1 hpref_nonneg) hpow2
          (Real.rpow_nonneg (by norm_num) _) (mul_nonneg hpref_nonneg (zero_le_one.trans hM_ge1))
    _ = (2 : ℝ) ^ (n + 2) / ((n : ℝ) * ω) * M := by
        rw [show n + 2 = (n + 1) + 1 from rfl, pow_succ]
        ring

section DomainBounds

variable {Ω : Opens E} {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]

/-- Global Morrey Hölder estimate for `W1p0.morreyRep hp u` with constant
`morreyConst E m p * ‖W1p.gradient u‖₊` and exponent `1 - finrank ℝ E / p`. -/
theorem W1p0.holderWith_morreyRep (hp : (finrank ℝ E : ℝ≥0) < p) (u : W1p0 m Ω (p : ℝ≥0∞)) :
    HolderWith (morreyConst E m p * ‖W1p.gradient (u : W1p m Ω (p : ℝ≥0∞))‖₊)
      (1 - finrank ℝ E / p) (W1p0.morreyRep hp u) := by
  have hgrad : ‖W1p.gradient (W1p0.extendByZeroL le_top u : W1p m ⊤ (p : ℝ≥0∞))‖₊ =
      ‖W1p.gradient (u : W1p m Ω (p : ℝ≥0∞))‖₊ := by
    apply NNReal.eq
    simpa only [coe_nnNorm] using
      W1p0.norm_gradient_extendByZeroL (mu := m) (p := (p : ℝ≥0∞)) (le_top : Ω ≤ ⊤) u
  have h := W1p.holderWith_morreyRepresentative
    (W1p0.extendByZeroL le_top u : W1p m ⊤ (p : ℝ≥0∞)) hp
  rw [hgrad] at h
  exact h

/-- Pointwise Morrey Hölder increment inequality for `W1p0.morreyRep hp u`. -/
theorem W1p0.abs_morreyRep_sub_le (hp : (finrank ℝ E : ℝ≥0) < p)
    (u : W1p0 m Ω (p : ℝ≥0∞)) (x y : E) :
    |W1p0.morreyRep hp u x - W1p0.morreyRep hp u y| ≤
      (morreyConst E m p : ℝ) * ‖W1p.gradient (u : W1p m Ω (p : ℝ≥0∞))‖ *
        ‖x - y‖ ^ (1 - (finrank ℝ E : ℝ) / (p : ℝ)) := by
  have h := (W1p0.holderWith_morreyRep hp u).dist_le_of_le (le_refl (dist x y))
  have hα : ((1 - (finrank ℝ E : ℝ≥0) / p : ℝ≥0) : ℝ) = 1 - (finrank ℝ E : ℝ) / (p : ℝ) := by
    have hdiv : (finrank ℝ E : ℝ≥0) / p ≤ 1 := (div_le_one (zero_le.trans_lt hp)).2 hp.le
    rw [NNReal.coe_sub hdiv, NNReal.coe_one, NNReal.coe_div, NNReal.coe_natCast]
  simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs, NNReal.coe_mul, coe_nnNorm, hα] using h

/-- Positivity of the Morrey Hölder exponent `1 - n / p` when `n < p`. -/
private lemma morreyExp_pos {n : ℕ} {p : ℝ≥0} (hp : (n : ℝ≥0) < p) :
    0 < 1 - (n : ℝ) / (p : ℝ) := by
  have hpn : (n : ℝ) < p := by exact_mod_cast hp
  exact sub_pos.mpr ((div_lt_one ((Nat.cast_nonneg n).trans_lt hpn)).2 hpn)

/-- Pointwise `L^∞` bound controlled by the distance to `Ωᶜ`: for every `x ∈ E`,
`|morreyRep u x| ≤ morreyConst * ‖∇u‖_{L^p} * infDist x Ωᶜ ^ (1 - n / p)`. -/
theorem W1p0.abs_morreyRep_le_infDist (hp : (finrank ℝ E : ℝ≥0) < p)
    (hne : ((Ω : Set E)ᶜ).Nonempty) (u : W1p0 m Ω (p : ℝ≥0∞)) (x : E) :
    |W1p0.morreyRep hp u x| ≤
      (morreyConst E m p : ℝ) * ‖W1p.gradient (u : W1p m Ω (p : ℝ≥0∞))‖ *
        Metric.infDist x (Ω : Set E)ᶜ ^ (1 - (finrank ℝ E : ℝ) / (p : ℝ)) := by
  have hα_pos : 0 < 1 - (finrank ℝ E : ℝ) / (p : ℝ) := morreyExp_pos hp
  have hbound : ∀ y ∈ (Ω : Set E)ᶜ, |W1p0.morreyRep hp u x| ≤
      (morreyConst E m p : ℝ) * ‖W1p.gradient (u : W1p m Ω (p : ℝ≥0∞))‖ *
        dist x y ^ (1 - (finrank ℝ E : ℝ) / (p : ℝ)) := fun y hy ↦ by
    have h := W1p0.abs_morreyRep_sub_le hp u x y
    rw [W1p0.morreyRep_eq_zero_of_notMem hp u hy, sub_zero, ← dist_eq_norm] at h
    exact h
  have hseq : ∀ k : ℕ, ∃ y ∈ (Ω : Set E)ᶜ,
      dist x y < Metric.infDist x (Ω : Set E)ᶜ + 1 / (k + 1 : ℝ) := fun k ↦
    (Metric.infDist_lt_iff hne).1 (by
      have hpos : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
      linarith)
  choose y hy_mem hy_dist using hseq
  have hlim_dist : Tendsto (fun k : ℕ ↦ dist x (y k)) atTop
      (𝓝 (Metric.infDist x (Ω : Set E)ᶜ)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun k ↦ Metric.infDist_le_dist_of_mem (hy_mem k))
      (fun k ↦ (hy_dist k).le)
    simpa only [add_zero] using
      tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hlim_rhs : Tendsto (fun k : ℕ ↦
      (morreyConst E m p : ℝ) * ‖W1p.gradient (u : W1p m Ω (p : ℝ≥0∞))‖ *
        dist x (y k) ^ (1 - (finrank ℝ E : ℝ) / (p : ℝ)))
      atTop (𝓝 ((morreyConst E m p : ℝ) * ‖W1p.gradient (u : W1p m Ω (p : ℝ≥0∞))‖ *
        Metric.infDist x (Ω : Set E)ᶜ ^ (1 - (finrank ℝ E : ℝ) / (p : ℝ)))) :=
    tendsto_const_nhds.mul ((Real.continuous_rpow_const hα_pos.le).tendsto _ |>.comp hlim_dist)
  exact ge_of_tendsto' hlim_rhs fun k ↦ hbound (y k) (hy_mem k)

omit [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- On a bounded open set `Ω` in a nontrivial space `E`, `infDist x Ωᶜ ≤ diam Ω` for `x ∈ Ω`. -/
private lemma infDist_compl_le_diam [Nontrivial E] (hΩ : IsBounded (Ω : Set E))
    {x : E} (hx : x ∈ (Ω : Set E)) :
    Metric.infDist x (Ω : Set E)ᶜ ≤ Metric.diam (Ω : Set E) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
  set u : E := ‖v‖⁻¹ • v
  have hun : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hvn.ne']
  have hray_not_sub : ¬ ∀ t : ℝ, 0 ≤ t → x + t • u ∈ (Ω : Set E) := by
    intro hall
    obtain ⟨R, hR⟩ := hΩ.subset_ball x
    have hmem := hall (max R 0 + 1) (by positivity)
    have hlt : dist (x + (max R 0 + 1) • u) x < R := hR hmem
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
      hun, mul_one] at hlt
    linarith [le_max_left R 0]
  push Not at hray_not_sub
  obtain ⟨T, hT0, hTnot⟩ := hray_not_sub
  set S : Set ℝ := {t : ℝ | 0 ≤ t ∧ x + t • u ∉ (Ω : Set E)}
  have hS_ne : S.Nonempty := ⟨T, hT0, hTnot⟩
  have hS_bdd : BddBelow S := ⟨0, fun t ht ↦ ht.1⟩
  set t₀ : ℝ := sInf S
  have ht₀_nonneg : 0 ≤ t₀ := le_csInf hS_ne fun t ht ↦ ht.1
  have hS_closed : IsClosed S :=
    isClosed_Ici.inter ((Ω.isOpen.isClosed_compl).preimage
      (continuous_const.add (continuous_id.smul continuous_const)))
  have ht₀_mem : t₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have ht₀_pos : 0 < t₀ := by
    rcases eq_or_lt_of_le ht₀_nonneg with h0 | hpos
    · exfalso
      have := ht₀_mem.2
      rw [← h0, zero_smul, add_zero] at this
      exact this hx
    · exact hpos
  have hinf_le : Metric.infDist x (Ω : Set E)ᶜ ≤ t₀ := by
    have hmem_compl : x + t₀ • u ∈ (Ω : Set E)ᶜ := ht₀_mem.2
    have h := Metric.infDist_le_dist_of_mem (x := x) hmem_compl
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht₀_nonneg,
      hun, mul_one] at h
    exact h
  have ht₀_le_diam : t₀ ≤ Metric.diam (Ω : Set E) := by
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    set t₁ : ℝ := max 0 (t₀ - ε / 2)
    have ht₁_lt : t₁ < t₀ := max_lt ht₀_pos (by linarith)
    have ht₁_mem : x + t₁ • u ∈ (Ω : Set E) := by
      by_contra hnot
      have hge : t₀ ≤ t₁ := csInf_le hS_bdd ⟨le_max_left _ _, hnot⟩
      linarith
    have hdist_le : dist x (x + t₁ • u) ≤ Metric.diam (Ω : Set E) :=
      Metric.dist_le_diam_of_mem hΩ hx ht₁_mem
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg (le_max_left _ _), hun, mul_one] at hdist_le
    linarith [le_max_right (0 : ℝ) (t₀ - ε / 2)]
  exact hinf_le.trans ht₀_le_diam

/-- Pointwise `L^∞` Morrey bound on a bounded open set `Ω` in terms of `Metric.diam Ω`. -/
theorem W1p0.abs_morreyRep_le_diam [Nontrivial E] (hp : (finrank ℝ E : ℝ≥0) < p)
    (hΩ : IsBounded (Ω : Set E)) (u : W1p0 m Ω (p : ℝ≥0∞)) (x : E) :
    |W1p0.morreyRep hp u x| ≤
      (morreyConst E m p : ℝ) * ‖W1p.gradient (u : W1p m Ω (p : ℝ≥0∞))‖ *
        Metric.diam (Ω : Set E) ^ (1 - (finrank ℝ E : ℝ) / (p : ℝ)) := by
  by_cases hx : x ∈ (Ω : Set E)
  · have hne : ((Ω : Set E)ᶜ).Nonempty := by
      obtain ⟨v, hv⟩ := exists_ne (0 : E)
      obtain ⟨R, hR⟩ := hΩ.subset_ball (0 : E)
      refine ⟨((max R 0 + 1) / ‖v‖) • v, fun hmem ↦ ?_⟩
      have hlt : dist (((max R 0 + 1) / ‖v‖) • v) 0 < R := hR hmem
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ (norm_ne_zero_iff.2 hv)] at hlt
      linarith [le_max_left R 0]
    refine (W1p0.abs_morreyRep_le_infDist hp hne u x).trans ?_
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow Metric.infDist_nonneg (infDist_compl_le_diam hΩ hx) (morreyExp_pos hp).le)
      (mul_nonneg (NNReal.coe_nonneg _) (norm_nonneg _))
  · rw [W1p0.morreyRep_eq_zero_of_notMem hp u hx, abs_zero]
    exact mul_nonneg (mul_nonneg (NNReal.coe_nonneg _) (norm_nonneg _))
      (Real.rpow_nonneg Metric.diam_nonneg _)

/-- `p`-uniform `L^∞` Morrey bound on a bounded open set `Ω` valid for all
`p ≥ p₀ > finrank ℝ E`. -/
theorem W1p0.abs_morreyRep_le_uniform_diam [Nontrivial E] {p₀ : ℝ≥0}
    (hp₀ : (finrank ℝ E : ℝ≥0) < p₀) (hp₀p : p₀ ≤ p)
    (hΩ : IsBounded (Ω : Set E)) (u : W1p0 m Ω (p : ℝ≥0∞)) (x : E) :
    |W1p0.morreyRep (hp₀.trans_le hp₀p) u x| ≤
      (morreyUniformConst E m p₀ : ℝ) * max 1 (Metric.diam (Ω : Set E)) *
        ‖W1p.gradient (u : W1p m Ω (p : ℝ≥0∞))‖ := by
  have hp : (finrank ℝ E : ℝ≥0) < p := hp₀.trans_le hp₀p
  have hC : (morreyConst E m p : ℝ) ≤ (morreyUniformConst E m p₀ : ℝ) := by
    exact_mod_cast morreyConst_le_morreyUniformConst (m := m) hp₀ hp₀p
  have hα_le : 1 - (finrank ℝ E : ℝ) / (p : ℝ) ≤ 1 := by
    have : 0 ≤ (finrank ℝ E : ℝ) / (p : ℝ) := by positivity
    linarith
  have hdiam_pow : Metric.diam (Ω : Set E) ^ (1 - (finrank ℝ E : ℝ) / (p : ℝ)) ≤
      max 1 (Metric.diam (Ω : Set E)) := by
    calc
      Metric.diam (Ω : Set E) ^ (1 - (finrank ℝ E : ℝ) / (p : ℝ))
          ≤ (max 1 (Metric.diam (Ω : Set E))) ^ (1 - (finrank ℝ E : ℝ) / (p : ℝ)) :=
        Real.rpow_le_rpow Metric.diam_nonneg (le_max_right _ _) (morreyExp_pos hp).le
      _ ≤ (max 1 (Metric.diam (Ω : Set E))) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) hα_le
      _ = max 1 (Metric.diam (Ω : Set E)) := Real.rpow_one _
  calc
    |W1p0.morreyRep hp u x|
        ≤ (morreyConst E m p : ℝ) * ‖W1p.gradient (u : W1p m Ω (p : ℝ≥0∞))‖ *
            Metric.diam (Ω : Set E) ^ (1 - (finrank ℝ E : ℝ) / (p : ℝ)) :=
      W1p0.abs_morreyRep_le_diam hp hΩ u x
    _ ≤ (morreyUniformConst E m p₀ : ℝ) * ‖W1p.gradient (u : W1p m Ω (p : ℝ≥0∞))‖ *
            max 1 (Metric.diam (Ω : Set E)) := by
      gcongr
    _ = (morreyUniformConst E m p₀ : ℝ) * max 1 (Metric.diam (Ω : Set E)) *
          ‖W1p.gradient (u : W1p m Ω (p : ℝ≥0∞))‖ := by ring

end DomainBounds

end MorreyUniformBounds

/-! ### 3. `L^q` to `L^∞` norm convergence on bounded open domains -/

section LqToLInf

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {m : Measure E} [m.IsAddHaarMeasure]

/-- On a bounded open set `Ω`, the `L^q(Ω)` norm of a function `g` continuous on `closure Ω` is
bounded above by `m.real Ω ^ (1 / q.toReal) * sSup ((|g ·|) '' Ω)` for every `1 ≤ q < ∞`. -/
theorem eLpNorm_le_mul_sSup {Ω : Opens E} (hΩ : IsBounded (Ω : Set E)) {g : E → ℝ}
    (hg : ContinuousOn g (closure (Ω : Set E))) {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hq_top : q ≠ ∞) :
    (eLpNorm g q (m.restrict (Ω : Set E))).toReal ≤
      (m.real (Ω : Set E)) ^ (1 / q.toReal) * sSup ((fun x ↦ |g x|) '' (Ω : Set E)) := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
  have hΩ_fin : m (Ω : Set E) ≠ ∞ := hΩ.measure_lt_top.ne
  have hbdd : BddAbove ((fun x ↦ |g x|) '' (Ω : Set E)) := by
    have hcomp : IsCompact ((fun x ↦ |g x|) '' closure (Ω : Set E)) :=
      hΩ.isCompact_closure.image_of_continuousOn (continuous_abs.comp_continuousOn hg)
    exact hcomp.bddAbove.mono (image_mono subset_closure)
  set S : ℝ := sSup ((fun x ↦ |g x|) '' (Ω : Set E))
  have hS_nonneg : 0 ≤ S := by
    rcases (Ω : Set E).eq_empty_or_nonempty with hemp | ⟨x, hx⟩
    · simp [S, hemp]
    · exact (abs_nonneg (g x)).trans (le_csSup hbdd ⟨x, hx, rfl⟩)
  have hmeas : AEStronglyMeasurable g (m.restrict (Ω : Set E)) :=
    (hg.mono subset_closure).aestronglyMeasurable Ω.isOpen.measurableSet
  have hae : ∀ᵐ x ∂m.restrict (Ω : Set E), ‖g x‖ ≤ S := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    simpa only [Real.norm_eq_abs] using le_csSup hbdd ⟨x, hx, rfl⟩
  have hle : eLpNorm g q (m.restrict (Ω : Set E)) ≤
      (m.restrict (Ω : Set E) univ) ^ (1 / q.toReal) * ENNReal.ofReal S := by
    simpa only [one_div] using eLpNorm_le_of_ae_bound hmeas hae
  have hfin_rhs : (m.restrict (Ω : Set E) univ) ^ (1 / q.toReal) * ENNReal.ofReal S ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (by simpa only [Measure.restrict_apply_univ] using hΩ_fin)) ENNReal.ofReal_ne_top
  have hto := ENNReal.toReal_mono hfin_rhs hle
  rw [ENNReal.toReal_mul, Measure.restrict_apply_univ, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal hS_nonneg] at hto
  simpa only [Measure.real] using hto

/-- Helper: `c ^ (1 / q) * a → a` as `q → ∞` whenever `c > 0`. -/
private lemma tendsto_rpow_one_div_mul {c : ℝ} (hc : 0 < c) (a : ℝ) :
    Tendsto (fun q : ℝ ↦ c ^ (1 / q) * a) atTop (𝓝 a) := by
  have hpow : Tendsto (fun q : ℝ ↦ c ^ (1 / q)) atTop (𝓝 1) := by
    have h := (Real.continuousAt_const_rpow hc.ne').tendsto.comp
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
    simpa only [Function.comp_def, id_eq, Real.rpow_zero] using h
  simpa only [one_mul] using hpow.mul_const a

/-- On a bounded nonempty open set `Ω`, the `L^q(Ω)` norms of a function `g` continuous on
`closure Ω` converge to `sSup ((|g ·|) '' Ω)` as `q → ∞`. -/
theorem tendsto_eLpNorm_toReal_atTop {Ω : Opens E} (hΩ : IsBounded (Ω : Set E))
    (hne : (Ω : Set E).Nonempty) {g : E → ℝ} (hg : ContinuousOn g (closure (Ω : Set E))) :
    Tendsto (fun q : ℝ ↦ (eLpNorm g (ENNReal.ofReal q) (m.restrict (Ω : Set E))).toReal)
      atTop (𝓝 (sSup ((fun x ↦ |g x|) '' (Ω : Set E)))) := by
  set S : ℝ := sSup ((fun x ↦ |g x|) '' (Ω : Set E)) with hS_def
  have hbdd : BddAbove ((fun x ↦ |g x|) '' (Ω : Set E)) :=
    (hΩ.isCompact_closure.image_of_continuousOn
      (continuous_abs.comp_continuousOn hg)).bddAbove.mono (image_mono subset_closure)
  have hS_nonneg : 0 ≤ S := by
    obtain ⟨x, hx⟩ := hne
    exact (abs_nonneg (g x)).trans (le_csSup hbdd ⟨x, hx, rfl⟩)
  have hΩ_pos : 0 < m.real (Ω : Set E) :=
    ENNReal.toReal_pos (Ω.isOpen.measure_pos m hne).ne' hΩ.measure_lt_top.ne
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨Q₁, hQ₁⟩ := (Metric.tendsto_atTop.1 (tendsto_rpow_one_div_mul hΩ_pos S)) ε hε
  rcases eq_or_lt_of_le hS_nonneg with hS0 | hS_pos
  · refine ⟨max 1 Q₁, fun q hq ↦ ?_⟩
    have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (le_trans (le_max_left _ _) hq)
    have hle := eLpNorm_le_mul_sSup (m := m) hΩ hg hq1 ENNReal.ofReal_ne_top
    rw [← hS_def, ← hS0, mul_zero] at hle
    have hge : 0 ≤ (eLpNorm g (ENNReal.ofReal q) (m.restrict (Ω : Set E))).toReal :=
      ENNReal.toReal_nonneg
    rw [Real.dist_eq, ← hS0, sub_zero, abs_of_nonneg hge]
    linarith
  · set δ : ℝ := min (ε / 2) (S / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos hS_pos)
    obtain ⟨_, ⟨x₀, hx₀, rfl⟩, hx₀_gt⟩ :=
      exists_lt_of_lt_csSup (hne.image _) (by linarith : S - δ < S)
    have hcont_at : ContinuousAt (fun x ↦ |g x|) x₀ :=
      (continuous_abs.comp_continuousOn (hg.mono subset_closure)).continuousAt
        (Ω.isOpen.mem_nhds hx₀)
    have hU_nhds : {x | S - δ < |g x|} ∈ 𝓝 x₀ :=
      hcont_at.preimage_mem_nhds (Ioi_mem_nhds hx₀_gt)
    obtain ⟨r, hr_pos, hr_sub⟩ :=
      Metric.mem_nhds_iff.1 (Filter.inter_mem (Ω.isOpen.mem_nhds hx₀) hU_nhds)
    have hB_sub_Ω : ball x₀ r ⊆ (Ω : Set E) := hr_sub.trans inter_subset_left
    have hB_gt : ∀ x ∈ ball x₀ r, S - δ < |g x| := fun x hx ↦ (hr_sub hx).2
    have hB_pos : 0 < m.real (ball x₀ r) :=
      ENNReal.toReal_pos (measure_ball_pos m x₀ hr_pos).ne' measure_ball_lt_top.ne
    obtain ⟨Q₂, hQ₂⟩ :=
      (Metric.tendsto_atTop.1 (tendsto_rpow_one_div_mul hB_pos (S - δ))) (ε / 2) (half_pos hε)
    refine ⟨max 1 (max Q₁ Q₂), fun q hq ↦ ?_⟩
    have hq_ge1 : 1 ≤ q := (le_max_left _ _).trans hq
    have hq_pos : 0 < q := zero_lt_one.trans_le hq_ge1
    have hqQ₁ : Q₁ ≤ q := (le_max_left _ _).trans ((le_max_right _ _).trans hq)
    have hqQ₂ : Q₂ ≤ q := (le_max_right _ _).trans ((le_max_right _ _).trans hq)
    have hq1_e : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq_ge1
    have hupper := eLpNorm_le_mul_sSup (m := m) hΩ hg hq1_e ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hq_pos.le, ← hS_def] at hupper
    have hupper_lt : (eLpNorm g (ENNReal.ofReal q) (m.restrict (Ω : Set E))).toReal < S + ε := by
      have h1 := hQ₁ q hqQ₁
      rw [Real.dist_eq] at h1
      linarith [(abs_lt.1 h1).2]
    have hSδ_nonneg : 0 ≤ S - δ := by linarith [min_le_right (ε / 2) (S / 2)]
    have hlower_e : ENNReal.ofReal (S - δ) * (m (ball x₀ r)) ^ (1 / q) ≤
        eLpNorm g (ENNReal.ofReal q) (m.restrict (Ω : Set E)) := by
      have hmono_meas : eLpNorm g (ENNReal.ofReal q) (m.restrict (ball x₀ r)) ≤
          eLpNorm g (ENNReal.ofReal q) (m.restrict (Ω : Set E)) :=
        eLpNorm_mono_measure _ (Measure.restrict_mono hB_sub_Ω le_rfl)
      refine le_trans ?_ hmono_meas
      have hconst_le : eLpNorm (fun _ : E ↦ S - δ) (ENNReal.ofReal q) (m.restrict (ball x₀ r)) ≤
          eLpNorm g (ENNReal.ofReal q) (m.restrict (ball x₀ r)) := by
        refine eLpNorm_mono_ae aestronglyMeasurable_const ?_
        filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
        rw [Real.norm_of_nonneg hSδ_nonneg, Real.norm_eq_abs]
        exact (hB_gt x hx).le
      refine le_trans ?_ hconst_le
      have hconst_eq := eLpNorm_const' (μ := m.restrict (ball x₀ r)) (c := S - δ)
        (p := ENNReal.ofReal q) (ENNReal.ofReal_pos.2 hq_pos).ne' ENNReal.ofReal_ne_top
      rw [hconst_eq, Measure.restrict_apply_univ, ENNReal.toReal_ofReal hq_pos.le,
        Real.eNorm_eq_ofReal hSδ_nonneg]
    have hmeas : AEStronglyMeasurable g (m.restrict (Ω : Set E)) :=
      (hg.mono subset_closure).aestronglyMeasurable Ω.isOpen.measurableSet
    have hfin_e : eLpNorm g (ENNReal.ofReal q) (m.restrict (Ω : Set E)) ≠ ∞ := by
      have hae : ∀ᵐ x ∂m.restrict (Ω : Set E), ‖g x‖ ≤ S := by
        filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
        simpa only [Real.norm_eq_abs] using le_csSup hbdd ⟨x, hx, rfl⟩
      exact ((eLpNorm_le_of_ae_bound hmeas hae).trans_lt
        (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity)
          (by simpa only [Measure.restrict_apply_univ] using hΩ.measure_lt_top.ne))
          ENNReal.ofReal_lt_top)).ne
    have hlower := ENNReal.toReal_mono hfin_e hlower_e
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hSδ_nonneg, ← ENNReal.toReal_rpow,
      mul_comm] at hlower
    change m.real (ball x₀ r) ^ (1 / q) * (S - δ) ≤
      (eLpNorm g (ENNReal.ofReal q) (m.restrict (Ω : Set E))).toReal at hlower
    have h2 := hQ₂ q hqQ₂
    rw [Real.dist_eq] at h2
    have hδ_le : δ ≤ ε / 2 := min_le_left _ _
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [(abs_lt.1 h2).1]

end LqToLInf

/-! ### 4. Arzelà–Ascoli uniform pre-compactness and Lipschitz limit regularity -/

section ArzelaAscoliLipschitz

variable {E : Type*} [NormedAddCommGroup E]

/-- Helper: a sequence `α : ℕ → ℝ` of positive numbers converging to `1` is uniformly bounded
below by a positive constant `α₀ > 0`. -/
private lemma exists_pos_le_of_tendsto_one {α : ℕ → ℝ} (hα : ∀ k, 0 < α k)
    (hα_lim : Tendsto α atTop (𝓝 1)) : ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ k, α₀ ≤ α k := by
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hα_lim) (1 / 2) (by norm_num)
  have hfold_pos : ∀ s : Finset ℕ, 0 < s.fold min (1 / 2 : ℝ) α := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => norm_num
    | cons a s ha ih =>
      rw [Finset.fold_cons]
      exact lt_min (hα a) ih
  have hfold_le_mem : ∀ (s : Finset ℕ) {k : ℕ}, k ∈ s → s.fold min (1 / 2 : ℝ) α ≤ α k := by
    intro s
    induction s using Finset.cons_induction with
    | empty => intro k hk; simp at hk
    | cons a s ha ih =>
      intro k hk
      rw [Finset.fold_cons]
      rcases Finset.mem_cons.1 hk with rfl | hms
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (ih hms)
  have hfold_le_half : ∀ s : Finset ℕ, s.fold min (1 / 2 : ℝ) α ≤ 1 / 2 := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.fold_cons]
      exact (min_le_right _ _).trans ih
  refine ⟨(Finset.range N).fold min (1 / 2 : ℝ) α, hfold_pos _, fun k ↦ ?_⟩
  by_cases hk : k < N
  · exact hfold_le_mem (Finset.range N) (Finset.mem_range.2 hk)
  · have h1 := hN k (not_lt.1 hk)
    rw [Real.dist_eq] at h1
    linarith [(abs_lt.1 h1).1, hfold_le_half (Finset.range N)]

/-- Helper: passing an `α_j`-Hölder bound with `α_j → 1` and `0 ≤ L_j ≤ M` to the pointwise limit
yields a Lipschitz bound with constant `limsup L_j`. -/
private lemma abs_sub_le_limsup_mul_norm_of_holder {f : ℕ → E → ℝ} {f_lim : E → ℝ}
    {L α : ℕ → ℝ} {M : ℝ} (hL_le : ∀ j, L j ≤ M) (hα_lim : Tendsto α atTop (𝓝 1))
    {x y : E} (hx : Tendsto (fun j ↦ f j x) atTop (𝓝 (f_lim x)))
    (hy : Tendsto (fun j ↦ f j y) atTop (𝓝 (f_lim y)))
    (hhold : ∀ j, |f j x - f j y| ≤ L j * ‖x - y‖ ^ α j) :
    |f_lim x - f_lim y| ≤ Filter.limsup L atTop * ‖x - y‖ := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  have hd_pos : 0 < ‖x - y‖ := norm_sub_pos_iff.2 hxy
  have hlhs : Tendsto (fun j ↦ |f j x - f j y|) atTop (𝓝 |f_lim x - f_lim y|) := (hx.sub hy).abs
  have hrpow_lim : Tendsto (fun j ↦ ‖x - y‖ ^ α j) atTop (𝓝 ‖x - y‖) := by
    have h := (Real.continuousAt_const_rpow hd_pos.ne').tendsto.comp hα_lim
    simpa only [Function.comp_def, Real.rpow_one] using h
  have hdiv_lim : Tendsto (fun j ↦ |f j x - f j y| / ‖x - y‖ ^ α j) atTop
      (𝓝 (|f_lim x - f_lim y| / ‖x - y‖)) :=
    hlhs.div hrpow_lim hd_pos.ne'
  have hle_ev : ∀ j, |f j x - f j y| / ‖x - y‖ ^ α j ≤ L j := fun j ↦
    (div_le_iff₀ (Real.rpow_pos_of_pos hd_pos _)).2 (hhold j)
  have hdiv_le : |f_lim x - f_lim y| / ‖x - y‖ ≤ Filter.limsup L atTop := by
    rw [← hdiv_lim.limsup_eq]
    exact Filter.limsup_le_limsup (Filter.Eventually.of_forall hle_ev)
      (isCoboundedUnder_le_of_le atTop fun j ↦
        div_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
      ⟨M, Filter.eventually_map.2 (Filter.Eventually.of_forall hL_le)⟩
  exact (div_le_iff₀ hd_pos).1 hdiv_le

/-- **Arzelà–Ascoli uniform pre-compactness with Lipschitz limit**: a uniformly bounded sequence of
`α_k`-Hölder functions on a compact set `K` with `α_k → 1` and uniformly bounded Hölder constants
`L_k ≤ M` admits a subsequence converging uniformly on `K` to a function `f_lim` continuous on `K`
whose Lipschitz constant on `K` is at most `limsup (L ∘ φ)`. -/
theorem exists_subseq_tendstoUniformlyOn_lipschitz_of_holder {K : Set E} (hK : IsCompact K)
    {f : ℕ → E → ℝ} {L α : ℕ → ℝ} {M B : ℝ}
    (hL_nonneg : ∀ k, 0 ≤ L k) (hL_le : ∀ k, L k ≤ M)
    (hα : ∀ k, 0 < α k ∧ α k ≤ 1) (hα_lim : Tendsto α atTop (𝓝 1))
    (hf_bdd : ∀ k, ∀ x ∈ K, |f k x| ≤ B)
    (hf_holder : ∀ k, ∀ x ∈ K, ∀ y ∈ K, |f k x - f k y| ≤ L k * ‖x - y‖ ^ α k) :
    ∃ (φ : ℕ → ℕ) (f_lim : E → ℝ), StrictMono φ ∧ ContinuousOn f_lim K ∧
      TendstoUniformlyOn (fun j ↦ f (φ j)) f_lim atTop K ∧
      ∀ x ∈ K, ∀ y ∈ K, |f_lim x - f_lim y| ≤ Filter.limsup (fun j ↦ L (φ j)) atTop * ‖x - y‖ := by
  classical
  have hM_nonneg : 0 ≤ M := (hL_nonneg 0).trans (hL_le 0)
  obtain ⟨α₀, hα₀_pos, hα₀_le⟩ := exists_pos_le_of_tendsto_one (fun k ↦ (hα k).1) hα_lim
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hcont_k : ∀ k, Continuous (fun x : K ↦ f k x) := fun k ↦ by
    rw [Metric.continuous_iff]
    intro x ε hε
    by_cases hLk : L k = 0
    · refine ⟨1, one_pos, fun y _ ↦ ?_⟩
      have h := hf_holder k y y.property x x.property
      rw [hLk, zero_mul] at h
      rw [Real.dist_eq]
      exact h.trans_lt hε
    · have hLk_pos : 0 < L k := lt_of_le_of_ne (hL_nonneg k) (Ne.symm hLk)
      refine ⟨(ε / (2 * L k)) ^ (1 / α k), Real.rpow_pos_of_pos (by positivity) _, fun y hy ↦ ?_⟩
      have hdist : ‖(y : E) - (x : E)‖ < (ε / (2 * L k)) ^ (1 / α k) := by
        simpa only [Subtype.dist_eq, dist_eq_norm] using hy
      have hrpow : ‖(y : E) - (x : E)‖ ^ α k ≤ ((ε / (2 * L k)) ^ (1 / α k)) ^ α k :=
        Real.rpow_le_rpow (norm_nonneg _) hdist.le (hα k).1.le
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (hα k).1.ne', Real.rpow_one] at hrpow
      rw [Real.dist_eq]
      calc
        |f k y - f k x| ≤ L k * ‖(y : E) - (x : E)‖ ^ α k := hf_holder k y y.property x x.property
        _ ≤ L k * (ε / (2 * L k)) := mul_le_mul_of_nonneg_left hrpow hLk_pos.le
        _ = ε / 2 := by field_simp
        _ < ε := half_lt_self hε
  let g : ℕ → (K →ᵇ ℝ) := fun k ↦
    BoundedContinuousFunction.mkOfCompact ⟨fun x : K ↦ f k x, hcont_k k⟩
  have hg_apply : ∀ k (x : K), g k x = f k x := fun _ _ ↦ rfl
  let A : Set (K →ᵇ ℝ) := Set.range g
  have hA_in : ∀ (h : K →ᵇ ℝ) (x : K), h ∈ A → h x ∈ Set.Icc (-B) B := by
    rintro _ x ⟨k, rfl⟩
    exact abs_le.1 (hf_bdd k x x.property)
  have hA_eqcont : Equicontinuous ((↑) : A → K → ℝ) := by
    intro x
    rw [Metric.equicontinuousAt_iff_pair]
    intro ε hε
    by_cases hM0 : M = 0
    · refine ⟨Set.univ, Filter.univ_mem, fun y _ z _ ⟨h, hh⟩ ↦ ?_⟩
      obtain ⟨k, rfl⟩ := hh
      have hLk0 : L k = 0 := le_antisymm (hM0 ▸ hL_le k) (hL_nonneg k)
      have h1 := hf_holder k y y.property z z.property
      rw [hLk0, zero_mul] at h1
      rw [hg_apply, hg_apply, Real.dist_eq]
      exact h1.trans_lt hε
    · have hM_pos : 0 < M := lt_of_le_of_ne hM_nonneg (Ne.symm hM0)
      set δ : ℝ := min (1 / 2) ((ε / (2 * M)) ^ (1 / α₀))
      have hδ_pos : 0 < δ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
      refine ⟨Metric.ball x (δ / 2), Metric.ball_mem_nhds x (half_pos hδ_pos),
        fun y hy z hz ⟨h, hh⟩ ↦ ?_⟩
      obtain ⟨k, rfl⟩ := hh
      have hdyz : ‖(y : E) - (z : E)‖ ≤ δ := by
        have htri : dist y z < δ / 2 + δ / 2 :=
          (dist_triangle_right y z x).trans_lt (add_lt_add hy hz)
        rw [add_halves, Subtype.dist_eq, dist_eq_norm] at htri
        exact htri.le
      have hrpow : ‖(y : E) - (z : E)‖ ^ α k ≤ ε / (2 * M) := calc
        ‖(y : E) - (z : E)‖ ^ α k ≤ δ ^ α k :=
          Real.rpow_le_rpow (norm_nonneg _) hdyz (hα k).1.le
        _ ≤ δ ^ α₀ := Real.rpow_le_rpow_of_exponent_ge hδ_pos
          ((min_le_left _ _).trans (by norm_num)) (hα₀_le k)
        _ ≤ ((ε / (2 * M)) ^ (1 / α₀)) ^ α₀ :=
          Real.rpow_le_rpow hδ_pos.le (min_le_right _ _) hα₀_pos.le
        _ = ε / (2 * M) := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα₀_pos.ne', Real.rpow_one]
      rw [hg_apply, hg_apply, Real.dist_eq]
      calc
        |f k y - f k z| ≤ L k * ‖(y : E) - (z : E)‖ ^ α k := hf_holder k y y.property z z.property
        _ ≤ M * (ε / (2 * M)) :=
          mul_le_mul (hL_le k) hrpow (Real.rpow_nonneg (norm_nonneg _) _) hM_pos.le
        _ = ε / 2 := by field_simp
        _ < ε := half_lt_self hε
  have hcomp : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli (Set.Icc (-B) B) isCompact_Icc A hA_in hA_eqcont
  obtain ⟨g_lim, _, φ, hφ_mono, hφ_lim⟩ :=
    hcomp.tendsto_subseq (fun k ↦ subset_closure ⟨k, rfl⟩)
  let f_lim : E → ℝ := fun x ↦ if hx : x ∈ K then g_lim ⟨x, hx⟩ else 0
  have hf_lim_eq : ∀ {x : E} (hx : x ∈ K), f_lim x = g_lim ⟨x, hx⟩ := fun hx ↦
    dite_eq_left hx
  have hf_lim_cont : ContinuousOn f_lim K := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : K.domRestrict f_lim = fun x : K ↦ g_lim x := funext fun x ↦ hf_lim_eq x.property
    rw [heq]
    exact g_lim.continuous
  have hf_unif : TendstoUniformlyOn (fun j ↦ f (φ j)) f_lim atTop K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hφ_lim) ε hε
    refine Filter.eventually_atTop.2 ⟨N, fun j hj x hx ↦ ?_⟩
    rw [hf_lim_eq hx, ← hg_apply (φ j) ⟨x, hx⟩, dist_comm]
    exact (BoundedContinuousFunction.dist_coe_le_dist ⟨x, hx⟩).trans_lt (hN j hj)
  refine ⟨φ, f_lim, hφ_mono, hf_lim_cont, hf_unif, fun x hx y hy ↦ ?_⟩
  exact abs_sub_le_limsup_mul_norm_of_holder (fun j ↦ hL_le (φ j))
    (hα_lim.comp hφ_mono.tendsto_atTop) (hf_unif.tendsto_at hx) (hf_unif.tendsto_at hy)
    (fun j ↦ hf_holder (φ j) x hx y hy)

end ArzelaAscoliLipschitz

section W1p0Compactness

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] [Nontrivial E]
  {m : Measure E} [m.IsAddHaarMeasure]

/-- Helper: `limsup (c * u j) = c * limsup (u j)` for `0 ≤ c` and bounded nonnegative `u`. -/
private lemma limsup_const_mul_real {c M : ℝ} (hc : 0 ≤ c) {u : ℕ → ℝ}
    (hu0 : ∀ j, 0 ≤ u j) (huM : ∀ j, u j ≤ M) :
    Filter.limsup (fun j ↦ c * u j) atTop = c * Filter.limsup u atTop := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  have hbdd_u : IsBoundedUnder (· ≤ ·) atTop u :=
    ⟨M, Filter.eventually_map.2 (Filter.Eventually.of_forall huM)⟩
  have hcob_u : IsCoboundedUnder (· ≤ ·) atTop u :=
    isCoboundedUnder_le_of_le atTop hu0
  have hbdd_cu : IsBoundedUnder (· ≤ ·) atTop (fun j ↦ c * u j) :=
    ⟨c * M, Filter.eventually_map.2 (Filter.Eventually.of_forall fun j ↦
      mul_le_mul_of_nonneg_left (huM j) hc_pos.le)⟩
  have hcob_cu : IsCoboundedUnder (· ≤ ·) atTop (fun j ↦ c * u j) :=
    isCoboundedUnder_le_of_le atTop fun j ↦ mul_nonneg hc_pos.le (hu0 j)
  apply le_antisymm
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have hev : ∀ᶠ j in atTop, u j < Filter.limsup u atTop + (ε / 2) / c :=
      Filter.eventually_lt_of_limsup_lt (by linarith [div_pos (half_pos hε) hc_pos]) hbdd_u
    have hle : Filter.limsup (fun j ↦ c * u j) atTop ≤
        c * (Filter.limsup u atTop + (ε / 2) / c) :=
      Filter.limsup_le_of_le hcob_cu
        (hev.mono fun j hj ↦ mul_le_mul_of_nonneg_left hj.le hc_pos.le)
    have hmul_eq : c * (Filter.limsup u atTop + (ε / 2) / c) =
        c * Filter.limsup u atTop + ε / 2 := by
      field_simp
    linarith
  · rw [← le_div_iff₀' hc_pos]
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have hev : ∀ᶠ j in atTop, c * u j < Filter.limsup (fun j ↦ c * u j) atTop + (ε / 2) * c :=
      Filter.eventually_lt_of_limsup_lt (by nlinarith) hbdd_cu
    have hle : Filter.limsup u atTop ≤
        (Filter.limsup (fun j ↦ c * u j) atTop + (ε / 2) * c) / c :=
      Filter.limsup_le_of_le hcob_u (hev.mono fun j hj ↦ (le_div_iff₀' hc_pos).2 hj.le)
    have hdiv_eq : (Filter.limsup (fun j ↦ c * u j) atTop + (ε / 2) * c) / c =
        Filter.limsup (fun j ↦ c * u j) atTop / c + ε / 2 := by
      field_simp
    linarith

/-- **Uniform pre-compactness and Lipschitz limit for `W^{1,p_k}_0(Ω, m)` as `p_k → ∞`**:
given a bounded open set `Ω`, exponents `ps k → ∞` with `finrank ℝ E < p₀ ≤ ps k`, and functions
`us k ∈ W^{1, ps k}_0(Ω, m)` with uniformly bounded gradients `‖∇(us k)‖_{L^{ps k}} ≤ M`, there
exist a strictly increasing subsequence `φ` and a globally Lipschitz function `u_lim : E → ℝ`
vanishing on `Ωᶜ` such that `W1p0.morreyRep _ (us (φ j)) → u_lim` uniformly on `closure Ω` and on
all of `E`, with Lipschitz constant at most `morreyUniformConst E m p₀ * limsup ‖∇(us (φ j))‖`. -/
theorem W1p0.exists_subseq_tendstoUniformlyOn_lipschitz {Ω : Opens E}
    (hΩ : IsBounded (Ω : Set E)) {p₀ : ℝ≥0} (hp₀ : (finrank ℝ E : ℝ≥0) < p₀)
    {ps : ℕ → ℝ≥0} [∀ k, Fact (1 ≤ (ps k : ℝ≥0∞))]
    (hps_ge : ∀ k, p₀ ≤ ps k) (hps_top : Tendsto (fun k ↦ (ps k : ℝ)) atTop atTop)
    (us : ∀ k, W1p0 m Ω (ps k : ℝ≥0∞)) {M : ℝ}
    (hM : ∀ k, ‖W1p.gradient (us k : W1p m Ω (ps k : ℝ≥0∞))‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (u_lim : E → ℝ), StrictMono φ ∧
      (∀ x ∉ (Ω : Set E), u_lim x = 0) ∧
      TendstoUniformlyOn
        (fun j ↦ W1p0.morreyRep (hp₀.trans_le (hps_ge (φ j))) (us (φ j)))
        u_lim atTop (closure (Ω : Set E)) ∧
      TendstoUniformly
        (fun j ↦ W1p0.morreyRep (hp₀.trans_le (hps_ge (φ j))) (us (φ j)))
        u_lim atTop ∧
      ∀ x y : E, |u_lim x - u_lim y| ≤
        (morreyUniformConst E m p₀ : ℝ) *
          Filter.limsup (fun j ↦ ‖W1p.gradient (us (φ j) : W1p m Ω (ps (φ j) : ℝ≥0∞))‖) atTop *
          ‖x - y‖ := by
  set C₀ : ℝ := (morreyUniformConst E m p₀ : ℝ)
  have hC₀_nonneg : 0 ≤ C₀ := NNReal.coe_nonneg _
  let f : ℕ → E → ℝ := fun k ↦ W1p0.morreyRep (hp₀.trans_le (hps_ge k)) (us k)
  let L : ℕ → ℝ := fun k ↦ C₀ * ‖W1p.gradient (us k : W1p m Ω (ps k : ℝ≥0∞))‖
  let α : ℕ → ℝ := fun k ↦ 1 - (finrank ℝ E : ℝ) / (ps k : ℝ)
  have hα : ∀ k, 0 < α k ∧ α k ≤ 1 := fun k ↦
    ⟨morreyExp_pos (hp₀.trans_le (hps_ge k)), by
      have : 0 ≤ (finrank ℝ E : ℝ) / (ps k : ℝ) := by positivity
      linarith⟩
  have hα_lim : Tendsto α atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hps_top)
  have hf_bdd : ∀ k, ∀ x ∈ closure (Ω : Set E),
      |f k x| ≤ C₀ * max 1 (Metric.diam (Ω : Set E)) * M := fun k x _ ↦
    (W1p0.abs_morreyRep_le_uniform_diam hp₀ (hps_ge k) hΩ (us k) x).trans
      (mul_le_mul_of_nonneg_left (hM k)
        (mul_nonneg hC₀_nonneg (le_trans zero_le_one (le_max_left _ _))))
  have hf_holder_all : ∀ k (x y : E), |f k x - f k y| ≤ L k * ‖x - y‖ ^ α k := fun k x y ↦ by
    have h := W1p0.abs_morreyRep_sub_le (hp₀.trans_le (hps_ge k)) (us k) x y
    have hCk : (morreyConst E m (ps k) : ℝ) ≤ C₀ := by
      exact_mod_cast morreyConst_le_morreyUniformConst (m := m) hp₀ (hps_ge k)
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCk (norm_nonneg _)) (Real.rpow_nonneg (norm_nonneg _) _))
  obtain ⟨φ, f_lim, hφ_mono, _, hf_unif_cl, _⟩ :=
    exists_subseq_tendstoUniformlyOn_lipschitz_of_holder hΩ.isCompact_closure
      (fun k ↦ mul_nonneg hC₀_nonneg (norm_nonneg _))
      (fun k ↦ mul_le_mul_of_nonneg_left (hM k) hC₀_nonneg)
      hα hα_lim hf_bdd (fun k x _ y _ ↦ hf_holder_all k x y)
  classical
  let u_lim : E → ℝ := fun x ↦ if x ∈ (Ω : Set E) then f_lim x else 0
  have hf_lim_frontier : ∀ x ∈ closure (Ω : Set E), x ∉ (Ω : Set E) → f_lim x = 0 :=
      fun x hx hnot ↦ by
    have hpt : Tendsto (fun j ↦ f (φ j) x) atTop (𝓝 (f_lim x)) := hf_unif_cl.tendsto_at hx
    have h0 : ∀ j, f (φ j) x = 0 := fun j ↦
      W1p0.morreyRep_eq_zero_of_notMem (hp₀.trans_le (hps_ge (φ j))) (us (φ j)) hnot
    exact tendsto_nhds_unique hpt (by simpa only [h0] using tendsto_const_nhds)
  have hu_lim_eq_on_cl : ∀ x ∈ closure (Ω : Set E), u_lim x = f_lim x := fun x hx ↦ by
    dsimp only [u_lim]
    split_ifs with hmem
    · rfl
    · exact (hf_lim_frontier x hx hmem).symm
  have hu_lim_zero : ∀ x ∉ (Ω : Set E), u_lim x = 0 := fun x hx ↦ ite_eq_right hx
  have hu_unif_cl : TendstoUniformlyOn (fun j ↦ f (φ j)) u_lim atTop (closure (Ω : Set E)) :=
    hf_unif_cl.congr_right fun x hx ↦ (hu_lim_eq_on_cl x hx).symm
  have hu_unif : TendstoUniformly (fun j ↦ f (φ j)) u_lim atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendstoUniformlyOn_iff.1 hu_unif_cl ε hε).exists_forall_of_atTop
    refine Filter.eventually_atTop.2 ⟨N, fun j hj x ↦ ?_⟩
    by_cases hx : x ∈ (Ω : Set E)
    · exact hN j hj x (subset_closure hx)
    · have hf0 : f (φ j) x = 0 :=
        W1p0.morreyRep_eq_zero_of_notMem (hp₀.trans_le (hps_ge (φ j))) (us (φ j)) hx
      rw [hu_lim_zero x hx, hf0, dist_self]
      exact hε
  have hlimsup_eq : Filter.limsup (fun j ↦ L (φ j)) atTop =
      C₀ * Filter.limsup (fun j ↦ ‖W1p.gradient (us (φ j) : W1p m Ω (ps (φ j) : ℝ≥0∞))‖) atTop :=
    limsup_const_mul_real hC₀_nonneg (fun j ↦ norm_nonneg _) (fun j ↦ hM (φ j))
  refine ⟨φ, u_lim, hφ_mono, hu_lim_zero, hu_unif_cl, hu_unif, fun x y ↦ ?_⟩
  rw [← hlimsup_eq]
  exact abs_sub_le_limsup_mul_norm_of_holder
    (fun j ↦ mul_le_mul_of_nonneg_left (hM (φ j)) hC₀_nonneg)
    (hα_lim.comp hφ_mono.tendsto_atTop) (hu_unif.tendsto_at x) (hu_unif.tendsto_at y)
    (fun j ↦ hf_holder_all (φ j) x y)

end W1p0Compactness

/-! ### 5. Non-vacuity witness on the unit ball in `EuclideanSpace ℝ (Fin 1)` -/

section Witness

/-- The open unit ball `(-1, 1)` in `EuclideanSpace ℝ (Fin 1)`. -/
def unitIntervalBallR1 : Opens (EuclideanSpace ℝ (Fin 1)) :=
  ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

/-- Definitional unfolding of `unitIntervalBallR1`. -/
theorem unitIntervalBallR1_def :
    unitIntervalBallR1 = ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ := by
  rfl

/-- Non-vacuity witness: on the open unit ball in `EuclideanSpace ℝ (Fin 1)` at `p = 2 > 1`, there
exists a nontrivial function `u ∈ W^{1,2}_0(B(0, 1))` whose canonical Morrey representative is
continuous, takes value `1` at the origin, vanishes everywhere outside `B(0, 1)`, and satisfies
the uniform diameter `L^∞` bound. -/
theorem exists_w1p0_morreyRep_witness_unitIntervalBallR1 :
    have : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
    let hp : (finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ≥0) < (2 : ℝ≥0) := by
      simp [finrank_euclideanSpace]
    ∃ u : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin 1))) unitIntervalBallR1 ((2 : ℝ≥0) : ℝ≥0∞),
      W1p0.morreyRep hp u 0 = 1 ∧
      Continuous (W1p0.morreyRep hp u) ∧
      (∀ x ∉ (unitIntervalBallR1 : Set (EuclideanSpace ℝ (Fin 1))), W1p0.morreyRep hp u x = 0) ∧
      (∀ x : EuclideanSpace ℝ (Fin 1),
        |W1p0.morreyRep hp u x| ≤
          (morreyUniformConst (EuclideanSpace ℝ (Fin 1)) volume 2 : ℝ) *
            max 1 (Metric.diam (unitIntervalBallR1 : Set (EuclideanSpace ℝ (Fin 1)))) *
            ‖W1p.gradient (u : W1p volume unitIntervalBallR1 ((2 : ℝ≥0) : ℝ≥0∞))‖) := by
  have : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
  have hp : (finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ≥0) < (2 : ℝ≥0) := by
    simp [finrank_euclideanSpace]
  have h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈
      (unitIntervalBallR1 : Set (EuclideanSpace ℝ (Fin 1))) := by
    simp [unitIntervalBallR1]
  obtain ⟨g, hgs, hgc, hg, _, hg0⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (unitIntervalBallR1.isOpen.mem_nhds h0)
  let φ : 𝓓(unitIntervalBallR1, ℝ) := ⟨g, hg, hgc, hgs⟩
  let u : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin 1))) unitIntervalBallR1
      ((2 : ℝ≥0) : ℝ≥0∞) :=
    ⟨W1p.ofTestFunctionₗ volume unitIntervalBallR1 ((2 : ℝ≥0) : ℝ≥0∞) φ,
      W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
  refine ⟨u, ?_, W1p0.continuous_morreyRep hp u,
    fun x hx ↦ W1p0.morreyRep_eq_zero_of_notMem hp u hx,
    fun x ↦ W1p0.abs_morreyRep_le_uniform_diam hp le_rfl Metric.isBounded_ball u x⟩
  rw [morreyRep_ofTestFunctionₗ]
  exact hg0

end Witness

end TauCeti.PDE
