/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Padics.StrictDeriv
public import Mathlib.NumberTheory.BernoulliPolynomials
public import TauCeti.NumberTheory.Padics.Basic

import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Volkenborn Integration and Witt--Carlitz--Bernoulli Evaluations

For any prime $p$ (including $p = 2$) and complete ultrametric normed $\mathbb{Q}_p$-vector space
$E$, Volkenborn partial averages $S_N(f) = p^{-N} \sum_{k=0}^{p^N - 1} f(k)$ converge for every
$f \in C^1(\mathbb{Z}_p, E)$, yielding $\int_{\mathbb{Z}_p} f(x)\,dx$. Built directly on
`PadicInt.ContDiffOne` and `PadicInt.padicDeriv`.

## Main declarations

* `tendsto_sum_range_pow_zero_of_isBoundedSMul`, `tendsto_sum_range_pow_zero`.
* `volkenbornSum`, `HasVolkenbornIntegral`, `VolkenbornIntegrable`, `volkenbornIntegral`,
  `ContinuousLinearMap.map_volkenbornIntegral`, `algebraMap_volkenbornIntegral`.
* `ContDiffOne.cauchySeq_volkenbornSum`, `.volkenbornIntegrable`, `.hasVolkenbornIntegral`,
  `norm_volkenbornSum_le_of_quotient`, `norm_volkenbornIntegral_le_of_quotient`,
  `ContDiffOne.tendsto_volkenbornSum_mul`, `volkenbornIntegral_tsum_of_contDiffOne`.
* `ContDiffOne.comp_affine`, `HasVolkenbornIntegral.shift_one`, `.volkenbornIntegral_shift_one`,
  `.volkenbornIntegral_add_natCast`, `.volkenbornIntegral_neg`, `.volkenbornIntegral_distribution`.
* `volkenbornIntegral_mahler`, `volkenbornIntegral_pow`, `volkenbornIntegral_add_pow`,
  `nonVolkenbornIntegrableWitness`, `iteratedVolkenbornIntegral`, `IteratedVolkenbornIntegrable`,
  `iteratedVolkenbornIntegral_prod`, `iteratedVolkenbornIntegral_sum_prod`,
  `iteratedVolkenbornIntegral_add_sum_pow_succ`.
-/

@[expose] public section

open Filter Topology

namespace PadicInt

/-! ### 1. Local helpers and unnormalized $p$-power sums -/

section Helpers
private lemma sum_range_mul_split {G : Type*} [AddCommMonoid G] (g : ℕ → G) (M Q : ℕ) :
    ∑ k ∈ Finset.range (M * Q), g k =
      ∑ r ∈ Finset.range M, ∑ j ∈ Finset.range Q, g (r + M * j) := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [Finset.sum_range_succ, add_comm (M * Q) r]

private lemma summable_of_norm_zero {α : Type*} [NormedAddCommGroup α] [IsUltrametricDist α]
    [CompleteSpace α] {u : ℕ → α} (hu : Tendsto (fun n ↦ ‖u n‖) atTop (𝓝 0)) : Summable u :=
  NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    (by rwa [Nat.cofinite_eq_atTop, tendsto_zero_iff_norm_tendsto_zero])

private lemma pow_p_ne_zero {p : ℕ} [hp : Fact p.Prime] (N : ℕ) : (p : ℚ_[p]) ^ N ≠ 0 :=
  pow_ne_zero N (Nat.cast_ne_zero.mpr hp.out.ne_zero)

private lemma coe_sub_ne_zero {p : ℕ} [Fact p.Prime] {x y : ℤ_[p]} (hxy : x ≠ y) :
    ((x - y : ℤ_[p]) : ℚ_[p]) ≠ 0 :=
  fun h ↦ hxy (sub_eq_zero.mp (PadicInt.coe_inj.mp (by simpa using h)))

private lemma tendsto_p_pow_zero {p : ℕ} [hp : Fact p.Prime] :
    Tendsto (fun N : ℕ ↦ (p : ℤ_[p]) ^ N) atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr <| by
    simpa only [norm_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _)
      (by rw [PadicInt.norm_p]; exact inv_lt_one_of_one_lt₀ (mod_cast hp.out.one_lt))

private lemma norm_pow_p_shift_le {p : ℕ} [hp : Fact p.Prime] (N M : ℕ) (h : M ≤ N) (r j : ℕ) :
    ‖((r + p ^ N * j : ℕ) : ℤ_[p]) - (r : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(M : ℤ)) := by
  rw [show ((r + p ^ N * j : ℕ) : ℤ_[p]) - (r : ℤ_[p]) = (p : ℤ_[p]) ^ N * (j : ℤ_[p]) by
      push_cast; ring, norm_mul, PadicInt.norm_p_pow]
  exact (mul_le_of_le_one_right (zpow_nonneg (by positivity) _) (PadicInt.norm_le_one _)).trans
    (zpow_le_zpow_right₀ (mod_cast hp.out.one_lt.le) (by omega))

private lemma tendsto_sum_prod_sub_zero {p : ℕ} [hp : Fact p.Prime] {E : Type*}
    [NormedAddCommGroup E] [IsUltrametricDist E] (Φ : C(ℤ_[p] × ℤ_[p], E))
    (a b : ℕ → ℕ → ℤ_[p] × ℤ_[p])
    (hab : ∀ N k, k < p ^ N → dist (a N k) (b N k) ≤ (p : ℝ) ^ (-(N : ℤ))) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (p ^ N), (Φ (a N k) - Φ (b N k))) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous Φ.continuous) (ε / 2) (half_pos hε)
  obtain ⟨N₀, hN₀⟩ := PadicInt.exists_pow_neg_lt p hδ
  refine ⟨N₀, fun N hN ↦ ?_⟩; rw [dist_zero_right]
  refine (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (half_pos hε).le fun k hk ↦ ?_
    ).trans_lt (half_lt_self hε)
  rw [← dist_eq_norm]
  exact (huc ((hab N k (Finset.mem_range.mp hk)).trans_lt
    ((zpow_le_zpow_right₀ (mod_cast hp.out.one_lt.le) (by omega)).trans_lt hN₀))).le

private noncomputable def mulLeftCLM {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] (c : K) : K →L[ℚ_[p]] K :=
  ⟨LinearMap.mulLeft ℚ_[p] c, continuous_const.mul continuous_id⟩

private noncomputable def algMapCLM {p : ℕ} [Fact p.Prime] {K : Type*} [NormedRing K]
    [NormedAlgebra ℚ_[p] K] : ℚ_[p] →L[ℚ_[p]] K :=
  ⟨Algebra.linearMap ℚ_[p] K, continuous_algebraMap ℚ_[p] K⟩
end Helpers

section UnnormalizedSum
variable {p : ℕ} [hp : Fact p.Prime]
/-- Unnormalized $p$-power sums $\sum_{k=0}^{p^N - 1} g(k)$ vanish as $N \to \infty$ for every
continuous map $g \in C(\mathbb{Z}_p, E)$ into an ultrametric normed $\mathbb{Z}_p$-module. -/
theorem tendsto_sum_range_pow_zero_of_isBoundedSMul {E : Type*} [NormedAddCommGroup E]
    [Module ℤ_[p] E] [IsBoundedSMul ℤ_[p] E] [IsUltrametricDist E] (g : C(ℤ_[p], E)) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (p ^ N), g (k : ℤ_[p])) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous g.continuous) (ε / 2) (half_pos hε)
  obtain ⟨M, hM⟩ := PadicInt.exists_pow_neg_lt p hδ
  have hden : 0 < ‖g‖ + 1 := by positivity
  obtain ⟨K, hK⟩ := PadicInt.exists_pow_neg_lt p (div_pos (half_pos hε) hden)
  refine ⟨M + K, fun N hN ↦ ?_⟩; rw [dist_zero_right]
  rw [show ∑ k ∈ Finset.range (p ^ N), g (k : ℤ_[p]) =
      (∑ a ∈ Finset.range (p ^ M), (p ^ (N - M) : ℕ) • g (a : ℤ_[p])) +
      ∑ a ∈ Finset.range (p ^ M), ∑ b ∈ Finset.range (p ^ (N - M)),
        (g ((a + p ^ M * b : ℕ) : ℤ_[p]) - g (a : ℤ_[p])) by
    rw [show p ^ N = p ^ M * p ^ (N - M) by rw [← pow_add, Nat.add_sub_cancel' (by omega)],
      sum_range_mul_split, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by
      rw [show (p ^ (N - M) : ℕ) • g (a : ℤ_[p]) = ∑ _ ∈ Finset.range (p ^ (N - M)), g (a : ℤ_[p])
        by simp, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by abel]
  refine ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le
    (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (half_pos hε).le fun a _ ↦ by
      rw [← Nat.cast_smul_eq_nsmul ℤ_[p], Nat.cast_pow]
      refine (norm_smul_le _ _).trans ?_; rw [PadicInt.norm_p_pow]
      exact (mul_le_mul (zpow_le_zpow_right₀ (mod_cast hp.out.one_lt.le) (by omega))
        (g.norm_coe_le_norm _) (norm_nonneg _) (zpow_nonneg (by positivity) _)).trans
        ((mul_le_mul hK.le (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
          (div_nonneg (half_pos hε).le hden.le)).trans_eq (div_mul_cancel₀ _ hden.ne')))
    (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (half_pos hε).le fun a _ ↦
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (half_pos hε).le fun b _ ↦ by
        rw [← dist_eq_norm]
        exact (huc (by rw [dist_eq_norm]; exact (norm_pow_p_shift_le M M le_rfl a b).trans_lt hM)
          ).le))).trans_lt (half_lt_self hε)

/-- Unnormalized $p$-power sums vanish for $g \in C(\mathbb{Z}_p, E)$ into a normed
$\mathbb{Q}_p$-vector space. -/
theorem tendsto_sum_range_pow_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℚ_[p] E]
    [IsUltrametricDist E] (g : C(ℤ_[p], E)) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (p ^ N), g (k : ℤ_[p])) atTop (𝓝 0) :=
  let _ : Module ℤ_[p] E := Module.compHom E (algebraMap ℤ_[p] ℚ_[p])
  have _ : IsBoundedSMul ℤ_[p] E := IsBoundedSMul.of_norm_smul_le fun c v ↦ by
    change ‖(algebraMap ℤ_[p] ℚ_[p] c) • v‖ ≤ ‖c‖ * ‖v‖
    rw [norm_smul, PadicInt.algebraMap_apply, PadicInt.norm_coe]
  tendsto_sum_range_pow_zero_of_isBoundedSMul g
end UnnormalizedSum

/-! ### 2. Volkenborn partial averages, integrability, and basic linearity API -/

section VolkenbornDefs
variable {p : ℕ} [hp : Fact p.Prime] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℚ_[p] E]
/-- The $N$-th Volkenborn partial average $S_N(f) = p^{-N} \cdot \sum_{k=0}^{p^N - 1} f(k)$. -/
noncomputable def volkenbornSum (f : ℤ_[p] → E) (N : ℕ) : E :=
  ((p : ℚ_[p]) ^ N)⁻¹ • ∑ k ∈ Finset.range (p ^ N), f (k : ℤ_[p])

/-- Definitional unfolding of `PadicInt.volkenbornSum`. -/
theorem volkenbornSum_def (f : ℤ_[p] → E) (N : ℕ) :
    volkenbornSum f N = ((p : ℚ_[p]) ^ N)⁻¹ • ∑ k ∈ Finset.range (p ^ N), f (k : ℤ_[p]) := rfl

@[simp, grind =] theorem volkenbornSum_zero (f : ℤ_[p] → E) : volkenbornSum f 0 = f 0 := by
  simp [volkenbornSum_def]
variable {f g : ℤ_[p] → E} {I I₁ I₂ : E}
theorem volkenbornSum_congr (h : ∀ n : ℕ, f (n : ℤ_[p]) = g (n : ℤ_[p])) (N : ℕ) :
    volkenbornSum f N = volkenbornSum g N := congrArg _ (Finset.sum_congr rfl fun k _ ↦ h k)

@[simp] theorem volkenbornSum_add (f g : ℤ_[p] → E) (N : ℕ) :
    volkenbornSum (fun x ↦ f x + g x) N = volkenbornSum f N + volkenbornSum g N := by
  simp only [volkenbornSum_def, Finset.sum_add_distrib, smul_add]

@[simp] theorem volkenbornSum_neg (f : ℤ_[p] → E) (N : ℕ) :
    volkenbornSum (fun x ↦ -f x) N = -volkenbornSum f N := by
  simp only [volkenbornSum_def, Finset.sum_neg_distrib, smul_neg]

@[simp] theorem volkenbornSum_sub (f g : ℤ_[p] → E) (N : ℕ) :
    volkenbornSum (fun x ↦ f x - g x) N = volkenbornSum f N - volkenbornSum g N := by
  simp only [volkenbornSum_def, Finset.sum_sub_distrib, smul_sub]

@[simp] theorem volkenbornSum_smul (c : ℚ_[p]) (f : ℤ_[p] → E) (N : ℕ) :
    volkenbornSum (fun x ↦ c • f x) N = c • volkenbornSum f N := by
  rw [volkenbornSum_def, volkenbornSum_def, ← Finset.smul_sum, smul_comm]

@[simp] theorem volkenbornSum_const (c : E) (N : ℕ) : volkenbornSum (fun _ : ℤ_[p] ↦ c) N = c := by
  simp only [volkenbornSum_def, Finset.sum_const, Finset.card_range]
  rw [← Nat.cast_smul_eq_nsmul ℚ_[p], Nat.cast_pow, inv_smul_smul₀ (pow_p_ne_zero N)]

@[simp] theorem volkenbornSum_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ_[p] → E) (N : ℕ) :
    volkenbornSum (fun x ↦ ∑ i ∈ s, f i x) N = ∑ i ∈ s, volkenbornSum (f i) N := by
  simp only [volkenbornSum_def, Finset.smul_sum]; rw [Finset.sum_comm]

/-- A map $f : \mathbb{Z}_p \to E$ has Volkenborn integral $I \in E$ if $S_N(f) \to I$. -/
def HasVolkenbornIntegral (f : ℤ_[p] → E) (I : E) : Prop := Tendsto (volkenbornSum f) atTop (𝓝 I)

@[simp, grind =] theorem hasVolkenbornIntegral_iff :
    HasVolkenbornIntegral f I ↔ Tendsto (volkenbornSum f) atTop (𝓝 I) := Iff.rfl

/-- A map $f : \mathbb{Z}_p \to E$ is Volkenborn integrable if its partial averages converge. -/
def VolkenbornIntegrable (f : ℤ_[p] → E) : Prop := ∃ I : E, HasVolkenbornIntegral f I

@[simp, grind =] theorem volkenbornIntegrable_iff :
    VolkenbornIntegrable f ↔ ∃ I : E, HasVolkenbornIntegral f I := Iff.rfl

/-- The Volkenborn integral $\int_{\mathbb{Z}_p} f(x)\,dx$ (`limUnder` of `volkenbornSum`). -/
noncomputable def volkenbornIntegral (f : ℤ_[p] → E) : E := limUnder atTop (volkenbornSum f)

/-- Definitional unfolding of `PadicInt.volkenbornIntegral`. -/
theorem volkenbornIntegral_def (f : ℤ_[p] → E) :
    volkenbornIntegral f = limUnder atTop (volkenbornSum f) := rfl

theorem HasVolkenbornIntegral.unique (h₁ : HasVolkenbornIntegral f I₁)
    (h₂ : HasVolkenbornIntegral f I₂) : I₁ = I₂ := tendsto_nhds_unique h₁ h₂

theorem HasVolkenbornIntegral.volkenbornIntegrable (h : HasVolkenbornIntegral f I) :
    VolkenbornIntegrable f := ⟨I, h⟩

theorem HasVolkenbornIntegral.volkenbornIntegral_eq (h : HasVolkenbornIntegral f I) :
    volkenbornIntegral f = I := h.limUnder_eq

theorem VolkenbornIntegrable.hasVolkenbornIntegral (h : VolkenbornIntegrable f) :
    HasVolkenbornIntegral f (volkenbornIntegral f) := by
  obtain ⟨_, hI⟩ := h; rwa [hI.volkenbornIntegral_eq]

theorem HasVolkenbornIntegral.congr (h : HasVolkenbornIntegral f I) (hfg : ∀ x, f x = g x) :
    HasVolkenbornIntegral g I := Tendsto.congr (fun N ↦ volkenbornSum_congr (fun n ↦ hfg n) N) h

theorem VolkenbornIntegrable.congr (h : VolkenbornIntegrable f) (hfg : ∀ x, f x = g x) :
    VolkenbornIntegrable g := let ⟨I, hI⟩ := h; ⟨I, hI.congr hfg⟩

theorem volkenbornIntegral_congr (hfg : ∀ x, f x = g x) :
    volkenbornIntegral f = volkenbornIntegral g :=
  congrArg (limUnder atTop) (funext fun N ↦ volkenbornSum_congr (fun n ↦ hfg n) N)

theorem HasVolkenbornIntegral.const (c : E) : HasVolkenbornIntegral (fun _ : ℤ_[p] ↦ c) c :=
  tendsto_const_nhds.congr fun N ↦ (volkenbornSum_const c N).symm

theorem VolkenbornIntegrable.const (c : E) : VolkenbornIntegrable (fun _ : ℤ_[p] ↦ c) :=
  ⟨c, .const c⟩

@[simp] theorem volkenbornIntegral_const (c : E) : volkenbornIntegral (fun _ : ℤ_[p] ↦ c) = c :=
  (HasVolkenbornIntegral.const c).volkenbornIntegral_eq

theorem HasVolkenbornIntegral.add (hf : HasVolkenbornIntegral f I₁)
    (hg : HasVolkenbornIntegral g I₂) : HasVolkenbornIntegral (fun x ↦ f x + g x) (I₁ + I₂) :=
  (Tendsto.add hf hg).congr fun N ↦ (volkenbornSum_add f g N).symm

theorem HasVolkenbornIntegral.neg (hf : HasVolkenbornIntegral f I) :
    HasVolkenbornIntegral (fun x ↦ -f x) (-I) :=
  (Tendsto.neg hf).congr fun N ↦ (volkenbornSum_neg f N).symm

theorem HasVolkenbornIntegral.sub (hf : HasVolkenbornIntegral f I₁)
    (hg : HasVolkenbornIntegral g I₂) : HasVolkenbornIntegral (fun x ↦ f x - g x) (I₁ - I₂) :=
  (Tendsto.sub hf hg).congr fun N ↦ (volkenbornSum_sub f g N).symm

theorem HasVolkenbornIntegral.smul (c : ℚ_[p]) (hf : HasVolkenbornIntegral f I) :
    HasVolkenbornIntegral (fun x ↦ c • f x) (c • I) :=
  (Tendsto.const_smul hf c).congr fun N ↦ (volkenbornSum_smul c f N).symm

theorem HasVolkenbornIntegral.sum {ι : Type*} (s : Finset ι) {f : ι → ℤ_[p] → E} {I : ι → E}
    (hf : ∀ i ∈ s, HasVolkenbornIntegral (f i) (I i)) :
    HasVolkenbornIntegral (fun x ↦ ∑ i ∈ s, f i x) (∑ i ∈ s, I i) :=
  (tendsto_finsetSum s hf).congr fun N ↦ (volkenbornSum_sum s f N).symm

theorem VolkenbornIntegrable.add (hf : VolkenbornIntegrable f) (hg : VolkenbornIntegrable g) :
    VolkenbornIntegrable (fun x ↦ f x + g x) :=
  ⟨_, hf.hasVolkenbornIntegral.add hg.hasVolkenbornIntegral⟩

theorem VolkenbornIntegrable.neg (hf : VolkenbornIntegrable f) :
    VolkenbornIntegrable (fun x ↦ -f x) := ⟨_, hf.hasVolkenbornIntegral.neg⟩

theorem VolkenbornIntegrable.sub (hf : VolkenbornIntegrable f) (hg : VolkenbornIntegrable g) :
    VolkenbornIntegrable (fun x ↦ f x - g x) :=
  ⟨_, hf.hasVolkenbornIntegral.sub hg.hasVolkenbornIntegral⟩

theorem VolkenbornIntegrable.smul (c : ℚ_[p]) (hf : VolkenbornIntegrable f) :
    VolkenbornIntegrable (fun x ↦ c • f x) := ⟨_, hf.hasVolkenbornIntegral.smul c⟩

theorem VolkenbornIntegrable.sum {ι : Type*} (s : Finset ι) {f : ι → ℤ_[p] → E}
    (hf : ∀ i ∈ s, VolkenbornIntegrable (f i)) : VolkenbornIntegrable (fun x ↦ ∑ i ∈ s, f i x) :=
  ⟨_, HasVolkenbornIntegral.sum s fun i hi ↦ (hf i hi).hasVolkenbornIntegral⟩

theorem volkenbornIntegral_add (hf : VolkenbornIntegrable f) (hg : VolkenbornIntegrable g) :
    volkenbornIntegral (fun x ↦ f x + g x) = volkenbornIntegral f + volkenbornIntegral g :=
  (hf.hasVolkenbornIntegral.add hg.hasVolkenbornIntegral).volkenbornIntegral_eq

theorem volkenbornIntegral_neg (hf : VolkenbornIntegrable f) :
    volkenbornIntegral (fun x ↦ -f x) = -volkenbornIntegral f :=
  hf.hasVolkenbornIntegral.neg.volkenbornIntegral_eq

theorem volkenbornIntegral_sub (hf : VolkenbornIntegrable f) (hg : VolkenbornIntegrable g) :
    volkenbornIntegral (fun x ↦ f x - g x) = volkenbornIntegral f - volkenbornIntegral g :=
  (hf.hasVolkenbornIntegral.sub hg.hasVolkenbornIntegral).volkenbornIntegral_eq

theorem volkenbornIntegral_smul (c : ℚ_[p]) (hf : VolkenbornIntegrable f) :
    volkenbornIntegral (fun x ↦ c • f x) = c • volkenbornIntegral f :=
  (hf.hasVolkenbornIntegral.smul c).volkenbornIntegral_eq

theorem volkenbornIntegral_sum {ι : Type*} (s : Finset ι) {f : ι → ℤ_[p] → E}
    (hf : ∀ i ∈ s, VolkenbornIntegrable (f i)) :
    volkenbornIntegral (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, volkenbornIntegral (f i) :=
  (HasVolkenbornIntegral.sum s fun i hi ↦ (hf i hi).hasVolkenbornIntegral).volkenbornIntegral_eq

section ContinuousLinearMapComm
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℚ_[p] F]
/-- Continuous `ℚ_[p]`-linear maps commute with finite Volkenborn partial averages. -/
theorem _root_.ContinuousLinearMap.map_volkenbornSum (T : E →L[ℚ_[p]] F) (f : ℤ_[p] → E) (N : ℕ) :
    T (volkenbornSum f N) = volkenbornSum (fun x ↦ T (f x)) N := by
  simp only [volkenbornSum_def, map_smul, map_sum]

/-- Continuous `ℚ_[p]`-linear maps preserve `HasVolkenbornIntegral`. -/
theorem HasVolkenbornIntegral.map (T : E →L[ℚ_[p]] F) (hf : HasVolkenbornIntegral f I) :
    HasVolkenbornIntegral (fun x ↦ T (f x)) (T I) :=
  ((T.continuous.tendsto I).comp hf).congr fun N ↦ T.map_volkenbornSum f N

/-- Continuous `ℚ_[p]`-linear maps preserve `VolkenbornIntegrable`. -/
theorem VolkenbornIntegrable.map (T : E →L[ℚ_[p]] F) (hf : VolkenbornIntegrable f) :
    VolkenbornIntegrable (fun x ↦ T (f x)) := ⟨_, hf.hasVolkenbornIntegral.map T⟩

/-- Continuous `ℚ_[p]`-linear maps commute with `volkenbornIntegral`. -/
theorem _root_.ContinuousLinearMap.map_volkenbornIntegral (T : E →L[ℚ_[p]] F)
    (hf : VolkenbornIntegrable f) :
    T (volkenbornIntegral f) = volkenbornIntegral (fun x ↦ T (f x)) :=
  (hf.hasVolkenbornIntegral.map T).volkenbornIntegral_eq.symm
end ContinuousLinearMapComm
/-- `algebraMap ℚ_[p] K` of any normed `ℚ_[p]`-algebra commutes with `volkenbornIntegral`. -/
theorem algebraMap_volkenbornIntegral {K : Type*} [NormedRing K] [NormedAlgebra ℚ_[p] K]
    {f : ℤ_[p] → ℚ_[p]} (hf : VolkenbornIntegrable f) :
    algebraMap ℚ_[p] K (volkenbornIntegral f) =
      volkenbornIntegral (fun x ↦ algebraMap ℚ_[p] K (f x)) :=
  (algMapCLM (p := p) (K := K)).map_volkenbornIntegral hf
end VolkenbornDefs

/-! ### 3. Schikhof's $C^1$ Volkenborn integrability, norm bounds, blocks, and series -/

section ContDiffOneIntegrability
variable {p : ℕ} [hp : Fact p.Prime] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℚ_[p] E]

private lemma volkenbornSum_mul_sub {f : ℤ_[p] → E} {Φ : ℤ_[p] × ℤ_[p] → E}
    (hΦ : ∀ x y : ℤ_[p], f x - f y = ((x - y : ℤ_[p]) : ℚ_[p]) • Φ (x, y))
    {d : ℕ} (hd : 0 < d) (N : ℕ) :
    ((d * p ^ N : ℕ) : ℚ_[p])⁻¹ • ∑ k ∈ Finset.range (d * p ^ N), f (k : ℤ_[p]) -
      volkenbornSum f N = (d : ℚ_[p])⁻¹ • ∑ q ∈ Finset.range d, (q : ℚ_[p]) •
        ∑ r ∈ Finset.range (p ^ N), Φ (((r + p ^ N * q : ℕ) : ℤ_[p]), (r : ℤ_[p])) := by
  have hd0 : (d : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have h1 : volkenbornSum f N = ((d : ℚ_[p]) * (p : ℚ_[p]) ^ N)⁻¹ •
      ∑ r ∈ Finset.range (p ^ N), ∑ _q ∈ Finset.range d, f (r : ℤ_[p]) := by
    simp only [volkenbornSum_def, Finset.sum_const, Finset.card_range, ← Finset.smul_sum]
    rw [← Nat.cast_smul_eq_nsmul ℚ_[p] d, smul_smul]; congr 1; field_simp [hd0, pow_p_ne_zero N]
  rw [h1, Nat.cast_mul, Nat.cast_pow, mul_comm d (p ^ N), sum_range_mul_split, ← smul_sub,
    ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun r _ ↦ (Finset.sum_sub_distrib _ _).symm,
    Finset.sum_comm, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [smul_smul, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [hΦ, show ((((r + p ^ N * q : ℕ) : ℤ_[p]) - (r : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) =
      (p : ℚ_[p]) ^ N * (q : ℚ_[p]) by push_cast; ring, smul_smul]
  congr 1; field_simp [hd0, pow_p_ne_zero (p := p) N]

variable [IsUltrametricDist E]
/-- Ultrametric norm bound on `volkenbornSum f N` from any continuous difference-quotient `Φ`. -/
theorem norm_volkenbornSum_le_of_quotient {f : ℤ_[p] → E} {Φ : C(ℤ_[p] × ℤ_[p], E)}
    (hΦ : ∀ x y : ℤ_[p], f x - f y = ((x - y : ℤ_[p]) : ℚ_[p]) • Φ (x, y)) (N : ℕ) :
    ‖volkenbornSum f N‖ ≤ max ‖f 0‖ ((p : ℝ) * ‖Φ‖) := by
  induction N with
  | zero => rw [volkenbornSum_zero]; exact le_max_left _ _
  | succ N ih =>
    have hstep : ‖volkenbornSum f (N + 1) - volkenbornSum f N‖ ≤ (p : ℝ) * ‖Φ‖ := by
      rw [show volkenbornSum f (N + 1) - volkenbornSum f N = _ by
        simpa only [volkenbornSum_def, pow_succ', Nat.cast_mul, Nat.cast_pow] using
          volkenbornSum_mul_sub hΦ hp.out.pos N, norm_smul, norm_inv, Padic.norm_p, inv_inv]
      refine mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
        (norm_nonneg Φ) fun j _ ↦ by
          rw [norm_smul]
          exact (mul_le_of_le_one_left (norm_nonneg _)
            (IsUltrametricDist.norm_natCast_le_one ℚ_[p] j)).trans
            (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg Φ) fun _ _ ↦
              Φ.norm_coe_le_norm _)) (by positivity)
    rw [show volkenbornSum f (N + 1) = volkenbornSum f N +
      (volkenbornSum f (N + 1) - volkenbornSum f N) by abel]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih (hstep.trans (le_max_right _ _)))

/-- Ultrametric norm bound `‖volkenbornSum f N‖ ≤ max ‖f 0‖ (p * ‖hf.quotient‖)`. -/
theorem ContDiffOne.norm_volkenbornSum_le {f : ℤ_[p] → E} (hf : ContDiffOne f) (N : ℕ) :
    ‖volkenbornSum f N‖ ≤ max ‖f 0‖ ((p : ℝ) * ‖hf.quotient‖) :=
  norm_volkenbornSum_le_of_quotient hf.sub_eq_smul_quotient N

private lemma tendsto_block_quotient_zero {f : ℤ_[p] → E} (hf : ContDiffOne f) (d : ℕ) :
    Tendsto (fun N : ℕ ↦ (d : ℚ_[p])⁻¹ • ∑ q ∈ Finset.range d, (q : ℚ_[p]) •
      ∑ r ∈ Finset.range (p ^ N),
        hf.quotient (((r + p ^ N * q : ℕ) : ℤ_[p]), (r : ℤ_[p]))) atTop (𝓝 0) := by
  let dmap : C(ℤ_[p], E) :=
    ⟨fun x ↦ hf.quotient (x, x), hf.quotient.continuous.comp (continuous_id.prodMk continuous_id)⟩
  have hq : ∀ q : ℕ, Tendsto (fun N : ℕ ↦ ∑ r ∈ Finset.range (p ^ N),
      hf.quotient (((r + p ^ N * q : ℕ) : ℤ_[p]), (r : ℤ_[p]))) atTop (𝓝 0) := fun q ↦ by
    have h2 := tendsto_sum_prod_sub_zero hf.quotient
      (fun N r ↦ (((r + p ^ N * q : ℕ) : ℤ_[p]), (r : ℤ_[p])))
      (fun _ r ↦ ((r : ℤ_[p]), (r : ℤ_[p]))) fun N r _ ↦ by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
        exact norm_pow_p_shift_le N N le_rfl r q
    simpa only [add_zero] using ((tendsto_sum_range_pow_zero dmap).add h2).congr fun N ↦ by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [dmap]
  rw [show (0 : E) = (d : ℚ_[p])⁻¹ • ∑ _ ∈ Finset.range d, (0 : E) by simp]
  exact (tendsto_finsetSum (Finset.range d) fun q _ ↦ by
    simpa only [smul_zero] using (hq q).const_smul (q : ℚ_[p])).const_smul (d : ℚ_[p])⁻¹

/-- For every `f ∈ C^1(ℤ_[p], E)`, the sequence of Volkenborn partial averages is Cauchy. -/
theorem ContDiffOne.cauchySeq_volkenbornSum {f : ℤ_[p] → E} (hf : ContDiffOne f) :
    CauchySeq (volkenbornSum f) :=
  NonarchimedeanAddGroup.cauchySeq_of_tendsto_sub_nhds_zero <|
    (tendsto_block_quotient_zero hf p).congr fun N ↦ Eq.symm <| by
      simpa only [volkenbornSum_def, pow_succ', Nat.cast_mul, Nat.cast_pow] using
        volkenbornSum_mul_sub hf.sub_eq_smul_quotient hp.out.pos N

section Complete
variable [CompleteSpace E]
/-- **Schikhof's $C^1$ Volkenborn integrability theorem**: every $f \in C^1(\mathbb{Z}_p, E)$ is
Volkenborn integrable. -/
theorem ContDiffOne.volkenbornIntegrable {f : ℤ_[p] → E} (hf : ContDiffOne f) :
    VolkenbornIntegrable f := cauchySeq_tendsto_of_complete hf.cauchySeq_volkenbornSum

/-- Every `f ∈ C^1(ℤ_[p], E)` has Volkenborn integral `volkenbornIntegral f`. -/
theorem ContDiffOne.hasVolkenbornIntegral {f : ℤ_[p] → E} (hf : ContDiffOne f) :
    HasVolkenbornIntegral f (volkenbornIntegral f) := hf.volkenbornIntegrable.hasVolkenbornIntegral

/-- Norm bound `‖volkenbornIntegral f‖ ≤ max ‖f 0‖ (p * ‖Φ‖)` for any continuous witness `Φ`. -/
theorem norm_volkenbornIntegral_le_of_quotient {f : ℤ_[p] → E} {Φ : C(ℤ_[p] × ℤ_[p], E)}
    (hΦ : ∀ x y : ℤ_[p], f x - f y = ((x - y : ℤ_[p]) : ℚ_[p]) • Φ (x, y)) :
    ‖volkenbornIntegral f‖ ≤ max ‖f 0‖ ((p : ℝ) * ‖Φ‖) :=
  le_of_tendsto (contDiffOne_iff.mpr ⟨Φ, fun x y hxy ↦ by
      rw [hΦ x y, inv_smul_smul₀ (coe_sub_ne_zero hxy)]⟩).hasVolkenbornIntegral.norm
    (Eventually.of_forall fun N ↦ norm_volkenbornSum_le_of_quotient hΦ N)

/-- Ultrametric norm bound `‖volkenbornIntegral f‖ ≤ max ‖f 0‖ (p * ‖hf.quotient‖)`. -/
theorem ContDiffOne.norm_volkenbornIntegral_le {f : ℤ_[p] → E} (hf : ContDiffOne f) :
    ‖volkenbornIntegral f‖ ≤ max ‖f 0‖ ((p : ℝ) * ‖hf.quotient‖) :=
  norm_volkenbornIntegral_le_of_quotient hf.sub_eq_smul_quotient

/-- **Block convergence**: for any `f ∈ C^1(ℤ_[p], E)` and any `d > 0` (including `p ∣ d`),
averages over `{0, ..., d * p ^ N - 1}` converge to `volkenbornIntegral f`. -/
theorem ContDiffOne.tendsto_volkenbornSum_mul {f : ℤ_[p] → E} (hf : ContDiffOne f)
    {d : ℕ} (hd : 0 < d) :
    Tendsto (fun N : ℕ ↦ ((d * p ^ N : ℕ) : ℚ_[p])⁻¹ •
      ∑ k ∈ Finset.range (d * p ^ N), f (k : ℤ_[p])) atTop (𝓝 (volkenbornIntegral f)) :=
  have hdiff := (tendsto_block_quotient_zero hf d).congr
    fun N ↦ (volkenbornSum_mul_sub hf.sub_eq_smul_quotient hd N).symm
  by simpa only [zero_add] using (hdiff.add hf.hasVolkenbornIntegral).congr fun N ↦ by abel

/-- **Termwise Volkenborn integration and differentiation of `C^1` series**. -/
theorem volkenbornIntegral_tsum_of_contDiffOne {f : ℕ → ℤ_[p] → E} {Φ : ℕ → C(ℤ_[p] × ℤ_[p], E)}
    (hΦ : ∀ n x y, x ≠ y → Φ n (x, y) = ((x - y : ℤ_[p]) : ℚ_[p])⁻¹ • (f n x - f n y))
    (hf0 : Tendsto (fun n : ℕ ↦ ‖f n 0‖) atTop (𝓝 0))
    (hΦ0 : Tendsto (fun n : ℕ ↦ ‖Φ n‖) atTop (𝓝 0)) :
    (∀ x : ℤ_[p], Summable (fun n ↦ f n x)) ∧ ContDiffOne (fun x : ℤ_[p] ↦ ∑' n, f n x) ∧
    Summable (fun n ↦ volkenbornIntegral (f n)) ∧
    volkenbornIntegral (fun x : ℤ_[p] ↦ ∑' n, f n x) = ∑' n, volkenbornIntegral (f n) ∧
    ∀ a : ℤ_[p], padicDeriv (fun x : ℤ_[p] ↦ ∑' n, f n x) a = ∑' n, Φ n (a, a) := by
  have hsub : ∀ n x y, f n x - f n y = ((x - y : ℤ_[p]) : ℚ_[p]) • Φ n (x, y) := fun n x y ↦ by
    by_cases hxy : x = y; · subst hxy; simp
    · rw [hΦ n x y hxy, smul_inv_smul₀ (coe_sub_ne_zero hxy)]
  have hfn_c1 : ∀ n, ContDiffOne (f n) := fun n ↦ contDiffOne_iff.mpr ⟨Φ n, hΦ n⟩
  have hsumm_f : ∀ x : ℤ_[p], Summable (fun n ↦ f n x) := fun x ↦ summable_of_norm_zero <| by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by simpa using hf0.max hΦ0)
    rw [show f n x = f n 0 + (x : ℚ_[p]) • Φ n (x, 0) from
      eq_add_of_sub_eq' (by simpa only [sub_zero] using hsub n x 0)]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max le_rfl ?_)
    rw [norm_smul, PadicInt.norm_coe]
    exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one x)).trans
      ((Φ n).norm_coe_le_norm (x, 0))
  have hsumm_Φ : Summable Φ := summable_of_norm_zero hΦ0
  let Ψ : C(ℤ_[p] × ℤ_[p], E) := ∑' n, Φ n
  have hΨ_apply := hasSum_apply hsumm_Φ.hasSum
  have hΨ_sub : ∀ x y : ℤ_[p],
      (∑' n, f n x) - (∑' n, f n y) = ((x - y : ℤ_[p]) : ℚ_[p]) • Ψ (x, y) := fun x y ↦
    ((hsumm_f x).hasSum.sub (hsumm_f y).hasSum).unique <| by
      simpa only [← hsub _ x y] using (hΨ_apply (x, y)).const_smul ((x - y : ℤ_[p]) : ℚ_[p])
  have hΨ_off : ∀ x y : ℤ_[p], x ≠ y →
      Ψ (x, y) = ((x - y : ℤ_[p]) : ℚ_[p])⁻¹ • ((∑' n, f n x) - (∑' n, f n y)) := fun x y hxy ↦ by
    rw [hΨ_sub x y, inv_smul_smul₀ (coe_sub_ne_zero hxy)]
  have hsum_c1 : ContDiffOne (fun x : ℤ_[p] ↦ ∑' n, f n x) := contDiffOne_iff.mpr ⟨Ψ, hΨ_off⟩
  have hsumm_I : Summable (fun n ↦ volkenbornIntegral (f n)) := summable_of_norm_zero <|
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ norm_volkenbornIntegral_le_of_quotient (hsub n))
      (by simpa only [mul_zero, max_self] using hf0.max (hΦ0.const_mul (p : ℝ)))
  refine ⟨hsumm_f, hsum_c1, hsumm_I, tendsto_nhds_unique ?_ hsumm_I.hasSum.tendsto_sum_nat,
    fun a ↦ by rw [← hsum_c1.quotient_diag a, ← hsum_c1.quotient_eq_of_offDiag hΨ_off,
      (hΨ_apply (a, a)).tsum_eq]⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 := ((tendsto_const_nhds (x := ∑' n, f n 0)).sub (hsumm_f 0).hasSum.tendsto_sum_nat).norm
  have hΨ := ((tendsto_const_nhds (x := ∑' n, Φ n)).sub hsumm_Φ.hasSum.tendsto_sum_nat).norm
  simp only [sub_self, norm_zero] at h0 hΨ
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun M ↦ ?_)
    (by simpa only [mul_zero, max_self] using h0.max (hΨ.const_mul (p : ℝ)))
  rw [show (∑ n ∈ Finset.range M, volkenbornIntegral (f n)) -
      volkenbornIntegral (fun x : ℤ_[p] ↦ ∑' n, f n x) =
      -volkenbornIntegral (fun x ↦ (∑' n, f n x) - ∑ n ∈ Finset.range M, f n x) by
    rw [← volkenbornIntegral_sum (Finset.range M) fun n _ ↦ (hfn_c1 n).volkenbornIntegrable,
      ← neg_sub, volkenbornIntegral_sub hsum_c1.volkenbornIntegrable
        (VolkenbornIntegrable.sum (Finset.range M) fun n _ ↦ (hfn_c1 n).volkenbornIntegrable)],
    norm_neg]
  refine norm_volkenbornIntegral_le_of_quotient (Φ := Ψ - ∑ n ∈ Finset.range M, Φ n) fun x y ↦ ?_
  simp only [sub_apply, FunLike.coe_sum, Finset.sum_apply, smul_sub,
    Finset.smul_sum, ← hΨ_sub x y, ← hsub _ x y, Finset.sum_sub_distrib]; abel
end Complete
end ContDiffOneIntegrability

/-! ### 4. Affine composition, translation, reflection, and Raabe distribution laws -/

section AffineShiftReflection
variable {p : ℕ} [hp : Fact p.Prime] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℚ_[p] E]
private noncomputable def affinePair (a c : ℤ_[p]) : C(ℤ_[p] × ℤ_[p], ℤ_[p] × ℤ_[p]) :=
  ⟨fun q ↦ (a + c * q.1, a + c * q.2),
    (continuous_const.add (continuous_const.mul continuous_fst)).prodMk
      (continuous_const.add (continuous_const.mul continuous_snd))⟩

private lemma affine_quotient_spec {f : ℤ_[p] → E} (hf : ContDiffOne f) (a c : ℤ_[p]) :
    ∀ x y : ℤ_[p], x ≠ y → (c : ℚ_[p]) • hf.quotient (a + c * x, a + c * y) =
      ((x - y : ℤ_[p]) : ℚ_[p])⁻¹ • (f (a + c * x) - f (a + c * y)) := fun x y hxy ↦ by
  rw [hf.sub_eq_smul_quotient (a + c * x) (a + c * y),
    show ((a + c * x - (a + c * y) : ℤ_[p]) : ℚ_[p]) = ((x - y : ℤ_[p]) : ℚ_[p]) * (c : ℚ_[p])
      by push_cast; ring, mul_smul, inv_smul_smul₀ (coe_sub_ne_zero hxy)]

/-- Affine composition closure: `x ↦ f (a + c * x)` belongs to `C^1(ℤ_[p], E)`. -/
theorem ContDiffOne.comp_affine {f : ℤ_[p] → E} (hf : ContDiffOne f) (a c : ℤ_[p]) :
    ContDiffOne (fun x : ℤ_[p] ↦ f (a + c * x)) :=
  contDiffOne_iff.mpr ⟨(c : ℚ_[p]) • hf.quotient.comp (affinePair a c), affine_quotient_spec hf a c⟩

/-- Difference-quotient extension of an affine composition `x ↦ f (a + c * x)`. -/
theorem ContDiffOne.quotient_comp_affine {f : ℤ_[p] → E} (hf : ContDiffOne f) (a c x y : ℤ_[p]) :
    (hf.comp_affine a c).quotient (x, y) = (c : ℚ_[p]) • hf.quotient (a + c * x, a + c * y) :=
  (DFunLike.congr_fun ((hf.comp_affine a c).quotient_eq_of_offDiag
    (Φ := (c : ℚ_[p]) • hf.quotient.comp (affinePair a c)) (affine_quotient_spec hf a c))
    (x, y)).symm

/-- Chain rule for affine composition on `C^1(ℤ_[p], E)`. -/
theorem ContDiffOne.padicDeriv_comp_affine {f : ℤ_[p] → E} (hf : ContDiffOne f) (a c x : ℤ_[p]) :
    padicDeriv (fun t : ℤ_[p] ↦ f (a + c * t)) x = (c : ℚ_[p]) • padicDeriv f (a + c * x) := by
  rw [← (hf.comp_affine a c).quotient_diag x, hf.quotient_comp_affine, hf.quotient_diag]

/-- **Translation defect law** (pointwise form). -/
theorem HasVolkenbornIntegral.shift_one {f : ℤ_[p] → E} {I L : E}
    (hf : HasVolkenbornIntegral f I) (hd : HasPadicDerivAt f L 0) :
    HasVolkenbornIntegral (fun x ↦ f (x + 1)) (I + L) :=
  (Tendsto.add hf hd.tendsto_pow_smul_sub).congr fun N ↦ (by
    simp only [volkenbornSum_def, ← smul_add]; congr 1
    have hsub := Finset.sum_range_sub (fun k : ℕ ↦ f (k : ℤ_[p])) (p ^ N)
    simp only [Nat.cast_succ, Nat.cast_pow, Nat.cast_zero, Finset.sum_sub_distrib] at hsub
    exact eq_add_of_sub_eq' hsub : volkenbornSum (fun x ↦ f (x + 1)) N = _).symm

variable [IsUltrametricDist E] [CompleteSpace E]
/-- **Translation identity**: `∫ f(x + 1) dx = ∫ f(x) dx + f'(0)` for `f ∈ C^1(ℤ_[p], E)`. -/
theorem ContDiffOne.volkenbornIntegral_shift_one {f : ℤ_[p] → E} (hf : ContDiffOne f) :
    volkenbornIntegral (fun x ↦ f (x + 1)) = volkenbornIntegral f + padicDeriv f 0 :=
  (hf.hasVolkenbornIntegral.shift_one (hf.hasPadicDerivAt 0)).volkenbornIntegral_eq

/-- Difference form of the Volkenborn translation identity. -/
theorem ContDiffOne.volkenbornIntegral_shift_sub {f : ℤ_[p] → E} (hf : ContDiffOne f) :
    volkenbornIntegral (fun x ↦ f (x + 1)) - volkenbornIntegral f = padicDeriv f 0 := by
  rw [hf.volkenbornIntegral_shift_one, add_sub_cancel_left]

/-- **Iterated translation law** on `C^1(ℤ_[p], E)`. -/
theorem ContDiffOne.volkenbornIntegral_add_natCast {f : ℤ_[p] → E} (hf : ContDiffOne f) (m : ℕ) :
    volkenbornIntegral (fun x ↦ f (x + (m : ℤ_[p]))) =
      volkenbornIntegral f + ∑ j ∈ Finset.range m, padicDeriv f (j : ℤ_[p]) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := (hf.comp_add_right (m : ℤ_[p])).volkenbornIntegral_shift_one
    rw [show (fun x : ℤ_[p] ↦ f (x + 1 + (m : ℤ_[p]))) = fun x ↦ f (x + ((m + 1 : ℕ) : ℤ_[p])) from
      funext fun x ↦ by push_cast; congr 1; ring,
      hf.padicDeriv_comp_add_right (m : ℤ_[p]) 0, zero_add] at h
    rw [h, ih, Finset.sum_range_succ, add_assoc]

/-- **Reflection law**: `∫ f(-x) dx = ∫ f(x + 1) dx` for `f ∈ C^1(ℤ_[p], E)`. -/
theorem ContDiffOne.volkenbornIntegral_neg {f : ℤ_[p] → E} (hf : ContDiffOne f) :
    volkenbornIntegral (fun x ↦ f (-x)) = volkenbornIntegral (fun x ↦ f (x + 1)) := by
  refine sub_eq_zero.mp (tendsto_nhds_unique
    (Tendsto.sub hf.comp_neg.hasVolkenbornIntegral (hf.comp_add_right 1).hasVolkenbornIntegral) ?_)
  let g : C(ℤ_[p], E) := ⟨fun x ↦ padicDeriv f (-x), hf.continuous_padicDeriv.comp continuous_neg⟩
  have h2 := tendsto_sum_prod_sub_zero hf.quotient
    (fun N k ↦ (-(k : ℤ_[p]), (p : ℤ_[p]) ^ N - (k : ℤ_[p])))
    (fun _ k ↦ (-(k : ℤ_[p]), -(k : ℤ_[p]))) fun N k _ ↦ by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm,
        show (p : ℤ_[p]) ^ N - (k : ℤ_[p]) - -(k : ℤ_[p]) = (p : ℤ_[p]) ^ N by ring,
        PadicInt.norm_p_pow]
  have hneg := ((tendsto_sum_range_pow_zero g).add h2).neg; rw [add_zero, neg_zero] at hneg
  refine hneg.congr fun N ↦ Eq.symm ?_
  have href : ∑ k ∈ Finset.range (p ^ N), f ((k : ℤ_[p]) + 1) =
      ∑ k ∈ Finset.range (p ^ N), f ((p : ℤ_[p]) ^ N - (k : ℤ_[p])) := by
    rw [← Finset.sum_range_reflect (fun k ↦ f ((k : ℤ_[p]) + 1)) (p ^ N)]
    refine Finset.sum_congr rfl fun k hk ↦ congrArg f ?_
    have hklt := Finset.mem_range.mp hk
    have hnat : ((p ^ N - 1 - k + 1 : ℕ) : ℤ_[p]) + (k : ℤ_[p]) = (p : ℤ_[p]) ^ N := by
      exact_mod_cast (by omega : (p ^ N - 1 - k + 1) + k = p ^ N)
    push_cast at hnat; linear_combination hnat
  rw [volkenbornSum_def, volkenbornSum_def, href, ← smul_sub, ← Finset.sum_sub_distrib,
    show ∑ k ∈ Finset.range (p ^ N), (f (-(k : ℤ_[p])) - f ((p : ℤ_[p]) ^ N - (k : ℤ_[p]))) =
      (-((p : ℚ_[p]) ^ N)) • ∑ k ∈ Finset.range (p ^ N),
        hf.quotient (-(k : ℤ_[p]), (p : ℤ_[p]) ^ N - (k : ℤ_[p])) by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by
        rw [hf.sub_eq_smul_quotient, show ((-(k : ℤ_[p]) - ((p : ℤ_[p]) ^ N - (k : ℤ_[p])) : ℤ_[p])
          : ℚ_[p]) = -((p : ℚ_[p]) ^ N) by push_cast; ring],
    smul_smul, mul_neg, inv_mul_cancel₀ (pow_p_ne_zero N), neg_one_smul]
  congr 1; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [g, hf.quotient_diag]

/-- **Raabe / distribution relation** on `C^1(ℤ_[p], E)` for every `d > 0` (including `p ∣ d`). -/
theorem ContDiffOne.volkenbornIntegral_distribution {f : ℤ_[p] → E} (hf : ContDiffOne f)
    {d : ℕ} (hd : 0 < d) :
    volkenbornIntegral f = (d : ℚ_[p])⁻¹ • ∑ a ∈ Finset.range d,
      volkenbornIntegral (fun x ↦ f ((a : ℤ_[p]) + (d : ℤ_[p]) * x)) := by
  have h2 := (tendsto_finsetSum (Finset.range d) fun a _ ↦
    (hf.comp_affine (a : ℤ_[p]) (d : ℤ_[p])).hasVolkenbornIntegral).const_smul (d : ℚ_[p])⁻¹
  refine tendsto_nhds_unique (hf.tendsto_volkenbornSum_mul hd) (h2.congr fun N ↦ ?_)
  simp only [volkenbornSum_def, ← Finset.smul_sum, smul_smul, Nat.cast_mul, Nat.cast_pow,
    mul_inv_rev, mul_comm ((p : ℚ_[p]) ^ N)⁻¹]; congr 1; rw [sum_range_mul_split]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by congr 1; push_cast; ring
end AffineShiftReflection

/-! ### 5. Mahler binomial integrals, Witt--Carlitz--Bernoulli formulas, and counterexample -/

section MahlerAndBernoulli
variable {p : ℕ} [hp : Fact p.Prime]
private lemma sum_range_choose_eq (M n : ℕ) :
    ∑ k ∈ Finset.range M, k.choose n = M.choose (n + 1) := by
  induction M with
  | zero => simp
  | succ M ih => rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, add_comm]

/-- Hockey-stick evaluation of the Volkenborn integral of the $n$-th Mahler binomial function. -/
theorem hasVolkenbornIntegral_mahler (n : ℕ) :
    HasVolkenbornIntegral (fun x : ℤ_[p] ↦ ((mahler n x : ℤ_[p]) : ℚ_[p]))
      ((-1 : ℚ_[p]) ^ n / (n + 1 : ℚ_[p])) := by
  have hlim : Tendsto (fun N : ℕ ↦ ((n + 1 : ℕ) : ℚ_[p])⁻¹ *
      ((mahler n ((p : ℤ_[p]) ^ N - 1) : ℤ_[p]) : ℚ_[p])) atTop
      (𝓝 (((n + 1 : ℕ) : ℚ_[p])⁻¹ * ((mahler n (-1 : ℤ_[p]) : ℤ_[p]) : ℚ_[p]))) :=
    (((PadicInt.isEmbedding_coe_ringHom.continuous.comp (mahler n).continuous).tendsto
      (-1 : ℤ_[p])).comp (by simpa only [zero_sub] using
        tendsto_p_pow_zero.sub tendsto_const_nhds)).const_mul _
  rw [show ((n + 1 : ℕ) : ℚ_[p])⁻¹ * ((mahler n (-1 : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) =
    (-1 : ℚ_[p]) ^ n / (n + 1 : ℚ_[p]) by rw [mahler_neg_one]; push_cast; ring] at hlim
  refine hlim.congr fun N ↦ Eq.symm ?_
  rw [volkenbornSum_def, smul_eq_mul, show ∑ k ∈ Finset.range (p ^ N),
      ((mahler n (k : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) =
        ((mahler (n + 1) ((p : ℤ_[p]) ^ N) : ℤ_[p]) : ℚ_[p]) by
      simp_rw [mahler_natCast_eq, PadicInt.coe_natCast]
      rw [← Nat.cast_sum, sum_range_choose_eq, ← Nat.cast_pow, mahler_natCast_eq,
        PadicInt.coe_natCast]]
  refine (eq_inv_mul_iff_mul_eq₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))).mpr ?_
  have habs := congrArg (fun z : ℤ_[p] ↦ (z : ℚ_[p])) (mul_mahler_succ n ((p : ℤ_[p]) ^ N))
  simp only [PadicInt.coe_mul, PadicInt.coe_natCast, PadicInt.coe_pow] at habs
  rw [mul_left_comm, habs, inv_mul_cancel_left₀ (pow_p_ne_zero N)]

/-- Volkenborn integral of the $n$-th Mahler binomial function:
$\int_{\mathbb{Z}_p} \binom{x}{n}\,dx = (-1)^n / (n + 1)$. -/
theorem volkenbornIntegral_mahler (n : ℕ) :
    volkenbornIntegral (fun x : ℤ_[p] ↦ ((mahler n x : ℤ_[p]) : ℚ_[p])) =
      (-1 : ℚ_[p]) ^ n / (n + 1 : ℚ_[p]) := (hasVolkenbornIntegral_mahler n).volkenbornIntegral_eq

/-- **Witt--Carlitz--Bernoulli power moment** in `ℚ_[p]`. -/
theorem hasVolkenbornIntegral_pow_padic (k : ℕ) :
    HasVolkenbornIntegral (fun x : ℤ_[p] ↦ (x : ℚ_[p]) ^ k) ((_root_.bernoulli k : ℚ) : ℚ_[p]) := by
  have hpow : Tendsto (fun N : ℕ ↦ (p : ℚ_[p]) ^ N) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <| by
      simpa only [norm_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _)
        (by rw [Padic.norm_p]; exact inv_lt_one_of_one_lt₀ (mod_cast hp.out.one_lt))
  have htail : Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range k,
      ((_root_.bernoulli i * ((k + 1).choose i : ℚ) / (k + 1 : ℚ) : ℚ) : ℚ_[p]) *
        ((p : ℚ_[p]) ^ N) ^ (k - i)) atTop (𝓝 0) := by
    rw [← Finset.sum_const_zero (s := Finset.range k)]
    exact tendsto_finsetSum (Finset.range k) fun i hi ↦ by
      simpa only [zero_pow (Nat.sub_pos_of_lt (Finset.mem_range.mp hi)).ne', mul_zero] using
        (hpow.pow (k - i)).const_mul _
  have hlim := tendsto_const_nhds (x := ((_root_.bernoulli k : ℚ) : ℚ_[p])).add htail
  rw [add_zero] at hlim
  refine hasVolkenbornIntegral_iff.mpr (hlim.congr fun N ↦ Eq.symm ?_)
  have hM0 : ((p ^ N : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero N hp.out.ne_zero)
  have hq : ((p ^ N : ℕ) : ℚ)⁻¹ * ∑ j ∈ Finset.range (p ^ N), (j : ℚ) ^ k = _root_.bernoulli k +
      ∑ i ∈ Finset.range k, (_root_.bernoulli i * ((k + 1).choose i : ℚ) / (k + 1 : ℚ)) *
        ((p ^ N : ℕ) : ℚ) ^ (k - i) := by
    rw [sum_range_pow, Finset.sum_range_succ, Nat.add_sub_cancel_left, pow_one,
      Nat.choose_succ_self_right, show _root_.bernoulli k * ((k + 1 : ℕ) : ℚ) *
        ((p ^ N : ℕ) : ℚ) / (k + 1 : ℚ) = _root_.bernoulli k * ((p ^ N : ℕ) : ℚ) by
        rw [Nat.cast_add, Nat.cast_one]; field_simp [show (k : ℚ) + 1 ≠ 0 by positivity],
      mul_add, add_comm, mul_comm (_root_.bernoulli k), inv_mul_cancel_left₀ hM0, Finset.mul_sum]
    exact congrArg _ <| Finset.sum_congr rfl fun i hi ↦ by
      have := Finset.mem_range.mp hi; rw [show k + 1 - i = (k - i) + 1 by omega, pow_succ]
      field_simp [hM0]
  have hc := congrArg (Rat.castHom ℚ_[p]) hq
  simp only [map_mul, map_inv₀, map_natCast, map_pow, map_sum, map_add, Rat.coe_castHom] at hc
  simpa only [volkenbornSum_def, smul_eq_mul, PadicInt.coe_natCast, Nat.cast_pow] using hc

/-- **Witt--Carlitz--Bernoulli power moment** in `ℚ_[p]`. -/
theorem volkenbornIntegral_pow_padic (k : ℕ) :
    volkenbornIntegral (fun x : ℤ_[p] ↦ (x : ℚ_[p]) ^ k) = ((_root_.bernoulli k : ℚ) : ℚ_[p]) :=
  (hasVolkenbornIntegral_pow_padic k).volkenbornIntegral_eq

section FieldExtension
variable {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K] [Algebra ℚ K]
/-- **Witt--Carlitz--Bernoulli power moment** over any normed field extension `K / ℚ_[p]`. -/
theorem hasVolkenbornIntegral_pow (k : ℕ) :
    HasVolkenbornIntegral (fun x : ℤ_[p] ↦ (algebraMap ℚ_[p] K (x : ℚ_[p])) ^ k)
      (algebraMap ℚ K (_root_.bernoulli k)) := by
  have h := (hasVolkenbornIntegral_pow_padic (p := p) k).map (algMapCLM (p := p) (K := K))
  convert h.congr (fun x ↦ map_pow (algebraMap ℚ_[p] K) (x : ℚ_[p]) k) using 1
  exact DFunLike.congr_fun (Subsingleton.elim
    (algebraMap ℚ K) ((algebraMap ℚ_[p] K).comp (algebraMap ℚ ℚ_[p]))) (_root_.bernoulli k)

/-- **Witt--Carlitz--Bernoulli power moment** over `K / ℚ_[p]`: $\int_{\mathbb{Z}_p} x^k\,dx = B_k$.
-/
theorem volkenbornIntegral_pow (k : ℕ) :
    volkenbornIntegral (fun x : ℤ_[p] ↦ (algebraMap ℚ_[p] K (x : ℚ_[p])) ^ k) =
      algebraMap ℚ K (_root_.bernoulli k) := (hasVolkenbornIntegral_pow k).volkenbornIntegral_eq

/-- **Witt--Carlitz--Bernoulli shifted power moment**: $\int_{\mathbb{Z}_p} (y + x)^k\,dx = B_k(y)$.
-/
theorem volkenbornIntegral_add_pow (y : K) (k : ℕ) :
    volkenbornIntegral (fun x : ℤ_[p] ↦ (y + algebraMap ℚ_[p] K (x : ℚ_[p])) ^ k) =
      Polynomial.aeval y (Polynomial.bernoulli k) := by
  rw [((HasVolkenbornIntegral.sum (Finset.range (k + 1)) fun i _ ↦
      (hasVolkenbornIntegral_pow (p := p) (K := K) (k - i)).map
        (mulLeftCLM (p := p) (y ^ i * (k.choose i : K)))).congr fun x ↦ by
      change ∑ i ∈ Finset.range (k + 1), (y ^ i * (k.choose i : K)) * _ = _
      rw [add_pow]; exact Finset.sum_congr rfl fun _ _ ↦ by ring).volkenbornIntegral_eq,
    Polynomial.bernoulli_def, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    change (y ^ _ * _) * _ = _; rw [Polynomial.aeval_monomial, map_mul, map_natCast]; ring
end FieldExtension
end MahlerAndBernoulli

/-! #### Non-Volkenborn-integrable continuous witness -/

section WitnessDef
variable (p : ℕ) [hp : Fact p.Prime]
/-- Explicit continuous function on $\mathbb{Z}_p$ taking value $p^m$ on the disjoint clopen balls
$B_m = p^{2m} + p^{2m+1}\mathbb{Z}_p$ ($m \ge 1$) and $0$ elsewhere. -/
noncomputable def nonVolkenbornIntegrableWitness (x : ℤ_[p]) : ℚ_[p] :=
  ∑' m : ℕ, if 1 ≤ m ∧ x.appr (2 * m + 1) = p ^ (2 * m) then (p : ℚ_[p]) ^ m else 0
end WitnessDef

section WitnessProps
variable {p : ℕ} [hp : Fact p.Prime]
/-- Definitional unfolding of `PadicInt.nonVolkenbornIntegrableWitness`. -/
theorem nonVolkenbornIntegrableWitness_def (x : ℤ_[p]) :
    nonVolkenbornIntegrableWitness p x =
      ∑' m : ℕ, if 1 ≤ m ∧ x.appr (2 * m + 1) = p ^ (2 * m) then (p : ℚ_[p]) ^ m else 0 := rfl

private lemma appr_ball_disjoint {x : ℤ_[p]} {m₁ m₂ : ℕ}
    (h₁ : x.appr (2 * m₁ + 1) = p ^ (2 * m₁)) (h₂ : x.appr (2 * m₂ + 1) = p ^ (2 * m₂)) :
    m₁ = m₂ := by
  by_contra hne; wlog hlt : m₁ < m₂ generalizing m₁ m₂
  · exact this h₂ h₁ (Ne.symm hne) (by omega)
  have hm := PadicInt.appr_mod_pow x (m := 2 * m₁ + 1) (n := 2 * m₂ + 1) (by omega)
  rw [h₁, h₂, Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow p (by omega))] at hm
  exact pow_ne_zero _ hp.out.ne_zero hm.symm

/-- On the clopen ball $B_m = p^{2m} + p^{2m+1}\mathbb{Z}_p$ ($m \ge 1$), the witness is $p^m$. -/
theorem nonVolkenbornIntegrableWitness_eq_pow {x : ℤ_[p]} {m : ℕ} (hm : 1 ≤ m)
    (hx : ‖x - (p : ℤ_[p]) ^ (2 * m)‖ ≤ (p : ℝ) ^ (-((2 * m + 1 : ℕ) : ℤ))) :
    nonVolkenbornIntegrableWitness p x = (p : ℚ_[p]) ^ m := by
  have ha : x.appr (2 * m + 1) = p ^ (2 * m) :=
    (PadicInt.appr_eq_iff_norm_sub_le x (Nat.pow_lt_pow_right hp.out.one_lt (by omega))).mpr
      (by simpa only [Nat.cast_pow] using hx)
  rw [nonVolkenbornIntegrableWitness_def,
    tsum_eq_single m fun j hj ↦ ite_eq_right fun h ↦ hj (appr_ball_disjoint h.2 ha)]
  exact ite_eq_left ⟨hm, ha⟩

/-- Outside $\bigcup_{m \ge 1} B_m$, `nonVolkenbornIntegrableWitness p` vanishes. -/
theorem nonVolkenbornIntegrableWitness_eq_zero {x : ℤ_[p]}
    (hx : ∀ m : ℕ, 1 ≤ m →
      ¬ (‖x - (p : ℤ_[p]) ^ (2 * m)‖ ≤ (p : ℝ) ^ (-((2 * m + 1 : ℕ) : ℤ)))) :
    nonVolkenbornIntegrableWitness p x = 0 := by
  rw [nonVolkenbornIntegrableWitness_def, show (fun m : ℕ ↦
      if 1 ≤ m ∧ x.appr (2 * m + 1) = p ^ (2 * m) then (p : ℚ_[p]) ^ m else 0) =
      fun _ ↦ 0 from funext fun m ↦ ite_eq_right fun ⟨hm, ha⟩ ↦ hx m hm <| by
    simpa only [Nat.cast_pow] using
      (PadicInt.appr_eq_iff_norm_sub_le x (Nat.pow_lt_pow_right hp.out.one_lt (by omega))).mp ha,
    tsum_zero]

/-- `nonVolkenbornIntegrableWitness p` is continuous on $\mathbb{Z}_p$. -/
theorem continuous_nonVolkenbornIntegrableWitness :
    Continuous (nonVolkenbornIntegrableWitness p) := by
  let term : ℕ → C(ℤ_[p], ℚ_[p]) := fun m ↦
    ⟨fun x ↦ if 1 ≤ m ∧ x.appr (2 * m + 1) = p ^ (2 * m) then (p : ℚ_[p]) ^ m else 0,
      (continuous_of_discreteTopology (f := fun n : ℕ ↦
        if 1 ≤ m ∧ n = p ^ (2 * m) then (p : ℚ_[p]) ^ m else 0)).comp
        (PadicInt.continuous_appr (2 * m + 1))⟩
  have hs : Summable term := summable_of_norm_zero <| squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun m ↦ (ContinuousMap.norm_le (term m) (by positivity : (0 : ℝ) ≤ ((p : ℝ)⁻¹) ^ m)).mpr
      fun x ↦ by change ‖if _ then _ else (0 : ℚ_[p])‖ ≤ _
                 split_ifs; · rw [norm_pow, Padic.norm_p]
                 · rw [norm_zero]; positivity)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (inv_lt_one_of_one_lt₀ (mod_cast hp.out.one_lt)))
  rw [show nonVolkenbornIntegrableWitness p = ⇑(∑' m, term m) from
    funext fun x ↦ (hasSum_apply hs.hasSum x).tsum_eq]
  exact (∑' m, term m).continuous

/-- Exact evaluation of odd partial averages: $S_{2m+1}(f) = \sum_{j=1}^m p^{-(j+1)}$. -/
theorem volkenbornSum_nonVolkenbornIntegrableWitness_odd (m : ℕ) :
    volkenbornSum (nonVolkenbornIntegrableWitness p) (2 * m + 1) =
      ∑ j ∈ Finset.Icc 1 m, ((p : ℚ_[p]) ^ (j + 1))⁻¹ := by
  rw [volkenbornSum_def, smul_eq_mul,
    show ∑ k ∈ Finset.range (p ^ (2 * m + 1)), nonVolkenbornIntegrableWitness p (k : ℤ_[p]) =
        ∑ j ∈ Finset.Icc 1 m, ∑ k ∈ Finset.range (p ^ (2 * m + 1)),
          if k % p ^ (2 * j + 1) = p ^ (2 * j) then (p : ℚ_[p]) ^ j else 0 by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hklt := Finset.mem_range.mp hk
      rw [nonVolkenbornIntegrableWitness_def, tsum_eq_sum (s := Finset.Icc 1 m)]
      · exact Finset.sum_congr rfl fun j hj ↦ by
          rw [PadicInt.appr_natCast, if_congr (and_iff_right (Finset.mem_Icc.mp hj).1) rfl rfl]
      · intro j hj; refine ite_eq_right fun ⟨_, ha⟩ ↦ ?_
        have : m < j := by simp only [Finset.mem_Icc] at hj; omega
        have hlt1 := hklt.trans_le (Nat.pow_le_pow_right hp.out.pos (by omega : 2 * m + 1 ≤ 2 * j))
        rw [PadicInt.appr_natCast,
          Nat.mod_eq_of_lt (hlt1.trans (Nat.pow_lt_pow_right hp.out.one_lt (by omega)))] at ha
        omega, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm := (Finset.mem_Icc.mp hj).2
  have hlt_r : p ^ (2 * j) < p ^ (2 * j + 1) := Nat.pow_lt_pow_right hp.out.one_lt (by omega)
  have hcount : ∑ k ∈ Finset.range (p ^ (2 * m + 1)),
      (if k % p ^ (2 * j + 1) = p ^ (2 * j) then (p : ℚ_[p]) ^ j else 0) =
      (p : ℚ_[p]) ^ (2 * m - j) := by
    rw [show p ^ (2 * m + 1) = p ^ (2 * j + 1) * p ^ (2 * (m - j)) by
          rw [← pow_add]; congr 1; omega,
      sum_range_mul_split, Finset.sum_eq_single (p ^ (2 * j))]
    · simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_r, ↓reduceIte,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, ← pow_add]
      congr 1; omega
    · exact fun r hr hne ↦ Finset.sum_eq_zero fun _ _ ↦ by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Finset.mem_range.mp hr), ite_eq_right hne]
    · exact fun h ↦ absurd (Finset.mem_range.mpr hlt_r) h
  rw [hcount, show 2 * m + 1 = (2 * m - j) + (j + 1) by omega, pow_add, mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ (pow_p_ne_zero _), mul_one]

/-- Exact norm of odd partial averages: $|S_{2m+1}(f)|_p = p^{m+1}$ for all $m \ge 1$. -/
theorem norm_volkenbornSum_nonVolkenbornIntegrableWitness_odd {m : ℕ} (hm : 1 ≤ m) :
    ‖volkenbornSum (nonVolkenbornIntegrableWitness p) (2 * m + 1)‖ = (p : ℝ) ^ (m + 1) := by
  have hnp : ∀ j : ℕ, ‖((p : ℚ_[p]) ^ (j + 1))⁻¹‖ = (p : ℝ) ^ (j + 1) := fun j ↦ by
    rw [norm_inv, norm_pow, Padic.norm_p, inv_pow, inv_inv]
  rw [volkenbornSum_nonVolkenbornIntegrableWitness_odd,
    show Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
  have hrest : ‖∑ j ∈ Finset.Icc 1 (m - 1), ((p : ℚ_[p]) ^ (j + 1))⁻¹‖ < (p : ℝ) ^ (m + 1) :=
    (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j hj ↦ by
      rw [hnp]; exact pow_le_pow_right₀ (mod_cast hp.out.one_lt.le)
        (by have := (Finset.mem_Icc.mp hj).2; omega)).trans_lt
      (pow_lt_pow_right₀ (mod_cast hp.out.one_lt) (Nat.lt_succ_self m))
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hnp]; exact hrest.ne'),
    hnp, max_eq_left hrest.le]

/-- `nonVolkenbornIntegrableWitness p` is NOT Volkenborn integrable on $\mathbb{Z}_p$. -/
theorem not_volkenbornIntegrable_nonVolkenbornIntegrableWitness :
    ¬ VolkenbornIntegrable (nonVolkenbornIntegrableWitness p) := by
  rintro ⟨I, hI⟩
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp (hI.comp (tendsto_atTop_mono
    (fun m : ℕ ↦ by change m ≤ 2 * m + 1; omega) tendsto_id)).norm 1 zero_lt_one
  obtain ⟨m, hm_ge⟩ := exists_nat_gt (‖I‖ + 1); let k := max M (max m 1)
  have hk := hM k (le_max_left _ _)
  rw [Function.comp_apply, norm_volkenbornSum_nonVolkenbornIntegrableWitness_odd
    (le_trans (le_max_right m 1) (le_max_right _ _)), Real.dist_eq] at hk
  have hpow : ((k + 1 : ℕ) : ℝ) < (p : ℝ) ^ (k + 1) := by
    exact_mod_cast Nat.lt_pow_self hp.out.one_lt (n := k + 1)
  have hkm : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_trans (le_max_left m 1) (le_max_right _ _)
  have := abs_lt.mp hk; push_cast at hpow; linarith
end WitnessProps

/-! ### 6. Iterated (multivariate) Volkenborn integration and Fubini factorization -/

section Iterated
variable {p : ℕ} [hp : Fact p.Prime] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℚ_[p] E]
/-- Iterated (multivariate) Volkenborn integral of `(Fin r → ℤ_[p]) → E` by recursion on `r`. -/
noncomputable def iteratedVolkenbornIntegral : ∀ (r : ℕ), ((Fin r → ℤ_[p]) → E) → E
  | 0, f => f Fin.elim0
  | r + 1, f => volkenbornIntegral fun x ↦ iteratedVolkenbornIntegral r fun xs ↦ f (Fin.cons x xs)

@[simp, grind =] theorem iteratedVolkenbornIntegral_zero (f : (Fin 0 → ℤ_[p]) → E) :
    iteratedVolkenbornIntegral 0 f = f Fin.elim0 := rfl

theorem iteratedVolkenbornIntegral_succ (r : ℕ) (f : (Fin (r + 1) → ℤ_[p]) → E) :
    iteratedVolkenbornIntegral (r + 1) f =
      volkenbornIntegral fun x ↦ iteratedVolkenbornIntegral r fun xs ↦ f (Fin.cons x xs) := rfl

theorem iteratedVolkenbornIntegral_one (f : (Fin 1 → ℤ_[p]) → E) :
    iteratedVolkenbornIntegral 1 f = volkenbornIntegral (fun x ↦ f (fun _ ↦ x)) :=
  volkenbornIntegral_congr fun _ ↦ congrArg f (funext fun i ↦ by fin_cases i; rfl)

theorem iteratedVolkenbornIntegral_congr {r : ℕ} {f g : (Fin r → ℤ_[p]) → E}
    (h : ∀ xs, f xs = g xs) : iteratedVolkenbornIntegral r f = iteratedVolkenbornIntegral r g := by
  induction r with
  | zero => exact h Fin.elim0
  | succ r ih => exact volkenbornIntegral_congr fun x ↦ ih fun xs ↦ h (Fin.cons x xs)

@[simp] theorem iteratedVolkenbornIntegral_const (r : ℕ) (c : E) :
    iteratedVolkenbornIntegral r (fun _ : Fin r → ℤ_[p] ↦ c) = c := by
  induction r with | zero => rfl | succ r ih => simp [iteratedVolkenbornIntegral_succ, ih]

/-- Recursive integrability predicate for the iterated Volkenborn integral. -/
def IteratedVolkenbornIntegrable : ∀ (r : ℕ), ((Fin r → ℤ_[p]) → E) → Prop
  | 0, _ => True
  | r + 1, f => (∀ x : ℤ_[p], IteratedVolkenbornIntegrable r fun xs ↦ f (Fin.cons x xs)) ∧
    VolkenbornIntegrable fun x : ℤ_[p] ↦ iteratedVolkenbornIntegral r fun xs ↦ f (Fin.cons x xs)

@[simp] theorem iteratedVolkenbornIntegrable_zero (f : (Fin 0 → ℤ_[p]) → E) :
    IteratedVolkenbornIntegrable 0 f := trivial

theorem iteratedVolkenbornIntegrable_succ_iff {r : ℕ} {f : (Fin (r + 1) → ℤ_[p]) → E} :
    IteratedVolkenbornIntegrable (r + 1) f ↔
      (∀ x : ℤ_[p], IteratedVolkenbornIntegrable r fun xs ↦ f (Fin.cons x xs)) ∧
      VolkenbornIntegrable fun x : ℤ_[p] ↦
        iteratedVolkenbornIntegral r fun xs ↦ f (Fin.cons x xs) := Iff.rfl

theorem IteratedVolkenbornIntegrable.congr {r : ℕ} {f g : (Fin r → ℤ_[p]) → E}
    (hf : IteratedVolkenbornIntegrable r f) (h : ∀ xs, f xs = g xs) :
    IteratedVolkenbornIntegrable r g := by
  induction r with
  | zero => trivial
  | succ r ih => exact ⟨fun x ↦ ih (hf.1 x) fun xs ↦ h (Fin.cons x xs),
      hf.2.congr fun x ↦ iteratedVolkenbornIntegral_congr fun xs ↦ h (Fin.cons x xs)⟩

theorem IteratedVolkenbornIntegrable.const (r : ℕ) (c : E) :
    IteratedVolkenbornIntegrable r (fun _ : Fin r → ℤ_[p] ↦ c) := by
  induction r with
  | zero => trivial
  | succ r ih => exact ⟨fun _ ↦ ih, by simpa only [iteratedVolkenbornIntegral_const] using .const c⟩

theorem IteratedVolkenbornIntegrable.add {r : ℕ} {f g : (Fin r → ℤ_[p]) → E}
    (hf : IteratedVolkenbornIntegrable r f) (hg : IteratedVolkenbornIntegrable r g) :
    IteratedVolkenbornIntegrable r (fun xs ↦ f xs + g xs) ∧
      iteratedVolkenbornIntegral r (fun xs ↦ f xs + g xs) =
        iteratedVolkenbornIntegral r f + iteratedVolkenbornIntegral r g := by
  induction r with
  | zero => exact ⟨trivial, rfl⟩
  | succ r ih =>
    have hi := fun x ↦ ih (hf.1 x) (hg.1 x)
    exact ⟨⟨fun x ↦ (hi x).1, (hf.2.add hg.2).congr fun x ↦ (hi x).2.symm⟩, by
      rw [iteratedVolkenbornIntegral_succ, volkenbornIntegral_congr fun x ↦ (hi x).2]
      exact volkenbornIntegral_add hf.2 hg.2⟩

theorem iteratedVolkenbornIntegral_add {r : ℕ} {f g : (Fin r → ℤ_[p]) → E}
    (hf : IteratedVolkenbornIntegrable r f) (hg : IteratedVolkenbornIntegrable r g) :
    iteratedVolkenbornIntegral r (fun xs ↦ f xs + g xs) =
      iteratedVolkenbornIntegral r f + iteratedVolkenbornIntegral r g := (hf.add hg).2

theorem IteratedVolkenbornIntegrable.map {F : Type*} [NormedAddCommGroup F] [NormedSpace ℚ_[p] F]
    (T : E →L[ℚ_[p]] F) {r : ℕ} {f : (Fin r → ℤ_[p]) → E} (hf : IteratedVolkenbornIntegrable r f) :
    IteratedVolkenbornIntegrable r (fun xs ↦ T (f xs)) ∧
      T (iteratedVolkenbornIntegral r f) = iteratedVolkenbornIntegral r (fun xs ↦ T (f xs)) := by
  induction r with
  | zero => exact ⟨trivial, rfl⟩
  | succ r ih =>
    have hi := fun x ↦ ih (hf.1 x)
    exact ⟨⟨fun x ↦ (hi x).1, (hf.2.map T).congr fun x ↦ (hi x).2⟩, by
      rw [iteratedVolkenbornIntegral_succ, iteratedVolkenbornIntegral_succ,
        T.map_volkenbornIntegral hf.2]; exact volkenbornIntegral_congr fun x ↦ (hi x).2⟩

theorem IteratedVolkenbornIntegrable.smul {r : ℕ} (c : ℚ_[p]) {f : (Fin r → ℤ_[p]) → E}
    (hf : IteratedVolkenbornIntegrable r f) : IteratedVolkenbornIntegrable r (fun xs ↦ c • f xs) :=
  (hf.map (c • ContinuousLinearMap.id ℚ_[p] E)).1

theorem iteratedVolkenbornIntegral_smul {r : ℕ} (c : ℚ_[p]) {f : (Fin r → ℤ_[p]) → E}
    (hf : IteratedVolkenbornIntegrable r f) :
    iteratedVolkenbornIntegral r (fun xs ↦ c • f xs) = c • iteratedVolkenbornIntegral r f :=
  (hf.map (c • ContinuousLinearMap.id ℚ_[p] E)).2.symm

theorem IteratedVolkenbornIntegrable.sum {ι : Type*} (s : Finset ι) {r : ℕ}
    {f : ι → (Fin r → ℤ_[p]) → E} (hf : ∀ i ∈ s, IteratedVolkenbornIntegrable r (f i)) :
    IteratedVolkenbornIntegrable r (fun xs ↦ ∑ i ∈ s, f i xs) ∧
      iteratedVolkenbornIntegral r (fun xs ↦ ∑ i ∈ s, f i xs) =
        ∑ i ∈ s, iteratedVolkenbornIntegral r (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using
      ⟨IteratedVolkenbornIntegrable.const r (0 : E), iteratedVolkenbornIntegral_const r (0 : E)⟩
  | insert a s ha ih =>
    have ⟨hs_int, hs_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [show (fun xs ↦ ∑ i ∈ insert a s, f i xs) = fun xs ↦ f a xs + ∑ i ∈ s, f i xs from
      funext fun xs ↦ Finset.sum_insert ha, Finset.sum_insert ha, ← hs_eq]
    exact (hf a (Finset.mem_insert_self a s)).add hs_int

theorem iteratedVolkenbornIntegral_sum {ι : Type*} (s : Finset ι) {r : ℕ}
    {f : ι → (Fin r → ℤ_[p]) → E} (hf : ∀ i ∈ s, IteratedVolkenbornIntegrable r (f i)) :
    iteratedVolkenbornIntegral r (fun xs ↦ ∑ i ∈ s, f i xs) =
      ∑ i ∈ s, iteratedVolkenbornIntegral r (f i) := (IteratedVolkenbornIntegrable.sum s hf).2

section Fubini
variable {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
private lemma mulLeft_iteratedVolkenborn {r : ℕ} (c : K) {f : (Fin r → ℤ_[p]) → K}
    (hf : IteratedVolkenbornIntegrable r f) :
    IteratedVolkenbornIntegrable r (fun xs ↦ c * f xs) ∧
      iteratedVolkenbornIntegral r (fun xs ↦ c * f xs) = c * iteratedVolkenbornIntegral r f :=
  let h := hf.map (mulLeftCLM (p := p) c); ⟨h.1, h.2.symm⟩

/-- **Fubini / product factorization** for the iterated Volkenborn integral. -/
theorem IteratedVolkenbornIntegrable.prod {r : ℕ} {g : Fin r → ℤ_[p] → K}
    (hg : ∀ j : Fin r, VolkenbornIntegrable (g j)) :
    IteratedVolkenbornIntegrable r (fun xs ↦ ∏ j : Fin r, g j (xs j)) ∧
      iteratedVolkenbornIntegral r (fun xs ↦ ∏ j : Fin r, g j (xs j)) =
        ∏ j : Fin r, volkenbornIntegral (g j) := by
  induction r with
  | zero => simp only [Finset.univ_eq_empty, Finset.prod_empty]; exact ⟨trivial, rfl⟩
  | succ r ih =>
    have htail := ih (g := fun j ↦ g j.succ) fun j ↦ hg j.succ
    have hsp : ∀ x xs, ∏ j : Fin (r + 1), g j ((Fin.cons x xs : Fin (r + 1) → ℤ_[p]) j) =
        g 0 x * ∏ j : Fin r, g j.succ (xs j) := fun _ _ ↦ by rw [Fin.prod_univ_succ]; rfl
    have heq : ∀ x, iteratedVolkenbornIntegral r
        (fun xs ↦ ∏ j : Fin (r + 1), g j ((Fin.cons x xs : Fin (r + 1) → ℤ_[p]) j)) =
        (∏ j : Fin r, volkenbornIntegral (g j.succ)) * g 0 x := fun x ↦ by
      rw [iteratedVolkenbornIntegral_congr (hsp x),
        (mulLeft_iteratedVolkenborn (p := p) (g 0 x) htail.1).2, htail.2, mul_comm]
    let R := mulLeftCLM (p := p) (∏ j : Fin r, volkenbornIntegral (g j.succ))
    refine ⟨⟨fun x ↦ (mulLeft_iteratedVolkenborn (p := p) (g 0 x) htail.1).1.congr
        fun xs ↦ (hsp x xs).symm, ((hg 0).map R).congr fun x ↦ (heq x).symm⟩, ?_⟩
    rw [iteratedVolkenbornIntegral_succ, volkenbornIntegral_congr heq]
    exact (R.map_volkenbornIntegral (hg 0)).symm.trans (by
      change (∏ j : Fin r, volkenbornIntegral (g j.succ)) * volkenbornIntegral (g 0) = _
      rw [Fin.prod_univ_succ, mul_comm])

/-- Product factorization of the iterated Volkenborn integral. -/
theorem iteratedVolkenbornIntegral_prod {r : ℕ} {g : Fin r → ℤ_[p] → K}
    (hg : ∀ j : Fin r, VolkenbornIntegrable (g j)) :
    iteratedVolkenbornIntegral r (fun xs ↦ ∏ j : Fin r, g j (xs j)) =
      ∏ j : Fin r, volkenbornIntegral (g j) := (IteratedVolkenbornIntegrable.prod hg).2

/-- Linearity of the iterated Volkenborn integral on finite linear combinations of products. -/
theorem iteratedVolkenbornIntegral_sum_prod {ι : Type*} (s : Finset ι) {r : ℕ} (c : ι → K)
    {g : ι → Fin r → ℤ_[p] → K} (hg : ∀ i ∈ s, ∀ j : Fin r, VolkenbornIntegrable (g i j)) :
    iteratedVolkenbornIntegral r (fun xs ↦ ∑ i ∈ s, c i * ∏ j : Fin r, g i j (xs j)) =
      ∑ i ∈ s, c i * ∏ j : Fin r, volkenbornIntegral (g i j) := by
  have hp_i := fun i hi ↦
    mulLeft_iteratedVolkenborn (p := p) (c i) (IteratedVolkenbornIntegrable.prod (hg i hi)).1
  rw [iteratedVolkenbornIntegral_sum s fun i hi ↦ (hp_i i hi).1]
  exact Finset.sum_congr rfl fun i hi ↦ by
    rw [(hp_i i hi).2, iteratedVolkenbornIntegral_prod (hg i hi)]

private noncomputable abbrev shiftPow (y : K) (r k : ℕ) (xs : Fin r → ℤ_[p]) : K :=
  (y + ∑ j : Fin r, algebraMap ℚ_[p] K (xs j : ℚ_[p])) ^ k

private lemma shiftPow_cons {r : ℕ} (y : K) (k : ℕ) (x : ℤ_[p]) (xs : Fin r → ℤ_[p]) :
    shiftPow (p := p) y (r + 1) k (Fin.cons x xs) = ∑ i ∈ Finset.range (k + 1),
      ((k.choose i : K) * (algebraMap ℚ_[p] K (x : ℚ_[p])) ^ i) *
        shiftPow (p := p) y r (k - i) xs := by
  change (y + ∑ j : Fin (r + 1),
    algebraMap ℚ_[p] K (((Fin.cons x xs : Fin (r + 1) → ℤ_[p]) j : ℤ_[p]) : ℚ_[p])) ^ k = _
  rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
  rw [← add_assoc, add_comm y, add_assoc, add_pow]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma shiftPow_step {r : ℕ} (y : K) (k : ℕ)
    (hih : ∀ j, IteratedVolkenbornIntegrable r (shiftPow (p := p) y r j)) :
    HasVolkenbornIntegral
      (fun x : ℤ_[p] ↦ iteratedVolkenbornIntegral r fun xs ↦ shiftPow (p := p) y (r + 1) k
        (Fin.cons x xs))
      (∑ i ∈ Finset.range (k + 1),
        (k.choose i : K) * algebraMap ℚ_[p] K ((_root_.bernoulli i : ℚ) : ℚ_[p]) *
          iteratedVolkenbornIntegral r (shiftPow (p := p) y r (k - i))) := by
  let c : ℕ → K := fun i ↦
    (k.choose i : K) * iteratedVolkenbornIntegral r (shiftPow (p := p) y r (k - i))
  have hs := HasVolkenbornIntegral.sum (Finset.range (k + 1)) fun i _ ↦
    ((hasVolkenbornIntegral_pow_padic (p := p) i).map (algMapCLM (p := p) (K := K))).map
      (mulLeftCLM (p := p) (c i))
  convert hs.congr (fun x ↦ Eq.symm ?_) using 1
  · exact Finset.sum_congr rfl fun i _ ↦ by
      change (k.choose i : K) * _ * _ = c i * algebraMap ℚ_[p] K ((_root_.bernoulli i : ℚ) : ℚ_[p])
      dsimp only [c]; ring
  · rw [iteratedVolkenbornIntegral_congr (shiftPow_cons (p := p) y k x),
      iteratedVolkenbornIntegral_sum (Finset.range (k + 1)) fun i _ ↦
        (mulLeft_iteratedVolkenborn (p := p) _ (hih (k - i))).1]
    exact Finset.sum_congr rfl fun i _ ↦ by
      change _ = c i * algebraMap ℚ_[p] K ((x : ℚ_[p]) ^ i)
      rw [(mulLeft_iteratedVolkenborn (p := p) _ (hih (k - i))).2, map_pow]; dsimp only [c]; ring

/-- Iterated integrability of `(y + x₁ + ⋯ + xᵣ)^k`. -/
theorem iteratedVolkenbornIntegrable_add_sum_pow (r : ℕ) (y : K) (k : ℕ) :
    IteratedVolkenbornIntegrable r
      (fun xs : Fin r → ℤ_[p] ↦ (y + ∑ j : Fin r, algebraMap ℚ_[p] K (xs j : ℚ_[p])) ^ k) := by
  change IteratedVolkenbornIntegrable r (shiftPow (p := p) y r k)
  induction r generalizing y k with
  | zero => trivial
  | succ r ih =>
    exact ⟨fun x ↦ (IteratedVolkenbornIntegrable.sum (Finset.range (k + 1)) fun i _ ↦
        (mulLeft_iteratedVolkenborn (p := p) _ (ih y (k - i))).1).1.congr
        fun xs ↦ (shiftPow_cons (p := p) y k x xs).symm,
      (shiftPow_step (p := p) y k (ih y)).volkenbornIntegrable⟩

/-- Step recursion for the iterated Volkenborn integral of `(y + x₁ + ⋯ + xᵣ)^k`. -/
theorem iteratedVolkenbornIntegral_add_sum_pow_succ [Algebra ℚ K] (r : ℕ) (y : K) (k : ℕ) :
    iteratedVolkenbornIntegral (r + 1)
      (fun xs : Fin (r + 1) → ℤ_[p] ↦
        (y + ∑ j : Fin (r + 1), algebraMap ℚ_[p] K (xs j : ℚ_[p])) ^ k) =
      ∑ i ∈ Finset.range (k + 1),
        (k.choose i : K) * algebraMap ℚ K (_root_.bernoulli i) *
          iteratedVolkenbornIntegral r (fun xs : Fin r → ℤ_[p] ↦
            (y + ∑ j : Fin r, algebraMap ℚ_[p] K (xs j : ℚ_[p])) ^ (k - i)) := by
  refine (shiftPow_step (p := p) y k fun j ↦
    iteratedVolkenbornIntegrable_add_sum_pow (p := p) r y j).volkenbornIntegral_eq.trans ?_
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [show algebraMap ℚ_[p] K ((_root_.bernoulli i : ℚ) : ℚ_[p]) =
        algebraMap ℚ K (_root_.bernoulli i) from
      DFunLike.congr_fun (Subsingleton.elim
        ((algebraMap ℚ_[p] K).comp (algebraMap ℚ ℚ_[p])) (algebraMap ℚ K)) _]
end Fubini
end Iterated

end PadicInt
