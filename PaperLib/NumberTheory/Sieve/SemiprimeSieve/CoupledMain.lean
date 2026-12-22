module

public import Mathlib.Order.Filter.Tendsto
public import Mathlib.Topology.Instances.Real.Lemmas
public import PaperLib.NumberTheory.Sieve.SemiprimeSieve.Defs
public import PaperLib.NumberTheory.Sieve.SemiprimeSieve.Functionals
public import PaperLib.NumberTheory.Sieve.SemiprimeSieve.SonoSieveError
import PaperLib.NumberTheory.Sieve.SemiprimeSieve.SieveLambdaShift
import PaperLib.NumberTheory.Sieve.SemiprimeSieve.SieveIntegration
import PaperLib.NumberTheory.Sieve.SemiprimeSieve.PrimeAsymptotics
import PaperLib.NumberTheory.Sieve.SemiprimeSieve.BilinearApprox
import PaperLib.NumberTheory.Sieve.SemiprimeSieve.SonoSieveMain

/-!
# Sono's Semiprime Sieve: Main-Term Asymptotics for $S_{2,AB}$ and $S_{2,B}$

This module proves the main-term asymptotic evaluations for the prime-factor bilinear forms
$S_{2,AB}^{(m)}$ and $S_{2,B}^{(m)}$ in Sono's $E_2$-number sieve (Sono 2020, Proposition 5.4,
Section 6), completing the main-term half of the unconditional proof of
`PaperLib.SemiprimeSieve.sono_sieve_asymptotic`.

## Main results

- `PaperLib.SemiprimeSieve.tendsto_sonoS2ABMain_div`:
  $2 S_{2,AB,\mathrm{main}}^{(m)} / \mathrm{NF}_{d+1}(N) \to
  -(\theta - 2\delta)\, L_{d+1,0}^{(m)}(F)$.
- `PaperLib.SemiprimeSieve.tendsto_sonoS2BMain_div`:
  $S_{2,B,\mathrm{main}}^{(m)} / \mathrm{NF}_{d+1}(N) \to M_{d+1,0}^{(m)}(F)$.

## References

- K. Sono, *Small gaps between the set of products of at most two primes*, J. Math. Soc. Japan
  **72** (2020), no. 1, 81--118, Proposition 5.4 and Section 6. DOI: 10.2969/jmsj/74937493.
* Genheng Zhao, *A note on large clusters of $E_2$-numbers*, arXiv:2609.35548 (2026) (source
  licensed under CC BY 4.0).
-/

open Filter Finset MeasureTheory SemiprimeSieve
open scoped Topology

namespace PaperLib.SemiprimeSieve

public section

private noncomputable def sonoS2BilinP1 {d : ℕ} (W R : ℕ) (m : Fin (d + 1))
    (y₁ y₂ : (Fin (d + 1) → ℕ) → ℝ) : ℝ :=
  ∑ v₁' ∈ Nat.selbergSupportFinset d W R,
    ∑ v₂' ∈ Nat.selbergSupportFinset d W R,
      if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
        Nat.selbergTupleLambda W R y₁ (m.insertNth 1 v₁') *
          Nat.selbergTupleLambda W R y₂ (m.insertNth 1 v₂') /
          ∏ j : Fin d, ((Nat.lcm (v₁' j) (v₂' j)).totient : ℝ)
      else 0

private lemma tendsto_floor_wTrickCutoff_atTop :
    Tendsto (fun N : ℕ ↦ ⌊wTrickCutoff N⌋₊) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  obtain ⟨N₀, hN₀⟩ := Filter.tendsto_atTop_atTop.mp tendsto_wTrickCutoff_atTop (b : ℝ)
  exact ⟨N₀, fun N hN ↦ Nat.le_floor (hN₀ N hN)⟩

private lemma tendsto_floor_rpow_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (fun N : ℕ ↦ (⌊(N : ℝ) ^ α⌋₊ : ℝ)) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  obtain ⟨N₀, hN₀⟩ := Filter.tendsto_atTop_atTop.mp
    ((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop) (max 0 b + 1)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have h1 : max 0 b + 1 ≤ (N : ℝ) ^ α := hN₀ N hN
  linarith [Nat.lt_floor_add_one ((N : ℝ) ^ α), le_max_right (0 : ℝ) b]

private lemma p1_bounds_of_mem {N p₁ : ℕ} {θ η δ : ℝ}
    (hp₁ : p₁ ∈ (Finset.Ioo ⌊(N : ℝ) ^ η⌋₊ ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊).filter Nat.Prime) :
    p₁.Prime ∧ (N : ℝ) ^ η < (p₁ : ℝ) ∧ (p₁ : ℝ) < (N : ℝ) ^ (θ / 2 - δ) ∧
      ⌊(N : ℝ) ^ η⌋₊ < p₁ := by
  rcases Finset.mem_filter.mp hp₁ with ⟨hioo, hpr⟩
  rcases Finset.mem_Ioo.mp hioo with ⟨hlo, hhi⟩
  have hgt : (N : ℝ) ^ η < (p₁ : ℝ) :=
    (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hlo)
  have hlt : (p₁ : ℝ) < (N : ℝ) ^ (θ / 2 - δ) := by
    by_contra hge
    push Not at hge
    exact (Nat.ceil_le.mpr hge).not_gt hhi
  exact ⟨hpr, hgt, hlt, hlo⟩

private lemma eventually_unif_piFlat_div_err
    {θ δ η : ℝ} (hθ₁ : θ ≤ 1) (hδ₀ : 0 < δ) (_hδ₁ : δ < θ / 2)
    (_hη₀ : 0 < η) (_hη₁ : η < min (1 / 4) (θ / 2 - δ)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∀ p₁ ∈ (Finset.Ioo ⌊(N : ℝ) ^ η⌋₊ ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊).filter Nat.Prime,
        |(piFlat (N / p₁) : ℝ) / ((N : ℝ) / Real.log (N : ℝ)) -
          (p₁ : ℝ)⁻¹ / (1 - Real.log (p₁ : ℝ) / Real.log (N : ℝ))| ≤
          ε * (p₁ : ℝ)⁻¹ := by
  intro ε hε
  have hexp_lt : θ / 2 - δ < 1 / 2 := by linarith
  set δ₁ : ℝ := min (1 / 4) (ε / 16)
  have hδ₁_pos : 0 < δ₁ := by dsimp [δ₁]; positivity
  have hδ₁_le1 : δ₁ ≤ 1 / 4 := min_le_left _ _
  have hδ₁_le2 : δ₁ ≤ ε / 16 := min_le_right _ _
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp tendsto_piFlat_div δ₁ hδ₁_pos
  have hsqrt_atTop : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (1 / 2 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
  have hlog_atTop : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev1 : ∀ᶠ N : ℕ in atTop, (max (M₀ + 4) 16 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
    hsqrt_atTop.eventually (eventually_ge_atTop _)
  have hev2 : ∀ᶠ N : ℕ in atTop, 1 / δ₁ ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
    hsqrt_atTop.eventually (eventually_ge_atTop _)
  have hev3 : ∀ᶠ N : ℕ in atTop, 4 * Real.log 2 / δ₁ + 4 * Real.log 2 ≤ Real.log (N : ℝ) :=
    hlog_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [eventually_ge_atTop 16, hev1, hev2, hev3] with N hN16 hN_sq hN_d1 hN_log
  intro p₁ hp₁
  rcases p1_bounds_of_mem hp₁ with ⟨hpr, _, hp₁_lt, _⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hp₁_pos : (0 : ℝ) < (p₁ : ℝ) := Nat.cast_pos.mpr hpr.pos
  set x : ℝ := (N : ℝ) / (p₁ : ℝ)
  set M : ℕ := N / p₁
  have hx_ge_sq : (N : ℝ) ^ (1 / 2 : ℝ) ≤ x := by
    dsimp [x]
    rw [le_div_iff₀ hp₁_pos]
    calc (N : ℝ) ^ (1 / 2 : ℝ) * (p₁ : ℝ)
        ≤ (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (θ / 2 - δ) :=
          mul_le_mul_of_nonneg_left hp₁_lt.le (by positivity)
      _ = (N : ℝ) ^ (1 / 2 + (θ / 2 - δ)) := (Real.rpow_add hN_pos _ _).symm
      _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1.le (by linarith)
      _ = (N : ℝ) := Real.rpow_one _
  have hx_ge4 : (4 : ℝ) ≤ x := by
    have : (16 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := (le_max_right _ _).trans hN_sq
    linarith
  have hx_pos : 0 < x := by linarith
  have hM_le_x : (M : ℝ) ≤ x := Nat.cast_div_le
  have hx_sub1_lt_M : x - 1 < (M : ℝ) := by
    dsimp [x, M]
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hp₁_pos]
    have hlt : N < (N / p₁ + 1) * p₁ := by
      have h1 := Nat.div_add_mod N p₁
      have h2 := Nat.mod_lt N hpr.pos
      nlinarith
    have hlt' : (N : ℝ) < (((N / p₁ + 1) * p₁ : ℕ) : ℝ) := Nat.cast_lt.mpr hlt
    push_cast at hlt'
    linarith
  have hM_ge_M0 : M₀ ≤ M := by
    have h1 : (M₀ : ℝ) + 4 ≤ x :=
      (le_trans (by exact_mod_cast (le_max_left (M₀ + 4) 16)) hN_sq).trans hx_ge_sq
    have h2 : (M₀ : ℝ) < (M : ℝ) := by linarith
    exact_mod_cast h2.le
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by linarith)
  set ξ : ℝ := Real.log (p₁ : ℝ) / Real.log (N : ℝ)
  have hξ_lt : ξ < θ / 2 - δ := by
    dsimp [ξ]
    rw [div_lt_iff₀ hlogN]
    calc Real.log (p₁ : ℝ) < Real.log ((N : ℝ) ^ (θ / 2 - δ)) :=
          Real.log_lt_log hp₁_pos hp₁_lt
      _ = (θ / 2 - δ) * Real.log (N : ℝ) := Real.log_rpow hN_pos _
  have h1mξ_ge : (1 / 2 : ℝ) ≤ 1 - ξ := by linarith
  have h1mξ_pos : 0 < 1 - ξ := by linarith
  have hlogx_eq : Real.log x = (1 - ξ) * Real.log (N : ℝ) := by
    dsimp [x, ξ]
    rw [Real.log_div hN_pos.ne' hp₁_pos.ne']
    field_simp [hlogN.ne']
  have hf1 : |(piFlat M : ℝ) / ((M : ℝ) / Real.log (M : ℝ)) - 1| ≤ δ₁ := by
    have := hM₀ M hM_ge_M0
    rw [Real.dist_eq] at this
    exact this.le
  have hf2 : |(M : ℝ) / x - 1| ≤ δ₁ := by
    have h1 : 1 - 1 / x ≤ (M : ℝ) / x := by
      have := div_le_div_of_nonneg_right hx_sub1_lt_M.le hx_pos.le
      rwa [sub_div, div_self hx_pos.ne'] at this
    have h2 : (M : ℝ) / x ≤ 1 := (div_le_one hx_pos).mpr hM_le_x
    have hinv : 1 / x ≤ δ₁ := by
      rw [div_le_iff₀ hx_pos]
      have h3 : 1 ≤ δ₁ * (N : ℝ) ^ (1 / 2 : ℝ) := by
        have := (div_le_iff₀ hδ₁_pos).mp hN_d1; linarith
      exact h3.trans (mul_le_mul_of_nonneg_left hx_ge_sq hδ₁_pos.le)
    rw [abs_le]
    constructor <;> linarith
  have hf3 : |Real.log x / Real.log (M : ℝ) - 1| ≤ δ₁ := by
    have hlogM_le : Real.log (M : ℝ) ≤ Real.log x := Real.log_le_log hM_pos hM_le_x
    have hlog_diff : Real.log x - Real.log (M : ℝ) ≤ Real.log 2 := by
      rw [← Real.log_div hx_pos.ne' hM_pos.ne']
      exact Real.log_le_log (div_pos hx_pos hM_pos) ((div_le_iff₀ hM_pos).mpr (by linarith))
    have hlogM_ge : Real.log (N : ℝ) / 2 - Real.log 2 ≤ Real.log (M : ℝ) := by
      have hlogx_ge : Real.log (N : ℝ) / 2 ≤ Real.log x := by rw [hlogx_eq]; nlinarith
      linarith
    have hlog2_nn : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hlog2_div_nn : (0 : ℝ) ≤ Real.log 2 / δ₁ := div_nonneg hlog2_nn hδ₁_pos.le
    have h4eq : 4 * Real.log 2 / δ₁ = 4 * (Real.log 2 / δ₁) := by ring
    have hlogM_ge_div : Real.log 2 / δ₁ ≤ Real.log (M : ℝ) := by linarith
    have hsub_eq : Real.log x / Real.log (M : ℝ) - 1 =
        (Real.log x - Real.log (M : ℝ)) / Real.log (M : ℝ) := by
      field_simp [hlogM_pos.ne']
    rw [hsub_eq, abs_of_nonneg (div_nonneg (by linarith) hlogM_pos.le), div_le_iff₀ hlogM_pos]
    have hmul := (div_le_iff₀ hδ₁_pos).mp hlogM_ge_div
    linarith
  set a := (piFlat M : ℝ) / ((M : ℝ) / Real.log (M : ℝ))
  set b := (M : ℝ) / x
  set c := Real.log x / Real.log (M : ℝ)
  have hf1' : |a - 1| ≤ δ₁ := hf1
  have h1abs : |(1 : ℝ)| = 1 := abs_one
  have ha_bd : |a| ≤ 2 := by linarith [abs_sub_abs_le_abs_sub a 1]
  have hb_bd : |b| ≤ 2 := by linarith [abs_sub_abs_le_abs_sub b 1]
  have habc : |a * b * c - 1| ≤ 8 * δ₁ := by
    have hsplit : a * b * c - 1 = a * b * (c - 1) + a * (b - 1) + (a - 1) := by ring
    rw [hsplit]
    calc |a * b * (c - 1) + a * (b - 1) + (a - 1)|
        ≤ |a * b * (c - 1) + a * (b - 1)| + |a - 1| := abs_add_le _ _
      _ ≤ |a * b * (c - 1)| + |a * (b - 1)| + |a - 1| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ = |a| * |b| * |c - 1| + |a| * |b - 1| + |a - 1| := by simp only [abs_mul]
      _ ≤ 2 * 2 * δ₁ + 2 * δ₁ + δ₁ := by
          have h1 : |a| * |b| ≤ 2 * 2 := mul_le_mul ha_bd hb_bd (abs_nonneg _) (by norm_num)
          have h2 : |a| * |b| * |c - 1| ≤ (2 * 2) * δ₁ :=
            mul_le_mul h1 hf3 (abs_nonneg _) (by norm_num)
          have h3 : |a| * |b - 1| ≤ 2 * δ₁ :=
            mul_le_mul ha_bd hf2 (abs_nonneg _) (by norm_num)
          linarith
      _ ≤ 8 * δ₁ := by linarith
  have hident :
      (piFlat M : ℝ) / ((N : ℝ) / Real.log (N : ℝ)) =
      (a * b * c) * ((p₁ : ℝ)⁻¹ / (1 - ξ)) := by
    dsimp [a, b, c]
    rw [hlogx_eq]
    dsimp [x]
    field_simp [hN_pos.ne', hlogN.ne', hp₁_pos.ne', hM_pos.ne', hlogM_pos.ne', h1mξ_pos.ne']
  rw [hident]
  have hsub : (a * b * c) * ((p₁ : ℝ)⁻¹ / (1 - ξ)) - (p₁ : ℝ)⁻¹ / (1 - ξ) =
      (a * b * c - 1) * ((p₁ : ℝ)⁻¹ / (1 - ξ)) := by ring
  rw [hsub, abs_mul, abs_of_pos (div_pos (inv_pos.mpr hp₁_pos) h1mξ_pos)]
  calc |a * b * c - 1| * ((p₁ : ℝ)⁻¹ / (1 - ξ))
      ≤ (8 * δ₁) * ((p₁ : ℝ)⁻¹ / (1 / 2)) :=
        mul_le_mul habc (div_le_div_of_nonneg_left (inv_nonneg.mpr hp₁_pos.le)
          (by norm_num) h1mξ_ge) (by positivity) (by positivity)
    _ = (16 * δ₁) * (p₁ : ℝ)⁻¹ := by ring
    _ ≤ ε * (p₁ : ℝ)⁻¹ := mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hp₁_pos.le)

private lemma abs_sum_prime_Ioo_ceil_sub_Ioc_floor_le {a : ℕ} {R_real C : ℝ}
    (hR : 1 ≤ R_real) (hC : 0 ≤ C) {f : ℕ → ℝ}
    (hf : ∀ p : ℕ, p.Prime → |f p| ≤ C / (p : ℝ)) :
    |(∑ p ∈ (Finset.Ioo a ⌈R_real⌉₊).filter Nat.Prime, f p) -
      (∑ p ∈ (Finset.Ioc a ⌊R_real⌋₊).filter Nat.Prime, f p)| ≤ C / (⌊R_real⌋₊ : ℝ) := by
  set S₁ := (Finset.Ioo a ⌈R_real⌉₊).filter Nat.Prime
  set S₂ := (Finset.Ioc a ⌊R_real⌋₊).filter Nat.Prime
  have hsub : S₁ ⊆ S₂ := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hioo, hpr⟩
    rcases Finset.mem_Ioo.mp hioo with ⟨hlo, hhi⟩
    have hlt : (p : ℝ) < R_real := by
      by_contra hge
      push Not at hge
      exact (Nat.ceil_le.mpr hge).not_gt hhi
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlo, Nat.le_floor hlt.le⟩, hpr⟩
  rw [← Finset.sum_sdiff hsub, show (∑ p ∈ S₁, f p) - ((∑ p ∈ S₂ \ S₁, f p) + ∑ p ∈ S₁, f p) =
    -(∑ p ∈ S₂ \ S₁, f p) by ring, abs_neg]
  have hsdiff_sub : S₂ \ S₁ ⊆ {⌊R_real⌋₊} := by
    intro p hp
    rcases Finset.mem_sdiff.mp hp with ⟨hp2, hnp1⟩
    rcases Finset.mem_filter.mp hp2 with ⟨hioc, hpr⟩
    rcases Finset.mem_Ioc.mp hioc with ⟨hlo, hhi⟩
    have hge : ⌈R_real⌉₊ ≤ p := by
      by_contra hlt
      push Not at hlt
      exact hnp1 (Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hlo, hlt⟩, hpr⟩)
    have hfl : ⌊R_real⌋₊ ≤ ⌈R_real⌉₊ := Nat.floor_le_ceil R_real
    exact Finset.mem_singleton.mpr (by omega)
  have hfl_pos : (0 : ℝ) < (⌊R_real⌋₊ : ℝ) := Nat.cast_pos.mpr (Nat.floor_pos.mpr hR)
  by_cases hmem : ⌊R_real⌋₊ ∈ S₂ \ S₁
  · have heq : S₂ \ S₁ = {⌊R_real⌋₊} :=
      Finset.Subset.antisymm hsdiff_sub (Finset.singleton_subset_iff.mpr hmem)
    rw [heq, Finset.sum_singleton]
    exact hf ⌊R_real⌋₊ (Finset.mem_filter.mp (Finset.mem_sdiff.mp hmem).1).2
  · have hemp : S₂ \ S₁ = ∅ := by
      ext p
      simp only [Finset.notMem_empty, iff_false]
      intro hp
      have := Finset.mem_singleton.mp (hsdiff_sub hp)
      subst this; exact hmem hp
    rw [hemp, Finset.sum_empty, abs_zero]
    exact div_nonneg hC hfl_pos.le

private lemma tendsto_p1_weighted_sum
    {θ δ η : ℝ} (_hδ₁ : δ < θ / 2) (hη₀ : 0 < η) (hη₁ : η < θ / 2 - δ)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc η (θ / 2 - δ)))
    {a : ℕ → ℕ → ℝ}
    (ha : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∀ p₁ ∈ (Finset.Ioo ⌊(N : ℝ) ^ η⌋₊ ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊).filter Nat.Prime,
        |a N p₁ - g (Real.log (p₁ : ℝ) / Real.log (N : ℝ)) / (p₁ : ℝ)| ≤ ε / (p₁ : ℝ)) :
    Tendsto (fun N : ℕ ↦
      ∑ p₁ ∈ (Finset.Ioo ⌊(N : ℝ) ^ η⌋₊ ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊).filter Nat.Prime, a N p₁)
      atTop (𝓝 (∫ ξ in η..(θ / 2 - δ), g ξ / ξ)) := by
  have hexp : 0 < θ / 2 - δ := by linarith
  have hmain := tendsto_sum_prime_inv_mul_continuous hη₀ hη₁ hg
  obtain ⟨M_g, hM_g⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  set M₀ : ℝ := max 1 M_g
  have hM₀_nn : 0 ≤ M₀ := le_trans zero_le_one (le_max_left _ _)
  have hdiff : Tendsto (fun N : ℕ ↦
      (∑ p₁ ∈ (Finset.Ioo ⌊(N : ℝ) ^ η⌋₊ ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊).filter Nat.Prime, a N p₁) -
      (∑ p₁ ∈ (Finset.Ioc ⌊(N : ℝ) ^ η⌋₊ ⌊(N : ℝ) ^ (θ / 2 - δ)⌋₊).filter Nat.Prime,
        g (Real.log (p₁ : ℝ) / Real.log (N : ℝ)) / (p₁ : ℝ))) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set L : ℝ := max 1 (∫ ξ in η..(θ / 2 - δ), (1 : ℝ) / ξ) + 1
    have hL_pos : 0 < L := by
      dsimp [L]; linarith [le_max_left (1 : ℝ) (∫ ξ in η..(θ / 2 - δ), (1 : ℝ) / ξ)]
    have ha_ev := ha (ε / (2 * L)) (by positivity)
    have hrec_lim : Tendsto (fun N : ℕ ↦
        ∑ p ∈ (Finset.Ioc ⌊(N : ℝ) ^ η⌋₊ ⌊(N : ℝ) ^ (θ / 2 - δ)⌋₊).filter Nat.Prime,
          (1 : ℝ) / (p : ℝ))
        atTop (𝓝 (∫ ξ in η..(θ / 2 - δ), (1 : ℝ) / ξ)) :=
      tendsto_sum_prime_inv_mul_continuous hη₀ hη₁ (g := fun _ ↦ (1 : ℝ)) continuousOn_const
    have hrec_bd : ∀ᶠ N : ℕ in atTop,
        (∑ p ∈ (Finset.Ioc ⌊(N : ℝ) ^ η⌋₊ ⌊(N : ℝ) ^ (θ / 2 - δ)⌋₊).filter Nat.Prime,
          (1 : ℝ) / (p : ℝ)) < L :=
      (tendsto_order.mp hrec_lim).2 L
        (by dsimp [L]; linarith [le_max_right (1 : ℝ) (∫ ξ in η..(θ / 2 - δ), (1 : ℝ) / ξ)])
    have htail_lim : Tendsto (fun N : ℕ ↦ M₀ / (⌊(N : ℝ) ^ (θ / 2 - δ)⌋₊ : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp (tendsto_floor_rpow_atTop hexp)).const_mul M₀
    have htail_ev : ∀ᶠ N : ℕ in atTop, M₀ / (⌊(N : ℝ) ^ (θ / 2 - δ)⌋₊ : ℝ) < ε / 2 :=
      (tendsto_order.mp htail_lim).2 (ε / 2) (by positivity)
    have hev : ∀ᶠ N : ℕ in atTop,
        2 ≤ N ∧
        (∀ p₁ ∈ (Finset.Ioo ⌊(N : ℝ) ^ η⌋₊ ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊).filter Nat.Prime,
          |a N p₁ - g (Real.log (p₁ : ℝ) / Real.log (N : ℝ)) / (p₁ : ℝ)| ≤
            (ε / (2 * L)) / (p₁ : ℝ)) ∧
        (∑ p ∈ (Finset.Ioc ⌊(N : ℝ) ^ η⌋₊ ⌊(N : ℝ) ^ (θ / 2 - δ)⌋₊).filter Nat.Prime,
          (1 : ℝ) / (p : ℝ)) < L ∧
        M₀ / (⌊(N : ℝ) ^ (θ / 2 - δ)⌋₊ : ℝ) < ε / 2 := by
      filter_upwards [eventually_ge_atTop 2, ha_ev, hrec_bd, htail_ev] with N hN2 haN hrN htN
      exact ⟨hN2, haN, hrN, htN⟩
    rw [Filter.eventually_atTop] at hev
    rcases hev with ⟨N₀, hN₀⟩
    refine ⟨N₀, fun N hN ↦ ?_⟩
    rcases hN₀ N hN with ⟨hN2, haN, hrN, htN⟩
    rw [Real.dist_eq, sub_zero]
    set P₁ := (Finset.Ioo ⌊(N : ℝ) ^ η⌋₊ ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊).filter Nat.Prime
    set P₂ := (Finset.Ioc ⌊(N : ℝ) ^ η⌋₊ ⌊(N : ℝ) ^ (θ / 2 - δ)⌋₊).filter Nat.Prime
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
    have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hN1
    have hR1 : (1 : ℝ) ≤ (N : ℝ) ^ (θ / 2 - δ) := (Real.one_lt_rpow hN1 hexp).le
    have hsub12 : P₁ ⊆ P₂ := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hioo, hpr⟩
      rcases Finset.mem_Ioo.mp hioo with ⟨hlo, hhi⟩
      have hlt : (p : ℝ) < (N : ℝ) ^ (θ / 2 - δ) := by
        by_contra hge
        push Not at hge
        exact (Nat.ceil_le.mpr hge).not_gt hhi
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlo, Nat.le_floor hlt.le⟩, hpr⟩
    have hpart1 : |(∑ p₁ ∈ P₁, a N p₁) -
        (∑ p₁ ∈ P₁, g (Real.log (p₁ : ℝ) / Real.log (N : ℝ)) / (p₁ : ℝ))| ≤ ε / 2 := by
      rw [← Finset.sum_sub_distrib]
      calc |∑ p₁ ∈ P₁, _| ≤ ∑ p₁ ∈ P₁, |_| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p₁ ∈ P₁, (ε / (2 * L)) / (p₁ : ℝ) := Finset.sum_le_sum haN
        _ = (ε / (2 * L)) * ∑ p₁ ∈ P₁, (1 : ℝ) / (p₁ : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p₁ _ ↦ by ring
        _ ≤ (ε / (2 * L)) * ∑ p₁ ∈ P₂, (1 : ℝ) / (p₁ : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg hsub12 fun _ _ _ ↦ by positivity)
              (by positivity)
        _ ≤ (ε / (2 * L)) * L := mul_le_mul_of_nonneg_left hrN.le (by positivity)
        _ = ε / 2 := by field_simp [hL_pos.ne']
    have hpart2 : |(∑ p₁ ∈ P₁, g (Real.log (p₁ : ℝ) / Real.log (N : ℝ)) / (p₁ : ℝ)) -
        (∑ p₁ ∈ P₂, g (Real.log (p₁ : ℝ) / Real.log (N : ℝ)) / (p₁ : ℝ))| ≤
        M₀ / (⌊(N : ℝ) ^ (θ / 2 - δ)⌋₊ : ℝ) := by
      set f : ℕ → ℝ := fun p ↦
        if Real.log (p : ℝ) / Real.log (N : ℝ) ∈ Set.Icc η (θ / 2 - δ) then
          g (Real.log (p : ℝ) / Real.log (N : ℝ)) / (p : ℝ)
        else 0
      have hP2_mem : ∀ p ∈ P₂, Real.log (p : ℝ) / Real.log (N : ℝ) ∈ Set.Icc η (θ / 2 - δ) := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hioc, hpr⟩
        rcases Finset.mem_Ioc.mp hioc with ⟨hlo, hhi⟩
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
        have hgt : (N : ℝ) ^ η < (p : ℝ) :=
          (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hlo)
        have hle : (p : ℝ) ≤ (N : ℝ) ^ (θ / 2 - δ) :=
          (Nat.cast_le.mpr hhi).trans (Nat.floor_le (by positivity))
        constructor
        · rw [le_div_iff₀ hlogN]
          calc η * Real.log (N : ℝ) = Real.log ((N : ℝ) ^ η) := (Real.log_rpow hN_pos η).symm
            _ ≤ Real.log (p : ℝ) := Real.log_le_log (Real.rpow_pos_of_pos hN_pos η) hgt.le
        · rw [div_le_iff₀ hlogN]
          calc Real.log (p : ℝ) ≤ Real.log ((N : ℝ) ^ (θ / 2 - δ)) := Real.log_le_log hp_pos hle
            _ = (θ / 2 - δ) * Real.log (N : ℝ) := Real.log_rpow hN_pos _
      have heq1 : (∑ p₁ ∈ P₁, g (Real.log (p₁ : ℝ) / Real.log (N : ℝ)) / (p₁ : ℝ)) =
          ∑ p₁ ∈ P₁, f p₁ :=
        Finset.sum_congr rfl fun p₁ hp₁ ↦ by
          dsimp [f]; simp only [hP2_mem p₁ (hsub12 hp₁), ↓reduceIte]
      have heq2 : (∑ p₁ ∈ P₂, g (Real.log (p₁ : ℝ) / Real.log (N : ℝ)) / (p₁ : ℝ)) =
          ∑ p₁ ∈ P₂, f p₁ :=
        Finset.sum_congr rfl fun p₁ hp₁ ↦ by
          dsimp [f]; simp only [hP2_mem p₁ hp₁, ↓reduceIte]
      rw [heq1, heq2]
      refine abs_sum_prime_Ioo_ceil_sub_Ioc_floor_le hR1 hM₀_nn fun p hpr ↦ ?_
      dsimp [f]
      split_ifs with hmem
      · rw [abs_div, abs_of_pos (Nat.cast_pos.mpr hpr.pos : (0 : ℝ) < (p : ℝ))]
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg p)
        exact (Real.norm_eq_abs _ ▸ hM_g _ hmem).trans (le_max_right _ _)
      · rw [abs_zero]; positivity
    calc _ ≤ _ + _ := abs_sub_le _ _ _
      _ ≤ ε / 2 + M₀ / (⌊(N : ℝ) ^ (θ / 2 - δ)⌋₊ : ℝ) := add_le_add hpart1 hpart2
      _ < ε := by linarith
  have hsum := hdiff.add hmain
  rw [zero_add] at hsum
  exact hsum.congr fun N ↦ by ring

private lemma abs_shiftPrimeY_le {d W R p : ℕ} {R_real M_F : ℝ}
    (hM_F : 0 ≤ M_F) {F : (Fin (d + 1) → ℝ) → ℝ} (hF_bd : ∀ u, |F u| ≤ M_F)
    (m : Fin (d + 1)) (r : Fin (d + 1) → ℕ) :
    |shiftPrimeY W R p m (sonoY R_real W F) r| ≤ M_F := by
  rw [shiftPrimeY_def]
  split_ifs
  · exact abs_sonoY_le R_real W hM_F hF_bd _
  · simpa using hM_F

private lemma abs_coprimePerturbY_le {d W R p : ℕ} (hp2 : 2 ≤ p) {R_real M_F : ℝ}
    (hM_F : 0 ≤ M_F) {F : (Fin (d + 1) → ℝ) → ℝ} (hF_bd : ∀ u, |F u| ≤ M_F)
    (r : Fin (d + 1) → ℕ) :
    |coprimePerturbY W R p (sonoY R_real W F) r| ≤ ((d : ℝ) + 2) * M_F := by
  rw [coprimePerturbY_def]
  split_ifs
  · have hp1_ge1 : (1 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ p - 1)
    have hinv_le1 : ((p - 1 : ℕ) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp1_ge1
    have hsum_bd : |∑ j : Fin (d + 1), sonoY R_real W F (Function.update r j (p * r j))| ≤
        ((d + 1 : ℕ) : ℝ) * M_F := by
      calc |∑ j : Fin (d + 1), _| ≤ ∑ j : Fin (d + 1), |_| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin (d + 1), M_F :=
            Finset.sum_le_sum fun j _ ↦ abs_sonoY_le R_real W hM_F hF_bd _
        _ = ((d + 1 : ℕ) : ℝ) * M_F := by simp
    calc |sonoY R_real W F r + ((p - 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (d + 1), _|
        ≤ |sonoY R_real W F r| + |((p - 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (d + 1), _| := abs_add_le _ _
      _ = |sonoY R_real W F r| + ((p - 1 : ℕ) : ℝ)⁻¹ * |∑ j : Fin (d + 1), _| := by
          rw [abs_mul, abs_of_nonneg (a := ((p - 1 : ℕ) : ℝ)⁻¹)
            (inv_nonneg.mpr (Nat.cast_nonneg _))]
      _ ≤ M_F + 1 * (((d + 1 : ℕ) : ℝ) * M_F) :=
          add_le_add (abs_sonoY_le R_real W hM_F hF_bd r)
            (mul_le_mul hinv_le1 hsum_bd (abs_nonneg _) zero_le_one)
      _ = ((d : ℝ) + 2) * M_F := by push_cast; ring
  · rw [abs_zero]; positivity

private lemma shiftPrimeY_supp {d W R p : ℕ} (m : Fin (d + 1)) (y : (Fin (d + 1) → ℕ) → ℝ) :
    ∀ r, shiftPrimeY W R p m y r ≠ 0 →
      (∏ i, r i) < R ∧ Squarefree (∏ i, r i) ∧ (∏ i, r i).Coprime (W * p) := by
  intro r hne
  by_contra hnot
  apply hne
  rw [shiftPrimeY_def]
  have hnmem : r ∉ Nat.selbergSupportFinset (d + 1) (W * p) R := fun hm ↦
    hnot (Nat.mem_selbergSupportFinset_iff.mp hm)
  simp [hnmem]

private lemma coprimePerturbY_supp {d W R p : ℕ} (y : (Fin (d + 1) → ℕ) → ℝ) :
    ∀ r, coprimePerturbY W R p y r ≠ 0 →
      (∏ i, r i) < R ∧ Squarefree (∏ i, r i) ∧ (∏ i, r i).Coprime (W * p) := by
  intro r hne
  by_contra hnot
  apply hne
  rw [coprimePerturbY_def]
  have hnmem : r ∉ Nat.selbergSupportFinset (d + 1) (W * p) R := fun hm ↦
    hnot (Nat.mem_selbergSupportFinset_iff.mp hm)
  simp [hnmem]

private lemma shiftPrimeY_pert_eq_zero {d W N p₁ : ℕ} (m : Fin (d + 1))
    {θ δ : ℝ} (hδ₁ : δ < θ / 2) (hN2 : 2 ≤ N)
    (hp₁ : p₁.Prime) (hp₁W : p₁.Coprime W)
    {F : (Fin (d + 1) → ℝ) → ℝ} (hF_smooth : ContDiff ℝ (⊤ : ℕ∞) F)
    (hF_supp : ∀ u, u ∉ simplexRk (d + 1) → F u = 0)
    {u' : Fin d → ℕ}
    (hu' : u' ∈ Fintype.piFinset (fun _ : Fin d ↦
      Nat.sqfreeCoprimeFinset (W * p₁) ⌊(N : ℝ) ^ (θ / 2 - δ)⌋₊))
    (hsq_u' : Squarefree (∏ j : Fin d, u' j))
    {r₀ : ℕ}
    (hr₀ : r₀ ∈ Nat.sqfreeCoprimeFinset (W * p₁) ⌊(N : ℝ) ^ (θ / 2 - δ)⌋₊)
    (hcop_r₀ : r₀.Coprime (∏ j : Fin d, u' j)) :
    |shiftPrimeY W ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊ p₁ m
        (sonoY ((N : ℝ) ^ (θ / 2 - δ)) W F) (m.insertNth r₀ u') -
      F (m.insertNth
        (2 * (Real.log (p₁ : ℝ) / Real.log (N : ℝ)) / (θ - 2 * δ) +
          Real.log (r₀ : ℝ) / Real.log ((N : ℝ) ^ (θ / 2 - δ)))
        (fun j ↦ Real.log (u' j : ℝ) / Real.log ((N : ℝ) ^ (θ / 2 - δ))))| ≤ 0 := by
  have hexp : 0 < θ / 2 - δ := by linarith
  have hθ' : 0 < θ - 2 * δ := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  set R_real : ℝ := (N : ℝ) ^ (θ / 2 - δ)
  set R : ℕ := ⌈R_real⌉₊
  have hR1 : 1 < R_real := Real.one_lt_rpow hN1 hexp
  have hlogR_eq : Real.log R_real = (θ / 2 - δ) * Real.log (N : ℝ) := Real.log_rpow hN_pos _
  have hlogR : 0 < Real.log R_real := Real.log_pos hR1
  set r : Fin (d + 1) → ℕ := m.insertNth r₀ u'
  set r' : Fin (d + 1) → ℕ := Function.update r m (p₁ * r m)
  have hr'_eq : r' = m.insertNth (p₁ * r₀) u' := by
    ext i
    by_cases hi : i = m
    · subst hi; simp [r', r]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
      simp [r', r]
  have hprod_r' : (∏ i : Fin (d + 1), r' i) = p₁ * ∏ i : Fin (d + 1), r i := by
    rw [hr'_eq, prod_insertNth, prod_insertNth, mul_assoc]
  have hr₀_pos : 1 ≤ r₀ := (Nat.mem_sqfreeCoprimeFinset_iff.mp hr₀).1
  have hu'_pos : ∀ j : Fin d, 1 ≤ u' j := fun j ↦
    (Nat.mem_sqfreeCoprimeFinset_iff.mp (Fintype.mem_piFinset.mp hu' j)).1
  have hsq_r : Squarefree (∏ i : Fin (d + 1), r i) := by
    dsimp [r]; rw [prod_insertNth]
    exact (Nat.squarefree_mul hcop_r₀).mpr
      ⟨(Nat.mem_sqfreeCoprimeFinset_iff.mp hr₀).2.2.1, hsq_u'⟩
  have hcop_Wp : (∏ i : Fin (d + 1), r i).Coprime (W * p₁) := by
    dsimp [r]; rw [prod_insertNth]
    exact (Nat.mem_sqfreeCoprimeFinset_iff.mp hr₀).2.2.2.mul_left
      (Nat.Coprime.prod_left fun j _ ↦
        (Nat.mem_sqfreeCoprimeFinset_iff.mp (Fintype.mem_piFinset.mp hu' j)).2.2.2)
  have hcop_W : (∏ i : Fin (d + 1), r i).Coprime W :=
    hcop_Wp.coprime_dvd_right (dvd_mul_right W p₁)
  have hcop_p₁ : (∏ i : Fin (d + 1), r i).Coprime p₁ :=
    hcop_Wp.coprime_dvd_right (dvd_mul_left p₁ W)
  have hsq_r' : Squarefree (∏ i : Fin (d + 1), r' i) := by
    rw [hprod_r']
    exact (Nat.squarefree_mul hcop_p₁.symm).mpr ⟨hp₁.squarefree, hsq_r⟩
  have hcop_r'_W : (∏ i : Fin (d + 1), r' i).Coprime W := by
    rw [hprod_r']; exact hp₁W.mul_left hcop_W
  have hlog_p1_r0 :
      Real.log ((p₁ * r₀ : ℕ) : ℝ) / Real.log R_real =
      2 * (Real.log (p₁ : ℝ) / Real.log (N : ℝ)) / (θ - 2 * δ) +
        Real.log (r₀ : ℝ) / Real.log R_real := by
    rw [Nat.cast_mul, Real.log_mul (Nat.cast_pos.mpr hp₁.pos).ne' (Nat.cast_pos.mpr hr₀_pos).ne',
      add_div]
    congr 1
    rw [hlogR_eq]
    field_simp [hθ'.ne', hexp.ne', hlogN.ne']
  have hvec_eq :
      (fun i : Fin (d + 1) ↦ Real.log ((r' i : ℕ) : ℝ) / Real.log R_real) =
      m.insertNth
        (2 * (Real.log (p₁ : ℝ) / Real.log (N : ℝ)) / (θ - 2 * δ) +
          Real.log (r₀ : ℝ) / Real.log R_real)
        (fun j ↦ Real.log (u' j : ℝ) / Real.log R_real) := by
    ext i
    rw [hr'_eq]
    by_cases hi : i = m
    · subst hi; simp only [Fin.insertNth_apply_same]; exact hlog_p1_r0
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi; simp
  by_cases hlt' : (∏ i : Fin (d + 1), r' i) < R
  · have hlt : (∏ i : Fin (d + 1), r i) < R := by
      have hle : (∏ i : Fin (d + 1), r i) ≤ ∏ i : Fin (d + 1), r' i := by
        rw [hprod_r']; exact Nat.le_mul_of_pos_left _ hp₁.pos
      omega
    have hmem_r : r ∈ Nat.selbergSupportFinset (d + 1) (W * p₁) ⌈R_real⌉₊ :=
      Nat.mem_selbergSupportFinset_iff.mpr ⟨hlt, hsq_r, hcop_Wp⟩
    have hmem_r' : r' ∈ Nat.selbergSupportFinset (d + 1) W ⌈R_real⌉₊ :=
      Nat.mem_selbergSupportFinset_iff.mpr ⟨hlt', hsq_r', hcop_r'_W⟩
    have hval : shiftPrimeY W ⌈R_real⌉₊ p₁ m (sonoY R_real W F) r =
        F (fun i : Fin (d + 1) ↦ Real.log ((r' i : ℕ) : ℝ) / Real.log R_real) := by
      rw [shiftPrimeY_def]; simp only [hmem_r, ↓reduceIte]
      change sonoY R_real W F r' = _
      rw [sonoY_def]; simp only [hmem_r', ↓reduceIte]
    rw [hval, hvec_eq, sub_self, abs_zero]
  · have hnmem_r' : r' ∉ Nat.selbergSupportFinset (d + 1) W ⌈R_real⌉₊ := fun hm ↦
      hlt' (Nat.mem_selbergSupportFinset_iff.mp hm).1
    have hy0 : shiftPrimeY W ⌈R_real⌉₊ p₁ m (sonoY R_real W F) r = 0 := by
      rw [shiftPrimeY_def]
      split_ifs
      · change sonoY R_real W F r' = 0
        rw [sonoY_def]; simp only [hnmem_r', ↓reduceIte]
      · rfl
    have hpos_r' : ∀ i : Fin (d + 1), 1 ≤ r' i := fun i ↦ by
      rw [hr'_eq]
      by_cases hi : i = m
      · subst hi; simp only [Fin.insertNth_apply_same]; exact Nat.mul_pos hp₁.pos hr₀_pos
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
        simp only [Fin.insertNth_apply_succAbove]; exact hu'_pos j
    have hgeR : R_real ≤ ∏ i : Fin (d + 1), ((r' i : ℕ) : ℝ) := by
      have hge : R ≤ ∏ i : Fin (d + 1), r' i := by omega
      have hcast : ((∏ i : Fin (d + 1), r' i : ℕ) : ℝ) =
          ∏ i : Fin (d + 1), ((r' i : ℕ) : ℝ) := by push_cast; rfl
      rw [← hcast]
      exact (Nat.le_ceil R_real).trans (Nat.cast_le.mpr hge)
    have hsum_ge1 :
        1 ≤ ∑ i : Fin (d + 1), Real.log ((r' i : ℕ) : ℝ) / Real.log R_real := by
      rw [← Finset.sum_div, ← Real.log_prod (fun i _ ↦ (Nat.cast_pos.mpr (hpos_r' i)).ne')]
      exact (one_le_div hlogR).mpr (Real.log_le_log (by linarith) hgeR)
    have hF0 : F (m.insertNth
        (2 * (Real.log (p₁ : ℝ) / Real.log (N : ℝ)) / (θ - 2 * δ) +
          Real.log (r₀ : ℝ) / Real.log R_real)
        (fun j ↦ Real.log (u' j : ℝ) / Real.log R_real)) = 0 := by
      rw [← hvec_eq]
      exact contDiff_supp_eq_zero_of_sum_ge_one (by omega) hF_smooth.continuous hF_supp hsum_ge1
    rw [hy0, hF0, sub_self, abs_zero]

private lemma coprimePerturbY_pert_le {d W p₁ : ℕ} (m : Fin (d + 1))
    {R_real M_F : ℝ} (hR1 : 1 < R_real) (hM_F : 0 ≤ M_F) (_hp₁2 : 2 ≤ p₁)
    {F : (Fin (d + 1) → ℝ) → ℝ} (hF_smooth : ContDiff ℝ (⊤ : ℕ∞) F)
    (hF_supp : ∀ u, u ∉ simplexRk (d + 1) → F u = 0)
    (hF_bd : ∀ u, |F u| ≤ M_F)
    {u' : Fin d → ℕ}
    (hu' : u' ∈ Fintype.piFinset (fun _ : Fin d ↦ Nat.sqfreeCoprimeFinset (W * p₁) ⌊R_real⌋₊))
    (hsq_u' : Squarefree (∏ j : Fin d, u' j))
    {r₀ : ℕ}
    (hr₀ : r₀ ∈ Nat.sqfreeCoprimeFinset (W * p₁) ⌊R_real⌋₊)
    (hcop_r₀ : r₀.Coprime (∏ j : Fin d, u' j)) :
    |coprimePerturbY W ⌈R_real⌉₊ p₁ (sonoY R_real W F) (m.insertNth r₀ u') -
      F (m.insertNth (Real.log (r₀ : ℝ) / Real.log R_real)
        (fun j ↦ Real.log (u' j : ℝ) / Real.log R_real))| ≤
      ((d + 1 : ℕ) : ℝ) * M_F / ((p₁ - 1 : ℕ) : ℝ) := by
  have hlogR : 0 < Real.log R_real := Real.log_pos hR1
  set r : Fin (d + 1) → ℕ := m.insertNth r₀ u'
  have hvec_eq :
      (fun i : Fin (d + 1) ↦ Real.log ((r i : ℕ) : ℝ) / Real.log R_real) =
      m.insertNth (Real.log (r₀ : ℝ) / Real.log R_real)
        (fun j ↦ Real.log (u' j : ℝ) / Real.log R_real) := by
    ext i
    dsimp [r]
    by_cases hi : i = m
    · subst hi; simp
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi; simp
  have hsq_r : Squarefree (∏ i : Fin (d + 1), r i) := by
    dsimp [r]; rw [prod_insertNth]
    exact (Nat.squarefree_mul hcop_r₀).mpr
      ⟨(Nat.mem_sqfreeCoprimeFinset_iff.mp hr₀).2.2.1, hsq_u'⟩
  have hcop_Wp : (∏ i : Fin (d + 1), r i).Coprime (W * p₁) := by
    dsimp [r]; rw [prod_insertNth]
    exact (Nat.mem_sqfreeCoprimeFinset_iff.mp hr₀).2.2.2.mul_left
      (Nat.Coprime.prod_left fun j _ ↦
        (Nat.mem_sqfreeCoprimeFinset_iff.mp (Fintype.mem_piFinset.mp hu' j)).2.2.2)
  have hcop_W : (∏ i : Fin (d + 1), r i).Coprime W :=
    hcop_Wp.coprime_dvd_right (dvd_mul_right W p₁)
  by_cases hlt : (∏ i : Fin (d + 1), r i) < ⌈R_real⌉₊
  · have hmem_Wp : r ∈ Nat.selbergSupportFinset (d + 1) (W * p₁) ⌈R_real⌉₊ :=
      Nat.mem_selbergSupportFinset_iff.mpr ⟨hlt, hsq_r, hcop_Wp⟩
    have hmem_W : r ∈ Nat.selbergSupportFinset (d + 1) W ⌈R_real⌉₊ :=
      Nat.mem_selbergSupportFinset_iff.mpr ⟨hlt, hsq_r, hcop_W⟩
    have hval : coprimePerturbY W ⌈R_real⌉₊ p₁ (sonoY R_real W F) r =
        F (m.insertNth (Real.log (r₀ : ℝ) / Real.log R_real)
          (fun j ↦ Real.log (u' j : ℝ) / Real.log R_real)) +
        ((p₁ - 1 : ℕ) : ℝ)⁻¹ *
          ∑ j : Fin (d + 1), sonoY R_real W F (Function.update r j (p₁ * r j)) := by
      rw [coprimePerturbY_def]; simp only [hmem_Wp, ↓reduceIte]
      rw [sonoY_def]; simp only [hmem_W, ↓reduceIte, hvec_eq]
    rw [hval, add_sub_cancel_left, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (p₁ - 1))), ← div_eq_inv_mul]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    calc |∑ j : Fin (d + 1), _| ≤ ∑ j : Fin (d + 1), |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin (d + 1), M_F :=
          Finset.sum_le_sum fun j _ ↦ abs_sonoY_le R_real W hM_F hF_bd _
      _ = ((d + 1 : ℕ) : ℝ) * M_F := by simp
  · have hnmem_Wp : r ∉ Nat.selbergSupportFinset (d + 1) (W * p₁) ⌈R_real⌉₊ := fun hm ↦
      hlt (Nat.mem_selbergSupportFinset_iff.mp hm).1
    have hy0 : coprimePerturbY W ⌈R_real⌉₊ p₁ (sonoY R_real W F) r = 0 := by
      rw [coprimePerturbY_def]; simp only [hnmem_Wp, ↓reduceIte]
    have hpos_r : ∀ i : Fin (d + 1), 1 ≤ r i := fun i ↦ by
      dsimp [r]
      by_cases hi : i = m
      · subst hi; simpa using (Nat.mem_sqfreeCoprimeFinset_iff.mp hr₀).1
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
        simpa using (Nat.mem_sqfreeCoprimeFinset_iff.mp (Fintype.mem_piFinset.mp hu' j)).1
    have hgeR : R_real ≤ ∏ i : Fin (d + 1), ((r i : ℕ) : ℝ) := by
      have hge : ⌈R_real⌉₊ ≤ ∏ i : Fin (d + 1), r i := by omega
      have hcast : ((∏ i : Fin (d + 1), r i : ℕ) : ℝ) =
          ∏ i : Fin (d + 1), ((r i : ℕ) : ℝ) := by push_cast; rfl
      rw [← hcast]
      exact (Nat.le_ceil R_real).trans (Nat.cast_le.mpr hge)
    have hsum_ge1 : 1 ≤ ∑ i : Fin (d + 1), Real.log ((r i : ℕ) : ℝ) / Real.log R_real := by
      rw [← Finset.sum_div, ← Real.log_prod (fun i _ ↦ (Nat.cast_pos.mpr (hpos_r i)).ne')]
      exact (one_le_div hlogR).mpr (Real.log_le_log (by linarith) hgeR)
    have hF0 : F (m.insertNth (Real.log (r₀ : ℝ) / Real.log R_real)
        (fun j ↦ Real.log (u' j : ℝ) / Real.log R_real)) = 0 := by
      rw [← hvec_eq]
      exact contDiff_supp_eq_zero_of_sum_ge_one (by omega) hF_smooth.continuous hF_supp hsum_ge1
    rw [hy0, hF0, sub_self, abs_zero]
    positivity

private lemma shift_fiber_properties {d : ℕ} (m : Fin (d + 1)) {M_F L_F : ℝ}
    (_hM_F : 0 ≤ M_F) (hL_F : 0 ≤ L_F)
    {F : (Fin (d + 1) → ℝ) → ℝ} (hF_cont : Continuous F)
    (hF_bd : ∀ u, |F u| ≤ M_F) (hF_lip : ∀ u v, |F u - F v| ≤ L_F * ‖u - v‖)
    (s₀ : ℝ) :
    (∀ v ∈ unitCube d, ∀ t ∈ Set.Icc (0 : ℝ) 1, |F (m.insertNth (s₀ + t) v)| ≤ M_F) ∧
    (∀ v ∈ unitCube d, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |F (m.insertNth (s₀ + s) v) - F (m.insertNth (s₀ + t) v)| ≤ L_F * |s - t|) ∧
    (∀ v ∈ unitCube d, |∫ t in (0 : ℝ)..1, F (m.insertNth (s₀ + t) v)| ≤ M_F) ∧
    (∀ v₁ ∈ unitCube d, ∀ v₂ ∈ unitCube d,
      |(∫ t in (0 : ℝ)..1, F (m.insertNth (s₀ + t) v₁)) -
        (∫ t in (0 : ℝ)..1, F (m.insertNth (s₀ + t) v₂))| ≤ L_F * ‖v₁ - v₂‖) := by
  have hcont : ∀ v : Fin d → ℝ, Continuous (fun t : ℝ ↦ F (m.insertNth (s₀ + t) v)) := fun v ↦
    hF_cont.comp (continuous_pi fun i ↦ by
      by_cases hi : i = m
      · subst hi; simp only [Fin.insertNth_apply_same]; exact continuous_const.add continuous_id
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
        simp only [Fin.insertNth_apply_succAbove]; exact continuous_const)
  refine ⟨fun v _ t _ ↦ hF_bd _, ?_, ?_, ?_⟩
  · intro v _ s _ t _
    have hnorm :
        ‖m.insertNth (α := fun _ ↦ ℝ) (s₀ + s) v - m.insertNth (α := fun _ ↦ ℝ) (s₀ + t) v‖ ≤
          |s - t| := by
      rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
      intro i
      by_cases hi : i = m
      · subst hi
        simp only [Pi.sub_apply, Fin.insertNth_apply_same, Real.norm_eq_abs,
          show s₀ + s - (s₀ + t) = s - t by ring, le_refl]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi; simp
    exact (hF_lip _ _).trans (mul_le_mul_of_nonneg_left hnorm hL_F)
  · intro v _
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun t ↦ F (m.insertNth (s₀ + t) v)) (C := M_F)
      fun t _ ↦ by simpa [Real.norm_eq_abs] using hF_bd _
    simpa [Real.norm_eq_abs] using hbd
  · intro v₁ _ v₂ _
    rw [← intervalIntegral.integral_sub
      ((hcont v₁).intervalIntegrable 0 1) ((hcont v₂).intervalIntegrable 0 1)]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun t ↦ F (m.insertNth (s₀ + t) v₁) - F (m.insertNth (s₀ + t) v₂))
      (C := L_F * ‖v₁ - v₂‖) fun t _ ↦ by
        rw [Real.norm_eq_abs]
        have hnorm :
            ‖m.insertNth (α := fun _ ↦ ℝ) (s₀ + t) v₁ -
              m.insertNth (α := fun _ ↦ ℝ) (s₀ + t) v₂‖ ≤ ‖v₁ - v₂‖ := by
          rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
          intro i
          by_cases hi : i = m
          · subst hi; simp
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
            simp only [Pi.sub_apply, Fin.insertNth_apply_succAbove]
            exact norm_le_pi_norm (v₁ - v₂) j
        exact (hF_lip _ _).trans (mul_le_mul_of_nonneg_left hnorm hL_F)
    simpa [Real.norm_eq_abs] using hbd

private lemma abs_selbergS2BilinForm_p1_div_le {d B₀ W p₁ m₁ : ℕ}
    (hd : 1 ≤ d) (hB₀ : 9 ≤ B₀) (hm₁ : 1 ≤ m₁)
    {C_diag R_real D E_eff M_y M_g L_g L_G η_pert SW_R SW_c : ℝ}
    (hC : 0 < C_diag) (hD : 0 < D) (hE : 0 ≤ E_eff) (hMy : 0 ≤ M_y) (hMg : 0 ≤ M_g)
    (hLg : 0 ≤ L_g) (hLG : 0 ≤ L_G) (hη : 0 ≤ η_pert)
    (hSW_R_le : Nat.sqfreeTotientSum (W * p₁) R_real ≤ SW_R)
    (hSW_c_le : Nat.sqfreeTotientSum (W * p₁) (⌈R_real⌉₊ : ℝ) ≤ SW_c)
    (hSW_R_2D : SW_R ≤ 2 * D) (_hSW_c_nn : 0 ≤ SW_c)
    {val int_val : ℝ}
    (hmain : |val - D ^ (d + 2) * int_val| ≤
      C_diag * M_y ^ 2 / ((B₀ : ℝ) - 1) *
        (Nat.sqfreeTotientSum (W * p₁) (⌈R_real⌉₊ : ℝ)) ^ (d + 2) +
      (2 * (d : ℝ) ^ 2 + 4 * (d : ℝ)) * M_y ^ 2 / ((B₀ : ℝ) - 1) *
        (Nat.sqfreeTotientSum (W * p₁) R_real) ^ (d + 2) +
      2 * M_y * η_pert * (Nat.sqfreeTotientSum (W * p₁) R_real) ^ (d + 2) +
      2 * M_g * (Nat.sqfreeTotientSum (W * p₁) R_real) ^ d *
        (Nat.sqfreeTotientSum (W * p₁) R_real + D) *
        ((L_g / (m₁ : ℝ)) * (Nat.sqfreeTotientSum (W * p₁) R_real + D) +
          2 * (m₁ : ℝ) * M_g * E_eff) +
      D ^ 2 * (d : ℝ) * (max (Nat.sqfreeTotientSum (W * p₁) R_real) D) ^ (d - 1) *
        ((2 * M_g * L_G / (m₁ : ℝ)) * (Nat.sqfreeTotientSum (W * p₁) R_real + D) +
          2 * (m₁ : ℝ) * M_g ^ 2 * E_eff)) :
    |val / D ^ (d + 2) - int_val| ≤
      (C_diag * M_y ^ 2 * (SW_c / D) ^ (d + 2) +
        (2 * (d : ℝ) ^ 2 + 4 * (d : ℝ)) * M_y ^ 2 * 2 ^ (d + 2)) * ((B₀ : ℝ) - 1)⁻¹ +
      2 * M_y * 2 ^ (d + 2) * η_pert +
      (2 * M_g * 2 ^ d * 3 * (3 * L_g) + (d : ℝ) * 2 ^ (d - 1) * (6 * M_g * L_G)) / (m₁ : ℝ) +
      (2 * 2 ^ d * 3 + (d : ℝ) * 2 ^ (d - 1)) * (2 * (m₁ : ℝ) * M_g ^ 2) * (E_eff / D) := by
  have hD_pow : 0 < D ^ (d + 2) := pow_pos hD (d + 2)
  have hB0_pos : (0 : ℝ) < (B₀ : ℝ) - 1 := by
    have : (9 : ℝ) ≤ (B₀ : ℝ) := by exact_mod_cast hB₀
    linarith
  have hdiv_eq : val / D ^ (d + 2) - int_val = (val - D ^ (d + 2) * int_val) / D ^ (d + 2) := by
    field_simp [hD_pow.ne']
  rw [hdiv_eq, abs_div, abs_of_pos hD_pow]
  set S1 := Nat.sqfreeTotientSum (W * p₁) R_real
  set S2 := Nat.sqfreeTotientSum (W * p₁) (⌈R_real⌉₊ : ℝ)
  have hS1_nn : 0 ≤ S1 := Nat.sqfreeTotientSum_nonneg _ _
  have hS2_nn : 0 ≤ S2 := Nat.sqfreeTotientSum_nonneg _ _
  have hS1_2D : S1 ≤ 2 * D := hSW_R_le.trans hSW_R_2D
  have hS1_add : S1 + D ≤ 3 * D := by linarith
  have hmax_le : max S1 D ≤ 2 * D := max_le hS1_2D (by linarith)
  have h1 : C_diag * M_y ^ 2 / ((B₀ : ℝ) - 1) * S2 ^ (d + 2) ≤
      C_diag * M_y ^ 2 * (SW_c / D) ^ (d + 2) * ((B₀ : ℝ) - 1)⁻¹ * D ^ (d + 2) := by
    have hpow : S2 ^ (d + 2) ≤ SW_c ^ (d + 2) := pow_le_pow_left₀ hS2_nn hSW_c_le (d + 2)
    have hcancel : (SW_c / D) ^ (d + 2) * D ^ (d + 2) = SW_c ^ (d + 2) := by
      rw [div_pow]; field_simp [hD_pow.ne']
    calc C_diag * M_y ^ 2 / ((B₀ : ℝ) - 1) * S2 ^ (d + 2)
        ≤ C_diag * M_y ^ 2 / ((B₀ : ℝ) - 1) * SW_c ^ (d + 2) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = C_diag * M_y ^ 2 * ((SW_c / D) ^ (d + 2) * D ^ (d + 2)) * ((B₀ : ℝ) - 1)⁻¹ := by
          rw [hcancel, div_eq_mul_inv]; ring
      _ = _ := by ring
  have h2 : (2 * (d : ℝ) ^ 2 + 4 * (d : ℝ)) * M_y ^ 2 / ((B₀ : ℝ) - 1) * S1 ^ (d + 2) ≤
      (2 * (d : ℝ) ^ 2 + 4 * (d : ℝ)) * M_y ^ 2 * 2 ^ (d + 2) * ((B₀ : ℝ) - 1)⁻¹ * D ^ (d + 2) := by
    have hpow : S1 ^ (d + 2) ≤ (2 * D) ^ (d + 2) := pow_le_pow_left₀ hS1_nn hS1_2D (d + 2)
    calc (2 * (d : ℝ) ^ 2 + 4 * (d : ℝ)) * M_y ^ 2 / ((B₀ : ℝ) - 1) * S1 ^ (d + 2)
        ≤ (2 * (d : ℝ) ^ 2 + 4 * (d : ℝ)) * M_y ^ 2 / ((B₀ : ℝ) - 1) * (2 * D) ^ (d + 2) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = _ := by rw [mul_pow, div_eq_mul_inv]; ring
  have h3 : 2 * M_y * η_pert * S1 ^ (d + 2) ≤ 2 * M_y * 2 ^ (d + 2) * η_pert * D ^ (d + 2) := by
    have hpow : S1 ^ (d + 2) ≤ (2 * D) ^ (d + 2) := pow_le_pow_left₀ hS1_nn hS1_2D (d + 2)
    calc 2 * M_y * η_pert * S1 ^ (d + 2)
        ≤ 2 * M_y * η_pert * (2 * D) ^ (d + 2) := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = _ := by rw [mul_pow]; ring
  have h4 : 2 * M_g * S1 ^ d * (S1 + D) *
        ((L_g / (m₁ : ℝ)) * (S1 + D) + 2 * (m₁ : ℝ) * M_g * E_eff) ≤
      (2 * M_g * 2 ^ d * 3 * (3 * L_g) / (m₁ : ℝ) +
        2 * 2 ^ d * 3 * (2 * (m₁ : ℝ) * M_g ^ 2) * (E_eff / D)) * D ^ (d + 2) := by
    calc _ ≤ 2 * M_g * (2 * D) ^ d * (3 * D) *
            ((L_g / (m₁ : ℝ)) * (3 * D) + 2 * (m₁ : ℝ) * M_g * E_eff) := by
          gcongr
      _ = (2 * M_g * 2 ^ d * 3 * (3 * L_g) / (m₁ : ℝ) +
            2 * 2 ^ d * 3 * (2 * (m₁ : ℝ) * M_g ^ 2) * (E_eff / D)) * D ^ (d + 2) := by
          rw [mul_pow, pow_add]; field_simp [hD.ne']
  have h5 : D ^ 2 * (d : ℝ) * (max S1 D) ^ (d - 1) *
        ((2 * M_g * L_G / (m₁ : ℝ)) * (S1 + D) + 2 * (m₁ : ℝ) * M_g ^ 2 * E_eff) ≤
      ((d : ℝ) * 2 ^ (d - 1) * (6 * M_g * L_G) / (m₁ : ℝ) +
        (d : ℝ) * 2 ^ (d - 1) * (2 * (m₁ : ℝ) * M_g ^ 2) * (E_eff / D)) * D ^ (d + 2) := by
    have hpow_d : D ^ 2 * D ^ (d - 1) * D = D ^ (d + 2) := by
      rw [← pow_add, ← pow_succ]; congr 1; omega
    calc _ ≤ D ^ 2 * (d : ℝ) * (2 * D) ^ (d - 1) *
            ((2 * M_g * L_G / (m₁ : ℝ)) * (3 * D) + 2 * (m₁ : ℝ) * M_g ^ 2 * E_eff) := by
          gcongr
      _ = ((d : ℝ) * 2 ^ (d - 1) * (6 * M_g * L_G) / (m₁ : ℝ) +
            (d : ℝ) * 2 ^ (d - 1) * (2 * (m₁ : ℝ) * M_g ^ 2) * (E_eff / D)) *
            (D ^ 2 * D ^ (d - 1) * D) := by
          rw [mul_pow]; field_simp [hD.ne']; ring
      _ = _ := by rw [hpow_d]
  have hnum : |val - D ^ (d + 2) * int_val| ≤
      ((C_diag * M_y ^ 2 * (SW_c / D) ^ (d + 2) +
          (2 * (d : ℝ) ^ 2 + 4 * (d : ℝ)) * M_y ^ 2 * 2 ^ (d + 2)) * ((B₀ : ℝ) - 1)⁻¹ +
        2 * M_y * 2 ^ (d + 2) * η_pert +
        (2 * M_g * 2 ^ d * 3 * (3 * L_g) + (d : ℝ) * 2 ^ (d - 1) * (6 * M_g * L_G)) / (m₁ : ℝ) +
        (2 * 2 ^ d * 3 + (d : ℝ) * 2 ^ (d - 1)) * (2 * (m₁ : ℝ) * M_g ^ 2) * (E_eff / D)) *
      D ^ (d + 2) := by
    have hcomb := hmain.trans
      (add_le_add (add_le_add (add_le_add (add_le_add h1 h2) h3) h4) h5)
    convert hcomb using 1
    ring
  have hdiv := div_le_div_of_nonneg_right hnum hD_pow.le
  rwa [mul_div_cancel_right₀ _ hD_pow.ne'] at hdiv

private lemma sqfreeTotientSum_wTrick_mul_prime_err {W p₁ : ℕ} {R_real cW E D fl_η : ℝ}
    (hp₁ : p₁.Prime) (hfl1 : 1 ≤ fl_η) (hfl_le : fl_η ≤ ((p₁ - 1 : ℕ) : ℝ))
    (hSW_2D : Nat.sqfreeTotientSum W R_real ≤ 2 * D)
    (hE_bd : ∀ y : ℝ, 1 ≤ y → |Nat.sqfreeTotientSum W y - cW * Real.log y| ≤ E) :
    ∀ y : ℝ, 1 ≤ y → y ≤ R_real →
      |Nat.sqfreeTotientSum (W * p₁) y - cW * Real.log y| ≤ E + fl_η⁻¹ * (2 * D) := by
  intro y hy1 hyR
  have hdiff_nn := sqfreeTotientSum_sub_mul_prime_nonneg W p₁ y
  have hdiff_le := sqfreeTotientSum_sub_mul_prime_le (W := W) hp₁ y
  have hinv_pm1 : ((p₁ - 1 : ℕ) : ℝ)⁻¹ ≤ fl_η⁻¹ := inv_anti₀ (by linarith) hfl_le
  have hmono : Nat.sqfreeTotientSum W y ≤ Nat.sqfreeTotientSum W R_real := by
    rw [Nat.sqfreeTotientSum_def, Nat.sqfreeTotientSum_def]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ by positivity
    intro u hu
    rcases Nat.mem_sqfreeCoprimeFinset_iff.mp hu with ⟨a, b, c, e⟩
    exact Nat.mem_sqfreeCoprimeFinset_iff.mpr ⟨a, b.trans (Nat.floor_mono hyR), c, e⟩
  have hsub_le : |Nat.sqfreeTotientSum (W * p₁) y - Nat.sqfreeTotientSum W y| ≤
      fl_η⁻¹ * (2 * D) := by
    rw [abs_sub_comm, abs_of_nonneg hdiff_nn]
    exact hdiff_le.trans (mul_le_mul hinv_pm1 (hmono.trans hSW_2D)
      (Nat.sqfreeTotientSum_nonneg _ _) (by positivity))
  calc |Nat.sqfreeTotientSum (W * p₁) y - cW * Real.log y|
      ≤ |Nat.sqfreeTotientSum (W * p₁) y - Nat.sqfreeTotientSum W y| +
        |Nat.sqfreeTotientSum W y - cW * Real.log y| := abs_sub_le _ _ _
    _ ≤ fl_η⁻¹ * (2 * D) + E := add_le_add hsub_le (hE_bd y hy1)
    _ = E + fl_η⁻¹ * (2 * D) := by ring

private lemma eventually_unif_B_S2_p1_AB
    {d : ℕ} (hd : 1 ≤ d) {θ η δ : ℝ} (hδ₁ : δ < θ / 2)
    (hη₀ : 0 < η) (hη₁ : η < θ / 2 - δ)
    {F : (Fin (d + 1) → ℝ) → ℝ} (hF_smooth : ContDiff ℝ (⊤ : ℕ∞) F)
    (hF_supp : ∀ u, u ∉ simplexRk (d + 1) → F u = 0)
    (m : Fin (d + 1)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∀ p₁ ∈ (Finset.Ioo ⌊(N : ℝ) ^ η⌋₊ ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊).filter Nat.Prime,
        |sonoS2BilinP1 (wTrickModulus N * p₁) ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊ m
            (coprimePerturbY (wTrickModulus N) ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊ p₁
              (sonoY ((N : ℝ) ^ (θ / 2 - δ)) (wTrickModulus N) F))
            (shiftPrimeY (wTrickModulus N) ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊ p₁ m
              (sonoY ((N : ℝ) ^ (θ / 2 - δ)) (wTrickModulus N) F)) /
          (((wTrickModulus N).totient : ℝ) / (wTrickModulus N : ℝ) *
            Real.log ((N : ℝ) ^ (θ / 2 - δ))) ^ (d + 2) -
          (((θ - 2 * δ) - 2 * (Real.log (p₁ : ℝ) / Real.log (N : ℝ))) / (θ - 2 * δ)) *
            (∫ uHat in unitCubeHat m,
              fiberA m F uHat *
                fiberB m (θ - 2 * δ) (Real.log (p₁ : ℝ) / Real.log (N : ℝ)) F uHat)| ≤ ε := by
  intro ε hε
  have hexp : 0 < θ / 2 - δ := by linarith
  have hθ' : 0 < θ - 2 * δ := by linarith
  obtain ⟨M_F, L_F, hM_F, hL_F, hF_bd, hF_lip⟩ :=
    exists_bound_and_lipschitz_of_contDiff_simplexRk hF_smooth hF_supp
  obtain ⟨C_diag, hC_diag, hB2⟩ := abs_selbergS2BilinForm_sub_integral_le hd
  obtain ⟨E, hE_nn, hE_bd, hE_lim⟩ := exists_sqfreeTotientSum_wTrick_err_div_cW
  obtain ⟨hSW_lim, hSWc_lim⟩ := tendsto_sqfreeTotientSum_wTrick_div hδ₁
  set M_y : ℝ := ((d : ℝ) + 2) * M_F
  have hM_y : 0 ≤ M_y := by dsimp [M_y]; positivity
  have hMF_le_My : M_F ≤ M_y := by
    dsimp [M_y]; nlinarith [show (1 : ℝ) ≤ (d : ℝ) by exact_mod_cast hd]
  set K_lip : ℝ := 2 * M_F * 2 ^ d * 3 * (3 * L_F) + (d : ℝ) * 2 ^ (d - 1) * (6 * M_F * L_F)
  obtain ⟨m₁, hm₁_pos, hm₁_lt⟩ : ∃ m₁ : ℕ, 1 ≤ m₁ ∧ K_lip / (m₁ : ℝ) < ε / 4 := by
    obtain ⟨m₁, hm₁⟩ := exists_nat_gt (K_lip / (ε / 4))
    refine ⟨max 1 m₁, le_max_left _ _, ?_⟩
    have hm1_pos : (0 : ℝ) < (max 1 m₁ : ℕ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    rw [div_lt_iff₀ hm1_pos]
    have hgt : K_lip / (ε / 4) < (max 1 m₁ : ℕ) :=
      hm₁.trans_le (Nat.cast_le.mpr (le_max_right _ _))
    rw [div_lt_iff₀ (by positivity)] at hgt
    linarith
  have hB0_lim : Tendsto (fun N : ℕ ↦ ((⌊wTrickCutoff N⌋₊ : ℝ) - 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop.comp
        tendsto_floor_wTrickCutoff_atTop).atTop_add tendsto_const_nhds)
  have hfl_η_atTop := tendsto_floor_rpow_atTop hη₀
  have hη_inv_lim : Tendsto (fun N : ℕ ↦ (⌊(N : ℝ) ^ η⌋₊ : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hfl_η_atTop
  have hW_small_η : ∀ᶠ N : ℕ in atTop, (wTrickModulus N : ℝ) < (N : ℝ) ^ η := by
    filter_upwards [(tendsto_order.mp (tendsto_wTrickModulus_div_rpow_zero hη₀)).2 1 zero_lt_one,
      eventually_ge_atTop 2] with N hlt hN2
    exact (div_lt_one (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) η)).mp hlt
  have hdiag_lim : Tendsto (fun N : ℕ ↦
      (C_diag * M_y ^ 2 *
          (Nat.sqfreeTotientSum (wTrickModulus N) (⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊ : ℝ) /
            (((wTrickModulus N).totient : ℝ) / (wTrickModulus N : ℝ) *
              Real.log ((N : ℝ) ^ (θ / 2 - δ)))) ^ (d + 2) +
        (2 * (d : ℝ) ^ 2 + 4 * (d : ℝ)) * M_y ^ 2 * 2 ^ (d + 2)) *
        ((⌊wTrickCutoff N⌋₊ : ℝ) - 1)⁻¹) atTop (𝓝 0) := by
    have h1 := ((hSWc_lim.pow (d + 2)).const_mul (C_diag * M_y ^ 2)).add
      (tendsto_const_nhds (x := (2 * (d : ℝ) ^ 2 + 4 * (d : ℝ)) * M_y ^ 2 * 2 ^ (d + 2)))
    simpa using h1.mul hB0_lim
  have hpert_lim : Tendsto (fun N : ℕ ↦
      2 * M_y * 2 ^ (d + 2) * (((d + 1 : ℕ) : ℝ) * M_F * (⌊(N : ℝ) ^ η⌋₊ : ℝ)⁻¹))
      atTop (𝓝 0) := by
    simpa [mul_assoc] using (hη_inv_lim.const_mul (((d + 1 : ℕ) : ℝ) * M_F)).const_mul
      (2 * M_y * 2 ^ (d + 2))
  set K_E : ℝ := (2 * 2 ^ d * 3 + (d : ℝ) * 2 ^ (d - 1)) * (2 * (m₁ : ℝ) * M_F ^ 2)
  have hEeff_lim : Tendsto (fun N : ℕ ↦
      K_E * ((θ / 2 - δ)⁻¹ *
          (E N / (((wTrickModulus N).totient : ℝ) / (wTrickModulus N : ℝ) * Real.log (N : ℝ))) +
        (⌊(N : ℝ) ^ η⌋₊ : ℝ)⁻¹ * 2)) atTop (𝓝 0) := by
    simpa using ((hE_lim.const_mul (θ / 2 - δ)⁻¹).add (hη_inv_lim.mul_const 2)).const_mul K_E
  have hcut9 : ∀ᶠ N : ℕ in atTop, 9 ≤ ⌊wTrickCutoff N⌋₊ :=
    tendsto_floor_wTrickCutoff_atTop.eventually (eventually_ge_atTop 9)
  have hW2 : ∀ᶠ N : ℕ in atTop, 2 ≤ wTrickModulus N := by
    filter_upwards [hcut9] with N h9
    exact Nat.le_of_dvd (wTrickModulus_pos N)
      (prime_dvd_wTrickModulus_of_le Nat.prime_two (by omega))
  filter_upwards [eventually_ge_atTop 16, hcut9, hW2, hW_small_η,
    hfl_η_atTop.eventually (eventually_ge_atTop 1),
    (tendsto_order.mp hSW_lim).2 2 (by norm_num),
    (tendsto_order.mp hdiag_lim).2 (ε / 4) (by positivity),
    (tendsto_order.mp hpert_lim).2 (ε / 4) (by positivity),
    (tendsto_order.mp hEeff_lim).2 (ε / 4) (by positivity)] with
      N h16 h9 hW2 hW_η hfl1 hSW2 hd4 hp4 he4
  intro p₁ hp₁_mem
  rcases p1_bounds_of_mem hp₁_mem with ⟨hp₁_pr, hp₁_gt, hp₁_lt, hp₁_fl⟩
  set W := wTrickModulus N
  set R_real : ℝ := (N : ℝ) ^ (θ / 2 - δ)
  set R : ℕ := ⌈R_real⌉₊
  set B₀ : ℕ := ⌊wTrickCutoff N⌋₊
  set cW : ℝ := (W.totient : ℝ) / (W : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hR1 : 1 < R_real := Real.one_lt_rpow hN1 hexp
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hlogR_eq : Real.log R_real = (θ / 2 - δ) * Real.log (N : ℝ) := Real.log_rpow hN_pos _
  have hlogR : 0 < Real.log R_real := Real.log_pos hR1
  have hcW_pos : 0 < cW := div_pos (Nat.cast_pos.mpr (totient_wTrickModulus_pos N))
    (Nat.cast_pos.mpr (wTrickModulus_pos N))
  set D : ℝ := cW * Real.log R_real
  have hD_pos : 0 < D := mul_pos hcW_pos hlogR
  have hp₁W : p₁.Coprime W :=
    hp₁_pr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (wTrickModulus_pos N)
      (by exact_mod_cast (hW_η.trans hp₁_gt : (W : ℝ) < (p₁ : ℝ))))
  have hWp2 : 2 ≤ W * p₁ := le_trans hW2 (Nat.le_mul_of_pos_right W hp₁_pr.pos)
  have hWp_primes : ∀ p : ℕ, p.Prime → p ≤ B₀ → p ∣ W * p₁ := fun p hp hle ↦
    dvd_mul_of_dvd_left (prime_dvd_wTrickModulus_of_le hp hle) p₁
  have hSW_le_2D : Nat.sqfreeTotientSum W R_real ≤ 2 * D := by
    have := (div_le_iff₀ hD_pos).mp hSW2.le; linarith
  have hfl_le_pm1 : (⌊(N : ℝ) ^ η⌋₊ : ℝ) ≤ ((p₁ - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : ⌊(N : ℝ) ^ η⌋₊ ≤ p₁ - 1)
  have hinv_pm1 : ((p₁ - 1 : ℕ) : ℝ)⁻¹ ≤ (⌊(N : ℝ) ^ η⌋₊ : ℝ)⁻¹ :=
    inv_anti₀ (by linarith) hfl_le_pm1
  set E_eff : ℝ := E N + (⌊(N : ℝ) ^ η⌋₊ : ℝ)⁻¹ * (2 * D)
  have hE_eff_nn : 0 ≤ E_eff := by have := hE_nn N; dsimp [E_eff]; positivity
  have hS_Wp := sqfreeTotientSum_wTrick_mul_prime_err hp₁_pr hfl1 hfl_le_pm1 hSW_le_2D (hE_bd N h16)
  set ξ : ℝ := Real.log (p₁ : ℝ) / Real.log (N : ℝ)
  have hξ₀ : 0 ≤ ξ := div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hp₁_pr.one_le)) hlogN.le
  have hξ₁ : ξ ≤ (θ - 2 * δ) / 2 := by
    dsimp [ξ]; rw [div_le_iff₀ hlogN]
    calc Real.log (p₁ : ℝ) ≤ Real.log R_real :=
          Real.log_le_log (Nat.cast_pos.mpr hp₁_pr.pos) hp₁_lt.le
      _ = ((θ - 2 * δ) / 2) * Real.log (N : ℝ) := by rw [hlogR_eq]; ring
  set η_pert : ℝ := ((d + 1 : ℕ) : ℝ) * M_F * (⌊(N : ℝ) ^ η⌋₊ : ℝ)⁻¹
  have hη_pert_nn : 0 ≤ η_pert := by dsimp [η_pert]; positivity
  let g₁ : (Fin d → ℝ) → ℝ → ℝ := fun v t ↦ F (m.insertNth (0 + t) v)
  let g₂ : (Fin d → ℝ) → ℝ → ℝ := fun v t ↦ F (m.insertNth (2 * ξ / (θ - 2 * δ) + t) v)
  obtain ⟨hg₁_bd, hg₁_lip, hG₁_bd, hG₁_lip⟩ :=
    shift_fiber_properties m hM_F hL_F hF_smooth.continuous hF_bd hF_lip 0
  obtain ⟨hg₂_bd, hg₂_lip, hG₂_bd, hG₂_lip⟩ :=
    shift_fiber_properties m hM_F hL_F hF_smooth.continuous hF_bd hF_lip (2 * ξ / (θ - 2 * δ))
  have hmain := hB2 h9 hWp2 hm₁_pos hWp_primes hR1 hcW_pos.le hE_eff_nn hM_y hM_F hL_F hL_F
    hη_pert_nn hMF_le_My hS_Wp m
    (coprimePerturbY_supp _) (shiftPrimeY_supp m _)
    (abs_coprimePerturbY_le hp₁_pr.two_le hM_F hF_bd)
    (fun r ↦ (abs_shiftPrimeY_le hM_F hF_bd m r).trans hMF_le_My)
    hg₁_bd hg₂_bd hg₁_lip hg₂_lip hG₁_bd hG₂_bd hG₁_lip hG₂_lip
    (fun u' hu' hsq_u' r₀ hr₀ hcop_r₀ ↦ by
      constructor
      · have h1 := coprimePerturbY_pert_le m hR1 hM_F hp₁_pr.two_le hF_smooth hF_supp hF_bd
          hu' hsq_u' hr₀ hcop_r₀
        simpa [g₁, zero_add] using h1.trans (by
          rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hinv_pm1 (by positivity))
      · exact (shiftPrimeY_pert_eq_zero m hδ₁ (by omega) hp₁_pr hp₁W hF_smooth hF_supp
          hu' hsq_u' hr₀ hcop_r₀).trans hη_pert_nn)
  have hint_eq :
      (∫ v in unitCube d, (∫ t in (0 : ℝ)..1, g₁ v t) * (∫ t in (0 : ℝ)..1, g₂ v t)) =
      (((θ - 2 * δ) - 2 * ξ) / (θ - 2 * δ)) *
        (∫ uHat in unitCubeHat m, fiberA m F uHat * fiberB m (θ - 2 * δ) ξ F uHat) := by
    rw [integral_unitCubeHat_eq_unitCube m, ← MeasureTheory.integral_const_mul]
    have hmeas : MeasurableSet (unitCube d) := by
      rw [unitCube_def]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
    refine MeasureTheory.setIntegral_congr_fun hmeas fun v _ ↦ ?_
    have h1 : (∫ t in (0 : ℝ)..1, g₁ v t) = fiberA m F (fun j ↦ v ((equivFinPred m).symm j)) := by
      simpa [g₁, zero_add] using (fiberA_comp_equivFinPred m hF_supp v).symm
    have h2 : (∫ t in (0 : ℝ)..1, g₂ v t) =
        (((θ - 2 * δ) - 2 * ξ) / (θ - 2 * δ)) *
          fiberB m (θ - 2 * δ) ξ F (fun j ↦ v ((equivFinPred m).symm j)) :=
      integral_shift_eq_mul_fiberB m hθ' hξ₀ hξ₁ hF_smooth.continuous hF_supp v
    rw [h1, h2]; ring
  rw [hint_eq] at hmain
  have hdiv := abs_selbergS2BilinForm_p1_div_le hd h9 hm₁_pos
    hC_diag hD_pos hE_eff_nn hM_y hM_F hL_F hL_F hη_pert_nn
    (sub_nonneg.mp (sqfreeTotientSum_sub_mul_prime_nonneg W p₁ R_real))
    (sub_nonneg.mp (sqfreeTotientSum_sub_mul_prime_nonneg W p₁ (R : ℝ)))
    hSW_le_2D (Nat.sqfreeTotientSum_nonneg W (R : ℝ)) hmain
  have hEeff_div : E_eff / D =
      (θ / 2 - δ)⁻¹ * (E N / (cW * Real.log (N : ℝ))) + (⌊(N : ℝ) ^ η⌋₊ : ℝ)⁻¹ * 2 := by
    dsimp [E_eff, D]; rw [hlogR_eq]; field_simp [hexp.ne', hcW_pos.ne', hlogN.ne']
  rw [hEeff_div] at hdiv
  dsimp only [sonoS2BilinP1]
  linarith

private lemma eventually_unif_B_S2_p1_B
    {d : ℕ} (hd : 1 ≤ d) {θ η δ : ℝ} (hδ₁ : δ < θ / 2)
    (hη₀ : 0 < η) (hη₁ : η < θ / 2 - δ)
    {F : (Fin (d + 1) → ℝ) → ℝ} (hF_smooth : ContDiff ℝ (⊤ : ℕ∞) F)
    (hF_supp : ∀ u, u ∉ simplexRk (d + 1) → F u = 0)
    (m : Fin (d + 1)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∀ p₁ ∈ (Finset.Ioo ⌊(N : ℝ) ^ η⌋₊ ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊).filter Nat.Prime,
        |sonoS2BilinP1 (wTrickModulus N * p₁) ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊ m
            (shiftPrimeY (wTrickModulus N) ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊ p₁ m
              (sonoY ((N : ℝ) ^ (θ / 2 - δ)) (wTrickModulus N) F))
            (shiftPrimeY (wTrickModulus N) ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊ p₁ m
              (sonoY ((N : ℝ) ^ (θ / 2 - δ)) (wTrickModulus N) F)) /
          (((wTrickModulus N).totient : ℝ) / (wTrickModulus N : ℝ) *
            Real.log ((N : ℝ) ^ (θ / 2 - δ))) ^ (d + 2) -
          ((((θ - 2 * δ) - 2 * (Real.log (p₁ : ℝ) / Real.log (N : ℝ))) / (θ - 2 * δ)) ^ 2) *
            (∫ uHat in unitCubeHat m,
              (fiberB m (θ - 2 * δ) (Real.log (p₁ : ℝ) / Real.log (N : ℝ)) F uHat) ^ 2)| ≤ ε := by
  intro ε hε
  have hexp : 0 < θ / 2 - δ := by linarith
  have hθ' : 0 < θ - 2 * δ := by linarith
  obtain ⟨M_F, L_F, hM_F, hL_F, hF_bd, hF_lip⟩ :=
    exists_bound_and_lipschitz_of_contDiff_simplexRk hF_smooth hF_supp
  obtain ⟨C_diag, hC_diag, hB2⟩ := abs_selbergS2BilinForm_sub_integral_le hd
  obtain ⟨E, hE_nn, hE_bd, hE_lim⟩ := exists_sqfreeTotientSum_wTrick_err_div_cW
  obtain ⟨hSW_lim, hSWc_lim⟩ := tendsto_sqfreeTotientSum_wTrick_div hδ₁
  set K_lip : ℝ := 2 * M_F * 2 ^ d * 3 * (3 * L_F) + (d : ℝ) * 2 ^ (d - 1) * (6 * M_F * L_F)
  obtain ⟨m₁, hm₁_pos, hm₁_lt⟩ : ∃ m₁ : ℕ, 1 ≤ m₁ ∧ K_lip / (m₁ : ℝ) < ε / 3 := by
    obtain ⟨m₁, hm₁⟩ := exists_nat_gt (K_lip / (ε / 3))
    refine ⟨max 1 m₁, le_max_left _ _, ?_⟩
    have hm1_pos : (0 : ℝ) < (max 1 m₁ : ℕ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    rw [div_lt_iff₀ hm1_pos]
    have hgt : K_lip / (ε / 3) < (max 1 m₁ : ℕ) :=
      hm₁.trans_le (Nat.cast_le.mpr (le_max_right _ _))
    rw [div_lt_iff₀ (by positivity)] at hgt
    linarith
  have hB0_lim : Tendsto (fun N : ℕ ↦ ((⌊wTrickCutoff N⌋₊ : ℝ) - 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop.comp
        tendsto_floor_wTrickCutoff_atTop).atTop_add tendsto_const_nhds)
  have hfl_η_atTop := tendsto_floor_rpow_atTop hη₀
  have hη_inv_lim : Tendsto (fun N : ℕ ↦ (⌊(N : ℝ) ^ η⌋₊ : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hfl_η_atTop
  have hW_small_η : ∀ᶠ N : ℕ in atTop, (wTrickModulus N : ℝ) < (N : ℝ) ^ η := by
    filter_upwards [(tendsto_order.mp (tendsto_wTrickModulus_div_rpow_zero hη₀)).2 1 zero_lt_one,
      eventually_ge_atTop 2] with N hlt hN2
    exact (div_lt_one (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) η)).mp hlt
  have hdiag_lim : Tendsto (fun N : ℕ ↦
      (C_diag * M_F ^ 2 *
          (Nat.sqfreeTotientSum (wTrickModulus N) (⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊ : ℝ) /
            (((wTrickModulus N).totient : ℝ) / (wTrickModulus N : ℝ) *
              Real.log ((N : ℝ) ^ (θ / 2 - δ)))) ^ (d + 2) +
        (2 * (d : ℝ) ^ 2 + 4 * (d : ℝ)) * M_F ^ 2 * 2 ^ (d + 2)) *
        ((⌊wTrickCutoff N⌋₊ : ℝ) - 1)⁻¹) atTop (𝓝 0) := by
    have h1 := ((hSWc_lim.pow (d + 2)).const_mul (C_diag * M_F ^ 2)).add
      (tendsto_const_nhds (x := (2 * (d : ℝ) ^ 2 + 4 * (d : ℝ)) * M_F ^ 2 * 2 ^ (d + 2)))
    simpa using h1.mul hB0_lim
  set K_E : ℝ := (2 * 2 ^ d * 3 + (d : ℝ) * 2 ^ (d - 1)) * (2 * (m₁ : ℝ) * M_F ^ 2)
  have hEeff_lim : Tendsto (fun N : ℕ ↦
      K_E * ((θ / 2 - δ)⁻¹ *
          (E N / (((wTrickModulus N).totient : ℝ) / (wTrickModulus N : ℝ) * Real.log (N : ℝ))) +
        (⌊(N : ℝ) ^ η⌋₊ : ℝ)⁻¹ * 2)) atTop (𝓝 0) := by
    simpa using ((hE_lim.const_mul (θ / 2 - δ)⁻¹).add (hη_inv_lim.mul_const 2)).const_mul K_E
  have hcut9 : ∀ᶠ N : ℕ in atTop, 9 ≤ ⌊wTrickCutoff N⌋₊ :=
    tendsto_floor_wTrickCutoff_atTop.eventually (eventually_ge_atTop 9)
  have hW2 : ∀ᶠ N : ℕ in atTop, 2 ≤ wTrickModulus N := by
    filter_upwards [hcut9] with N h9
    exact Nat.le_of_dvd (wTrickModulus_pos N)
      (prime_dvd_wTrickModulus_of_le Nat.prime_two (by omega))
  filter_upwards [eventually_ge_atTop 16, hcut9, hW2, hW_small_η,
    hfl_η_atTop.eventually (eventually_ge_atTop 1),
    (tendsto_order.mp hSW_lim).2 2 (by norm_num),
    (tendsto_order.mp hdiag_lim).2 (ε / 3) (by positivity),
    (tendsto_order.mp hEeff_lim).2 (ε / 3) (by positivity)] with
      N h16 h9 hW2 hW_η hfl1 hSW2 hd3 he3
  intro p₁ hp₁_mem
  rcases p1_bounds_of_mem hp₁_mem with ⟨hp₁_pr, hp₁_gt, hp₁_lt, hp₁_fl⟩
  set W := wTrickModulus N
  set R_real : ℝ := (N : ℝ) ^ (θ / 2 - δ)
  set R : ℕ := ⌈R_real⌉₊
  set B₀ : ℕ := ⌊wTrickCutoff N⌋₊
  set cW : ℝ := (W.totient : ℝ) / (W : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hR1 : 1 < R_real := Real.one_lt_rpow hN1 hexp
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hlogR_eq : Real.log R_real = (θ / 2 - δ) * Real.log (N : ℝ) := Real.log_rpow hN_pos _
  have hlogR : 0 < Real.log R_real := Real.log_pos hR1
  have hcW_pos : 0 < cW := div_pos (Nat.cast_pos.mpr (totient_wTrickModulus_pos N))
    (Nat.cast_pos.mpr (wTrickModulus_pos N))
  set D : ℝ := cW * Real.log R_real
  have hD_pos : 0 < D := mul_pos hcW_pos hlogR
  have hp₁W : p₁.Coprime W :=
    hp₁_pr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (wTrickModulus_pos N)
      (by exact_mod_cast (hW_η.trans hp₁_gt : (W : ℝ) < (p₁ : ℝ))))
  have hWp2 : 2 ≤ W * p₁ := le_trans hW2 (Nat.le_mul_of_pos_right W hp₁_pr.pos)
  have hWp_primes : ∀ p : ℕ, p.Prime → p ≤ B₀ → p ∣ W * p₁ := fun p hp hle ↦
    dvd_mul_of_dvd_left (prime_dvd_wTrickModulus_of_le hp hle) p₁
  have hSW_le_2D : Nat.sqfreeTotientSum W R_real ≤ 2 * D := by
    have := (div_le_iff₀ hD_pos).mp hSW2.le; linarith
  have hfl_le_pm1 : (⌊(N : ℝ) ^ η⌋₊ : ℝ) ≤ ((p₁ - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : ⌊(N : ℝ) ^ η⌋₊ ≤ p₁ - 1)
  set E_eff : ℝ := E N + (⌊(N : ℝ) ^ η⌋₊ : ℝ)⁻¹ * (2 * D)
  have hE_eff_nn : 0 ≤ E_eff := by have := hE_nn N; dsimp [E_eff]; positivity
  have hS_Wp := sqfreeTotientSum_wTrick_mul_prime_err hp₁_pr hfl1 hfl_le_pm1 hSW_le_2D (hE_bd N h16)
  set ξ : ℝ := Real.log (p₁ : ℝ) / Real.log (N : ℝ)
  have hξ₀ : 0 ≤ ξ := div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hp₁_pr.one_le)) hlogN.le
  have hξ₁ : ξ ≤ (θ - 2 * δ) / 2 := by
    dsimp [ξ]; rw [div_le_iff₀ hlogN]
    calc Real.log (p₁ : ℝ) ≤ Real.log R_real :=
          Real.log_le_log (Nat.cast_pos.mpr hp₁_pr.pos) hp₁_lt.le
      _ = ((θ - 2 * δ) / 2) * Real.log (N : ℝ) := by rw [hlogR_eq]; ring
  let g₂ : (Fin d → ℝ) → ℝ → ℝ := fun v t ↦ F (m.insertNth (2 * ξ / (θ - 2 * δ) + t) v)
  obtain ⟨hg₂_bd, hg₂_lip, hG₂_bd, hG₂_lip⟩ :=
    shift_fiber_properties m hM_F hL_F hF_smooth.continuous hF_bd hF_lip (2 * ξ / (θ - 2 * δ))
  have hmain := hB2 h9 hWp2 hm₁_pos hWp_primes hR1 hcW_pos.le hE_eff_nn hM_F hM_F hL_F hL_F
    le_rfl le_rfl hS_Wp m
    (shiftPrimeY_supp m _) (shiftPrimeY_supp m _)
    (abs_shiftPrimeY_le hM_F hF_bd m) (abs_shiftPrimeY_le hM_F hF_bd m)
    hg₂_bd hg₂_bd hg₂_lip hg₂_lip hG₂_bd hG₂_bd hG₂_lip hG₂_lip
    (fun u' hu' hsq_u' r₀ hr₀ hcop_r₀ ↦
      ⟨shiftPrimeY_pert_eq_zero m hδ₁ (by omega) hp₁_pr hp₁W hF_smooth hF_supp
          hu' hsq_u' hr₀ hcop_r₀,
       shiftPrimeY_pert_eq_zero m hδ₁ (by omega) hp₁_pr hp₁W hF_smooth hF_supp
          hu' hsq_u' hr₀ hcop_r₀⟩)
  have hint_eq :
      (∫ v in unitCube d, (∫ t in (0 : ℝ)..1, g₂ v t) * (∫ t in (0 : ℝ)..1, g₂ v t)) =
      ((((θ - 2 * δ) - 2 * ξ) / (θ - 2 * δ)) ^ 2) *
        (∫ uHat in unitCubeHat m, (fiberB m (θ - 2 * δ) ξ F uHat) ^ 2) := by
    rw [integral_unitCubeHat_eq_unitCube m, ← MeasureTheory.integral_const_mul]
    have hmeas : MeasurableSet (unitCube d) := by
      rw [unitCube_def]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
    refine MeasureTheory.setIntegral_congr_fun hmeas fun v _ ↦ ?_
    have h2 : (∫ t in (0 : ℝ)..1, g₂ v t) =
        (((θ - 2 * δ) - 2 * ξ) / (θ - 2 * δ)) *
          fiberB m (θ - 2 * δ) ξ F (fun j ↦ v ((equivFinPred m).symm j)) :=
      integral_shift_eq_mul_fiberB m hθ' hξ₀ hξ₁ hF_smooth.continuous hF_supp v
    rw [h2]; ring
  rw [hint_eq] at hmain
  have hdiv := abs_selbergS2BilinForm_p1_div_le hd h9 hm₁_pos
    hC_diag hD_pos hE_eff_nn hM_F hM_F hL_F hL_F le_rfl
    (sub_nonneg.mp (sqfreeTotientSum_sub_mul_prime_nonneg W p₁ R_real))
    (sub_nonneg.mp (sqfreeTotientSum_sub_mul_prime_nonneg W p₁ (R : ℝ)))
    hSW_le_2D (Nat.sqfreeTotientSum_nonneg W (R : ℝ)) hmain
  have hEeff_div : E_eff / D =
      (θ / 2 - δ)⁻¹ * (E N / (cW * Real.log (N : ℝ))) + (⌊(N : ℝ) ^ η⌋₊ : ℝ)⁻¹ * 2 := by
    dsimp [E_eff, D]; rw [hlogR_eq]; field_simp [hexp.ne', hcW_pos.ne', hlogN.ne']
  rw [hEeff_div] at hdiv
  dsimp only [sonoS2BilinP1]
  linarith

private lemma abs_mul_three_sub_le {a₁ b₁ c₁ a₂ b₂ c₂ A B C : ℝ}
    (ha : |a₂| ≤ A) (hb : |b₂| ≤ B) (hc : |c₂| ≤ C)
    (h1 : |a₁ - a₂| ≤ 1) (h2 : |b₁ - b₂| ≤ 1) :
    |a₁ * b₁ * c₁ - a₂ * b₂ * c₂| ≤
      (A + 1) * (B + 1) * |c₁ - c₂| + (A + 1) * C * |b₁ - b₂| + B * C * |a₁ - a₂| := by
  have ha1 : |a₁| ≤ A + 1 := by linarith [abs_sub_abs_le_abs_sub a₁ a₂]
  have hb1 : |b₁| ≤ B + 1 := by linarith [abs_sub_abs_le_abs_sub b₁ b₂]
  have hsplit : a₁ * b₁ * c₁ - a₂ * b₂ * c₂ =
      a₁ * b₁ * (c₁ - c₂) + a₁ * (b₁ - b₂) * c₂ + (a₁ - a₂) * b₂ * c₂ := by ring
  rw [hsplit]
  have hA1 : 0 ≤ A + 1 := by linarith [abs_nonneg a₂]
  have hB : 0 ≤ B := le_trans (abs_nonneg b₂) hb
  calc |a₁ * b₁ * (c₁ - c₂) + a₁ * (b₁ - b₂) * c₂ + (a₁ - a₂) * b₂ * c₂|
      ≤ |a₁ * b₁ * (c₁ - c₂) + a₁ * (b₁ - b₂) * c₂| + |(a₁ - a₂) * b₂ * c₂| := abs_add_le _ _
    _ ≤ |a₁ * b₁ * (c₁ - c₂)| + |a₁ * (b₁ - b₂) * c₂| + |(a₁ - a₂) * b₂ * c₂| :=
        add_le_add (abs_add_le _ _) le_rfl
    _ = |a₁| * |b₁| * |c₁ - c₂| + |a₁| * |b₁ - b₂| * |c₂| + |a₁ - a₂| * |b₂| * |c₂| := by
        simp only [abs_mul]
    _ ≤ (A + 1) * (B + 1) * |c₁ - c₂| + (A + 1) * |b₁ - b₂| * C + |a₁ - a₂| * B * C := by
        have ht1 : |a₁| * |b₁| * |c₁ - c₂| ≤ (A + 1) * (B + 1) * |c₁ - c₂| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul ha1 hb1 (abs_nonneg _) hA1) (abs_nonneg _)
        have ht2 : |a₁| * |b₁ - b₂| * |c₂| ≤ (A + 1) * |b₁ - b₂| * C :=
          mul_le_mul (mul_le_mul_of_nonneg_right ha1 (abs_nonneg _)) hc (abs_nonneg _)
            (mul_nonneg hA1 (abs_nonneg _))
        have ht3 : |a₁ - a₂| * |b₂| * |c₂| ≤ |a₁ - a₂| * B * C :=
          mul_le_mul (mul_le_mul_of_nonneg_left hb (abs_nonneg _)) hc (abs_nonneg _)
            (mul_nonneg (abs_nonneg _) hB)
        linarith
    _ = _ := by ring

private lemma eventually_unif_triple_prod
    {θ η δ K_c a₂ C_I : ℝ}
    (hθ₁ : θ ≤ 1) (hδ₀ : 0 < δ) (hδ₁ : δ < θ / 2)
    (hη₀ : 0 < η) (hη₁ : η < min (1 / 4) (θ / 2 - δ))
    (hKc_pos : 0 < K_c) (ha₂ : |a₂| ≤ 1) (hC_I_pos : 0 < C_I)
    {a₁ : ℕ → ℝ} {B : ℕ → ℕ → ℝ} {c₂ g : ℝ → ℝ}
    (ha₁_ev : ∀ δ₁ : ℝ, 0 < δ₁ → ∀ᶠ N : ℕ in atTop,
      ∀ p₁ ∈ (Finset.Ioo ⌊(N : ℝ) ^ η⌋₊ ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊).filter Nat.Prime,
        |a₁ p₁ - a₂| ≤ δ₁)
    (hB_ev : ∀ δ₁ : ℝ, 0 < δ₁ → ∀ᶠ N : ℕ in atTop,
      ∀ p₁ ∈ (Finset.Ioo ⌊(N : ℝ) ^ η⌋₊ ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊).filter Nat.Prime,
        |B N p₁ - c₂ (Real.log (p₁ : ℝ) / Real.log (N : ℝ))| ≤ δ₁)
    (hc₂_bd : ∀ ξ ∈ Set.Icc η (θ / 2 - δ), |c₂ ξ| ≤ C_I)
    (hg_eq : ∀ ξ ∈ Set.Icc η (θ / 2 - δ), g ξ = K_c * (a₂ * (1 - ξ)⁻¹ * c₂ ξ)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∀ p₁ ∈ (Finset.Ioo ⌊(N : ℝ) ^ η⌋₊ ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊).filter Nat.Prime,
        |K_c * a₁ p₁ * ((piFlat (N / p₁) : ℝ) / ((N : ℝ) / Real.log (N : ℝ))) * B N p₁ -
          g (Real.log (p₁ : ℝ) / Real.log (N : ℝ)) / (p₁ : ℝ)| ≤ ε / (p₁ : ℝ) := by
  intro ε hε
  set ε' : ℝ := ε / K_c
  have hε' : 0 < ε' := by positivity
  set δ₁ : ℝ := min 1 (ε' / (12 * C_I + 6))
  have hδ₁_pos : 0 < δ₁ := by positivity
  have hδ₁_le1 : δ₁ ≤ 1 := min_le_left _ _
  have hδ₁_le2 : δ₁ ≤ ε' / (12 * C_I + 6) := min_le_right _ _
  filter_upwards [eventually_ge_atTop 16, ha₁_ev δ₁ hδ₁_pos,
    eventually_unif_piFlat_div_err hθ₁ hδ₀ hδ₁ hη₀ hη₁ δ₁ hδ₁_pos,
    hB_ev δ₁ hδ₁_pos] with N h16 ha₁ hpi hB
  intro p₁ hp₁
  rcases p1_bounds_of_mem hp₁ with ⟨hp₁_pr, hp₁_gt, hp₁_lt, _⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hp₁_pos : (0 : ℝ) < (p₁ : ℝ) := Nat.cast_pos.mpr hp₁_pr.pos
  set ξ : ℝ := Real.log (p₁ : ℝ) / Real.log (N : ℝ)
  have hξ_mem : ξ ∈ Set.Icc η (θ / 2 - δ) := by
    constructor
    · dsimp [ξ]; rw [le_div_iff₀ hlogN]
      calc η * Real.log (N : ℝ) = Real.log ((N : ℝ) ^ η) := (Real.log_rpow hN_pos η).symm
        _ ≤ Real.log (p₁ : ℝ) := Real.log_le_log (Real.rpow_pos_of_pos hN_pos η) hp₁_gt.le
    · dsimp [ξ]; rw [div_le_iff₀ hlogN]
      calc Real.log (p₁ : ℝ) ≤ Real.log ((N : ℝ) ^ (θ / 2 - δ)) :=
            Real.log_le_log hp₁_pos hp₁_lt.le
        _ = (θ / 2 - δ) * Real.log (N : ℝ) := Real.log_rpow hN_pos _
  have h1mξ_pos : 0 < 1 - ξ := by linarith [hξ_mem.2]
  have hb1_err : |(p₁ : ℝ) * ((piFlat (N / p₁) : ℝ) / ((N : ℝ) / Real.log (N : ℝ))) -
      (1 - ξ)⁻¹| ≤ δ₁ := by
    have hmul := mul_le_mul_of_nonneg_left (hpi p₁ hp₁) hp₁_pos.le
    have hcancel : (p₁ : ℝ) * (δ₁ * (p₁ : ℝ)⁻¹) = δ₁ := by field_simp [hp₁_pos.ne']
    rw [hcancel] at hmul
    have hlhs : (p₁ : ℝ) * |(piFlat (N / p₁) : ℝ) / ((N : ℝ) / Real.log (N : ℝ)) -
          (p₁ : ℝ)⁻¹ / (1 - ξ)| =
        |(p₁ : ℝ) * ((piFlat (N / p₁) : ℝ) / ((N : ℝ) / Real.log (N : ℝ))) - (1 - ξ)⁻¹| := by
      rw [← abs_of_pos hp₁_pos, ← abs_mul, mul_sub, abs_of_pos hp₁_pos]
      congr 2; field_simp [hp₁_pos.ne', h1mξ_pos.ne']
    linarith
  have htri := abs_mul_three_sub_le (a₁ := a₁ p₁)
    (b₁ := (p₁ : ℝ) * ((piFlat (N / p₁) : ℝ) / ((N : ℝ) / Real.log (N : ℝ))))
    (c₁ := B N p₁) (a₂ := a₂) (b₂ := (1 - ξ)⁻¹) (c₂ := c₂ ξ) (A := 1) (B := 2) (C := C_I)
    ha₂
    (by rw [abs_of_pos (inv_pos.mpr h1mξ_pos)]
        exact (inv_le_comm₀ h1mξ_pos (by norm_num)).mpr (by norm_num; linarith [hξ_mem.2]))
    (hc₂_bd ξ hξ_mem) ((ha₁ p₁ hp₁).trans hδ₁_le1) (hb1_err.trans hδ₁_le1)
  have htri_le : |a₁ p₁ * ((p₁ : ℝ) * ((piFlat (N / p₁) : ℝ) / ((N : ℝ) / Real.log (N : ℝ)))) *
      B N p₁ - a₂ * (1 - ξ)⁻¹ * c₂ ξ| ≤ ε' := by
    have hbd1 : (1 + 1) * (2 + 1) * |B N p₁ - c₂ ξ| ≤ 6 * δ₁ := by linarith [hB p₁ hp₁]
    have hbd2 : (1 + 1) * C_I *
        |(p₁ : ℝ) * ((piFlat (N / p₁) : ℝ) / ((N : ℝ) / Real.log (N : ℝ))) - (1 - ξ)⁻¹| ≤
        2 * C_I * δ₁ := by
      have := mul_le_mul_of_nonneg_left hb1_err (by positivity : 0 ≤ (1 + 1) * C_I); linarith
    have hbd3 : 2 * C_I * |a₁ p₁ - a₂| ≤ 2 * C_I * δ₁ :=
      mul_le_mul_of_nonneg_left (ha₁ p₁ hp₁) (by positivity)
    have hsum_δ : (12 * C_I + 6) * δ₁ ≤ ε' := by
      have := mul_le_mul_of_nonneg_left hδ₁_le2 (by positivity : 0 ≤ 12 * C_I + 6)
      rwa [mul_div_cancel₀ _ (by positivity)] at this
    have hCIδ : 0 ≤ C_I * δ₁ := mul_nonneg hC_I_pos.le hδ₁_pos.le
    linarith
  have hg_p : g ξ / (p₁ : ℝ) = K_c * (a₂ * (1 - ξ)⁻¹ * c₂ ξ) / (p₁ : ℝ) := by rw [hg_eq ξ hξ_mem]
  have ha_p : K_c * a₁ p₁ * ((piFlat (N / p₁) : ℝ) / ((N : ℝ) / Real.log (N : ℝ))) * B N p₁ =
      K_c * (a₁ p₁ * ((p₁ : ℝ) * ((piFlat (N / p₁) : ℝ) / ((N : ℝ) / Real.log (N : ℝ)))) *
        B N p₁) / (p₁ : ℝ) := by field_simp [hp₁_pos.ne']
  rw [ha_p, hg_p, ← sub_div, ← mul_sub, abs_div, abs_mul, abs_of_pos hKc_pos, abs_of_pos hp₁_pos]
  exact div_le_div_of_nonneg_right
    ((mul_le_mul_of_nonneg_left htri_le hKc_pos.le).trans_eq (mul_div_cancel₀ ε hKc_pos.ne'))
    hp₁_pos.le

/-- Main-term asymptotic for $2 S_{2,AB}^{(m)}$:
`2 * sonoS2ABMain θ η δ N F m / sonoNormFactor (d + 1) θ δ N →
-(θ - 2 * δ) * sonoIntegralL m (θ - 2 * δ) η F`. -/
theorem tendsto_sonoS2ABMain_div
    {d : ℕ} (hd : 1 ≤ d) {θ η δ : ℝ}
    (hθ₁ : θ ≤ 1) (hδ₀ : 0 < δ) (hδ₁ : δ < θ / 2)
    (hη₀ : 0 < η) (hη₁ : η < min (1 / 4) (θ / 2 - δ))
    {F : (Fin (d + 1) → ℝ) → ℝ} (hF_smooth : ContDiff ℝ (⊤ : ℕ∞) F)
    (hF_supp : ∀ u, u ∉ simplexRk (d + 1) → F u = 0)
    (m : Fin (d + 1)) :
    Tendsto (fun N : ℕ ↦ 2 * sonoS2ABMain θ η δ N F m / sonoNormFactor (d + 1) θ δ N)
      atTop (𝓝 (-(θ - 2 * δ) * sonoIntegralL m (θ - 2 * δ) η F)) := by
  have hη_exp : η < θ / 2 - δ := lt_of_lt_of_le hη₁ (min_le_right _ _)
  have hexp : 0 < θ / 2 - δ := by linarith
  have hθ' : 0 < θ - 2 * δ := by linarith
  have hcont_ip := (continuous_fiber_inner_products m hθ' hF_smooth hF_supp).1
  let I_AB : ℝ → ℝ := fun ξ ↦
    ∫ uHat in unitCubeHat m, fiberA m F uHat * fiberB m (θ - 2 * δ) ξ F uHat
  let g_AB : ℝ → ℝ := fun ξ ↦
    -(θ - 2 * δ) * (((θ - 2 * δ) / 2 - ξ) / (1 - ξ)) * I_AB ξ
  have hg_cont : ContinuousOn g_AB (Set.Icc η (θ / 2 - δ)) :=
    (continuousOn_const.mul ((continuous_const.sub continuous_id).continuousOn.div
      (continuous_const.sub continuous_id).continuousOn
      fun ξ hξ ↦ by dsimp; linarith [hξ.2])).mul hcont_ip.continuousOn
  obtain ⟨M_I, hM_I⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc η (θ / 2 - δ)) hcont_ip.continuousOn
  set C_I : ℝ := max 1 M_I
  have hC_I_pos : 0 < C_I := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let B_AB : ℕ → ℕ → ℝ := fun N p₁ ↦
    sonoS2BilinP1 (wTrickModulus N * p₁) ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊ m
      (coprimePerturbY (wTrickModulus N) ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊ p₁
        (sonoY ((N : ℝ) ^ (θ / 2 - δ)) (wTrickModulus N) F))
      (shiftPrimeY (wTrickModulus N) ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊ p₁ m
        (sonoY ((N : ℝ) ^ (θ / 2 - δ)) (wTrickModulus N) F)) /
    (((wTrickModulus N).totient : ℝ) / (wTrickModulus N : ℝ) *
      Real.log ((N : ℝ) ^ (θ / 2 - δ))) ^ (d + 2)
  have ha_unif := eventually_unif_triple_prod hθ₁ hδ₀ hδ₁ hη₀ hη₁
    (K_c := (θ - 2 * δ) ^ 2 / 2) (a₂ := -1) (C_I := C_I)
    (by positivity) (by norm_num) hC_I_pos
    (a₁ := fun p₁ ↦ -((p₁ : ℝ) / ((p₁ - 1 : ℕ) : ℝ))) (B := B_AB)
    (c₂ := fun ξ ↦ (((θ - 2 * δ) - 2 * ξ) / (θ - 2 * δ)) * I_AB ξ) (g := g_AB)
    (fun δ₁ hδ₁_pos ↦ by
      filter_upwards [(tendsto_floor_rpow_atTop hη₀).eventually
        (eventually_ge_atTop (1 / δ₁ + 1))] with N hfl p₁ hp₁
      rcases p1_bounds_of_mem hp₁ with ⟨hp₁_pr, _, _, hp₁_fl⟩
      have hp₁2 := hp₁_pr.two_le
      have hp1_pos : (0 : ℝ) < ((p₁ - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p₁ - 1)
      have hcast : ((p₁ - 1 : ℕ) : ℝ) = (p₁ : ℝ) - 1 := by
        rw [Nat.cast_sub hp₁_pr.one_le, Nat.cast_one]
      have hsub : -((p₁ : ℝ) / ((p₁ - 1 : ℕ) : ℝ)) - (-1) = -(((p₁ - 1 : ℕ) : ℝ)⁻¹) := by
        rw [hcast]; field_simp [show (p₁ : ℝ) - 1 ≠ 0 by linarith [hcast]]; ring
      rw [hsub, abs_neg, abs_of_pos (inv_pos.mpr hp1_pos)]
      have hfl_le : (⌊(N : ℝ) ^ η⌋₊ : ℝ) ≤ ((p₁ - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : ⌊(N : ℝ) ^ η⌋₊ ≤ p₁ - 1)
      rw [inv_le_comm₀ hp1_pos hδ₁_pos]; simpa [one_div] using (by linarith : 1 / δ₁ ≤ _))
    (eventually_unif_B_S2_p1_AB hd hδ₁ hη₀ hη_exp hF_smooth hF_supp m)
    (fun ξ hξ ↦ by
      rw [abs_mul, abs_of_nonneg (div_nonneg (by linarith [hξ.2]) hθ'.le)]
      exact (mul_le_mul ((div_le_one hθ').mpr (by linarith [hξ.1]))
        ((Real.norm_eq_abs _ ▸ hM_I ξ hξ).trans (le_max_right _ _))
        (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
    (fun ξ hξ ↦ by
      have h1mξ : (1 : ℝ) - ξ ≠ 0 := by linarith [hξ.2]
      dsimp [g_AB]; field_simp [hθ'.ne', h1mξ])
  have hlim := tendsto_p1_weighted_sum hδ₁ hη₀ hη_exp hg_cont ha_unif
  have hint_eq : (∫ ξ in η..(θ / 2 - δ), g_AB ξ / ξ) =
      -(θ - 2 * δ) * sonoIntegralL m (θ - 2 * δ) η F := by
    rw [sonoIntegralL_def, show (θ - 2 * δ) / 2 = θ / 2 - δ by ring,
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun ξ _ ↦ by dsimp [g_AB, I_AB]; ring
  rw [hint_eq] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  rw [sonoS2ABMain_def, sonoNormFactor_def, Finset.mul_sum, Finset.sum_div]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hW_pos : (0 : ℝ) < (wTrickModulus N : ℝ) := Nat.cast_pos.mpr (wTrickModulus_pos N)
  have hφ_pos : (0 : ℝ) < ((wTrickModulus N).totient : ℝ) :=
    Nat.cast_pos.mpr (totient_wTrickModulus_pos N)
  refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
  dsimp [B_AB, sonoS2BilinP1]
  rw [Real.log_rpow hN_pos _, mul_pow, div_pow, mul_pow, mul_pow, pow_succ, pow_succ]
  field_simp [hθ'.ne', hexp.ne', hN_pos.ne', hlogN.ne', hW_pos.ne', hφ_pos.ne']
  ring

/-- Main-term asymptotic for $S_{2,B}^{(m)}$:
`sonoS2BMain θ η δ N F m / sonoNormFactor (d + 1) θ δ N → sonoIntegralM m (θ - 2 * δ) η F`. -/
theorem tendsto_sonoS2BMain_div
    {d : ℕ} (hd : 1 ≤ d) {θ η δ : ℝ}
    (hθ₁ : θ ≤ 1) (hδ₀ : 0 < δ) (hδ₁ : δ < θ / 2)
    (hη₀ : 0 < η) (hη₁ : η < min (1 / 4) (θ / 2 - δ))
    {F : (Fin (d + 1) → ℝ) → ℝ} (hF_smooth : ContDiff ℝ (⊤ : ℕ∞) F)
    (hF_supp : ∀ u, u ∉ simplexRk (d + 1) → F u = 0)
    (m : Fin (d + 1)) :
    Tendsto (fun N : ℕ ↦ sonoS2BMain θ η δ N F m / sonoNormFactor (d + 1) θ δ N)
      atTop (𝓝 (sonoIntegralM m (θ - 2 * δ) η F)) := by
  have hη_exp : η < θ / 2 - δ := lt_of_lt_of_le hη₁ (min_le_right _ _)
  have hexp : 0 < θ / 2 - δ := by linarith
  have hθ' : 0 < θ - 2 * δ := by linarith
  have hcont_ip := (continuous_fiber_inner_products m hθ' hF_smooth hF_supp).2
  let I_B : ℝ → ℝ := fun ξ ↦ ∫ uHat in unitCubeHat m, (fiberB m (θ - 2 * δ) ξ F uHat) ^ 2
  let g_B : ℝ → ℝ := fun ξ ↦ ((((θ - 2 * δ) / 2 - ξ) ^ 2) / (1 - ξ)) * I_B ξ
  have hg_cont : ContinuousOn g_B (Set.Icc η (θ / 2 - δ)) :=
    (((continuous_const.sub continuous_id).pow 2).continuousOn.div
      (continuous_const.sub continuous_id).continuousOn
      fun ξ hξ ↦ by dsimp; linarith [hξ.2]).mul hcont_ip.continuousOn
  obtain ⟨M_I, hM_I⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc η (θ / 2 - δ)) hcont_ip.continuousOn
  set C_I : ℝ := max 1 M_I
  have hC_I_pos : 0 < C_I := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let B_B : ℕ → ℕ → ℝ := fun N p₁ ↦
    sonoS2BilinP1 (wTrickModulus N * p₁) ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊ m
      (shiftPrimeY (wTrickModulus N) ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊ p₁ m
        (sonoY ((N : ℝ) ^ (θ / 2 - δ)) (wTrickModulus N) F))
      (shiftPrimeY (wTrickModulus N) ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊ p₁ m
        (sonoY ((N : ℝ) ^ (θ / 2 - δ)) (wTrickModulus N) F)) /
    (((wTrickModulus N).totient : ℝ) / (wTrickModulus N : ℝ) *
      Real.log ((N : ℝ) ^ (θ / 2 - δ))) ^ (d + 2)
  have ha_unif := eventually_unif_triple_prod hθ₁ hδ₀ hδ₁ hη₀ hη₁
    (K_c := (θ - 2 * δ) ^ 2 / 4) (a₂ := 1) (C_I := C_I)
    (by positivity) (by norm_num) hC_I_pos
    (a₁ := fun p₁ ↦ (-((p₁ : ℝ) / ((p₁ - 1 : ℕ) : ℝ))) ^ 2) (B := B_B)
    (c₂ := fun ξ ↦ ((((θ - 2 * δ) - 2 * ξ) / (θ - 2 * δ)) ^ 2) * I_B ξ) (g := g_B)
    (fun δ₁ hδ₁_pos ↦ by
      filter_upwards [(tendsto_floor_rpow_atTop hη₀).eventually
        (eventually_ge_atTop (max 3 (3 / δ₁) + 1))] with N hfl p₁ hp₁
      rcases p1_bounds_of_mem hp₁ with ⟨hp₁_pr, _, _, hp₁_fl⟩
      have hp₁2 := hp₁_pr.two_le
      have hp1_pos : (0 : ℝ) < ((p₁ - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p₁ - 1)
      have hcast : ((p₁ - 1 : ℕ) : ℝ) = (p₁ : ℝ) - 1 := by
        rw [Nat.cast_sub hp₁_pr.one_le, Nat.cast_one]
      have hfl_le : (⌊(N : ℝ) ^ η⌋₊ : ℝ) ≤ ((p₁ - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : ⌊(N : ℝ) ^ η⌋₊ ≤ p₁ - 1)
      have hge3 : (3 / δ₁ : ℝ) ≤ ((p₁ - 1 : ℕ) : ℝ) := by linarith [le_max_right (3 : ℝ) (3 / δ₁)]
      have hp1_ge3 : (3 : ℝ) ≤ ((p₁ - 1 : ℕ) : ℝ) := by linarith [le_max_left (3 : ℝ) (3 / δ₁)]
      have hsub : (-((p₁ : ℝ) / ((p₁ - 1 : ℕ) : ℝ))) ^ 2 - 1 =
          (2 * ((p₁ - 1 : ℕ) : ℝ) + 1) / ((p₁ - 1 : ℕ) : ℝ) ^ 2 := by
        rw [hcast]; field_simp [show (p₁ : ℝ) - 1 ≠ 0 by linarith [hcast]]; ring
      rw [hsub, abs_of_pos (by positivity)]
      calc (2 * ((p₁ - 1 : ℕ) : ℝ) + 1) / ((p₁ - 1 : ℕ) : ℝ) ^ 2
          ≤ (3 * ((p₁ - 1 : ℕ) : ℝ)) / ((p₁ - 1 : ℕ) : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
        _ = 3 / ((p₁ - 1 : ℕ) : ℝ) := by field_simp [hp1_pos.ne']
        _ ≤ δ₁ := by rw [div_le_iff₀ hp1_pos]; linarith [(div_le_iff₀ hδ₁_pos).mp hge3])
    (eventually_unif_B_S2_p1_B hd hδ₁ hη₀ hη_exp hF_smooth hF_supp m)
    (fun ξ hξ ↦ by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      have hrat_nn : 0 ≤ ((θ - 2 * δ) - 2 * ξ) / (θ - 2 * δ) :=
        div_nonneg (by linarith [hξ.2]) hθ'.le
      have hrat_le1 : ((θ - 2 * δ) - 2 * ξ) / (θ - 2 * δ) ≤ 1 :=
        (div_le_one hθ').mpr (by linarith [hξ.1])
      exact (mul_le_mul (by nlinarith) ((Real.norm_eq_abs _ ▸ hM_I ξ hξ).trans (le_max_right _ _))
        (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
    (fun ξ hξ ↦ by
      have h1mξ : (1 : ℝ) - ξ ≠ 0 := by linarith [hξ.2]
      dsimp [g_B]; field_simp [hθ'.ne', h1mξ]; ring)
  have hlim := tendsto_p1_weighted_sum hδ₁ hη₀ hη_exp hg_cont ha_unif
  have hint_eq : (∫ ξ in η..(θ / 2 - δ), g_B ξ / ξ) = sonoIntegralM m (θ - 2 * δ) η F := by
    rw [sonoIntegralM_def, show (θ - 2 * δ) / 2 = θ / 2 - δ by ring]
    exact intervalIntegral.integral_congr fun ξ _ ↦ by dsimp [g_B, I_B]; ring
  rw [hint_eq] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  rw [sonoS2BMain_def, sonoNormFactor_def, Finset.sum_div]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hW_pos : (0 : ℝ) < (wTrickModulus N : ℝ) := Nat.cast_pos.mpr (wTrickModulus_pos N)
  have hφ_pos : (0 : ℝ) < ((wTrickModulus N).totient : ℝ) :=
    Nat.cast_pos.mpr (totient_wTrickModulus_pos N)
  refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
  dsimp [B_B, sonoS2BilinP1]
  rw [Real.log_rpow hN_pos _, mul_pow, div_pow, mul_pow, mul_pow, pow_succ, pow_succ]
  field_simp [hθ'.ne', hexp.ne', hN_pos.ne', hlogN.ne', hW_pos.ne', hφ_pos.ne']
  ring

end

end PaperLib.SemiprimeSieve
