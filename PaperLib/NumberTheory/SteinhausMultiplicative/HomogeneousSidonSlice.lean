module

public import PaperLib.NumberTheory.SteinhausMultiplicative.Basic

import PaperLib.Analysis.CompactAbelianProjection.PolytorusSidon
import PaperLib.Analysis.CompactAbelianProjection.Weissler

/-!
# Block-Fourier Projection and Spliced Weissler–Sidon Slice Bound

This module establishes the coordinate-block coefficient slice estimate on analytic polytorus
trigonometric polynomials on $\mathbb{T}^R$: partitioning prime coordinates into blocks and fixing
multi-degrees with distinguished top-block degree $r \ge 1$ yields an $\ell_1$ bound combining
the homogeneous polytorus Sidon inequality on the top block with Weissler's hypercontractive
inequality on the remaining blocks.

## Main declarations

- `SteinhausMultiplicative.blockDeg`, `SteinhausMultiplicative.blockDeg_def`,
  `SteinhausMultiplicative.sum_blockDeg`
- `SteinhausMultiplicative.sum_norm_blockFilter_le`

## References

* Andreas Defant, Daniel Galicer, Martín Mansilla, Mieczysław Mastyło, Santiago Muro,
  *Projection constants for spaces of Dirichlet polynomials*, arXiv:2302.00231 (2023) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Circle MeasureTheory Set
open scoped Real

namespace SteinhausMultiplicative

/-- Total $\ell_1$ degree of an exponent vector `α : Fin R → ℤ` restricted to coordinates in
block `b : Fin B` under a partition `ℓ : Fin R → Fin B`. -/
def blockDeg {R B : ℕ} (ℓ : Fin R → Fin B) (α : Fin R → ℤ) (b : Fin B) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j ↦ ℓ j = b), (α j).natAbs

/-- Definitional expansion of `blockDeg`. -/
lemma blockDeg_def {R B : ℕ} (ℓ : Fin R → Fin B) (α : Fin R → ℤ) (b : Fin B) :
    blockDeg ℓ α b = ∑ j ∈ Finset.univ.filter (fun j ↦ ℓ j = b), (α j).natAbs := by
  unfold blockDeg; rfl

/-- Summing `blockDeg` over all blocks recovers the total $\ell_1$ degree. -/
lemma sum_blockDeg {R B : ℕ} (ℓ : Fin R → Fin B) (α : Fin R → ℤ) :
    ∑ b : Fin B, blockDeg ℓ α b = ∑ j : Fin R, (α j).natAbs := by
  simp only [blockDeg_def]
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _

private lemma integrable_of_continuous_piCircle {E : Type*} [NormedAddCommGroup E] {n : ℕ}
    {f : (Fin n → Circle) → E} (hf : Continuous f) :
    Integrable f (TauCeti.haarProb (Fin n → Circle)) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma continuous_prod_finset {X : Type*} [TopologicalSpace X] {ι : Type*}
    (s : Finset ι) {f : ι → X → ℂ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a t _ ih =>
    simp_rw [Finset.prod_cons]
    exact (hf a (Finset.mem_cons_self a t)).mul
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma continuous_pi_zpow {n : ℕ} (α : Fin n → ℤ) :
    Continuous (fun z : Fin n → Circle ↦ ∏ j : Fin n, (z j : ℂ) ^ (α j)) :=
  continuous_prod_finset _ fun j _ ↦
    (continuous_subtypeVal.comp (continuous_apply j)).zpow₀ _ fun z ↦
      Or.inl (Circle.coe_ne_zero (z j))

private lemma card_torusAnalyticL1Sphere_le_mul_pow (k n : ℕ) :
    ((torusAnalyticL1Sphere k n).card : ℝ) ≤ (2 * Real.exp 1) ^ k * (n : ℝ) ^ k := by
  by_cases hk0 : k = 0
  · subst hk0
    have h0 : torusAnalyticL1Sphere 0 n = {0} := by
      ext α; rw [mem_torusAnalyticL1Sphere_iff_natAbs, Finset.mem_singleton]
      refine ⟨fun ⟨_, hsum⟩ ↦ funext fun j ↦ Int.natAbs_eq_zero.mp
        (Finset.sum_eq_zero_iff.mp hsum j (Finset.mem_univ j)), fun h ↦ by subst h; simp⟩
    simp [h0]
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    by_cases hn0 : n = 0
    · subst hn0
      have hemp : torusAnalyticL1Sphere k 0 = ∅ := by
        ext α; simp only [mem_torusAnalyticL1Sphere_iff_natAbs, Finset.notMem_empty, iff_false]
        rintro ⟨_, hsum⟩; simp at hsum; omega
      simp [hemp, zero_pow hk0]
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      rw [card_torusAnalyticL1Sphere k hn1]
      have h1n : 1 + (n : ℝ) / (k : ℝ) ≤ 2 * (n : ℝ) := by
        have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
        have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
        linarith [div_le_self (Nat.cast_nonneg n) hk_ge1]
      calc (Nat.choose (n + k - 1) k : ℝ)
          ≤ Real.exp k * (1 + (n : ℝ) / (k : ℝ)) ^ k :=
            choose_torusAnalyticL1Sphere_le_exp_mul_pow hk1 hn1
        _ ≤ Real.exp k * (2 * (n : ℝ)) ^ k :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1n k) (Real.exp_pos _).le
        _ = (2 * Real.exp 1) ^ k * (n : ℝ) ^ k := by
            rw [show Real.exp (k : ℝ) = (Real.exp 1) ^ k by rw [← Real.exp_natCast_mul, mul_one],
              mul_pow, mul_pow]; ring

private lemma sum_norm_sphere_le_of_torus_bound {r N : ℕ} (hr : 1 ≤ r) (hN : 1 ≤ N)
    (D : (Fin N → ℤ) → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ w : Fin N → Circle,
      ‖∑ γ ∈ torusAnalyticL1Sphere r N, D γ * ∏ i : Fin N, (w i : ℂ) ^ (γ i)‖ ≤ M) :
    ∑ γ ∈ torusAnalyticL1Sphere r N, ‖D γ‖ ≤
      (32 * Real.exp 1) ^ r * √2 ^ (r - 1) * √(N : ℝ) ^ (r - 1) * M := by
  classical
  let χOf : (Fin N → ℤ) → PontryaginDual (Fin N → Circle) :=
    fun γ ↦ PaperLib.PontryaginDual.piChar fun i ↦ PontryaginDual.zpowHom (γ i)
  let c' : PontryaginDual (Fin N → Circle) → ℂ := Function.extend χOf D 0
  have hc' : ∀ γ, c' (χOf γ) = D γ := PontryaginDual.piChar_zpowHom_injective.extend_apply D 0
  set Γ_sph := PontryaginDual.torusSpectrum (torusAnalyticL1Sphere r N)
  set Γ_ball := PontryaginDual.torusSpectrum (torusAnalyticL1Ball r N)
  have hsub : Γ_sph ⊆ Γ_ball := by
    dsimp only [Γ_sph, Γ_ball]
    rw [PontryaginDual.torusSpectrum_def, PontryaginDual.torusSpectrum_def]
    exact Finset.map_subset_map.mpr (torusAnalyticL1Sphere_subset_torusAnalyticL1Ball r N)
  let q_fun : C(Fin N → Circle, ℂ) := ∑ χ ∈ Γ_sph, c' χ • PontryaginDual.toContinuousMap χ
  let q : PaperLib.PontryaginDual.trigPolySubmodule Γ_ball :=
    ⟨q_fun, PaperLib.PontryaginDual.trigPolySubmodule_mono hsub
      (PaperLib.PontryaginDual.sum_smul_toContinuousMap_mem_trigPolySubmodule Γ_sph c')⟩
  have hq_norm : ‖q‖ ≤ M := by
    change ‖q_fun‖ ≤ M
    refine ContinuousMap.norm_le _ hM |>.mpr fun w ↦ ?_
    have hqw : q_fun w =
        ∑ γ ∈ torusAnalyticL1Sphere r N, D γ * ∏ i : Fin N, (w i : ℂ) ^ (γ i) := by
      dsimp only [q_fun, Γ_sph]
      rw [PontryaginDual.torusSpectrum_def, Finset.sum_map]
      simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
        Function.Embedding.coeFn_mk, PontryaginDual.toContinuousMap_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [hc' γ, PaperLib.PontryaginDual.piChar_apply]; congr 1
      change Circle.coeHom (∏ i : Fin N, (PontryaginDual.zpowHom (γ i)) (w i)) = _
      rw [map_prod]
      exact Finset.prod_congr rfl fun i _ ↦ by
        rw [PontryaginDual.zpowHom_apply]; exact Circle.coe_zpow (w i) (γ i)
    rw [hqw]; exact hbd w
  have hl1 : ∑ γ ∈ torusAnalyticL1Sphere r N, ‖D γ‖ ≤
      ∑ χ ∈ Γ_ball, ‖PontryaginDual.fourierCoeff q_fun χ‖ := by
    have heq : ∑ γ ∈ torusAnalyticL1Sphere r N, ‖D γ‖ =
        ∑ χ ∈ Γ_sph, ‖PontryaginDual.fourierCoeff q_fun χ‖ := by
      conv_rhs => rw [show Γ_sph = _ from PontryaginDual.torusSpectrum_def _, Finset.sum_map]
      refine Finset.sum_congr rfl fun γ hγ ↦ ?_
      have hmem : χOf γ ∈ Γ_sph := by
        dsimp only [Γ_sph]; rw [PontryaginDual.mem_torusSpectrum_iff]; exact ⟨γ, hγ, rfl⟩
      change ‖D γ‖ = ‖PontryaginDual.fourierCoeff q_fun (χOf γ)‖
      dsimp only [q_fun]
      rw [PaperLib.PontryaginDual.fourierCoeff_sum_smul_toContinuousMap]
      simp only [hmem, ↓reduceIte, hc' γ]
    rw [heq]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _
  have hsid := (PontryaginDual.sum_norm_fourierCoeff_le_sidonConstant_mul_norm q).trans
    (mul_le_mul (PontryaginDual.sidonConstant_torusAnalyticL1Ball_le hr hN) hq_norm
      (norm_nonneg q) (by positivity))
  have hNr : ((N : ℝ) + (r : ℝ)) / (r : ℝ) ≤ 2 * (N : ℝ) := by
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
    have hr_ge1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    rw [add_div, div_self hr_pos.ne']; linarith [div_le_self (Nat.cast_nonneg N) hr_ge1]
  have hexp_eq : ((r : ℝ) - 1) / 2 = (1 / 2 : ℝ) * ((r - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hr, Nat.cast_one]; ring
  have hrpow_le : ((((N : ℝ) + (r : ℝ)) / (r : ℝ)) ^ (((r : ℝ) - 1) / 2)) ≤
      √2 ^ (r - 1) * √(N : ℝ) ^ (r - 1) := by
    calc ((((N : ℝ) + (r : ℝ)) / (r : ℝ)) ^ (((r : ℝ) - 1) / 2))
        ≤ (2 * (N : ℝ)) ^ (((r : ℝ) - 1) / 2) :=
          Real.rpow_le_rpow (by positivity) hNr (by rw [hexp_eq]; positivity)
      _ = ((2 * (N : ℝ)) ^ (1 / 2 : ℝ)) ^ (r - 1) := by
          rw [hexp_eq, Real.rpow_mul (by positivity), Real.rpow_natCast]
      _ = √2 ^ (r - 1) * √(N : ℝ) ^ (r - 1) := by
          rw [← Real.sqrt_eq_rpow, Real.sqrt_mul zero_le_two, mul_pow]
  calc ∑ γ ∈ torusAnalyticL1Sphere r N, ‖D γ‖
      ≤ (32 * Real.exp 1) ^ r * ((((N : ℝ) + (r : ℝ)) / (r : ℝ)) ^ (((r : ℝ) - 1) / 2)) * M :=
        hl1.trans hsid
    _ ≤ (32 * Real.exp 1) ^ r * (√2 ^ (r - 1) * √(N : ℝ) ^ (r - 1)) * M :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow_le (by positivity)) hM
    _ = (32 * Real.exp 1) ^ r * √2 ^ (r - 1) * √(N : ℝ) ^ (r - 1) * M := by ring

private lemma prod_zpow_const {ι : Type*} (s : Finset ι) (u : ℂ) (hu : u ≠ 0) (f : ι → ℤ) :
    (∏ i ∈ s, u ^ f i) = u ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t _ ih => rw [Finset.prod_cons, Finset.sum_cons, zpow_add₀ hu, ih]

private lemma norm_sum_blockFilter_le {R B : ℕ} (ℓ : Fin R → Fin B) (e : Fin B → ℕ)
    (S : Finset (Fin R → ℤ)) (hS : ∀ α ∈ S, ∀ j : Fin R, 0 ≤ α j)
    (c : (Fin R → ℤ) → ℂ) {M : ℝ}
    (hbd : ∀ z : Fin R → Circle,
      ‖∑ α ∈ S, c α * ∏ j : Fin R, (z j : ℂ) ^ (α j)‖ ≤ M)
    (z : Fin R → Circle) :
    ‖∑ α ∈ S.filter (fun α ↦ blockDeg ℓ α = e), c α * ∏ j : Fin R, (z j : ℂ) ^ (α j)‖ ≤ M := by
  let F (θ : Fin B → Circle) : ℂ :=
    (∏ b : Fin B, (θ b : ℂ) ^ (-(e b : ℤ))) *
      ∑ α ∈ S, c α * ∏ j : Fin R, ((θ (ℓ j) * z j : Circle) : ℂ) ^ (α j)
  have hF_expand : ∀ θ : Fin B → Circle, F θ =
      ∑ α ∈ S, (c α * ∏ j : Fin R, (z j : ℂ) ^ (α j)) *
        ∏ b : Fin B, (θ b : ℂ) ^ ((blockDeg ℓ α b : ℤ) - (e b : ℤ)) := fun θ ↦ by
    change (∏ b : Fin B, (θ b : ℂ) ^ (-(e b : ℤ))) *
      ∑ α ∈ S, c α * ∏ j : Fin R, ((θ (ℓ j) * z j : Circle) : ℂ) ^ (α j) = _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    have hsplit : (∏ j : Fin R, ((θ (ℓ j) * z j : Circle) : ℂ) ^ (α j)) =
        (∏ j : Fin R, (θ (ℓ j) : ℂ) ^ (α j)) * ∏ j : Fin R, (z j : ℂ) ^ (α j) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ by rw [Circle.coe_mul, mul_zpow]
    have hfib : (∏ j : Fin R, (θ (ℓ j) : ℂ) ^ (α j)) =
        ∏ b : Fin B, (θ b : ℂ) ^ (blockDeg ℓ α b : ℤ) := by
      rw [← Finset.prod_fiberwise_of_maps_to (g := ℓ) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.prod_congr rfl fun b _ ↦ ?_
      have heq_prod : (∏ j ∈ Finset.univ.filter (fun j ↦ ℓ j = b), (θ (ℓ j) : ℂ) ^ (α j)) =
          ∏ j ∈ Finset.univ.filter (fun j ↦ ℓ j = b), (θ b : ℂ) ^ (α j) :=
        Finset.prod_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
      rw [heq_prod, prod_zpow_const _ _ (Circle.coe_ne_zero (θ b))]
      congr 1; dsimp only [blockDeg]; rw [Nat.cast_sum]
      exact Finset.sum_congr rfl fun j _ ↦ (Int.natAbs_of_nonneg (hS α hα j)).symm
    have hcomb : (∏ b : Fin B, (θ b : ℂ) ^ (-(e b : ℤ))) *
        (∏ b : Fin B, (θ b : ℂ) ^ (blockDeg ℓ α b : ℤ)) =
        ∏ b : Fin B, (θ b : ℂ) ^ ((blockDeg ℓ α b : ℤ) - (e b : ℤ)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun b _ ↦ ?_
      rw [← zpow_add₀ (Circle.coe_ne_zero (θ b))]; congr 1; omega
    rw [hsplit, hfib]
    calc (∏ b : Fin B, (θ b : ℂ) ^ (-(e b : ℤ))) *
          (c α * ((∏ b : Fin B, (θ b : ℂ) ^ (blockDeg ℓ α b : ℤ)) *
            ∏ j : Fin R, (z j : ℂ) ^ (α j)))
        = (c α * ∏ j : Fin R, (z j : ℂ) ^ (α j)) *
            ((∏ b : Fin B, (θ b : ℂ) ^ (-(e b : ℤ))) *
              ∏ b : Fin B, (θ b : ℂ) ^ (blockDeg ℓ α b : ℤ)) := by ring
      _ = _ := by rw [hcomb]
  have hint_term : ∀ α ∈ S, Integrable
      (fun θ : Fin B → Circle ↦ (c α * ∏ j : Fin R, (z j : ℂ) ^ (α j)) *
        ∏ b : Fin B, (θ b : ℂ) ^ ((blockDeg ℓ α b : ℤ) - (e b : ℤ)))
      (TauCeti.haarProb (Fin B → Circle)) := fun α _ ↦
    integrable_of_continuous_piCircle (continuous_const.mul (continuous_pi_zpow _))
  have hint_eq : ∫ θ : Fin B → Circle, F θ ∂TauCeti.haarProb (Fin B → Circle) =
      ∑ α ∈ S.filter (fun α ↦ blockDeg ℓ α = e), c α * ∏ j : Fin R, (z j : ℂ) ^ (α j) := by
    simp_rw [hF_expand]
    rw [integral_finsetSum S hint_term, Finset.sum_filter]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [integral_const_mul, Circle.integral_pi_zpow_haarProb]
    have hiff : (fun b : Fin B ↦ (blockDeg ℓ α b : ℤ) - (e b : ℤ)) = 0 ↔ blockDeg ℓ α = e := by
      simp only [funext_iff, Pi.zero_apply, sub_eq_zero, Nat.cast_inj]
    split_ifs with h1 h2 h2
    · exact mul_one _
    · exact absurd (hiff.mp h1) h2
    · exact absurd (hiff.mpr h2) h1
    · exact mul_zero _
  have hF_norm : ∀ θ : Fin B → Circle, ‖F θ‖ ≤ M := fun θ ↦ by
    change ‖(∏ b : Fin B, (θ b : ℂ) ^ (-(e b : ℤ))) *
      ∑ α ∈ S, c α * ∏ j : Fin R, ((θ (ℓ j) * z j : Circle) : ℂ) ^ (α j)‖ ≤ M
    rw [norm_mul, norm_prod]
    have h1 : (∏ b : Fin B, ‖(θ b : ℂ) ^ (-(e b : ℤ))‖) = 1 :=
      Finset.prod_eq_one fun b _ ↦ by rw [norm_zpow, Circle.norm_coe, one_zpow]
    rw [h1, one_mul]; exact hbd (fun j ↦ θ (ℓ j) * z j)
  have hF_int : Integrable F (TauCeti.haarProb (Fin B → Circle)) := by
    rw [show F = _ from funext hF_expand]; exact integrable_finsetSum S hint_term
  rw [← hint_eq]
  exact (norm_integral_le_integral_norm F).trans
    ((integral_mono hF_int.norm (integrable_const M) hF_norm).trans_eq (by simp))

private lemma sqrt_pow_nonneg {x : ℝ} (hx : 0 ≤ x) : ∀ k : ℕ, √(x ^ k) = √x ^ k
  | 0 => by simp
  | k + 1 => by rw [pow_succ, Real.sqrt_mul (pow_nonneg hx k), sqrt_pow_nonneg hx k, pow_succ]

private lemma sqrt_prod_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    √(∏ i ∈ s, f i) = ∏ i ∈ s, √(f i) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t _ ih =>
    rw [Finset.prod_cons, Finset.prod_cons,
      Real.sqrt_mul (hf a (Finset.mem_cons_self a t)),
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)]

private lemma card_lowSphere_le {R B : ℕ} (ℓ : Fin R → Fin (B + 1)) (e : Fin (B + 1) → ℕ) :
    let m_low := ∑ b : Fin B, e (Fin.castSucc b)
    let H := Finset.univ.filter (fun j : Fin R ↦ ℓ j = Fin.last B)
    let F_card := fun b : Fin B ↦ (Finset.univ.filter (fun j : Fin R ↦ ℓ j = Fin.castSucc b)).card
    let L_set := (torusAnalyticL1Sphere m_low R).filter fun β ↦
      (∀ b : Fin B, blockDeg ℓ β (Fin.castSucc b) = e (Fin.castSucc b)) ∧ ∀ j ∈ H, β j = 0
    (L_set.card : ℝ) ≤ (2 * Real.exp 1) ^ m_low *
      ∏ b : Fin B, (F_card b : ℝ) ^ e (Fin.castSucc b) := by
  intro m_low H F_card L_set
  let F_set (b : Fin B) := Finset.univ.filter (fun j : Fin R ↦ ℓ j = Fin.castSucc b)
  obtain ⟨τF⟩ : Nonempty (∀ b : Fin B, F_set b ≃ Fin (F_card b)) :=
    ⟨fun b ↦ (F_set b).equivFin⟩
  let splitLow (β : Fin R → ℤ) : ∀ b : Fin B, Fin (F_card b) → ℤ :=
    fun b i ↦ β ((τF b).symm i).val
  set T_pi := Fintype.piFinset fun b : Fin B ↦
    torusAnalyticL1Sphere (e (Fin.castSucc b)) (F_card b)
  have hmaps : Set.MapsTo splitLow L_set T_pi := by
    intro β hβ
    simp only [Finset.mem_coe] at hβ ⊢
    obtain ⟨hβ_sph, hβ_deg, _⟩ := Finset.mem_filter.mp hβ
    have hβ_nn := (mem_torusAnalyticL1Sphere_iff_natAbs.mp hβ_sph).1
    rw [Fintype.mem_piFinset]; intro b; rw [mem_torusAnalyticL1Sphere_iff_natAbs]
    refine ⟨fun _ ↦ hβ_nn _, ?_⟩
    rw [← hβ_deg b]
    change (∑ i : Fin (F_card b), (β ((τF b).symm i).val).natAbs) = ∑ j ∈ F_set b, (β j).natAbs
    rw [← Finset.sum_attach (F_set b)]
    exact Equiv.sum_comp (τF b).symm fun x : F_set b ↦ (β x.val).natAbs
  have hinj_low : Set.InjOn splitLow L_set := by
    intro β₁ hβ₁ β₂ hβ₂ heq
    have h1H := (Finset.mem_filter.mp hβ₁).2.2
    have h2H := (Finset.mem_filter.mp hβ₂).2.2
    ext j
    exact Fin.lastCases (motive := fun x ↦ ℓ j = x → β₁ j = β₂ j)
      (fun hlast ↦ by
        have hjH : j ∈ H := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlast⟩
        rw [h1H j hjH, h2H j hjH])
      (fun b hb ↦ by
        have hjF : j ∈ F_set b := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hb⟩
        have hi := congrFun (congrFun heq b) (τF b ⟨j, hjF⟩)
        dsimp only [splitLow] at hi; rwa [Equiv.symm_apply_apply] at hi) (ℓ j) rfl
  have hcard_nat : L_set.card ≤ T_pi.card :=
    Finset.card_le_card_of_injOn splitLow hmaps hinj_low
  rw [Fintype.card_piFinset] at hcard_nat
  calc (L_set.card : ℝ)
      ≤ ∏ b : Fin B, ((torusAnalyticL1Sphere (e (Fin.castSucc b)) (F_card b)).card : ℝ) := by
        exact_mod_cast hcard_nat
    _ ≤ ∏ b : Fin B, ((2 * Real.exp 1) ^ e (Fin.castSucc b) *
          (F_card b : ℝ) ^ e (Fin.castSucc b)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _)
          fun _ _ ↦ card_torusAnalyticL1Sphere_le_mul_pow _ _
    _ = (2 * Real.exp 1) ^ m_low * ∏ b : Fin B, (F_card b : ℝ) ^ e (Fin.castSucc b) := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

/-- Block-filtered $\ell_1$ coefficient bound for analytic polytorus polynomials on $\mathbb{T}^R$:
fixing block degrees `e : Fin (B + 1) → ℕ` with top-block degree `r = e (Fin.last B) ≥ 1`
bounds the coefficient sum on the block fiber by `(64 * e) ^ (m_low + r) * √|H| ^ (r - 1) *
(∏ b, √|F_b| ^ e_b) * M`. -/
lemma sum_norm_blockFilter_le {R B : ℕ} (ℓ : Fin R → Fin (B + 1))
    (e : Fin (B + 1) → ℕ) (hr : 1 ≤ e (Fin.last B))
    (S : Finset (Fin R → ℤ)) (hS : ∀ α ∈ S, ∀ j : Fin R, 0 ≤ α j)
    (c : (Fin R → ℤ) → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ z : Fin R → Circle,
      ‖∑ α ∈ S, c α * ∏ j : Fin R, (z j : ℂ) ^ (α j)‖ ≤ M) :
    let m_low := ∑ b : Fin B, e (Fin.castSucc b)
    let r := e (Fin.last B)
    let H := Finset.univ.filter (fun j : Fin R ↦ ℓ j = Fin.last B)
    let F_card := fun b : Fin B ↦ (Finset.univ.filter (fun j : Fin R ↦ ℓ j = Fin.castSucc b)).card
    ∑ α ∈ S.filter (fun α ↦ blockDeg ℓ α = e), ‖c α‖ ≤
      (64 * Real.exp 1) ^ (m_low + r) * √(H.card : ℝ) ^ (r - 1) *
        (∏ b : Fin B, √(F_card b : ℝ) ^ e (Fin.castSucc b)) * M := by
  intro m_low r H F_card
  set S' := S.filter (fun α ↦ blockDeg ℓ α = e)
  have hprodF_nn : 0 ≤ ∏ b : Fin B, √(F_card b : ℝ) ^ e (Fin.castSucc b) :=
    Finset.prod_nonneg fun _ _ ↦ pow_nonneg (Real.sqrt_nonneg _) _
  by_cases hH0 : H.card = 0
  · have hemp : S' = ∅ := by
      rw [Finset.card_eq_zero] at hH0
      ext α; simp only [S', Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨_, hdeg⟩
      have hr_eq : blockDeg ℓ α (Fin.last B) = r := congrFun hdeg (Fin.last B)
      change (∑ j ∈ H, (α j).natAbs) = r at hr_eq
      rw [hH0, Finset.sum_empty] at hr_eq; omega
    rw [hemp, Finset.sum_empty]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity)) hprodF_nn) hM
  · have hNH : 1 ≤ H.card := Nat.pos_of_ne_zero hH0
    set N_H := H.card
    obtain ⟨τ⟩ : Nonempty (H ≃ Fin N_H) := ⟨H.equivFin⟩
    set L_set : Finset (Fin R → ℤ) :=
      (torusAnalyticL1Sphere m_low R).filter fun β ↦
        (∀ b : Fin B, blockDeg ℓ β (Fin.castSucc b) = e (Fin.castSucc b)) ∧ ∀ j ∈ H, β j = 0
    let combine (β : Fin R → ℤ) (γ : Fin N_H → ℤ) : Fin R → ℤ :=
      fun j ↦ if h : j ∈ H then γ (τ ⟨j, h⟩) else β j
    let c₀ (α : Fin R → ℤ) : ℂ := if α ∈ S' then c α else 0
    have hcomb_inj : ∀ {β₁ β₂ : Fin R → ℤ} {γ₁ γ₂ : Fin N_H → ℤ},
        β₁ ∈ L_set → β₂ ∈ L_set → combine β₁ γ₁ = combine β₂ γ₂ → β₁ = β₂ ∧ γ₁ = γ₂ := by
      intro β₁ β₂ γ₁ γ₂ hβ₁ hβ₂ heq
      refine ⟨funext fun j ↦ ?_, funext fun i ↦ ?_⟩
      · by_cases hj : j ∈ H
        · rw [(Finset.mem_filter.mp hβ₁).2.2 j hj, (Finset.mem_filter.mp hβ₂).2.2 j hj]
        · have h := congrFun heq j; simp only [combine, hj, ↓reduceDIte] at h; exact h
      · obtain ⟨⟨j, hj⟩, rfl⟩ := τ.surjective i
        have h := congrFun heq j; simp only [combine, hj, ↓reduceDIte] at h; exact h
    have hdecomp : ∀ α ∈ S', ∃ β ∈ L_set, ∃ γ ∈ torusAnalyticL1Sphere r N_H,
        combine β γ = α := by
      intro α hα
      obtain ⟨hαS, hdeg⟩ := Finset.mem_filter.mp hα
      let β : Fin R → ℤ := fun j ↦ if j ∈ H then 0 else α j
      let γ : Fin N_H → ℤ := fun i ↦ α (τ.symm i).val
      have hβ_deg : ∀ b : Fin B, blockDeg ℓ β (Fin.castSucc b) = e (Fin.castSucc b) := fun b ↦ by
        rw [← congrFun hdeg (Fin.castSucc b)]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjH : j ∉ H := by
          simp only [H, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [(Finset.mem_filter.mp hj).2]; exact Fin.castSucc_ne_last b
        simp only [β, hjH, ↓reduceIte]
      have hβ_sum : ∑ j : Fin R, (β j).natAbs = m_low := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := ℓ) (t := Finset.univ)
          (fun _ _ ↦ Finset.mem_univ _), Fin.sum_univ_castSucc]
        have hlast : blockDeg ℓ β (Fin.last B) = 0 := Finset.sum_eq_zero fun j hj ↦ by
          have hjH : j ∈ H := Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2⟩
          simp only [β, hjH, ↓reduceIte, Int.natAbs_zero]
        change (∑ b : Fin B, blockDeg ℓ β (Fin.castSucc b)) + blockDeg ℓ β (Fin.last B) = m_low
        rw [hlast, add_zero]; exact Finset.sum_congr rfl fun b _ ↦ hβ_deg b
      have hβ_mem : β ∈ L_set := by
        rw [Finset.mem_filter, mem_torusAnalyticL1Sphere_iff_natAbs]
        refine ⟨⟨fun j ↦ by dsimp [β]; split_ifs <;> [exact le_rfl; exact hS α hαS j],
          hβ_sum⟩, hβ_deg, fun j hj ↦ by simp only [β, hj, ↓reduceIte]⟩
      have hγ_mem : γ ∈ torusAnalyticL1Sphere r N_H := by
        rw [mem_torusAnalyticL1Sphere_iff_natAbs]
        refine ⟨fun _ ↦ hS α hαS _, ?_⟩
        dsimp only [r]
        rw [← congrFun hdeg (Fin.last B)]
        change (∑ i : Fin N_H, (α (τ.symm i).val).natAbs) = ∑ j ∈ H, (α j).natAbs
        rw [← Finset.sum_attach H]; exact Equiv.sum_comp τ.symm fun x : H ↦ (α x.val).natAbs
      refine ⟨β, hβ_mem, γ, hγ_mem, funext fun j ↦ ?_⟩
      by_cases hj : j ∈ H
      · simp only [combine, γ, hj, ↓reduceDIte, Equiv.symm_apply_apply]
      · simp only [combine, β, hj, ↓reduceDIte, ↓reduceIte]
    let splice (z : Fin R → Circle) (w : Fin N_H → Circle) : Fin R → Circle :=
      fun j ↦ if h : j ∈ H then w (τ ⟨j, h⟩) else z j
    have hprod_splice : ∀ β ∈ L_set, ∀ γ ∈ torusAnalyticL1Sphere r N_H,
        ∀ (z : Fin R → Circle) (w : Fin N_H → Circle),
          (∏ j : Fin R, (splice z w j : ℂ) ^ (combine β γ j)) =
            (∏ j : Fin R, (z j : ℂ) ^ (β j)) * ∏ i : Fin N_H, (w i : ℂ) ^ (γ i) := by
      intro β hβ γ _ z w
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ H)
        (fun j ↦ (splice z w j : ℂ) ^ (combine β γ j)), mul_comm]
      congr 1
      · rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ H)
          (fun j ↦ (z j : ℂ) ^ (β j))]
        have h1 : (∏ j ∈ Finset.univ.filter (· ∈ H), (z j : ℂ) ^ (β j)) = 1 :=
          Finset.prod_eq_one fun j hj ↦ by
            rw [(Finset.mem_filter.mp hβ).2.2 j (Finset.mem_filter.mp hj).2, zpow_zero]
        rw [h1, one_mul]
        exact Finset.prod_congr rfl fun j hj ↦ by
          simp only [splice, combine, (Finset.mem_filter.mp hj).2, ↓reduceDIte]
      · rw [show Finset.univ.filter (· ∈ H) = H by ext j; simp, ← Finset.prod_attach H]
        symm; rw [← Equiv.prod_comp τ (fun i : Fin N_H ↦ (w i : ℂ) ^ (γ i))]
        exact Finset.prod_congr rfl fun x _ ↦ by simp only [splice, combine, x.property,
            ↓reduceDIte]
    have hsum_eq_prod : ∀ (E : Type) [AddCommMonoid E] (g : (Fin R → ℤ) → E),
        ∑ α ∈ S', g α = ∑ γ ∈ torusAnalyticL1Sphere r N_H, ∑ β ∈ L_set,
          (if combine β γ ∈ S' then g (combine β γ) else 0) := by
      intro E _ g
      rw [Finset.sum_comm, ← Finset.sum_product', ← Finset.sum_filter]; symm
      refine Finset.sum_bij (fun p _ ↦ combine p.1 p.2) (fun _ hp ↦ (Finset.mem_filter.mp hp).2)
        (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun α hα ↦ ?_) (fun _ _ ↦ rfl)
      · obtain ⟨h1, h2⟩ := hcomb_inj (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).1
          (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).1 heq
        exact Prod.ext h1 h2
      · obtain ⟨β, hβ, γ, hγ, hcomb⟩ := hdecomp α hα
        exact ⟨(β, γ), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hβ, hγ⟩, hcomb ▸ hα⟩, hcomb⟩
    let D (z : Fin R → Circle) (γ : Fin N_H → ℤ) : ℂ :=
      ∑ β ∈ L_set, c₀ (combine β γ) * ∏ j : Fin R, (z j : ℂ) ^ (β j)
    have hslice_bd : ∀ z : Fin R → Circle, ∑ γ ∈ torusAnalyticL1Sphere r N_H, ‖D z γ‖ ≤
        (32 * Real.exp 1) ^ r * √2 ^ (r - 1) * √(N_H : ℝ) ^ (r - 1) * M := fun z ↦ by
      refine sum_norm_sphere_le_of_torus_bound hr hNH (D z) hM fun w ↦ ?_
      have heval : (∑ γ ∈ torusAnalyticL1Sphere r N_H, D z γ * ∏ i : Fin N_H, (w i : ℂ) ^ (γ i)) =
          ∑ α ∈ S', c α * ∏ j : Fin R, (splice z w j : ℂ) ^ (α j) := by
        have hg := hsum_eq_prod ℂ (fun α ↦ c α * ∏ j : Fin R, (splice z w j : ℂ) ^ (α j))
        rw [hg]
        refine Finset.sum_congr rfl fun γ hγ ↦ ?_
        dsimp only [D, c₀]; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun β hβ ↦ ?_
        split_ifs with hmem
        · rw [mul_assoc, ← hprod_splice β hβ γ hγ z w]
        · simp
      rw [heval]; exact norm_sum_blockFilter_le ℓ e S hS c hbd (splice z w)
    have hint_D : ∀ γ, Integrable (fun z : Fin R → Circle ↦ ‖D z γ‖)
        (TauCeti.haarProb (Fin R → Circle)) := fun γ ↦
      integrable_of_continuous_piCircle <| Continuous.norm <|
        continuous_finsetSum _ fun β _ ↦ continuous_const.mul (continuous_pi_zpow β)
    have hint_sum : ∑ γ ∈ torusAnalyticL1Sphere r N_H,
        ∫ z : Fin R → Circle, ‖D z γ‖ ∂TauCeti.haarProb (Fin R → Circle) ≤
          (32 * Real.exp 1) ^ r * √2 ^ (r - 1) * √(N_H : ℝ) ^ (r - 1) * M := by
      rw [← integral_finsetSum _ fun γ _ ↦ hint_D γ]
      exact (integral_mono (integrable_finsetSum _ fun γ _ ↦ hint_D γ)
        (integrable_const _) hslice_bd).trans_eq (by simp)
    have hweissler_γ : ∀ γ ∈ torusAnalyticL1Sphere r N_H,
        ∑ β ∈ L_set, ‖c₀ (combine β γ)‖ ≤ √(L_set.card : ℝ) * √2 ^ m_low *
          ∫ z : Fin R → Circle, ‖D z γ‖ ∂TauCeti.haarProb (Fin R → Circle) := by
      intro γ _
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq L_set (fun _ ↦ (1 : ℝ))
        (fun β ↦ ‖c₀ (combine β γ)‖)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
      have hcs_sqrt : ∑ β ∈ L_set, ‖c₀ (combine β γ)‖ ≤
          √(L_set.card : ℝ) * √(∑ β ∈ L_set, ‖c₀ (combine β γ)‖ ^ 2) := by
        have h1 := Real.sqrt_le_sqrt hcs
        rwa [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
          Real.sqrt_mul (Nat.cast_nonneg _)] at h1
      have hsum_two : ∑ β ∈ L_set, ‖c₀ (combine β γ)‖ ^ 2 = (2 : ℝ) ^ m_low *
          ∑ β ∈ L_set, (2 : ℝ)⁻¹ ^ (∑ j : Fin R, (β j).natAbs) * ‖c₀ (combine β γ)‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun β hβ ↦ ?_
        rw [(mem_torusAnalyticL1Sphere_iff_natAbs.mp (Finset.mem_filter.mp hβ).1).2,
          ← mul_assoc, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, one_mul]
      have hw := Circle.weissler_pi L_set
        (fun β hβ ↦ (mem_torusAnalyticL1Sphere_iff_natAbs.mp (Finset.mem_filter.mp hβ).1).1)
        (fun β ↦ c₀ (combine β γ))
      calc ∑ β ∈ L_set, ‖c₀ (combine β γ)‖
          ≤ √(L_set.card : ℝ) * √(∑ β ∈ L_set, ‖c₀ (combine β γ)‖ ^ 2) := hcs_sqrt
        _ = √(L_set.card : ℝ) * (√2 ^ m_low *
              √(∑ β ∈ L_set, (2 : ℝ)⁻¹ ^ (∑ j : Fin R, (β j).natAbs) *
                ‖c₀ (combine β γ)‖ ^ 2)) := by
            rw [hsum_two, Real.sqrt_mul (by positivity), sqrt_pow_nonneg zero_le_two]
        _ ≤ √(L_set.card : ℝ) * √2 ^ m_low *
              ∫ z : Fin R → Circle, ‖D z γ‖ ∂TauCeti.haarProb (Fin R → Circle) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hw (by positivity)) (by positivity)
    have hsqrt_L : √(L_set.card : ℝ) * √2 ^ m_low ≤
        (64 * Real.exp 1) ^ m_low * ∏ b : Fin B, √(F_card b : ℝ) ^ e (Fin.castSucc b) := by
      have h1 := Real.sqrt_le_sqrt (card_lowSphere_le ℓ e)
      rw [Real.sqrt_mul (by positivity), sqrt_pow_nonneg (by positivity),
        sqrt_prod_nonneg Finset.univ _ fun _ _ ↦ pow_nonneg (Nat.cast_nonneg _) _] at h1
      have hprod_eq : (∏ b : Fin B, √((F_card b : ℝ) ^ e (Fin.castSucc b))) =
          ∏ b : Fin B, √(F_card b : ℝ) ^ e (Fin.castSucc b) :=
        Finset.prod_congr rfl fun b _ ↦ sqrt_pow_nonneg (Nat.cast_nonneg _) _
      rw [hprod_eq] at h1
      have hbase_le : √(2 * Real.exp 1) * √2 ≤ 64 * Real.exp 1 := by
        rw [Real.sqrt_mul zero_le_two, mul_right_comm, Real.mul_self_sqrt zero_le_two]
        have hsq_le : √(Real.exp 1) ≤ Real.exp 1 := by
          have := Real.sqrt_le_sqrt
            (mul_le_mul_of_nonneg_right (Real.one_le_exp zero_le_one) (Real.exp_pos 1).le)
          rwa [one_mul, Real.sqrt_mul_self (Real.exp_pos 1).le] at this
        linarith [(Real.exp_pos 1).le]
      calc √(L_set.card : ℝ) * √2 ^ m_low
          ≤ (√(2 * Real.exp 1) ^ m_low *
              ∏ b : Fin B, √(F_card b : ℝ) ^ e (Fin.castSucc b)) * √2 ^ m_low :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (√(2 * Real.exp 1) * √2) ^ m_low *
              ∏ b : Fin B, √(F_card b : ℝ) ^ e (Fin.castSucc b) := by rw [mul_pow]; ring
        _ ≤ (64 * Real.exp 1) ^ m_low *
              ∏ b : Fin B, √(F_card b : ℝ) ^ e (Fin.castSucc b) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbase_le _) hprodF_nn
    have hconst_r : (32 * Real.exp 1) ^ r * √2 ^ (r - 1) ≤ (64 * Real.exp 1) ^ r := by
      have hsqrt2_le : √2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
      have hpow2 : √2 ^ (r - 1) ≤ (2 : ℝ) ^ r :=
        (pow_le_pow_left₀ (by positivity) hsqrt2_le _).trans
          (pow_le_pow_right₀ one_le_two (Nat.sub_le r 1))
      calc (32 * Real.exp 1) ^ r * √2 ^ (r - 1)
          ≤ (32 * Real.exp 1) ^ r * (2 : ℝ) ^ r :=
            mul_le_mul_of_nonneg_left hpow2 (by positivity)
        _ = (64 * Real.exp 1) ^ r := by rw [← mul_pow]; ring
    have hlhs_eq : ∑ α ∈ S', ‖c α‖ =
        ∑ γ ∈ torusAnalyticL1Sphere r N_H, ∑ β ∈ L_set, ‖c₀ (combine β γ)‖ := by
      have hg := hsum_eq_prod ℝ (fun α ↦ ‖c α‖)
      rw [hg]
      refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
      dsimp only [c₀]; split_ifs <;> simp
    rw [hlhs_eq]
    calc ∑ γ ∈ torusAnalyticL1Sphere r N_H, ∑ β ∈ L_set, ‖c₀ (combine β γ)‖
        ≤ (√(L_set.card : ℝ) * √2 ^ m_low) *
            ∑ γ ∈ torusAnalyticL1Sphere r N_H,
              ∫ z : Fin R → Circle, ‖D z γ‖ ∂TauCeti.haarProb (Fin R → Circle) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hweissler_γ
      _ ≤ ((64 * Real.exp 1) ^ m_low * ∏ b : Fin B, √(F_card b : ℝ) ^ e (Fin.castSucc b)) *
            ((32 * Real.exp 1) ^ r * √2 ^ (r - 1) * √(N_H : ℝ) ^ (r - 1) * M) :=
          mul_le_mul hsqrt_L hint_sum
            (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
            (mul_nonneg (by positivity) hprodF_nn)
      _ = ((64 * Real.exp 1) ^ m_low * ((32 * Real.exp 1) ^ r * √2 ^ (r - 1))) *
            √(N_H : ℝ) ^ (r - 1) *
            (∏ b : Fin B, √(F_card b : ℝ) ^ e (Fin.castSucc b)) * M := by ring
      _ ≤ (64 * Real.exp 1) ^ (m_low + r) * √(N_H : ℝ) ^ (r - 1) *
            (∏ b : Fin B, √(F_card b : ℝ) ^ e (Fin.castSucc b)) * M := by
          rw [pow_add]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hconst_r (pow_nonneg (by positivity) m_low))
                (pow_nonneg (Real.sqrt_nonneg _) (r - 1)))
              hprodF_nn)
            hM

end SteinhausMultiplicative

end

end
