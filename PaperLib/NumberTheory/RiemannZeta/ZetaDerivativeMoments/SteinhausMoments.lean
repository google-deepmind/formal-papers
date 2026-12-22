/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.SteinhausMultiplicative.Basic
public import PaperLib.NumberTheory.ZetaDerivativeMoments.KirilaBlocks

import PaperLib.Analysis.CompactAbelianProjection.Weissler
import PaperLib.NumberTheory.RiemannZeta.ZetaDerivativeMoments.PrimeSquareTail
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Steinhaus Polytorus Independence and Moment Bounds

This module develops coordinate-block independence, nonnegativity of all moments, truncated
exponential domination, and prime/prime-square exponential and even-moment bounds on the
countable Steinhaus polytorus $\mathbb{T}^{\mathbb{N}} = (\mathbb{N} \to \mathrm{Circle})$.

All results in this module are proved unconditionally under standard Lean axioms.

## Main declarations

* `PaperLib.ZetaDerivativeMoments.integral_prod_disjoint_coords`: exact factorization of
  products of continuous functions supported on pairwise disjoint finite coordinate sets.
* `PaperLib.ZetaDerivativeMoments.integral_prime_sq_sum_pow_nonneg`: nonnegativity of all
  natural moments of nonnegative prime/prime-square Steinhaus sums.
* `PaperLib.ZetaDerivativeMoments.integral_exp_prime_sq_sum_eq_prod`: product factorization
  of `E[exp(u * X)]`.
* `PaperLib.ZetaDerivativeMoments.integral_truncExpReal_sq_le_exp`,
  `PaperLib.ZetaDerivativeMoments.integral_truncExpReal_pow_four_le_exp`,
  `PaperLib.ZetaDerivativeMoments.integral_even_pow_le_factorial_div_pow_mul_exp`:
  truncated-exponential and even-moment domination from moment nonnegativity.
* `PaperLib.ZetaDerivativeMoments.integral_exp_prime_sum_le`,
  `PaperLib.ZetaDerivativeMoments.integral_prime_sum_even_pow_le`,
  `PaperLib.ZetaDerivativeMoments.exists_integral_exp_prime_and_sq_sum_le`:
  prime-only and prime-plus-prime-square moment bounds.

## References

* S. Kirila (2020), "An upper bound for discrete moments of the derivative of the Riemann
  zeta-function", *Mathematika* 66(2), 475–497, Section 5.
* Peng Gao, *Sharp lower bounds for moments of $\zeta'(\rho)$*, arXiv:2106.03057 (2021) (source
  licensed under CC BY 4.0).
-/

public section

open Complex Filter Finset MeasureTheory Real
open scoped ComplexConjugate Topology

namespace PaperLib.ZetaDerivativeMoments

private lemma re_eq_half_add_star (z : ℂ) :
    ((z.re : ℝ) : ℂ) = (1 / 2 : ℂ) * z + (1 / 2 : ℂ) * star z := by
  apply Complex.ext <;> simp
  ring

/-! ## Section 2: Coordinate-Block Independence on the Steinhaus Polytorus -/

private lemma integrable_of_continuous_haar {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [Group X] [IsTopologicalGroup X]
    {f : X → ℝ} (hf : Continuous f) :
    Integrable f (TauCeti.haarProb X) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma integral_fin_prod_disjoint {r : ℕ} {ι : Type*} (I : Finset ι)
    (S : ι → Finset (Fin r)) (G : ι → (Fin r → Circle) → ℝ)
    (hG_cont : ∀ i ∈ I, Continuous (G i))
    (hG_dep : ∀ i ∈ I, ∀ z₁ z₂ : Fin r → Circle, (∀ j ∈ S i, z₁ j = z₂ j) → G i z₁ = G i z₂)
    (hdisj : Set.Pairwise (I : Set ι) fun i₁ i₂ ↦ Disjoint (S i₁) (S i₂)) :
    ∫ z : Fin r → Circle, (∏ i ∈ I, G i z) ∂TauCeti.haarProb (Fin r → Circle) =
      ∏ i ∈ I, ∫ z : Fin r → Circle, G i z ∂TauCeti.haarProb (Fin r → Circle) := by
  classical
  induction r generalizing I with
  | zero =>
    have hconst : ∀ i ∈ I, ∀ z : Fin 0 → Circle, G i z = G i (fun j ↦ Fin.elim0 j) := fun i _ z ↦
      congrArg (G i) (funext fun j ↦ Fin.elim0 j)
    have h1 : (fun z : Fin 0 → Circle ↦ ∏ i ∈ I, G i z) =
        fun _ ↦ ∏ i ∈ I, G i (fun j ↦ Fin.elim0 j) := funext fun z ↦
      Finset.prod_congr rfl fun i hi ↦ hconst i hi z
    rw [h1, integral_const, probReal_univ, one_smul]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi_eq : G i = fun _ ↦ G i (fun j ↦ Fin.elim0 j) := funext (hconst i hi)
    rw [hi_eq, integral_const, probReal_univ, one_smul]
  | succ m ih =>
    let S' : ι → Finset (Fin m) := fun i ↦ Finset.univ.filter fun j ↦ j.succ ∈ S i
    have hdisj' : Set.Pairwise (I : Set ι) fun i₁ i₂ ↦ Disjoint (S' i₁) (S' i₂) := by
      intro i₁ hi₁ i₂ hi₂ hne
      rw [Finset.disjoint_left]
      intro j hj₁ hj₂
      exact Finset.disjoint_left.mp (hdisj hi₁ hi₂ hne)
        (Finset.mem_filter.mp hj₁).2 (Finset.mem_filter.mp hj₂).2
    have hprod_cont : Continuous (fun z : Fin (m + 1) → Circle ↦ ∏ i ∈ I, G i z) :=
      continuous_finsetProd I hG_cont
    rw [Circle.integral_haarProb_pi_fin_succ (integrable_of_continuous_haar hprod_cont)]
    by_cases h0 : ∃ i₀ ∈ I, (0 : Fin (m + 1)) ∈ S i₀
    · obtain ⟨i₀, hi₀I, h0_mem⟩ := h0
      have h0_other : ∀ i ∈ I, i ≠ i₀ → (0 : Fin (m + 1)) ∉ S i := fun i hi hne hmem ↦
        Finset.disjoint_left.mp (hdisj hi hi₀I hne) hmem h0_mem
      have hindep : ∀ i ∈ I, i ≠ i₀ → ∀ (w : Circle) (z' : Fin m → Circle),
          G i (Fin.cons w z') = G i (Fin.cons 1 z') := fun i hi hne w z' ↦ by
        refine hG_dep i hi _ _ fun j hj ↦ ?_
        cases j using Fin.cases with
        | zero => exact absurd hj (h0_other i hi hne)
        | succ k => simp
      let G' : ι → (Fin m → Circle) → ℝ := fun i z' ↦
        if i = i₀ then
          ∫ w : Circle, G i₀ (Fin.cons w z') ∂TauCeti.haarProb Circle
        else
          G i (Fin.cons 1 z')
      have hcons_cont : Continuous
          (fun p : Circle × (Fin m → Circle) ↦ (Fin.cons p.1 p.2 : Fin (m + 1) → Circle)) := by
        refine continuous_pi fun j ↦ ?_
        cases j using Fin.cases with
        | zero => simpa using continuous_fst
        | succ k => exact (continuous_apply k).comp continuous_snd
      have hG'_cont : ∀ i ∈ I, Continuous (G' i) := fun i hi ↦ by
        dsimp only [G']
        split_ifs with heq
        · subst heq
          have hjoint : Continuous (fun p : Circle × (Fin m → Circle) ↦
              G i (Fin.cons p.1 p.2)) := (hG_cont i hi).comp hcons_cont
          rw [continuous_iff_continuousAt]
          intro z₀
          obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
            (hjoint.continuousOn (s := Set.univ))
          refine continuousAt_of_dominated (μ := TauCeti.haarProb Circle)
            (bound := fun _ ↦ C) ?_ ?_ (integrable_const C) ?_
          · exact Filter.Eventually.of_forall fun z' ↦
              ((hG_cont i hi).comp
                (hcons_cont.comp (Continuous.prodMk_left z'))).aestronglyMeasurable
          · exact Filter.Eventually.of_forall fun z' ↦ Filter.Eventually.of_forall fun w ↦
              hC (w, z') (Set.mem_univ _)
          · exact Filter.Eventually.of_forall fun w ↦
              ((hG_cont i hi).comp (hcons_cont.comp (Continuous.prodMk_right w))).continuousAt
        · exact (hG_cont i hi).comp (hcons_cont.comp (Continuous.prodMk_right 1))
      have hG'_dep : ∀ i ∈ I, ∀ z₁ z₂ : Fin m → Circle,
          (∀ j ∈ S' i, z₁ j = z₂ j) → G' i z₁ = G' i z₂ := fun i hi z₁ z₂ hagree ↦ by
        dsimp only [G']
        split_ifs with heq
        · subst heq
          refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
          refine hG_dep i hi _ _ fun j hj ↦ ?_
          cases j using Fin.cases with
          | zero => simp
          | succ k =>
            simpa using hagree k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hj⟩)
        · refine hG_dep i hi _ _ fun j hj ↦ ?_
          cases j using Fin.cases with
          | zero => simp
          | succ k =>
            simpa using hagree k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hj⟩)
      have hswap : (∫ w : Circle, ∫ z' : Fin m → Circle,
            (∏ i ∈ I, G i (Fin.cons w z')) ∂TauCeti.haarProb (Fin m → Circle)
            ∂TauCeti.haarProb Circle) =
          ∫ z' : Fin m → Circle, ∫ w : Circle,
            (∏ i ∈ I, G i (Fin.cons w z')) ∂TauCeti.haarProb Circle
            ∂TauCeti.haarProb (Fin m → Circle) := by
        have hint : Integrable (Function.uncurry fun (w : Circle) (z' : Fin m → Circle) ↦
              ∏ i ∈ I, G i (Fin.cons w z'))
            ((TauCeti.haarProb Circle).prod (TauCeti.haarProb (Fin m → Circle))) :=
          (hprod_cont.comp hcons_cont).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        exact integral_integral_swap hint
      rw [hswap]
      have hinner_eq : ∀ z' : Fin m → Circle,
          (∫ w : Circle, (∏ i ∈ I, G i (Fin.cons w z')) ∂TauCeti.haarProb Circle) =
            ∏ i ∈ I, G' i z' := fun z' ↦ by
        have hfact : ∀ w : Circle, (∏ i ∈ I, G i (Fin.cons w z')) =
            G i₀ (Fin.cons w z') * ∏ i ∈ I.erase i₀, G i (Fin.cons 1 z') := fun w ↦ by
          rw [← Finset.mul_prod_erase I (fun i ↦ G i (Fin.cons w z')) hi₀I]
          congr 1
          exact Finset.prod_congr rfl fun i hi ↦
            hindep i (Finset.mem_erase.mp hi).2 (Finset.mem_erase.mp hi).1 w z'
        simp_rw [hfact, integral_mul_const]
        rw [← Finset.mul_prod_erase I (fun i ↦ G' i z') hi₀I]
        simp only [G', ↓reduceIte]
        congr 1
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        simp [(Finset.mem_erase.mp hi).1]
      simp_rw [hinner_eq]
      rw [ih I S' G' hG'_cont hG'_dep hdisj']
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [Circle.integral_haarProb_pi_fin_succ (integrable_of_continuous_haar (hG_cont i hi))]
      dsimp only [G']
      split_ifs with heq
      · subst heq
        have hint : Integrable (Function.uncurry fun (w : Circle) (z' : Fin m → Circle) ↦
              G i (Fin.cons w z'))
            ((TauCeti.haarProb Circle).prod (TauCeti.haarProb (Fin m → Circle))) :=
          ((hG_cont i hi).comp hcons_cont).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        exact (integral_integral_swap hint).symm
      · have hconst_w : ∀ (w : Circle) (z' : Fin m → Circle),
            G i (Fin.cons w z') = G i (Fin.cons 1 z') := hindep i hi heq
        simp_rw [hconst_w, integral_const, probReal_univ, one_smul]
    · push Not at h0
      have hindep : ∀ i ∈ I, ∀ (w : Circle) (z' : Fin m → Circle),
          G i (Fin.cons w z') = G i (Fin.cons 1 z') := fun i hi w z' ↦ by
        refine hG_dep i hi _ _ fun j hj ↦ ?_
        cases j using Fin.cases with
        | zero => exact absurd hj (h0 i hi)
        | succ k => simp
      have hcons_cont : Continuous
          (fun z' : Fin m → Circle ↦ (Fin.cons (1 : Circle) z' : Fin (m + 1) → Circle)) := by
        refine continuous_pi fun j ↦ ?_
        cases j using Fin.cases with
        | zero => simpa using continuous_const
        | succ k => simpa using continuous_apply k
      let G' : ι → (Fin m → Circle) → ℝ := fun i z' ↦ G i (Fin.cons 1 z')
      have hG'_cont : ∀ i ∈ I, Continuous (G' i) := fun i hi ↦ (hG_cont i hi).comp hcons_cont
      have hG'_dep : ∀ i ∈ I, ∀ z₁ z₂ : Fin m → Circle,
          (∀ j ∈ S' i, z₁ j = z₂ j) → G' i z₁ = G' i z₂ := fun i hi z₁ z₂ hagree ↦ by
        refine hG_dep i hi _ _ fun j hj ↦ ?_
        cases j using Fin.cases with
        | zero => exact absurd hj (h0 i hi)
        | succ k => simpa using hagree k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hj⟩)
      have hprod_w : ∀ (w : Circle) (z' : Fin m → Circle),
          (∏ i ∈ I, G i (Fin.cons w z')) = ∏ i ∈ I, G' i z' := fun w z' ↦
        Finset.prod_congr rfl fun i hi ↦ hindep i hi w z'
      simp_rw [hprod_w, integral_const, probReal_univ, one_smul]
      rw [ih I S' G' hG'_cont hG'_dep hdisj']
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [Circle.integral_haarProb_pi_fin_succ (integrable_of_continuous_haar (hG_cont i hi))]
      simp_rw [hindep i hi, integral_const, probReal_univ, one_smul]
      rfl

/-- **Exact independence of disjoint coordinate blocks on `ℕ → Circle`**: if continuous functions
`F i : (ℕ → Circle) → ℝ` (`i ∈ I`) depend only on pairwise disjoint finite sets of coordinates
`S i : Finset ℕ`, then the Haar expectation of their product equals the product of their Haar
expectations. -/
theorem integral_prod_disjoint_coords {ι : Type*} (I : Finset ι)
    (S : ι → Finset ℕ) (F : ι → (ℕ → Circle) → ℝ)
    (hF_cont : ∀ i ∈ I, Continuous (F i))
    (hF_dep : ∀ i ∈ I, ∀ x₁ x₂ : ℕ → Circle, (∀ k ∈ S i, x₁ k = x₂ k) → F i x₁ = F i x₂)
    (hdisj : Set.Pairwise (I : Set ι) fun i₁ i₂ ↦ Disjoint (S i₁) (S i₂)) :
    ∫ x : ℕ → Circle, (∏ i ∈ I, F i x) ∂TauCeti.haarProb (ℕ → Circle) =
      ∏ i ∈ I, ∫ x : ℕ → Circle, F i x ∂TauCeti.haarProb (ℕ → Circle) := by
  classical
  let r : ℕ := 1 + (I.biUnion S).sup id
  have hr : ∀ i ∈ I, ∀ k ∈ S i, k < r := fun i hi k hk ↦ by
    have hmem : k ∈ I.biUnion S := Finset.mem_biUnion.mpr ⟨i, hi, hk⟩
    have hle : k ≤ (I.biUnion S).sup id := Finset.le_sup (f := id) hmem
    omega
  let ext : (Fin r → Circle) → (ℕ → Circle) := fun z k ↦ if h : k < r then z ⟨k, h⟩ else 1
  have hext_cont : Continuous ext := by
    refine continuous_pi fun k ↦ ?_
    dsimp only [ext]
    split_ifs with hk
    · exact continuous_apply (⟨k, hk⟩ : Fin r)
    · exact continuous_const
  let G : ι → (Fin r → Circle) → ℝ := fun i z ↦ F i (ext z)
  let S_fin : ι → Finset (Fin r) := fun i ↦ Finset.univ.filter fun j ↦ j.val ∈ S i
  have hfactor : ∀ i ∈ I, ∀ x : ℕ → Circle,
      F i x = G i (SteinhausMultiplicative.truncTorus r x) := fun i hi x ↦ by
    refine hF_dep i hi x (ext (SteinhausMultiplicative.truncTorus r x)) fun k hk ↦ ?_
    simp [ext, hr i hi k hk, SteinhausMultiplicative.truncTorus_apply]
  have hG_cont : ∀ i ∈ I, Continuous (G i) := fun i hi ↦ (hF_cont i hi).comp hext_cont
  have hG_dep : ∀ i ∈ I, ∀ z₁ z₂ : Fin r → Circle,
      (∀ j ∈ S_fin i, z₁ j = z₂ j) → G i z₁ = G i z₂ := fun i hi z₁ z₂ hagree ↦ by
    refine hF_dep i hi (ext z₁) (ext z₂) fun k hk ↦ ?_
    have hkr : k < r := hr i hi k hk
    simp only [ext, hkr, ↓reduceDIte]
    exact hagree ⟨k, hkr⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
  have hdisj_fin : Set.Pairwise (I : Set ι) fun i₁ i₂ ↦ Disjoint (S_fin i₁) (S_fin i₂) := by
    intro i₁ hi₁ i₂ hi₂ hne
    rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    exact Finset.disjoint_left.mp (hdisj hi₁ hi₂ hne)
      (Finset.mem_filter.mp hj₁).2 (Finset.mem_filter.mp hj₂).2
  have hmeas_tr : AEMeasurable (SteinhausMultiplicative.truncTorus r)
      (TauCeti.haarProb (ℕ → Circle)) :=
    (SteinhausMultiplicative.continuous_truncTorus r).measurable.aemeasurable
  have hprod_eq : ∀ x : ℕ → Circle,
      (∏ i ∈ I, F i x) = (∏ i ∈ I, G i (SteinhausMultiplicative.truncTorus r x)) := fun x ↦
    Finset.prod_congr rfl fun i hi ↦ hfactor i hi x
  simp_rw [hprod_eq]
  rw [← integral_map hmeas_tr
    (f := fun z : Fin r → Circle ↦ ∏ i ∈ I, G i z)
    (continuous_finsetProd I hG_cont).aestronglyMeasurable,
    SteinhausMultiplicative.map_truncTorus_haarProb r,
    integral_fin_prod_disjoint I S_fin G hG_cont hG_dep hdisj_fin]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  simp_rw [hfactor i hi]
  rw [← integral_map hmeas_tr (f := G i) (hG_cont i hi).aestronglyMeasurable,
    SteinhausMultiplicative.map_truncTorus_haarProb r]

/-! ## Section 3: Nonnegative Moments & Truncated-Exponential Domination -/

private lemma continuous_circle_re : Continuous fun w : Circle ↦ (w : ℂ).re :=
  Complex.continuous_re.comp continuous_subtypeVal

private lemma continuous_circle_sq_re : Continuous fun w : Circle ↦ ((w : ℂ) ^ 2).re :=
  Complex.continuous_re.comp ((continuous_subtypeVal.pow 2))

private lemma continuous_circle_coe_zpow (k : ℤ) : Continuous fun w : Circle ↦ (w : ℂ) ^ k := by
  have h : (fun w : Circle ↦ (w : ℂ) ^ k) =
      (fun w : Circle ↦ (w : ℂ)) ∘ fun w : Circle ↦ w ^ k :=
    funext fun w ↦ (Circle.coe_zpow w k).symm
  rw [h]
  exact continuous_subtypeVal.comp (continuous_zpow k)

private lemma star_circle_sq (w : Circle) : star ((w : ℂ) ^ 2) = (w : ℂ) ^ (-2 : ℤ) := by
  have hinv1 : star (w : ℂ) = (w : ℂ) ^ (-1 : ℤ) := by
    rw [Complex.star_def, ← Circle.coe_inv_eq_conj, Circle.coe_inv, zpow_neg_one]
  rw [star_pow, hinv1, ← zpow_natCast ((w : ℂ) ^ (-1 : ℤ)) 2, ← zpow_mul]
  norm_num

private lemma circle_laurent_nonneg_integral (S : Finset ℤ) (c : ℤ → ℝ)
    (hc : ∀ k ∈ S, 0 ≤ c k) :
    0 ≤ ∫ w : Circle, (∑ k ∈ S, (c k : ℂ) * (w : ℂ) ^ k).re ∂TauCeti.haarProb Circle := by
  have hint_c : ∀ k ∈ S, Integrable (fun w : Circle ↦ (c k : ℂ) * (w : ℂ) ^ k)
      (TauCeti.haarProb Circle) := fun k _ ↦
    (continuous_const.mul (continuous_circle_coe_zpow k)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hre : (∫ w : Circle, (∑ k ∈ S, (c k : ℂ) * (w : ℂ) ^ k).re ∂TauCeti.haarProb Circle) =
      (∫ w : Circle, (∑ k ∈ S, (c k : ℂ) * (w : ℂ) ^ k) ∂TauCeti.haarProb Circle).re := by
    simpa using (Complex.reCLM.integral_comp_comm (integrable_finsetSum S hint_c))
  rw [hre, integral_finsetSum S hint_c]
  simp_rw [integral_const_mul, Circle.integral_zpow_haarProb, Complex.re_sum]
  refine Finset.sum_nonneg fun k hk ↦ ?_
  split_ifs
  · simpa using hc k hk
  · simp

private lemma circle_re_add_sq_pow_nonneg_laurent {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (d : ℕ) :
    ∃ (S : Finset ℤ) (c : ℤ → ℝ), (∀ k ∈ S, 0 ≤ c k) ∧
      ∀ w : Circle, ((a * (w : ℂ).re + b * ((w : ℂ) ^ 2).re : ℝ) : ℂ) ^ d =
        ∑ k ∈ S, (c k : ℂ) * (w : ℂ) ^ k := by
  classical
  induction d with
  | zero =>
    refine ⟨{0}, fun _ ↦ 1, fun _ _ ↦ zero_le_one, fun w ↦ by simp⟩
  | succ m ih =>
    obtain ⟨S, c, hc, hrep⟩ := ih
    have hbase : ∀ w : Circle,
        ((a * (w : ℂ).re + b * ((w : ℂ) ^ 2).re : ℝ) : ℂ) =
          ((a / 2 : ℝ) : ℂ) * (w : ℂ) ^ (1 : ℤ) + ((a / 2 : ℝ) : ℂ) * (w : ℂ) ^ (-1 : ℤ) +
          ((b / 2 : ℝ) : ℂ) * (w : ℂ) ^ (2 : ℤ) + ((b / 2 : ℝ) : ℂ) * (w : ℂ) ^ (-2 : ℤ) := by
      intro w
      have hinv1 : star (w : ℂ) = (w : ℂ) ^ (-1 : ℤ) := by
        rw [Complex.star_def, ← Circle.coe_inv_eq_conj, Circle.coe_inv, zpow_neg_one]
      rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul,
        re_eq_half_add_star (w : ℂ), re_eq_half_add_star ((w : ℂ) ^ 2), hinv1, star_circle_sq w,
        zpow_one, zpow_two]
      push_cast; ring
    let S' : Finset ℤ :=
      (S.image (· + 1)) ∪ (S.image (· - 1)) ∪ (S.image (· + 2)) ∪ (S.image (· - 2))
    let c' : ℤ → ℝ := fun j ↦
      (if j - 1 ∈ S then (a / 2) * c (j - 1) else 0) +
      (if j + 1 ∈ S then (a / 2) * c (j + 1) else 0) +
      (if j - 2 ∈ S then (b / 2) * c (j - 2) else 0) +
      (if j + 2 ∈ S then (b / 2) * c (j + 2) else 0)
    refine ⟨S', c', fun j _ ↦ ?_, fun w ↦ ?_⟩
    · dsimp only [c']
      refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_ <;>
        (split_ifs with h <;> [exact mul_nonneg (by positivity) (hc _ h); exact le_rfl])
    · rw [pow_succ, hrep w, hbase w]
      have hshift : ∀ (δ : ℤ) (coeff : ℝ), S.image (· + δ) ⊆ S' →
          (∑ k ∈ S, (c k : ℂ) * (w : ℂ) ^ k) * ((coeff : ℂ) * (w : ℂ) ^ δ) =
            ∑ j ∈ S', (if j - δ ∈ S then ((coeff * c (j - δ) : ℝ) : ℂ) else 0) * (w : ℂ) ^ j := by
        intro δ coeff hsub
        rw [Finset.sum_mul]
        have hstep1 : (∑ k ∈ S, (c k : ℂ) * (w : ℂ) ^ k * ((coeff : ℂ) * (w : ℂ) ^ δ)) =
            ∑ k ∈ S, ((coeff * c k : ℝ) : ℂ) * (w : ℂ) ^ (k + δ) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [zpow_add₀ (Circle.coe_ne_zero w), Complex.ofReal_mul]; ring
        rw [hstep1]
        have hstep2 : (∑ k ∈ S, ((coeff * c k : ℝ) : ℂ) * (w : ℂ) ^ (k + δ)) =
            ∑ j ∈ S.image (· + δ), ((coeff * c (j - δ) : ℝ) : ℂ) * (w : ℂ) ^ j := by
          rw [Finset.sum_image (fun x _ y _ hxy ↦ add_right_cancel hxy)]
          exact Finset.sum_congr rfl fun k _ ↦ by simp
        rw [hstep2]
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
          simp [hk]
        · intro j _ hnj
          have hnot : j - δ ∉ S := fun hmem ↦
            hnj (Finset.mem_image.mpr ⟨j - δ, hmem, sub_add_cancel j δ⟩)
          simp [hnot]
      have hsub1 : S.image (· + 1) ⊆ S' := fun x hx ↦
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hx))
      have hsubm1 : S.image (· + (-1 : ℤ)) ⊆ S' := fun x hx ↦ by
        refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
        simpa [sub_eq_add_neg] using hx
      have hsub2 : S.image (· + 2) ⊆ S' := fun x hx ↦
        Finset.mem_union_left _ (Finset.mem_union_right _ hx)
      have hsubm2 : S.image (· + (-2 : ℤ)) ⊆ S' := fun x hx ↦ by
        refine Finset.mem_union_right _ ?_
        simpa [sub_eq_add_neg] using hx
      have hmul_dist : (∑ k ∈ S, (c k : ℂ) * (w : ℂ) ^ k) *
          (((a / 2 : ℝ) : ℂ) * (w : ℂ) ^ (1 : ℤ) + ((a / 2 : ℝ) : ℂ) * (w : ℂ) ^ (-1 : ℤ) +
           ((b / 2 : ℝ) : ℂ) * (w : ℂ) ^ (2 : ℤ) + ((b / 2 : ℝ) : ℂ) * (w : ℂ) ^ (-2 : ℤ)) =
          (∑ k ∈ S, (c k : ℂ) * (w : ℂ) ^ k) * (((a / 2 : ℝ) : ℂ) * (w : ℂ) ^ (1 : ℤ)) +
          (∑ k ∈ S, (c k : ℂ) * (w : ℂ) ^ k) * (((a / 2 : ℝ) : ℂ) * (w : ℂ) ^ (-1 : ℤ)) +
          (∑ k ∈ S, (c k : ℂ) * (w : ℂ) ^ k) * (((b / 2 : ℝ) : ℂ) * (w : ℂ) ^ (2 : ℤ)) +
          (∑ k ∈ S, (c k : ℂ) * (w : ℂ) ^ k) * (((b / 2 : ℝ) : ℂ) * (w : ℂ) ^ (-2 : ℤ)) := by ring
      rw [hmul_dist, hshift 1 (a / 2) hsub1, hshift (-1) (a / 2) hsubm1,
        hshift 2 (b / 2) hsub2, hshift (-2) (b / 2) hsubm2,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [c']
      simp only [sub_neg_eq_add, Complex.ofReal_add]
      have hite : ∀ (P : Prop) [Decidable P] (r : ℝ),
          ((if P then r else 0 : ℝ) : ℂ) = if P then (r : ℂ) else 0 := fun P _ r ↦ by
        split_ifs <;> simp
      rw [hite, hite, hite, hite]; ring

private lemma integral_circle_re_add_sq_pow_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (d : ℕ) :
    0 ≤ ∫ w : Circle, (a * (w : ℂ).re + b * ((w : ℂ) ^ 2).re) ^ d ∂TauCeti.haarProb Circle := by
  obtain ⟨S, c, hc, hrep⟩ := circle_re_add_sq_pow_nonneg_laurent ha hb d
  have hfun : (fun w : Circle ↦ (a * (w : ℂ).re + b * ((w : ℂ) ^ 2).re) ^ d) =
      fun w : Circle ↦ (∑ k ∈ S, (c k : ℂ) * (w : ℂ) ^ k).re := by
    ext w
    have h1 := congrArg Complex.re (hrep w)
    rw [← Complex.ofReal_pow, Complex.ofReal_re] at h1
    exact h1
  rw [hfun]
  exact circle_laurent_nonneg_integral S c hc

private lemma integral_coord_haarProb (k : ℕ) {h : Circle → ℝ} (hh : Continuous h) :
    ∫ x : ℕ → Circle, h (x k) ∂TauCeti.haarProb (ℕ → Circle) =
      ∫ w : Circle, h w ∂TauCeti.haarProb Circle := by
  classical
  let j₀ : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
  have hcomp : ∀ x : ℕ → Circle,
      h (x k) = h (SteinhausMultiplicative.truncTorus (k + 1) x j₀) := fun x ↦ by
    simp [SteinhausMultiplicative.truncTorus_apply, j₀]
  simp_rw [hcomp]
  have hmap := integral_map
    (μ := TauCeti.haarProb (ℕ → Circle)) (φ := SteinhausMultiplicative.truncTorus (k + 1))
    (f := fun z : Fin (k + 1) → Circle ↦ h (z j₀))
    (SteinhausMultiplicative.continuous_truncTorus (k + 1)).measurable.aemeasurable
    (hh.comp (continuous_apply j₀)).aestronglyMeasurable
  rw [SteinhausMultiplicative.map_truncTorus_haarProb (k + 1)] at hmap
  rw [← hmap]
  let f : Fin (k + 1) → Circle → ℝ := fun j w ↦ if j = j₀ then h w else 1
  have hprod_eq : (fun z : Fin (k + 1) → Circle ↦ h (z j₀)) =
      fun z : Fin (k + 1) → Circle ↦ ∏ j : Fin (k + 1), f j (z j) := by
    ext z
    dsimp only [f]
    rw [Finset.prod_ite_eq']
    simp
  rw [hprod_eq, Circle.integral_haarProb_pi_prod_eq f fun j ↦ by
    dsimp only [f]
    split_ifs
    · exact integrable_of_continuous_haar hh
    · exact integrable_const 1]
  rw [Finset.prod_eq_single j₀]
  · simp [f]
  · intro j _ hne
    simp [f, hne]
  · intro habs; exact absurd (Finset.mem_univ j₀) habs

/-- Helper: `steinhausChar p x` equals `x (Nat.count Nat.Prime p)` for every prime `p`. -/
private lemma steinhausChar_prime_eq_coord {p : ℕ} (hp : p.Prime) (x : ℕ → Circle) :
    SteinhausMultiplicative.steinhausChar p x = x (Nat.count Nat.Prime p) := by
  have hnth : SteinhausMultiplicative.nthPrime (Nat.count Nat.Prime p) = p := by
    rw [SteinhausMultiplicative.nthPrime_def]; exact Nat.nth_count hp
  simpa [hnth] using SteinhausMultiplicative.steinhausChar_nthPrime_apply (Nat.count Nat.Prime p) x

/-- Every natural moment of a finite nonnegative prime/prime-square Steinhaus sum is nonnegative. -/
theorem integral_prime_sq_sum_pow_nonneg {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {a b : ℕ → ℝ} (ha : ∀ p ∈ P, 0 ≤ a p) (hb : ∀ p ∈ P, 0 ≤ b p) (d : ℕ) :
    0 ≤ ∫ x : ℕ → Circle,
      (∑ p ∈ P, (a p * (SteinhausMultiplicative.steinhausChar p x : ℂ).re +
        b p * ((SteinhausMultiplicative.steinhausChar p x : ℂ) ^ 2).re)) ^ d
      ∂TauCeti.haarProb (ℕ → Circle) := by
  classical
  let g : ℕ → (ℕ → Circle) → ℝ := fun p x ↦
    a p * (SteinhausMultiplicative.steinhausChar p x : ℂ).re +
      b p * ((SteinhausMultiplicative.steinhausChar p x : ℂ) ^ 2).re
  have hg_eq : ∀ p ∈ P, ∀ x : ℕ → Circle,
      g p x = a p * (x (Nat.count Nat.Prime p) : ℂ).re +
        b p * ((x (Nat.count Nat.Prime p) : ℂ) ^ 2).re := fun p hp x ↦ by
    dsimp only [g]; rw [steinhausChar_prime_eq_coord (hP p hp) x]
  have hg_cont : ∀ p ∈ P, Continuous (g p) := fun p hp ↦ by
    have heq : g p = fun x : ℕ → Circle ↦
        a p * (x (Nat.count Nat.Prime p) : ℂ).re +
          b p * ((x (Nat.count Nat.Prime p) : ℂ) ^ 2).re := funext (hg_eq p hp)
    rw [heq]
    have hcoord : Continuous (fun x : ℕ → Circle ↦ x (Nat.count Nat.Prime p)) :=
      continuous_apply (Nat.count Nat.Prime p)
    exact (continuous_const.mul (continuous_circle_re.comp hcoord)).add
      (continuous_const.mul (continuous_circle_sq_re.comp hcoord))
  let Fset : Finset (Fin d → ℕ) := Fintype.piFinset fun _ : Fin d ↦ P
  have hexp : (fun x : ℕ → Circle ↦ (∑ p ∈ P, g p x) ^ d) =
      fun x : ℕ → Circle ↦ ∑ φ ∈ Fset, ∏ i : Fin d, g (φ i) x := by
    ext x; exact Finset.sum_pow' P (fun p ↦ g p x) d
  rw [show (fun x : ℕ → Circle ↦
      (∑ p ∈ P, (a p * (SteinhausMultiplicative.steinhausChar p x : ℂ).re +
        b p * ((SteinhausMultiplicative.steinhausChar p x : ℂ) ^ 2).re)) ^ d) =
      fun x : ℕ → Circle ↦ ∑ φ ∈ Fset, ∏ i : Fin d, g (φ i) x from hexp]
  rw [integral_finsetSum Fset fun φ hφ ↦ integrable_of_continuous_haar
    (continuous_finsetProd Finset.univ fun i _ ↦ hg_cont (φ i) (Fintype.mem_piFinset.mp hφ i))]
  refine Finset.sum_nonneg fun φ hφ ↦ ?_
  have hmaps : ∀ i ∈ (Finset.univ : Finset (Fin d)), φ i ∈ P :=
    fun i _ ↦ Fintype.mem_piFinset.mp hφ i
  have hfib : (fun x : ℕ → Circle ↦ ∏ i : Fin d, g (φ i) x) =
      fun x : ℕ → Circle ↦
        ∏ p ∈ P, (g p x) ^ ((Finset.univ.filter fun i : Fin d ↦ φ i = p).card) := by
    ext x
    rw [← Finset.prod_fiberwise_of_maps_to hmaps]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    calc ∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ φ i = p), g (φ i) x
        = ∏ _ ∈ Finset.univ.filter (fun i : Fin d ↦ φ i = p), g p x :=
          Finset.prod_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
      _ = (g p x) ^ ((Finset.univ.filter fun i : Fin d ↦ φ i = p).card) := by
          rw [Finset.prod_const]
  rw [hfib]
  have hdisj : Set.Pairwise (P : Set ℕ) fun p₁ p₂ ↦
      Disjoint ({Nat.count Nat.Prime p₁} : Finset ℕ) {Nat.count Nat.Prime p₂} := by
    intro p₁ hp₁ p₂ hp₂ hne
    rw [Finset.disjoint_singleton]
    intro heq
    have h1 := Nat.nth_count (hP p₁ hp₁)
    have h2 := Nat.nth_count (hP p₂ hp₂)
    exact hne (h1.symm.trans ((congrArg (Nat.nth Nat.Prime) heq).trans h2))
  rw [integral_prod_disjoint_coords P (fun p ↦ {Nat.count Nat.Prime p})
    (fun p x ↦ (g p x) ^ ((Finset.univ.filter fun i : Fin d ↦ φ i = p).card))
    (fun p hp ↦ (hg_cont p hp).pow _)
    (fun p hp x₁ x₂ hagree ↦ by
      rw [hg_eq p hp x₁, hg_eq p hp x₂, hagree _ (Finset.mem_singleton_self _)])
    hdisj]
  refine Finset.prod_nonneg fun p hp ↦ ?_
  have hcoord : (fun x : ℕ → Circle ↦
      (g p x) ^ ((Finset.univ.filter fun i : Fin d ↦ φ i = p).card)) =
      fun x : ℕ → Circle ↦
        (a p * (x (Nat.count Nat.Prime p) : ℂ).re +
          b p * ((x (Nat.count Nat.Prime p) : ℂ) ^ 2).re) ^
          ((Finset.univ.filter fun i : Fin d ↦ φ i = p).card) :=
    funext fun x ↦ by rw [hg_eq p hp x]
  rw [hcoord, integral_coord_haarProb (Nat.count Nat.Prime p)
    (h := fun w : Circle ↦ (a p * (w : ℂ).re + b p * ((w : ℂ) ^ 2).re) ^
      ((Finset.univ.filter fun i : Fin d ↦ φ i = p).card))
    (((continuous_const.mul continuous_circle_re).add
      (continuous_const.mul continuous_circle_sq_re)).pow _)]
  exact integral_circle_re_add_sq_pow_nonneg (ha p hp) (hb p hp) _

/-- Exact product factorization of `E[exp(u * X)]` for a finite prime/prime-square Steinhaus sum. -/
theorem integral_exp_prime_sq_sum_eq_prod {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (a b : ℕ → ℝ) (u : ℝ) :
    ∫ x : ℕ → Circle,
      Real.exp (u * ∑ p ∈ P, (a p * (SteinhausMultiplicative.steinhausChar p x : ℂ).re +
        b p * ((SteinhausMultiplicative.steinhausChar p x : ℂ) ^ 2).re))
      ∂TauCeti.haarProb (ℕ → Circle) =
      ∏ p ∈ P, ∫ w : Circle,
        Real.exp (u * (a p * (w : ℂ).re + b p * ((w : ℂ) ^ 2).re)) ∂TauCeti.haarProb Circle := by
  classical
  have hexp_prod : (fun x : ℕ → Circle ↦
      Real.exp (u * ∑ p ∈ P, (a p * (SteinhausMultiplicative.steinhausChar p x : ℂ).re +
        b p * ((SteinhausMultiplicative.steinhausChar p x : ℂ) ^ 2).re))) =
      fun x : ℕ → Circle ↦ ∏ p ∈ P, Real.exp (u *
        (a p * (SteinhausMultiplicative.steinhausChar p x : ℂ).re +
          b p * ((SteinhausMultiplicative.steinhausChar p x : ℂ) ^ 2).re)) := by
    ext x; rw [Finset.mul_sum, Real.exp_sum]
  rw [hexp_prod]
  have hdisj : Set.Pairwise (P : Set ℕ) fun p₁ p₂ ↦
      Disjoint ({Nat.count Nat.Prime p₁} : Finset ℕ) {Nat.count Nat.Prime p₂} := by
    intro p₁ hp₁ p₂ hp₂ hne
    rw [Finset.disjoint_singleton]
    intro heq
    have h1 := Nat.nth_count (hP p₁ hp₁)
    have h2 := Nat.nth_count (hP p₂ hp₂)
    exact hne (h1.symm.trans ((congrArg (Nat.nth Nat.Prime) heq).trans h2))
  have hcont : ∀ p ∈ P, Continuous (fun x : ℕ → Circle ↦ Real.exp (u *
      (a p * (SteinhausMultiplicative.steinhausChar p x : ℂ).re +
        b p * ((SteinhausMultiplicative.steinhausChar p x : ℂ) ^ 2).re))) := fun p hp ↦ by
    have heq : (fun x : ℕ → Circle ↦ Real.exp (u *
        (a p * (SteinhausMultiplicative.steinhausChar p x : ℂ).re +
          b p * ((SteinhausMultiplicative.steinhausChar p x : ℂ) ^ 2).re))) =
        fun x : ℕ → Circle ↦ Real.exp (u *
          (a p * (x (Nat.count Nat.Prime p) : ℂ).re +
            b p * ((x (Nat.count Nat.Prime p) : ℂ) ^ 2).re)) :=
      funext fun x ↦ by rw [steinhausChar_prime_eq_coord (hP p hp) x]
    rw [heq]
    have hcoord : Continuous (fun x : ℕ → Circle ↦ x (Nat.count Nat.Prime p)) :=
      continuous_apply (Nat.count Nat.Prime p)
    exact Real.continuous_exp.comp (continuous_const.mul
      ((continuous_const.mul (continuous_circle_re.comp hcoord)).add
       (continuous_const.mul (continuous_circle_sq_re.comp hcoord))))
  rw [integral_prod_disjoint_coords P (fun p ↦ {Nat.count Nat.Prime p}) _ hcont
    (fun p hp x₁ x₂ hagree ↦ by
      rw [steinhausChar_prime_eq_coord (hP p hp) x₁, steinhausChar_prime_eq_coord (hP p hp) x₂,
        hagree _ (Finset.mem_singleton_self _)])
    hdisj]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have heq : (fun x : ℕ → Circle ↦ Real.exp (u *
      (a p * (SteinhausMultiplicative.steinhausChar p x : ℂ).re +
        b p * ((SteinhausMultiplicative.steinhausChar p x : ℂ) ^ 2).re))) =
      fun x : ℕ → Circle ↦ Real.exp (u *
        (a p * (x (Nat.count Nat.Prime p) : ℂ).re +
          b p * ((x (Nat.count Nat.Prime p) : ℂ) ^ 2).re)) :=
    funext fun x ↦ by rw [steinhausChar_prime_eq_coord (hP p hp) x]
  rw [heq]
  exact integral_coord_haarProb (Nat.count Nat.Prime p)
    (Real.continuous_exp.comp (continuous_const.mul
      ((continuous_const.mul continuous_circle_re).add
       (continuous_const.mul continuous_circle_sq_re))))

private lemma sum_moment_le_integral_exp {X : (ℕ → Circle) → ℝ} (hX_cont : Continuous X)
    (hX_mom : ∀ d : ℕ, 0 ≤ ∫ x : ℕ → Circle, (X x) ^ d ∂TauCeti.haarProb (ℕ → Circle))
    {u : ℝ} (hu : 0 ≤ u) (N : ℕ) :
    ∑ n ∈ Finset.range N, (u ^ n / (n.factorial : ℝ)) *
      (∫ x : ℕ → Circle, (X x) ^ n ∂TauCeti.haarProb (ℕ → Circle)) ≤
      ∫ x : ℕ → Circle, Real.exp (u * X x) ∂TauCeti.haarProb (ℕ → Circle) := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn
    (hX_cont.continuousOn (s := Set.univ))
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg _) (hM (fun _ ↦ 1) (Set.mem_univ _))
  let F : ℕ → (ℕ → Circle) → ℝ := fun K x ↦
    ∑ n ∈ Finset.range K, (u * X x) ^ n / (n.factorial : ℝ)
  have hF_int : ∀ K : ℕ, ∫ x : ℕ → Circle, F K x ∂TauCeti.haarProb (ℕ → Circle) =
      ∑ n ∈ Finset.range K, (u ^ n / (n.factorial : ℝ)) *
        (∫ x : ℕ → Circle, (X x) ^ n ∂TauCeti.haarProb (ℕ → Circle)) := fun K ↦ by
    dsimp only [F]
    rw [integral_finsetSum (f := fun n x ↦ (u * X x) ^ n / (n.factorial : ℝ)) (Finset.range K)
      fun n _ ↦ integrable_of_continuous_haar (((continuous_const.mul hX_cont).pow n).div_const _)]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hpull : (fun x : ℕ → Circle ↦ (u * X x) ^ n / (n.factorial : ℝ)) =
        fun x : ℕ → Circle ↦ (u ^ n / (n.factorial : ℝ)) * (X x) ^ n :=
      funext fun x ↦ by rw [mul_pow]; ring
    rw [hpull, integral_const_mul]
  have htend : Filter.Tendsto
      (fun K ↦ ∫ x : ℕ → Circle, F K x ∂TauCeti.haarProb (ℕ → Circle))
      Filter.atTop
      (𝓝 (∫ x : ℕ → Circle, Real.exp (u * X x) ∂TauCeti.haarProb (ℕ → Circle))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ Real.exp (u * M))
      (fun K ↦ (continuous_finsetSum (Finset.range K) fun n _ ↦
        ((continuous_const.mul hX_cont).pow n).div_const _).aestronglyMeasurable)
      (integrable_const _) ?_ ?_
    · intro K
      refine Filter.Eventually.of_forall fun x ↦ ?_
      rw [Real.norm_eq_abs]
      calc |F K x|
          ≤ ∑ n ∈ Finset.range K, |(u * X x) ^ n / (n.factorial : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Finset.range K, (u * M) ^ n / (n.factorial : ℝ) := by
            refine Finset.sum_le_sum fun n _ ↦ ?_
            rw [abs_div, abs_pow, abs_mul, abs_of_nonneg hu, Nat.abs_cast]
            have hXx : |X x| ≤ M := by simpa [Real.norm_eq_abs] using hM x (Set.mem_univ _)
            exact div_le_div_of_nonneg_right
              (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hXx hu) n)
              (Nat.cast_nonneg _)
        _ ≤ Real.exp (u * M) := Real.sum_le_exp_of_nonneg (mul_nonneg hu hM_nn) K
    · refine Filter.Eventually.of_forall fun x ↦ ?_
      rw [Real.exp_eq_exp_ℝ]
      exact (NormedSpace.expSeries_div_hasSum_exp (u * X x)).tendsto_sum_nat
  have hmono : Monotone fun K ↦ ∫ x : ℕ → Circle, F K x ∂TauCeti.haarProb (ℕ → Circle) := by
    intro K₁ K₂ hle
    dsimp only
    rw [hF_int K₁, hF_int K₂]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle) fun n _ _ ↦
      mul_nonneg (by positivity) (hX_mom n)
  rw [← hF_int N]
  exact ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨N, fun K hK ↦ hmono hK⟩)

/-- For any continuous `X : (ℕ → Circle) → ℝ` with all moments nonnegative, any `s : ℕ`, and any
`λ > 0`, `E[X^{2s}] ≤ ((2s)! / λ^{2s}) * E[exp(λ X)]`. -/
theorem integral_even_pow_le_factorial_div_pow_mul_exp {X : (ℕ → Circle) → ℝ}
    (hX_cont : Continuous X)
    (hX_mom : ∀ d : ℕ, 0 ≤ ∫ x : ℕ → Circle, (X x) ^ d ∂TauCeti.haarProb (ℕ → Circle))
    (s : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    ∫ x : ℕ → Circle, (X x) ^ (2 * s) ∂TauCeti.haarProb (ℕ → Circle) ≤
      (((2 * s).factorial : ℝ) / lam ^ (2 * s)) *
        ∫ x : ℕ → Circle, Real.exp (lam * X x) ∂TauCeti.haarProb (ℕ → Circle) := by
  have hsum := sum_moment_le_integral_exp hX_cont hX_mom hlam.le (2 * s + 1)
  have hsingle : (lam ^ (2 * s) / ((2 * s).factorial : ℝ)) *
      (∫ x : ℕ → Circle, (X x) ^ (2 * s) ∂TauCeti.haarProb (ℕ → Circle)) ≤
      ∑ n ∈ Finset.range (2 * s + 1), (lam ^ n / (n.factorial : ℝ)) *
        (∫ x : ℕ → Circle, (X x) ^ n ∂TauCeti.haarProb (ℕ → Circle)) :=
    Finset.single_le_sum
      (f := fun n ↦ (lam ^ n / (n.factorial : ℝ)) *
        (∫ x : ℕ → Circle, (X x) ^ n ∂TauCeti.haarProb (ℕ → Circle)))
      (fun n _ ↦ mul_nonneg (by positivity) (hX_mom n))
      (Finset.mem_range.mpr (Nat.lt_succ_self (2 * s)))
  have hle := hsingle.trans hsum
  have hfac_pos : (0 : ℝ) < ((2 * s).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hpow_pos : 0 < lam ^ (2 * s) := pow_pos hlam _
  have hmul := mul_le_mul_of_nonneg_left hle (div_nonneg hfac_pos.le hpow_pos.le)
  have hcancel : (((2 * s).factorial : ℝ) / lam ^ (2 * s)) *
      ((lam ^ (2 * s) / ((2 * s).factorial : ℝ)) *
        ∫ x : ℕ → Circle, (X x) ^ (2 * s) ∂TauCeti.haarProb (ℕ → Circle)) =
      ∫ x : ℕ → Circle, (X x) ^ (2 * s) ∂TauCeti.haarProb (ℕ → Circle) := by
    field_simp [hfac_pos.ne', hpow_pos.ne']
  linarith

private lemma poly_prod_dominated {N₁ N₂ : ℕ} {α₁ α₂ : ℕ → ℝ} {u₁ u₂ : ℝ}
    (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂)
    (h₁ : ∀ n < N₁, 0 ≤ α₁ n ∧ α₁ n ≤ u₁ ^ n / (n.factorial : ℝ))
    (h₂ : ∀ n < N₂, 0 ≤ α₂ n ∧ α₂ n ≤ u₂ ^ n / (n.factorial : ℝ)) :
    ∃ (β : ℕ → ℝ),
      (∀ n < N₁ + N₂, 0 ≤ β n ∧ β n ≤ (u₁ + u₂) ^ n / (n.factorial : ℝ)) ∧
      ∀ y : ℝ, (∑ i ∈ Finset.range N₁, α₁ i * y ^ i) * (∑ j ∈ Finset.range N₂, α₂ j * y ^ j) =
        ∑ n ∈ Finset.range (N₁ + N₂), β n * y ^ n := by
  classical
  let P := Finset.range N₁ ×ˢ Finset.range N₂
  let β : ℕ → ℝ := fun n ↦ ∑ p ∈ P.filter (fun p ↦ p.1 + p.2 = n), α₁ p.1 * α₂ p.2
  have hmaps : ∀ p ∈ P, p.1 + p.2 ∈ Finset.range (N₁ + N₂) := fun p hp ↦ by
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
    exact Finset.mem_range.mpr (Nat.add_lt_add (Finset.mem_range.mp h1) (Finset.mem_range.mp h2))
  refine ⟨β, fun n _ ↦ ⟨?_, ?_⟩, fun y ↦ ?_⟩
  · exact Finset.sum_nonneg fun p hp ↦ by
      have hpP := (Finset.mem_filter.mp hp).1
      exact mul_nonneg (h₁ p.1 (Finset.mem_range.mp (Finset.mem_product.mp hpP).1)).1
        (h₂ p.2 (Finset.mem_range.mp (Finset.mem_product.mp hpP).2)).1
  · have hsub : (P.filter (fun p ↦ p.1 + p.2 = n)) ⊆
        (Finset.range (n + 1)).image (fun i ↦ (i, n - i)) := fun p hp ↦ by
      have heq : p.1 + p.2 = n := (Finset.mem_filter.mp hp).2
      refine Finset.mem_image.mpr ⟨p.1, Finset.mem_range.mpr (by omega), ?_⟩
      ext
      · rfl
      · dsimp; omega
    have hbinom : ∑ i ∈ Finset.range (n + 1),
        (u₁ ^ i / (i.factorial : ℝ)) * (u₂ ^ (n - i) / ((n - i).factorial : ℝ)) =
        (u₁ + u₂) ^ n / (n.factorial : ℝ) := by
      have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      rw [eq_div_iff hfac_ne, add_pow, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hch : (n.factorial : ℝ) =
          (n.choose i : ℝ) * (i.factorial : ℝ) * ((n - i).factorial : ℝ) := by
        exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hi_le).symm
      have hi_ne : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
      have hni_ne : ((n - i).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
      rw [hch]; field_simp [hi_ne, hni_ne]
    calc β n
        ≤ ∑ p ∈ P.filter (fun p ↦ p.1 + p.2 = n),
            (u₁ ^ p.1 / (p.1.factorial : ℝ)) * (u₂ ^ p.2 / (p.2.factorial : ℝ)) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hpP := (Finset.mem_filter.mp hp).1
          have h1 := h₁ p.1 (Finset.mem_range.mp (Finset.mem_product.mp hpP).1)
          have h2 := h₂ p.2 (Finset.mem_range.mp (Finset.mem_product.mp hpP).2)
          exact mul_le_mul h1.2 h2.2 h2.1 (by positivity)
      _ ≤ ∑ p ∈ (Finset.range (n + 1)).image (fun i ↦ (i, n - i)),
            (u₁ ^ p.1 / (p.1.factorial : ℝ)) * (u₂ ^ p.2 / (p.2.factorial : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ = ∑ i ∈ Finset.range (n + 1),
            (u₁ ^ i / (i.factorial : ℝ)) * (u₂ ^ (n - i) / ((n - i).factorial : ℝ)) := by
          rw [Finset.sum_image (fun i₁ _ i₂ _ h ↦ congrArg Prod.fst h)]
      _ = (u₁ + u₂) ^ n / (n.factorial : ℝ) := hbinom
  · rw [Finset.sum_mul]
    have hprod : (∑ i ∈ Finset.range N₁, α₁ i * y ^ i * ∑ j ∈ Finset.range N₂, α₂ j * y ^ j) =
        ∑ p ∈ P, (α₁ p.1 * α₂ p.2) * y ^ (p.1 + p.2) := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [pow_add]; ring
    rw [hprod, ← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    dsimp only [β]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]

/-- Domination of `E[(truncExpReal r (c X))^2]` by `E[exp(2 c X)]` when all moments of `X`
are nonnegative and `c ≥ 0`. -/
theorem integral_truncExpReal_sq_le_exp {X : (ℕ → Circle) → ℝ} (hX_cont : Continuous X)
    (hX_mom : ∀ d : ℕ, 0 ≤ ∫ x : ℕ → Circle, (X x) ^ d ∂TauCeti.haarProb (ℕ → Circle))
    (r : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ∫ x : ℕ → Circle, (RiemannZeta.DerivativeMoments.truncExpReal r (c * X x)) ^ 2
      ∂TauCeti.haarProb (ℕ → Circle) ≤
      ∫ x : ℕ → Circle, Real.exp (2 * c * X x) ∂TauCeti.haarProb (ℕ → Circle) := by
  let α : ℕ → ℝ := fun n ↦ c ^ n / (n.factorial : ℝ)
  have hα : ∀ n < r + 1, 0 ≤ α n ∧ α n ≤ c ^ n / (n.factorial : ℝ) :=
    fun n _ ↦ ⟨by positivity, le_rfl⟩
  obtain ⟨β, hβ, hrep⟩ := poly_prod_dominated hc hc hα hα
  have hfun : (fun x : ℕ → Circle ↦
      (RiemannZeta.DerivativeMoments.truncExpReal r (c * X x)) ^ 2) =
      fun x : ℕ → Circle ↦ ∑ n ∈ Finset.range (r + 1 + (r + 1)), β n * (X x) ^ n := by
    ext x
    rw [sq, RiemannZeta.DerivativeMoments.truncExpReal_def]
    have htr : (∑ i ∈ Finset.range (r + 1), (c * X x) ^ i / (i.factorial : ℝ)) =
        ∑ i ∈ Finset.range (r + 1), α i * (X x) ^ i :=
      Finset.sum_congr rfl fun i _ ↦ by dsimp only [α]; rw [mul_pow]; ring
    rw [htr, hrep (X x)]
  rw [hfun, integral_finsetSum (f := fun n x ↦ β n * (X x) ^ n) _ fun n _ ↦
    integrable_of_continuous_haar (continuous_const.mul (hX_cont.pow n))]
  simp_rw [integral_const_mul]
  have hle : ∑ n ∈ Finset.range (r + 1 + (r + 1)),
      β n * (∫ x : ℕ → Circle, (X x) ^ n ∂TauCeti.haarProb (ℕ → Circle)) ≤
      ∑ n ∈ Finset.range (r + 1 + (r + 1)),
        ((2 * c) ^ n / (n.factorial : ℝ)) *
          (∫ x : ℕ → Circle, (X x) ^ n ∂TauCeti.haarProb (ℕ → Circle)) := by
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hbn := (hβ n (Finset.mem_range.mp hn)).2
    rw [show c + c = 2 * c by ring] at hbn
    exact mul_le_mul_of_nonneg_right hbn (hX_mom n)
  exact hle.trans (sum_moment_le_integral_exp hX_cont hX_mom (by positivity) _)

/-- Domination of `E[(truncExpReal r (c X))^4]` by `E[exp(4 c X)]` when all moments of `X`
are nonnegative and `c ≥ 0`. -/
theorem integral_truncExpReal_pow_four_le_exp {X : (ℕ → Circle) → ℝ} (hX_cont : Continuous X)
    (hX_mom : ∀ d : ℕ, 0 ≤ ∫ x : ℕ → Circle, (X x) ^ d ∂TauCeti.haarProb (ℕ → Circle))
    (r : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ∫ x : ℕ → Circle, (RiemannZeta.DerivativeMoments.truncExpReal r (c * X x)) ^ 4
      ∂TauCeti.haarProb (ℕ → Circle) ≤
      ∫ x : ℕ → Circle, Real.exp (4 * c * X x) ∂TauCeti.haarProb (ℕ → Circle) := by
  let α : ℕ → ℝ := fun n ↦ c ^ n / (n.factorial : ℝ)
  have hα : ∀ n < r + 1, 0 ≤ α n ∧ α n ≤ c ^ n / (n.factorial : ℝ) :=
    fun n _ ↦ ⟨by positivity, le_rfl⟩
  obtain ⟨β, hβ, hrep2⟩ := poly_prod_dominated hc hc hα hα
  obtain ⟨γ, hγ, hrep4⟩ := poly_prod_dominated (add_nonneg hc hc) (add_nonneg hc hc) hβ hβ
  have hfun : (fun x : ℕ → Circle ↦
      (RiemannZeta.DerivativeMoments.truncExpReal r (c * X x)) ^ 4) =
      fun x : ℕ → Circle ↦
        ∑ n ∈ Finset.range (r + 1 + (r + 1) + (r + 1 + (r + 1))), γ n * (X x) ^ n := by
    ext x
    have h4 : (RiemannZeta.DerivativeMoments.truncExpReal r (c * X x)) ^ 4 =
        ((RiemannZeta.DerivativeMoments.truncExpReal r (c * X x)) *
          RiemannZeta.DerivativeMoments.truncExpReal r (c * X x)) *
        ((RiemannZeta.DerivativeMoments.truncExpReal r (c * X x)) *
          RiemannZeta.DerivativeMoments.truncExpReal r (c * X x)) := by ring
    rw [h4, RiemannZeta.DerivativeMoments.truncExpReal_def]
    have htr : (∑ i ∈ Finset.range (r + 1), (c * X x) ^ i / (i.factorial : ℝ)) =
        ∑ i ∈ Finset.range (r + 1), α i * (X x) ^ i :=
      Finset.sum_congr rfl fun i _ ↦ by dsimp only [α]; rw [mul_pow]; ring
    rw [htr, hrep2 (X x), hrep4 (X x)]
  rw [hfun, integral_finsetSum (f := fun n x ↦ γ n * (X x) ^ n) _ fun n _ ↦
    integrable_of_continuous_haar (continuous_const.mul (hX_cont.pow n))]
  simp_rw [integral_const_mul]
  have hle : ∑ n ∈ Finset.range (r + 1 + (r + 1) + (r + 1 + (r + 1))),
      γ n * (∫ x : ℕ → Circle, (X x) ^ n ∂TauCeti.haarProb (ℕ → Circle)) ≤
      ∑ n ∈ Finset.range (r + 1 + (r + 1) + (r + 1 + (r + 1))),
        ((4 * c) ^ n / (n.factorial : ℝ)) *
          (∫ x : ℕ → Circle, (X x) ^ n ∂TauCeti.haarProb (ℕ → Circle)) := by
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hgn := (hγ n (Finset.mem_range.mp hn)).2
    rw [show c + c + (c + c) = 4 * c by ring] at hgn
    exact mul_le_mul_of_nonneg_right hgn (hX_mom n)
  exact hle.trans (sum_moment_le_integral_exp hX_cont hX_mom (by positivity) _)

/-! ## Section 4: Single-Coordinate Exponential and Block Moment Bounds -/

private lemma integral_circle_re_pow (n : ℕ) :
    ∫ w : Circle, ((w : ℂ).re) ^ n ∂TauCeti.haarProb Circle =
      if Even n then (n.choose (n / 2) : ℝ) / (2 : ℝ) ^ n else 0 := by
  have hexp : ∀ w : Circle, (((w : ℂ).re : ℝ) : ℂ) ^ n =
      ((1 / (2 : ℝ) ^ n : ℝ) : ℂ) *
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * (w : ℂ) ^ ((2 * (k : ℤ)) - (n : ℤ)) := by
    intro w
    have hinv : star (w : ℂ) = (w : ℂ) ^ (-1 : ℤ) := by
      rw [Complex.star_def, ← Circle.coe_inv_eq_conj, Circle.coe_inv, zpow_neg_one]
    have h1 : (((w : ℂ).re : ℝ) : ℂ) = (1 / 2 : ℂ) * ((w : ℂ) + (w : ℂ) ^ (-1 : ℤ)) := by
      rw [re_eq_half_add_star, hinv]; ring
    rw [h1, mul_pow, add_pow]
    have h2 : (1 / 2 : ℂ) ^ n = ((1 / (2 : ℝ) ^ n : ℝ) : ℂ) := by
      push_cast; rw [one_div, inv_pow, one_div]
    rw [h2]; congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpow : (w : ℂ) ^ k * ((w : ℂ) ^ (-1 : ℤ)) ^ (n - k) =
        (w : ℂ) ^ ((2 * (k : ℤ)) - (n : ℤ)) := by
      rw [← zpow_natCast (w : ℂ) k, ← zpow_natCast ((w : ℂ) ^ (-1 : ℤ)) (n - k),
        ← zpow_mul, ← zpow_add₀ (Circle.coe_ne_zero w)]
      congr 1; omega
    rw [← hpow]; ring
  have hcast : (∫ w : Circle, (((w : ℂ).re) ^ n : ℝ) ∂TauCeti.haarProb Circle) =
      (∫ w : Circle, (((w : ℂ).re : ℝ) : ℂ) ^ n ∂TauCeti.haarProb Circle).re := by
    have hof : (∫ w : Circle, (((w : ℂ).re : ℝ) : ℂ) ^ n ∂TauCeti.haarProb Circle) =
        ((∫ w : Circle, (((w : ℂ).re) ^ n : ℝ) ∂TauCeti.haarProb Circle : ℝ) : ℂ) := by
      simp_rw [← Complex.ofReal_pow]
      exact integral_ofReal
    rw [hof, Complex.ofReal_re]
  rw [hcast]
  simp_rw [hexp, integral_const_mul]
  have hint_k : ∀ k ∈ Finset.range (n + 1),
      Integrable (fun w : Circle ↦ (n.choose k : ℂ) * (w : ℂ) ^ ((2 * (k : ℤ)) - (n : ℤ)))
        (TauCeti.haarProb Circle) := fun k _ ↦
    (continuous_const.mul (continuous_circle_coe_zpow _)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum _ hint_k]
  simp_rw [integral_const_mul, Circle.integral_zpow_haarProb]
  split_ifs with heven
  · obtain ⟨m, rfl⟩ := heven
    have hhalf : (m + m) / 2 = m := by omega
    rw [hhalf, Finset.sum_eq_single m]
    · have hz : 2 * (m : ℤ) - ((m + m : ℕ) : ℤ) = 0 := by omega
      rw [ite_eq_left hz, mul_one, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
        Complex.ofReal_re]
      ring
    · intro k _ hne
      have hnz : 2 * (k : ℤ) - ((m + m : ℕ) : ℤ) ≠ 0 := by omega
      rw [ite_eq_right hnz, mul_zero]
    · intro habs; exact absurd (Finset.mem_range.mpr (by omega)) habs
  · have hzero : (∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) * if 2 * (k : ℤ) - (n : ℤ) = 0 then (1 : ℂ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hnz : 2 * (k : ℤ) - (n : ℤ) ≠ 0 := by
        intro h0
        apply heven
        refine ⟨k, ?_⟩
        omega
      simp [hnz]
    rw [hzero, mul_zero, Complex.zero_re]

/-- Exact Bessel upper bound on `Circle`: for EVERY `u : ℝ`,
`∫ w : Circle, Real.exp (u * (w : ℂ).re) ∂haarProb ≤ Real.exp (u ^ 2 / 4)`. -/
theorem integral_exp_circle_re_le (u : ℝ) :
    ∫ w : Circle, Real.exp (u * (w : ℂ).re) ∂TauCeti.haarProb Circle ≤ Real.exp (u ^ 2 / 4) := by
  let F : ℕ → Circle → ℝ := fun K w ↦ ∑ n ∈ Finset.range K, (u * (w : ℂ).re) ^ n / (n.factorial : ℝ)
  have htend : Filter.Tendsto (fun K ↦ ∫ w : Circle, F K w ∂TauCeti.haarProb Circle)
      Filter.atTop (𝓝 (∫ w : Circle, Real.exp (u * (w : ℂ).re) ∂TauCeti.haarProb Circle)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ Real.exp |u|)
      (fun K ↦ (continuous_finsetSum (Finset.range K) fun n _ ↦
        ((continuous_const.mul continuous_circle_re).pow n).div_const _).aestronglyMeasurable)
      (integrable_const _) ?_ ?_
    · intro K
      refine Filter.Eventually.of_forall fun w ↦ ?_
      rw [Real.norm_eq_abs]
      calc |F K w|
          ≤ ∑ n ∈ Finset.range K, |(u * (w : ℂ).re) ^ n / (n.factorial : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Finset.range K, |u| ^ n / (n.factorial : ℝ) := by
            refine Finset.sum_le_sum fun n _ ↦ ?_
            rw [abs_div, abs_pow, abs_mul, Nat.abs_cast]
            have hre : |(w : ℂ).re| ≤ 1 :=
              (Complex.abs_re_le_norm (w : ℂ)).trans_eq (Circle.norm_coe w)
            have hmul : |u| * |(w : ℂ).re| ≤ |u| := mul_le_of_le_one_right (abs_nonneg u) hre
            exact div_le_div_of_nonneg_right
              (pow_le_pow_left₀ (by positivity) hmul n) (Nat.cast_nonneg _)
        _ ≤ Real.exp |u| := Real.sum_le_exp_of_nonneg (abs_nonneg u) K
    · refine Filter.Eventually.of_forall fun w ↦ ?_
      rw [Real.exp_eq_exp_ℝ]
      exact (NormedSpace.expSeries_div_hasSum_exp (u * (w : ℂ).re)).tendsto_sum_nat
  refine le_of_tendsto htend (Filter.Eventually.of_forall fun K ↦ ?_)
  dsimp only [F]
  rw [integral_finsetSum (f := fun n (w : Circle) ↦ (u * (w : ℂ).re) ^ n / (n.factorial : ℝ)) _
    fun n _ ↦ integrable_of_continuous_haar
      (((continuous_const.mul continuous_circle_re).pow n).div_const _)]
  have hterm : ∀ n ∈ Finset.range K,
      ∫ w : Circle, (u * (w : ℂ).re) ^ n / (n.factorial : ℝ) ∂TauCeti.haarProb Circle =
        if Even n then (u ^ 2 / 4) ^ (n / 2) / (((n / 2).factorial : ℝ) ^ 2) else 0 := fun n _ ↦ by
    have hpull : (fun w : Circle ↦ (u * (w : ℂ).re) ^ n / (n.factorial : ℝ)) =
        fun w : Circle ↦ (u ^ n / (n.factorial : ℝ)) * ((w : ℂ).re) ^ n :=
      funext fun w ↦ by rw [mul_pow]; ring
    rw [hpull, integral_const_mul, integral_circle_re_pow n]
    split_ifs with heven
    · obtain ⟨m, rfl⟩ := heven
      rw [show (m + m) / 2 = m by omega, show m + m = 2 * m by omega]
      have hch : ((2 * m).choose m : ℝ) * (m.factorial : ℝ) * (m.factorial : ℝ) =
          ((2 * m).factorial : ℝ) := by
        have hnat := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
        rw [show 2 * m - m = m by omega] at hnat
        exact_mod_cast hnat
      have hch_ne : ((2 * m).choose m : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hpow_2 : (2 : ℝ) ^ (2 * m) = (4 : ℝ) ^ m := by rw [pow_mul]; norm_num
      rw [pow_mul, hpow_2, div_pow, ← hch]; field_simp [hm_ne, hch_ne]
    · simp
  rw [Finset.sum_congr rfl hterm]
  have hsub : (Finset.range K).filter Even ⊆ (Finset.range K).image (fun m ↦ 2 * m) := fun n hn ↦ by
    obtain ⟨hnK, ⟨m, rfl⟩⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (by have := Finset.mem_range.mp hnK; omega),
      by omega⟩
  calc ∑ n ∈ Finset.range K,
        (if Even n then (u ^ 2 / 4) ^ (n / 2) / (((n / 2).factorial : ℝ) ^ 2) else 0)
      = ∑ n ∈ (Finset.range K).filter Even,
          (u ^ 2 / 4) ^ (n / 2) / (((n / 2).factorial : ℝ) ^ 2) := (Finset.sum_filter _ _).symm
    _ ≤ ∑ n ∈ (Finset.range K).image (fun m ↦ 2 * m),
          (u ^ 2 / 4) ^ (n / 2) / (((n / 2).factorial : ℝ) ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ = ∑ m ∈ Finset.range K, (u ^ 2 / 4) ^ m / ((m.factorial : ℝ) ^ 2) := by
        rw [Finset.sum_image (fun x _ y _ h ↦ by omega)]
        exact Finset.sum_congr rfl fun m _ ↦ by rw [show (2 * m) / 2 = m by omega]
    _ ≤ ∑ m ∈ Finset.range K, (u ^ 2 / 4) ^ m / (m.factorial : ℝ) := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        have hm1 : (1 : ℝ) ≤ (m.factorial : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos m)
        have hsq : (m.factorial : ℝ) ≤ (m.factorial : ℝ) ^ 2 := by nlinarith
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
    _ ≤ Real.exp (u ^ 2 / 4) := Real.sum_le_exp_of_nonneg (by positivity) K

/-- Exponential moment bound for a prime-only Steinhaus sum:
`E[exp(u * ∑_{p ∈ P} a_p Re(χ_p))] ≤ exp((u^2 / 4) * ∑_{p ∈ P} a_p^2)`. -/
theorem integral_exp_prime_sum_le {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (a : ℕ → ℝ) (u : ℝ) :
    ∫ x : ℕ → Circle,
      Real.exp (u * ∑ p ∈ P, a p * (SteinhausMultiplicative.steinhausChar p x : ℂ).re)
      ∂TauCeti.haarProb (ℕ → Circle) ≤
      Real.exp ((u ^ 2 / 4) * ∑ p ∈ P, (a p) ^ 2) := by
  have hfact := integral_exp_prime_sq_sum_eq_prod hP a (fun _ ↦ 0) u
  simp only [zero_mul, add_zero] at hfact
  rw [hfact, Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun p _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le) fun p _ ↦ ?_
  have hmul : (fun w : Circle ↦ Real.exp (u * (a p * (w : ℂ).re))) =
      fun w : Circle ↦ Real.exp ((u * a p) * (w : ℂ).re) := funext fun w ↦ by ring_nf
  rw [hmul]
  exact (integral_exp_circle_re_le (u * a p)).trans_eq (by congr 1; ring)

private lemma factorial_le_exp_mul_pow_sm {n : ℕ} (hn : 1 ≤ n) :
    (n.factorial : ℝ) ≤ Real.exp 1 * (n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero =>
    simp only [zero_add, Nat.factorial_one, Nat.cast_one, pow_one, mul_one]
    rw [mul_div_cancel₀ _ (Real.exp_pos 1).ne']
  | succ k ih =>
    have ihk := ih (by omega : 1 ≤ k + 1)
    set x : ℝ := ((k + 1 : ℕ) : ℝ)
    have hx_pos : 0 < x := by positivity
    have hx1_pos : 0 < x + 1 := by positivity
    have hexp_step : Real.exp 1 ≤ ((x + 1) / x) ^ (k + 2) := by
      have h1 : x / (x + 1) ≤ Real.exp (-1 / (x + 1)) := by
        have h := Real.add_one_le_exp (-1 / (x + 1))
        have heq : -1 / (x + 1) + 1 = x / (x + 1) := by field_simp [hx1_pos.ne']; ring
        linarith
      have h2 : Real.exp (1 / (x + 1)) ≤ (x + 1) / x := by
        rw [neg_div, Real.exp_neg] at h1
        rw [le_div_iff₀ hx_pos]
        have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg (1 / (x + 1)))
        rw [mul_inv_cancel₀ (Real.exp_pos _).ne'] at hmul
        have hmul2 := mul_le_mul_of_nonneg_right hmul hx1_pos.le
        have heq : Real.exp (1 / (x + 1)) * (x / (x + 1)) * (x + 1) =
            Real.exp (1 / (x + 1)) * x := by field_simp [hx1_pos.ne']
        linarith
      have hpow := pow_le_pow_left₀ (Real.exp_nonneg _) h2 (k + 2)
      rwa [← Real.exp_natCast_mul, show ((k + 2 : ℕ) : ℝ) * (1 / (x + 1)) = 1 by
        have hx_eq : ((k + 2 : ℕ) : ℝ) = x + 1 := by dsimp only [x]; push_cast; ring
        rw [hx_eq, mul_one_div_cancel hx1_pos.ne']] at hpow
    have hstep_pow : x * (x / Real.exp 1) ^ (k + 1) ≤ ((x + 1) / Real.exp 1) ^ (k + 2) := by
      rw [div_pow, div_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul := mul_le_mul_of_nonneg_right hexp_step (pow_nonneg hx_pos.le (k + 2))
      have hcancel : ((x + 1) / x) ^ (k + 2) * x ^ (k + 2) = (x + 1) ^ (k + 2) := by
        rw [← mul_pow, div_mul_cancel₀ _ hx_pos.ne']
      rw [hcancel] at hmul
      calc x * x ^ (k + 1) * (Real.exp 1) ^ (k + 2)
          = (Real.exp 1 * x ^ (k + 2)) * (Real.exp 1) ^ (k + 1) := by
            rw [pow_succ, pow_succ]; ring
        _ ≤ (x + 1) ^ (k + 2) * (Real.exp 1) ^ (k + 1) :=
            mul_le_mul_of_nonneg_right hmul (by positivity)
    have hcast_succ : ((k + 1 + 1 : ℕ) : ℝ) = x + 1 := by dsimp only [x]; push_cast; ring
    rw [Nat.factorial_succ, Nat.cast_mul, hcast_succ]
    calc (x + 1) * ((k + 1).factorial : ℝ)
        ≤ (x + 1) * (Real.exp 1 * x * (x / Real.exp 1) ^ (k + 1)) :=
          mul_le_mul_of_nonneg_left ihk hx1_pos.le
      _ = Real.exp 1 * (x + 1) * (x * (x / Real.exp 1) ^ (k + 1)) := by ring
      _ ≤ Real.exp 1 * (x + 1) * ((x + 1) / Real.exp 1) ^ (k + 2) :=
          mul_le_mul_of_nonneg_left hstep_pow (by positivity)

/-- Sub-Gaussian `2s`-th moment bound for a prime-only Steinhaus sum: if `∑_{p ∈ P} a_p^2 ≤ V`
with `V > 0` and `1 ≤ s`, then
`E[(∑_{p ∈ P} a_p Re(χ_p))^{2s}] ≤ 2 * exp 1 * s * (s * V / exp 1) ^ s`. -/
theorem integral_prime_sum_even_pow_le {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {a : ℕ → ℝ} (ha : ∀ p ∈ P, 0 ≤ a p) {V : ℝ} (hV_pos : 0 < V)
    (hV : ∑ p ∈ P, (a p) ^ 2 ≤ V) {s : ℕ} (hs : 1 ≤ s) :
    ∫ x : ℕ → Circle,
      (∑ p ∈ P, a p * (SteinhausMultiplicative.steinhausChar p x : ℂ).re) ^ (2 * s)
      ∂TauCeti.haarProb (ℕ → Circle) ≤
      2 * Real.exp 1 * (s : ℝ) * ((s : ℝ) * V / Real.exp 1) ^ s := by
  let X : (ℕ → Circle) → ℝ := fun x ↦
    ∑ p ∈ P, a p * (SteinhausMultiplicative.steinhausChar p x : ℂ).re
  have hX_cont : Continuous X := continuous_finsetSum P fun p hp ↦ by
    have heq : (fun x : ℕ → Circle ↦ a p * (SteinhausMultiplicative.steinhausChar p x : ℂ).re) =
        fun x : ℕ → Circle ↦ a p * (x (Nat.count Nat.Prime p) : ℂ).re :=
      funext fun x ↦ by rw [steinhausChar_prime_eq_coord (hP p hp) x]
    rw [heq]
    exact continuous_const.mul
      (continuous_circle_re.comp (continuous_apply (Nat.count Nat.Prime p)))
  have hX_mom : ∀ d : ℕ,
      0 ≤ ∫ x : ℕ → Circle, (X x) ^ d ∂TauCeti.haarProb (ℕ → Circle) := fun d ↦ by
    simpa only [X, zero_mul, add_zero] using
      integral_prime_sq_sum_pow_nonneg hP ha (fun _ _ ↦ le_rfl) d
  set lam : ℝ := Real.sqrt (4 * (s : ℝ) / V)
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (by positivity)
  have hlam_sq : lam ^ 2 = 4 * (s : ℝ) / V := Real.sq_sqrt (by positivity)
  have hstep1 := integral_even_pow_le_factorial_div_pow_mul_exp hX_cont hX_mom s hlam_pos
  have hexp_le : ∫ x : ℕ → Circle, Real.exp (lam * X x) ∂TauCeti.haarProb (ℕ → Circle) ≤
      Real.exp (s : ℝ) := by
    calc ∫ x : ℕ → Circle, Real.exp (lam * X x) ∂TauCeti.haarProb (ℕ → Circle)
        ≤ Real.exp ((lam ^ 2 / 4) * ∑ p ∈ P, (a p) ^ 2) := integral_exp_prime_sum_le hP a lam
      _ ≤ Real.exp ((lam ^ 2 / 4) * V) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hV (by positivity))
      _ = Real.exp (s : ℝ) := by
          congr 1; rw [hlam_sq]; field_simp [hV_pos.ne']
  have hfac := factorial_le_exp_mul_pow_sm (show 1 ≤ 2 * s by omega)
  have hlam_2s : lam ^ (2 * s) = (4 * (s : ℝ) / V) ^ s := by
    rw [pow_mul, hlam_sq]
  have hexp_s : Real.exp (s : ℝ) = (Real.exp 1) ^ s := by
    rw [← Real.exp_natCast_mul, mul_one]
  calc ∫ x : ℕ → Circle, (X x) ^ (2 * s) ∂TauCeti.haarProb (ℕ → Circle)
      ≤ (((2 * s).factorial : ℝ) / lam ^ (2 * s)) * Real.exp (s : ℝ) :=
        hstep1.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))
    _ ≤ ((Real.exp 1 * ((2 * s : ℕ) : ℝ) * (((2 * s : ℕ) : ℝ) / Real.exp 1) ^ (2 * s)) /
          (4 * (s : ℝ) / V) ^ s) * (Real.exp 1) ^ s := by
        rw [hlam_2s, hexp_s]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right hfac (by positivity)) (by positivity)
    _ = 2 * Real.exp 1 * (s : ℝ) * ((s : ℝ) * V / Real.exp 1) ^ s := by
        have h2s : ((2 * s : ℕ) : ℝ) = 2 * (s : ℝ) := by push_cast; ring
        rw [h2s, pow_mul, div_pow, div_pow, div_pow, div_pow]
        have hbase : (((2 * (s : ℝ)) ^ 2) ^ s / ((Real.exp 1) ^ 2) ^ s) /
            ((4 * (s : ℝ)) ^ s / V ^ s) * (Real.exp 1) ^ s =
            ((s : ℝ) * V) ^ s / (Real.exp 1) ^ s := by
          have h1 : ((2 * (s : ℝ)) ^ 2) ^ s = (4 * (s : ℝ)) ^ s * (s : ℝ) ^ s := by
            rw [← mul_pow]; congr 1; ring
          have h2 : ((Real.exp 1) ^ 2) ^ s = (Real.exp 1) ^ s * (Real.exp 1) ^ s := by
            rw [← mul_pow, sq]
          rw [h1, h2, mul_pow]
          have hne_e : (Real.exp 1) ^ s ≠ 0 := pow_ne_zero s (Real.exp_pos 1).ne'
          have hne_4s : (4 * (s : ℝ)) ^ s ≠ 0 := pow_ne_zero s (by positivity)
          have hne_V : V ^ s ≠ 0 := pow_ne_zero s hV_pos.ne'
          field_simp [hne_e, hne_4s, hne_V]
          ring
        calc Real.exp 1 * (2 * (s : ℝ)) * (((2 * (s : ℝ)) ^ 2) ^ s / ((Real.exp 1) ^ 2) ^ s) /
              ((4 * (s : ℝ)) ^ s / V ^ s) * (Real.exp 1) ^ s
            = 2 * Real.exp 1 * (s : ℝ) *
                ((((2 * (s : ℝ)) ^ 2) ^ s / ((Real.exp 1) ^ 2) ^ s) /
                  ((4 * (s : ℝ)) ^ s / V ^ s) * (Real.exp 1) ^ s) := by ring
          _ = 2 * Real.exp 1 * (s : ℝ) * (((s : ℝ) * V) ^ s / (Real.exp 1) ^ s) := by rw [hbase]

private lemma real_exp_le_quad_add_cube {x : ℝ} (hx : |x| ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 + |x| ^ 3 := by
  have h1 := Real.exp_bound hx (show 0 < (3 : ℕ) by decide)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero] at h1
  simp only [zero_add, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
    Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at h1
  have hrem : |x| ^ 3 * ((3 : ℕ).succ / ((3 : ℕ).factorial * (3 : ℕ))) ≤ |x| ^ 3 := by
    have hcoeff : ((3 : ℕ).succ : ℝ) / (((3 : ℕ).factorial : ℝ) * (3 : ℕ)) ≤ 1 := by
      simp [Nat.factorial]; norm_num
    exact mul_le_of_le_one_right (by positivity) hcoeff
  linarith [(abs_le.mp h1).2]

private lemma integral_circle_re_add_sq_exp_le {u a b : ℝ} (hu : 0 ≤ u) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hsmall : u * (a + b) ≤ 1) :
    ∫ w : Circle, Real.exp (u * (a * (w : ℂ).re + b * ((w : ℂ) ^ 2).re))
      ∂TauCeti.haarProb Circle ≤
      Real.exp (u ^ 2 * a ^ 2 / 4 + u ^ 2 * b ^ 2 / 4 + u ^ 3 * (a + b) ^ 3) := by
  let X : Circle → ℝ := fun w ↦ u * (a * (w : ℂ).re + b * ((w : ℂ) ^ 2).re)
  have hX_cont : Continuous X :=
    continuous_const.mul ((continuous_const.mul continuous_circle_re).add
      (continuous_const.mul continuous_circle_sq_re))
  have hX_abs : ∀ w : Circle, |X w| ≤ u * (a + b) := fun w ↦ by
    dsimp only [X]
    rw [abs_mul, abs_of_nonneg hu]
    refine mul_le_mul_of_nonneg_left ?_ hu
    have h1 : |(w : ℂ).re| ≤ 1 := (Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe w)
    have h2 : |((w : ℂ) ^ 2).re| ≤ 1 := by
      refine (Complex.abs_re_le_norm _).trans_eq ?_
      rw [norm_pow, Circle.norm_coe, one_pow]
    calc |a * (w : ℂ).re + b * ((w : ℂ) ^ 2).re|
        ≤ |a * (w : ℂ).re| + |b * ((w : ℂ) ^ 2).re| := abs_add_le _ _
      _ = a * |(w : ℂ).re| + b * |((w : ℂ) ^ 2).re| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left h1 ha)
          (mul_le_mul_of_nonneg_left h2 hb)
      _ = a + b := by ring
  have hpt : ∀ w : Circle,
      Real.exp (X w) ≤ 1 + X w + (X w) ^ 2 / 2 + (u * (a + b)) ^ 3 := fun w ↦ by
    have hle1 := real_exp_le_quad_add_cube ((hX_abs w).trans hsmall)
    have hcub : |X w| ^ 3 ≤ (u * (a + b)) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) (hX_abs w) 3
    linarith
  have hint_re : ∫ w : Circle, (w : ℂ).re ∂TauCeti.haarProb Circle = 0 := by
    simpa using integral_circle_re_pow 1
  have hint_sq_re : ∫ w : Circle, ((w : ℂ) ^ 2).re ∂TauCeti.haarProb Circle = 0 := by
    have hcast : (∫ w : Circle, ((w : ℂ) ^ 2).re ∂TauCeti.haarProb Circle) =
        (∫ w : Circle, (w : ℂ) ^ (2 : ℤ) ∂TauCeti.haarProb Circle).re := by
      have h1 : Integrable (fun w : Circle ↦ (w : ℂ) ^ (2 : ℤ)) (TauCeti.haarProb Circle) :=
        (continuous_circle_coe_zpow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      simpa [zpow_two] using Complex.reCLM.integral_comp_comm h1
    rw [hcast, Circle.integral_zpow_haarProb]; simp
  have hint_X : ∫ w : Circle, X w ∂TauCeti.haarProb Circle = 0 := by
    dsimp only [X]
    have h1 : Integrable (fun w : Circle ↦ a * (w : ℂ).re) (TauCeti.haarProb Circle) :=
      integrable_of_continuous_haar (continuous_const.mul continuous_circle_re)
    have h2 : Integrable (fun w : Circle ↦ b * ((w : ℂ) ^ 2).re) (TauCeti.haarProb Circle) :=
      integrable_of_continuous_haar (continuous_const.mul continuous_circle_sq_re)
    rw [integral_const_mul, integral_add h1 h2, integral_const_mul, integral_const_mul,
      hint_re, hint_sq_re]
    ring
  have hint_re_sq : ∫ w : Circle, ((w : ℂ).re) ^ 2 ∂TauCeti.haarProb Circle = 1 / 2 := by
    simpa [Nat.choose] using (integral_circle_re_pow 2).trans (by norm_num)
  have hcz_int : ∀ (c : ℂ) (k : ℤ),
      Integrable (fun w : Circle ↦ c * (w : ℂ) ^ k) (TauCeti.haarProb Circle) := fun c k ↦
    (continuous_const.mul (continuous_circle_coe_zpow k)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_sq_re_sq : ∫ w : Circle, (((w : ℂ) ^ 2).re) ^ 2 ∂TauCeti.haarProb Circle = 1 / 2 := by
    have hexp : ∀ w : Circle, ((((w : ℂ) ^ 2).re : ℝ) : ℂ) ^ 2 =
        (1 / 4 : ℂ) * (w : ℂ) ^ (4 : ℤ) + (1 / 2 : ℂ) * (w : ℂ) ^ (0 : ℤ) +
        (1 / 4 : ℂ) * (w : ℂ) ^ (-4 : ℤ) := fun w ↦ by
      rw [re_eq_half_add_star, star_circle_sq w]
      have hz2 : (w : ℂ) ^ 2 = (w : ℂ) ^ (2 : ℤ) := (zpow_natCast (w : ℂ) 2).symm
      rw [hz2]
      have h4 : (w : ℂ) ^ (2 : ℤ) * (w : ℂ) ^ (2 : ℤ) = (w : ℂ) ^ (4 : ℤ) := by
        rw [← zpow_add₀ (Circle.coe_ne_zero w)]; norm_num
      have hm4 : (w : ℂ) ^ (-2 : ℤ) * (w : ℂ) ^ (-2 : ℤ) = (w : ℂ) ^ (-4 : ℤ) := by
        rw [← zpow_add₀ (Circle.coe_ne_zero w)]; norm_num
      have h0 : (w : ℂ) ^ (2 : ℤ) * (w : ℂ) ^ (-2 : ℤ) = (w : ℂ) ^ (0 : ℤ) := by
        rw [← zpow_add₀ (Circle.coe_ne_zero w)]; norm_num
      calc ((1 / 2 : ℂ) * (w : ℂ) ^ (2 : ℤ) + (1 / 2 : ℂ) * (w : ℂ) ^ (-2 : ℤ)) ^ 2
          = (1 / 4 : ℂ) * ((w : ℂ) ^ (2 : ℤ) * (w : ℂ) ^ (2 : ℤ)) +
            (1 / 2 : ℂ) * ((w : ℂ) ^ (2 : ℤ) * (w : ℂ) ^ (-2 : ℤ)) +
            (1 / 4 : ℂ) * ((w : ℂ) ^ (-2 : ℤ) * (w : ℂ) ^ (-2 : ℤ)) := by ring
        _ = (1 / 4 : ℂ) * (w : ℂ) ^ (4 : ℤ) + (1 / 2 : ℂ) * (w : ℂ) ^ (0 : ℤ) +
            (1 / 4 : ℂ) * (w : ℂ) ^ (-4 : ℤ) := by rw [h4, h0, hm4]
    have hcast : (∫ w : Circle, (((w : ℂ) ^ 2).re) ^ 2 ∂TauCeti.haarProb Circle) =
        (∫ w : Circle, ((((w : ℂ) ^ 2).re : ℝ) : ℂ) ^ 2 ∂TauCeti.haarProb Circle).re := by
      have hof : (∫ w : Circle, ((((w : ℂ) ^ 2).re : ℝ) : ℂ) ^ 2 ∂TauCeti.haarProb Circle) =
          ((∫ w : Circle, (((w : ℂ) ^ 2).re) ^ 2 ∂TauCeti.haarProb Circle : ℝ) : ℂ) := by
        simp_rw [← Complex.ofReal_pow]; exact integral_ofReal
      rw [hof, Complex.ofReal_re]
    have h12 : Integrable (fun w : Circle ↦
        (1 / 4 : ℂ) * (w : ℂ) ^ (4 : ℤ) + (1 / 2 : ℂ) * (w : ℂ) ^ (0 : ℤ))
        (TauCeti.haarProb Circle) :=
      ((continuous_const.mul (continuous_circle_coe_zpow 4)).add
        (continuous_const.mul (continuous_circle_coe_zpow 0))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [hcast]
    simp_rw [hexp]
    rw [integral_add h12 (hcz_int (1 / 4) (-4)),
      integral_add (hcz_int (1 / 4) 4) (hcz_int (1 / 2) 0),
      integral_const_mul, integral_const_mul, integral_const_mul,
      Circle.integral_zpow_haarProb, Circle.integral_zpow_haarProb, Circle.integral_zpow_haarProb]
    norm_num
  have hint_cross : ∫ w : Circle, (w : ℂ).re * ((w : ℂ) ^ 2).re ∂TauCeti.haarProb Circle = 0 := by
    have hexp : ∀ w : Circle, ((((w : ℂ).re * ((w : ℂ) ^ 2).re : ℝ) : ℂ)) =
        (1 / 4 : ℂ) * (w : ℂ) ^ (3 : ℤ) + (1 / 4 : ℂ) * (w : ℂ) ^ (-1 : ℤ) +
        (1 / 4 : ℂ) * (w : ℂ) ^ (1 : ℤ) + (1 / 4 : ℂ) * (w : ℂ) ^ (-3 : ℤ) := fun w ↦ by
      have hinv1 : star (w : ℂ) = (w : ℂ) ^ (-1 : ℤ) := by
        rw [Complex.star_def, ← Circle.coe_inv_eq_conj, Circle.coe_inv, zpow_neg_one]
      rw [Complex.ofReal_mul, re_eq_half_add_star (w : ℂ), re_eq_half_add_star ((w : ℂ) ^ 2),
        hinv1, star_circle_sq w]
      have hz2 : (w : ℂ) ^ 2 = (w : ℂ) ^ (2 : ℤ) := (zpow_natCast (w : ℂ) 2).symm
      rw [hz2]
      have h3 : (w : ℂ) * (w : ℂ) ^ (2 : ℤ) = (w : ℂ) ^ (3 : ℤ) := by
        rw [← zpow_one_add₀ (Circle.coe_ne_zero w)]; norm_num
      have hm1 : (w : ℂ) * (w : ℂ) ^ (-2 : ℤ) = (w : ℂ) ^ (-1 : ℤ) := by
        rw [← zpow_one_add₀ (Circle.coe_ne_zero w)]; norm_num
      have hp1 : (w : ℂ) ^ (-1 : ℤ) * (w : ℂ) ^ (2 : ℤ) = (w : ℂ) ^ (1 : ℤ) := by
        rw [← zpow_add₀ (Circle.coe_ne_zero w)]; norm_num
      have hm3 : (w : ℂ) ^ (-1 : ℤ) * (w : ℂ) ^ (-2 : ℤ) = (w : ℂ) ^ (-3 : ℤ) := by
        rw [← zpow_add₀ (Circle.coe_ne_zero w)]; norm_num
      calc ((1 / 2 : ℂ) * (w : ℂ) + (1 / 2 : ℂ) * (w : ℂ) ^ (-1 : ℤ)) *
            ((1 / 2 : ℂ) * (w : ℂ) ^ (2 : ℤ) + (1 / 2 : ℂ) * (w : ℂ) ^ (-2 : ℤ))
          = (1 / 4 : ℂ) * ((w : ℂ) * (w : ℂ) ^ (2 : ℤ)) +
            (1 / 4 : ℂ) * ((w : ℂ) * (w : ℂ) ^ (-2 : ℤ)) +
            (1 / 4 : ℂ) * ((w : ℂ) ^ (-1 : ℤ) * (w : ℂ) ^ (2 : ℤ)) +
            (1 / 4 : ℂ) * ((w : ℂ) ^ (-1 : ℤ) * (w : ℂ) ^ (-2 : ℤ)) := by ring
        _ = (1 / 4 : ℂ) * (w : ℂ) ^ (3 : ℤ) + (1 / 4 : ℂ) * (w : ℂ) ^ (-1 : ℤ) +
            (1 / 4 : ℂ) * (w : ℂ) ^ (1 : ℤ) + (1 / 4 : ℂ) * (w : ℂ) ^ (-3 : ℤ) := by
          rw [h3, hm1, hp1, hm3]
    have hcast : (∫ w : Circle, (w : ℂ).re * ((w : ℂ) ^ 2).re ∂TauCeti.haarProb Circle) =
        (∫ w : Circle, (((w : ℂ).re * ((w : ℂ) ^ 2).re : ℝ) : ℂ)
          ∂TauCeti.haarProb Circle).re := by
      have hof : (∫ w : Circle, (((w : ℂ).re * ((w : ℂ) ^ 2).re : ℝ) : ℂ)
          ∂TauCeti.haarProb Circle) =
          ((∫ w : Circle, (w : ℂ).re * ((w : ℂ) ^ 2).re ∂TauCeti.haarProb Circle : ℝ) : ℂ) :=
        integral_ofReal
      rw [hof, Complex.ofReal_re]
    have h12 : Integrable (fun w : Circle ↦
        (1 / 4 : ℂ) * (w : ℂ) ^ (3 : ℤ) + (1 / 4 : ℂ) * (w : ℂ) ^ (-1 : ℤ))
        (TauCeti.haarProb Circle) :=
      ((continuous_const.mul (continuous_circle_coe_zpow 3)).add
        (continuous_const.mul (continuous_circle_coe_zpow (-1)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h123 : Integrable (fun w : Circle ↦
        (1 / 4 : ℂ) * (w : ℂ) ^ (3 : ℤ) + (1 / 4 : ℂ) * (w : ℂ) ^ (-1 : ℤ) +
        (1 / 4 : ℂ) * (w : ℂ) ^ (1 : ℤ))
        (TauCeti.haarProb Circle) :=
      (((continuous_const.mul (continuous_circle_coe_zpow 3)).add
        (continuous_const.mul (continuous_circle_coe_zpow (-1)))).add
        (continuous_const.mul (continuous_circle_coe_zpow 1))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [hcast]
    simp_rw [hexp]
    rw [integral_add h123 (hcz_int (1 / 4) (-3)),
      integral_add h12 (hcz_int (1 / 4) 1),
      integral_add (hcz_int (1 / 4) 3) (hcz_int (1 / 4) (-1)),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      Circle.integral_zpow_haarProb, Circle.integral_zpow_haarProb,
      Circle.integral_zpow_haarProb, Circle.integral_zpow_haarProb]
    norm_num
  have hint_X2 : ∫ w : Circle, (X w) ^ 2 ∂TauCeti.haarProb Circle =
      u ^ 2 * (a ^ 2 / 2 + b ^ 2 / 2) := by
    have hfun : (fun w : Circle ↦ (X w) ^ 2) = fun w : Circle ↦
        (u ^ 2 * a ^ 2) * ((w : ℂ).re) ^ 2 + (2 * u ^ 2 * a * b) * ((w : ℂ).re * ((w : ℂ) ^ 2).re) +
        (u ^ 2 * b ^ 2) * (((w : ℂ) ^ 2).re) ^ 2 := funext fun w ↦ by dsimp only [X]; ring
    have hi1 : Integrable (fun w : Circle ↦ (u ^ 2 * a ^ 2) * ((w : ℂ).re) ^ 2)
        (TauCeti.haarProb Circle) :=
      integrable_of_continuous_haar (continuous_const.mul (continuous_circle_re.pow 2))
    have hi2 : Integrable (fun w : Circle ↦ (2 * u ^ 2 * a * b) * ((w : ℂ).re * ((w : ℂ) ^ 2).re))
        (TauCeti.haarProb Circle) :=
      integrable_of_continuous_haar
        (continuous_const.mul (continuous_circle_re.mul continuous_circle_sq_re))
    have hi3 : Integrable (fun w : Circle ↦ (u ^ 2 * b ^ 2) * (((w : ℂ) ^ 2).re) ^ 2)
        (TauCeti.haarProb Circle) :=
      integrable_of_continuous_haar (continuous_const.mul (continuous_circle_sq_re.pow 2))
    have hi12 : Integrable (fun w : Circle ↦
        (u ^ 2 * a ^ 2) * ((w : ℂ).re) ^ 2 + (2 * u ^ 2 * a * b) * ((w : ℂ).re * ((w : ℂ) ^ 2).re))
        (TauCeti.haarProb Circle) :=
      integrable_of_continuous_haar
        ((continuous_const.mul (continuous_circle_re.pow 2)).add
          (continuous_const.mul (continuous_circle_re.mul continuous_circle_sq_re)))
    rw [hfun, integral_add hi12 hi3, integral_add hi1 hi2,
      integral_const_mul, integral_const_mul, integral_const_mul,
      hint_re_sq, hint_cross, hint_sq_re_sq]
    ring
  have hint_le : ∫ w : Circle, Real.exp (X w) ∂TauCeti.haarProb Circle ≤
      1 + (u ^ 2 * a ^ 2 / 4 + u ^ 2 * b ^ 2 / 4 + u ^ 3 * (a + b) ^ 3) := by
    calc ∫ w : Circle, Real.exp (X w) ∂TauCeti.haarProb Circle
        ≤ ∫ w : Circle, (1 + X w + (X w) ^ 2 / 2 + (u * (a + b)) ^ 3) ∂TauCeti.haarProb Circle :=
          integral_mono (integrable_of_continuous_haar (Real.continuous_exp.comp hX_cont))
            (integrable_of_continuous_haar
              (((continuous_const.add hX_cont).add ((hX_cont.pow 2).div_const 2)).add
                continuous_const))
            hpt
      _ = (∫ _ : Circle, (1 : ℝ) ∂TauCeti.haarProb Circle) +
          (∫ w : Circle, X w ∂TauCeti.haarProb Circle) +
          (∫ w : Circle, (X w) ^ 2 ∂TauCeti.haarProb Circle) / 2 +
          (∫ _ : Circle, (u * (a + b)) ^ 3 ∂TauCeti.haarProb Circle) := by
          have hi1 : Integrable (fun _ : Circle ↦ (1 : ℝ)) (TauCeti.haarProb Circle) :=
            integrable_const _
          have hiX : Integrable X (TauCeti.haarProb Circle) :=
            integrable_of_continuous_haar hX_cont
          have hi1X : Integrable (fun w : Circle ↦ (1 : ℝ) + X w) (TauCeti.haarProb Circle) :=
            integrable_of_continuous_haar (continuous_const.add hX_cont)
          have hiX2 : Integrable (fun w : Circle ↦ (X w) ^ 2 / 2) (TauCeti.haarProb Circle) :=
            integrable_of_continuous_haar ((hX_cont.pow 2).div_const 2)
          have hi1XX2 : Integrable (fun w : Circle ↦ (1 : ℝ) + X w + (X w) ^ 2 / 2)
              (TauCeti.haarProb Circle) :=
            integrable_of_continuous_haar
              ((continuous_const.add hX_cont).add ((hX_cont.pow 2).div_const 2))
          have hic : Integrable (fun _ : Circle ↦ (u * (a + b)) ^ 3) (TauCeti.haarProb Circle) :=
            integrable_const _
          rw [integral_add hi1XX2 hic, integral_add hi1X hiX2, integral_add hi1 hiX, integral_div]
      _ = 1 + (u ^ 2 * a ^ 2 / 4 + u ^ 2 * b ^ 2 / 4 + u ^ 3 * (a + b) ^ 3) := by
          rw [integral_const, integral_const, probReal_univ, one_smul, one_smul, hint_X, hint_X2]
          ring
  have hexp := Real.add_one_le_exp (u ^ 2 * a ^ 2 / 4 + u ^ 2 * b ^ 2 / 4 + u ^ 3 * (a + b) ^ 3)
  linarith

/-- **Block-1 exponential moment bound**: for every `u ≥ 0`, there exists `C > 0` (depending only
on `u`) such that for every finite set of primes `P` and coefficients satisfying
`0 ≤ a p ≤ 1 / √p` and `0 ≤ b p ≤ 1 / (2 p)`,
`E[exp(u * ∑_{p ∈ P} (a_p Re(χ_p) + b_p Re(χ_p^2)))] ≤ C * exp((u^2 / 4) * ∑_{p ∈ P} a_p^2)`. -/
theorem exists_integral_exp_prime_and_sq_sum_le {u : ℝ} (hu : 0 ≤ u) :
    ∃ C > 0, ∀ {P : Finset ℕ}, (∀ p ∈ P, p.Prime) →
      ∀ {a b : ℕ → ℝ},
        (∀ p ∈ P, 0 ≤ a p ∧ a p ≤ 1 / Real.sqrt p) →
        (∀ p ∈ P, 0 ≤ b p ∧ b p ≤ 1 / (2 * (p : ℝ))) →
        ∫ x : ℕ → Circle,
          Real.exp (u * ∑ p ∈ P, (a p * (SteinhausMultiplicative.steinhausChar p x : ℂ).re +
            b p * ((SteinhausMultiplicative.steinhausChar p x : ℂ) ^ 2).re))
          ∂TauCeti.haarProb (ℕ → Circle) ≤
          C * Real.exp ((u ^ 2 / 4) * ∑ p ∈ P, (a p) ^ 2) := by
  classical
  set P₀ : ℕ := Nat.ceil ((2 * u) ^ 2) + 2
  set C_tail : ℝ := 2 * (u ^ 2 + 8 * u ^ 3)
  set C : ℝ := Real.exp (2 * u * (P₀ : ℝ) + C_tail)
  refine ⟨C, Real.exp_pos _, fun {P} hP {a b} ha hb ↦ ?_⟩
  rw [integral_exp_prime_sq_sum_eq_prod hP a b u]
  have hP_split : (∏ p ∈ P, ∫ w : Circle,
        Real.exp (u * (a p * (w : ℂ).re + b p * ((w : ℂ) ^ 2).re)) ∂TauCeti.haarProb Circle) =
      (∏ p ∈ P.filter (· ≤ P₀), ∫ w : Circle,
        Real.exp (u * (a p * (w : ℂ).re + b p * ((w : ℂ) ^ 2).re)) ∂TauCeti.haarProb Circle) *
      (∏ p ∈ P.filter (fun p ↦ ¬ p ≤ P₀), ∫ w : Circle,
        Real.exp (u * (a p * (w : ℂ).re + b p * ((w : ℂ) ^ 2).re)) ∂TauCeti.haarProb Circle) :=
    (Finset.prod_filter_mul_prod_filter_not P (· ≤ P₀) _).symm
  rw [hP_split]
  have hsmall_bd : ∏ p ∈ P.filter (· ≤ P₀), ∫ w : Circle,
        Real.exp (u * (a p * (w : ℂ).re + b p * ((w : ℂ) ^ 2).re)) ∂TauCeti.haarProb Circle ≤
      Real.exp (2 * u * (P₀ : ℝ)) := by
    have hcard : ((P.filter (· ≤ P₀)).card : ℝ) ≤ (P₀ : ℝ) := by
      have hsub : P.filter (· ≤ P₀) ⊆ Finset.Icc 1 P₀ := fun p hp ↦ by
        obtain ⟨hpP, hle⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_Icc.mpr ⟨(hP p hpP).one_le, hle⟩
      have hnat : (P.filter (· ≤ P₀)).card ≤ P₀ :=
        (Finset.card_le_card hsub).trans_eq (by simp)
      exact_mod_cast hnat
    calc ∏ p ∈ P.filter (· ≤ P₀), ∫ w : Circle,
            Real.exp (u * (a p * (w : ℂ).re + b p * ((w : ℂ) ^ 2).re)) ∂TauCeti.haarProb Circle
        ≤ ∏ _ ∈ P.filter (· ≤ P₀), Real.exp (2 * u) := by
          refine Finset.prod_le_prod₀ (fun p _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le)
            fun p hp ↦ ?_
          have hpP := (Finset.mem_filter.mp hp).1
          have hp1 : (1 : ℝ) ≤ Real.sqrt p := by
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (Nat.one_le_cast.mpr (hP p hpP).one_le)
          have hp_r : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr (hP p hpP).one_le
          have hap : a p ≤ 1 := (ha p hpP).2.trans (div_le_one_of_le₀ hp1 (by positivity))
          have hbp : b p ≤ 1 := (hb p hpP).2.trans (div_le_one_of_le₀ (by linarith) (by positivity))
          calc ∫ w : Circle, Real.exp (u * (a p * (w : ℂ).re + b p * ((w : ℂ) ^ 2).re))
                  ∂TauCeti.haarProb Circle
              ≤ ∫ _ : Circle, Real.exp (2 * u) ∂TauCeti.haarProb Circle := by
                refine integral_mono
                  (integrable_of_continuous_haar (Real.continuous_exp.comp (continuous_const.mul
                    ((continuous_const.mul continuous_circle_re).add
                     (continuous_const.mul continuous_circle_sq_re)))))
                  (integrable_const _) fun w ↦ Real.exp_le_exp.mpr ?_
                have h1 : (w : ℂ).re ≤ 1 := (le_abs_self _).trans
                  ((Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe w))
                have h2 : ((w : ℂ) ^ 2).re ≤ 1 := (le_abs_self _).trans
                  ((Complex.abs_re_le_norm _).trans_eq (by rw [norm_pow, Circle.norm_coe, one_pow]))
                have hsum : a p * (w : ℂ).re + b p * ((w : ℂ) ^ 2).re ≤ 2 := by
                  nlinarith [(ha p hpP).1, (hb p hpP).1]
                nlinarith
            _ = Real.exp (2 * u) := by rw [integral_const, probReal_univ, one_smul]
      _ = (Real.exp (2 * u)) ^ (P.filter (· ≤ P₀)).card := Finset.prod_const _
      _ = Real.exp (((P.filter (· ≤ P₀)).card : ℝ) * (2 * u)) := (Real.exp_natCast_mul _ _).symm
      _ ≤ Real.exp (2 * u * (P₀ : ℝ)) := Real.exp_le_exp.mpr (by nlinarith)
  have hbig_bd : ∏ p ∈ P.filter (fun p ↦ ¬ p ≤ P₀), ∫ w : Circle,
        Real.exp (u * (a p * (w : ℂ).re + b p * ((w : ℂ) ^ 2).re)) ∂TauCeti.haarProb Circle ≤
      Real.exp (C_tail + (u ^ 2 / 4) * ∑ p ∈ P, (a p) ^ 2) := by
    have hterm : ∀ p ∈ P.filter (fun p ↦ ¬ p ≤ P₀),
        ∫ w : Circle, Real.exp (u * (a p * (w : ℂ).re + b p * ((w : ℂ) ^ 2).re))
          ∂TauCeti.haarProb Circle ≤
        Real.exp ((u ^ 2 / 4) * (a p) ^ 2 +
          (u ^ 2 + 8 * u ^ 3) * (1 / ((p : ℝ) * Real.sqrt p))) := fun p hp ↦ by
      obtain ⟨hpP, hgt⟩ := Finset.mem_filter.mp hp
      have hp_ge2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr (hP p hpP).two_le
      have hp_pos : (0 : ℝ) < p := by linarith
      have hs_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
      have hp_ge_4u2 : (2 * u) ^ 2 ≤ (p : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
      have h2u_le_s : 2 * u ≤ Real.sqrt p :=
        (Real.sqrt_sq (by positivity : 0 ≤ 2 * u)).symm.trans_le (Real.sqrt_le_sqrt hp_ge_4u2)
      have hs_le_p : Real.sqrt p ≤ p :=
        (Real.sqrt_le_sqrt (by nlinarith : (p : ℝ) ≤ (p : ℝ) ^ 2)).trans_eq (Real.sqrt_sq hp_pos.le)
      have hbp_le_inv_s : b p ≤ 1 / Real.sqrt p :=
        (hb p hpP).2.trans (one_div_le_one_div_of_le hs_pos (by linarith))
      have hab_le : a p + b p ≤ 2 / Real.sqrt p := by
        have := (ha p hpP).2
        linarith [show 2 / Real.sqrt p = 1 / Real.sqrt p + 1 / Real.sqrt p by ring]
      have hsmall : u * (a p + b p) ≤ 1 := by
        have h1 : u * (a p + b p) ≤ (2 * u) / Real.sqrt p := by
          linarith [mul_le_mul_of_nonneg_left hab_le hu,
            show u * (2 / Real.sqrt p) = (2 * u) / Real.sqrt p by ring]
        exact h1.trans ((div_le_one hs_pos).mpr h2u_le_s)
      refine (integral_circle_re_add_sq_exp_le hu (ha p hpP).1 (hb p hpP).1 hsmall).trans
        (Real.exp_le_exp.mpr ?_)
      have hb2 : b p ^ 2 / 4 ≤ 1 / ((p : ℝ) * Real.sqrt p) := by
        have hb2_le : b p ^ 2 ≤ 1 / (4 * (p : ℝ) ^ 2) := by
          have hsq := pow_le_pow_left₀ (hb p hpP).1 (hb p hpP).2 2
          linarith [show (1 / (2 * (p : ℝ))) ^ 2 = 1 / (4 * (p : ℝ) ^ 2) by ring]
        have h1 : b p ^ 2 / 4 ≤ 1 / (16 * (p : ℝ) ^ 2) := by
          linarith [div_le_div_of_nonneg_right hb2_le (by norm_num : (0 : ℝ) ≤ 4),
            show (1 / (4 * (p : ℝ) ^ 2)) / 4 = 1 / (16 * (p : ℝ) ^ 2) by ring]
        exact h1.trans (one_div_le_one_div_of_le (by positivity) (by nlinarith))
      have hab3 : (a p + b p) ^ 3 ≤ 8 * (1 / ((p : ℝ) * Real.sqrt p)) := by
        calc (a p + b p) ^ 3 ≤ (2 / Real.sqrt p) ^ 3 :=
              pow_le_pow_left₀ (add_nonneg (ha p hpP).1 (hb p hpP).1) hab_le 3
          _ = 8 / ((Real.sqrt p) ^ 2 * Real.sqrt p) := by rw [div_pow]; ring
          _ = 8 * (1 / ((p : ℝ) * Real.sqrt p)) := by rw [Real.sq_sqrt hp_pos.le]; ring
      have hterm1 : u ^ 2 * b p ^ 2 / 4 ≤ u ^ 2 * (1 / ((p : ℝ) * Real.sqrt p)) := by
        rw [show u ^ 2 * b p ^ 2 / 4 = u ^ 2 * (b p ^ 2 / 4) by ring]
        exact mul_le_mul_of_nonneg_left hb2 (sq_nonneg u)
      have hterm2 : u ^ 3 * (a p + b p) ^ 3 ≤ 8 * u ^ 3 * (1 / ((p : ℝ) * Real.sqrt p)) := by
        have h1 := mul_le_mul_of_nonneg_left hab3 (by positivity : 0 ≤ u ^ 3)
        linarith [show u ^ 3 * (8 * (1 / ((p : ℝ) * Real.sqrt p))) =
          8 * u ^ 3 * (1 / ((p : ℝ) * Real.sqrt p)) by ring]
      linarith
    let N : ℕ := P.sup id
    have hsub_Icc : P.filter (fun p ↦ ¬ p ≤ P₀) ⊆ Finset.Icc 2 N := fun p hp ↦ by
      have hpP := (Finset.mem_filter.mp hp).1
      exact Finset.mem_Icc.mpr ⟨(hP p hpP).two_le, Finset.le_sup (f := id) hpP⟩
    have htail_sum : ∑ p ∈ P.filter (fun p ↦ ¬ p ≤ P₀),
        (u ^ 2 + 8 * u ^ 3) * (1 / ((p : ℝ) * Real.sqrt p)) ≤ C_tail := by
      rw [← Finset.mul_sum]
      have hsum_le : ∑ p ∈ P.filter (fun p ↦ ¬ p ≤ P₀), (1 : ℝ) / ((p : ℝ) * Real.sqrt p) ≤ 2 :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsub_Icc fun _ _ _ ↦ by positivity).trans
          (sum_Icc_inv_mul_sqrt_le_two N)
      have h1 := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ u ^ 2 + 8 * u ^ 3)
      dsimp only [C_tail]; linarith
    have ha_sub : ∑ p ∈ P.filter (fun p ↦ ¬ p ≤ P₀), (u ^ 2 / 4) * (a p) ^ 2 ≤
        (u ^ 2 / 4) * ∑ p ∈ P, (a p) ^ 2 := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ P) fun _ _ _ ↦ sq_nonneg _)
        (by positivity)
    calc ∏ p ∈ P.filter (fun p ↦ ¬ p ≤ P₀), ∫ w : Circle,
            Real.exp (u * (a p * (w : ℂ).re + b p * ((w : ℂ) ^ 2).re)) ∂TauCeti.haarProb Circle
        ≤ ∏ p ∈ P.filter (fun p ↦ ¬ p ≤ P₀), Real.exp ((u ^ 2 / 4) * (a p) ^ 2 +
            (u ^ 2 + 8 * u ^ 3) * (1 / ((p : ℝ) * Real.sqrt p))) :=
          Finset.prod_le_prod₀ (fun p _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le) hterm
      _ = Real.exp (∑ p ∈ P.filter (fun p ↦ ¬ p ≤ P₀), ((u ^ 2 / 4) * (a p) ^ 2 +
            (u ^ 2 + 8 * u ^ 3) * (1 / ((p : ℝ) * Real.sqrt p)))) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (C_tail + (u ^ 2 / 4) * ∑ p ∈ P, (a p) ^ 2) := by
          rw [Finset.sum_add_distrib]; exact Real.exp_le_exp.mpr (by linarith)
  calc (∏ p ∈ P.filter (· ≤ P₀), _) * (∏ p ∈ P.filter (fun p ↦ ¬ p ≤ P₀), _)
      ≤ Real.exp (2 * u * (P₀ : ℝ)) * Real.exp (C_tail + (u ^ 2 / 4) * ∑ p ∈ P, (a p) ^ 2) :=
        mul_le_mul hsmall_bd hbig_bd
          (Finset.prod_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le)
          (Real.exp_nonneg _)
    _ = C * Real.exp ((u ^ 2 / 4) * ∑ p ∈ P, (a p) ^ 2) := by
        dsimp only [C]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

end PaperLib.ZetaDerivativeMoments
