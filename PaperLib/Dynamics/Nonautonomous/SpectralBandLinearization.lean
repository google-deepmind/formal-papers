module

public import PaperLib.Dynamics.NonautonomousDichotomy.WeightedShiftSpace
public import PaperLib.Meta.Megatheorem

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Spectral-Band Smooth and Hölder Linearization for Nonautonomous Discrete Systems

Canonical equivariant Banach-space spectral-band linearization pillar, nonautonomous shift-space
and fiberwise linearization corollaries, and unconditional base-case and sharpness theorems for
perturbed two-sided discrete linear cocycles admitting a strong exponential dichotomy with respect
to a sequence of module norms.

First, we state the single published Banach-space pillar
`PaperLib.Dynamics.banach_spectral_band_linearization` for an arbitrary real Banach space `Y`, an
arbitrary hyperbolic continuous linear equivalence `A : Y ≃L[ℝ] Y` whose complexification modulus
spectrum decomposes into narrow ordered spectral bands, and an arbitrary family of contractive
linear projections `P : ℐ → (Y →L[ℝ] Y)` intertwined by `A` and the perturbation `g` along a
bijection `σ : ℐ ≃ ℐ`. Next, we prove under standard Lean axioms that under a strong exponential
dichotomy `0` is the unique fixed point of `seqShiftCLE` on `BoundedSeqSpace S`, so any shift
conjugacy intertwining `seqNonlinearShift` with `seqShiftCLE` fixes `0`. Specializing
`PaperLib.Dynamics.banach_spectral_band_linearization` to `Y = BoundedSeqSpace S` with the
contractive coordinate projections `P n = seqSingleCLM S n ∘ seqEvalCLM S n` and `σ(n) = n + 1`
yields both `PaperLib.Dynamics.dragicevic_zhang_zhang_c1_shift_linearization` (via the logarithmic
equivalence `HasSpectralBandGap → 1 < spectralHolderBound`) and
`PaperLib.Dynamics.dragicevic_zhang_zhang_holder_diff_shift_linearization` as
`@[megatheorem_corollary]` theorems, together with their nonautonomous fiberwise linearization
corollaries. Finally, we prove under standard Lean axioms the unperturbed identity-linearization
base case, the sharpness of the Hölder exponent bound `α₁ ≤ 1`, and the sharpness of the
hyperbolicity assumption.

## Main declarations

* `PaperLib.Dynamics.banach_spectral_band_linearization`: canonical megatheorem for global
  projection-equivariant Banach-space spectral-band smooth (`C^1` when `1 < spectralHolderBound`)
  and differentiable-at-`0` locally `α₁`-Hölder linearization.
* `PaperLib.Dynamics.eq_zero_of_seqShiftCLE_eq_self`,
  `PaperLib.Dynamics.apply_zero_eq_zero_of_seqNonlinearShift_conj`,
  `PaperLib.Dynamics.inv_apply_zero_eq_zero_of_seqNonlinearShift_conj`: uniqueness of the zero fixed
  point of `seqShiftCLE` and origin preservation for shift conjugacies (proved under standard Lean
  axioms).
* `PaperLib.Dynamics.dragicevic_zhang_zhang_c1_shift_linearization`: `@[megatheorem_corollary]`
  global fiber-preserving `C^1` shift linearization under spectral band, gap, and narrow-band
  conditions.
* `PaperLib.Dynamics.exists_seq_c1_linearization_of_complexModulusSpectrum`:
  `@[megatheorem_corollary]` nonautonomous fiberwise `C^1` linearization with uniform local
  `S`-norm derivative bounds.
* `PaperLib.Dynamics.dragicevic_zhang_zhang_holder_diff_shift_linearization`:
  `@[megatheorem_corollary]` global fiber-preserving homeomorphism shift linearization
  simultaneously differentiable of order `1 + ϱ` at `0` and locally `α₁`-Hölder continuous without
  the center spectral gap condition.
* `PaperLib.Dynamics.exists_seq_holder_diff_linearization_of_complexModulusSpectrum`:
  `@[megatheorem_corollary]` nonautonomous fiberwise homeomorphism linearization with uniform
  monotone little-`o` modulus at `0` and uniform local `α₁`-Hölder bounds.
* `PaperLib.Dynamics.exists_id_shift_linearization_of_zero_perturbation`: unconditional identity
  shift conjugacy for the zero perturbation (proved under standard Lean axioms).
* `PaperLib.Dynamics.not_exists_injective_closedBall_holder_of_one_lt`: sharpness obstruction
  refuting injective local `α₁`-Hölder maps when `α₁ > 1` on any nontrivial normed space (proved
  under standard Lean axioms).
* `PaperLib.Dynamics.exists_nonlinearizable_c11_perturbation_id`: sharpness obstruction showing
  that hyperbolicity cannot be omitted in `PaperLib.Dynamics.banach_spectral_band_linearization`
  (proved under standard Lean axioms).

## References

* W. M. Zhang, W. N. Zhang, W. Jarczyk, *Sharp regularity of linearization for `C^{1,1}`
  hyperbolic diffeomorphisms*, Math. Ann. 358 (2014), 69–113, Theorem 1,
  DOI `10.1007/s00208-013-0952-z`.
* H. M. Rodrigues, J. Solà-Morales, *Smooth linearization for a saddle on Banach spaces*,
  J. Dynam. Differential Equations 16 (2004), 767–793, DOI `10.1007/s10884-004-6116-9`.
* D. Dragičević, W. Zhang, W. Zhang, *Smooth linearization of nonautonomous difference equations
  with a nonuniform dichotomy*, Math. Z. 292 (2019), 1175–1193, Theorem 2 and Appendix,
  DOI `10.1007/s00209-018-2134-x`.
* D. Dragičević, W. N. Zhang, W. M. Zhang, *Smooth linearization of nonautonomous differential
  equations with a nonuniform dichotomy*, Proc. London Math. Soc. 121 (2020), 32–50, Lemma 4.
* Lucas Backes, Davor Dragicevic, Wenmeng Zhang, *Smooth linearization of nonautonomous dynamics
  under polynomial behaviour*, arXiv:2210.04804 (2022) (source licensed under CC BY 4.0).
-/

public section

open Asymptotics Filter Function Metric Set Dynamics
open scoped Topology

/-! ### 0. Equivariant Banach-space spectral-band linearization pillar -/

namespace PaperLib.Dynamics

/-- **Equivariant Banach-Space Spectral-Band Smooth and Hölder Linearization**
(Zhang–Zhang–Jarczyk, *Math. Ann.* 358 (2014), 69–113, Theorem 1,
DOI `10.1007/s00208-013-0952-z`; Rodrigues–Solà-Morales, *J. Dynam. Differential Equations* 16
(2004), 767–793, DOI `10.1007/s10884-004-6116-9`; Dragičević–Zhang–Zhang, *Math. Z.* 292 (2019),
1175–1193, Theorem 2 and Appendix, DOI `10.1007/s00209-018-2134-x`; Dragičević–Zhang–Zhang,
*Proc. London Math. Soc.* 121 (2020), 32–50, Lemma 4): let `A : Y ≃L[ℝ] Y` be a continuous linear
equivalence on a real Banach space `Y` whose complexification modulus spectrum decomposes into
ordered hyperbolic spectral bands `⋃ i : Fin r, [a i, b i]` (`1 ≤ k < r`) satisfying the
narrow-band condition `HasNarrowSpectralBands r k a b`, and let `P : ℐ → (Y →L[ℝ] Y)` be a family
of contractive linear projections (`IsIdempotentElem (P i)` and `‖P i‖ ≤ 1`) intertwined by `A`
along a bijection `σ : ℐ ≃ ℐ` (`A ∘ P i = P (σ i) ∘ A`). For every `0 < α₁ ≤ 1` with
`α₁ < spectralHolderBound r k hk_pos hk_lt a b` and every `L > 0`, there exists `η₀ > 0` such that
every global `C^{1,1}` perturbation `g : Y → Y` vanishing to first order at `0` with
`‖fderiv ℝ g x‖ ≤ η ≤ η₀`, `L`-Lipschitz Fréchet derivative, and `g ∘ P i = P (σ i) ∘ g` admits a
global `P`-equivariant homeomorphism `Φ : Y ≃ₜ Y` conjugating `A + g` to `A` that is simultaneously
tangent to the identity at `0` to order `1 + ϱ` (`ϱ ∈ (0, 1)`), locally `α₁`-Hölder continuous on
`closedBall 0 ρ`, and a global `C^1` diffeomorphism whenever
`1 < spectralHolderBound r k hk_pos hk_lt a b`. -/
megatheorem banach_spectral_band_linearization
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (A : Y ≃L[ℝ] Y)
    {ℐ : Type*} (σ : ℐ ≃ ℐ) (P : ℐ → (Y →L[ℝ] Y))
    (hP_idem : ∀ i : ℐ, IsIdempotentElem (P i))
    (hP_norm : ∀ i : ℐ, ‖P i‖ ≤ 1)
    (hP_comm : ∀ i : ℐ, (A : Y →L[ℝ] Y).comp (P i) = (P (σ i)).comp (A : Y →L[ℝ] Y))
    {r k : ℕ} (hk_pos : 1 ≤ k) (hk_lt : k < r) {a b : Fin r → ℝ}
    (hband : IsSpectralBandFamily r k a b)
    (hnarrow : HasNarrowSpectralBands r k a b)
    (hspec : complexModulusSpectrum (A : Y →L[ℝ] Y) = ⋃ i : Fin r, Set.Icc (a i) (b i))
    {α₁ : ℝ} (hα₁_pos : 0 < α₁) (hα₁_le_one : α₁ ≤ 1)
    (hα₁_lt : α₁ < spectralHolderBound r k hk_pos hk_lt a b)
    {L : ℝ} (hL : 0 < L) :
    ∃ η₀ > 0, ∀ {η : ℝ} {g : Y → Y},
      0 < η → η ≤ η₀ → ContDiff ℝ 1 g → g 0 = 0 → fderiv ℝ g 0 = 0 →
      (∀ x : Y, ‖fderiv ℝ g x‖ ≤ η) →
      (∀ x y : Y, ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ L * ‖x - y‖) →
      (∀ (i : ℐ) (x : Y), g (P i x) = P (σ i) (g x)) →
      ∃ ϱ ∈ Set.Ioo (0 : ℝ) 1, ∃ L_hol > 0, ∃ ρ > 0,
        ∃ Φ : Y ≃ₜ Y,
          (∀ (i : ℐ) (x : Y), Φ (P i x) = P i (Φ x)) ∧
          Semiconj Φ (fun x ↦ A x + g x) A ∧
          ((fun x : Y ↦ max ‖Φ x - x‖ ‖Φ.symm x - x‖) =o[𝓝 0]
            (fun x : Y ↦ ‖x‖ ^ (1 + ϱ))) ∧
          (∀ x y : Y, ‖x‖ ≤ ρ → ‖y‖ ≤ ρ →
            max ‖Φ x - Φ y‖ ‖Φ.symm x - Φ.symm y‖ ≤ L_hol * ‖x - y‖ ^ α₁) ∧
          (1 < spectralHolderBound r k hk_pos hk_lt a b →
            ContDiff ℝ 1 Φ ∧ ContDiff ℝ 1 Φ.symm)

/-! ### 1. Fixed point `0` of hyperbolic shift operators and shift conjugacies -/

section ShiftZeroFixedPoint

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma eq_intCocycle_of_step {B : ℤ → (X ≃L[ℝ] X)} {x : ℤ → X}
    (hstep : ∀ k : ℤ, x (k + 1) = B k (x k)) (m n : ℤ) :
    x m = intCocycle B m n (x n) := by
  suffices ∀ d : ℤ, x (n + d) = intCocycle B (n + d) n (x n) by
    have hd := this (m - n); rwa [add_sub_cancel] at hd
  intro d
  induction d using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [show n + (↑i + 1) = (n + ↑i) + 1 by omega, hstep, ih, intCocycle_add_one_left]
  | pred i ih =>
    rw [show n + (-↑i - 1) = n + -↑i - 1 by omega]
    apply (B (n + -↑i - 1)).injective
    have hs := hstep (n + -↑i - 1)
    rw [sub_add_cancel] at hs
    have hc := intCocycle_add_one_left B (n + -↑i - 1) n (x n)
    rw [sub_add_cancel] at hc
    rw [← hs, ih, ← hc]

private lemma tendsto_const_mul_exp_neg_nat {K lam C : ℝ} (hlam : 0 < lam) :
    Tendsto (fun k : ℕ ↦ K * Real.exp (-lam * (k : ℝ)) * C) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ ↦ -lam * (k : ℝ)) atTop atBot := by
    have hpos : Tendsto (fun k : ℕ ↦ lam * (k : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop hlam tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, neg_mul] using tendsto_neg_atTop_atBot.comp hpos
  have hexp : Tendsto (fun k : ℕ ↦ Real.exp (-lam * (k : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp h1
  simpa using (hexp.const_mul K).mul_const C

/-- Under a two-sided strong exponential dichotomy `HasSeqStrongExpDichotomy S B`, the zero sequence
is the unique fixed point of `seqShiftCLE S B hdich.hasSeqExpGrowth` in `BoundedSeqSpace S`. -/
theorem eq_zero_of_seqShiftCLE_eq_self {S : ℤ → ModuleNorm ℝ X} {B : ℤ → (X ≃L[ℝ] X)}
    (hdich : HasSeqStrongExpDichotomy S B) {x : BoundedSeqSpace S}
    (hx : seqShiftCLE S B hdich.hasSeqExpGrowth x = x) : x = 0 := by
  obtain ⟨P, K, a, lam, hP⟩ := hasSeqStrongExpDichotomy_iff.mp hdich
  obtain ⟨hK, hlam, _, _, hcomm, hexp, _⟩ := hasSeqStrongExpDichotomyWith_iff.mp hP
  have hstep : ∀ k : ℤ, x (k + 1) = B k (x k) := fun k ↦ by
    have hk := DFunLike.congr_fun hx (k + 1)
    simp only [seqShiftCLE_apply, add_sub_cancel_right] at hk
    exact hk.symm
  have hcoc : ∀ m n : ℤ, x m = intCocycle B m n (x n) := eq_intCocycle_of_step hstep
  have htend : Tendsto (fun k : ℕ ↦ K * Real.exp (-lam * (k : ℝ)) * ‖x‖) atTop (𝓝 0) :=
    tendsto_const_mul_exp_neg_nat hlam
  ext n
  rw [BoundedSeqSpace.zero_apply]
  have hPn_le : ∀ k : ℕ, S n (P n (x n)) ≤ K * Real.exp (-lam * (k : ℝ)) * ‖x‖ := fun k ↦ by
    have h_eq : P n (x n) = intCocycle B n (n - ↑k) (P (n - ↑k) (x (n - ↑k))) := by
      rw [intCocycle_proj_apply hcomm n (n - ↑k) (x (n - ↑k)), ← hcoc n (n - ↑k)]
    rw [h_eq]
    have hdec := (hexp n (n - ↑k) (by omega)).1 (x (n - ↑k))
    rw [show (n : ℝ) - ((n - ↑k : ℤ) : ℝ) = (k : ℝ) by push_cast; ring] at hdec
    exact hdec.trans (mul_le_mul_of_nonneg_left (BoundedSeqSpace.apply_norm_le x (n - ↑k))
      (mul_nonneg hK.le (Real.exp_pos _).le))
  let Q : ℤ → (X →L[ℝ] X) := fun m ↦ ContinuousLinearMap.id ℝ X - P m
  have hQn_le : ∀ k : ℕ, S n (Q n (x n)) ≤ K * Real.exp (-lam * (k : ℝ)) * ‖x‖ := fun k ↦ by
    have h_eq : Q n (x n) = intCocycle B n (n + ↑k) (Q (n + ↑k) (x (n + ↑k))) := by
      rw [intCocycle_id_sub_proj_apply hcomm n (n + ↑k) (x (n + ↑k)), ← hcoc n (n + ↑k)]
    rw [h_eq]
    have hdec := (hexp (n + ↑k) n (by omega)).2 (x (n + ↑k))
    rw [show ((n + ↑k : ℤ) : ℝ) - (n : ℝ) = (k : ℝ) by push_cast; ring] at hdec
    exact hdec.trans (mul_le_mul_of_nonneg_left (BoundedSeqSpace.apply_norm_le x (n + ↑k))
      (mul_nonneg hK.le (Real.exp_pos _).le))
  have hPn_zero : P n (x n) = 0 := ((S n).apply_eq_zero_iff).mp
    (le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend hPn_le)
      ((S n).apply_nonneg _))
  have hQn_zero : Q n (x n) = 0 := ((S n).apply_eq_zero_iff).mp
    (le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend hQn_le)
      ((S n).apply_nonneg _))
  have hsum : P n (x n) + Q n (x n) = x n := by simp [Q]
  rw [← hsum, hPn_zero, hQn_zero, add_zero]

/-- Any map `Φ : BoundedSeqSpace S → BoundedSeqSpace S` intertwining `seqNonlinearShift` with
`seqShiftCLE` under a strong exponential dichotomy satisfies `Φ 0 = 0`. -/
theorem apply_zero_eq_zero_of_seqNonlinearShift_conj {S : ℤ → ModuleNorm ℝ X} [IsEquivNormSeq S]
    {B : ℤ → (X ≃L[ℝ] X)} (hdich : HasSeqStrongExpDichotomy S B) {η L : ℝ} {f : ℤ → X → X}
    (hf : IsSeqC11Perturbation S η L f) {Φ : BoundedSeqSpace S → BoundedSeqSpace S}
    (hconj : Semiconj Φ (seqNonlinearShift S B hdich.hasSeqExpGrowth hf)
      (seqShiftCLE S B hdich.hasSeqExpGrowth)) :
    Φ 0 = 0 := by
  have h0 := hconj 0
  rw [seqNonlinearShift_zero] at h0
  exact eq_zero_of_seqShiftCLE_eq_self hdich h0.symm

/-- Any left inverse `Φ_inv` of a shift conjugacy `Φ` intertwining `seqNonlinearShift` with
`seqShiftCLE` under a strong exponential dichotomy satisfies `Φ_inv 0 = 0`. -/
theorem inv_apply_zero_eq_zero_of_seqNonlinearShift_conj {S : ℤ → ModuleNorm ℝ X} [IsEquivNormSeq S]
    {B : ℤ → (X ≃L[ℝ] X)} (hdich : HasSeqStrongExpDichotomy S B) {η L : ℝ} {f : ℤ → X → X}
    (hf : IsSeqC11Perturbation S η L f) {Φ Φ_inv : BoundedSeqSpace S → BoundedSeqSpace S}
    (hleft : LeftInverse Φ_inv Φ)
    (hconj : Semiconj Φ (seqNonlinearShift S B hdich.hasSeqExpGrowth hf)
      (seqShiftCLE S B hdich.hasSeqExpGrowth)) :
    Φ_inv 0 = 0 := by
  have hΦ0 : Φ 0 = 0 := apply_zero_eq_zero_of_seqNonlinearShift_conj hdich hf hconj
  calc Φ_inv 0 = Φ_inv (Φ 0) := by rw [hΦ0]
    _ = 0 := hleft 0

end ShiftZeroFixedPoint

/-! ### 2. Fiberwise extraction and shift-space specialization helpers -/

section FiberExtraction

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {S : ℤ → ModuleNorm ℝ X} [IsEquivNormSeq S]

private noncomputable def fiberCoordMap (Φ : BoundedSeqSpace S → BoundedSeqSpace S)
    (n : ℤ) (v : X) : X :=
  seqEvalCLM S n (Φ (seqSingleCLM S n v))

private lemma fiberPreserving_single_eq {Φ : BoundedSeqSpace S → BoundedSeqSpace S}
    (hΦ : IsSeqFiberPreserving Φ) (h0 : Φ 0 = 0) (n : ℤ) (v : X) :
    Φ (seqSingleCLM S n v) = seqSingleCLM S n (fiberCoordMap Φ n v) :=
  hΦ.apply_seqSingleCLM h0 n v

private lemma fiberCoordMap_leftInverse {Φ Φ_inv : BoundedSeqSpace S → BoundedSeqSpace S}
    (hΦ : IsSeqFiberPreserving Φ) (h0 : Φ 0 = 0) (hleft : LeftInverse Φ_inv Φ) (n : ℤ) :
    LeftInverse (fiberCoordMap Φ_inv n) (fiberCoordMap Φ n) := fun v ↦ by
  dsimp only [fiberCoordMap]
  rw [← hΦ.apply_seqSingleCLM h0 n v, hleft (seqSingleCLM S n v),
    seqEvalCLM_seqSingleCLM_self]

private lemma fiberCoordMap_rightInverse {Φ Φ_inv : BoundedSeqSpace S → BoundedSeqSpace S}
    (hΦ_inv : IsSeqFiberPreserving Φ_inv) (h0 : Φ_inv 0 = 0) (hright : RightInverse Φ_inv Φ)
    (n : ℤ) :
    RightInverse (fiberCoordMap Φ_inv n) (fiberCoordMap Φ n) := fun v ↦ by
  dsimp only [fiberCoordMap]
  rw [← hΦ_inv.apply_seqSingleCLM h0 n v, hright (seqSingleCLM S n v),
    seqEvalCLM_seqSingleCLM_self]

private lemma fiberCoordMap_zero {Φ : BoundedSeqSpace S → BoundedSeqSpace S} (h0 : Φ 0 = 0)
    (n : ℤ) : fiberCoordMap Φ n 0 = 0 := by
  simp [fiberCoordMap, h0]

private lemma fiberCoordMap_conj {B : ℤ → (X ≃L[ℝ] X)} (hB : HasSeqExpGrowth S B)
    {η L : ℝ} {f : ℤ → X → X} (hf : IsSeqC11Perturbation S η L f)
    {Φ : BoundedSeqSpace S → BoundedSeqSpace S} (hΦ : IsSeqFiberPreserving Φ) (h0 : Φ 0 = 0)
    (hconj : Semiconj Φ (seqNonlinearShift S B hB hf) (seqShiftCLE S B hB))
    (n : ℤ) (v : X) :
    fiberCoordMap Φ (n + 1) (B n v + f n v) = B n (fiberCoordMap Φ n v) := by
  have hc := hconj (seqSingleCLM S n v)
  rw [seqNonlinearShift_single, fiberPreserving_single_eq hΦ h0 (n + 1),
    fiberPreserving_single_eq hΦ h0 n, seqShiftCLE_single] at hc
  simpa only [seqEvalCLM_seqSingleCLM_self] using congrArg (seqEvalCLM S (n + 1)) hc

private lemma fderiv_fiberCoordMap_apply {Φ : BoundedSeqSpace S → BoundedSeqSpace S}
    (hΦ : ContDiff ℝ 1 Φ) (n : ℤ) (v z : X) :
    fderiv ℝ (fiberCoordMap Φ n) v z =
      seqEvalCLM S n (fderiv ℝ Φ (seqSingleCLM S n v) (seqSingleCLM S n z)) := by
  have h1 : HasFDerivAt (seqSingleCLM S n) (seqSingleCLM S n) v := (seqSingleCLM S n).hasFDerivAt
  have h2 : HasFDerivAt Φ (fderiv ℝ Φ (seqSingleCLM S n v)) (seqSingleCLM S n v) :=
    (hΦ.differentiable one_ne_zero (seqSingleCLM S n v)).hasFDerivAt
  have h3 : HasFDerivAt (seqEvalCLM S n) (seqEvalCLM S n) (Φ (seqSingleCLM S n v)) :=
    (seqEvalCLM S n).hasFDerivAt
  have hcomp : HasFDerivAt (fiberCoordMap Φ n)
      ((seqEvalCLM S n).comp ((fderiv ℝ Φ (seqSingleCLM S n v)).comp (seqSingleCLM S n))) v :=
    h3.comp v (h2.comp v h1)
  rw [hcomp.fderiv]; rfl

private lemma one_lt_spectralHolderBound_of_hasSpectralBandGap
    {r k : ℕ} (hk_pos : 1 ≤ k) (hk_lt : k < r) {a b : Fin r → ℝ}
    (hband : IsSpectralBandFamily r k a b) (hgap : HasSpectralBandGap r k a b) :
    1 < spectralHolderBound r k hk_pos hk_lt a b := by
  obtain ⟨_, _, ha0_pos, hab, hsep, hbk_lt, hak_gt⟩ := hband
  obtain ⟨_, _, hmax⟩ := hgap
  have ha_pos : ∀ i : Fin r, 0 < a i := fun i ↦ by
    rcases eq_or_lt_of_le (Nat.zero_le i.val) with hi | hi
    · rwa [show i = ⟨0, by omega⟩ from Fin.ext hi.symm]
    · exact (ha0_pos.trans_le (hab ⟨0, by omega⟩)).trans
        (hsep ⟨0, by omega⟩ i (show (⟨0, by omega⟩ : Fin r) < i from hi))
  have hbk_pos : 0 < b ⟨k - 1, by omega⟩ := (ha_pos _).trans_le (hab _)
  have hak_pos : 0 < a ⟨k, hk_lt⟩ := zero_lt_one.trans hak_gt
  have hbr_gt_one : 1 < b ⟨r - 1, by omega⟩ := by
    rcases eq_or_lt_of_le (show k ≤ r - 1 by omega) with hkr | hkr
    · exact hak_gt.trans_le ((Fin.ext hkr : (⟨k, hk_lt⟩ : Fin r) = ⟨r - 1, by omega⟩) ▸ hab _)
    · exact ((hak_gt.trans_le (hab _)).trans
        (hsep _ _ (show (⟨k, hk_lt⟩ : Fin r) < ⟨r - 1, by omega⟩ from hkr))).trans_le (hab _)
  have ha0_lt_one : a ⟨0, by omega⟩ < 1 := by
    rcases eq_or_lt_of_le (Nat.zero_le (k - 1)) with hk0 | hk0
    · exact (hab _).trans_lt ((Fin.ext hk0 : (⟨0, by omega⟩ : Fin r) = ⟨k - 1, by omega⟩) ▸ hbk_lt)
    · exact ((hab _).trans_lt
        (hsep _ _ (show (⟨0, by omega⟩ : Fin r) < ⟨k - 1, by omega⟩ from hk0))).trans
        ((hab _).trans_lt hbk_lt)
  have hlog_div : Real.log (a ⟨k, hk_lt⟩ / b ⟨k - 1, by omega⟩) =
      Real.log (a ⟨k, hk_lt⟩) - Real.log (b ⟨k - 1, by omega⟩) :=
    Real.log_div hak_pos.ne' hbk_pos.ne'
  rw [spectralHolderBound_def]
  refine lt_min ?_ ?_
  · have hbr_lt : b ⟨r - 1, by omega⟩ < a ⟨k, hk_lt⟩ / b ⟨k - 1, by omega⟩ :=
      (le_max_left _ _).trans_lt hmax
    have hlog_br_pos : 0 < Real.log (b ⟨r - 1, by omega⟩) := Real.log_pos hbr_gt_one
    rw [one_lt_div hlog_br_pos, ← hlog_div]
    exact Real.log_lt_log (zero_lt_one.trans hbr_gt_one) hbr_lt
  · have ha0_inv_lt : (a ⟨0, by omega⟩)⁻¹ < a ⟨k, hk_lt⟩ / b ⟨k - 1, by omega⟩ :=
      (le_max_right _ _).trans_lt hmax
    have ha0_inv_gt_one : 1 < (a ⟨0, by omega⟩)⁻¹ := (one_lt_inv₀ ha0_pos).mpr ha0_lt_one
    have hlog_a0_pos : 0 < Real.log (a ⟨0, by omega⟩)⁻¹ := Real.log_pos ha0_inv_gt_one
    rw [one_lt_div hlog_a0_pos, ← hlog_div]
    exact Real.log_lt_log (zero_lt_one.trans ha0_inv_gt_one) ha0_inv_lt

end FiberExtraction

section ShiftSpecialization

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private noncomputable def seqCoordProjCLM (S : ℤ → ModuleNorm ℝ X) [IsEquivNormSeq S] (n : ℤ) :
    BoundedSeqSpace S →L[ℝ] BoundedSeqSpace S :=
  (seqSingleCLM S n).comp (seqEvalCLM S n)

private lemma seqCoordProjCLM_apply (S : ℤ → ModuleNorm ℝ X) [IsEquivNormSeq S] (n : ℤ)
    (x : BoundedSeqSpace S) (m : ℤ) :
    seqCoordProjCLM S n x m = if m = n then x n else 0 := rfl

private lemma isIdempotentElem_seqCoordProjCLM (S : ℤ → ModuleNorm ℝ X) [IsEquivNormSeq S]
    (n : ℤ) : IsIdempotentElem (seqCoordProjCLM S n) := by
  ext x m
  change seqCoordProjCLM S n (seqCoordProjCLM S n x) m = seqCoordProjCLM S n x m
  simp only [seqCoordProjCLM_apply, ↓reduceIte]

private lemma norm_seqCoordProjCLM_le_one (S : ℤ → ModuleNorm ℝ X) [IsEquivNormSeq S] (n : ℤ) :
    ‖seqCoordProjCLM S n‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  change ‖seqSingleCLM S n (seqEvalCLM S n x)‖ ≤ ‖x‖
  rw [norm_seqSingleCLM]
  exact apply_seqEvalCLM_le S n x

private lemma seqShiftCLE_comp_seqCoordProjCLM (S : ℤ → ModuleNorm ℝ X) [IsEquivNormSeq S]
    (B : ℤ → (X ≃L[ℝ] X)) (hB : HasSeqExpGrowth S B) (n : ℤ) :
    (seqShiftCLE S B hB : BoundedSeqSpace S →L[ℝ] BoundedSeqSpace S).comp (seqCoordProjCLM S n) =
      (seqCoordProjCLM S (n + 1)).comp
        (seqShiftCLE S B hB : BoundedSeqSpace S →L[ℝ] BoundedSeqSpace S) := by
  ext x m
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    seqShiftCLE_apply, seqCoordProjCLM_apply, add_sub_cancel_right]
  by_cases hm : m = n + 1
  · subst hm; simp
  · have hm' : m - 1 ≠ n := fun h ↦ hm (by omega)
    simp [hm, hm']

private lemma isSeqFiberPreserving_of_coordProj_comm {S : ℤ → ModuleNorm ℝ X} [IsEquivNormSeq S]
    {Φ : BoundedSeqSpace S → BoundedSeqSpace S}
    (hcomm : ∀ (n : ℤ) (x : BoundedSeqSpace S),
      Φ (seqCoordProjCLM S n x) = seqCoordProjCLM S n (Φ x)) :
    IsSeqFiberPreserving Φ := by
  intro n x y hxy
  have hp : seqCoordProjCLM S n x = seqCoordProjCLM S n y := by
    ext m; simp only [seqCoordProjCLM_apply, hxy]
  have h1 : Φ x n = seqCoordProjCLM S n (Φ x) n := by simp [seqCoordProjCLM_apply]
  have h2 : Φ y n = seqCoordProjCLM S n (Φ y) n := by simp [seqCoordProjCLM_apply]
  rw [h1, h2, ← hcomm n x, ← hcomm n y, hp]

private noncomputable def seqPerturbationDiff (S : ℤ → ModuleNorm ℝ X) [IsEquivNormSeq S]
    (B : ℤ → (X ≃L[ℝ] X)) (hB : HasSeqExpGrowth S B) {η L : ℝ} {f : ℤ → X → X}
    (hf : IsSeqC11Perturbation S η L f) (x : BoundedSeqSpace S) : BoundedSeqSpace S :=
  seqNonlinearShift S B hB hf x - seqShiftCLE S B hB x

private lemma seqPerturbationDiff_add_shift (S : ℤ → ModuleNorm ℝ X) [IsEquivNormSeq S]
    (B : ℤ → (X ≃L[ℝ] X)) (hB : HasSeqExpGrowth S B) {η L : ℝ} {f : ℤ → X → X}
    (hf : IsSeqC11Perturbation S η L f) :
    (fun x ↦ seqShiftCLE S B hB x + seqPerturbationDiff S B hB hf x) =
      seqNonlinearShift S B hB hf :=
  funext fun _ ↦ add_sub_cancel _ _

private lemma seqPerturbationDiff_props (S : ℤ → ModuleNorm ℝ X) [IsEquivNormSeq S]
    (B : ℤ → (X ≃L[ℝ] X)) (hB : HasSeqExpGrowth S B) {η L : ℝ} {f : ℤ → X → X}
    (hf : IsSeqC11Perturbation S η L f) :
    ContDiff ℝ 1 (seqPerturbationDiff S B hB hf) ∧
    seqPerturbationDiff S B hB hf 0 = 0 ∧
    fderiv ℝ (seqPerturbationDiff S B hB hf) 0 = 0 ∧
    (∀ x : BoundedSeqSpace S, ‖fderiv ℝ (seqPerturbationDiff S B hB hf) x‖ ≤ η) ∧
    (∀ x y : BoundedSeqSpace S,
      ‖fderiv ℝ (seqPerturbationDiff S B hB hf) x -
        fderiv ℝ (seqPerturbationDiff S B hB hf) y‖ ≤ L * ‖x - y‖) ∧
    (∀ (n : ℤ) (x : BoundedSeqSpace S),
      seqPerturbationDiff S B hB hf (seqCoordProjCLM S n x) =
        seqCoordProjCLM S (n + 1) (seqPerturbationDiff S B hB hf x)) := by
  have hF_c1 : ContDiff ℝ 1 (seqNonlinearShift S B hB hf) := contDiff_seqNonlinearShift S B hB hf
  have hA_c1 : ContDiff ℝ 1 (seqShiftCLE S B hB : BoundedSeqSpace S →L[ℝ] BoundedSeqSpace S) :=
    (seqShiftCLE S B hB : BoundedSeqSpace S →L[ℝ] BoundedSeqSpace S).contDiff
  have hfderiv : ∀ x : BoundedSeqSpace S,
      fderiv ℝ (seqPerturbationDiff S B hB hf) x =
        fderiv ℝ (seqNonlinearShift S B hB hf) x -
          (seqShiftCLE S B hB : BoundedSeqSpace S →L[ℝ] BoundedSeqSpace S) := fun x ↦ by
    have h1 : HasFDerivAt (seqNonlinearShift S B hB hf)
        (fderiv ℝ (seqNonlinearShift S B hB hf) x) x :=
      (hF_c1.differentiable one_ne_zero x).hasFDerivAt
    have h2 : HasFDerivAt (fun z ↦ seqShiftCLE S B hB z)
        (seqShiftCLE S B hB : BoundedSeqSpace S →L[ℝ] BoundedSeqSpace S) x :=
      (seqShiftCLE S B hB : BoundedSeqSpace S →L[ℝ] BoundedSeqSpace S).hasFDerivAt
    exact (h1.sub h2).fderiv
  refine ⟨hF_c1.sub hA_c1, ?_, ?_, ?_, ?_, ?_⟩
  · simp [seqPerturbationDiff, seqNonlinearShift_zero]
  · rw [hfderiv 0, fderiv_seqNonlinearShift_zero, sub_self]
  · intro x
    rw [hfderiv x]
    exact norm_fderiv_seqNonlinearShift_sub_le S B hB hf x
  · intro x y
    rw [hfderiv x, hfderiv y, sub_sub_sub_cancel_right]
    exact norm_fderiv_seqNonlinearShift_sub_fderiv_le S B hB hf x y
  · intro n x
    ext m
    simp only [seqPerturbationDiff, BoundedSeqSpace.sub_apply, seqNonlinearShift_apply,
      seqShiftCLE_apply, add_sub_cancel_left, seqCoordProjCLM_apply, add_sub_cancel_right]
    by_cases hm : m = n + 1
    · subst hm; simp
    · have hm' : m - 1 ≠ n := fun h ↦ hm (by omega)
      simp [hm, hm', (hf.2.2.2.1 (m - 1)).1]

end ShiftSpecialization

/-! ### 3. Spectral-band `C^1` shift linearization and fiberwise `C^1` corollary -/

section SmoothLinearization

/-- **Global Fiber-Preserving `C^1` Shift Linearization** (Zhang–Zhang–Jarczyk, *Math. Ann.* 358
(2014), 69–113, Theorem 1; Dragičević–Zhang–Zhang, *Math. Z.* 292 (2019), 1175–1193, Theorem 2 and
Appendix): for a sequence `B` of continuous linear equivalences on a real Banach space `X` admitting
a two-sided strong exponential dichotomy with respect to an ambient-equivalent norm sequence `S`, if
the complexification modulus spectrum of `seqShiftCLE S B hdich.hasSeqExpGrowth` decomposes into
ordered spectral bands satisfying both the center spectral gap condition `HasSpectralBandGap` and
the narrow-band condition `HasNarrowSpectralBands`, then for every Lipschitz-derivative constant
`L > 0` there exists a threshold `η₀ > 0` such that every `C^{1,1}` perturbation `f` with derivative
bound `η ≤ η₀` admits a global fiber-preserving `C^1` diffeomorphism `Φ` on `BoundedSeqSpace S`
conjugating `seqNonlinearShift` to `seqShiftCLE`. -/
@[megatheorem_corollary]
theorem dragicevic_zhang_zhang_c1_shift_linearization
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (S : ℤ → ModuleNorm ℝ X) [IsEquivNormSeq S]
    (B : ℤ → (X ≃L[ℝ] X)) (hdich : HasSeqStrongExpDichotomy S B)
    {r k : ℕ} {a b : Fin r → ℝ}
    (hband : IsSpectralBandFamily r k a b)
    (hgap : HasSpectralBandGap r k a b)
    (hnarrow : HasNarrowSpectralBands r k a b)
    (hspec : complexModulusSpectrum
      (seqShiftCLE S B hdich.hasSeqExpGrowth : BoundedSeqSpace S →L[ℝ] BoundedSeqSpace S) =
      ⋃ i : Fin r, Set.Icc (a i) (b i))
    {L : ℝ} (hL : 0 < L) :
    ∃ η₀ > 0, ∀ {η : ℝ} {f : ℤ → X → X} (hf : IsSeqC11Perturbation S η L f),
      η ≤ η₀ →
      ∃ Φ : BoundedSeqSpace S ≃ BoundedSeqSpace S,
        ContDiff ℝ 1 Φ ∧ ContDiff ℝ 1 Φ.symm ∧ IsSeqFiberPreserving Φ ∧
        Semiconj Φ (seqNonlinearShift S B hdich.hasSeqExpGrowth hf)
          (seqShiftCLE S B hdich.hasSeqExpGrowth) := by
  have ⟨hk_pos, hk_lt, _⟩ := hband
  have h1_lt : 1 < spectralHolderBound r k hk_pos hk_lt a b :=
    one_lt_spectralHolderBound_of_hasSpectralBandGap hk_pos hk_lt hband hgap
  obtain ⟨η₀, hη₀_pos, hlin⟩ := PaperLib.Dynamics.banach_spectral_band_linearization
    (seqShiftCLE S B hdich.hasSeqExpGrowth) (Equiv.addRight (1 : ℤ)) (seqCoordProjCLM S)
    (isIdempotentElem_seqCoordProjCLM S) (norm_seqCoordProjCLM_le_one S)
    (seqShiftCLE_comp_seqCoordProjCLM S B hdich.hasSeqExpGrowth)
    hk_pos hk_lt hband hnarrow hspec zero_lt_one le_rfl h1_lt hL
  refine ⟨η₀, hη₀_pos, fun {η f} hf hη ↦ ?_⟩
  obtain ⟨hg_c1, hg0, hdg0, hdg_bd, hdg_lip, hg_comm⟩ :=
    seqPerturbationDiff_props S B hdich.hasSeqExpGrowth hf
  obtain ⟨_, _, _, _, _, _, Φ, hΦ_comm, hΦ_conj, _, _, hΦ_c1⟩ :=
    hlin hf.1 hη hg_c1 hg0 hdg0 hdg_bd hdg_lip hg_comm
  obtain ⟨hc1, hc1_symm⟩ := hΦ_c1 h1_lt
  rw [seqPerturbationDiff_add_shift] at hΦ_conj
  exact ⟨Φ.toEquiv, hc1, hc1_symm, isSeqFiberPreserving_of_coordProj_comm hΦ_comm, hΦ_conj⟩

/-- Nonautonomous fiberwise `C^1` linearization with uniform local `S`-norm derivative bounds:
under the spectral band, center spectral gap, and narrow-band conditions on the complexification
modulus spectrum of `seqShiftCLE`, sufficiently small `C^{1,1}` perturbations `f` admit a sequence
of `C^1` diffeomorphisms `(h n)_{n ∈ ℤ}` fixing `0`, conjugating `B n + f n` to `B n`, and
satisfying uniform derivative bounds `S n (Dh_n(v) z) ≤ M * S n z` and
`S n (Dh_n⁻¹(v) z) ≤ M * S n z` on the `S n`-ball of radius `ρ > 0`. -/
@[megatheorem_corollary]
theorem exists_seq_c1_linearization_of_complexModulusSpectrum
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (S : ℤ → ModuleNorm ℝ X) [IsEquivNormSeq S]
    (B : ℤ → (X ≃L[ℝ] X)) (hdich : HasSeqStrongExpDichotomy S B)
    {r k : ℕ} {a b : Fin r → ℝ}
    (hband : IsSpectralBandFamily r k a b)
    (hgap : HasSpectralBandGap r k a b)
    (hnarrow : HasNarrowSpectralBands r k a b)
    (hspec : complexModulusSpectrum
      (seqShiftCLE S B hdich.hasSeqExpGrowth : BoundedSeqSpace S →L[ℝ] BoundedSeqSpace S) =
      ⋃ i : Fin r, Set.Icc (a i) (b i))
    {L : ℝ} (hL : 0 < L) :
    ∃ η₀ > 0, ∀ {η : ℝ} {f : ℤ → X → X}, IsSeqC11Perturbation S η L f →
      η ≤ η₀ →
      ∃ (h h_inv : ℤ → X → X) (M ρ : ℝ),
        0 < M ∧ 0 < ρ ∧
        (∀ n : ℤ, ContDiff ℝ 1 (h n) ∧ ContDiff ℝ 1 (h_inv n) ∧
          LeftInverse (h_inv n) (h n) ∧ RightInverse (h_inv n) (h n) ∧
          h n 0 = 0 ∧ h_inv n 0 = 0) ∧
        (∀ (n : ℤ) (v : X), h (n + 1) (B n v + f n v) = B n (h n v)) ∧
        (∀ (n : ℤ) (v z : X), S n v ≤ ρ →
          S n (fderiv ℝ (h n) v z) ≤ M * S n z ∧
          S n (fderiv ℝ (h_inv n) v z) ≤ M * S n z) := by
  obtain ⟨η₀, hη₀_pos, hshift⟩ :=
    dragicevic_zhang_zhang_c1_shift_linearization S B hdich hband hgap hnarrow hspec hL
  refine ⟨η₀, hη₀_pos, fun {η f} hf hη ↦ ?_⟩
  obtain ⟨Φ, hΦ_c1, hΦ_inv_c1, hΦ_fp, hconj⟩ := hshift hf hη
  have hΦ_inv_fp : IsSeqFiberPreserving Φ.symm := hΦ_fp.symm
  have hΦ0 : Φ 0 = 0 := apply_zero_eq_zero_of_seqNonlinearShift_conj hdich hf hconj
  have hΦ_inv0 : Φ.symm 0 = 0 :=
    inv_apply_zero_eq_zero_of_seqNonlinearShift_conj hdich hf Φ.left_inv hconj
  have hcont₁ : ContinuousAt (fderiv ℝ ⇑Φ) 0 := (hΦ_c1.continuous_fderiv one_ne_zero).continuousAt
  have hcont₂ : ContinuousAt (fderiv ℝ ⇑Φ.symm) 0 :=
    (hΦ_inv_c1.continuous_fderiv one_ne_zero).continuousAt
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hcont₁ 1 zero_lt_one
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp hcont₂ 1 zero_lt_one
  let M : ℝ := max ‖fderiv ℝ ⇑Φ 0‖ ‖fderiv ℝ ⇑Φ.symm 0‖ + 1
  let ρ : ℝ := min δ₁ δ₂ / 2
  have hM_pos : 0 < M := by
    have h0 : 0 ≤ max ‖fderiv ℝ ⇑Φ 0‖ ‖fderiv ℝ ⇑Φ.symm 0‖ :=
      (norm_nonneg _).trans (le_max_left _ _)
    linarith
  have hρ_pos : 0 < ρ := half_pos (lt_min hδ₁_pos hδ₂_pos)
  have hρ_lt₁ : ρ < δ₁ := (half_lt_self (lt_min hδ₁_pos hδ₂_pos)).trans_le (min_le_left _ _)
  have hρ_lt₂ : ρ < δ₂ := (half_lt_self (lt_min hδ₁_pos hδ₂_pos)).trans_le (min_le_right _ _)
  refine ⟨fiberCoordMap Φ, fiberCoordMap Φ.symm, M, ρ, hM_pos, hρ_pos, ?_, ?_, ?_⟩
  · intro n
    refine ⟨((seqEvalCLM S n).contDiff (n := 1)).comp
        (hΦ_c1.comp ((seqSingleCLM S n).contDiff (n := 1))),
      ((seqEvalCLM S n).contDiff (n := 1)).comp
        (hΦ_inv_c1.comp ((seqSingleCLM S n).contDiff (n := 1))),
      fiberCoordMap_leftInverse hΦ_fp hΦ0 Φ.left_inv n,
      fiberCoordMap_rightInverse hΦ_inv_fp hΦ_inv0 Φ.right_inv n,
      fiberCoordMap_zero hΦ0 n,
      fiberCoordMap_zero hΦ_inv0 n⟩
  · exact fiberCoordMap_conj hdich.hasSeqExpGrowth hf hΦ_fp hΦ0 hconj
  · intro n v z hv
    have hv_norm : ‖seqSingleCLM S n v‖ ≤ ρ := by rwa [norm_seqSingleCLM]
    have hdist₁ : dist (seqSingleCLM S n v) 0 < δ₁ := by
      rw [dist_zero_right]; exact hv_norm.trans_lt hρ_lt₁
    have hdist₂ : dist (seqSingleCLM S n v) 0 < δ₂ := by
      rw [dist_zero_right]; exact hv_norm.trans_lt hρ_lt₂
    have hop₁ : ‖fderiv ℝ ⇑Φ (seqSingleCLM S n v)‖ ≤ M := by
      have hd : ‖fderiv ℝ ⇑Φ (seqSingleCLM S n v) - fderiv ℝ ⇑Φ 0‖ < 1 := by
        simpa only [dist_eq_norm] using hδ₁ hdist₁
      have htri := norm_le_norm_add_norm_sub' (fderiv ℝ ⇑Φ (seqSingleCLM S n v)) (fderiv ℝ ⇑Φ 0)
      have hmax : ‖fderiv ℝ ⇑Φ 0‖ ≤ max ‖fderiv ℝ ⇑Φ 0‖ ‖fderiv ℝ ⇑Φ.symm 0‖ := le_max_left _ _
      dsimp only [M]; linarith
    have hop₂ : ‖fderiv ℝ ⇑Φ.symm (seqSingleCLM S n v)‖ ≤ M := by
      have hd : ‖fderiv ℝ ⇑Φ.symm (seqSingleCLM S n v) - fderiv ℝ ⇑Φ.symm 0‖ < 1 := by
        simpa only [dist_eq_norm] using hδ₂ hdist₂
      have htri := norm_le_norm_add_norm_sub' (fderiv ℝ ⇑Φ.symm (seqSingleCLM S n v))
        (fderiv ℝ ⇑Φ.symm 0)
      have hmax : ‖fderiv ℝ ⇑Φ.symm 0‖ ≤ max ‖fderiv ℝ ⇑Φ 0‖ ‖fderiv ℝ ⇑Φ.symm 0‖ :=
        le_max_right _ _
      dsimp only [M]; linarith
    refine ⟨?_, ?_⟩
    · rw [fderiv_fiberCoordMap_apply hΦ_c1 n v z]
      calc S n (seqEvalCLM S n (fderiv ℝ ⇑Φ (seqSingleCLM S n v) (seqSingleCLM S n z)))
          ≤ ‖fderiv ℝ ⇑Φ (seqSingleCLM S n v) (seqSingleCLM S n z)‖ := apply_seqEvalCLM_le S n _
        _ ≤ ‖fderiv ℝ ⇑Φ (seqSingleCLM S n v)‖ * ‖seqSingleCLM S n z‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ ⇑Φ (seqSingleCLM S n v)‖ * S n z := by rw [norm_seqSingleCLM]
        _ ≤ M * S n z := mul_le_mul_of_nonneg_right hop₁ ((S n).apply_nonneg z)
    · rw [fderiv_fiberCoordMap_apply hΦ_inv_c1 n v z]
      calc S n (seqEvalCLM S n (fderiv ℝ ⇑Φ.symm (seqSingleCLM S n v) (seqSingleCLM S n z)))
          ≤ ‖fderiv ℝ ⇑Φ.symm (seqSingleCLM S n v) (seqSingleCLM S n z)‖ :=
            apply_seqEvalCLM_le S n _
        _ ≤ ‖fderiv ℝ ⇑Φ.symm (seqSingleCLM S n v)‖ * ‖seqSingleCLM S n z‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ ⇑Φ.symm (seqSingleCLM S n v)‖ * S n z := by rw [norm_seqSingleCLM]
        _ ≤ M * S n z := mul_le_mul_of_nonneg_right hop₂ ((S n).apply_nonneg z)

end SmoothLinearization

/-! ### 4. Differentiable-at-`0` and locally Hölder linearization without spectral gap -/

section HolderDiffLinearization

private lemma exists_ball_max_norm_le_rpow {Y : Type*} [NormedAddCommGroup Y] {Φ : Y ≃ₜ Y} {ϱ : ℝ}
    (ho : (fun x : Y ↦ max ‖Φ x - x‖ ‖Φ.symm x - x‖) =o[𝓝 0] (fun x : Y ↦ ‖x‖ ^ (1 + ϱ)))
    {c : ℝ} (hc : 0 < c) :
    ∃ r > 0, ∀ z : Y, ‖z‖ < r → max ‖Φ z - z‖ ‖Φ.symm z - z‖ ≤ c * ‖z‖ ^ (1 + ϱ) := by
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp (ho.bound hc)
  refine ⟨r, hr_pos, fun z hz ↦ ?_⟩
  have hdist : dist z 0 < r := by rwa [dist_zero_right]
  have h := hr hdist
  have hmax_nn : 0 ≤ max ‖Φ z - z‖ ‖Φ.symm z - z‖ := (norm_nonneg _).trans (le_max_left _ _)
  have hrpow_nn : 0 ≤ ‖z‖ ^ (1 + ϱ) := Real.rpow_nonneg (norm_nonneg z) (1 + ϱ)
  rwa [Real.norm_of_nonneg hmax_nn, Real.norm_of_nonneg hrpow_nn] at h

private noncomputable def shiftTangencyModulus {Y : Type*} [NormedAddCommGroup Y] (Φ : Y ≃ₜ Y)
    (δ₀ : ℝ) (s : ℝ) : ℝ :=
  sSup ((fun z : Y ↦ max ‖Φ z - z‖ ‖Φ.symm z - z‖) '' Metric.closedBall 0 (min |s| δ₀))

private lemma shiftTangencyModulus_properties {Y : Type*} [NormedAddCommGroup Y] {Φ : Y ≃ₜ Y}
    (hΦ0 : Φ 0 = 0) {ϱ : ℝ} (hϱ : 0 < ϱ)
    (ho : (fun x : Y ↦ max ‖Φ x - x‖ ‖Φ.symm x - x‖) =o[𝓝 0] (fun x : Y ↦ ‖x‖ ^ (1 + ϱ))) :
    ∃ δ₀ > 0,
      (∀ s : ℝ, 0 ≤ shiftTangencyModulus Φ δ₀ s) ∧
      MonotoneOn (shiftTangencyModulus Φ δ₀) (Set.Ici 0) ∧
      (shiftTangencyModulus Φ δ₀ =o[𝓝 0] (fun s : ℝ ↦ |s| ^ (1 + ϱ))) ∧
      (∀ z : Y, ‖z‖ ≤ δ₀ →
        ‖Φ z - z‖ ≤ shiftTangencyModulus Φ δ₀ ‖z‖ ∧
        ‖Φ.symm z - z‖ ≤ shiftTangencyModulus Φ δ₀ ‖z‖) := by
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := exists_ball_max_norm_le_rpow ho zero_lt_one
  let δ₀ : ℝ := r₁ / 2
  have hδ₀_pos : 0 < δ₀ := half_pos hr₁_pos
  have hδ₀_lt : δ₀ < r₁ := half_lt_self hr₁_pos
  let ψ : Y → ℝ := fun z ↦ max ‖Φ z - z‖ ‖Φ.symm z - z‖
  have hΦ_symm0 : Φ.symm 0 = 0 := by
    calc Φ.symm 0 = Φ.symm (Φ 0) := by rw [hΦ0]
      _ = 0 := Φ.symm_apply_apply 0
  have hψ0 : ψ 0 = 0 := by simp [ψ, hΦ0, hΦ_symm0]
  have h0_mem : ∀ s : ℝ, (0 : Y) ∈ Metric.closedBall 0 (min |s| δ₀) := fun s ↦ by
    rw [Metric.mem_closedBall, dist_self]; exact le_min (abs_nonneg s) hδ₀_pos.le
  have hne : ∀ s : ℝ, (ψ '' Metric.closedBall 0 (min |s| δ₀)).Nonempty :=
    fun s ↦ ⟨ψ 0, 0, h0_mem s, rfl⟩
  have hbdd : ∀ s : ℝ, BddAbove (ψ '' Metric.closedBall 0 (min |s| δ₀)) := fun s ↦ by
    refine ⟨δ₀ ^ (1 + ϱ), ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hz_le : ‖z‖ ≤ δ₀ := by
      have hd : dist z 0 ≤ min |s| δ₀ := Metric.mem_closedBall.mp hz
      rw [dist_zero_right] at hd; exact hd.trans (min_le_right _ _)
    calc ψ z ≤ 1 * ‖z‖ ^ (1 + ϱ) := hr₁ z (hz_le.trans_lt hδ₀_lt)
      _ = ‖z‖ ^ (1 + ϱ) := one_mul _
      _ ≤ δ₀ ^ (1 + ϱ) := Real.rpow_le_rpow (norm_nonneg z) hz_le (by linarith)
  have hω_nonneg : ∀ s : ℝ, 0 ≤ shiftTangencyModulus Φ δ₀ s := fun s ↦ by
    rw [← hψ0]; exact le_csSup (hbdd s) ⟨0, h0_mem s, rfl⟩
  refine ⟨δ₀, hδ₀_pos, hω_nonneg, ?_, ?_, ?_⟩
  · intro s hs t ht hst
    refine csSup_le_csSup (hbdd t) (hne s) (Set.image_mono (Metric.closedBall_subset_closedBall ?_))
    rw [abs_of_nonneg hs, abs_of_nonneg ht]
    exact min_le_min_right δ₀ hst
  · rw [Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨rc, hrc_pos, hrc⟩ := exists_ball_max_norm_le_rpow ho hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min hrc_pos hδ₀_pos)] with s hs
    have hs_lt : |s| < min rc δ₀ := by simpa [Real.dist_eq] using hs
    have hs_rc : |s| < rc := hs_lt.trans_le (min_le_left _ _)
    have hrpow_nn : 0 ≤ |s| ^ (1 + ϱ) := Real.rpow_nonneg (abs_nonneg s) (1 + ϱ)
    rw [Real.norm_of_nonneg (hω_nonneg s), Real.norm_of_nonneg hrpow_nn]
    refine csSup_le (hne s) ?_
    rintro _ ⟨z, hz, rfl⟩
    have hz_abs : ‖z‖ ≤ |s| := by
      have hd : dist z 0 ≤ min |s| δ₀ := Metric.mem_closedBall.mp hz
      rw [dist_zero_right] at hd; exact hd.trans (min_le_left _ _)
    calc ψ z ≤ c * ‖z‖ ^ (1 + ϱ) := hrc z (hz_abs.trans_lt hs_rc)
      _ ≤ c * |s| ^ (1 + ϱ) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg z) hz_abs (by linarith)) hc.le
  · intro z hz
    have hz_mem : z ∈ Metric.closedBall 0 (min |‖z‖| δ₀) := by
      rw [Metric.mem_closedBall, dist_zero_right, abs_of_nonneg (norm_nonneg z)]
      exact le_min le_rfl hz
    have hle : ψ z ≤ shiftTangencyModulus Φ δ₀ ‖z‖ := le_csSup (hbdd ‖z‖) ⟨z, hz_mem, rfl⟩
    exact ⟨(le_max_left _ _).trans hle, (le_max_right _ _).trans hle⟩

/-- **Differentiable-at-`0` and Locally Hölder Shift Linearization** (Dragičević–Zhang–Zhang,
*Proc. London Math. Soc.* 121 (2020), 32–50, Lemma 4): for a sequence `B` of continuous linear
equivalences on a real Banach space `X` admitting a two-sided strong exponential dichotomy with
respect to an ambient-equivalent norm sequence `S`, if the complexification modulus spectrum of
`seqShiftCLE S B hdich.hasSeqExpGrowth` decomposes into ordered spectral bands satisfying the
narrow-band condition `HasNarrowSpectralBands` (without requiring `HasSpectralBandGap`), and
`0 < α₁ ≤ 1` satisfies `α₁ < spectralHolderBound r k hk_pos hk_lt a b`, then for every `L > 0`
there exists `η₀ > 0` such that every `C^{1,1}` perturbation `f` with derivative bound `η ≤ η₀`
admits a global fiber-preserving homeomorphism `Φ` on `BoundedSeqSpace S` conjugating
`seqNonlinearShift` to `seqShiftCLE`, simultaneously tangent to the identity at `0` to order
`1 + ϱ` (`ϱ ∈ (0, 1)`) and locally `α₁`-Hölder continuous on the closed ball of radius `ρ > 0`. -/
@[megatheorem_corollary]
theorem dragicevic_zhang_zhang_holder_diff_shift_linearization
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (S : ℤ → ModuleNorm ℝ X) [IsEquivNormSeq S]
    (B : ℤ → (X ≃L[ℝ] X)) (hdich : HasSeqStrongExpDichotomy S B)
    {r k : ℕ} (hk_pos : 1 ≤ k) (hk_lt : k < r) {a b : Fin r → ℝ}
    (hband : IsSpectralBandFamily r k a b)
    (hnarrow : HasNarrowSpectralBands r k a b)
    (hspec : complexModulusSpectrum
      (seqShiftCLE S B hdich.hasSeqExpGrowth : BoundedSeqSpace S →L[ℝ] BoundedSeqSpace S) =
      ⋃ i : Fin r, Set.Icc (a i) (b i))
    {α₁ : ℝ} (hα₁_pos : 0 < α₁) (hα₁_le_one : α₁ ≤ 1)
    (hα₁_lt : α₁ < spectralHolderBound r k hk_pos hk_lt a b)
    {L : ℝ} (hL : 0 < L) :
    ∃ η₀ > 0, ∀ {η : ℝ} {f : ℤ → X → X} (hf : IsSeqC11Perturbation S η L f),
      η ≤ η₀ →
      ∃ ϱ ∈ Set.Ioo (0 : ℝ) 1, ∃ L_hol > 0, ∃ ρ > 0,
        ∃ Φ : BoundedSeqSpace S ≃ₜ BoundedSeqSpace S,
          IsSeqFiberPreserving Φ ∧
          Semiconj Φ (seqNonlinearShift S B hdich.hasSeqExpGrowth hf)
            (seqShiftCLE S B hdich.hasSeqExpGrowth) ∧
          ((fun x : BoundedSeqSpace S ↦ max ‖Φ x - x‖ ‖Φ.symm x - x‖) =o[𝓝 0]
            (fun x : BoundedSeqSpace S ↦ ‖x‖ ^ (1 + ϱ))) ∧
          ∀ x y : BoundedSeqSpace S, ‖x‖ ≤ ρ → ‖y‖ ≤ ρ →
            max ‖Φ x - Φ y‖ ‖Φ.symm x - Φ.symm y‖ ≤ L_hol * ‖x - y‖ ^ α₁ := by
  obtain ⟨η₀, hη₀_pos, hlin⟩ := PaperLib.Dynamics.banach_spectral_band_linearization
    (seqShiftCLE S B hdich.hasSeqExpGrowth) (Equiv.addRight (1 : ℤ)) (seqCoordProjCLM S)
    (isIdempotentElem_seqCoordProjCLM S) (norm_seqCoordProjCLM_le_one S)
    (seqShiftCLE_comp_seqCoordProjCLM S B hdich.hasSeqExpGrowth)
    hk_pos hk_lt hband hnarrow hspec hα₁_pos hα₁_le_one hα₁_lt hL
  refine ⟨η₀, hη₀_pos, fun {η f} hf hη ↦ ?_⟩
  obtain ⟨hg_c1, hg0, hdg0, hdg_bd, hdg_lip, hg_comm⟩ :=
    seqPerturbationDiff_props S B hdich.hasSeqExpGrowth hf
  obtain ⟨ϱ, hϱ, L_hol, hL_hol, ρ, hρ, Φ, hΦ_comm, hΦ_conj, hΦ_o, hΦ_hol, _⟩ :=
    hlin hf.1 hη hg_c1 hg0 hdg0 hdg_bd hdg_lip hg_comm
  rw [seqPerturbationDiff_add_shift] at hΦ_conj
  exact ⟨ϱ, hϱ, L_hol, hL_hol, ρ, hρ, Φ,
    isSeqFiberPreserving_of_coordProj_comm hΦ_comm, hΦ_conj, hΦ_o, hΦ_hol⟩

/-- Nonautonomous fiberwise homeomorphism linearization simultaneously tangent to the identity of
order `1 + ϱ` at `0` (controlled by an `n`-uniform nonnegative monotone little-`o` modulus `ω`) and
locally `α₁`-Hölder continuous under the narrow-band condition without center spectral gap. -/
@[megatheorem_corollary]
theorem exists_seq_holder_diff_linearization_of_complexModulusSpectrum
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (S : ℤ → ModuleNorm ℝ X) [IsEquivNormSeq S]
    (B : ℤ → (X ≃L[ℝ] X)) (hdich : HasSeqStrongExpDichotomy S B)
    {r k : ℕ} (hk_pos : 1 ≤ k) (hk_lt : k < r) {a b : Fin r → ℝ}
    (hband : IsSpectralBandFamily r k a b)
    (hnarrow : HasNarrowSpectralBands r k a b)
    (hspec : complexModulusSpectrum
      (seqShiftCLE S B hdich.hasSeqExpGrowth : BoundedSeqSpace S →L[ℝ] BoundedSeqSpace S) =
      ⋃ i : Fin r, Set.Icc (a i) (b i))
    {α₁ : ℝ} (hα₁_pos : 0 < α₁) (hα₁_le_one : α₁ ≤ 1)
    (hα₁_lt : α₁ < spectralHolderBound r k hk_pos hk_lt a b)
    {L : ℝ} (hL : 0 < L) :
    ∃ η₀ > 0, ∀ {η : ℝ} {f : ℤ → X → X}, IsSeqC11Perturbation S η L f →
      η ≤ η₀ →
      ∃ (h : ℤ → (X ≃ₜ X)) (L_hol ϱ ρ δ₀ : ℝ) (ω : ℝ → ℝ),
        0 < L_hol ∧ 0 < ϱ ∧ ϱ < 1 ∧ 0 < ρ ∧ 0 < δ₀ ∧
        (∀ s : ℝ, 0 ≤ ω s) ∧ MonotoneOn ω (Set.Ici 0) ∧
        (ω =o[𝓝 0] (fun s : ℝ ↦ |s| ^ (1 + ϱ))) ∧
        (∀ n : ℤ, h n 0 = 0 ∧ (h n).symm 0 = 0) ∧
        (∀ (n : ℤ) (v : X), h (n + 1) (B n v + f n v) = B n (h n v)) ∧
        (∀ n : ℤ,
          ((fun v : X ↦ S n (h n v - v)) =o[𝓝 0] (fun v : X ↦ (S n v) ^ (1 + ϱ))) ∧
          ((fun v : X ↦ S n ((h n).symm v - v)) =o[𝓝 0] (fun v : X ↦ (S n v) ^ (1 + ϱ)))) ∧
        (∀ (n : ℤ) (v : X), S n v ≤ δ₀ →
          S n (h n v - v) ≤ ω (S n v) ∧ S n ((h n).symm v - v) ≤ ω (S n v)) ∧
        (∀ (n : ℤ) (x y : X), S n x ≤ ρ → S n y ≤ ρ →
          S n (h n x - h n y) ≤ L_hol * (S n (x - y)) ^ α₁ ∧
          S n ((h n).symm x - (h n).symm y) ≤ L_hol * (S n (x - y)) ^ α₁) := by
  obtain ⟨η₀, hη₀_pos, hshift⟩ := dragicevic_zhang_zhang_holder_diff_shift_linearization
    S B hdich hk_pos hk_lt hband hnarrow hspec hα₁_pos hα₁_le_one hα₁_lt hL
  refine ⟨η₀, hη₀_pos, fun {η f} hf hη ↦ ?_⟩
  obtain ⟨ϱ, ⟨hϱ_pos, hϱ_lt⟩, L_hol, hL_hol, ρ, hρ_pos, Φ, hΦ_fp, hconj, ho, hhol⟩ := hshift hf hη
  have hΦ_symm_fp : IsSeqFiberPreserving Φ.symm := hΦ_fp.symm (Φ := Φ.toEquiv)
  have hΦ0 : Φ 0 = 0 := apply_zero_eq_zero_of_seqNonlinearShift_conj hdich hf hconj
  have hΦ_symm0 : Φ.symm 0 = 0 := inv_apply_zero_eq_zero_of_seqNonlinearShift_conj
    hdich hf Φ.left_inv hconj
  let h : ℤ → (X ≃ₜ X) := fun n ↦
    { toFun := fiberCoordMap Φ n
      invFun := fiberCoordMap Φ.symm n
      left_inv := fiberCoordMap_leftInverse hΦ_fp hΦ0 Φ.left_inv n
      right_inv := fiberCoordMap_rightInverse hΦ_symm_fp hΦ_symm0 Φ.right_inv n
      continuous_toFun := (seqEvalCLM S n).continuous.comp
        (Φ.continuous.comp (seqSingleCLM S n).continuous)
      continuous_invFun := (seqEvalCLM S n).continuous.comp
        (Φ.symm.continuous.comp (seqSingleCLM S n).continuous) }
  obtain ⟨δ₀, hδ₀_pos, hω_nn, hω_mono, hω_o, hω_bd⟩ :=
    shiftTangencyModulus_properties hΦ0 hϱ_pos ho
  let ω : ℝ → ℝ := shiftTangencyModulus Φ δ₀
  have hmod_fiber : ∀ (n : ℤ) (v : X), S n v ≤ δ₀ →
      S n (h n v - v) ≤ ω (S n v) ∧ S n ((h n).symm v - v) ≤ ω (S n v) := fun n v hv ↦ by
    have hz_le : ‖seqSingleCLM S n v‖ ≤ δ₀ := by rwa [norm_seqSingleCLM]
    obtain ⟨hb₁, hb₂⟩ := hω_bd (seqSingleCLM S n v) hz_le
    rw [norm_seqSingleCLM] at hb₁ hb₂
    have heq₁ : h n v - v = seqEvalCLM S n (Φ (seqSingleCLM S n v) - seqSingleCLM S n v) := by
      change fiberCoordMap Φ n v - v = _
      rw [map_sub, seqEvalCLM_seqSingleCLM_self]; rfl
    have heq₂ : (h n).symm v - v =
        seqEvalCLM S n (Φ.symm (seqSingleCLM S n v) - seqSingleCLM S n v) := by
      change fiberCoordMap Φ.symm n v - v = _
      rw [map_sub, seqEvalCLM_seqSingleCLM_self]; rfl
    exact ⟨by rw [heq₁]; exact (apply_seqEvalCLM_le S n _).trans hb₁,
      by rw [heq₂]; exact (apply_seqEvalCLM_le S n _).trans hb₂⟩
  refine ⟨h, L_hol, ϱ, ρ, δ₀, ω, hL_hol, hϱ_pos, hϱ_lt, hρ_pos, hδ₀_pos, hω_nn, hω_mono, hω_o,
    fun n ↦ ⟨fiberCoordMap_zero hΦ0 n, fiberCoordMap_zero hΦ_symm0 n⟩,
    fiberCoordMap_conj hdich.hasSeqExpGrowth hf hΦ_fp hΦ0 hconj, ?_, hmod_fiber, ?_⟩
  · intro n
    have hcont_Sn : Continuous (S n) := (IsEquivNormSeq.equiv_norm (S := S) n).continuous
    have htend_Sn : Tendsto (S n) (𝓝 0) (𝓝 0) := by
      have ht := hcont_Sn.tendsto (0 : X)
      rwa [(S n).apply_zero] at ht
    have hω_comp : (fun v : X ↦ ω (S n v)) =o[𝓝 0] (fun v : X ↦ (S n v) ^ (1 + ϱ)) := by
      have hc := hω_o.comp_tendsto htend_Sn
      refine hc.congr' EventuallyEq.rfl (Eventually.of_forall fun v ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [abs_of_nonneg ((S n).apply_nonneg v)]
    have hev_δ₀ : ∀ᶠ v : X in 𝓝 0, S n v ≤ δ₀ :=
      (htend_Sn.eventually (Iio_mem_nhds hδ₀_pos)).mono fun _ hv ↦ le_of_lt hv
    have hbig₁ : (fun v : X ↦ S n (h n v - v)) =O[𝓝 0] (fun v : X ↦ ω (S n v)) := by
      refine Asymptotics.IsBigO.of_bound 1 (hev_δ₀.mono fun v hv ↦ ?_)
      rw [one_mul, Real.norm_of_nonneg ((S n).apply_nonneg _),
        Real.norm_of_nonneg (hω_nn (S n v))]
      exact (hmod_fiber n v hv).1
    have hbig₂ : (fun v : X ↦ S n ((h n).symm v - v)) =O[𝓝 0] (fun v : X ↦ ω (S n v)) := by
      refine Asymptotics.IsBigO.of_bound 1 (hev_δ₀.mono fun v hv ↦ ?_)
      rw [one_mul, Real.norm_of_nonneg ((S n).apply_nonneg _),
        Real.norm_of_nonneg (hω_nn (S n v))]
      exact (hmod_fiber n v hv).2
    exact ⟨hbig₁.trans_isLittleO hω_comp, hbig₂.trans_isLittleO hω_comp⟩
  · intro n x y hx hy
    have hx_norm : ‖seqSingleCLM S n x‖ ≤ ρ := by rwa [norm_seqSingleCLM]
    have hy_norm : ‖seqSingleCLM S n y‖ ≤ ρ := by rwa [norm_seqSingleCLM]
    obtain ⟨hh₁, hh₂⟩ := max_le_iff.mp
      (hhol (seqSingleCLM S n x) (seqSingleCLM S n y) hx_norm hy_norm)
    rw [← map_sub (seqSingleCLM S n) x y, norm_seqSingleCLM] at hh₁ hh₂
    have heq₁ : h n x - h n y = seqEvalCLM S n (Φ (seqSingleCLM S n x) - Φ (seqSingleCLM S n y)) :=
      (map_sub (seqEvalCLM S n) _ _).symm
    have heq₂ : (h n).symm x - (h n).symm y =
        seqEvalCLM S n (Φ.symm (seqSingleCLM S n x) - Φ.symm (seqSingleCLM S n y)) :=
      (map_sub (seqEvalCLM S n) _ _).symm
    exact ⟨by rw [heq₁]; exact (apply_seqEvalCLM_le S n _).trans hh₁,
      by rw [heq₂]; exact (apply_seqEvalCLM_le S n _).trans hh₂⟩

end HolderDiffLinearization

/-! ### 5. Unconditional base case and Hölder-exponent sharpness under standard Lean axioms -/

section BaseCaseAndSharpness

/-- Unconditional base case under standard Lean axioms: for the identically zero perturbation
`f = 0`, the identity homeomorphism `Homeomorph.refl (BoundedSeqSpace S)` is a global
fiber-preserving `C^1` diffeomorphism conjugating `seqNonlinearShift` to `seqShiftCLE`, tangent to
the identity to order `1 + ϱ` for every `ϱ ∈ (0, 1)`, and `α₁`-Hölder continuous with constant `1`
on the closed ball of radius `1 / 2` for every `α₁ ≤ 1`. -/
theorem exists_id_shift_linearization_of_zero_perturbation
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : ℤ → ModuleNorm ℝ X) [IsEquivNormSeq S]
    (B : ℤ → (X ≃L[ℝ] X)) (hB : HasSeqExpGrowth S B)
    {η L α₁ ϱ : ℝ} (hη : 0 < η) (hL : 0 < L) (hα₁_le_one : α₁ ≤ 1) :
    ∃ Φ : BoundedSeqSpace S ≃ₜ BoundedSeqSpace S,
      ContDiff ℝ 1 Φ ∧ ContDiff ℝ 1 Φ.symm ∧ IsSeqFiberPreserving Φ ∧
      Semiconj Φ (seqNonlinearShift S B hB (isSeqC11Perturbation_zero S hη hL))
        (seqShiftCLE S B hB) ∧
      ((fun x : BoundedSeqSpace S ↦ max ‖Φ x - x‖ ‖Φ.symm x - x‖) =o[𝓝 0]
        (fun x : BoundedSeqSpace S ↦ ‖x‖ ^ (1 + ϱ))) ∧
      ∀ x y : BoundedSeqSpace S, ‖x‖ ≤ 1 / 2 → ‖y‖ ≤ 1 / 2 →
        max ‖Φ x - Φ y‖ ‖Φ.symm x - Φ.symm y‖ ≤ 1 * ‖x - y‖ ^ α₁ := by
  refine ⟨Homeomorph.refl (BoundedSeqSpace S), contDiff_id, contDiff_id, IsSeqFiberPreserving.id,
    fun x ↦ by ext n; simp, ?_, fun x y hx hy ↦ ?_⟩
  · simp
  · simp only [Homeomorph.refl_apply, Homeomorph.refl_symm, id_eq, max_self, one_mul]
    by_cases hxy : ‖x - y‖ = 0
    · rw [hxy]; exact Real.rpow_nonneg le_rfl α₁
    · have hpos : 0 < ‖x - y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hxy)
      have hle1 : ‖x - y‖ ≤ 1 := by
        calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
          _ ≤ 1 / 2 + 1 / 2 := add_le_add hx hy
          _ = 1 := by norm_num
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos hle1 hα₁_le_one

/-- Sharpness of `α₁ ≤ 1` in `dragicevic_zhang_zhang_holder_diff_shift_linearization` (proved
under standard Lean axioms): on any nontrivial real normed space `Y` (in particular
`BoundedSeqSpace S` whenever `X` is nontrivial), for every radius `ρ > 0`, constant `L : ℝ`, and
exponent `α₁ > 1`, there exists no injective map `h : Y → Y` satisfying the local Hölder bound
`‖h x - h y‖ ≤ L * ‖x - y‖ ^ α₁` on the closed ball of radius `ρ` around `0`. -/
theorem not_exists_injective_closedBall_holder_of_one_lt
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Nontrivial Y]
    {ρ L α₁ : ℝ} (hρ : 0 < ρ) (hα₁ : 1 < α₁) :
    ¬ ∃ h : Y → Y, Injective h ∧
      ∀ x y : Y, ‖x‖ ≤ ρ → ‖y‖ ≤ ρ → ‖h x - h y‖ ≤ L * ‖x - y‖ ^ α₁ := by
  rintro ⟨h, hinj, hhol⟩
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : Y)
  have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
  let u : Y := (ρ / ‖v₀‖) • v₀
  have hu_norm : ‖u‖ = ρ := by
    rw [norm_smul, Real.norm_of_nonneg (div_pos hρ hv₀_pos).le, div_mul_cancel₀ ρ hv₀_pos.ne']
  have hu_ne : u ≠ 0 := fun hu0 ↦ by rw [hu0, norm_zero] at hu_norm; linarith
  have hbound : ∀ N : ℕ, 1 ≤ N →
      ‖h u - h 0‖ ≤ (L * ρ ^ α₁) * Real.exp (-((α₁ - 1) * Real.log (N : ℝ))) := by
    intro N hN
    have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    let x : ℕ → Y := fun j ↦ ((j : ℝ) / (N : ℝ)) • u
    have hx_norm : ∀ j : ℕ, j ≤ N → ‖x j‖ ≤ ρ := fun j hj ↦ by
      have hj_nn : 0 ≤ (j : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg j) hN_pos.le
      have hj_le : (j : ℝ) / (N : ℝ) ≤ 1 :=
        div_le_one_of_le₀ (Nat.cast_le.mpr hj) hN_pos.le
      rw [norm_smul, Real.norm_of_nonneg hj_nn, hu_norm]
      exact mul_le_of_le_one_left hρ.le hj_le
    have hstep_sum : ∀ k : ℕ, k ≤ N →
        ‖h (x k) - h (x 0)‖ ≤ (k : ℝ) * (L * (ρ / (N : ℝ)) ^ α₁) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have hk_le : k ≤ N := Nat.le_of_succ_le hk
        have hdiff : x (k + 1) - x k = ((1 : ℝ) / (N : ℝ)) • u := by
          simp only [x, Nat.cast_add, Nat.cast_one, add_div, add_smul, one_div, add_sub_cancel_left]
        have hdiff_norm : ‖x (k + 1) - x k‖ = ρ / (N : ℝ) := by
          rw [hdiff, norm_smul, Real.norm_of_nonneg (div_pos zero_lt_one hN_pos).le, hu_norm,
            one_div_mul_eq_div]
        have h1 : ‖h (x (k + 1)) - h (x k)‖ ≤ L * (ρ / (N : ℝ)) ^ α₁ := by
          simpa only [hdiff_norm] using hhol (x (k + 1)) (x k) (hx_norm _ hk) (hx_norm _ hk_le)
        calc ‖h (x (k + 1)) - h (x 0)‖
            = ‖(h (x (k + 1)) - h (x k)) + (h (x k) - h (x 0))‖ := by abel_nf
          _ ≤ ‖h (x (k + 1)) - h (x k)‖ + ‖h (x k) - h (x 0)‖ := norm_add_le _ _
          _ ≤ L * (ρ / (N : ℝ)) ^ α₁ + (k : ℝ) * (L * (ρ / (N : ℝ)) ^ α₁) :=
              add_le_add h1 (ih hk_le)
          _ = ((k + 1 : ℕ) : ℝ) * (L * (ρ / (N : ℝ)) ^ α₁) := by push_cast; ring
    have hxN : x N = u := by simp only [x, div_self hN_pos.ne', one_smul]
    have hx0 : x 0 = 0 := by simp [x]
    have hN_est := hstep_sum N le_rfl
    rw [hxN, hx0] at hN_est
    refine hN_est.trans_eq ?_
    rw [Real.div_rpow hρ.le hN_pos.le α₁, div_eq_mul_inv, ← Real.rpow_neg hN_pos.le α₁]
    have hexp' : (N : ℝ) * (N : ℝ) ^ (-α₁) = (N : ℝ) ^ (1 + -α₁) := by
      rw [Real.rpow_add hN_pos 1 (-α₁), Real.rpow_one]
    rw [show (N : ℝ) * (L * (ρ ^ α₁ * (N : ℝ) ^ (-α₁))) =
      (L * ρ ^ α₁) * ((N : ℝ) * (N : ℝ) ^ (-α₁)) by ring, hexp', Real.rpow_def_of_pos hN_pos]
    congr 2; ring
  have hlog_bot : Tendsto (fun N : ℕ ↦ -((α₁ - 1) * Real.log (N : ℝ))) atTop atBot :=
    tendsto_neg_atTop_atBot.comp
      (Tendsto.const_mul_atTop (sub_pos.mpr hα₁)
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  have htend_exp : Tendsto (fun N : ℕ ↦ Real.exp (-((α₁ - 1) * Real.log (N : ℝ)))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hlog_bot
  have htend : Tendsto (fun N : ℕ ↦
      (L * ρ ^ α₁) * Real.exp (-((α₁ - 1) * Real.log (N : ℝ)))) atTop (𝓝 0) := by
    simpa only [mul_zero] using htend_exp.const_mul (L * ρ ^ α₁)
  have hle0 : ‖h u - h 0‖ ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds htend (eventually_atTop.mpr ⟨1, hbound⟩)
  have heq : h u = h 0 := sub_eq_zero.mp (norm_le_zero_iff.mp hle0)
  exact hu_ne (hinj heq)

end BaseCaseAndSharpness

/-! ### 6. Hyperbolicity sharpness check for `banach_spectral_band_linearization` -/

/-- Sharpness of hyperbolicity in `PaperLib.Dynamics.banach_spectral_band_linearization` (proved
under standard Lean axioms): for the non-hyperbolic identity map `id : ℝ → ℝ` and arbitrary
bounds `η > 0` and `L > 0`, there exists a global `C^{1,1}` perturbation `g : ℝ → ℝ` vanishing to
first order at `0` with `‖fderiv ℝ g x‖ ≤ η` and `L`-Lipschitz Fréchet derivative such that no
bijection `Φ : ℝ ≃ ℝ` conjugates `x ↦ x + g x` to `id`. -/
theorem exists_nonlinearizable_c11_perturbation_id {η L : ℝ} (hη : 0 < η) (hL : 0 < L) :
    ∃ g : ℝ → ℝ, ContDiff ℝ 1 g ∧ g 0 = 0 ∧ fderiv ℝ g 0 = 0 ∧
      (∀ x : ℝ, ‖fderiv ℝ g x‖ ≤ η) ∧
      (∀ x y : ℝ, ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ L * ‖x - y‖) ∧
      ¬ ∃ Φ : ℝ ≃ ℝ, Semiconj Φ (fun x ↦ x + g x) id := by
  let c : ℝ := min (η / 2) (L / 4)
  have hc_pos : 0 < c := lt_min (half_pos hη) (by positivity)
  let g : ℝ → ℝ := fun x ↦ c * (x ^ 2 / (1 + x ^ 2))
  have hden_pos : ∀ x : ℝ, 0 < 1 + x ^ 2 := fun x ↦ by positivity
  have hden_ne : ∀ x : ℝ, 1 + x ^ 2 ≠ 0 := fun x ↦ (hden_pos x).ne'
  have hderiv : ∀ x : ℝ, HasDerivAt g (c * (2 * x / (1 + x ^ 2) ^ 2)) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    have h2 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * x) x := by simpa using h1.const_add 1
    have hq := h1.div h2 (hden_ne x)
    convert hq.const_mul c using 1
    field_simp [hden_ne x]; ring
  have hderiv2 : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ c * (2 * t / (1 + t ^ 2) ^ 2))
      (c * (2 * (1 - 3 * x ^ 2) / (1 + x ^ 2) ^ 3)) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by simpa using (hasDerivAt_id x).const_mul 2
    have ha : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).const_add 1
    have h2 : HasDerivAt (fun t : ℝ ↦ (1 + t ^ 2) ^ 2) (2 * (1 + x ^ 2) * (2 * x)) x := by
      convert ha.mul ha using 1
      · funext t; dsimp only [Pi.mul_apply]; ring
      · ring
    have hq := h1.div h2 (pow_ne_zero 2 (hden_ne x))
    convert hq.const_mul c using 1
    field_simp [hden_ne x]; ring
  have hnorm_d1 : ∀ x : ℝ, ‖c * (2 * x / (1 + x ^ 2) ^ 2)‖ ≤ η := fun x ↦ by
    have hle1 : |2 * x| ≤ 1 + x ^ 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x - 1), sq_nonneg (x + 1)]
    have hfrac : |2 * x / (1 + x ^ 2) ^ 2| ≤ 1 := by
      rw [abs_div, abs_of_pos (pow_pos (hden_pos x) 2), div_le_one (pow_pos (hden_pos x) 2)]
      nlinarith [sq_nonneg (1 + x ^ 2 - 1)]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hc_pos]
    have hc_le : c ≤ η / 2 := min_le_left _ _
    nlinarith
  have hnorm_d2 : ∀ x : ℝ, ‖c * (2 * (1 - 3 * x ^ 2) / (1 + x ^ 2) ^ 3)‖ ≤ L := fun x ↦ by
    have hfrac : |2 * (1 - 3 * x ^ 2) / (1 + x ^ 2) ^ 3| ≤ 4 := by
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (pow_pos (hden_pos x) 3), div_le_iff₀ (pow_pos (hden_pos x) 3)]
      have : |1 - 3 * x ^ 2| ≤ 2 * (1 + x ^ 2) ^ 3 := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg x, sq_nonneg (x ^ 2 - 1)]
      nlinarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hc_pos]
    have hc_le : c ≤ L / 4 := min_le_right _ _
    nlinarith
  have hfderiv_eq : ∀ x : ℝ, fderiv ℝ g x =
      (c * (2 * x / (1 + x ^ 2) ^ 2)) • ContinuousLinearMap.id ℝ ℝ := fun x ↦ by
    ext
    have h := (hderiv x).hasFDerivAt.fderiv
    simp [h]
  refine ⟨g, ?_, by simp [g], ?_, ?_, ?_, ?_⟩
  · rw [contDiff_one_iff_fderiv]
    refine ⟨fun x ↦ (hderiv x).differentiableAt, ?_⟩
    have heq : fderiv ℝ g = fun x ↦
        (c * (2 * x / (1 + x ^ 2) ^ 2)) • ContinuousLinearMap.id ℝ ℝ := funext hfderiv_eq
    rw [heq]
    exact (Differentiable.continuous fun x ↦ (hderiv2 x).differentiableAt).smul continuous_const
  · simp [hfderiv_eq]
  · intro x
    rw [hfderiv_eq, norm_smul, ContinuousLinearMap.norm_id, mul_one]
    exact hnorm_d1 x
  · intro x y
    rw [hfderiv_eq x, hfderiv_eq y, ← sub_smul, norm_smul,
      ContinuousLinearMap.norm_id, mul_one]
    exact Convex.norm_image_sub_le_of_norm_deriv_le
      (fun z _ ↦ (hderiv2 z).differentiableAt) (fun z _ ↦ by
        rw [(hderiv2 z).deriv]; exact hnorm_d2 z) convex_univ (Set.mem_univ y) (Set.mem_univ x)
  · rintro ⟨Φ, hconj⟩
    have h1 := hconj 1
    simp only [id_eq] at h1
    have hne : (1 : ℝ) + g 1 ≠ 1 := by
      simp only [g, ne_eq, add_eq_left]
      positivity
    exact hne (Φ.injective h1)

end PaperLib.Dynamics
