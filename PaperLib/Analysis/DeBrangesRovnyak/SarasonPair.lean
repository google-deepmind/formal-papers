/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HardySpace.ModelSpace
public import PaperLib.Analysis.DeBrangesRovnyak.ExtremeSymbol
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Sarason Pair Space, Cauchy–Szegő Kernel Totality, and Shift Perturbation

For bounded holomorphic disc symbols $a, b \in H^\infty_b(B(0, 1))$, Sarason's pair space
$\mathcal{G}_{a, b} = \{(f, f^+) \in H^2(\mathbb{T}) \oplus_2 H^2(\mathbb{T}) :
T_b^\dagger f + T_a^\dagger f^+ = 0\}$ is a closed Hilbert subspace of
`WithLp 2 (HardySpace × HardySpace)`. When $(a, b)$ is a Pythagorean pair
(`Complex.IsPythagoreanPair a b`), $\pi_1 : \mathcal{G}_{a, b} \to H^2(\mathbb{T})$ is injective,
the reproducing kernel pairs $K_w = (k_w - \overline{b(w)}\,T_b k_w, -\overline{b(w)}\,T_a k_w)$
reproduce point evaluation at $w \in B(0, 1)$ with dense span, and $\mathcal{G}_{a, b}$ contains
the symbol pair $(T_b e_0, T_a e_0 - a(0)^{-1} e_0)$, shifted symbol pair
$(S^* T_b e_0, S^* T_a e_0)$, and Cauchy–Szegő kernel pairs
$(k_w, -(\overline{b(w)}/\overline{a(w)}) k_w)$ with dense span. Moreover, $\mathcal{G}_{a, b}$
carries the contractive backward shift $X = S^* \oplus S^*$ and bounded forward shift $Y$
satisfying $X Y = I$, $X^\dagger = Y - (b, b^+) \otimes (S^* b, S^* a)^*$, and
$\ker(X^\dagger - \mu I) = \bot$ for all $\mu \in \mathbb{C}$.

## Main declarations

- Pair space & projections: `DeBrangesRovnyak.sarasonPairSubmodule`,
  `DeBrangesRovnyak.isClosed_sarasonPairSubmodule`,
  `DeBrangesRovnyak.mem_sarasonPairSubmodule_iff`, `DeBrangesRovnyak.SarasonPairSpace`,
  `DeBrangesRovnyak.SarasonPairSpace.fstCLM`, `DeBrangesRovnyak.SarasonPairSpace.sndCLM`,
  `DeBrangesRovnyak.SarasonPairSpace.injective_fstCLM`.
- Kernel & symbol pairs: `DeBrangesRovnyak.SarasonPairSpace.reproducingKernel`,
  `DeBrangesRovnyak.SarasonPairSpace.inner_reproducingKernel`,
  `DeBrangesRovnyak.SarasonPairSpace.inner_reproducingKernel_reproducingKernel`,
  `DeBrangesRovnyak.SarasonPairSpace.dense_span_reproducingKernel`,
  `DeBrangesRovnyak.SarasonPairSpace.symbolPair`,
  `DeBrangesRovnyak.SarasonPairSpace.shiftedSymbolPair`,
  `DeBrangesRovnyak.SarasonPairSpace.szegoPair`,
  `DeBrangesRovnyak.SarasonPairSpace.norm_szegoPair_sq`,
  `DeBrangesRovnyak.SarasonPairSpace.topologicalClosure_span_szegoPair`.
- Shifts & point spectra: `DeBrangesRovnyak.sarasonBackwardShift`,
  `DeBrangesRovnyak.sarasonForwardShift`,
  `DeBrangesRovnyak.sarasonBackwardShift_comp_sarasonForwardShift`,
  `DeBrangesRovnyak.adjoint_sarasonBackwardShift`,
  `DeBrangesRovnyak.ker_adjoint_sarasonBackwardShift_sub_smul_eq_bot`,
  `DeBrangesRovnyak.ker_sarasonBackwardShift_sub_conj_smul`,
  `DeBrangesRovnyak.ker_sarasonBackwardShift_sub_smul_eq_bot_of_one_le_norm`.

## References

* Emmanuel Fricain, Jaydeb Sarkar, *The Cowen-Douglas class and de Branges-Rovnyak spaces*,
  arXiv:2504.04068 (2025) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Submodule Topology
open scoped ENNReal InnerProduct InnerProductSpace NNReal lp

namespace DeBrangesRovnyak

open TauCeti
open scoped DeBrangesRovnyak

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)

private abbrev L2T := Lp ℂ 2 μT

private abbrev LinfT := Lp ℂ ∞ μT

private lemma haar_vol : (volume : Measure UnitAddCircle) = μT := by
  simp [μT, AddCircle.volume_eq_smul_haarAddCircle]

/-! ### Hardy-space shift and analytic Toeplitz commutator helpers -/

private lemma hardyBasis_zero_eq_reproducingKernel :
    hardyBasis 0 = HardySpace.reproducingKernel ⟨0, mem_ball_self zero_lt_one⟩ := by
  apply hardyBasis.repr.injective; ext n
  rw [HilbertBasis.repr_self, lp.single_apply, HardySpace.hardyBasis_repr_reproducingKernel]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [hn, zero_pow hn]

private lemma adjoint_analyticToeplitz_hardyBasis_zero
    (c : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) :
    ((analyticToeplitz c)†) (hardyBasis 0) =
      starRingEnd ℂ (Complex.evalHInftyDisc c 0) • hardyBasis 0 := by
  have h := adjoint_analyticToeplitz_reproducingKernel c ⟨0, mem_ball_self zero_lt_one⟩
  rwa [← hardyBasis_zero_eq_reproducingKernel] at h

private lemma evalHInftyDisc_zero_conj_of_isPythagoreanPair
    {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)} (hab : Complex.IsPythagoreanPair a b) :
    starRingEnd ℂ (Complex.evalHInftyDisc a 0) = Complex.evalHInftyDisc a 0 := by
  obtain ⟨_, _, _, _, ha0_im, _⟩ := Complex.isPythagoreanPair_iff.mp hab
  exact Complex.ext rfl (by simp [ha0_im])

private lemma hardyBackwardShift_reproducingKernel (w : ball (0 : ℂ) 1) :
    hardyBackwardShift (HardySpace.reproducingKernel w) =
      starRingEnd ℂ (w : ℂ) • HardySpace.reproducingKernel w := by
  simpa only [HardySpace.genSzegoKernel_zero] using hardyBackwardShift_genSzegoKernel_zero w

private lemma hardyBackwardShift_comp_hardyShift :
    hardyBackwardShift ∘L hardyShift = (1 : HardySpace →L[ℂ] HardySpace) := by
  refine ContinuousLinearMap.ext fun f ↦ hardyBasis.repr.injective ?_; ext k
  rw [ContinuousLinearMap.comp_apply, hardyBasis_repr_hardyBackwardShift, one_apply_eq_self,
    HilbertBasis.repr_apply_apply, ← ContinuousLinearMap.adjoint_inner_left,
    ← hardyBackwardShift_def, hardyBackwardShift_hardyBasis_succ, ← HilbertBasis.repr_apply_apply]

private lemma hardyShift_comp_hardyBackwardShift_add_rankOne :
    hardyShift ∘L hardyBackwardShift +
      InnerProductSpace.rankOne ℂ (hardyBasis 0) (hardyBasis 0) =
        (1 : HardySpace →L[ℂ] HardySpace) := by
  refine ContinuousLinearMap.ext fun f ↦ hardyBasis.repr.injective ?_; ext k
  rw [add_apply, ContinuousLinearMap.comp_apply, InnerProductSpace.rankOne_apply,
    one_apply_eq_self, map_add, map_smul, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, HilbertBasis.repr_self, lp.single_apply]
  cases k with
  | zero =>
    have h0 : hardyBasis.repr (hardyShift (hardyBackwardShift f)) 0 = 0 := by
      rw [HilbertBasis.repr_apply_apply, ← ContinuousLinearMap.adjoint_inner_left,
        ← hardyBackwardShift_def, hardyBackwardShift_hardyBasis_zero, inner_zero_left]
    rw [h0, zero_add, Pi.single_eq_same, mul_one, ← HilbertBasis.repr_apply_apply]
  | succ n =>
    rw [Pi.single_eq_of_ne (Nat.succ_ne_zero n), mul_zero, add_zero,
      HilbertBasis.repr_apply_apply, ← ContinuousLinearMap.adjoint_inner_left,
      ← hardyBackwardShift_def, hardyBackwardShift_hardyBasis_succ,
      ← HilbertBasis.repr_apply_apply, hardyBasis_repr_hardyBackwardShift]

private lemma analyticToeplitz_comp_hardyShift (c : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) :
    analyticToeplitz c ∘L hardyShift = hardyShift ∘L analyticToeplitz c := by
  rw [← analyticToeplitz_hInftyCoord, ← analyticToeplitz_mul, mul_comm, analyticToeplitz_mul]

private lemma adjoint_analyticToeplitz_comp_hardyBackwardShift
    (c : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) :
    (analyticToeplitz c)† ∘L hardyBackwardShift = hardyBackwardShift ∘L (analyticToeplitz c)† := by
  have hadj := congrArg ContinuousLinearMap.adjoint (analyticToeplitz_comp_hardyShift c)
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    ← hardyBackwardShift_def] at hadj
  exact hadj.symm

private lemma adjoint_analyticToeplitz_hardyBackwardShift
    (c : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) (f : HardySpace) :
    ((analyticToeplitz c)†) (hardyBackwardShift f) =
      hardyBackwardShift (((analyticToeplitz c)†) f) :=
  DFunLike.congr_fun (adjoint_analyticToeplitz_comp_hardyBackwardShift c) f

private lemma hardyBackwardShift_comp_analyticToeplitz
    (c : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) :
    hardyBackwardShift ∘L analyticToeplitz c = analyticToeplitz c ∘L hardyBackwardShift +
      InnerProductSpace.rankOne ℂ
        (hardyBackwardShift (analyticToeplitz c (hardyBasis 0))) (hardyBasis 0) := by
  refine ContinuousLinearMap.ext fun g ↦ ?_
  have hg := DFunLike.congr_fun hardyShift_comp_hardyBackwardShift_add_rankOne g
  rw [add_apply, ContinuousLinearMap.comp_apply, InnerProductSpace.rankOne_apply,
    one_apply_eq_self] at hg
  have hcomm := DFunLike.congr_fun (analyticToeplitz_comp_hardyShift c) (hardyBackwardShift g)
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at hcomm
  have hleft := DFunLike.congr_fun hardyBackwardShift_comp_hardyShift
    (analyticToeplitz c (hardyBackwardShift g))
  rw [ContinuousLinearMap.comp_apply, one_apply_eq_self] at hleft
  rw [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.comp_apply,
    InnerProductSpace.rankOne_apply]
  conv_lhs => rw [← hg]
  rw [map_add, map_smul, hcomm, map_add, hleft, map_smul]

private lemma adjoint_analyticToeplitz_hardyShift
    (c : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) (g : HardySpace) :
    ((analyticToeplitz c)†) (hardyShift g) = hardyShift (((analyticToeplitz c)†) g) +
      ⟪hardyBackwardShift (analyticToeplitz c (hardyBasis 0)), g⟫_ℂ • hardyBasis 0 := by
  have hadj := congrArg ContinuousLinearMap.adjoint (hardyBackwardShift_comp_analyticToeplitz c)
  rw [ContinuousLinearMap.adjoint_comp, map_add, ContinuousLinearMap.adjoint_comp,
    InnerProductSpace.adjoint_rankOne, hardyBackwardShift_def,
    ContinuousLinearMap.adjoint_adjoint, ← hardyBackwardShift_def] at hadj
  simpa only [ContinuousLinearMap.comp_apply, add_apply,
    InnerProductSpace.rankOne_apply] using DFunLike.congr_fun hadj g

/-! ### 1. Sarason pair submodule and Hilbert space -/

/-- Sarason's closed pair submodule
$\mathcal{G}_{a, b} = \{(f, f^+) \in H^2(\mathbb{T}) \oplus_2 H^2(\mathbb{T}) :
T_b^\dagger f + T_a^\dagger f^+ = 0\}$ associated with $a, b \in H^\infty_b(B(0, 1))$. -/
noncomputable def sarasonPairSubmodule (a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) :
    Submodule ℂ (WithLp 2 (HardySpace × HardySpace)) :=
  LinearMap.ker (((analyticToeplitz b)† ∘L WithLp.fstL 2 ℂ HardySpace HardySpace +
    (analyticToeplitz a)† ∘L WithLp.sndL 2 ℂ HardySpace HardySpace) :
      WithLp 2 (HardySpace × HardySpace) →ₗ[ℂ] HardySpace)

theorem sarasonPairSubmodule_def (a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) :
    sarasonPairSubmodule a b =
      LinearMap.ker (((analyticToeplitz b)† ∘L WithLp.fstL 2 ℂ HardySpace HardySpace +
        (analyticToeplitz a)† ∘L WithLp.sndL 2 ℂ HardySpace HardySpace) :
          WithLp 2 (HardySpace × HardySpace) →ₗ[ℂ] HardySpace) := by rfl

/-- Membership characterization for `TauCeti.sarasonPairSubmodule`. -/
@[simp, grind =] theorem mem_sarasonPairSubmodule_iff
    {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)} {p : WithLp 2 (HardySpace × HardySpace)} :
    p ∈ sarasonPairSubmodule a b ↔
      ((analyticToeplitz b)†) p.fst + ((analyticToeplitz a)†) p.snd = 0 := by rfl

/-- The Sarason pair submodule $\mathcal{G}_{a, b}$ is closed in $H^2 \oplus_2 H^2$. -/
theorem isClosed_sarasonPairSubmodule (a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) :
    IsClosed (sarasonPairSubmodule a b : Set (WithLp 2 (HardySpace × HardySpace))) :=
  ContinuousLinearMap.isClosed_ker
    ((analyticToeplitz b)† ∘L WithLp.fstL 2 ℂ HardySpace HardySpace +
      (analyticToeplitz a)† ∘L WithLp.sndL 2 ℂ HardySpace HardySpace)

/-- Sarason's pair Hilbert space $\mathcal{G}_{a, b} = \{(f, f^+) \in H^2 \oplus_2 H^2 :
T_b^\dagger f + T_a^\dagger f^+ = 0\}$. -/
abbrev SarasonPairSpace (a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) : Type :=
  ↥(sarasonPairSubmodule a b)

/-- `TauCeti.SarasonPairSpace a b` is a complete Hilbert space. -/
instance instCompleteSpaceSarasonPairSpace (a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) :
    CompleteSpace (SarasonPairSpace a b) :=
  (isClosed_sarasonPairSubmodule a b).completeSpace_coe

namespace SarasonPairSpace

section General
variable {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}

/-- Two elements of `SarasonPairSpace a b` are equal when both Hardy components agree. -/
@[ext] theorem ext {p q : SarasonPairSpace a b} (h₁ : p.val.fst = q.val.fst) (h₂ : p.val.snd =
    q.val.snd) :
    p = q := Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext h₁ h₂))

/-- Defining Toeplitz adjoint relation $T_b^\dagger f + T_a^\dagger f^+ = 0$. -/
theorem adjoint_analyticToeplitz_add_eq_zero (p : SarasonPairSpace a b) :
    ((analyticToeplitz b)†) p.val.fst + ((analyticToeplitz a)†) p.val.snd = 0 :=
  mem_sarasonPairSubmodule_iff.mp p.property

/-- Inner product formula on `SarasonPairSpace a b`. -/
theorem inner_eq (p q : SarasonPairSpace a b) :
    ⟪p, q⟫_ℂ = ⟪p.val.fst, q.val.fst⟫_ℂ + ⟪p.val.snd, q.val.snd⟫_ℂ :=
        WithLp.prod_inner_apply p.val q.val

/-- Squared norm formula $\|p\|^2 = \|p_1\|^2 + \|p_2\|^2$ on `SarasonPairSpace a b`. -/
theorem norm_sq_eq (p : SarasonPairSpace a b) : ‖p‖ ^ 2 = ‖p.val.fst‖ ^ 2 + ‖p.val.snd‖ ^ 2 := by
  rw [← Submodule.norm_coe, WithLp.prod_norm_sq_eq_of_L2]

/-- Bounded first-coordinate projection $\pi_1 : \mathcal{G}_{a, b} \to H^2(\mathbb{T})$. -/
noncomputable def fstCLM (a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) :
    SarasonPairSpace a b →L[ℂ] HardySpace :=
  WithLp.fstL 2 ℂ HardySpace HardySpace ∘L (sarasonPairSubmodule a b).subtypeL

/-- Bounded second-coordinate projection $\pi_2 : \mathcal{G}_{a, b} \to H^2(\mathbb{T})$. -/
noncomputable def sndCLM (a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) :
    SarasonPairSpace a b →L[ℂ] HardySpace :=
  WithLp.sndL 2 ℂ HardySpace HardySpace ∘L (sarasonPairSubmodule a b).subtypeL

theorem fstCLM_def (a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) :
    fstCLM a b = WithLp.fstL 2 ℂ HardySpace HardySpace ∘L (sarasonPairSubmodule a b).subtypeL := by
  rfl

theorem sndCLM_def (a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) :
    sndCLM a b = WithLp.sndL 2 ℂ HardySpace HardySpace ∘L (sarasonPairSubmodule a b).subtypeL := by
  rfl

@[simp, grind =] theorem fstCLM_apply (p : SarasonPairSpace a b) : fstCLM a b p = p.val.fst := by
    rfl

@[simp, grind =] theorem sndCLM_apply (p : SarasonPairSpace a b) : sndCLM a b p = p.val.snd := by
    rfl

/-- The first-coordinate projection `fstCLM a b` is a contraction. -/
theorem norm_fstCLM_le (a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) : ‖fstCLM a b‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ by
    rw [one_mul, fstCLM_apply]
    have hsq : ‖p.val.fst‖ ^ 2 ≤ ‖p‖ ^ 2 := by
      rw [norm_sq_eq]; exact le_add_of_nonneg_right (sq_nonneg _)
    nlinarith [norm_nonneg p.val.fst, norm_nonneg p]

/-- The second-coordinate projection `sndCLM a b` is a contraction. -/
theorem norm_sndCLM_le (a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) : ‖sndCLM a b‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ by
    rw [one_mul, sndCLM_apply]
    have hsq : ‖p.val.snd‖ ^ 2 ≤ ‖p‖ ^ 2 := by
      rw [norm_sq_eq]; exact le_add_of_nonneg_left (sq_nonneg _)
    nlinarith [norm_nonneg p.val.snd, norm_nonneg p]

/-- When $(a, b)$ is a Pythagorean pair, the first-coordinate projection `fstCLM a b` is injective:
the Sarason mate $f^+$ of $f$ is uniquely determined by $f$. -/
theorem injective_fstCLM (hab : Complex.IsPythagoreanPair a b) :
    Function.Injective (fstCLM a b) := by
  intro p q hpq; refine ext hpq ?_
  have hmem := adjoint_analyticToeplitz_add_eq_zero (p - q)
  have hfst : (p - q).val.fst = 0 := by change p.val.fst - q.val.fst = 0; exact sub_eq_zero.mpr hpq
  rw [hfst, map_zero, zero_add] at hmem
  exact sub_eq_zero.mp (hab.injective_adjoint_analyticToeplitz (hmem.trans (map_zero _).symm))

/-- Elements of `SarasonPairSpace a b` for a Pythagorean pair $(a, b)$ are uniquely determined by
their first Hardy coordinate. -/
theorem eq_of_fst_eq (hab : Complex.IsPythagoreanPair a b) {p q : SarasonPairSpace a b}
    (h : p.val.fst = q.val.fst) : p = q := injective_fstCLM hab h
end General

/-! ### 2. Reproducing kernel pairs in $\mathcal{G}_{a, b}$ -/

section ReproducingKernel
variable {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}

/-- Sarason's reproducing kernel pair
$K_w = (k_w - \overline{b(w)}\,T_b k_w,\; -\overline{b(w)}\,T_a k_w) \in \mathcal{G}_{a, b}$
at $w \in B(0, 1)$ for a Pythagorean pair $(a, b)$. -/
noncomputable def reproducingKernel (hab : Complex.IsPythagoreanPair a b)
    (w : ball (0 : ℂ) 1) : SarasonPairSpace a b :=
  ⟨WithLp.toLp 2
      (HardySpace.reproducingKernel w - starRingEnd ℂ (Complex.evalHInftyDisc b w) •
          analyticToeplitz b (HardySpace.reproducingKernel w),
        -(starRingEnd ℂ (Complex.evalHInftyDisc b w)) •
          analyticToeplitz a (HardySpace.reproducingKernel w)), by
    rw [mem_sarasonPairSubmodule_iff, WithLp.toLp_fst, WithLp.toLp_snd, map_sub, map_smul,
      neg_smul, map_neg, map_smul, adjoint_analyticToeplitz_reproducingKernel b w]
    have hpyth := DFunLike.congr_fun hab.adjoint_analyticToeplitz_comp_add_eq_one
      (HardySpace.reproducingKernel w)
    simp only [add_apply, ContinuousLinearMap.comp_apply, one_apply_eq_self] at hpyth
    rw [← sub_eq_add_neg, sub_sub, ← smul_add,
      add_comm (((analyticToeplitz b)†) _), hpyth, sub_self]⟩

theorem reproducingKernel_def (hab : Complex.IsPythagoreanPair a b) (w : ball (0 : ℂ) 1) :
    (reproducingKernel hab w).val = WithLp.toLp 2
      (HardySpace.reproducingKernel w - starRingEnd ℂ (Complex.evalHInftyDisc b w) •
          analyticToeplitz b (HardySpace.reproducingKernel w),
        -(starRingEnd ℂ (Complex.evalHInftyDisc b w)) •
          analyticToeplitz a (HardySpace.reproducingKernel w)) := by rfl

@[simp, grind =] theorem fst_reproducingKernel (hab : Complex.IsPythagoreanPair a b)
    (w : ball (0 : ℂ) 1) : (reproducingKernel hab w).val.fst = HardySpace.reproducingKernel w -
      starRingEnd ℂ (Complex.evalHInftyDisc b w) •
        analyticToeplitz b (HardySpace.reproducingKernel w) := by rfl

@[simp, grind =] theorem snd_reproducingKernel (hab : Complex.IsPythagoreanPair a b)
    (w : ball (0 : ℂ) 1) : (reproducingKernel hab w).val.snd =
      -(starRingEnd ℂ (Complex.evalHInftyDisc b w)) •
        analyticToeplitz a (HardySpace.reproducingKernel w) := by rfl

/-- Reproducing identity on $\mathcal{G}_{a, b}$: pairing against `reproducingKernel hab w`
evaluates the disk function of the first coordinate at $w \in B(0, 1)$. -/
@[simp] theorem inner_reproducingKernel (hab : Complex.IsPythagoreanPair a b) (w : ball (0 : ℂ) 1)
    (p : SarasonPairSpace a b) :
    ⟪reproducingKernel hab w, p⟫_ℂ = (fstCLM a b p).diskFunction w := by
  rw [inner_eq, fst_reproducingKernel, snd_reproducingKernel, inner_sub_left, neg_smul,
    inner_neg_left, inner_smul_left, inner_smul_left, RingHomCompTriple.comp_apply,
    RingHom.id_apply, ← ContinuousLinearMap.adjoint_inner_right,
    ← ContinuousLinearMap.adjoint_inner_right, HardySpace.inner_reproducingKernel, fstCLM_apply]
  have hsum : ⟪HardySpace.reproducingKernel w, ((analyticToeplitz b)†) p.val.fst⟫_ℂ +
      ⟪HardySpace.reproducingKernel w, ((analyticToeplitz a)†) p.val.snd⟫_ℂ = 0 := by
    rw [← inner_add_right, adjoint_analyticToeplitz_add_eq_zero, inner_zero_right]
  linear_combination -Complex.evalHInftyDisc b w * hsum

/-- Gram kernel formula
$\langle K_w, K_z \rangle = \frac{1 - \overline{b(z)}\,b(w)}{1 - \overline{z}\,w}$. -/
theorem inner_reproducingKernel_reproducingKernel (hab : Complex.IsPythagoreanPair a b)
    (w z : ball (0 : ℂ) 1) :
    ⟪reproducingKernel hab w, reproducingKernel hab z⟫_ℂ =
      (1 - starRingEnd ℂ (Complex.evalHInftyDisc b z) * Complex.evalHInftyDisc b w) /
        (1 - starRingEnd ℂ (z : ℂ) * (w : ℂ)) := by
  have hw : ‖(w : ℂ)‖ < 1 := mem_ball_zero_iff.mp w.property
  rw [inner_reproducingKernel, fstCLM_apply, fst_reproducingKernel,
    HardySpace.diskFunction_sub _ _ hw, HardySpace.diskFunction_smul,
    diskFunction_analyticToeplitz b _ hw, HardySpace.diskFunction_reproducingKernel z hw,
    div_eq_mul_inv]
  ring

/-- Squared norm $\|K_w\|^2 = \frac{1 - |b(w)|^2}{1 - |w|^2}$ of `reproducingKernel hab w`. -/
theorem norm_reproducingKernel_sq (hab : Complex.IsPythagoreanPair a b) (w : ball (0 : ℂ) 1) :
    ‖reproducingKernel hab w‖ ^ 2 =
      (1 - ‖Complex.evalHInftyDisc b w‖ ^ 2) / (1 - ‖(w : ℂ)‖ ^ 2) := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_reproducingKernel_reproducingKernel, RCLike.re_to_complex,
    Complex.conj_mul', Complex.conj_mul']
  norm_cast

/-- The closed linear span of $\{K_w : w \in B(0, 1)\}$ equals `SarasonPairSpace a b`. -/
theorem topologicalClosure_span_reproducingKernel (hab : Complex.IsPythagoreanPair a b) :
    (Submodule.span ℂ (Set.range (reproducingKernel hab))).topologicalClosure = ⊤ := by
  have hbot : (Submodule.span ℂ (Set.range (reproducingKernel hab)))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro p hp; refine eq_of_fst_eq hab ?_
    change p.val.fst = 0; rw [← HardySpace.eqOn_diskFunction_zero_iff]; intro z hz
    have h0 := (Submodule.mem_orthogonal _ _).mp hp (reproducingKernel hab ⟨z, hz⟩)
      (Submodule.subset_span ⟨⟨z, hz⟩, rfl⟩)
    rwa [inner_reproducingKernel, fstCLM_apply] at h0
  rw [← Submodule.orthogonal_orthogonal
      (Submodule.span ℂ (Set.range (reproducingKernel hab))).topologicalClosure,
    Submodule.orthogonal_closure, hbot, Submodule.bot_orthogonal_eq_top]

/-- The linear span of $\{K_w : w \in B(0, 1)\}$ is dense in `SarasonPairSpace a b`. -/
theorem dense_span_reproducingKernel (hab : Complex.IsPythagoreanPair a b) :
    Dense (Submodule.span ℂ (Set.range (reproducingKernel hab)) : Set (SarasonPairSpace a b)) :=
  Submodule.dense_iff_topologicalClosure_eq_top.mpr (topologicalClosure_span_reproducingKernel hab)
end ReproducingKernel

/-! ### 3. Symbol pair, shifted symbol pair, Cauchy–Szegő kernel pairs, and totality -/

section NonextremeKernels
variable {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}

/-- The symbol pair $(T_b e_0,\, T_a e_0 - a(0)^{-1} e_0) \in \mathcal{G}_{a, b}$. -/
noncomputable def symbolPair (hab : Complex.IsPythagoreanPair a b) : SarasonPairSpace a b :=
  ⟨WithLp.toLp 2
      (analyticToeplitz b (hardyBasis 0),
        analyticToeplitz a (hardyBasis 0) - (Complex.evalHInftyDisc a 0)⁻¹ • hardyBasis 0), by
    rw [mem_sarasonPairSubmodule_iff, WithLp.toLp_fst, WithLp.toLp_snd, map_sub, map_smul,
      adjoint_analyticToeplitz_hardyBasis_zero, evalHInftyDisc_zero_conj_of_isPythagoreanPair hab,
      smul_smul, inv_mul_cancel₀ (hab.evalHInftyDisc_ne_zero 0 (mem_ball_self zero_lt_one)),
      one_smul]
    have hpyth := DFunLike.congr_fun hab.adjoint_analyticToeplitz_comp_add_eq_one (hardyBasis 0)
    simp only [add_apply, ContinuousLinearMap.comp_apply, one_apply_eq_self] at hpyth
    rw [← add_sub_assoc, add_comm (((analyticToeplitz b)†) _), hpyth, sub_self]⟩

theorem symbolPair_def (hab : Complex.IsPythagoreanPair a b) :
    (symbolPair hab).val = WithLp.toLp 2 (analyticToeplitz b (hardyBasis 0),
      analyticToeplitz a (hardyBasis 0) - (Complex.evalHInftyDisc a 0)⁻¹ • hardyBasis 0) := by rfl

@[simp, grind =] theorem fst_symbolPair (hab : Complex.IsPythagoreanPair a b) :
    (symbolPair hab).val.fst = analyticToeplitz b (hardyBasis 0) := by rfl

@[simp, grind =] theorem snd_symbolPair (hab : Complex.IsPythagoreanPair a b) :
    (symbolPair hab).val.snd =
      analyticToeplitz a (hardyBasis 0) - (Complex.evalHInftyDisc a 0)⁻¹ • hardyBasis 0 := by rfl

/-- Pairing $p = (f, f^+) \in \mathcal{G}_{a, b}$ with `symbolPair hab` gives
$-a(0)^{-1} \langle e_0, f^+ \rangle$. -/
theorem inner_symbolPair (hab : Complex.IsPythagoreanPair a b) (p : SarasonPairSpace a b) :
    ⟪symbolPair hab, p⟫_ℂ = -(Complex.evalHInftyDisc a 0)⁻¹ * ⟪hardyBasis 0, p.val.snd⟫_ℂ := by
  rw [inner_eq, fst_symbolPair, snd_symbolPair, inner_sub_left, inner_smul_left, map_inv₀,
    evalHInftyDisc_zero_conj_of_isPythagoreanPair hab, ← ContinuousLinearMap.adjoint_inner_right,
    ← ContinuousLinearMap.adjoint_inner_right]
  have hsum : ⟪hardyBasis 0, ((analyticToeplitz b)†) p.val.fst⟫_ℂ +
      ⟪hardyBasis 0, ((analyticToeplitz a)†) p.val.snd⟫_ℂ = 0 := by
    rw [← inner_add_right, adjoint_analyticToeplitz_add_eq_zero, inner_zero_right]
  linear_combination hsum

/-- The backward-shifted symbol pair $(S^* T_b e_0,\, S^* T_a e_0) \in \mathcal{G}_{a, b}$. -/
noncomputable def shiftedSymbolPair (hab : Complex.IsPythagoreanPair a b) :
    SarasonPairSpace a b :=
  ⟨WithLp.toLp 2 (hardyBackwardShift (analyticToeplitz b (hardyBasis 0)),
      hardyBackwardShift (analyticToeplitz a (hardyBasis 0))), by
    rw [mem_sarasonPairSubmodule_iff]
    change ((analyticToeplitz b)†) (hardyBackwardShift (analyticToeplitz b (hardyBasis 0))) +
      ((analyticToeplitz a)†) (hardyBackwardShift (analyticToeplitz a (hardyBasis 0))) = 0
    rw [adjoint_analyticToeplitz_hardyBackwardShift b,
      adjoint_analyticToeplitz_hardyBackwardShift a, ← map_add]
    have hpyth := DFunLike.congr_fun hab.adjoint_analyticToeplitz_comp_add_eq_one (hardyBasis 0)
    simp only [add_apply, ContinuousLinearMap.comp_apply, one_apply_eq_self] at hpyth
    rw [add_comm, hpyth, hardyBackwardShift_hardyBasis_zero]⟩

theorem shiftedSymbolPair_def (hab : Complex.IsPythagoreanPair a b) :
    (shiftedSymbolPair hab).val = WithLp.toLp 2
      (hardyBackwardShift (analyticToeplitz b (hardyBasis 0)),
        hardyBackwardShift (analyticToeplitz a (hardyBasis 0))) := by rfl

@[simp, grind =] theorem fst_shiftedSymbolPair (hab : Complex.IsPythagoreanPair a b) :
    (shiftedSymbolPair hab).val.fst = hardyBackwardShift (analyticToeplitz b (hardyBasis 0)) :=
        by rfl

@[simp, grind =] theorem snd_shiftedSymbolPair (hab : Complex.IsPythagoreanPair a b) :
    (shiftedSymbolPair hab).val.snd = hardyBackwardShift (analyticToeplitz a (hardyBasis 0)) :=
        by rfl

/-- The Cauchy–Szegő kernel pair
$(k_w,\; -(\overline{b(w)}/\overline{a(w)})\,k_w) \in \mathcal{G}_{a, b}$ at $w \in B(0, 1)$. -/
noncomputable def szegoPair (hab : Complex.IsPythagoreanPair a b)
    (w : ball (0 : ℂ) 1) : SarasonPairSpace a b :=
  ⟨WithLp.toLp 2 (HardySpace.reproducingKernel w,
      -(starRingEnd ℂ (Complex.evalHInftyDisc b w) /
          starRingEnd ℂ (Complex.evalHInftyDisc a w)) • HardySpace.reproducingKernel w), by
    have ha_nz : starRingEnd ℂ (Complex.evalHInftyDisc a w) ≠ 0 := fun h0 ↦
      hab.evalHInftyDisc_ne_zero w w.property (by simpa using congrArg (starRingEnd ℂ) h0)
    rw [mem_sarasonPairSubmodule_iff, WithLp.toLp_fst, WithLp.toLp_snd, neg_smul, map_neg,
      map_smul, adjoint_analyticToeplitz_reproducingKernel b w,
      adjoint_analyticToeplitz_reproducingKernel a w, smul_smul, div_mul_cancel₀ _ ha_nz,
      add_neg_cancel]⟩

theorem szegoPair_def (hab : Complex.IsPythagoreanPair a b) (w : ball (0 : ℂ) 1) :
    (szegoPair hab w).val = WithLp.toLp 2 (HardySpace.reproducingKernel w,
      -(starRingEnd ℂ (Complex.evalHInftyDisc b w) /
          starRingEnd ℂ (Complex.evalHInftyDisc a w)) • HardySpace.reproducingKernel w) := by rfl

@[simp, grind =] theorem fst_szegoPair (hab : Complex.IsPythagoreanPair a b) (w : ball (0 : ℂ) 1) :
    (szegoPair hab w).val.fst = HardySpace.reproducingKernel w := by rfl

@[simp, grind =] theorem snd_szegoPair (hab : Complex.IsPythagoreanPair a b) (w : ball (0 : ℂ) 1) :
    (szegoPair hab w).val.snd = -(starRingEnd ℂ (Complex.evalHInftyDisc b w) /
      starRingEnd ℂ (Complex.evalHInftyDisc a w)) • HardySpace.reproducingKernel w := by rfl

/-- Every Cauchy–Szegő kernel pair `szegoPair hab w` is nonzero. -/
@[simp] theorem szegoPair_ne_zero (hab : Complex.IsPythagoreanPair a b) (w : ball (0 : ℂ) 1) :
    szegoPair hab w ≠ 0 := fun h0 ↦
  HardySpace.reproducingKernel_ne_zero w (by simpa using congrArg (fun p ↦ p.val.fst) h0)

/-- Inner product $\langle k_w^{\mathrm{pair}}, p \rangle = f(w) - \frac{b(w)}{a(w)}\,f^+(w)$ for
$p = (f, f^+) \in \mathcal{G}_{a, b}$. -/
theorem inner_szegoPair (hab : Complex.IsPythagoreanPair a b) (w : ball (0 : ℂ) 1)
    (p : SarasonPairSpace a b) :
    ⟪szegoPair hab w, p⟫_ℂ = p.val.fst.diskFunction w -
      (Complex.evalHInftyDisc b w / Complex.evalHInftyDisc a w) * p.val.snd.diskFunction w := by
  rw [inner_eq, fst_szegoPair, snd_szegoPair, neg_smul, inner_neg_left, inner_smul_left, map_div₀,
    RingHomCompTriple.comp_apply, RingHomCompTriple.comp_apply, RingHom.id_apply,
    RingHom.id_apply, HardySpace.inner_reproducingKernel, HardySpace.inner_reproducingKernel,
    sub_eq_add_neg]

/-- Squared norm formula
$\|k_w^{\mathrm{pair}}\|^2 = (1 + \|b(w)\|^2 / \|a(w)\|^2)(1 - \|w\|^2)^{-1}$. -/
theorem norm_szegoPair_sq (hab : Complex.IsPythagoreanPair a b) (w : ball (0 : ℂ) 1) :
    ‖szegoPair hab w‖ ^ 2 =
      (1 + ‖Complex.evalHInftyDisc b w‖ ^ 2 / ‖Complex.evalHInftyDisc a w‖ ^ 2) *
        (1 - ‖(w : ℂ)‖ ^ 2)⁻¹ := by
  rw [norm_sq_eq, fst_szegoPair, snd_szegoPair, norm_smul, norm_neg, norm_div, Complex.norm_conj,
    Complex.norm_conj, mul_pow, div_pow, HardySpace.norm_reproducingKernel_sq]
  ring

private lemma star_lpSMul_eq (φ : LinfT) (v : L2T) :
    star (φ • v : L2T) = star φ • star v := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (φ • v : L2T), Lp.coeFn_lpSMul (r := 2) φ v,
    Lp.coeFn_lpSMul (r := 2) (star φ) (star v), Lp.coeFn_star φ, Lp.coeFn_star v]
    with t hs1 hm1 hm2 hsφ hsv
  rw [hs1, Pi.star_apply, hm1, Pi.smul_apply', smul_eq_mul, star_mul', hm2, Pi.smul_apply',
    smul_eq_mul, hsφ, hsv, Pi.star_apply, Pi.star_apply, mul_comm]

private lemma fourierLp_neg_one_smul_star_mem_hardySubmodule {h : L2T}
    (hh : h ∈ hardySubmoduleᗮ) :
    (AddCircle.fourierLp (T := 1) ∞ (-1) • star h : L2T) ∈ hardySubmodule := by
  rw [mem_hardySubmodule_iff]; intro n hn; rw [fourierCoeff_fourierLp_smul, Lp.fourierCoeff_star]
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -(n - -1))
  rw [hk, (mem_hardySubmodule_orthogonal_iff h).mp hh k, star_zero]

private lemma fourierLp_neg_one_smul_star_mem_orthogonal (g : HardySpace) :
    (AddCircle.fourierLp (T := 1) ∞ (-1) • star (g : L2T) : L2T) ∈ hardySubmoduleᗮ := by
  rw [mem_hardySubmodule_orthogonal_iff]; intro k
  rw [fourierCoeff_fourierLp_smul, Lp.fourierCoeff_star,
    HardySpace.fourierCoeff_eq_zero g (by omega), star_zero]

/-- **Totality of Cauchy–Szegő Kernel Pairs.** For any Pythagorean pair $(a, b)$, the closed
linear span of `{szegoPair hab w | w : ball (0 : ℂ) 1}` is all of `SarasonPairSpace a b`. -/
theorem topologicalClosure_span_szegoPair (hab : Complex.IsPythagoreanPair a b) :
    (Submodule.span ℂ (Set.range (szegoPair hab))).topologicalClosure = ⊤ := by
  have hbot : (Submodule.span ℂ (Set.range (szegoPair hab)))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro p hp
    let f : HardySpace := p.val.fst; let g : HardySpace := p.val.snd
    have hdisk (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) :
        Complex.evalHInftyDisc a w * f.diskFunction w =
          Complex.evalHInftyDisc b w * g.diskFunction w := by
      have h0 := (Submodule.mem_orthogonal _ _).mp hp (szegoPair hab ⟨w, hw⟩)
        (Submodule.subset_span ⟨⟨w, hw⟩, rfl⟩)
      rw [inner_szegoPair] at h0
      have hmul := congrArg (Complex.evalHInftyDisc a w * ·) (sub_eq_zero.mp h0); dsimp only at hmul
      rwa [← mul_assoc, mul_div_cancel₀ _ (hab.evalHInftyDisc_ne_zero w hw)] at hmul
    have hT_eq : analyticToeplitz a f = analyticToeplitz b g :=
      sub_eq_zero.mp <| (HardySpace.eqOn_diskFunction_zero_iff _).mp fun w hw ↦ by
        have hw' : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
        rw [HardySpace.diskFunction_sub _ _ hw', diskFunction_analyticToeplitz a f hw',
          diskFunction_analyticToeplitz b g hw', hdisk w hw, sub_self, Pi.zero_apply]
    let α : LinfT := Complex.hInftyBoundaryEquiv a; let β : LinfT := Complex.hInftyBoundaryEquiv b
    have hαβ_eq : (α • (f : L2T) : L2T) = β • (g : L2T) := by
      have h1 : ((analyticToeplitz a f : HardySpace) : L2T) = α • (f : L2T) := by
        rw [analyticToeplitz_def, coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra
          (Complex.hInftyBoundaryEquiv a).property, Lp.multiplicationOperator_apply]
      have h2 : ((analyticToeplitz b g : HardySpace) : L2T) = β • (g : L2T) := by
        rw [analyticToeplitz_def, coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra
          (Complex.hInftyBoundaryEquiv b).property, Lp.multiplicationOperator_apply]
      exact h1.symm.trans ((congrArg Subtype.val hT_eq).trans h2)
    have hone : star α * α + star β * β = (1 : LinfT) := Lp.ext <| by
      obtain ⟨_, _, _, _, _, hpy0⟩ := Complex.isPythagoreanPair_iff.mp hab
      have hpy : ∀ᵐ t ∂μT,
          ‖Complex.radialBoundaryValue a t‖ ^ 2 + ‖Complex.radialBoundaryValue b t‖ ^ 2 = 1 :=
        haar_vol ▸ hpy0
      filter_upwards [Lp.coeFn_add (star α * α) (star β * β), Lp.coeFn_mul (star α) α,
        Lp.coeFn_mul (star β) β, Lp.coeFn_star α, Lp.coeFn_star β,
        Complex.ae_hInftyBoundaryEquiv a, Complex.ae_hInftyBoundaryEquiv b,
        Lp.coeFn_one (E := ℂ) (μ := μT), hpy] with t hadd hma hmb hsa hsb ha hb h1 hp
      rw [hadd, Pi.add_apply, hma, hmb, Pi.mul_apply, Pi.mul_apply, hsa, hsb, Pi.star_apply,
        Pi.star_apply, RCLike.star_def, ha, hb, Complex.conj_mul', Complex.conj_mul',
        ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add, hp, Complex.ofReal_one]
      exact h1.symm
    let h : L2T := star β • (f : L2T) + star α • (g : L2T)
    have hh_orth : h ∈ hardySubmoduleᗮ := by
      rw [← Submodule.orthogonalProjectionOnto_eq_zero_iff, map_add]
      have hmem := adjoint_analyticToeplitz_add_eq_zero p
      rwa [analyticToeplitz_def, analyticToeplitz_def, adjoint_toeplitz, adjoint_toeplitz,
        toeplitz_apply, toeplitz_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, Submodule.subtypeL_apply,
        Lp.multiplicationOperator_apply, Lp.multiplicationOperator_apply] at hmem
    have hαh : (α • h : L2T) = (g : L2T) := by
      dsimp only [h]; simp only [← Lp.multiplicationOperator_apply, map_add,
        ← ContinuousLinearMap.comp_apply, Lp.multiplicationOperator_comp_multiplicationOperator]
      rw [mul_comm α (star β), ← Lp.multiplicationOperator_comp_multiplicationOperator,
        ContinuousLinearMap.comp_apply, Lp.multiplicationOperator_apply α, hαβ_eq,
        ← Lp.multiplicationOperator_apply β, ← ContinuousLinearMap.comp_apply,
        Lp.multiplicationOperator_comp_multiplicationOperator, mul_comm α (star α), ← add_apply,
        ← Lp.multiplicationOperator_add, add_comm, hone,
        show (1 : LinfT) = algebraMap ℂ LinfT 1 from (map_one _).symm,
        Lp.multiplicationOperator_algebraMap, one_smul, ContinuousLinearMap.id_apply]
    let u : L2T := AddCircle.fourierLp (T := 1) ∞ (-1) • star h
    have hu : u ∈ hardySubmodule := fourierLp_neg_one_smul_star_mem_hardySubmodule hh_orth
    have hstar_u : (star α • (⟨u, hu⟩ : HardySpace) : L2T) =
        AddCircle.fourierLp (T := 1) ∞ (-1) • star (g : L2T) := by
      change star α • (AddCircle.fourierLp (T := 1) ∞ (-1) • star h) = _; rw [← hαh, star_lpSMul_eq]
      simp only [← Lp.multiplicationOperator_apply, ← ContinuousLinearMap.comp_apply,
        Lp.multiplicationOperator_comp_multiplicationOperator, mul_comm (star α)]
    have hTu0 : ((analyticToeplitz a)†) ⟨u, hu⟩ = 0 := by
      rw [analyticToeplitz_def, adjoint_toeplitz, toeplitz_apply_eq_zero_iff, hstar_u]
      exact fourierLp_neg_one_smul_star_mem_orthogonal g
    have hu0 : u = 0 :=
      congrArg Subtype.val (hab.injective_adjoint_analyticToeplitz (hTu0.trans (map_zero _).symm))
    have hsh0 : star h = 0 := by
      calc star h = AddCircle.fourierLp (T := 1) ∞ 0 • star h := (fourierLp_zero_smul _).symm
        _ = AddCircle.fourierLp (T := 1) ∞ (1 + -1) • star h := by norm_num
        _ = AddCircle.fourierLp (T := 1) ∞ 1 • u :=
            (fourierLp_smul_fourierLp_smul 1 (-1) (star h)).symm
        _ = 0 := by rw [hu0, ← Lp.multiplicationOperator_apply, map_zero]
    have hh0 : h = 0 := by rw [← star_star h, hsh0, star_zero]
    have hg0 : g = 0 := Subtype.ext <| by
      rw [← hαh, hh0, ← Lp.multiplicationOperator_apply, map_zero, Submodule.coe_zero]
    have hf0 : f = 0 := (HardySpace.eqOn_diskFunction_zero_iff f).mp fun w hw ↦ by
      have h := hdisk w hw; rw [hg0, HardySpace.diskFunction_zero, mul_zero] at h
      exact (mul_eq_zero.mp h).resolve_left (hab.evalHInftyDisc_ne_zero w hw)
    exact ext hf0 hg0
  rw [← Submodule.orthogonal_orthogonal (Submodule.span ℂ _).topologicalClosure,
    Submodule.orthogonal_closure, hbot, Submodule.bot_orthogonal_eq_top]

/-- The linear span of `{szegoPair hab w | w : ball (0 : ℂ) 1}` is dense in
`SarasonPairSpace a b`. -/
theorem dense_span_szegoPair (hab : Complex.IsPythagoreanPair a b) :
    Dense (Submodule.span ℂ (Set.range (szegoPair hab)) : Set (SarasonPairSpace a b)) :=
  Submodule.dense_iff_topologicalClosure_eq_top.mpr (topologicalClosure_span_szegoPair hab)
end NonextremeKernels

end SarasonPairSpace

/-! ### 4. Backward shift, forward shift, rank-one adjoint identity, and point spectra -/

section Shifts

/-- The componentwise backward shift $X = (S^* \oplus S^*)|_{\mathcal{G}_{a, b}}$ on
`SarasonPairSpace a b`. -/
noncomputable def sarasonBackwardShift (a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) :
    SarasonPairSpace a b →L[ℂ] SarasonPairSpace a b :=
  (((WithLp.prodContinuousLinearEquiv 2 ℂ HardySpace HardySpace).symm.toContinuousLinearMap ∘L
      ((hardyBackwardShift ∘L SarasonPairSpace.fstCLM a b).prod
        (hardyBackwardShift ∘L SarasonPairSpace.sndCLM a b))).codRestrict
    (sarasonPairSubmodule a b)) fun p ↦ by
    rw [mem_sarasonPairSubmodule_iff]
    change ((analyticToeplitz b)†) (hardyBackwardShift p.val.fst) +
      ((analyticToeplitz a)†) (hardyBackwardShift p.val.snd) = 0
    rw [adjoint_analyticToeplitz_hardyBackwardShift b,
      adjoint_analyticToeplitz_hardyBackwardShift a, ← map_add,
      SarasonPairSpace.adjoint_analyticToeplitz_add_eq_zero p, map_zero]

theorem sarasonBackwardShift_def (a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1))
    (p : SarasonPairSpace a b) :
    (sarasonBackwardShift a b p).val =
      WithLp.toLp 2 (hardyBackwardShift p.val.fst, hardyBackwardShift p.val.snd) := by rfl

/-- `sarasonBackwardShift a b` is a contraction ($\|X\| \le 1$). -/
theorem norm_sarasonBackwardShift_le (a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) :
    ‖sarasonBackwardShift a b‖ ≤ 1 := by
  have hS_le : ‖hardyBackwardShift‖ ≤ 1 := by
    rw [hardyBackwardShift_def, LinearIsometryEquiv.norm_map]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
      rw [one_mul, norm_hardyShift_apply]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ ?_; rw [one_mul]
  have h1 : ‖hardyBackwardShift p.val.fst‖ ≤ ‖p.val.fst‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hS_le)
  have h2 : ‖hardyBackwardShift p.val.snd‖ ≤ ‖p.val.snd‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hS_le)
  have hsq : ‖sarasonBackwardShift a b p‖ ^ 2 ≤ ‖p‖ ^ 2 := by
    rw [SarasonPairSpace.norm_sq_eq, SarasonPairSpace.norm_sq_eq]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) h1 2)
      (pow_le_pow_left₀ (norm_nonneg _) h2 2)
  nlinarith [norm_nonneg (sarasonBackwardShift a b p), norm_nonneg p]

section ImplicitSymbols
variable {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}

@[simp, grind =] theorem fst_sarasonBackwardShift (p : SarasonPairSpace a b) :
    (sarasonBackwardShift a b p).val.fst = hardyBackwardShift p.val.fst := by rfl

@[simp, grind =] theorem snd_sarasonBackwardShift (p : SarasonPairSpace a b) :
    (sarasonBackwardShift a b p).val.snd = hardyBackwardShift p.val.snd := by rfl

theorem fstCLM_sarasonBackwardShift (p : SarasonPairSpace a b) :
    SarasonPairSpace.fstCLM a b (sarasonBackwardShift a b p) =
      hardyBackwardShift (SarasonPairSpace.fstCLM a b p) := by rfl

theorem sndCLM_sarasonBackwardShift (p : SarasonPairSpace a b) :
    SarasonPairSpace.sndCLM a b (sarasonBackwardShift a b p) =
      hardyBackwardShift (SarasonPairSpace.sndCLM a b p) := by rfl

/-- Every Cauchy–Szegő kernel pair `szegoPair hab w` ($w \in B(0, 1)$) is an eigenvector of
`sarasonBackwardShift a b` with eigenvalue $\overline{w}$. -/
@[simp] theorem sarasonBackwardShift_szegoPair (hab : Complex.IsPythagoreanPair a b)
    (w : ball (0 : ℂ) 1) : sarasonBackwardShift a b (SarasonPairSpace.szegoPair hab w) =
      starRingEnd ℂ (w : ℂ) • SarasonPairSpace.szegoPair hab w := by
  apply SarasonPairSpace.ext
  · rw [fst_sarasonBackwardShift, SetLike.val_smul, WithLp.smul_fst, SarasonPairSpace.fst_szegoPair]
    exact hardyBackwardShift_reproducingKernel w
  · rw [snd_sarasonBackwardShift, SetLike.val_smul, WithLp.smul_snd, SarasonPairSpace.snd_szegoPair,
      map_smul, hardyBackwardShift_reproducingKernel, smul_comm]

/-- The bounded forward shift $Y : \mathcal{G}_{a, b} \to \mathcal{G}_{a, b}$ on
`SarasonPairSpace a b` for a Pythagorean pair $(a, b)$, acting by
$(f, f^+) \mapsto (S f, S f^+ - a(0)^{-1} \langle (S^* b, S^* a), (f, f^+) \rangle e_0)$. -/
noncomputable def sarasonForwardShift (hab : Complex.IsPythagoreanPair a b) :
    SarasonPairSpace a b →L[ℂ] SarasonPairSpace a b :=
  (((WithLp.prodContinuousLinearEquiv 2 ℂ HardySpace HardySpace).symm.toContinuousLinearMap ∘L
      ((hardyShift ∘L SarasonPairSpace.fstCLM a b).prod
        (hardyShift ∘L SarasonPairSpace.sndCLM a b -
          (Complex.evalHInftyDisc a 0)⁻¹ • InnerProductSpace.rankOne ℂ (hardyBasis 0)
            (SarasonPairSpace.shiftedSymbolPair hab)))).codRestrict
    (sarasonPairSubmodule a b)) fun p ↦ by
    have ha0_nz := hab.evalHInftyDisc_ne_zero 0 (mem_ball_self zero_lt_one)
    rw [mem_sarasonPairSubmodule_iff]
    change ((analyticToeplitz b)†) (hardyShift p.val.fst) +
      ((analyticToeplitz a)†) (hardyShift p.val.snd -
        (Complex.evalHInftyDisc a 0)⁻¹ •
          (⟪SarasonPairSpace.shiftedSymbolPair hab, p⟫_ℂ • hardyBasis 0)) = 0
    rw [map_sub, map_smul, map_smul, adjoint_analyticToeplitz_hardyBasis_zero,
      evalHInftyDisc_zero_conj_of_isPythagoreanPair hab, smul_comm _ _ (hardyBasis 0),
      smul_smul (Complex.evalHInftyDisc a 0)⁻¹, inv_mul_cancel₀ ha0_nz, one_smul,
      adjoint_analyticToeplitz_hardyShift b p.val.fst, adjoint_analyticToeplitz_hardyShift a
          p.val.snd]
    have hshift : hardyShift (((analyticToeplitz b)†) p.val.fst) +
        hardyShift (((analyticToeplitz a)†) p.val.snd) = 0 := by
      rw [← map_add, SarasonPairSpace.adjoint_analyticToeplitz_add_eq_zero p, map_zero]
    have hinner : ⟪SarasonPairSpace.shiftedSymbolPair hab, p⟫_ℂ =
        ⟪hardyBackwardShift (analyticToeplitz b (hardyBasis 0)), p.val.fst⟫_ℂ +
          ⟪hardyBackwardShift (analyticToeplitz a (hardyBasis 0)), p.val.snd⟫_ℂ :=
      SarasonPairSpace.inner_eq _ _
    rw [hinner, add_smul, ← add_sub_assoc, add_add_add_comm, hshift, zero_add]; abel

@[simp, grind =] theorem fst_sarasonForwardShift (hab : Complex.IsPythagoreanPair a b)
    (p : SarasonPairSpace a b) : (sarasonForwardShift hab p).val.fst = hardyShift p.val.fst := by
        rfl

@[simp, grind =] theorem snd_sarasonForwardShift (hab : Complex.IsPythagoreanPair a b)
    (p : SarasonPairSpace a b) : (sarasonForwardShift hab p).val.snd = hardyShift p.val.snd -
      (⟪SarasonPairSpace.shiftedSymbolPair hab, p⟫_ℂ / Complex.evalHInftyDisc a 0) •
        hardyBasis 0 := by
  change hardyShift p.val.snd - (Complex.evalHInftyDisc a 0)⁻¹ •
    (⟪SarasonPairSpace.shiftedSymbolPair hab, p⟫_ℂ • hardyBasis 0) = _
  rw [smul_smul, mul_comm, ← div_eq_mul_inv]

theorem sarasonForwardShift_def (hab : Complex.IsPythagoreanPair a b) (p : SarasonPairSpace a b) :
    (sarasonForwardShift hab p).val = WithLp.toLp 2 (hardyShift p.val.fst, hardyShift p.val.snd -
      (⟪SarasonPairSpace.shiftedSymbolPair hab, p⟫_ℂ / Complex.evalHInftyDisc a 0) •
        hardyBasis 0) :=
  WithLp.ofLp_injective 2 (Prod.ext (fst_sarasonForwardShift hab p) (snd_sarasonForwardShift hab p))

theorem fstCLM_sarasonForwardShift (hab : Complex.IsPythagoreanPair a b)
    (p : SarasonPairSpace a b) : SarasonPairSpace.fstCLM a b (sarasonForwardShift hab p) =
      hardyShift (SarasonPairSpace.fstCLM a b p) := by rfl

theorem sndCLM_sarasonForwardShift (hab : Complex.IsPythagoreanPair a b)
    (p : SarasonPairSpace a b) : SarasonPairSpace.sndCLM a b (sarasonForwardShift hab p) =
      hardyShift p.val.snd -
        (⟪SarasonPairSpace.shiftedSymbolPair hab, p⟫_ℂ / Complex.evalHInftyDisc a 0) •
          hardyBasis 0 := snd_sarasonForwardShift hab p

/-- Left-inverse identity $X Y = I$ between `sarasonBackwardShift` and `sarasonForwardShift`. -/
@[simp] theorem sarasonBackwardShift_comp_sarasonForwardShift
    (hab : Complex.IsPythagoreanPair a b) : sarasonBackwardShift a b ∘L sarasonForwardShift hab =
      (1 : SarasonPairSpace a b →L[ℂ] SarasonPairSpace a b) := by
  refine ContinuousLinearMap.ext fun p ↦ SarasonPairSpace.ext ?_ ?_
  · rw [ContinuousLinearMap.comp_apply, fst_sarasonBackwardShift, fst_sarasonForwardShift,
      one_apply_eq_self]
    exact DFunLike.congr_fun hardyBackwardShift_comp_hardyShift p.val.fst
  · rw [ContinuousLinearMap.comp_apply, snd_sarasonBackwardShift, snd_sarasonForwardShift,
      one_apply_eq_self, map_sub, map_smul, hardyBackwardShift_hardyBasis_zero, smul_zero, sub_zero]
    exact DFunLike.congr_fun hardyBackwardShift_comp_hardyShift p.val.snd

/-- **Rank-One Adjoint Formula on $\mathcal{G}_{a, b}$.** For every Pythagorean pair $(a, b)$,
$X^\dagger = Y - (b, b^+) \otimes (S^* b, S^* a)^*$. -/
theorem adjoint_sarasonBackwardShift (hab : Complex.IsPythagoreanPair a b) :
    (sarasonBackwardShift a b)† = sarasonForwardShift hab -
      InnerProductSpace.rankOne ℂ
        (SarasonPairSpace.symbolPair hab) (SarasonPairSpace.shiftedSymbolPair hab) := by
  let R : SarasonPairSpace a b →L[ℂ] SarasonPairSpace a b := sarasonForwardShift hab -
    InnerProductSpace.rankOne ℂ
      (SarasonPairSpace.symbolPair hab) (SarasonPairSpace.shiftedSymbolPair hab)
  change (sarasonBackwardShift a b)† = R
  refine ContinuousLinearMap.ext fun p ↦ ext_inner_left ℂ fun q ↦ ?_
  have hfst : (R p).val.fst = hardyShift p.val.fst -
      ⟪SarasonPairSpace.shiftedSymbolPair hab, p⟫_ℂ • analyticToeplitz b (hardyBasis 0) := by
    dsimp only [R]; rw [sub_apply, InnerProductSpace.rankOne_apply, Submodule.coe_sub,
      WithLp.sub_fst, fst_sarasonForwardShift, SetLike.val_smul, WithLp.smul_fst,
      SarasonPairSpace.fst_symbolPair]
  have hsnd : (R p).val.snd = hardyShift p.val.snd -
      ⟪SarasonPairSpace.shiftedSymbolPair hab, p⟫_ℂ • analyticToeplitz a (hardyBasis 0) := by
    dsimp only [R]; rw [sub_apply, InnerProductSpace.rankOne_apply, Submodule.coe_sub,
      WithLp.sub_snd, snd_sarasonForwardShift, SetLike.val_smul, WithLp.smul_snd,
      SarasonPairSpace.snd_symbolPair, smul_sub, smul_smul, ← div_eq_mul_inv]; abel
  have hS1 : ⟪q.val.fst, hardyShift p.val.fst⟫_ℂ = ⟪hardyBackwardShift q.val.fst, p.val.fst⟫_ℂ := by
    rw [hardyBackwardShift_def, ContinuousLinearMap.adjoint_inner_left]
  have hS2 : ⟪q.val.snd, hardyShift p.val.snd⟫_ℂ = ⟪hardyBackwardShift q.val.snd, p.val.snd⟫_ℂ := by
    rw [hardyBackwardShift_def, ContinuousLinearMap.adjoint_inner_left]
  have hb1 : ⟪q.val.fst, analyticToeplitz b (hardyBasis 0)⟫_ℂ =
      ⟪((analyticToeplitz b)†) q.val.fst, hardyBasis 0⟫_ℂ :=
    (ContinuousLinearMap.adjoint_inner_left (analyticToeplitz b) (hardyBasis 0) q.val.fst).symm
  have ha2 : ⟪q.val.snd, analyticToeplitz a (hardyBasis 0)⟫_ℂ =
      ⟪((analyticToeplitz a)†) q.val.snd, hardyBasis 0⟫_ℂ :=
    (ContinuousLinearMap.adjoint_inner_left (analyticToeplitz a) (hardyBasis 0) q.val.snd).symm
  have hq : ⟪((analyticToeplitz b)†) q.val.fst, hardyBasis 0⟫_ℂ +
      ⟪((analyticToeplitz a)†) q.val.snd, hardyBasis 0⟫_ℂ = 0 := by
    rw [← inner_add_left, SarasonPairSpace.adjoint_analyticToeplitz_add_eq_zero q, inner_zero_left]
  have hterm1 : ⟪q.val.fst, (R p).val.fst⟫_ℂ = ⟪hardyBackwardShift q.val.fst, p.val.fst⟫_ℂ -
      ⟪SarasonPairSpace.shiftedSymbolPair hab, p⟫_ℂ *
        ⟪((analyticToeplitz b)†) q.val.fst, hardyBasis 0⟫_ℂ := by
    rw [hfst, inner_sub_right, inner_smul_right]; exact congrArg₂ Sub.sub hS1 (congrArg _ hb1)
  have hterm2 : ⟪q.val.snd, (R p).val.snd⟫_ℂ = ⟪hardyBackwardShift q.val.snd, p.val.snd⟫_ℂ -
      ⟪SarasonPairSpace.shiftedSymbolPair hab, p⟫_ℂ *
        ⟪((analyticToeplitz a)†) q.val.snd, hardyBasis 0⟫_ℂ := by
    rw [hsnd, inner_sub_right, inner_smul_right]; exact congrArg₂ Sub.sub hS2 (congrArg _ ha2)
  calc ⟪q, ((sarasonBackwardShift a b)†) p⟫_ℂ
      = ⟪sarasonBackwardShift a b q, p⟫_ℂ :=
        ContinuousLinearMap.adjoint_inner_right (sarasonBackwardShift a b) q p
    _ = ⟪(sarasonBackwardShift a b q).val.fst, p.val.fst⟫_ℂ +
          ⟪(sarasonBackwardShift a b q).val.snd, p.val.snd⟫_ℂ := SarasonPairSpace.inner_eq _ _
    _ = ⟪hardyBackwardShift q.val.fst, p.val.fst⟫_ℂ + ⟪hardyBackwardShift q.val.snd, p.val.snd⟫_ℂ :=
        congrArg₂ HAdd.hAdd (by rw [fst_sarasonBackwardShift]) (by rw [snd_sarasonBackwardShift])
    _ = (⟪hardyBackwardShift q.val.fst, p.val.fst⟫_ℂ -
          ⟪SarasonPairSpace.shiftedSymbolPair hab, p⟫_ℂ *
            ⟪((analyticToeplitz b)†) q.val.fst, hardyBasis 0⟫_ℂ) +
        (⟪hardyBackwardShift q.val.snd, p.val.snd⟫_ℂ -
          ⟪SarasonPairSpace.shiftedSymbolPair hab, p⟫_ℂ *
            ⟪((analyticToeplitz a)†) q.val.snd, hardyBasis 0⟫_ℂ) := by
        linear_combination ⟪SarasonPairSpace.shiftedSymbolPair hab, p⟫_ℂ * hq
    _ = ⟪q.val.fst, (R p).val.fst⟫_ℂ + ⟪q.val.snd, (R p).val.snd⟫_ℂ :=
        congrArg₂ HAdd.hAdd hterm1.symm hterm2.symm
    _ = ⟪q, R p⟫_ℂ := (SarasonPairSpace.inner_eq _ _).symm

/-- First-coordinate action of `(sarasonBackwardShift a b)†` on $p \in \mathcal{G}_{a, b}$. -/
theorem fst_adjoint_sarasonBackwardShift (hab : Complex.IsPythagoreanPair a b)
    (p : SarasonPairSpace a b) :
    (((sarasonBackwardShift a b)†) p).val.fst = hardyShift p.val.fst -
      ⟪SarasonPairSpace.shiftedSymbolPair hab, p⟫_ℂ • analyticToeplitz b (hardyBasis 0) := by
  rw [adjoint_sarasonBackwardShift hab, sub_apply, InnerProductSpace.rankOne_apply,
    Submodule.coe_sub, WithLp.sub_fst, fst_sarasonForwardShift, SetLike.val_smul,
    WithLp.smul_fst, SarasonPairSpace.fst_symbolPair]

/-- Second-coordinate action of `(sarasonBackwardShift a b)†` on $p \in \mathcal{G}_{a, b}$,
showing exact cancellation of the $a(0)^{-1} e_0$ correction term. -/
theorem snd_adjoint_sarasonBackwardShift (hab : Complex.IsPythagoreanPair a b)
    (p : SarasonPairSpace a b) :
    (((sarasonBackwardShift a b)†) p).val.snd = hardyShift p.val.snd -
      ⟪SarasonPairSpace.shiftedSymbolPair hab, p⟫_ℂ • analyticToeplitz a (hardyBasis 0) := by
  rw [adjoint_sarasonBackwardShift hab, sub_apply, InnerProductSpace.rankOne_apply,
    Submodule.coe_sub, WithLp.sub_snd, snd_sarasonForwardShift, SetLike.val_smul,
    WithLp.smul_snd, SarasonPairSpace.snd_symbolPair, smul_sub, smul_smul, ← div_eq_mul_inv]; abel

/-- **Emptiness of the Point Spectrum of $X^\dagger$.** For every Pythagorean pair $(a, b)$ and
every scalar $\mu \in \mathbb{C}$, $\ker(X^\dagger - \mu I) = \bot$ on `SarasonPairSpace a b`. -/
theorem ker_adjoint_sarasonBackwardShift_sub_smul_eq_bot
    (hab : Complex.IsPythagoreanPair a b) (μ : ℂ) :
    LinearMap.ker (((sarasonBackwardShift a b)† -
      μ • (1 : SarasonPairSpace a b →L[ℂ] SarasonPairSpace a b)) :
        SarasonPairSpace a b →ₗ[ℂ] SarasonPairSpace a b) = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro p hp
  have heig : ((sarasonBackwardShift a b)†) p = μ • p := sub_eq_zero.mp (LinearMap.mem_ker.mp hp)
  let F : ℂ → ℂ := fun z ↦ p.val.fst.diskFunction z -
    (Complex.evalHInftyDisc b z / Complex.evalHInftyDisc a z) * p.val.snd.diskFunction z
  have hF_mul (w : ball (0 : ℂ) 1) : ((w : ℂ) - μ) * F w = 0 := by
    have h1 : (w : ℂ) * ⟪SarasonPairSpace.szegoPair hab w, p⟫_ℂ =
        μ * ⟪SarasonPairSpace.szegoPair hab w, p⟫_ℂ := by
      calc (w : ℂ) * ⟪SarasonPairSpace.szegoPair hab w, p⟫_ℂ
          = ⟪starRingEnd ℂ (w : ℂ) • SarasonPairSpace.szegoPair hab w, p⟫_ℂ := by
            rw [inner_smul_left, RingHomCompTriple.comp_apply, RingHom.id_apply]
        _ = ⟪sarasonBackwardShift a b (SarasonPairSpace.szegoPair hab w), p⟫_ℂ := by
            rw [sarasonBackwardShift_szegoPair]
        _ = ⟪SarasonPairSpace.szegoPair hab w, ((sarasonBackwardShift a b)†) p⟫_ℂ :=
            (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
        _ = μ * ⟪SarasonPairSpace.szegoPair hab w, p⟫_ℂ := by rw [heig, inner_smul_right]
    rw [SarasonPairSpace.inner_szegoPair] at h1; dsimp only [F]; linear_combination h1
  have hF_cont : ContinuousOn F (ball (0 : ℂ) 1) :=
    p.val.fst.differentiableOn_diskFunction.continuousOn.sub <|
      ((Complex.differentiableOn_evalHInftyDisc b).continuousOn.div
        (Complex.differentiableOn_evalHInftyDisc a).continuousOn fun z hz ↦
          hab.evalHInftyDisc_ne_zero z hz).mul p.val.snd.differentiableOn_diskFunction.continuousOn
  have hF_zero (w : ball (0 : ℂ) 1) : F w = 0 := by
    by_cases hne : (w : ℂ) ≠ μ
    · exact (mul_eq_zero.mp (hF_mul w)).resolve_left (sub_ne_zero.mpr hne)
    · push Not at hne; let δ : ℝ := (1 - ‖(w : ℂ)‖) / 2
      have hδ : 0 < δ := half_pos (sub_pos.mpr (mem_ball_zero_iff.mp w.property))
      let zn : ℕ → ℂ := fun n ↦ (w : ℂ) + ((δ / ((n : ℝ) + 2) : ℝ) : ℂ)
      have hzn_ball (n : ℕ) : zn n ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff]; have h1 : δ / ((n : ℝ) + 2) ≤ δ := div_le_self hδ.le (by linarith)
        have h2 : ‖(w : ℂ)‖ + δ < 1 := by dsimp only [δ]; linarith [mem_ball_zero_iff.mp w.property]
        calc ‖zn n‖ ≤ ‖(w : ℂ)‖ + ‖((δ / ((n : ℝ) + 2) : ℝ) : ℂ)‖ := norm_add_le _ _
          _ = ‖(w : ℂ)‖ + δ / ((n : ℝ) + 2) := by rw [Complex.norm_of_nonneg (by positivity)]
          _ < 1 := by linarith
      have hzn_zero (n : ℕ) : F (zn n) = 0 := by
        refine (mul_eq_zero.mp (hF_mul ⟨zn n, hzn_ball n⟩)).resolve_left (sub_ne_zero.mpr ?_)
        rw [← hne]; intro heq
        exact (div_pos hδ (by positivity)).ne'
          (Complex.ofReal_injective (add_left_cancel (heq.trans (add_zero _).symm)))
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
          fun n ↦ by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
      have h0 : Tendsto (fun n : ℕ ↦ ((δ / ((n : ℝ) + 2) : ℝ) : ℂ)) atTop (𝓝 0) :=
        (Complex.continuous_ofReal.continuousAt.tendsto.comp
          (by simpa using tendsto_const_nhds.mul h1 :
            Tendsto (fun n : ℕ ↦ δ * (1 / ((n : ℝ) + 2))) atTop (𝓝 0))).congr fun n ↦ by
          simp only [Function.comp_apply]; ring_nf
      exact tendsto_nhds_unique ((hF_cont.continuousAt
          (isOpen_ball.mem_nhds w.property)).tendsto.comp
        (by simpa [zn] using tendsto_const_nhds.add h0))
        (tendsto_const_nhds.congr fun n ↦ (hzn_zero n).symm)
  have horth : p ∈ (Submodule.span ℂ (Set.range (SarasonPairSpace.szegoPair hab)))ᗮ := by
    rw [Submodule.mem_orthogonal]; intro q hq
    refine Submodule.span_induction (fun x hx ↦ ?_) (by simp)
      (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
      (fun c x _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hq
    rcases hx with ⟨w, rfl⟩; rw [SarasonPairSpace.inner_szegoPair]; exact hF_zero w
  have hbot : (Submodule.span ℂ (Set.range (SarasonPairSpace.szegoPair hab)))ᗮ = ⊥ := by
    rw [← Submodule.orthogonal_closure, SarasonPairSpace.topologicalClosure_span_szegoPair hab,
      Submodule.top_orthogonal_eq_bot]
  rwa [hbot, Submodule.mem_bot] at horth

private lemma hardyBasis_repr_of_hardyBackwardShift_eq_smul {f : HardySpace} {μ : ℂ}
    (h : hardyBackwardShift f = μ • f) (n : ℕ) :
    hardyBasis.repr f n = μ ^ n * hardyBasis.repr f 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [← hardyBasis_repr_hardyBackwardShift, h, map_smul, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, ih, pow_succ', mul_assoc]

/-- For every Pythagorean pair $(a, b)$ and $w \in B(0, 1)$, $\ker(X - \overline{w} I)$ on
`SarasonPairSpace a b` is spanned by `szegoPair hab w`. -/
theorem ker_sarasonBackwardShift_sub_conj_smul (hab : Complex.IsPythagoreanPair a b)
    (w : ball (0 : ℂ) 1) :
    LinearMap.ker ((sarasonBackwardShift a b -
      starRingEnd ℂ (w : ℂ) • (1 : SarasonPairSpace a b →L[ℂ] SarasonPairSpace a b)) :
        SarasonPairSpace a b →ₗ[ℂ] SarasonPairSpace a b) =
      ℂ ∙ SarasonPairSpace.szegoPair hab w := by
  apply le_antisymm
  · intro p hp
    have heig : sarasonBackwardShift a b p = starRingEnd ℂ (w : ℂ) • p :=
      sub_eq_zero.mp (LinearMap.mem_ker.mp hp)
    have hfst : hardyBackwardShift p.val.fst = starRingEnd ℂ (w : ℂ) • p.val.fst := by
      have h1 := congrArg (fun q : SarasonPairSpace a b ↦ q.val.fst) heig
      rwa [fst_sarasonBackwardShift, SetLike.val_smul, WithLp.smul_fst] at h1
    let c : ℂ := hardyBasis.repr p.val.fst 0
    have hfk : p.val.fst = c • HardySpace.reproducingKernel w := by
      apply hardyBasis.repr.injective; ext n
      rw [hardyBasis_repr_of_hardyBackwardShift_eq_smul hfst n, map_smul, FunLike.coe_smul,
        Pi.smul_apply, smul_eq_mul, HardySpace.hardyBasis_repr_reproducingKernel, mul_comm]
    have hp_eq : p = c • SarasonPairSpace.szegoPair hab w := SarasonPairSpace.eq_of_fst_eq hab <| by
      rw [SetLike.val_smul, WithLp.smul_fst, SarasonPairSpace.fst_szegoPair]; exact hfk
    rw [hp_eq]; exact Submodule.mem_span_singleton.mpr ⟨c, rfl⟩
  · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
    simp [sarasonBackwardShift_szegoPair]

/-- Outside the open unit disc ($1 \le \|\mu\|$), $\ker(X - \mu I) = \bot$ on
`SarasonPairSpace a b` for any Pythagorean pair $(a, b)$. -/
theorem ker_sarasonBackwardShift_sub_smul_eq_bot_of_one_le_norm
    (hab : Complex.IsPythagoreanPair a b) {μ : ℂ} (hμ : 1 ≤ ‖μ‖) :
    LinearMap.ker ((sarasonBackwardShift a b -
      μ • (1 : SarasonPairSpace a b →L[ℂ] SarasonPairSpace a b)) :
        SarasonPairSpace a b →ₗ[ℂ] SarasonPairSpace a b) = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro p hp
  have heig : sarasonBackwardShift a b p = μ • p := sub_eq_zero.mp (LinearMap.mem_ker.mp hp)
  have hfst : hardyBackwardShift p.val.fst = μ • p.val.fst := by
    have h1 := congrArg (fun q : SarasonPairSpace a b ↦ q.val.fst) heig
    rwa [fst_sarasonBackwardShift, SetLike.val_smul, WithLp.smul_fst] at h1
  have hc0 : hardyBasis.repr p.val.fst 0 = 0 := by
    by_contra hne
    have hlim := (show Summable fun n : ℕ ↦ ‖hardyBasis.repr p.val.fst n‖ ^ 2 by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        (lp.memℓp (hardyBasis.repr p.val.fst)).summable (by norm_num)).tendsto_atTop_zero
    have hge (n : ℕ) : ‖hardyBasis.repr p.val.fst 0‖ ^ 2 ≤ ‖hardyBasis.repr p.val.fst n‖ ^ 2 := by
      rw [hardyBasis_repr_of_hardyBackwardShift_eq_smul hfst n, norm_mul, norm_pow, mul_pow]
      exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (one_le_pow₀ hμ))
    exact (sq_pos_of_pos (norm_pos_iff.mpr hne)).not_ge
      (le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall hge))
  refine SarasonPairSpace.eq_of_fst_eq hab ?_
  change p.val.fst = 0; apply hardyBasis.repr.injective; rw [map_zero]; ext n
  rw [hardyBasis_repr_of_hardyBackwardShift_eq_smul hfst n, hc0, mul_zero, FunLike.coe_zero,
    Pi.zero_apply]
end ImplicitSymbols
end Shifts
end DeBrangesRovnyak
