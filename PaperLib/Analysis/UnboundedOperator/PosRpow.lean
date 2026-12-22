/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent

import PaperLib.Analysis.UnboundedOperator.Friedrichs
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
import TauCeti.Analysis.Normed.Lp.Diagonal.Positive

/-!
# Fractional Powers of Coercive Self-Adjoint Operators on Real Hilbert Spaces

For a self-adjoint partial linear map `B : H →ₗ.[ℝ] H` on a real Hilbert space `H` satisfying a
strictly positive lower bound `B.HasLowerBound m` (`m > 0`), `0` lies in `B.continuousResolventSet`
and the bounded positive inverse `B.posInv = -B.resolvent 0 : H →L[ℝ] H` is a self-adjoint,
nonnegative, injective bounded operator with dense range `B.domain`, operator norm at most `m⁻¹`,
and real spectrum contained in `[0, m⁻¹]`. Using the real continuous functional calculus
(`CFC.rpow`) on `H →L[ℝ] H`, we construct and develop the full real-exponent scale of unbounded
fractional powers `B.posRpow s : H →ₗ.[ℝ] H` (`s ∈ ℝ`), establishing self-adjointness, closedness,
coercivity with lower bound `m ^ s` for `s ≥ 0`, domain monotonicity and quantitative norm bounds
for `q ≤ p`, universal shift identities between `s` and `s - 1`, intertwining with bounded
continuous functional calculus operators `cfc g B.posInv`, the half-power energy identity, the Kato
operator-core property of `B.domain` inside `(B.posRpow (1 / 2)).domain`, relative form-to-operator
domination, the Closed-Graph reverse estimate, and concrete infinite-dimensional witnesses on
`lp (fun _ : ℕ ↦ ℝ) 2`.

## Main declarations

* **Bounded positive inverse:** `LinearPMap.posInv`, `LinearPMap.posInv_def`,
  `LinearPMap.zero_mem_resolventSet_of_hasLowerBound`, `LinearPMap.posInv_mem_domain`,
  `LinearPMap.apply_posInv`, `LinearPMap.posInv_apply`, `LinearPMap.range_posInv`,
  `LinearPMap.isSelfAdjoint_posInv`, `LinearPMap.posInv_nonneg`, `LinearPMap.norm_posInv_le`,
  `LinearPMap.spectrum_posInv_subset`, `LinearPMap.injective_posInv`, `LinearPMap.ker_posInv`,
  `LinearPMap.denseRange_posInv`.
* **Fractional powers of `posInv`:** `LinearPMap.posInv_rpow_nonneg`,
  `LinearPMap.isSelfAdjoint_posInv_rpow`, `LinearPMap.norm_posInv_rpow_le`,
  `LinearPMap.posInv_rpow_add`, `LinearPMap.posInv_rpow_one`,
  `LinearPMap.injective_posInv_rpow`, `LinearPMap.denseRange_posInv_rpow`.
* **Real-exponent fractional powers `posRpow`:** `LinearPMap.posRpow`, `LinearPMap.posRpow_def`,
  `LinearPMap.posRpow_zero`, `LinearPMap.posRpow_zero_domain`, `LinearPMap.posRpow_zero_apply`,
  `LinearPMap.posRpow_of_neg`, `LinearPMap.posRpow_of_neg_apply`,
  `LinearPMap.posRpow_domain_of_nonpos`, `LinearPMap.mem_posRpow_domain_of_nonpos`,
  `LinearPMap.posInv_rpow_mem_posRpow_domain`, `LinearPMap.posRpow_domain_of_pos`,
  `LinearPMap.mem_posRpow_domain_iff_of_pos`, `LinearPMap.posRpow_posInv_rpow_apply`,
  `LinearPMap.posInv_rpow_posRpow_apply`, `LinearPMap.posRpow_one_eq_self`,
  `LinearPMap.posRpow_one_domain`, `LinearPMap.posRpow_neg_one_eq_posInv`,
  `LinearPMap.norm_posRpow_apply_le_of_nonpos`, `LinearPMap.isClosed_posRpow`,
  `LinearPMap.isNonnegative_posRpow`, `LinearPMap.isSelfAdjoint_posRpow`,
  `LinearPMap.hasLowerBound_posRpow`, `LinearPMap.norm_le_inv_rpow_mul_norm_posRpow`,
  `LinearPMap.posRpow_domain_le`, `LinearPMap.posRpow_eq_posInv_rpow_posRpow`,
  `LinearPMap.norm_posRpow_le_of_le`, `LinearPMap.posInv_posRpow_apply`,
  `LinearPMap.posInv_mem_posRpow_domain`, `LinearPMap.posRpow_posInv_eq_sub_one`,
  `LinearPMap.cfc_posInv_mem_posRpow_domain`, `LinearPMap.posRpow_cfc_posInv_apply`.
* **Half-power energy, core approximation, domination, and Closed-Graph reverse bound:**
  `LinearPMap.domain_le_posRpow_half`, `LinearPMap.inner_posRpow_half_eq_inner`,
  `LinearPMap.norm_sq_posRpow_half`, `LinearPMap.exists_seq_domain_tendsto_posRpow_half`,
  `LinearPMap.posRpow_half_domain_le_of_sq_le_inner`,
  `LinearPMap.norm_apply_le_posRpow_half_of_sq_le_inner`,
  `LinearPMap.exists_clm_comp_posRpow_half_eq_of_sq_le_inner`,
  `LinearPMap.exists_clm_posRpow_half_of_domain_le`,
  `LinearPMap.exists_clm_posRpow_half_of_domain_eq`.
* **Infinite-dimensional witnesses and hypothesis sharpness:**
  `LinearPMap.natSqShiftDiagDomain`, `LinearPMap.natSqShiftDiag`,
  `LinearPMap.hasLowerBound_natSqShiftDiag`, `LinearPMap.isSelfAdjoint_natSqShiftDiag`,
  `LinearPMap.natSqShiftDiag_domain_ne_top`, `LinearPMap.posRpow_half_natSqShiftDiag_single`,
  `LinearPMap.zero_notMem_resolventSet_zero`.

## References

* T. Kato, *Perturbation Theory for Linear Operators*, Springer (1995), Chapters V and VI.
* M. Reed and B. Simon, *Methods of Modern Mathematical Physics I–II*, Academic Press (1975, 1980).
* K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*, Springer (2012), Chapter 10.
* Jemal Rogava, Mikheil Tsiklauri, Zurab Vashakidze, *On stability and convergence of a
  three-layer semi-discrete scheme for an abstract analogue of the Ball integro-differential
  equation*, arXiv:2201.12345 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Topology TauCeti
open scoped InnerProductSpace LinearPMap NNReal ENNReal

namespace LinearPMap

/-! ### Bounded positive inverse `posInv` of a coercive self-adjoint operator -/

section PosInvDef

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The bounded inverse candidate `-B.resolvent 0 : H →L[ℝ] H` of a partial linear map `B` on a
real inner product space. When `0 ∈ B.continuousResolventSet` (in particular whenever `B` is
self-adjoint on a complete space with a positive lower bound), `B.posInv` is the continuous
two-sided inverse of `B : B.domain → H`. -/
def posInv (B : H →ₗ.[ℝ] H) : H →L[ℝ] H :=
  -B.resolvent 0

/-- Definitional unfolding of `LinearPMap.posInv`. -/
theorem posInv_def (B : H →ₗ.[ℝ] H) : B.posInv = -B.resolvent 0 := (rfl)

private lemma mul_norm_le_norm_zero_smul_sub {B : H →ₗ.[ℝ] H} {m : ℝ} (hm : B.HasLowerBound m)
    (u : B.domain) : m * ‖(u : H)‖ ≤ ‖(0 : ℝ) • (u : H) - B u‖ := by
  have h := hm.mul_norm_le_norm_sub_smul 0 u
  rwa [sub_zero, norm_sub_rev] at h

private lemma clm_mul_apply {S T : H →L[ℝ] H} (x : H) : (S * T) x = S (T x) := rfl

private lemma clm_pow_apply {T : H →L[ℝ] H} (n : ℕ) (x : H) : (T ^ n) x = (⇑T)^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', clm_mul_apply, ih, Function.iterate_succ_apply']

private lemma pmap_congr_fun {f g : H →ₗ.[ℝ] H} (h : f = g) {x : H} (hxf : x ∈ f.domain)
    (hxg : x ∈ g.domain) : f ⟨x, hxf⟩ = g ⟨x, hxg⟩ := by
  subst h
  rfl

private lemma pmap_mem_of_eq {f g : H →ₗ.[ℝ] H} (h : f = g) {x : H} (hxf : x ∈ f.domain) :
    x ∈ g.domain := by
  subst h
  exact hxf

private lemma ofInjective_symm_spec {f : H →ₗ[ℝ] H} (hf : Function.Injective f)
    (z : LinearMap.range f) : f ((LinearEquiv.ofInjective f hf).symm z) = (z : H) :=
  congrArg Subtype.val ((LinearEquiv.ofInjective f hf).apply_symm_apply z)

private lemma symm_ofInjective_apply {f : H →ₗ[ℝ] H} (hf : Function.Injective f) (x : H)
    (hx : f x ∈ LinearMap.range f) :
    (LinearEquiv.ofInjective f hf).symm ⟨f x, hx⟩ = x :=
  (LinearEquiv.ofInjective f hf).symm_apply_eq.mpr (Subtype.ext rfl)

/-- **Sharpness of `0 < m` in `zero_mem_resolventSet_of_hasLowerBound`.** On any nontrivial real
inner product space, the zero partial linear map `0 : H →ₗ.[ℝ] H` is nonnegative
(`HasLowerBound 0`), yet `0` does not belong to its continuous resolvent set. -/
theorem zero_notMem_resolventSet_zero [Nontrivial H] :
    (0 : ℝ) ∉ (0 : H →ₗ.[ℝ] H).continuousResolventSet := by
  intro h0
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  have heig : (0 : H →ₗ.[ℝ] H) ⟨x, trivial⟩ = (0 : ℝ) • x := by simp
  have hx0 : (⟨x, trivial⟩ : (0 : H →ₗ.[ℝ] H).domain) = 0 :=
    eq_zero_of_apply_eq_smul h0 ⟨x, trivial⟩ heig
  exact hx (congrArg Subtype.val hx0)

end PosInvDef

section PosInv

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma clm_selfAdjoint_inner {T : H →L[ℝ] H} (hT : IsSelfAdjoint T) (x y : H) :
    ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ :=
  hT.isSymmetric x y

/-- If `B : H →ₗ.[ℝ] H` is self-adjoint and bounded below by `m > 0`, then `0` belongs to the
continuous resolvent set of `B`. -/
theorem zero_mem_resolventSet_of_hasLowerBound {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B)
    {m : ℝ} (hm_pos : 0 < m) (hm : B.HasLowerBound m) : (0 : ℝ) ∈ B.continuousResolventSet :=
  hB.mem_continuousResolventSet_of_norm_le hm_pos (mul_norm_le_norm_zero_smul_sub hm)

/-- For a coercive self-adjoint `B`, `B.posInv` maps every vector of `H` into `B.domain`. -/
theorem posInv_mem_domain {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B) {m : ℝ} (hm_pos : 0 < m)
    (hm : B.HasLowerBound m) (x : H) : B.posInv x ∈ B.domain := by
  rw [posInv_def, _root_.neg_apply]
  exact B.domain.neg_mem (B.resolvent_mem_domain
    (zero_mem_resolventSet_of_hasLowerBound hB hm_pos hm) x)

/-- Right-inverse identity `B (B.posInv x) = x` for a coercive self-adjoint operator `B`. -/
theorem apply_posInv {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B) {m : ℝ} (hm_pos : 0 < m)
    (hm : B.HasLowerBound m) (x : H) :
    B ⟨B.posInv x, B.posInv_mem_domain hB hm_pos hm x⟩ = x := by
  have h0 := zero_mem_resolventSet_of_hasLowerBound hB hm_pos hm
  have hsub : (⟨B.posInv x, B.posInv_mem_domain hB hm_pos hm x⟩ : B.domain) =
      -⟨B.resolvent 0 x, B.resolvent_mem_domain h0 x⟩ :=
    Subtype.ext (by simp [posInv_def])
  rw [hsub, map_neg, B.apply_resolvent h0 x, zero_smul, zero_sub, neg_neg]

/-- Left-inverse identity `B.posInv (B u) = u` on `B.domain` for a coercive self-adjoint `B`. -/
theorem posInv_apply {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B) {m : ℝ} (hm_pos : 0 < m)
    (hm : B.HasLowerBound m) (u : B.domain) :
    B.posInv (B u) = (u : H) := by
  have h0 := zero_mem_resolventSet_of_hasLowerBound hB hm_pos hm
  rw [posInv_def, _root_.neg_apply, ← ContinuousLinearMap.map_neg]
  have hneg : -B u = (0 : ℝ) • (u : H) - B u := by simp
  rw [hneg, B.resolvent_smul_sub_apply h0 u]

/-- The range of `B.posInv` as a linear map equals `B.domain`. -/
theorem range_posInv {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B) {m : ℝ} (hm_pos : 0 < m)
    (hm : B.HasLowerBound m) : LinearMap.range B.posInv.toLinearMap = B.domain := by
  ext u
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe]
  exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ B.posInv_mem_domain hB hm_pos hm x,
    fun hu ↦ ⟨B ⟨u, hu⟩, B.posInv_apply hB hm_pos hm ⟨u, hu⟩⟩⟩

/-- For a coercive self-adjoint `B`, the bounded inverse `B.posInv` is self-adjoint. -/
theorem isSelfAdjoint_posInv {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B) {m : ℝ} (hm_pos : 0 < m)
    (hm : B.HasLowerBound m) : IsSelfAdjoint B.posInv := by
  rw [posInv_def]
  exact (hB.isSelfAdjoint_resolvent
    (zero_mem_resolventSet_of_hasLowerBound hB hm_pos hm) (by simp)).neg

/-- For a coercive self-adjoint `B`, `B.posInv` is nonnegative in the Loewner order. -/
theorem posInv_nonneg {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B) {m : ℝ} (hm_pos : 0 < m)
    (hm : B.HasLowerBound m) : 0 ≤ B.posInv := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive]
  refine ⟨(B.isSelfAdjoint_posInv hB hm_pos hm).isSymmetric, fun x ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real]
  let u : B.domain := ⟨B.posInv x, B.posInv_mem_domain hB hm_pos hm x⟩
  have hbu : B u = x := B.apply_posInv hB hm_pos hm x
  have hlow : m * ‖(u : H)‖ ^ 2 ≤ ⟪(u : H), B u⟫_ℝ := hm.le_inner_real u
  have hnn : 0 ≤ m * ‖(u : H)‖ ^ 2 := mul_nonneg hm_pos.le (sq_nonneg _)
  simpa only [u, hbu] using hnn.trans hlow

/-- Operator-norm bound `‖B.posInv‖ ≤ m⁻¹` for a self-adjoint operator with lower bound `m > 0`. -/
theorem norm_posInv_le {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B) {m : ℝ} (hm_pos : 0 < m)
    (hm : B.HasLowerBound m) : ‖B.posInv‖ ≤ m⁻¹ := by
  rw [posInv_def, norm_neg]
  exact hB.norm_resolvent_le_of_norm_le hm_pos (mul_norm_le_norm_zero_smul_sub hm)

/-- The real spectrum of `B.posInv` is contained in `[0, m⁻¹]`. -/
theorem spectrum_posInv_subset {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B) {m : ℝ} (hm_pos : 0 < m)
    (hm : B.HasLowerBound m) : _root_.spectrum ℝ B.posInv ⊆ Set.Icc 0 m⁻¹ := by
  intro r hr
  have hr_nn : 0 ≤ r := spectrum_nonneg_of_nonneg (B.posInv_nonneg hB hm_pos hm) hr
  have hr_norm : ‖r‖ ≤ ‖B.posInv‖ := _root_.spectrum.norm_le_norm_of_mem hr
  have hr_le : r ≤ m⁻¹ := by
    calc r ≤ |r| := le_abs_self r
      _ = ‖r‖ := Real.norm_eq_abs r |>.symm
      _ ≤ ‖B.posInv‖ := hr_norm
      _ ≤ m⁻¹ := B.norm_posInv_le hB hm_pos hm
  exact ⟨hr_nn, hr_le⟩

/-- `B.posInv` is injective when `B` is self-adjoint with a positive lower bound. -/
theorem injective_posInv {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B) {m : ℝ} (hm_pos : 0 < m)
    (hm : B.HasLowerBound m) : Function.Injective B.posInv := by
  intro x y hxy
  have hsub : (⟨B.posInv x, B.posInv_mem_domain hB hm_pos hm x⟩ : B.domain) =
      ⟨B.posInv y, B.posInv_mem_domain hB hm_pos hm y⟩ := Subtype.ext hxy
  calc x = B ⟨B.posInv x, B.posInv_mem_domain hB hm_pos hm x⟩ :=
        (B.apply_posInv hB hm_pos hm x).symm
    _ = B ⟨B.posInv y, B.posInv_mem_domain hB hm_pos hm y⟩ := congrArg B hsub
    _ = y := B.apply_posInv hB hm_pos hm y

/-- The kernel of `B.posInv` is trivial. -/
theorem ker_posInv {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B) {m : ℝ} (hm_pos : 0 < m)
    (hm : B.HasLowerBound m) : LinearMap.ker B.posInv.toLinearMap = ⊥ :=
  LinearMap.ker_eq_bot.mpr (B.injective_posInv hB hm_pos hm)

/-- `B.posInv` has dense range when `B` is self-adjoint with a positive lower bound. -/
theorem denseRange_posInv {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B) {m : ℝ} (hm_pos : 0 < m)
    (hm : B.HasLowerBound m) : DenseRange B.posInv := by
  have hrange : Set.range B.posInv = (B.domain : Set H) := by
    rw [← B.range_posInv hB hm_pos hm]
    rfl
  rw [DenseRange, hrange]
  exact hB.dense_domain

/-! ### Fractional powers of `posInv` via `CFC.rpow` -/

/-- Every real CFC power `B.posInv ^ p` is nonnegative in the Loewner order. -/
theorem posInv_rpow_nonneg (B : H →ₗ.[ℝ] H) (p : ℝ) : 0 ≤ B.posInv ^ p :=
  CFC.rpow_nonneg

/-- Every real CFC power `B.posInv ^ p` is self-adjoint. -/
theorem isSelfAdjoint_posInv_rpow (B : H →ₗ.[ℝ] H) (p : ℝ) : IsSelfAdjoint (B.posInv ^ p) :=
  (B.posInv_rpow_nonneg p).isSelfAdjoint

/-- Operator-norm bound `‖B.posInv ^ p‖ ≤ m ^ (-p)` for `p > 0` when `B` has lower bound `m > 0`. -/
theorem norm_posInv_rpow_le {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B) {m : ℝ} (hm_pos : 0 < m)
    (hm : B.HasLowerBound m) {p : ℝ} (hp : 0 < p) : ‖B.posInv ^ p‖ ≤ m ^ (-p) := by
  rw [CFC.rpow_eq_cfc_real (B.posInv_nonneg hB hm_pos hm)]
  refine norm_cfc_le (Real.rpow_nonneg hm_pos.le (-p)) fun r hr ↦ ?_
  obtain ⟨hr0, hrm⟩ := B.spectrum_posInv_subset hB hm_pos hm hr
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hr0 p), Real.rpow_neg hm_pos.le,
    ← Real.inv_rpow hm_pos.le]
  exact Real.rpow_le_rpow hr0 hrm hp.le

/-- Semigroup law `B.posInv ^ (p + q) = B.posInv ^ p * B.posInv ^ q` for positive exponents
`p, q > 0`. -/
theorem posInv_rpow_add (B : H →ₗ.[ℝ] H) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    B.posInv ^ (p + q) = B.posInv ^ p * B.posInv ^ q := by
  let p' : ℝ≥0 := ⟨p, hp.le⟩
  let q' : ℝ≥0 := ⟨q, hq.le⟩
  have hp' : 0 < p' := hp
  have hq' : 0 < q' := hq
  have hpq' : 0 < p' + q' := add_pos hp' hq'
  calc B.posInv ^ (p + q)
      = B.posInv ^ ((p' + q' : ℝ≥0) : ℝ) := rfl
    _ = B.posInv ^ (p' + q') := (CFC.nnrpow_eq_rpow hpq').symm
    _ = B.posInv ^ p' * B.posInv ^ q' := CFC.nnrpow_add hp' hq'
    _ = B.posInv ^ (p' : ℝ) * B.posInv ^ (q' : ℝ) := by
        rw [CFC.nnrpow_eq_rpow hp', CFC.nnrpow_eq_rpow hq']
    _ = B.posInv ^ p * B.posInv ^ q := rfl

/-- First power identity `B.posInv ^ (1 : ℝ) = B.posInv` for a coercive self-adjoint `B`. -/
theorem posInv_rpow_one {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B) {m : ℝ} (hm_pos : 0 < m)
    (hm : B.HasLowerBound m) : B.posInv ^ (1 : ℝ) = B.posInv :=
  CFC.rpow_one B.posInv (B.posInv_nonneg hB hm_pos hm)

/-- For every `p > 0`, `B.posInv ^ p` is injective when `B` is self-adjoint with lower bound
`m > 0`. -/
theorem injective_posInv_rpow {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B) {m : ℝ} (hm_pos : 0 < m)
    (hm : B.HasLowerBound m) {p : ℝ} (hp : 0 < p) : Function.Injective (B.posInv ^ p) := by
  let n : ℕ := Nat.floor p + 1
  have hlt : p < (n : ℝ) := by
    dsimp only [n]
    push_cast
    exact Nat.lt_floor_add_one p
  let q : ℝ := (n : ℝ) - p
  have hq : 0 < q := sub_pos.mpr hlt
  have hmul : B.posInv ^ q * B.posInv ^ p = B.posInv ^ n := by
    calc B.posInv ^ q * B.posInv ^ p
        = B.posInv ^ (q + p) := (B.posInv_rpow_add hq hp).symm
      _ = B.posInv ^ (n : ℝ) := by rw [sub_add_cancel]
      _ = B.posInv ^ n := CFC.rpow_natCast B.posInv n (B.posInv_nonneg hB hm_pos hm)
  intro x y hxy
  have hiter : (⇑B.posInv)^[n] x = (⇑B.posInv)^[n] y := by
    rw [← clm_pow_apply, ← clm_pow_apply, ← hmul, clm_mul_apply, clm_mul_apply, hxy]
  exact (B.injective_posInv hB hm_pos hm).iterate n hiter

/-- For every `p > 0`, `B.posInv ^ p` has dense range when `B` is self-adjoint with lower bound
`m > 0`. -/
theorem denseRange_posInv_rpow {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B) {m : ℝ} (hm_pos : 0 < m)
    (hm : B.HasLowerBound m) {p : ℝ} (hp : 0 < p) : DenseRange (B.posInv ^ p) := by
  let T : H →L[ℝ] H := B.posInv ^ p
  have hT_adj : ContinuousLinearMap.adjoint T = T :=
    ContinuousLinearMap.isSelfAdjoint_iff'.mp (B.isSelfAdjoint_posInv_rpow p)
  have hker : LinearMap.ker T.toLinearMap = ⊥ :=
    LinearMap.ker_eq_bot.mpr (B.injective_posInv_rpow hB hm_pos hm hp)
  have horth : (LinearMap.range T.toLinearMap)ᗮ = ⊥ := by
    change T.rangeᗮ = ⊥
    rw [T.orthogonal_range, hT_adj]
    exact hker
  have htop : (LinearMap.range T.toLinearMap).topologicalClosure = ⊤ :=
    Submodule.topologicalClosure_eq_top_iff.mpr horth
  exact Submodule.dense_iff_topologicalClosure_eq_top.mpr htop

/-! ### Unbounded real-exponent fractional powers `posRpow` -/

/-- The **real-exponent fractional power** `B.posRpow s : H →ₗ.[ℝ] H` (`s : ℝ`), defined without
proof parameters in its signature so that the domain type `(B.posRpow s).domain` depends only on
`B` and `s`:
* for `s < 0`, it is the everywhere-defined bounded operator `(B.posInv ^ (-s)).toPMap ⊤`;
* for `s = 0`, it is the everywhere-defined identity `(ContinuousLinearMap.id ℝ H).toPMap ⊤`;
* for `s > 0`, it is the algebraic inverse of `B.posInv ^ s` on its range whenever `B.posInv ^ s`
  is injective (and `0` otherwise). -/
def posRpow (B : H →ₗ.[ℝ] H) (s : ℝ) : H →ₗ.[ℝ] H := by
  classical
  exact
    if s < 0 then
      ((B.posInv ^ (-s) : H →L[ℝ] H) : H →ₗ[ℝ] H).toPMap ⊤
    else if s = 0 then
      ((ContinuousLinearMap.id ℝ H : H →L[ℝ] H) : H →ₗ[ℝ] H).toPMap ⊤
    else if h : Function.Injective (B.posInv ^ s) then
      { domain := LinearMap.range (B.posInv ^ s).toLinearMap
        toFun := (LinearEquiv.ofInjective (B.posInv ^ s).toLinearMap h).symm.toLinearMap }
    else
      0

/-- Definitional unfolding of `LinearPMap.posRpow`. -/
theorem posRpow_def (B : H →ₗ.[ℝ] H) (s : ℝ) :
    B.posRpow s =
      if s < 0 then
        ((B.posInv ^ (-s) : H →L[ℝ] H) : H →ₗ[ℝ] H).toPMap ⊤
      else if s = 0 then
        ((ContinuousLinearMap.id ℝ H : H →L[ℝ] H) : H →ₗ[ℝ] H).toPMap ⊤
      else
        @dite _ (Function.Injective (B.posInv ^ s)) (Classical.propDecidable _)
          (fun h ↦
            { domain := LinearMap.range (B.posInv ^ s).toLinearMap
              toFun := (LinearEquiv.ofInjective (B.posInv ^ s).toLinearMap h).symm.toLinearMap })
          (fun _ ↦ 0) := (rfl)

@[simp]
theorem posRpow_zero (B : H →ₗ.[ℝ] H) :
    B.posRpow 0 = ((ContinuousLinearMap.id ℝ H : H →L[ℝ] H) : H →ₗ[ℝ] H).toPMap ⊤ := by
  rw [posRpow_def]
  simp

theorem posRpow_zero_domain (B : H →ₗ.[ℝ] H) : (B.posRpow 0).domain = ⊤ := by
  rw [posRpow_zero, LinearMap.toPMap_domain]

theorem posRpow_zero_apply (B : H →ₗ.[ℝ] H) (x : (B.posRpow 0).domain) :
    B.posRpow 0 x = (x : H) := by
  rw [pmap_congr_fun (B.posRpow_zero) x.property trivial]
  rfl

/-- Evaluation of `B.posRpow s` as `(B.posInv ^ (-s)).toPMap ⊤` when `s < 0`. -/
theorem posRpow_of_neg (B : H →ₗ.[ℝ] H) {s : ℝ} (hs : s < 0) :
    B.posRpow s = ((B.posInv ^ (-s) : H →L[ℝ] H) : H →ₗ[ℝ] H).toPMap ⊤ := by
  rw [posRpow_def]
  simp [hs]

/-- Pointwise evaluation of `B.posRpow s` for `s < 0`. -/
theorem posRpow_of_neg_apply (B : H →ₗ.[ℝ] H) {s : ℝ} (hs : s < 0) (x : (B.posRpow s).domain) :
    B.posRpow s x = (B.posInv ^ (-s)) (x : H) :=
  pmap_congr_fun (B.posRpow_of_neg hs) x.property trivial

/-- For every `s ≤ 0`, the domain of `B.posRpow s` is the entire space `⊤`. -/
theorem posRpow_domain_of_nonpos (B : H →ₗ.[ℝ] H) {s : ℝ} (hs : s ≤ 0) :
    (B.posRpow s).domain = ⊤ := by
  rcases lt_or_eq_of_le hs with hlt | rfl
  · rw [B.posRpow_of_neg hlt, LinearMap.toPMap_domain]
  · exact B.posRpow_zero_domain

/-- Every vector `x : H` lies in `(B.posRpow s).domain` when `s ≤ 0`. -/
theorem mem_posRpow_domain_of_nonpos (B : H →ₗ.[ℝ] H) {s : ℝ} (hs : s ≤ 0) (x : H) :
    x ∈ (B.posRpow s).domain := by
  rw [B.posRpow_domain_of_nonpos hs]
  trivial

private lemma posRpow_of_pos_of_injective (B : H →ₗ.[ℝ] H) {s : ℝ} (hs : 0 < s)
    (hinj : Function.Injective (B.posInv ^ s)) :
    B.posRpow s =
      { domain := LinearMap.range (B.posInv ^ s).toLinearMap
        toFun := (LinearEquiv.ofInjective (B.posInv ^ s).toLinearMap hinj).symm.toLinearMap } := by
  classical
  rw [posRpow_def]
  have hnl : ¬ s < 0 := not_lt.mpr hs.le
  have hne : s ≠ 0 := hs.ne'
  simp [hnl, hne, hinj]

private lemma posRpow_of_pos_of_not_injective (B : H →ₗ.[ℝ] H) {s : ℝ} (hs : 0 < s)
    (hninj : ¬ Function.Injective (B.posInv ^ s)) : B.posRpow s = 0 := by
  classical
  rw [posRpow_def]
  have hnl : ¬ s < 0 := not_lt.mpr hs.le
  have hne : s ≠ 0 := hs.ne'
  simp [hnl, hne, hninj]

/-- Unconditionally, `(B.posInv ^ s) x` belongs to `(B.posRpow s).domain` for every `s : ℝ` and
`x : H`. -/
@[simp]
theorem posInv_rpow_mem_posRpow_domain (B : H →ₗ.[ℝ] H) (s : ℝ) (x : H) :
    (B.posInv ^ s) x ∈ (B.posRpow s).domain := by
  rcases le_or_gt s 0 with hs | hs
  · exact B.mem_posRpow_domain_of_nonpos hs _
  · by_cases hinj : Function.Injective (B.posInv ^ s)
    · exact pmap_mem_of_eq (B.posRpow_of_pos_of_injective hs hinj).symm ⟨x, rfl⟩
    · exact pmap_mem_of_eq (B.posRpow_of_pos_of_not_injective hs hinj).symm trivial

/-- For a coercive self-adjoint `B` and `s > 0`, `(B.posRpow s).domain` is the range of
`B.posInv ^ s`. -/
theorem posRpow_domain_of_pos {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B) {m : ℝ} (hm_pos : 0 < m)
    (hm : B.HasLowerBound m) {s : ℝ} (hs : 0 < s) :
    (B.posRpow s).domain = LinearMap.range (B.posInv ^ s).toLinearMap := by
  rw [B.posRpow_of_pos_of_injective hs (B.injective_posInv_rpow hB hm_pos hm hs)]

/-- Domain membership characterization for `B.posRpow s` when `s > 0`. -/
theorem mem_posRpow_domain_iff_of_pos {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B) {m : ℝ}
    (hm_pos : 0 < m) (hm : B.HasLowerBound m) {s : ℝ} (hs : 0 < s) (x : H) :
    x ∈ (B.posRpow s).domain ↔ ∃ y : H, (B.posInv ^ s) y = x := by
  rw [B.posRpow_domain_of_pos hB hm_pos hm hs, LinearMap.mem_range]
  rfl

/-- Right-inverse identity `B.posRpow s ((B.posInv ^ s) x) = x` for `s > 0`. -/
theorem posRpow_posInv_rpow_apply {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B) {m : ℝ}
    (hm_pos : 0 < m) (hm : B.HasLowerBound m) {s : ℝ} (hs : 0 < s) (x : H) :
    B.posRpow s ⟨(B.posInv ^ s) x, B.posInv_rpow_mem_posRpow_domain s x⟩ = x := by
  have hinj := B.injective_posInv_rpow hB hm_pos hm hs
  have heq := B.posRpow_of_pos_of_injective hs hinj
  have hmem : (B.posInv ^ s) x ∈ LinearMap.range (B.posInv ^ s).toLinearMap := ⟨x, rfl⟩
  rw [pmap_congr_fun heq (B.posInv_rpow_mem_posRpow_domain s x) hmem]
  exact symm_ofInjective_apply hinj x hmem

/-- Left-inverse identity `(B.posInv ^ s) (B.posRpow s u) = u` on `(B.posRpow s).domain` for
`s > 0`. -/
theorem posInv_rpow_posRpow_apply {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B) {m : ℝ}
    (hm_pos : 0 < m) (hm : B.HasLowerBound m) {s : ℝ} (hs : 0 < s) (u : (B.posRpow s).domain) :
    (B.posInv ^ s) (B.posRpow s u) = (u : H) := by
  obtain ⟨y, hy⟩ := (B.mem_posRpow_domain_iff_of_pos hB hm_pos hm hs (u : H)).mp u.property
  have hu : u = ⟨(B.posInv ^ s) y, B.posInv_rpow_mem_posRpow_domain s y⟩ := Subtype.ext hy.symm
  rw [hu, B.posRpow_posInv_rpow_apply hB hm_pos hm hs y]

/-- First power consistency `B.posRpow 1 = B` for a coercive self-adjoint operator `B`. -/
theorem posRpow_one_eq_self {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B) {m : ℝ} (hm_pos : 0 < m)
    (hm : B.HasLowerBound m) : B.posRpow 1 = B := by
  have hdom : (B.posRpow 1).domain = B.domain := by
    rw [B.posRpow_domain_of_pos hB hm_pos hm zero_lt_one, B.posInv_rpow_one hB hm_pos hm,
      B.range_posInv hB hm_pos hm]
  refine LinearPMap.ext hdom fun x hx hx' ↦ B.injective_posInv hB hm_pos hm ?_
  have h1 := B.posInv_rpow_posRpow_apply hB hm_pos hm zero_lt_one ⟨x, hx⟩
  rw [B.posInv_rpow_one hB hm_pos hm] at h1
  exact h1.trans (B.posInv_apply hB hm_pos hm ⟨x, hx'⟩).symm

/-- Domain consistency `(B.posRpow 1).domain = B.domain` for a coercive self-adjoint `B`. -/
theorem posRpow_one_domain {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B) {m : ℝ} (hm_pos : 0 < m)
    (hm : B.HasLowerBound m) : (B.posRpow 1).domain = B.domain :=
  congrArg LinearPMap.domain (B.posRpow_one_eq_self hB hm_pos hm)

/-- Negative unit power consistency `B.posRpow (-1) = B.posInv.toPMap ⊤`. -/
theorem posRpow_neg_one_eq_posInv {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B) {m : ℝ}
    (hm_pos : 0 < m) (hm : B.HasLowerBound m) :
    B.posRpow (-1) = ((B.posInv : H →L[ℝ] H) : H →ₗ[ℝ] H).toPMap ⊤ := by
  rw [B.posRpow_of_neg (by norm_num : (-1 : ℝ) < 0), neg_neg, B.posInv_rpow_one hB hm_pos hm]

/-- Vector norm estimate `‖B.posRpow s x‖ ≤ m ^ s * ‖x‖` for nonpositive exponents `s ≤ 0`. -/
theorem norm_posRpow_apply_le_of_nonpos {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B) {m : ℝ}
    (hm_pos : 0 < m) (hm : B.HasLowerBound m) {s : ℝ} (hs : s ≤ 0) (x : (B.posRpow s).domain) :
    ‖B.posRpow s x‖ ≤ m ^ s * ‖(x : H)‖ := by
  rcases lt_or_eq_of_le hs with hlt | rfl
  · rw [B.posRpow_of_neg_apply hlt x]
    calc ‖(B.posInv ^ (-s)) (x : H)‖
        ≤ ‖B.posInv ^ (-s)‖ * ‖(x : H)‖ := (B.posInv ^ (-s)).le_opNorm (x : H)
      _ ≤ m ^ (-(-s)) * ‖(x : H)‖ :=
          mul_le_mul_of_nonneg_right (B.norm_posInv_rpow_le hB hm_pos hm (neg_pos.mpr hlt))
            (norm_nonneg _)
      _ = m ^ s * ‖(x : H)‖ := by rw [neg_neg]
  · rw [B.posRpow_zero_apply x, Real.rpow_zero, one_mul]

/-- Every partial linear map `B.posRpow s` (`s : ℝ`) has closed graph in `H × H`. -/
theorem isClosed_posRpow (B : H →ₗ.[ℝ] H) (s : ℝ) : (B.posRpow s).IsClosed := by
  have hcl_toPMap (T : H →L[ℝ] H) : (((T : H →ₗ[ℝ] H).toPMap ⊤) : H →ₗ.[ℝ] H).IsClosed := by
    have h0 : (0 : H →ₗ.[ℝ] H).IsClosed := isSelfAdjoint_zero.isClosed
    have hadd : ((0 : H →ₗ.[ℝ] H) + (T : H →ₗ[ℝ] H).toPMap ⊤) = (T : H →ₗ[ℝ] H).toPMap ⊤ := by
      refine LinearPMap.ext (by simp) fun x hx hx' ↦ ?_
      change (0 : H →ₗ.[ℝ] H) ⟨x, trivial⟩ + T x = T x
      simp
    rw [← hadd]
    exact (isClosed_add_toPMap_top_iff (0 : H →ₗ.[ℝ] H) T).mpr h0
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · rw [B.posRpow_of_neg hs]
    exact hcl_toPMap (B.posInv ^ (-s))
  · rw [B.posRpow_zero]
    exact hcl_toPMap (ContinuousLinearMap.id ℝ H)
  · by_cases hinj : Function.Injective (B.posInv ^ s)
    · have heq := B.posRpow_of_pos_of_injective hs hinj
      have hgraph : ((B.posRpow s).graph : Set (H × H)) =
          {p : H × H | p.1 = (B.posInv ^ s) p.2} := by
        ext ⟨x, y⟩
        simp only [SetLike.mem_coe, mem_graph_iff, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨u, rfl, rfl⟩
          have hmem : (u : H) ∈ LinearMap.range (B.posInv ^ s).toLinearMap :=
            pmap_mem_of_eq heq u.property
          rw [pmap_congr_fun heq u.property hmem]
          exact (ofInjective_symm_spec hinj ⟨(u : H), hmem⟩).symm
        · intro hxy
          have hmem' : x ∈ (B.posRpow s).domain := hxy ▸ B.posInv_rpow_mem_posRpow_domain s y
          have hmem : x ∈ LinearMap.range (B.posInv ^ s).toLinearMap := hxy ▸ ⟨y, rfl⟩
          refine ⟨⟨x, hmem'⟩, rfl, ?_⟩
          rw [pmap_congr_fun heq hmem' hmem]
          subst hxy
          exact symm_ofInjective_apply hinj y hmem
      rw [LinearPMap.IsClosed, hgraph]
      exact isClosed_eq continuous_fst ((B.posInv ^ s).continuous.comp continuous_snd)
    · rw [B.posRpow_of_pos_of_not_injective hs hinj]
      exact isSelfAdjoint_zero.isClosed

/-- Every fractional power `B.posRpow s` (`s : ℝ`) is a nonnegative partial linear map. -/
theorem isNonnegative_posRpow (B : H →ₗ.[ℝ] H) (s : ℝ) : (B.posRpow s).IsNonnegative := by
  rw [isNonnegative_iff_real]
  intro u
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · rw [B.posRpow_of_neg_apply hs u]
    have hpos := ContinuousLinearMap.nonneg_iff_isPositive.mp (B.posInv_rpow_nonneg (-s))
    rw [← clm_selfAdjoint_inner (B.isSelfAdjoint_posInv_rpow (-s)) (u : H) (u : H)]
    simpa [ContinuousLinearMap.reApplyInnerSelf_apply] using hpos.re_inner_nonneg_left (u : H)
  · rw [B.posRpow_zero_apply u, real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  · by_cases hinj : Function.Injective (B.posInv ^ s)
    · have heq := B.posRpow_of_pos_of_injective hs hinj
      have hmem : (u : H) ∈ LinearMap.range (B.posInv ^ s).toLinearMap :=
          pmap_mem_of_eq heq u.property
      set y : H := B.posRpow s u
      have huy : (u : H) = (B.posInv ^ s) y := by
        have hy : y = (LinearEquiv.ofInjective (B.posInv ^ s).toLinearMap hinj).symm
            ⟨(u : H), hmem⟩ := pmap_congr_fun heq u.property hmem
        rw [hy]
        exact (ofInjective_symm_spec hinj ⟨(u : H), hmem⟩).symm
      have hhalf : B.posInv ^ s = B.posInv ^ (s / 2) * B.posInv ^ (s / 2) := by
        rw [← B.posInv_rpow_add (half_pos hs) (half_pos hs), add_halves]
      rw [huy, hhalf, clm_mul_apply, clm_selfAdjoint_inner (B.isSelfAdjoint_posInv_rpow (s / 2)),
        real_inner_self_eq_norm_sq]
      exact sq_nonneg _
    · have h0 : B.posRpow s u = 0 :=
        pmap_congr_fun (B.posRpow_of_pos_of_not_injective hs hinj) u.property trivial
      rw [h0, inner_zero_right]

/-- Every real-exponent fractional power `B.posRpow s` (`s : ℝ`) of a coercive self-adjoint
operator `B` is self-adjoint. -/
theorem isSelfAdjoint_posRpow {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B) {m : ℝ} (hm_pos : 0 < m)
    (hm : B.HasLowerBound m) (s : ℝ) : IsSelfAdjoint (B.posRpow s) := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · rw [B.posRpow_of_neg hs]
    exact isSelfAdjoint_toPMap_top (B.isSelfAdjoint_posInv_rpow (-s))
  · rw [B.posRpow_zero]
    exact isSelfAdjoint_toPMap_top (by simpa [ContinuousLinearMap.one_def] using
      (IsSelfAdjoint.one (R := H →L[ℝ] H)))
  · have hsym : (B.posRpow s).IsFormalAdjoint (B.posRpow s) := by
      intro u v
      have hu := B.posInv_rpow_posRpow_apply hB hm_pos hm hs u
      have hv := B.posInv_rpow_posRpow_apply hB hm_pos hm hs v
      calc ⟪B.posRpow s u, (v : H)⟫_ℝ
          = ⟪B.posRpow s u, (B.posInv ^ s) (B.posRpow s v)⟫_ℝ := by rw [hv]
        _ = ⟪(B.posInv ^ s) (B.posRpow s u), B.posRpow s v⟫_ℝ :=
            (clm_selfAdjoint_inner (B.isSelfAdjoint_posInv_rpow s) _ _).symm
        _ = ⟪(u : H), B.posRpow s v⟫_ℝ := by rw [hu]
    refine isSelfAdjoint_of_surjective_sub_smul hsym (μ := 0) fun z ↦ ?_
    refine ⟨⟨(B.posInv ^ s) z, B.posInv_rpow_mem_posRpow_domain s z⟩, ?_⟩
    simp [B.posRpow_posInv_rpow_apply hB hm_pos hm hs z]

/-- For every `s ≥ 0`, `B.posRpow s` has lower bound `m ^ s` whenever `B` is self-adjoint with
lower bound `m > 0`. -/
theorem hasLowerBound_posRpow {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B) {m : ℝ} (hm_pos : 0 < m)
    (hm : B.HasLowerBound m) {s : ℝ} (hs : 0 ≤ s) : (B.posRpow s).HasLowerBound (m ^ s) := by
  rw [hasLowerBound_real_iff]
  intro u
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · rw [B.posRpow_zero_apply u, Real.rpow_zero, one_mul, real_inner_self_eq_norm_sq]
  · set y : H := B.posRpow s u
    have huy : (u : H) = (B.posInv ^ s) y :=
      (B.posInv_rpow_posRpow_apply hB hm_pos hm hs_pos u).symm
    have hhalf : B.posInv ^ s = B.posInv ^ (s / 2) * B.posInv ^ (s / 2) := by
      rw [← B.posInv_rpow_add (half_pos hs_pos) (half_pos hs_pos), add_halves]
    let T : H →L[ℝ] H := B.posInv ^ (s / 2)
    have hinner : ⟪(u : H), y⟫_ℝ = ‖T y‖ ^ 2 := by
      rw [huy, hhalf, clm_mul_apply, clm_selfAdjoint_inner (B.isSelfAdjoint_posInv_rpow (s / 2)),
        real_inner_self_eq_norm_sq]
    have hnorm_u : ‖(u : H)‖ ≤ m ^ (-(s / 2)) * ‖T y‖ := by
      rw [huy, hhalf, clm_mul_apply]
      calc ‖T (T y)‖ ≤ ‖T‖ * ‖T y‖ := T.le_opNorm (T y)
        _ ≤ m ^ (-(s / 2)) * ‖T y‖ :=
            mul_le_mul_of_nonneg_right (B.norm_posInv_rpow_le hB hm_pos hm (half_pos hs_pos))
              (norm_nonneg _)
    have hsq : ‖(u : H)‖ ^ 2 ≤ m ^ (-s) * ‖T y‖ ^ 2 := by
      have hpow : (m ^ (-(s / 2))) ^ 2 = m ^ (-s) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]
        congr 1
        ring
      calc ‖(u : H)‖ ^ 2 ≤ (m ^ (-(s / 2)) * ‖T y‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm_u 2
        _ = (m ^ (-(s / 2))) ^ 2 * ‖T y‖ ^ 2 := mul_pow _ _ 2
        _ = m ^ (-s) * ‖T y‖ ^ 2 := by rw [hpow]
    rw [hinner]
    calc m ^ s * ‖(u : H)‖ ^ 2
        ≤ m ^ s * (m ^ (-s) * ‖T y‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg hm_pos.le s)
      _ = (m ^ s * m ^ (-s)) * ‖T y‖ ^ 2 := (mul_assoc _ _ _).symm
      _ = ‖T y‖ ^ 2 := by rw [← Real.rpow_add hm_pos, add_neg_cancel, Real.rpow_zero, one_mul]

/-- Coercive norm lower bound `‖u‖ ≤ m ^ (-s) * ‖B.posRpow s u‖` for `s ≥ 0`. -/
theorem norm_le_inv_rpow_mul_norm_posRpow {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B) {m : ℝ}
    (hm_pos : 0 < m) (hm : B.HasLowerBound m) {s : ℝ} (hs : 0 ≤ s) (u : (B.posRpow s).domain) :
    ‖(u : H)‖ ≤ m ^ (-s) * ‖B.posRpow s u‖ := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · rw [B.posRpow_zero_apply u, neg_zero, Real.rpow_zero, one_mul]
  · rw [← B.posInv_rpow_posRpow_apply hB hm_pos hm hs_pos u]
    calc ‖(B.posInv ^ s) (B.posRpow s u)‖
        ≤ ‖B.posInv ^ s‖ * ‖B.posRpow s u‖ := (B.posInv ^ s).le_opNorm _
      _ ≤ m ^ (-s) * ‖B.posRpow s u‖ :=
          mul_le_mul_of_nonneg_right (B.norm_posInv_rpow_le hB hm_pos hm hs_pos) (norm_nonneg _)

/-- **Domain monotonicity of `posRpow`:** for any real exponents `q ≤ p`,
`(B.posRpow p).domain ≤ (B.posRpow q).domain`. -/
theorem posRpow_domain_le {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B) {m : ℝ} (hm_pos : 0 < m)
    (hm : B.HasLowerBound m) {p q : ℝ} (hqp : q ≤ p) :
    (B.posRpow p).domain ≤ (B.posRpow q).domain := by
  rcases le_or_gt q 0 with hq | hq
  · rw [B.posRpow_domain_of_nonpos hq]
    exact le_top
  · rcases eq_or_lt_of_le hqp with rfl | hlt
    · exact le_rfl
    · have hp : 0 < p := hq.trans hlt
      intro x hx
      obtain ⟨y, rfl⟩ := (B.mem_posRpow_domain_iff_of_pos hB hm_pos hm hp x).mp hx
      have hsplit : p = q + (p - q) := (add_sub_cancel q p).symm
      rw [hsplit, B.posInv_rpow_add hq (sub_pos.mpr hlt), clm_mul_apply]
      exact B.posInv_rpow_mem_posRpow_domain q _

/-- **Universal connecting identity across the real fractional-power scale:** for all real
exponents `q < p` and every `u ∈ (B.posRpow p).domain`,
`B.posRpow q u = (B.posInv ^ (p - q)) (B.posRpow p u)`. -/
theorem posRpow_eq_posInv_rpow_posRpow {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B) {m : ℝ}
    (hm_pos : 0 < m) (hm : B.HasLowerBound m) {p q : ℝ} (hqp : q < p)
    (u : (B.posRpow p).domain) :
    B.posRpow q ⟨(u : H), B.posRpow_domain_le hB hm_pos hm hqp.le u.property⟩ =
      (B.posInv ^ (p - q)) (B.posRpow p u) := by
  have hpq : 0 < p - q := sub_pos.mpr hqp
  rcases lt_trichotomy q 0 with hq | rfl | hq
  · rw [B.posRpow_of_neg_apply hq]
    rcases lt_trichotomy p 0 with hp | rfl | hp
    · rw [B.posRpow_of_neg_apply hp u, ← clm_mul_apply,
        ← B.posInv_rpow_add hpq (neg_pos.mpr hp)]
      have hexp : p - q + -p = -q := by ring
      rw [hexp]
    · rw [B.posRpow_zero_apply u, zero_sub]
    · rw [← B.posInv_rpow_posRpow_apply hB hm_pos hm hp u, ← clm_mul_apply,
        ← B.posInv_rpow_add (neg_pos.mpr hq) hp, neg_add_eq_sub]
  · rw [B.posRpow_zero_apply, sub_zero, B.posInv_rpow_posRpow_apply hB hm_pos hm hqp u]
  · have hp : 0 < p := hq.trans hqp
    have hu : (u : H) = (B.posInv ^ q) ((B.posInv ^ (p - q)) (B.posRpow p u)) := by
      calc (u : H) = (B.posInv ^ p) (B.posRpow p u) :=
            (B.posInv_rpow_posRpow_apply hB hm_pos hm hp u).symm
        _ = (B.posInv ^ (q + (p - q))) (B.posRpow p u) := by rw [add_sub_cancel]
        _ = (B.posInv ^ q) ((B.posInv ^ (p - q)) (B.posRpow p u)) := by
            rw [B.posInv_rpow_add hq hpq, clm_mul_apply]
    have hsub : (⟨(u : H), B.posRpow_domain_le hB hm_pos hm hqp.le u.property⟩ :
        (B.posRpow q).domain) =
        ⟨(B.posInv ^ q) ((B.posInv ^ (p - q)) (B.posRpow p u)),
          B.posInv_rpow_mem_posRpow_domain q _⟩ := Subtype.ext hu
    rw [hsub, B.posRpow_posInv_rpow_apply hB hm_pos hm hq]

/-- **Quantitative norm monotonicity:** for all real exponents `q ≤ p` and
`u : (B.posRpow p).domain`, `‖B.posRpow q u‖ ≤ m ^ (q - p) * ‖B.posRpow p u‖`. -/
theorem norm_posRpow_le_of_le {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B) {m : ℝ} (hm_pos : 0 < m)
    (hm : B.HasLowerBound m) {p q : ℝ} (hqp : q ≤ p) (u : (B.posRpow p).domain) :
    ‖B.posRpow q ⟨(u : H), B.posRpow_domain_le hB hm_pos hm hqp u.property⟩‖ ≤
      m ^ (q - p) * ‖B.posRpow p u‖ := by
  rcases eq_or_lt_of_le hqp with rfl | hlt
  · have hsub : (⟨(u : H), B.posRpow_domain_le hB hm_pos hm hqp u.property⟩ :
      (B.posRpow q).domain) = u :=
      Subtype.ext rfl
    rw [hsub, sub_self, Real.rpow_zero, one_mul]
  · rw [B.posRpow_eq_posInv_rpow_posRpow hB hm_pos hm hlt u]
    have hneg : -(p - q) = q - p := neg_sub p q
    calc ‖(B.posInv ^ (p - q)) (B.posRpow p u)‖
        ≤ ‖B.posInv ^ (p - q)‖ * ‖B.posRpow p u‖ := (B.posInv ^ (p - q)).le_opNorm _
      _ ≤ m ^ (-(p - q)) * ‖B.posRpow p u‖ :=
          mul_le_mul_of_nonneg_right (B.norm_posInv_rpow_le hB hm_pos hm (sub_pos.mpr hlt))
            (norm_nonneg _)
      _ = m ^ (q - p) * ‖B.posRpow p u‖ := by rw [hneg]

/-- **Universal shift identity `B.posInv (B.posRpow s u) = B.posRpow (s - 1) u`** valid for every
`s : ℝ` and `u : (B.posRpow s).domain`. -/
theorem posInv_posRpow_apply {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B) {m : ℝ} (hm_pos : 0 < m)
    (hm : B.HasLowerBound m) {s : ℝ} (u : (B.posRpow s).domain) :
    B.posInv (B.posRpow s u) =
      B.posRpow (s - 1) ⟨(u : H), B.posRpow_domain_le hB hm_pos hm (by linarith) u.property⟩ := by
  have hlt : s - 1 < s := by linarith
  have h1 : s - (s - 1) = 1 := by ring
  rw [B.posRpow_eq_posInv_rpow_posRpow hB hm_pos hm hlt u, h1, B.posInv_rpow_one hB hm_pos hm]

/-- **Universal domain-shift membership:** for every `s : ℝ` and `f : (B.posRpow (s - 1)).domain`,
`B.posInv f` lies in `(B.posRpow s).domain`. -/
theorem posInv_mem_posRpow_domain {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B) {m : ℝ}
    (hm_pos : 0 < m) (hm : B.HasLowerBound m) (s : ℝ) (f : (B.posRpow (s - 1)).domain) :
    B.posInv (f : H) ∈ (B.posRpow s).domain := by
  rcases le_or_gt s 0 with hs | hs
  · exact B.mem_posRpow_domain_of_nonpos hs _
  · rcases lt_trichotomy s 1 with hs1 | rfl | hs1
    · have h1s : 0 < 1 - s := sub_pos.mpr hs1
      have hsplit : (1 : ℝ) = s + (1 - s) := (add_sub_cancel s 1).symm
      have hval : B.posInv (f : H) = (B.posInv ^ s) ((B.posInv ^ (1 - s)) (f : H)) := by
        calc B.posInv (f : H) = (B.posInv ^ (1 : ℝ)) (f : H) := by
              rw [B.posInv_rpow_one hB hm_pos hm]
          _ = (B.posInv ^ (s + (1 - s))) (f : H) := by rw [← hsplit]
          _ = (B.posInv ^ s) ((B.posInv ^ (1 - s)) (f : H)) := by
              rw [B.posInv_rpow_add hs h1s, clm_mul_apply]
      rw [hval]
      exact B.posInv_rpow_mem_posRpow_domain s _
    · rw [B.posRpow_one_domain hB hm_pos hm]
      exact B.posInv_mem_domain hB hm_pos hm (f : H)
    · have hs_sub : 0 < s - 1 := sub_pos.mpr hs1
      have hsplit : 1 + (s - 1) = s := by ring
      have hval : B.posInv (f : H) = (B.posInv ^ s) (B.posRpow (s - 1) f) := by
        calc B.posInv (f : H)
            = (B.posInv ^ (1 : ℝ)) ((B.posInv ^ (s - 1)) (B.posRpow (s - 1) f)) := by
                rw [B.posInv_rpow_one hB hm_pos hm,
                  B.posInv_rpow_posRpow_apply hB hm_pos hm hs_sub f]
          _ = (B.posInv ^ (1 + (s - 1))) (B.posRpow (s - 1) f) := by
                rw [B.posInv_rpow_add zero_lt_one hs_sub, clm_mul_apply]
          _ = (B.posInv ^ s) (B.posRpow (s - 1) f) := by rw [hsplit]
      rw [hval]
      exact B.posInv_rpow_mem_posRpow_domain s _

/-- **Universal right-shift identity:** for every `s : ℝ` and `f : (B.posRpow (s - 1)).domain`,
`B.posRpow s (B.posInv f) = B.posRpow (s - 1) f`. -/
theorem posRpow_posInv_eq_sub_one {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B) {m : ℝ}
    (hm_pos : 0 < m) (hm : B.HasLowerBound m) (s : ℝ) (f : (B.posRpow (s - 1)).domain) :
    B.posRpow s ⟨B.posInv (f : H), B.posInv_mem_posRpow_domain hB hm_pos hm s f⟩ =
      B.posRpow (s - 1) f := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hs1 : s - 1 < 0 := by linarith
    rw [B.posRpow_of_neg_apply hs, B.posRpow_of_neg_apply hs1 f]
    have hmul : (B.posInv ^ (-s)) (B.posInv (f : H)) = (B.posInv ^ (-(s - 1))) (f : H) := by
      calc (B.posInv ^ (-s)) (B.posInv (f : H))
          = (B.posInv ^ (-s)) ((B.posInv ^ (1 : ℝ)) (f : H)) := by
              rw [B.posInv_rpow_one hB hm_pos hm]
        _ = (B.posInv ^ (-s + 1)) (f : H) := by
              rw [← clm_mul_apply, ← B.posInv_rpow_add (neg_pos.mpr hs) zero_lt_one]
        _ = (B.posInv ^ (-(s - 1))) (f : H) := by
              have hexp : -s + 1 = -(s - 1) := by ring
              rw [hexp]
    exact hmul
  · have hm1 : (0 : ℝ) - 1 < 0 := by norm_num
    rw [B.posRpow_zero_apply, B.posRpow_of_neg_apply hm1 f]
    have h1 : -((0 : ℝ) - 1) = 1 := by ring
    change B.posInv (f : H) = (B.posInv ^ (-((0 : ℝ) - 1))) (f : H)
    rw [h1, B.posInv_rpow_one hB hm_pos hm]
  · rcases lt_trichotomy s 1 with hs1 | rfl | hs1
    · have hs_sub : s - 1 < 0 := sub_neg.mpr hs1
      have h1s : 0 < 1 - s := sub_pos.mpr hs1
      have hsplit : (1 : ℝ) = s + (1 - s) := (add_sub_cancel s 1).symm
      have hval : B.posInv (f : H) = (B.posInv ^ s) ((B.posInv ^ (1 - s)) (f : H)) := by
        calc B.posInv (f : H) = (B.posInv ^ (1 : ℝ)) (f : H) := by
              rw [B.posInv_rpow_one hB hm_pos hm]
          _ = (B.posInv ^ (s + (1 - s))) (f : H) := by rw [← hsplit]
          _ = (B.posInv ^ s) ((B.posInv ^ (1 - s)) (f : H)) := by
              rw [B.posInv_rpow_add hs h1s, clm_mul_apply]
      have hsub : (⟨B.posInv (f : H), B.posInv_mem_posRpow_domain hB hm_pos hm s f⟩ :
          (B.posRpow s).domain) =
          ⟨(B.posInv ^ s) ((B.posInv ^ (1 - s)) (f : H)),
            B.posInv_rpow_mem_posRpow_domain s _⟩ := Subtype.ext hval
      rw [hsub, B.posRpow_posInv_rpow_apply hB hm_pos hm hs, B.posRpow_of_neg_apply hs_sub f,
        neg_sub]
    · have h0 : (1 : ℝ) - 1 = 0 := sub_self 1
      have heq1 := B.posRpow_one_eq_self hB hm_pos hm
      rw [pmap_congr_fun heq1 _ (B.posInv_mem_domain hB hm_pos hm (f : H)),
        B.apply_posInv hB hm_pos hm (f : H)]
      have heq0 : B.posRpow ((1 : ℝ) - 1) = B.posRpow 0 := by rw [h0]
      have hf0 : B.posRpow ((1 : ℝ) - 1) f = (f : H) := by
        rw [pmap_congr_fun heq0 f.property (pmap_mem_of_eq heq0 f.property), B.posRpow_zero_apply]
      exact hf0.symm
    · have hs_sub : 0 < s - 1 := sub_pos.mpr hs1
      have hsplit : 1 + (s - 1) = s := by ring
      have hval : B.posInv (f : H) = (B.posInv ^ s) (B.posRpow (s - 1) f) := by
        calc B.posInv (f : H)
            = (B.posInv ^ (1 : ℝ)) ((B.posInv ^ (s - 1)) (B.posRpow (s - 1) f)) := by
                rw [B.posInv_rpow_one hB hm_pos hm,
                  B.posInv_rpow_posRpow_apply hB hm_pos hm hs_sub f]
          _ = (B.posInv ^ (1 + (s - 1))) (B.posRpow (s - 1) f) := by
                rw [B.posInv_rpow_add zero_lt_one hs_sub, clm_mul_apply]
          _ = (B.posInv ^ s) (B.posRpow (s - 1) f) := by rw [hsplit]
      have hsub : (⟨B.posInv (f : H), B.posInv_mem_posRpow_domain hB hm_pos hm s f⟩ :
          (B.posRpow s).domain) =
          ⟨(B.posInv ^ s) (B.posRpow (s - 1) f),
            B.posInv_rpow_mem_posRpow_domain s _⟩ := Subtype.ext hval
      rw [hsub, B.posRpow_posInv_rpow_apply hB hm_pos hm hs]

private lemma commute_rpow_cfc (T : H →L[ℝ] H) (s : ℝ) (g : ℝ → ℝ) :
    Commute (T ^ s) (cfc g T) := by
  by_cases hT : 0 ≤ T
  · rw [CFC.rpow_eq_cfc_real hT]
    exact cfc_commute_cfc (fun r : ℝ ↦ r ^ s) g T
  · have h0 : T ^ s = 0 := by
      rw [CFC.rpow_def, cfc_apply_of_not_predicate T hT]
    rw [h0]
    exact Commute.zero_left _

/-- **Intertwining domain invariance:** for any function `g : ℝ → ℝ` and exponent `s : ℝ`,
`cfc g B.posInv` maps `(B.posRpow s).domain` into itself. -/
theorem cfc_posInv_mem_posRpow_domain (B : H →ₗ.[ℝ] H) (g : ℝ → ℝ) {s : ℝ}
    (u : (B.posRpow s).domain) : cfc g B.posInv (u : H) ∈ (B.posRpow s).domain := by
  rcases le_or_gt s 0 with hs | hs
  · exact B.mem_posRpow_domain_of_nonpos hs _
  · by_cases hinj : Function.Injective (B.posInv ^ s)
    · have heq := B.posRpow_of_pos_of_injective hs hinj
      have hmem : (u : H) ∈ LinearMap.range (B.posInv ^ s).toLinearMap :=
          pmap_mem_of_eq heq u.property
      obtain ⟨y, hy⟩ := hmem
      have hy' : (B.posInv ^ s) y = (u : H) := hy
      have hcomm : cfc g B.posInv ((B.posInv ^ s) y) = (B.posInv ^ s) (cfc g B.posInv y) := by
        simpa [clm_mul_apply] using
          congrArg (fun L : H →L[ℝ] H ↦ L y) (commute_rpow_cfc B.posInv s g).symm
      rw [← hy', hcomm]
      exact B.posInv_rpow_mem_posRpow_domain s _
    · exact pmap_mem_of_eq (B.posRpow_of_pos_of_not_injective hs hinj).symm trivial

/-- **Commuting bounded `cfc` intertwining:** `B.posRpow s` commutes with `cfc g B.posInv` on
`(B.posRpow s).domain` for every `g : ℝ → ℝ` and `s : ℝ`. -/
@[simp]
theorem posRpow_cfc_posInv_apply (B : H →ₗ.[ℝ] H) (g : ℝ → ℝ) {s : ℝ}
    (u : (B.posRpow s).domain) :
    B.posRpow s ⟨cfc g B.posInv (u : H), B.cfc_posInv_mem_posRpow_domain g u⟩ =
      cfc g B.posInv (B.posRpow s u) := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · rw [B.posRpow_of_neg_apply hs, B.posRpow_of_neg_apply hs u]
    simpa [clm_mul_apply] using
      congrArg (fun L : H →L[ℝ] H ↦ L (u : H)) (commute_rpow_cfc B.posInv (-s) g)
  · rw [B.posRpow_zero_apply, B.posRpow_zero_apply u]
  · by_cases hinj : Function.Injective (B.posInv ^ s)
    · have heq := B.posRpow_of_pos_of_injective hs hinj
      have hmem : (u : H) ∈ LinearMap.range (B.posInv ^ s).toLinearMap :=
          pmap_mem_of_eq heq u.property
      set y : H := B.posRpow s u
      have huy : (u : H) = (B.posInv ^ s) y := by
        have hy : y = (LinearEquiv.ofInjective (B.posInv ^ s).toLinearMap hinj).symm
            ⟨(u : H), hmem⟩ := pmap_congr_fun heq u.property hmem
        rw [hy]
        exact (ofInjective_symm_spec hinj ⟨(u : H), hmem⟩).symm
      have hcomm : cfc g B.posInv (u : H) = (B.posInv ^ s) (cfc g B.posInv y) := by
        rw [huy]
        simpa [clm_mul_apply] using
          congrArg (fun L : H →L[ℝ] H ↦ L y) (commute_rpow_cfc B.posInv s g).symm
      have hmem_c : cfc g B.posInv (u : H) ∈ LinearMap.range (B.posInv ^ s).toLinearMap :=
        hcomm ▸ ⟨cfc g B.posInv y, rfl⟩
      rw [pmap_congr_fun heq (B.cfc_posInv_mem_posRpow_domain g u) hmem_c]
      have hsub : (⟨cfc g B.posInv (u : H), hmem_c⟩ :
          LinearMap.range (B.posInv ^ s).toLinearMap) =
          ⟨(B.posInv ^ s) (cfc g B.posInv y), ⟨cfc g B.posInv y, rfl⟩⟩ := Subtype.ext hcomm
      rw [hsub]
      exact symm_ofInjective_apply hinj (cfc g B.posInv y) ⟨cfc g B.posInv y, rfl⟩
    · have heq := B.posRpow_of_pos_of_not_injective hs hinj
      have h1 : B.posRpow s ⟨cfc g B.posInv (u : H), B.cfc_posInv_mem_posRpow_domain g u⟩ = 0 :=
        pmap_congr_fun heq _ trivial
      have h2 : B.posRpow s u = 0 := pmap_congr_fun heq u.property trivial
      rw [h1, h2, ContinuousLinearMap.map_zero]

/-! ### Half-power energy, Kato core property, relative domination, and Closed-Graph bound -/

/-- The operator domain `B.domain` is contained in the form domain `(B.posRpow (1 / 2)).domain`. -/
theorem domain_le_posRpow_half {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B) {m : ℝ} (hm_pos : 0 < m)
    (hm : B.HasLowerBound m) : B.domain ≤ (B.posRpow (1 / 2)).domain := by
  rw [← B.posRpow_one_domain hB hm_pos hm]
  exact B.posRpow_domain_le hB hm_pos hm (by norm_num)

/-- **Half-power bilinear energy identity:** for `u ∈ (B.posRpow (1 / 2)).domain` and
`v ∈ B.domain`, `⟪B.posRpow (1 / 2) u, B.posRpow (1 / 2) v⟫_ℝ = ⟪u, B v⟫_ℝ`. -/
theorem inner_posRpow_half_eq_inner {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B) {m : ℝ}
    (hm_pos : 0 < m) (hm : B.HasLowerBound m) {u : H} (hu : u ∈ (B.posRpow (1 / 2)).domain)
    (v : B.domain) :
    ⟪B.posRpow (1 / 2) ⟨u, hu⟩,
      B.posRpow (1 / 2) ⟨(v : H), B.domain_le_posRpow_half hB hm_pos hm v.property⟩⟫_ℝ =
      ⟪u, B v⟫_ℝ := by
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hu_eq : u = (B.posInv ^ (1 / 2 : ℝ)) (B.posRpow (1 / 2) ⟨u, hu⟩) :=
    (B.posInv_rpow_posRpow_apply hB hm_pos hm hhalf ⟨u, hu⟩).symm
  have heq1 := B.posRpow_one_eq_self hB hm_pos hm
  have hv_mem : (v : H) ∈ (B.posRpow 1).domain := pmap_mem_of_eq heq1.symm v.property
  have hv_eq1 : B.posRpow 1 ⟨(v : H), hv_mem⟩ = B v := pmap_congr_fun heq1 hv_mem v.property
  have hv_half : B.posRpow (1 / 2) ⟨(v : H), B.domain_le_posRpow_half hB hm_pos hm v.property⟩ =
      (B.posInv ^ (1 / 2 : ℝ)) (B v) := by
    have hlt : (1 / 2 : ℝ) < 1 := by norm_num
    have hdiff : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    have hconn := B.posRpow_eq_posInv_rpow_posRpow hB hm_pos hm hlt ⟨(v : H), hv_mem⟩
    rwa [hdiff, hv_eq1] at hconn
  rw [hv_half, ← clm_selfAdjoint_inner (B.isSelfAdjoint_posInv_rpow (1 / 2)), ← hu_eq]

/-- **Half-power quadratic energy identity:** `‖B.posRpow (1 / 2) v‖ ^ 2 = ⟪v, B v⟫_ℝ` for every
`v ∈ B.domain`. -/
theorem norm_sq_posRpow_half {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B) {m : ℝ} (hm_pos : 0 < m)
    (hm : B.HasLowerBound m) (v : B.domain) :
    ‖B.posRpow (1 / 2) ⟨(v : H), B.domain_le_posRpow_half hB hm_pos hm v.property⟩‖ ^ 2 =
      ⟪(v : H), B v⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq]
  exact B.inner_posRpow_half_eq_inner hB hm_pos hm
      (B.domain_le_posRpow_half hB hm_pos hm v.property) v

/-- **Kato core property for `B.posRpow (1 / 2)`:** `B.domain` is an operator core of
`B.posRpow (1 / 2)`, i.e., every `u ∈ (B.posRpow (1 / 2)).domain` is approximated simultaneously in
`H` and in the `B.posRpow (1 / 2)` seminorm by a sequence in `B.domain`. -/
theorem exists_seq_domain_tendsto_posRpow_half {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B) {m : ℝ}
    (hm_pos : 0 < m) (hm : B.HasLowerBound m) (u : (B.posRpow (1 / 2)).domain) :
    ∃ seq : ℕ → B.domain,
      Tendsto (fun n ↦ (seq n : H)) atTop (𝓝 (u : H)) ∧
        Tendsto (fun n ↦ B.posRpow (1 / 2)
          ⟨(seq n : H), B.domain_le_posRpow_half hB hm_pos hm (seq n).property⟩)
          atTop (𝓝 (B.posRpow (1 / 2) u)) := by
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  set y : H := B.posRpow (1 / 2) u
  have hd : y ∈ _root_.closure (Set.range (B.posInv ^ (1 / 2 : ℝ))) :=
    (B.denseRange_posInv_rpow hB hm_pos hm hhalf) y
  obtain ⟨z, hz_mem, hz_lim⟩ := mem_closure_iff_seq_limit.mp hd
  choose w hw using hz_mem
  let seq : ℕ → B.domain := fun n ↦ ⟨B.posInv (w n), B.posInv_mem_domain hB hm_pos hm (w n)⟩
  have hseq_eq (n : ℕ) : (seq n : H) = (B.posInv ^ (1 / 2 : ℝ)) (z n) := by
    change B.posInv (w n) = (B.posInv ^ (1 / 2 : ℝ)) (z n)
    rw [← hw n, ← clm_mul_apply, ← B.posInv_rpow_add hhalf hhalf, add_halves,
      B.posInv_rpow_one hB hm_pos hm]
  have hseq_half (n : ℕ) :
      B.posRpow (1 / 2) ⟨(seq n : H), B.domain_le_posRpow_half hB hm_pos hm (seq n).property⟩ =
          z n := by
    have hsub : (⟨(seq n : H), B.domain_le_posRpow_half hB hm_pos hm (seq n).property⟩ :
        (B.posRpow (1 / 2)).domain) =
        ⟨(B.posInv ^ (1 / 2 : ℝ)) (z n), B.posInv_rpow_mem_posRpow_domain (1 / 2) (z n)⟩ :=
      Subtype.ext (hseq_eq n)
    rw [hsub, B.posRpow_posInv_rpow_apply hB hm_pos hm hhalf (z n)]
  refine ⟨seq, ?_, ?_⟩
  · have hu : (u : H) = (B.posInv ^ (1 / 2 : ℝ)) y :=
      (B.posInv_rpow_posRpow_apply hB hm_pos hm hhalf u).symm
    rw [hu, funext hseq_eq]
    exact ((B.posInv ^ (1 / 2 : ℝ)).continuous.tendsto y).comp hz_lim
  · rw [funext hseq_half]
    exact hz_lim

private lemma norm_apply_le_abs_mul_posRpow_half_on_domain {B A : H →ₗ.[ℝ] H}
    (hB : IsSelfAdjoint B) {m : ℝ} (hm_pos : 0 < m) (hm : B.HasLowerBound m)
    (hdom : B.domain ≤ A.domain) {b₀ : ℝ}
    (hbound : ∀ u : B.domain, ‖A ⟨(u : H), hdom u.property⟩‖ ^ 2 ≤ b₀ ^ 2 * ⟪(u : H), B u⟫_ℝ)
    (v : B.domain) :
    ‖A ⟨(v : H), hdom v.property⟩‖ ≤
      |b₀| * ‖B.posRpow (1 / 2) ⟨(v : H), B.domain_le_posRpow_half hB hm_pos hm v.property⟩‖ := by
  have hsq := hbound v
  rw [← B.norm_sq_posRpow_half hB hm_pos hm v, ← sq_abs b₀, ← mul_pow] at hsq
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private lemma cauchySeq_apply_of_sq_le_inner {B A : H →ₗ.[ℝ] H}
    (hB : IsSelfAdjoint B) {m : ℝ} (hm_pos : 0 < m) (hm : B.HasLowerBound m)
    (hdom : B.domain ≤ A.domain) {b₀ : ℝ}
    (hbound : ∀ u : B.domain, ‖A ⟨(u : H), hdom u.property⟩‖ ^ 2 ≤ b₀ ^ 2 * ⟪(u : H), B u⟫_ℝ)
    {seq : ℕ → B.domain} {y : H}
    (hseq_half : Tendsto (fun n ↦ B.posRpow (1 / 2)
      ⟨(seq n : H), B.domain_le_posRpow_half hB hm_pos hm (seq n).property⟩) atTop (𝓝 y)) :
    CauchySeq (fun n ↦ A ⟨(seq n : H), hdom (seq n).property⟩) := by
  let g : ℕ → H := fun n ↦
    B.posRpow (1 / 2) ⟨(seq n : H), B.domain_le_posRpow_half hB hm_pos hm (seq n).property⟩
  let a : ℕ → H := fun n ↦ A ⟨(seq n : H), hdom (seq n).property⟩
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hc : CauchySeq g := hseq_half.cauchySeq
  rw [Metric.cauchySeq_iff] at hc
  obtain ⟨N, hN⟩ := hc (ε / (|b₀| + 1)) (div_pos hε (by positivity))
  refine ⟨N, fun j hj k hk ↦ ?_⟩
  have hdiff_a : a j - a k = A ⟨(seq j - seq k : B.domain), hdom (seq j - seq k).property⟩ := by
    change A ⟨(seq j : H), hdom (seq j).property⟩ - A ⟨(seq k : H), hdom (seq k).property⟩ = _
    rw [← A.map_sub]
    rfl
  have hdiff_g : g j - g k = B.posRpow (1 / 2)
      ⟨(seq j - seq k : B.domain),
        B.domain_le_posRpow_half hB hm_pos hm (seq j - seq k).property⟩ := by
    change B.posRpow (1 / 2) ⟨(seq j : H), _⟩ - B.posRpow (1 / 2) ⟨(seq k : H), _⟩ = _
    rw [← (B.posRpow (1 / 2)).map_sub]
    rfl
  rw [dist_eq_norm, hdiff_a]
  calc ‖A ⟨(seq j - seq k : B.domain), hdom (seq j - seq k).property⟩‖
      ≤ |b₀| * ‖B.posRpow (1 / 2) ⟨(seq j - seq k : B.domain),
          B.domain_le_posRpow_half hB hm_pos hm (seq j - seq k).property⟩‖ :=
        norm_apply_le_abs_mul_posRpow_half_on_domain hB hm_pos hm hdom hbound (seq j - seq k)
    _ = |b₀| * dist (g j) (g k) := by rw [← hdiff_g, dist_eq_norm]
    _ ≤ (|b₀| + 1) * dist (g j) (g k) := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
    _ < (|b₀| + 1) * (ε / (|b₀| + 1)) := mul_lt_mul_of_pos_left (hN j hj k hk) (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- **Core domain domination:** if `A` is closed with `B.domain ≤ A.domain` and
`‖A u‖ ^ 2 ≤ b₀ ^ 2 * ⟪u, B u⟫_ℝ` on `B.domain`, then `(B.posRpow (1 / 2)).domain ≤ A.domain`. -/
theorem posRpow_half_domain_le_of_sq_le_inner {B A : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B) {m : ℝ}
    (hm_pos : 0 < m) (hm : B.HasLowerBound m) (hA_closed : A.IsClosed)
    (hdom : B.domain ≤ A.domain) {b₀ : ℝ}
    (hbound : ∀ u : B.domain, ‖A ⟨(u : H), hdom u.property⟩‖ ^ 2 ≤ b₀ ^ 2 * ⟪(u : H), B u⟫_ℝ) :
    (B.posRpow (1 / 2)).domain ≤ A.domain := by
  intro x hx
  obtain ⟨seq, hseq_x, hseq_half⟩ := B.exists_seq_domain_tendsto_posRpow_half hB hm_pos hm ⟨x, hx⟩
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_apply_of_sq_le_inner hB hm_pos hm hdom hbound hseq_half)
  have hmem_graph : (x, z) ∈ (A.graph : Set (H × H)) :=
    hA_closed.mem_of_tendsto (hseq_x.prodMk_nhds hz)
      (Eventually.of_forall fun n ↦ A.mem_graph ⟨(seq n : H), hdom (seq n).property⟩)
  obtain ⟨u, rfl, -⟩ := A.mem_graph_iff.mp hmem_graph
  exact u.property

/-- **Quantitative half-power domination:** under the hypotheses of
`posRpow_half_domain_le_of_sq_le_inner` with `0 ≤ b₀`, every `u : (B.posRpow (1 / 2)).domain`
satisfies `‖A u‖ ≤ b₀ * ‖B.posRpow (1 / 2) u‖`. -/
theorem norm_apply_le_posRpow_half_of_sq_le_inner {B A : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B)
    {m : ℝ} (hm_pos : 0 < m) (hm : B.HasLowerBound m) (hA_closed : A.IsClosed)
    (hdom : B.domain ≤ A.domain) {b₀ : ℝ} (hb₀ : 0 ≤ b₀)
    (hbound : ∀ u : B.domain, ‖A ⟨(u : H), hdom u.property⟩‖ ^ 2 ≤ b₀ ^ 2 * ⟪(u : H), B u⟫_ℝ)
    (u : (B.posRpow (1 / 2)).domain) :
    ‖A ⟨(u : H), B.posRpow_half_domain_le_of_sq_le_inner hB hm_pos hm hA_closed hdom hbound
        u.property⟩‖ ≤
      b₀ * ‖B.posRpow (1 / 2) u‖ := by
  have hdom' := B.posRpow_half_domain_le_of_sq_le_inner hB hm_pos hm hA_closed hdom hbound
  obtain ⟨seq, hseq_x, hseq_half⟩ := B.exists_seq_domain_tendsto_posRpow_half hB hm_pos hm u
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_apply_of_sq_le_inner hB hm_pos hm hdom hbound hseq_half)
  have hmem_graph : ((u : H), z) ∈ (A.graph : Set (H × H)) :=
    hA_closed.mem_of_tendsto (hseq_x.prodMk_nhds hz)
      (Eventually.of_forall fun n ↦ A.mem_graph ⟨(seq n : H), hdom (seq n).property⟩)
  obtain ⟨w, hw_x, hw_z⟩ := A.mem_graph_iff.mp hmem_graph
  have hwu : w = ⟨(u : H), hdom' u.property⟩ := Subtype.ext hw_x
  rw [← hwu, hw_z]
  refine le_of_tendsto_of_tendsto (continuous_norm.tendsto z |>.comp hz)
    ((continuous_const.mul continuous_norm).tendsto _ |>.comp hseq_half)
    (Eventually.of_forall fun n ↦ ?_)
  have hstep := norm_apply_le_abs_mul_posRpow_half_on_domain hB hm_pos hm hdom hbound (seq n)
  rwa [abs_of_nonneg hb₀] at hstep

/-- **Bounded factorization of a half-power dominated closed operator:** under the hypotheses of
`norm_apply_le_posRpow_half_of_sq_le_inner`, there exists `L : H →L[ℝ] H` with `‖L‖ ≤ b₀` such that
`L (B.posRpow (1 / 2) u) = A u` for all `u ∈ (B.posRpow (1 / 2)).domain`. -/
theorem exists_clm_comp_posRpow_half_eq_of_sq_le_inner {B A : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B)
    {m : ℝ} (hm_pos : 0 < m) (hm : B.HasLowerBound m) (hA_closed : A.IsClosed)
    (hdom : B.domain ≤ A.domain) {b₀ : ℝ} (hb₀ : 0 ≤ b₀)
    (hbound : ∀ u : B.domain, ‖A ⟨(u : H), hdom u.property⟩‖ ^ 2 ≤ b₀ ^ 2 * ⟪(u : H), B u⟫_ℝ) :
    ∃ L : H →L[ℝ] H, ‖L‖ ≤ b₀ ∧ ∀ u : (B.posRpow (1 / 2)).domain,
      L (B.posRpow (1 / 2) u) =
        A ⟨(u : H),
          B.posRpow_half_domain_le_of_sq_le_inner hB hm_pos hm hA_closed hdom hbound
            u.property⟩ := by
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hdom' := B.posRpow_half_domain_le_of_sq_le_inner hB hm_pos hm hA_closed hdom hbound
  let emb : H →ₗ[ℝ] A.domain :=
    { toFun := fun x ↦ ⟨(B.posInv ^ (1 / 2 : ℝ)) x,
        hdom' (B.posInv_rpow_mem_posRpow_domain (1 / 2) x)⟩
      map_add' := fun x y ↦ Subtype.ext (_root_.map_add (B.posInv ^ (1 / 2 : ℝ)) x y)
      map_smul' := fun c x ↦ Subtype.ext (_root_.map_smul (B.posInv ^ (1 / 2 : ℝ)) c x) }
  let L₀ : H →ₗ[ℝ] H := A.toFun.comp emb
  have hL₀_bound (x : H) : ‖L₀ x‖ ≤ b₀ * ‖x‖ := by
    let u : (B.posRpow (1 / 2)).domain :=
      ⟨(B.posInv ^ (1 / 2 : ℝ)) x, B.posInv_rpow_mem_posRpow_domain (1 / 2) x⟩
    have hstep := B.norm_apply_le_posRpow_half_of_sq_le_inner hB hm_pos hm hA_closed hdom hb₀
      hbound u
    rwa [B.posRpow_posInv_rpow_apply hB hm_pos hm hhalf x] at hstep
  refine ⟨L₀.mkContinuous b₀ hL₀_bound, LinearMap.mkContinuous_norm_le L₀ hb₀ hL₀_bound, fun u ↦ ?_⟩
  rw [LinearMap.mkContinuous_apply]
  change A ⟨(B.posInv ^ (1 / 2 : ℝ)) (B.posRpow (1 / 2) u), _⟩ = A ⟨(u : H), hdom' u.property⟩
  congr 1
  exact Subtype.ext (B.posInv_rpow_posRpow_apply hB hm_pos hm hhalf u)

/-- **Closed-Graph reverse bound (domain inclusion form):** if `A` is self-adjoint with lower bound
`mA > 0` and `A.domain ≤ (B.posRpow (1 / 2)).domain`, then `x ↦ B.posRpow (1 / 2) (A.posInv x)` is
a continuous linear operator `T : H →L[ℝ] H` satisfying `T (A u) = B.posRpow (1 / 2) u` on
`A.domain`. -/
theorem exists_clm_posRpow_half_of_domain_le (B : H →ₗ.[ℝ] H) {A : H →ₗ.[ℝ] H}
    (hA : IsSelfAdjoint A) {mA : ℝ} (hmA_pos : 0 < mA) (hmA : A.HasLowerBound mA)
    (hdom : A.domain ≤ (B.posRpow (1 / 2)).domain) :
    ∃ T : H →L[ℝ] H,
      (∀ u : A.domain, T (A u) = B.posRpow (1 / 2) ⟨(u : H), hdom u.property⟩) ∧
        ∀ x : H, T x =
          B.posRpow (1 / 2) ⟨A.posInv x, hdom (A.posInv_mem_domain hA hmA_pos hmA x)⟩ := by
  let emb : H →ₗ[ℝ] (B.posRpow (1 / 2)).domain :=
    { toFun := fun x ↦ ⟨A.posInv x, hdom (A.posInv_mem_domain hA hmA_pos hmA x)⟩
      map_add' := fun x y ↦ Subtype.ext (_root_.map_add A.posInv x y)
      map_smul' := fun c x ↦ Subtype.ext (_root_.map_smul A.posInv c x) }
  let g : H →ₗ[ℝ] H := (B.posRpow (1 / 2)).toFun.comp emb
  have hg_closed : _root_.IsClosed (g.graph : Set (H × H)) := by
    have hpre : (g.graph : Set (H × H)) =
        (fun p : H × H ↦ (A.posInv p.1, p.2)) ⁻¹' ((B.posRpow (1 / 2)).graph : Set (H × H)) := by
      ext ⟨x, y⟩
      simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, Set.mem_preimage, mem_graph_iff]
      constructor
      · rintro rfl
        exact ⟨emb x, rfl, rfl⟩
      · rintro ⟨w, hwx, rfl⟩
        have hw : w = emb x := Subtype.ext hwx
        rw [hw]
        rfl
    rw [hpre]
    exact (B.isClosed_posRpow (1 / 2)).preimage
      ((A.posInv.continuous.comp continuous_fst).prodMk continuous_snd)
  let T : H →L[ℝ] H := ContinuousLinearMap.ofIsClosedGraph hg_closed
  refine ⟨T, fun u ↦ ?_, fun x ↦ rfl⟩
  change B.posRpow (1 / 2) ⟨A.posInv (A u), _⟩ = B.posRpow (1 / 2) ⟨(u : H), hdom u.property⟩
  congr 1
  exact Subtype.ext (A.posInv_apply hA hmA_pos hmA u)

/-- **Closed-Graph reverse bound (domain equality form):** if `A` is self-adjoint with lower bound
`mA > 0` and `A.domain = (B.posRpow (1 / 2)).domain`, then there exists `T : H →L[ℝ] H` satisfying
`T (A u) = B.posRpow (1 / 2) u` on `A.domain` and `T x = B.posRpow (1 / 2) (A.posInv x)` on `H`. -/
theorem exists_clm_posRpow_half_of_domain_eq (B : H →ₗ.[ℝ] H) {A : H →ₗ.[ℝ] H}
    (hA : IsSelfAdjoint A) {mA : ℝ} (hmA_pos : 0 < mA) (hmA : A.HasLowerBound mA)
    (hdom : A.domain = (B.posRpow (1 / 2)).domain) :
    ∃ T : H →L[ℝ] H,
      (∀ u : A.domain, T (A u) = B.posRpow (1 / 2) ⟨(u : H), hdom ▸ u.property⟩) ∧
        ∀ x : H, T x =
          B.posRpow (1 / 2) ⟨A.posInv x, hdom ▸ A.posInv_mem_domain hA hmA_pos hmA x⟩ :=
  B.exists_clm_posRpow_half_of_domain_le hA hmA_pos hmA hdom.le

end PosInv

/-! ### Concrete infinite-dimensional unbounded witness on `lp (fun _ : ℕ ↦ ℝ) 2` -/

section ConcreteWitness

/-- Domain of the unbounded positive diagonal operator `(x n) ↦ (n + 1) ^ 2 * x n` on the real
sequence space `lp (fun _ : ℕ ↦ ℝ) 2`. -/
def natSqShiftDiagDomain : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2) where
  carrier := {x | Memℓp (fun n : ℕ ↦ ((n + 1 : ℝ) ^ 2) * x n) 2}
  zero_mem' := by
    rw [Set.mem_ofPred_eq,
      show (fun n : ℕ ↦ ((n + 1 : ℝ) ^ 2) * (0 : lp (fun _ : ℕ ↦ ℝ) 2) n) = 0 by ext n; simp]
    exact zero_mem_ℓp'
  add_mem' {x y} hx hy := by
    rw [Set.mem_ofPred_eq, show (fun n : ℕ ↦ ((n + 1 : ℝ) ^ 2) * (x + y) n) =
      (fun n : ℕ ↦ ((n + 1 : ℝ) ^ 2) * x n) + (fun n : ℕ ↦ ((n + 1 : ℝ) ^ 2) * y n) by
      ext n; simp [mul_add]]
    exact hx.add hy
  smul_mem' c {x} hx := by
    rw [Set.mem_ofPred_eq, show (fun n : ℕ ↦ ((n + 1 : ℝ) ^ 2) * (c • x) n) =
      c • (fun n : ℕ ↦ ((n + 1 : ℝ) ^ 2) * x n) by ext n; simp [mul_left_comm]]
    exact hx.const_smul c

/-- Definitional carrier characterization of `natSqShiftDiagDomain`. -/
theorem natSqShiftDiagDomain_def :
    (natSqShiftDiagDomain : Set (lp (fun _ : ℕ ↦ ℝ) 2)) =
      {x | Memℓp (fun n : ℕ ↦ ((n + 1 : ℝ) ^ 2) * x n) 2} := (rfl)

@[simp]
theorem mem_natSqShiftDiagDomain_iff (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    x ∈ natSqShiftDiagDomain ↔ Memℓp (fun n : ℕ ↦ ((n + 1 : ℝ) ^ 2) * x n) 2 := (Iff.rfl)

/-- Unbounded coercive self-adjoint diagonal operator `(B x)_n = (n + 1) ^ 2 * x_n` on
`lp (fun _ : ℕ ↦ ℝ) 2`. -/
def natSqShiftDiag : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ.[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 where
  domain := natSqShiftDiagDomain
  toFun :=
    { toFun := fun x ↦
        ⟨fun n : ℕ ↦ ((n + 1 : ℝ) ^ 2) * (x : lp (fun _ : ℕ ↦ ℝ) 2) n,
          (mem_natSqShiftDiagDomain_iff x.val).mp x.property⟩
      map_add' := fun x y ↦ by ext n; exact mul_add _ _ _
      map_smul' := fun c x ↦ by ext n; exact mul_left_comm _ _ _ }

/-- Definitional unfolding of `natSqShiftDiag`. -/
theorem natSqShiftDiag_def :
    natSqShiftDiag =
      { domain := natSqShiftDiagDomain
        toFun :=
          { toFun := fun x ↦
              ⟨fun n : ℕ ↦ ((n + 1 : ℝ) ^ 2) * (x : lp (fun _ : ℕ ↦ ℝ) 2) n,
                (mem_natSqShiftDiagDomain_iff x.val).mp x.property⟩
            map_add' := fun x y ↦ by ext n; exact mul_add _ _ _
            map_smul' := fun c x ↦ by ext n; exact mul_left_comm _ _ _ } } := (rfl)

@[simp]
theorem natSqShiftDiag_domain : natSqShiftDiag.domain = natSqShiftDiagDomain := (rfl)

@[simp]
theorem natSqShiftDiag_apply (x : natSqShiftDiag.domain) (n : ℕ) :
    natSqShiftDiag x n = ((n + 1 : ℝ) ^ 2) * (x : lp (fun _ : ℕ ↦ ℝ) 2) n := (rfl)

/-- `natSqShiftDiag` is coercive with lower bound `m = 1`. -/
theorem hasLowerBound_natSqShiftDiag : natSqShiftDiag.HasLowerBound 1 := by
  rw [hasLowerBound_real_iff]
  intro x
  have hnorm : 1 * ‖(x : lp (fun _ : ℕ ↦ ℝ) 2)‖ ^ 2 =
      ∑' n : ℕ, ⟪(x : lp (fun _ : ℕ ↦ ℝ) 2) n, (x : lp (fun _ : ℕ ↦ ℝ) 2) n⟫_ℝ := by
    rw [one_mul, ← real_inner_self_eq_norm_sq, lp.inner_eq_tsum]
  rw [hnorm, lp.inner_eq_tsum]
  refine (lp.summable_inner (x : lp (fun _ : ℕ ↦ ℝ) 2)
    (x : lp (fun _ : ℕ ↦ ℝ) 2)).tsum_le_tsum (fun n ↦ ?_)
    (lp.summable_inner (x : lp (fun _ : ℕ ↦ ℝ) 2) (natSqShiftDiag x))
  simp only [natSqShiftDiag_apply, RCLike.inner_apply, conj_trivial]
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have h1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
  have hnn : 0 ≤ (x : lp (fun _ : ℕ ↦ ℝ) 2) n * (x : lp (fun _ : ℕ ↦ ℝ) 2) n :=
    mul_self_nonneg _
  nlinarith

/-- `natSqShiftDiag` is self-adjoint on `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem isSelfAdjoint_natSqShiftDiag : IsSelfAdjoint natSqShiftDiag := by
  have hsym : natSqShiftDiag.IsFormalAdjoint natSqShiftDiag := fun x y ↦ by
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    congr 1
    ext n
    simp only [natSqShiftDiag_apply, RCLike.inner_apply, conj_trivial]
    ring
  refine isSelfAdjoint_of_surjective_sub_smul hsym (μ := 0) fun y ↦ ?_
  have h2pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hy2 := (memℓp_gen_iff h2pos).mp y.memℓp
  have hmem_x : Memℓp (fun n : ℕ ↦ ((n + 1 : ℝ) ^ 2)⁻¹ * y n) 2 :=
    (memℓp_gen_iff h2pos).mpr <| hy2.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ by
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, norm_inv]
      have hle1 : ‖(n + 1 : ℝ) ^ 2‖⁻¹ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact inv_le_one_of_one_le₀ (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
      exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) hle1) 2
  let x : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨fun n ↦ ((n + 1 : ℝ) ^ 2)⁻¹ * y n, hmem_x⟩
  have hx_dom : x ∈ natSqShiftDiag.domain := by
    rw [natSqShiftDiag_domain, mem_natSqShiftDiagDomain_iff]
    have heq : (fun n : ℕ ↦ ((n + 1 : ℝ) ^ 2) * x n) = fun n : ℕ ↦ y n := by
      ext n
      change ((n + 1 : ℝ) ^ 2) * (((n + 1 : ℝ) ^ 2)⁻¹ * y n) = y n
      rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    rw [heq]
    exact y.memℓp
  refine ⟨⟨x, hx_dom⟩, ?_⟩
  ext n
  change ((n + 1 : ℝ) ^ 2) * (((n + 1 : ℝ) ^ 2)⁻¹ * y n) - 0 * x n = y n
  rw [zero_mul, sub_zero, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

/-- `natSqShiftDiag` is genuinely unbounded: its domain is a proper submodule of
`lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem natSqShiftDiag_domain_ne_top : natSqShiftDiag.domain ≠ ⊤ := by
  intro htop
  have h2pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hmem : Memℓp (fun n : ℕ ↦ ((n + 1 : ℝ))⁻¹) 2 := (memℓp_gen_iff h2pos).mpr <|
    ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).congr fun n ↦ by
      push_cast
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹), one_div, inv_pow]
  let v : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨fun n ↦ ((n + 1 : ℝ))⁻¹, hmem⟩
  have hv_dom : v ∈ natSqShiftDiag.domain := htop ▸ trivial
  rw [natSqShiftDiag_domain, mem_natSqShiftDiagDomain_iff, memℓp_gen_iff h2pos] at hv_dom
  have hlim := hv_dom.tendsto_atTop_zero
  have hge1 : ∀ n : ℕ, (1 : ℝ) ≤ ‖((n + 1 : ℝ) ^ 2) * v n‖ ^ (2 : ℝ≥0∞).toReal := fun n ↦ by
    have hval : ((n + 1 : ℝ) ^ 2) * v n = (n + 1 : ℝ) := by
      change ((n + 1 : ℝ) ^ 2) * ((n + 1 : ℝ))⁻¹ = (n + 1 : ℝ)
      rw [sq, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
    rw [hval, ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hle0 : (1 : ℝ) ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall hge1)
  linarith

/-- Every standard basis vector `lp.single 2 n 1` belongs to `natSqShiftDiag.domain`. -/
theorem single_mem_natSqShiftDiag_domain (n : ℕ) :
    lp.single (E := fun _ : ℕ ↦ ℝ) 2 n 1 ∈ natSqShiftDiag.domain := by
  rw [natSqShiftDiag_domain, mem_natSqShiftDiagDomain_iff,
    memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  exact summable_of_ne_finset_zero (s := {n}) fun k hk ↦ by
    simp [lp.single_apply, show k ≠ n by simpa using hk]

/-- Eigenvalue action of `natSqShiftDiag` on standard basis vectors. -/
theorem natSqShiftDiag_single (n : ℕ) :
    natSqShiftDiag ⟨lp.single (E := fun _ : ℕ ↦ ℝ) 2 n 1, single_mem_natSqShiftDiag_domain n⟩ =
      ((n + 1 : ℝ) ^ 2) • lp.single (E := fun _ : ℕ ↦ ℝ) 2 n 1 := by
  ext k
  by_cases hkn : k = n <;> simp [lp.single_apply, hkn]

/-- Every standard basis vector `lp.single 2 n 1` belongs to
`(natSqShiftDiag.posRpow (1 / 2)).domain`. -/
theorem single_mem_natSqShiftDiag_posRpow_half_domain (n : ℕ) :
    lp.single (E := fun _ : ℕ ↦ ℝ) 2 n 1 ∈ (natSqShiftDiag.posRpow (1 / 2)).domain :=
  natSqShiftDiag.domain_le_posRpow_half isSelfAdjoint_natSqShiftDiag zero_lt_one
    hasLowerBound_natSqShiftDiag (single_mem_natSqShiftDiag_domain n)

private lemma posInv_natSqShiftDiag_rpow_half_eq :
    natSqShiftDiag.posInv ^ (1 / 2 : ℝ) =
      (lp.ofAntitone ℝ TauCeti.antitone_one_div_add_one).diagonalCLM := by
  let S : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
    (lp.ofAntitone ℝ TauCeti.antitone_one_div_add_one).diagonalCLM
  have hS_apply (x : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) : S x n = (n + 1 : ℝ)⁻¹ * x n := by
    simp [S, lp.diagonalCLM_apply, lp.ofAntitone_apply]
  have hS_nn : 0 ≤ S :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (lp.isPositive_diagonalCLM_ofAntitone TauCeti.antitone_one_div_add_one)
  have hsq : S * S = natSqShiftDiag.posInv := by
    ext x n
    let z := (S * S) x
    have hz_dom : z ∈ natSqShiftDiag.domain := by
      rw [natSqShiftDiag_domain, mem_natSqShiftDiagDomain_iff]
      have heq : (fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * z k) = fun k : ℕ ↦ x k := by
        ext k
        change ((k + 1 : ℝ) ^ 2) * (S (S x) k) = x k
        rw [hS_apply, hS_apply]
        have hne : (k + 1 : ℝ) ≠ 0 := by positivity
        field_simp [hne]
      rw [heq]
      exact x.memℓp
    have hBz : natSqShiftDiag ⟨z, hz_dom⟩ = x := by
      ext k
      change ((k + 1 : ℝ) ^ 2) * (S (S x) k) = x k
      rw [hS_apply, hS_apply]
      have hne : (k + 1 : ℝ) ≠ 0 := by positivity
      field_simp [hne]
    have hposInv : natSqShiftDiag.posInv x = z := by
      rw [← hBz]
      exact natSqShiftDiag.posInv_apply isSelfAdjoint_natSqShiftDiag zero_lt_one
        hasLowerBound_natSqShiftDiag ⟨z, hz_dom⟩
    exact congrArg (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ v n) hposInv.symm
  rw [← CFC.sqrt_eq_rpow]
  exact CFC.sqrt_unique hsq hS_nn

/-- Explicit evaluation of `natSqShiftDiag.posRpow (1 / 2)` on the orthonormal basis vectors
`lp.single 2 n 1`: `natSqShiftDiag.posRpow (1 / 2) (e_n) = (n + 1) • e_n`. -/
theorem posRpow_half_natSqShiftDiag_single (n : ℕ) :
    natSqShiftDiag.posRpow (1 / 2)
      ⟨lp.single (E := fun _ : ℕ ↦ ℝ) 2 n 1,
        single_mem_natSqShiftDiag_posRpow_half_domain n⟩ =
      (n + 1 : ℝ) • lp.single (E := fun _ : ℕ ↦ ℝ) 2 n 1 := by
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  let e : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single (E := fun _ : ℕ ↦ ℝ) 2 n 1
  have hinv : (natSqShiftDiag.posInv ^ (1 / 2 : ℝ)) ((n + 1 : ℝ) • e) = e := by
    rw [posInv_natSqShiftDiag_rpow_half_eq]
    ext k
    rw [lp.diagonalCLM_apply, lp.ofAntitone_apply]
    by_cases hkn : k = n
    · subst hkn
      simp only [RCLike.ofReal_real_eq_id, id_eq, one_div, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul, e, lp.single_apply_self, mul_one]
      exact inv_mul_cancel₀ (by positivity)
    · simp [e, lp.single_apply, hkn]
  have hsub : (⟨e, single_mem_natSqShiftDiag_posRpow_half_domain n⟩ :
      (natSqShiftDiag.posRpow (1 / 2)).domain) =
      ⟨(natSqShiftDiag.posInv ^ (1 / 2 : ℝ)) ((n + 1 : ℝ) • e),
        natSqShiftDiag.posInv_rpow_mem_posRpow_domain (1 / 2) ((n + 1 : ℝ) • e)⟩ :=
    Subtype.ext hinv.symm
  rw [hsub]
  exact natSqShiftDiag.posRpow_posInv_rpow_apply isSelfAdjoint_natSqShiftDiag zero_lt_one
    hasLowerBound_natSqShiftDiag hhalf ((n + 1 : ℝ) • e)

end ConcreteWitness

end LinearPMap

end
