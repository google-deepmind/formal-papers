module

public import PaperLib.InformationTheory.Coding.HyperbolicSubspaceCounting
public import PaperLib.InformationTheory.Coding.SpherePacking
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Fintype.Card
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Gilbert–Varshamov Bounds for Self-Dual Codes over Finite Fields

This module proves the Chernoff–entropy upper bound for the combinatorial Hamming ball volume and
the Pless–Pierce (1973) finite-length and asymptotic Gilbert–Varshamov existence theorems for
Euclidean self-dual linear codes over arbitrary finite fields (both odd characteristic and
characteristic `2`), strictly under standard Lean axioms.

## Main declarations
* `InformationTheory.hammingBallVolume_le_exp_mul_qaryEntropy`: Chernoff upper bound
  `V_q(n, r) ≤ exp (n * h_q(δ))` for `r ≤ δ * n` and `0 < δ ≤ 1 - 1 / q`.
* `InformationTheory.exists_pos_qaryEntropy_div_log_lt_half`: existence of a positive relative
  distance `δ < 1 - 1 / q` with `h_q(δ) / log q < 1 / 2`.
* `InformationTheory.exists_isSelfDual_le_hammingMinDist_of_two_ne_zero` and
  `InformationTheory.exists_isSelfDual_le_hammingMinDist_of_odd_card`: finite-length
  Pless–Pierce Gilbert–Varshamov bound at block length `4 * m` over finite fields with `2 ≠ 0`.
* `InformationTheory.exists_isSelfDual_le_hammingMinDist_of_char_two`: finite-length Pless–Pierce
  Gilbert–Varshamov bound at block length `2 * r` over finite fields of characteristic `2`.
* `InformationTheory.exists_isSelfDual_le_hammingMinDist`: unified finite-length Gilbert–Varshamov
  bound at block length `4 * m` over every finite field.
* `InformationTheory.exists_isSelfDual_relDist_ge_of_qaryEntropy_lt_half` and
  `InformationTheory.exists_selfDual_code_seq_gilbertVarshamov`: asymptotic Pless–Pierce
  Gilbert–Varshamov existence theorem for sequences of self-dual linear codes.

## References

* Maouche Youcef, *Linear codes with arbitrary dimensional hull and pure LCD code*,
  arXiv:2306.00285 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace InformationTheory

/-! ### Chernoff / $q$-ary entropy upper bound for Hamming ball volume -/

section ChernoffEntropy

/-- Explicit formula for `Real.qaryEntropy q δ` on `(0, 1)`, proved via the mean value theorem from
`Real.hasDerivAt_qaryEntropy` and `Real.qaryEntropy_zero`. -/
private lemma qaryEntropy_eq_explicit {q : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Real.qaryEntropy q δ =
      δ * Real.log ((q : ℝ) - 1) - δ * Real.log δ - (1 - δ) * Real.log (1 - δ) := by
  let f : ℝ → ℝ := fun p ↦ Real.qaryEntropy q p - (p * Real.log ((q : ℝ) - 1) + Real.binEntropy p)
  have hcont : ContinuousOn f (Set.Icc 0 δ) :=
    (Real.qaryEntropy_continuous.sub
      ((continuous_id.mul continuous_const).add Real.binEntropy_continuous)).continuousOn
  have hderiv : ∀ x ∈ Set.Ioo 0 δ, HasDerivAt f 0 x := by
    intro x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have hx1 : x ≠ 1 := (hx.2.trans hδ1).ne
    have h2 : HasDerivAt (fun p : ℝ ↦ p * Real.log ((q : ℝ) - 1)) (Real.log ((q : ℝ) - 1)) x := by
      simpa using (hasDerivAt_id x).mul_const (Real.log ((q : ℝ) - 1))
    have hsub := (Real.hasDerivAt_qaryEntropy (q := q) hx0 hx1).sub
      (h2.add (Real.hasDerivAt_binEntropy hx0 hx1))
    have hzero : Real.log ((q : ℝ) - 1) + Real.log (1 - x) - Real.log x -
        (Real.log ((q : ℝ) - 1) + (Real.log (1 - x) - Real.log x)) = 0 := by ring
    rwa [hzero] at hsub
  obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hδ0 hcont hderiv
  have hfδ : f δ = 0 := by
    have hf0 : f 0 = 0 := by simp [f]
    rw [hf0, sub_zero, sub_zero] at hslope
    exact (div_eq_zero_iff.mp hslope.symm).resolve_right hδ0.ne'
  have hbin : Real.binEntropy δ = -δ * Real.log δ + -(1 - δ) * Real.log (1 - δ) := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
  rw [sub_eq_zero.mp hfδ, hbin]; ring

/-- **Chernoff upper bound for the Hamming ball volume**: for `q ≥ 2`, `0 < δ ≤ 1 - 1 / q`, and
`r ≤ δ * n`, the combinatorial closed Hamming ball volume satisfies
`V_q(n, r) ≤ exp (n * Real.qaryEntropy q δ)`. -/
theorem hammingBallVolume_le_exp_mul_qaryEntropy {q n r : ℕ} (hq : 2 ≤ q) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 - 1 / (q : ℝ)) (hr : (r : ℝ) ≤ δ * (n : ℝ)) :
    (TauCeti.hammingBallVolume q n r : ℝ) ≤ Real.exp ((n : ℝ) * Real.qaryEntropy q δ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have h1δ_pos : 0 < 1 - δ := by
    have : (0 : ℝ) < 1 / (q : ℝ) := by positivity
    linarith
  set t : ℝ := δ / (((q : ℝ) - 1) * (1 - δ))
  have ht_pos : 0 < t := by positivity
  have ht_le_one : t ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hδ1 hq_pos.le
    have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
    have hsimp : (1 - 1 / (q : ℝ)) * (q : ℝ) = (q : ℝ) - 1 := by field_simp
    linarith
  have hr_le_n : r ≤ n := by exact_mod_cast (by nlinarith : (r : ℝ) ≤ (n : ℝ))
  have h1qt : 1 + ((q : ℝ) - 1) * t = (1 - δ)⁻¹ := by
    have hq1_ne : (q : ℝ) - 1 ≠ 0 := hq1_pos.ne'
    have h1δ_ne : 1 - δ ≠ 0 := h1δ_pos.ne'
    simp only [t]; field_simp; ring
  have hsum_cast : (TauCeti.hammingBallVolume q n r : ℝ) =
      ∑ j ∈ Finset.range (r + 1), (n.choose j : ℝ) * ((q : ℝ) - 1) ^ j := by
    rw [TauCeti.hammingBallVolume_def, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hq1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    simp [hq1]
  have hchernoff :
      t ^ (δ * (n : ℝ)) * (TauCeti.hammingBallVolume q n r : ℝ) ≤ ((1 - δ)⁻¹) ^ n := by
    rw [hsum_cast, Finset.mul_sum]
    calc
      ∑ j ∈ Finset.range (r + 1), t ^ (δ * (n : ℝ)) * ((n.choose j : ℝ) * ((q : ℝ) - 1) ^ j)
          ≤ ∑ j ∈ Finset.range (r + 1), t ^ j * ((n.choose j : ℝ) * ((q : ℝ) - 1) ^ j) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjr : (j : ℝ) ≤ δ * (n : ℝ) :=
          (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).trans hr
        have hpow : t ^ (δ * (n : ℝ)) ≤ t ^ j := by
          rw [← Real.rpow_natCast t j]
          exact Real.rpow_le_rpow_of_exponent_ge ht_pos ht_le_one hjr
        exact mul_le_mul_of_nonneg_right hpow (by positivity)
      _ ≤ ∑ j ∈ Finset.range (n + 1), t ^ j * ((n.choose j : ℝ) * ((q : ℝ) - 1) ^ j) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hr_le_n))
          fun _ _ _ ↦ by positivity
      _ = (1 + ((q : ℝ) - 1) * t) ^ n := by
        rw [add_comm (1 : ℝ), add_pow]
        refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [one_pow, mul_one, mul_pow]; ring
      _ = ((1 - δ)⁻¹) ^ n := by rw [h1qt]
  have hexp_eq : ((1 - δ)⁻¹) ^ n / t ^ (δ * (n : ℝ)) =
      Real.exp ((n : ℝ) * Real.qaryEntropy q δ) := by
    have h1 : ((1 - δ)⁻¹) ^ n = Real.exp (-(n : ℝ) * Real.log (1 - δ)) := by
      rw [inv_pow, ← Real.exp_log (pow_pos h1δ_pos n), ← Real.exp_neg, Real.log_pow]; ring_nf
    have h2 : t ^ (δ * (n : ℝ)) = Real.exp (δ * (n : ℝ) * Real.log t) := by
      rw [Real.rpow_def_of_pos ht_pos]; ring_nf
    have hlogt : Real.log t = Real.log δ - Real.log ((q : ℝ) - 1) - Real.log (1 - δ) := by
      simp only [t]
      rw [Real.log_div hδ0.ne' (by positivity), Real.log_mul hq1_pos.ne' h1δ_pos.ne']; ring
    rw [h1, h2, ← Real.exp_sub, hlogt, qaryEntropy_eq_explicit (q := q) hδ0 (by linarith)]
    congr 1; ring
  rw [← hexp_eq, le_div_iff₀ (Real.rpow_pos_of_pos ht_pos _), mul_comm]
  exact hchernoff

/-- For every alphabet size `q ≥ 2`, there exists a positive relative distance `δ < 1 - 1 / q`
whose normalized `q`-ary entropy `Real.qaryEntropy q δ / Real.log q` is strictly below `1 / 2`. -/
theorem exists_pos_qaryEntropy_div_log_lt_half {q : ℕ} (hq : 2 ≤ q) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 - 1 / (q : ℝ) ∧ Real.qaryEntropy q δ / Real.log q < 1 / 2 := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hlog_pos : 0 < Real.log (q : ℝ) := Real.log_pos hq1
  obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp
    (Real.qaryEntropy_continuous (q := q)).continuousAt ((1 / 2 : ℝ) * Real.log (q : ℝ))
    (by positivity)
  have h1q_pos : 0 < 1 - 1 / (q : ℝ) := by
    have : 1 / (q : ℝ) < 1 := (div_lt_one (by positivity)).mpr hq1
    linarith
  refine ⟨min (η / 2) ((1 - 1 / (q : ℝ)) / 2), by positivity,
    (min_le_right _ _).trans_lt (by linarith), ?_⟩
  rw [div_lt_iff₀ hlog_pos]
  set δ := min (η / 2) ((1 - 1 / (q : ℝ)) / 2)
  have hδ_lt : dist δ 0 < η := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity : 0 < δ)]
    exact (min_le_left _ _).trans_lt (by linarith)
  have hclose := hη hδ_lt
  rw [Real.qaryEntropy_zero, Real.dist_eq, sub_zero] at hclose
  exact (le_abs_self _).trans_lt hclose

end ChernoffEntropy

/-! ### Shared bilinear-form and double-counting infrastructure -/

section Infrastructure

/-- Unified bijection between self-dual subspaces of a reflexive bilinear space `(V, B)` containing
`v` and self-dual subspaces of `P⊥`, where `P = span {v, w}` is a hyperbolic plane. -/
private noncomputable def selfDualContainingEquiv {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] {B : LinearMap.BilinForm F V} (hRefl : B.IsRefl)
    {v w : V} (hvv : B v v = 0) (hvw : B v w = 1) (hwv : B w v ≠ 0) :
    {W : Submodule F V // B.orthogonal W = W ∧ v ∈ W} ≃
      {U : Submodule F (B.orthogonal (Submodule.span F ({v, w} : Set V))) //
        (B.restrict (B.orthogonal (Submodule.span F ({v, w} : Set V)))).orthogonal U = U} := by
  let P : Submodule F V := Submodule.span F ({v, w} : Set V)
  let Q : Submodule F V := B.orthogonal P
  have hvP : v ∈ P := Submodule.subset_span (by simp)
  have hwP : w ∈ P := Submodule.subset_span (by simp)
  have hmemQ : ∀ x : V, x ∈ Q ↔ B v x = 0 ∧ B w x = 0 := fun x ↦ by
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    refine ⟨fun hx ↦ ⟨hx v hvP, hx w hwP⟩, fun ⟨hvx, hwx⟩ p hp ↦ ?_⟩
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb ↦ by simp [ha, hb])
      (fun _ _ _ ha ↦ by simp [ha]) hp
    rintro y (rfl | rfl); exacts [hvx, hwx]
  have hdecomp : ∀ x : V, B v x = 0 → ∃ a : F, x - a • v ∈ Q := fun x hvx ↦
    ⟨(B w v)⁻¹ * B w x, (hmemQ _).mpr ⟨by simp [hvx, hvv], by
      simp only [map_sub, map_smul, smul_eq_mul]; field_simp [hwv]; ring⟩⟩
  let toFun : {W : Submodule F V // B.orthogonal W = W ∧ v ∈ W} →
      {U : Submodule F Q // (B.restrict Q).orthogonal U = U} := fun ⟨W, hW, hvW⟩ ↦
    ⟨W.comap Q.subtype, by
      ext ⟨u, hu⟩
      simp only [LinearMap.BilinForm.mem_orthogonal_iff, Submodule.mem_comap,
        Submodule.coe_subtype, LinearMap.BilinForm.restrict_apply]
      refine ⟨fun hu_orth ↦ ?_, fun huW ⟨y, _⟩ hyW ↦
        (LinearMap.BilinForm.mem_orthogonal_iff.mp (hW.symm ▸ huW)) y hyW⟩
      rw [← hW, LinearMap.BilinForm.mem_orthogonal_iff]
      intro x hxW
      obtain ⟨a, hxaQ⟩ := hdecomp x
        ((LinearMap.BilinForm.mem_orthogonal_iff.mp (hW.symm ▸ hxW)) v hvW)
      have h1 : B (x - a • v) u = 0 :=
        hu_orth ⟨x - a • v, hxaQ⟩ (W.sub_mem hxW (W.smul_mem a hvW))
      have h2 : B v u = 0 := ((hmemQ u).mp hu).1
      have h3 : B x u = B (x - a • v) u + a * B v u := by simp [map_sub, map_smul]
      rw [h3, h1, h2, mul_zero, add_zero]⟩
  let invFun : {U : Submodule F Q // (B.restrict Q).orthogonal U = U} →
      {W : Submodule F V // B.orthogonal W = W ∧ v ∈ W} := fun ⟨U, hU⟩ ↦
    ⟨(F ∙ v) ⊔ U.map Q.subtype, ⟨by
      ext z; rw [LinearMap.BilinForm.mem_orthogonal_iff]
      refine ⟨fun hz ↦ ?_, fun hz x hx ↦ ?_⟩
      · obtain ⟨a, hzaQ⟩ :=
          hdecomp z (hz v (Submodule.mem_sup_left (Submodule.mem_span_singleton_self v)))
        have hzaU : ⟨z - a • v, hzaQ⟩ ∈ U := by
          rw [← hU, LinearMap.BilinForm.mem_orthogonal_iff]
          intro ⟨y, hyQ⟩ hyU
          simp only [LinearMap.BilinForm.restrict_apply]
          have hyz : B y z = 0 := hz y (Submodule.mem_sup_right (Submodule.mem_map_of_mem hyU))
          have hyv : B y v = 0 := hRefl.eq_zero ((hmemQ y).mp hyQ).1
          simp [map_sub, map_smul, hyz, hyv]
        rw [show z = a • v + (z - a • v) by abel]
        exact Submodule.add_mem_sup (Submodule.smul_mem _ a (Submodule.mem_span_singleton_self v))
          (Submodule.mem_map_of_mem hzaU)
      · rw [Submodule.mem_sup] at hx hz
        obtain ⟨_, hx₁, _, hx₂, rfl⟩ := hx; obtain ⟨_, hz₁, _, hz₂, rfl⟩ := hz
        obtain ⟨_, rfl⟩ := Submodule.mem_span_singleton.mp hx₁
        obtain ⟨_, rfl⟩ := Submodule.mem_span_singleton.mp hz₁
        obtain ⟨⟨ux, huxQ⟩, huxU, rfl⟩ := Submodule.mem_map.mp hx₂
        obtain ⟨⟨uz, huzQ⟩, huzU, rfl⟩ := Submodule.mem_map.mp hz₂
        have h1 : B v uz = 0 := ((hmemQ uz).mp huzQ).1
        have h2 : B ux v = 0 := hRefl.eq_zero ((hmemQ ux).mp huxQ).1
        have h3 : B ux uz = 0 :=
          (LinearMap.BilinForm.mem_orthogonal_iff.mp (hU.symm ▸ huzU)) ⟨ux, huxQ⟩ huxU
        simp [map_add, map_smul, hvv, h1, h2, h3],
      Submodule.mem_sup_left (Submodule.mem_span_singleton_self v)⟩⟩
  refine ⟨toFun, invFun, ?_, ?_⟩
  · rintro ⟨W, hW, hvW⟩
    apply Subtype.ext; ext z; simp only [toFun, invFun]
    refine ⟨fun hz ↦ ?_, fun hzW ↦ ?_⟩
    · rw [Submodule.mem_sup] at hz
      obtain ⟨_, hz₁, _, hz₂, rfl⟩ := hz
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz₁
      obtain ⟨⟨_, _⟩, huW, rfl⟩ := Submodule.mem_map.mp hz₂
      exact W.add_mem (W.smul_mem c hvW) huW
    · obtain ⟨a, hzaQ⟩ := hdecomp z
        ((LinearMap.BilinForm.mem_orthogonal_iff.mp (hW.symm ▸ hzW)) v hvW)
      rw [show z = a • v + (z - a • v) by abel]
      exact Submodule.add_mem_sup (Submodule.smul_mem _ a (Submodule.mem_span_singleton_self v))
        (Submodule.mem_map.mpr ⟨⟨z - a • v, hzaQ⟩, W.sub_mem hzW (W.smul_mem a hvW), rfl⟩)
  · rintro ⟨U, hU⟩
    apply Subtype.ext; ext ⟨u, huQ⟩
    simp only [toFun, invFun, Submodule.mem_comap, Submodule.coe_subtype]
    refine ⟨fun hu ↦ ?_, fun huU ↦ Submodule.mem_sup_right (Submodule.mem_map_of_mem huU)⟩
    rw [Submodule.mem_sup] at hu
    obtain ⟨_, hz₁, _, hz₂, hsum⟩ := hu
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz₁
    obtain ⟨⟨u', hu'Q⟩, hu'U, rfl⟩ := Submodule.mem_map.mp hz₂
    have hc : c = 0 := by
      have h1 := congrArg (fun x ↦ B x w) hsum
      have h2 : B u w = 0 := hRefl.eq_zero ((hmemQ u).mp huQ).2
      have h3 : B u' w = 0 := hRefl.eq_zero ((hmemQ u').mp hu'Q).2
      simpa [map_add, map_smul, hvw, h2, h3] using h1
    subst hc; simp only [zero_smul, zero_add] at hsum
    exact (Subtype.ext hsum : (⟨u', hu'Q⟩ : Q) = ⟨u, huQ⟩) ▸ hu'U

/-- Every self-dual subspace `W` of a finite-dimensional nondegenerate reflexive space `(V, B)`
satisfies `2 * finrank F W = finrank F V`. -/
private lemma two_mul_finrank_eq_of_orthogonal_eq {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {B : LinearMap.BilinForm F V} (hRefl : B.IsRefl) (hND : B.Nondegenerate)
    {W : Submodule F V} (hW : B.orthogonal W = W) :
    2 * Module.finrank F W = Module.finrank F V := by
  have hadd := LinearMap.BilinForm.finrank_add_finrank_orthogonal hRefl W
  rw [LinearMap.BilinForm.orthogonal_top_eq_bot hND, inf_bot_eq, finrank_bot, add_zero, hW] at hadd
  omega

/-- Double-counting identity for self-dual subspaces and nonzero isotropic vectors in any
`2 * s`-dimensional nondegenerate reflexive bilinear space `(V, B)`. -/
private lemma natCard_selfDual_mul_sub_one {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Finite V] {B : LinearMap.BilinForm F V}
    (hRefl : B.IsRefl) (hND : B.Nondegenerate) {s : ℕ} (hdim : Module.finrank F V = 2 * s)
    {k : ℕ} (hconst : ∀ v : V, v ≠ 0 → B v v = 0 →
      Nat.card {W : Submodule F V // B.orthogonal W = W ∧ v ∈ W} = k) :
    Nat.card {W : Submodule F V // B.orthogonal W = W} * (Fintype.card F ^ s - 1) =
      (Nat.card {v : V // B v v = 0} - 1) * k := by
  classical
  have := Fintype.ofFinite V
  let SD : Finset (Submodule F V) := Finset.univ.filter fun W : Submodule F V ↦ B.orthogonal W = W
  let IsoAll : Finset V := Finset.univ.filter fun v : V ↦ B v v = 0
  let Iso : Finset V := IsoAll.erase 0
  have hSD_card : Nat.card {W : Submodule F V // B.orthogonal W = W} = SD.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hIso_card : Iso.card = Nat.card {v : V // B v v = 0} - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩),
      Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hdouble : ∑ W ∈ SD, (Iso.filter fun v ↦ v ∈ W).card =
      ∑ v ∈ Iso, (SD.filter fun W ↦ v ∈ W).card := by
    simp_rw [Finset.card_filter]; exact Finset.sum_comm
  have hLHS : ∑ W ∈ SD, (Iso.filter fun v ↦ v ∈ W).card = SD.card * (Fintype.card F ^ s - 1) := by
    have hterm : ∀ W ∈ SD, (Iso.filter fun v ↦ v ∈ W).card = Fintype.card F ^ s - 1 := by
      intro W hW
      have hWsd : B.orthogonal W = W := (Finset.mem_filter.mp hW).2
      have hfinW : Module.finrank F W = s := by
        have := two_mul_finrank_eq_of_orthogonal_eq hRefl hND hWsd; omega
      have hcardW : Fintype.card W = Fintype.card F ^ s := by
        rw [Module.card_eq_pow_finrank (K := F) (V := W), hfinW]
      have hbij : (Iso.filter fun v ↦ v ∈ W).card = (Finset.univ.erase (0 : W)).card := by
        refine Finset.card_bij (fun v hv ↦ ⟨v, (Finset.mem_filter.mp hv).2⟩) ?_ ?_ ?_
        · intro v hv
          exact Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp
            (Finset.mem_filter.mp hv).1).1 (congrArg Subtype.val h), Finset.mem_univ _⟩
        · intro _ _ _ _ h; exact congrArg Subtype.val h
        · intro u hu
          have hu_iso : B u.val u.val = 0 :=
            (LinearMap.BilinForm.mem_orthogonal_iff.mp (hWsd.symm ▸ u.property)) u.val u.property
          exact ⟨u.val, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
            ⟨fun h ↦ (Finset.mem_erase.mp hu).1 (Subtype.ext h),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_iso⟩⟩, u.property⟩, rfl⟩
      rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcardW]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  have hRHS : ∑ v ∈ Iso, (SD.filter fun W ↦ v ∈ W).card = Iso.card * k := by
    have hterm : ∀ v ∈ Iso, (SD.filter fun W ↦ v ∈ W).card = k := by
      intro v hv
      have hfilt : SD.filter (fun W ↦ v ∈ W) =
          Finset.univ.filter fun W : Submodule F V ↦ B.orthogonal W = W ∧ v ∈ W := by
        ext W; simp [SD]
      rw [hfilt, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      exact hconst v (Finset.mem_erase.mp hv).1 (Finset.mem_filter.mp (Finset.mem_erase.mp hv).2).2
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  rw [hSD_card, ← hIso_card, ← hLHS, hdouble, hRHS]

/-- A hyperbolic plane `P = span {v, w}` (`B v v = 0`, `B w w = 0`, `B v w = 1`, `B w v ≠ 0`)
has nondegenerate restriction `B|_P`, `IsCompl P P⊥`, nondegenerate `B|_{P⊥}`, `finrank P = 2`,
and `finrank P⊥ + 2 = finrank V`. -/
private lemma hyperbolicPlane_props {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {B : LinearMap.BilinForm F V} (hRefl : B.IsRefl) (hND : B.Nondegenerate)
    {v w : V} (hvv : B v v = 0) (hww : B w w = 0) (hvw : B v w = 1) (hwv : B w v ≠ 0) :
    (B.restrict (Submodule.span F ({v, w} : Set V))).Nondegenerate ∧
      IsCompl (Submodule.span F ({v, w} : Set V))
        (B.orthogonal (Submodule.span F ({v, w} : Set V))) ∧
      (B.restrict (B.orthogonal (Submodule.span F ({v, w} : Set V)))).Nondegenerate ∧
      Module.finrank F (Submodule.span F ({v, w} : Set V)) = 2 ∧
      Module.finrank F (B.orthogonal (Submodule.span F ({v, w} : Set V))) + 2 =
        Module.finrank F V := by
  let P := Submodule.span F ({v, w} : Set V)
  have hvP : v ∈ P := Submodule.subset_span (by simp)
  have hwP : w ∈ P := Submodule.subset_span (by simp)
  have hli : LinearIndependent F ![v, w] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hsum : c 0 • v + c 1 • w = 0 := by simpa [Fin.sum_univ_two] using hc
    have hc1 : c 1 = 0 := by simpa [map_add, map_smul, hvv, hvw] using congrArg (B v) hsum
    have hc0 : c 0 = 0 := by simpa [hc1, hwv] using congrArg (B w) hsum
    intro i; fin_cases i <;> assumption
  have hspan : Submodule.span F (Set.range ![v, w]) = P := by congr 1; ext x; simp [or_comm]
  have hfinP : Module.finrank F P = 2 := by
    rw [← hspan, finrank_span_eq_card hli, Fintype.card_fin]
  have hP_sepL : (B.restrict P).SeparatingLeft := by
    intro ⟨x, hx⟩ h0
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (hspan.symm ▸ hx)
    have hsum : (c.sum fun i a ↦ a • ![v, w] i) = c 0 • v + c 1 • w := by
      rw [Finsupp.sum_fintype c (fun i a ↦ a • ![v, w] i) (fun _ ↦ zero_smul _ _),
        Fin.sum_univ_two]; rfl
    have hxv : B (c 0 • v + c 1 • w) v = 0 := by simpa [hsum] using h0 ⟨v, hvP⟩
    have hxw : B (c 0 • v + c 1 • w) w = 0 := by simpa [hsum] using h0 ⟨w, hwP⟩
    have hc0 : c 0 = 0 := by simpa [map_add, map_smul, hvw, hww] using hxw
    have hc1 : c 1 = 0 := by simpa [hc0, hwv] using hxv
    apply Subtype.ext; simp [hsum, hc0, hc1]
  have hP_nd : (B.restrict P).Nondegenerate :=
    ⟨hP_sepL, fun y hy ↦ hP_sepL y fun x ↦ hRefl.eq_zero (hy x)⟩
  have hcompl : IsCompl P (B.orthogonal P) :=
    LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate hRefl hP_nd
  have hQ_nd : (B.restrict (B.orthogonal P)).Nondegenerate := by
    refine LinearMap.BilinForm.nondegenerate_restrict_of_disjoint_orthogonal B hRefl ?_
    rw [LinearMap.BilinForm.orthogonal_orthogonal hND hRefl P]
    exact hcompl.disjoint.symm
  have hadd := LinearMap.BilinForm.finrank_add_finrank_orthogonal hRefl P
  rw [LinearMap.BilinForm.orthogonal_top_eq_bot hND, inf_bot_eq, finrank_bot, add_zero,
    hfinP] at hadd
  change 2 + Module.finrank F (B.orthogonal (Submodule.span F ({v, w} : Set V))) =
    Module.finrank F V at hadd
  exact ⟨hP_nd, hcompl, hQ_nd, hfinP, by omega⟩

end Infrastructure

/-! ### Part A: Finite-length Pless–Pierce Gilbert–Varshamov bound in odd characteristic -/

section OddCharacteristic

/-- **Pless–Pierce (1973) finite-length Gilbert–Varshamov theorem for self-dual codes in odd
characteristic**: over any finite field `F` with `(2 : F) ≠ 0`, at block length `4 * m` (`m ≥ 1`),
if `V_q(4m, d - 1) - 1 < (q - 1) * (q^(2m - 1) + 1)` with `d ≥ 1`, then there exists a Euclidean
self-dual linear code `C` of dimension `2 * m` and minimum Hamming distance at least `d`. -/
theorem exists_isSelfDual_le_hammingMinDist_of_two_ne_zero {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (h2 : (2 : F) ≠ 0) {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d)
    (hvol : TauCeti.hammingBallVolume (Fintype.card F) (4 * m) (d - 1) - 1 <
      (Fintype.card F - 1) * (Fintype.card F ^ (2 * m - 1) + 1)) :
    ∃ C : TauCeti.LinearCode F (Fin (4 * m)),
      C.IsSelfDual ∧ Module.finrank F C = 2 * m ∧
      d ≤ (C : Set (Fin (4 * m) → F)).hammingMinDist := by
  set q := Fintype.card F
  let B : LinearMap.BilinForm F (Fin (4 * m) → F) := dotProductBilin F F
  have hSymm : B.IsSymm := TauCeti.isSymm_dotProductBilin
  have hND : B.Nondegenerate := by
    have hL : B.SeparatingLeft := fun x hx ↦ by
      ext i; simpa [B, dotProductBilin_apply_apply] using hx (Pi.single i 1)
    exact ⟨hL, fun y hy ↦ hL y fun x ↦ hSymm.isRefl.eq_zero (hy x)⟩
  have hdim : Module.finrank F (Fin (4 * m) → F) = 2 * (2 * m) := by
    rw [Module.finrank_fin_fun]; omega
  have hdiscr : HasHyperbolicDiscr B (2 * m) := by
    rw [hasHyperbolicDiscr_def]
    have h4m : 4 * m = 2 * (2 * m) := by omega
    refine ⟨(Pi.basisFun F (Fin (4 * m))).reindex (finCongr h4m), 1, one_ne_zero, ?_⟩
    have hmat : LinearMap.BilinForm.toMatrix
        ((Pi.basisFun F (Fin (4 * m))).reindex (finCongr h4m)) B = 1 := by
      ext i j; rw [LinearMap.BilinForm.toMatrix_apply]
      simp only [B, Module.Basis.reindex_apply, Pi.basisFun_apply, dotProductBilin_apply_apply,
        dotProduct_single, mul_one, Pi.single_apply, Matrix.one_apply]
      by_cases h : i = j
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [hmat, Matrix.det_one, one_pow, mul_one, pow_mul, neg_one_sq, one_pow]
  have horth_eq : ∀ C : Submodule F (Fin (4 * m) → F), B.orthogonal C = C.euclideanDual :=
    fun C ↦ by
    ext y; rw [LinearMap.BilinForm.mem_orthogonal_iff, Submodule.mem_euclideanDual]; rfl
  let Nprev : ℕ := ∏ i ∈ Finset.range (2 * m - 1), (q ^ i + 1)
  have hSD_card : Nat.card {W : Submodule F (Fin (4 * m) → F) // B.orthogonal W = W} =
      (q ^ (2 * m - 1) + 1) * Nprev := by
    have h := natCard_selfDual_of_hasHyperbolicDiscr h2 (2 * m) B hSymm hND hdim hdiscr
    have h2m : 2 * m = (2 * m - 1) + 1 := by omega
    rw [h, h2m, Finset.prod_range_succ, mul_comm]; rfl
  obtain ⟨C, hC_orth, hCwt⟩ := exists_good_code_of_natCard hd
    (Finset.prod_pos fun _ _ ↦ by positivity : 0 < Nprev)
    (fun W : Submodule F (Fin (4 * m) → F) ↦ B.orthogonal W = W) hSD_card hvol
    (fun v hv_ne _ ↦ by
      by_cases hvv : B v v = 0
      · obtain ⟨w, hvw, hww, hQ_discr⟩ :=
          exists_hyperbolicPair_and_discr h2 hSymm hND (by omega) hdim hdiscr hv_ne hvv
        have hwv : B w v = 1 := by rw [LinearMap.BilinForm.isSymm_def.mp hSymm w v, hvw]
        let Q := B.orthogonal (Submodule.span F ({v, w} : Set (Fin (4 * m) → F)))
        obtain ⟨_, _, hQ_nd, _, hfinQ_add⟩ :=
          hyperbolicPlane_props hSymm.isRefl hND hvv hww hvw (by rw [hwv]; exact one_ne_zero)
        change Module.finrank F Q + 2 = Module.finrank F (Fin (4 * m) → F) at hfinQ_add
        rw [Nat.card_congr (selfDualContainingEquiv hSymm.isRefl hvv hvw
          (by rw [hwv]; exact one_ne_zero))]
        exact (natCard_selfDual_of_hasHyperbolicDiscr h2 (2 * m - 1) (B.restrict Q)
          (hSymm.restrict Q) hQ_nd (by omega) hQ_discr).le
      · have : IsEmpty {C : Submodule F (Fin (4 * m) → F) // B.orthogonal C = C ∧ v ∈ C} :=
          ⟨fun ⟨C, hCsd, hvC⟩ ↦ hvv ((LinearMap.BilinForm.mem_orthogonal_iff.mp
            (hCsd.symm ▸ hvC)) v hvC)⟩
        simp)
  have hC_sd : C.IsSelfDual := by rw [Submodule.isSelfDual_iff, ← horth_eq C, hC_orth]
  have hC_dim : Module.finrank F C = 2 * m := by
    have := hC_sd.two_mul_finrank_eq_card; rw [Fintype.card_fin] at this; omega
  exact ⟨C, hC_sd, hC_dim, le_hammingMinDist_of_submodule
    (fun hbot ↦ by rw [hbot, finrank_bot] at hC_dim; omega) hCwt⟩

/-- **Pless–Pierce (1973) finite-length Gilbert–Varshamov theorem for self-dual codes over finite
fields of odd cardinality**: corollary of `exists_isSelfDual_le_hammingMinDist_of_two_ne_zero`. -/
theorem exists_isSelfDual_le_hammingMinDist_of_odd_card {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hodd : Odd (Fintype.card F)) {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d)
    (hvol : TauCeti.hammingBallVolume (Fintype.card F) (4 * m) (d - 1) - 1 <
      (Fintype.card F - 1) * (Fintype.card F ^ (2 * m - 1) + 1)) :
    ∃ C : TauCeti.LinearCode F (Fin (4 * m)),
      C.IsSelfDual ∧ Module.finrank F C = 2 * m ∧
      d ≤ (C : Set (Fin (4 * m) → F)).hammingMinDist := by
  have h2 : (2 : F) ≠ 0 := by
    intro h2zero
    have : CharP F 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr h2zero
    obtain ⟨n, _, hcard⟩ := FiniteField.card F 2
    exact Nat.not_even_iff_odd.mpr hodd (by rw [hcard, Nat.even_pow]; exact ⟨even_two, n.ne_zero⟩)
  exact exists_isSelfDual_le_hammingMinDist_of_two_ne_zero h2 hm hd hvol

end OddCharacteristic

/-! ### Part B: Finite-length Pless–Pierce Gilbert–Varshamov bound in characteristic `2` -/

section CharTwo

/-- **Pless–Pierce (1973) finite-length Gilbert–Varshamov theorem for self-dual codes in
characteristic `2`**: over any finite field `F` of characteristic `2`, at even block length `2 * r`
(`r ≥ 1`), if `1 ≤ d ≤ 2 * r` and `V_q(2r, d - 1) - 1 < (q - 1) * (q^(r - 1) + 1)`, then there
exists a Euclidean self-dual linear code `C` of dimension `r` and minimum Hamming distance at least
`d`. -/
theorem exists_isSelfDual_le_hammingMinDist_of_char_two {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] [CharP F 2] {r d : ℕ} (hr : 1 ≤ r) (hd1 : 1 ≤ d) (hdn : d ≤ 2 * r)
    (hvol : TauCeti.hammingBallVolume (Fintype.card F) (2 * r) (d - 1) - 1 <
      (Fintype.card F - 1) * (Fintype.card F ^ (r - 1) + 1)) :
    ∃ C : TauCeti.LinearCode F (Fin (2 * r)),
      C.IsSelfDual ∧ Module.finrank F C = r ∧
      d ≤ (C : Set (Fin (2 * r) → F)).hammingMinDist := by
  let oneVec : Fin (2 * r) → F := fun _ ↦ 1
  have hone_ne : oneVec ≠ 0 := fun h ↦ one_ne_zero (congrFun h ⟨0, by omega⟩)
  have hsum_sq : ∀ (s : Finset (Fin (2 * r))) (x : Fin (2 * r) → F),
      (∑ i ∈ s, x i) ^ 2 = ∑ i ∈ s, (x i) ^ 2 := fun s x ↦
    Finset.induction_on s (by simp) fun _ _ ha ih ↦ by
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_char, ih]
  have hdot_self_eq : ∀ x : Fin (2 * r) → F, x ⬝ᵥ x = (x ⬝ᵥ oneVec) ^ 2 := fun x ↦ by
    simp only [dotProduct, oneVec, mul_one, hsum_sq]
    exact Finset.sum_congr rfl fun i _ ↦ (sq (x i)).symm
  have hone_dot : oneVec ⬝ᵥ oneVec = 0 := by
    simp only [dotProduct, oneVec, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, CharTwo.two_eq_zero, zero_mul]
  let L : Submodule F (Fin (2 * r) → F) := F ∙ oneVec
  let Lperp : Submodule F (Fin (2 * r) → F) := L.euclideanDual
  have hmem_Lperp : ∀ x : Fin (2 * r) → F, x ∈ Lperp ↔ x ⬝ᵥ oneVec = 0 := fun x ↦ by
    rw [Submodule.mem_euclideanDual']
    refine ⟨fun hx ↦ hx oneVec (Submodule.mem_span_singleton_self oneVec), fun hx _ hy ↦ ?_⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [dotProduct_smul, smul_eq_mul, hx, mul_zero]
  have hL_le_Lperp : L ≤ Lperp := fun _ hx ↦ by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [hmem_Lperp, smul_dotProduct, smul_eq_mul, hone_dot, mul_zero]
  have hfinL : Module.finrank F L = 1 := finrank_span_singleton hone_ne
  have hfinLperp : Module.finrank F Lperp = 2 * r - 1 := by
    have hadd := Submodule.finrank_add_finrank_euclideanDual L
    change Module.finrank F L + Module.finrank F Lperp = Fintype.card (Fin (2 * r)) at hadd
    rw [hfinL, Fintype.card_fin] at hadd; omega
  by_cases hr1 : r = 1
  · subst hr1
    have hL_sd : L.IsSelfDual := (Submodule.isSelfOrthogonal_iff_le.mpr
      hL_le_Lperp).isSelfDual_of_card_le_two_mul_finrank (by rw [Fintype.card_fin, hfinL])
    have hL_ne : L ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hfinL; omega
    refine ⟨L, hL_sd, hfinL, le_hammingMinDist_of_submodule hL_ne fun v hvL hv0 ↦ ?_⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hvL
    have ha : a ≠ 0 := fun h ↦ hv0 (by simp [h])
    have hwt : hammingNorm (a • oneVec) = 2 * 1 := by
      rw [hammingNorm, show (Finset.univ.filter fun i : Fin (2 * 1) ↦ (a • oneVec) i ≠ 0) =
        Finset.univ by ext i; simp [oneVec, ha]]
      simp
    omega
  let Lsub : Submodule F Lperp := L.comap Lperp.subtype
  let W := Lperp ⧸ Lsub
  let qMap : Lperp →ₗ[F] W := Submodule.mkQ Lsub
  have hfinLsub : Module.finrank F Lsub = 1 := by
    have hmap : Lsub.map Lperp.subtype = L := by
      rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hL_le_Lperp]
    rw [← Submodule.finrank_map_subtype_eq Lperp Lsub, hmap, hfinL]
  have hfinW : Module.finrank F W = 2 * (r - 1) := by
    have := Submodule.finrank_quotient_add_finrank Lsub
    change Module.finrank F W + Module.finrank F Lsub = Module.finrank F Lperp at this; omega
  let ωRight : Lperp →ₗ[F] (W →ₗ[F] F) :=
    { toFun := fun x ↦ Submodule.liftQ Lsub
        { toFun := fun y ↦ x.val ⬝ᵥ y.val
          map_add' := fun y₁ y₂ ↦ dotProduct_add x.val y₁.val y₂.val
          map_smul' := fun _ _ ↦ by simp [dotProduct_smul] }
        (fun y hy ↦ by
          obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hy
          have hy1 : y.val = a • oneVec := ha.symm
          simp [hy1, dotProduct_smul, (hmem_Lperp x.val).mp x.property])
      map_add' := fun _ _ ↦ LinearMap.ext fun w ↦ by
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective Lsub w
        simp [Submodule.liftQ_apply, add_dotProduct]
      map_smul' := fun _ _ ↦ LinearMap.ext fun w ↦ by
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective Lsub w
        simp [Submodule.liftQ_apply, smul_dotProduct] }
  let ω : LinearMap.BilinForm F W :=
    Submodule.liftQ Lsub ωRight fun x hx ↦ LinearMap.ext fun w ↦ by
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective Lsub w
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hx
      have hx1 : x.val = a • oneVec := ha.symm
      have hy1 : oneVec ⬝ᵥ y.val = 0 := by rw [dotProduct_comm, (hmem_Lperp y.val).mp y.property]
      change x.val ⬝ᵥ y.val = 0
      rw [hx1, smul_dotProduct, smul_eq_mul, hy1, mul_zero]
  have hω_mk : ∀ x y : Lperp, ω (qMap x) (qMap y) = x.val ⬝ᵥ y.val := fun _ _ ↦ rfl
  have hω_alt : ω.IsAlt := fun w ↦ by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective Lsub w
    change ω (qMap x) (qMap x) = 0
    rw [hω_mk, hdot_self_eq, (hmem_Lperp x.val).mp x.property, sq, mul_zero]
  have hω_sepL : ω.SeparatingLeft := fun w hw ↦ by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective Lsub w
    have hx_orth : x.val ∈ Lperp.euclideanDual := by
      rw [Submodule.mem_euclideanDual']; exact fun y hy ↦ hw (qMap ⟨y, hy⟩)
    rw [Submodule.euclideanDual_euclideanDual] at hx_orth
    exact (Submodule.Quotient.mk_eq_zero Lsub).mpr hx_orth
  have hω_nd : ω.Nondegenerate :=
    ⟨hω_sepL, fun y hy ↦ hω_sepL y fun x ↦ hω_alt.isRefl.eq_zero (hy x)⟩
  have hSD_bounds : ∀ C : Submodule F (Fin (2 * r) → F), C.IsSelfDual → L ≤ C ∧ C ≤ Lperp := by
    intro C hCsd
    have h1C : oneVec ∈ C := by
      rw [← hCsd.euclideanDual_eq, Submodule.mem_euclideanDual]
      intro x hxC
      have hxx := (Submodule.isSelfOrthogonal_iff.mp hCsd.isSelfOrthogonal) x hxC x hxC
      rwa [hdot_self_eq, sq_eq_zero_iff] at hxx
    have hLC : L ≤ C := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h1C)
    exact ⟨hLC, by rw [← hCsd.euclideanDual_eq]; exact Submodule.euclideanDual_antitone hLC⟩
  let toLag : {C : Submodule F (Fin (2 * r) → F) // C.IsSelfDual} →
      {U : Submodule F W // ω.orthogonal U = U} := fun ⟨C, hCsd⟩ ↦
    ⟨(C.comap Lperp.subtype).map qMap, by
      obtain ⟨hLC, hCLperp⟩ := hSD_bounds C hCsd
      ext w
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective Lsub w
      change qMap x ∈ ω.orthogonal ((C.comap Lperp.subtype).map qMap) ↔
        qMap x ∈ (C.comap Lperp.subtype).map qMap
      rw [LinearMap.BilinForm.mem_orthogonal_iff]
      have hmem_map : ∀ z : Lperp, qMap z ∈ (C.comap Lperp.subtype).map qMap ↔ z.val ∈ C := fun z ↦
        ⟨fun ⟨y, hyC, hyz⟩ ↦ by
          have hdiff : z.val - y.val ∈ C := hLC ((Submodule.Quotient.eq Lsub).mp hyz.symm)
          rw [show z.val = (z.val - y.val) + y.val by abel]; exact C.add_mem hdiff hyC,
         fun hzC ↦ ⟨z, hzC, rfl⟩⟩
      rw [hmem_map x]
      refine ⟨fun hx_orth ↦ ?_, fun hxC _ hy ↦ ?_⟩
      · rw [← hCsd.euclideanDual_eq, Submodule.mem_euclideanDual]
        exact fun y hyC ↦ hx_orth (qMap ⟨y, hCLperp hyC⟩)
          (Submodule.mem_map.mpr ⟨⟨y, hCLperp hyC⟩, hyC, rfl⟩)
      · obtain ⟨y, hyC, rfl⟩ := Submodule.mem_map.mp hy
        exact (Submodule.isSelfOrthogonal_iff.mp hCsd.isSelfOrthogonal) y.val hyC x.val hxC⟩
  let fromLag : {U : Submodule F W // ω.orthogonal U = U} →
      {C : Submodule F (Fin (2 * r) → F) // C.IsSelfDual} := fun ⟨U, hUlag⟩ ↦
    ⟨(U.comap qMap).map Lperp.subtype, by
      let C := (U.comap qMap).map Lperp.subtype
      have hC_so : C.IsSelfOrthogonal := by
        rw [Submodule.isSelfOrthogonal_iff]
        rintro _ ⟨x, hxU, rfl⟩ _ ⟨y, hyU, rfl⟩
        exact (LinearMap.BilinForm.mem_orthogonal_iff.mp (hUlag.symm ▸ hyU)) (qMap x) hxU
      have hLsub_le : Lsub ≤ U.comap qMap := fun z hz ↦ by
        change qMap z ∈ U
        rw [show qMap z = 0 from (Submodule.Quotient.mk_eq_zero Lsub).mpr hz]
        exact U.zero_mem
      have hfin_ker : Module.finrank F (LinearMap.ker (qMap.domRestrict (U.comap qMap))) = 1 := by
        have hker : LinearMap.ker (qMap.domRestrict (U.comap qMap)) =
            Lsub.comap (U.comap qMap).subtype := by
          ext ⟨z, _⟩; exact Submodule.Quotient.mk_eq_zero Lsub
        have hmap : (Lsub.comap (U.comap qMap).subtype).map (U.comap qMap).subtype = Lsub := by
          rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hLsub_le]
        rw [hker, ← Submodule.finrank_map_subtype_eq (U.comap qMap), hmap, hfinLsub]
      have hfin_rng : Module.finrank F (LinearMap.range (qMap.domRestrict (U.comap qMap))) =
          r - 1 := by
        have hrng : LinearMap.range (qMap.domRestrict (U.comap qMap)) = U := by
          ext u; refine ⟨fun ⟨⟨_, hz⟩, h⟩ ↦ h ▸ hz, fun hu ↦ ?_⟩
          obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective Lsub u; exact ⟨⟨y, hu⟩, rfl⟩
        rw [hrng]
        have := two_mul_finrank_eq_of_orthogonal_eq hω_alt.isRefl hω_nd hUlag; omega
      have hfin_pre : Module.finrank F (U.comap qMap) = r := by
        have := LinearMap.finrank_range_add_finrank_ker (qMap.domRestrict (U.comap qMap)); omega
      have hfinC : Module.finrank F C = r := by rw [Submodule.finrank_map_subtype_eq, hfin_pre]
      exact hC_so.isSelfDual_of_card_le_two_mul_finrank (by rw [Fintype.card_fin, hfinC])⟩
  let eLag : {C : Submodule F (Fin (2 * r) → F) // C.IsSelfDual} ≃
      {U : Submodule F W // ω.orthogonal U = U} :=
    { toFun := toLag
      invFun := fromLag
      left_inv := fun ⟨C, hCsd⟩ ↦ by
        obtain ⟨hLC, hCLperp⟩ := hSD_bounds C hCsd
        apply Subtype.ext; ext x
        simp only [fromLag, toLag, Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype]
        refine ⟨fun ⟨⟨y, hy⟩, ⟨⟨z, hz⟩, hzC, hzy⟩, hEq⟩ ↦ ?_,
          fun hxC ↦ ⟨⟨x, hCLperp hxC⟩, ⟨⟨x, hCLperp hxC⟩, hxC, rfl⟩, rfl⟩⟩
        subst hEq
        have hdiff : y - z ∈ C := hLC ((Submodule.Quotient.eq Lsub).mp hzy.symm)
        change y ∈ C; rw [show y = (y - z) + z by abel]; exact C.add_mem hdiff hzC
      right_inv := fun ⟨U, _⟩ ↦ by
        apply Subtype.ext; ext w
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective Lsub w
        simp only [toLag, fromLag, Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype]
        refine ⟨fun ⟨z, ⟨y, hyU, hyz⟩, hzx⟩ ↦ ?_, fun hxU ↦ ⟨x, ⟨x, hxU, rfl⟩, rfl⟩⟩
        have hzy : y = z := Subtype.ext hyz
        subst hzy; exact hzx ▸ hyU }
  have : Finite W := Finite.of_surjective _ (Submodule.Quotient.mk_surjective Lsub)
  exact exists_isSelfDual_of_lagrangian_equiv (W := W) (by omega) hd1 ω hω_alt hω_nd hfinW Lperp
    (fun C hCsd ↦ (hSD_bounds C hCsd).2) eLag qMap
    (fun ⟨C, hCsd⟩ v ↦ ⟨fun hvC ↦ Submodule.mem_map.mpr ⟨v, hvC, rfl⟩, fun hvU ↦ by
      obtain ⟨y, hyC, hyv⟩ := Submodule.mem_map.mp hvU
      have hdiff : v.val - y.val ∈ C :=
          (hSD_bounds C hCsd).1 ((Submodule.Quotient.eq Lsub).mp hyv.symm)
      rw [show v.val = (v.val - y.val) + y.val by abel]; exact C.add_mem hdiff hyC⟩)
    (fun v hv_ne hv_wt h0 ↦ by
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp ((Submodule.Quotient.mk_eq_zero Lsub).mp h0)
      have hv1 : v.val = a • oneVec := ha.symm
      have ha_ne : a ≠ 0 := fun h ↦ hv_ne (by simp [hv1, h])
      have hwt : hammingNorm v.val = 2 * r := by
        rw [hv1, hammingNorm, show (Finset.univ.filter fun i : Fin (2 * r) ↦ (a • oneVec) i ≠ 0) =
          Finset.univ by ext i; simp [oneVec, ha_ne]]; simp
      omega) hvol

end CharTwo

/-! ### Part C: Unified finite-length and asymptotic Pless–Pierce Gilbert–Varshamov theorems -/

section UnifiedAndAsymptotic

/-- **Unified Pless–Pierce (1973) finite-length Gilbert–Varshamov theorem for self-dual codes**:
over ANY finite field `F` (odd or even characteristic), at block length `4 * m` (`m ≥ 1`), if
`1 ≤ d ≤ 4 * m` and `V_q(4m, d - 1) - 1 < (q - 1) * (q^(2m - 1) + 1)`, then there exists a
Euclidean self-dual linear code `C` of dimension `2 * m` and minimum Hamming distance at least `d`.
-/
theorem exists_isSelfDual_le_hammingMinDist {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m d : ℕ} (hm : 1 ≤ m) (hd1 : 1 ≤ d) (hdn : d ≤ 4 * m)
    (hvol : TauCeti.hammingBallVolume (Fintype.card F) (4 * m) (d - 1) - 1 <
      (Fintype.card F - 1) * (Fintype.card F ^ (2 * m - 1) + 1)) :
    ∃ C : TauCeti.LinearCode F (Fin (4 * m)),
      C.IsSelfDual ∧ Module.finrank F C = 2 * m ∧
      d ≤ (C : Set (Fin (4 * m) → F)).hammingMinDist := by
  by_cases h2 : (2 : F) = 0
  · have : CharP F 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr h2
    have h4m : 2 * (2 * m) = 4 * m := by omega
    obtain ⟨C, hCsd, hCdim, hCdist⟩ := exists_isSelfDual_le_hammingMinDist_of_char_two (F := F)
      (r := 2 * m) (d := d) (by omega) hd1 (by omega) (by rwa [h4m])
    let e : Fin (4 * m) ≃ Fin (2 * (2 * m)) := finCongr h4m.symm
    let φ : (Fin (2 * (2 * m)) → F) ≃ₗ[F] (Fin (4 * m) → F) := LinearEquiv.funCongrLeft F F e
    let C' : TauCeti.LinearCode F (Fin (4 * m)) := C.map φ.toLinearMap
    have hdot : ∀ x y : Fin (2 * (2 * m)) → F, φ x ⬝ᵥ φ y = x ⬝ᵥ y := fun x y ↦ by
      simp only [φ, LinearEquiv.funCongrLeft_apply, dotProduct]
      exact Equiv.sum_comp e (fun i ↦ x i * y i)
    have hC'_sd : C'.IsSelfDual := by
      rw [Submodule.isSelfDual_iff]; ext y; rw [Submodule.mem_euclideanDual]
      simp only [C', Submodule.mem_map, LinearEquiv.coe_toLinearMap]
      refine ⟨fun ⟨x, hxC, hx⟩ z ⟨w, hwC, hw⟩ ↦ ?_, fun hy ↦ ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩⟩
      · subst hx; subst hw; rw [hdot]
        exact (Submodule.isSelfOrthogonal_iff.mp hCsd.isSelfOrthogonal) w hwC x hxC
      · rw [← hCsd.euclideanDual_eq, Submodule.mem_euclideanDual]
        intro w hwC
        have := hy (φ w) ⟨w, hwC, rfl⟩
        rwa [← hdot w (φ.symm y), φ.apply_symm_apply]
    have hC'_dist : d ≤ (C' : Set (Fin (4 * m) → F)).hammingMinDist := by
      have hset : (C' : Set (Fin (4 * m) → F)) = φ '' (C : Set (Fin (2 * (2 * m)) → F)) := by
        ext y; simp [C']
      rw [hset, Set.hammingMinDist_image (f := φ) (fun x _ y _ _ ↦ by
        simp only [hammingDist, φ, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
        exact Finset.card_bij (fun i _ ↦ e i)
          (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ _ _ h ↦ e.injective h)
          (fun j hj ↦ ⟨e.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa [Function.comp_apply] using (Finset.mem_filter.mp hj).2⟩, e.apply_symm_apply j⟩))]
      exact hCdist
    exact ⟨C', hC'_sd, by rw [LinearEquiv.finrank_map_eq φ C, hCdim], hC'_dist⟩
  · exact exists_isSelfDual_le_hammingMinDist_of_two_ne_zero h2 hm hd1 hvol

/-- **Asymptotic Pless–Pierce Gilbert–Varshamov theorem at fixed relative distance**: for any
finite field `F` of size `q` and any `δ ∈ (0, 1 - 1 / q)` with
`Real.qaryEntropy q δ / Real.log q < 1 / 2`, for all sufficiently large `m` there exists a
Euclidean self-dual linear code of length `4 * m`, dimension `2 * m`, and relative minimum Hamming
distance at least `δ`. -/
theorem exists_isSelfDual_relDist_ge_of_qaryEntropy_lt_half {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 - 1 / (Fintype.card F : ℝ))
    (hH : Real.qaryEntropy (Fintype.card F) δ / Real.log (Fintype.card F) < 1 / 2) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → 1 ≤ m →
      ∃ C : TauCeti.LinearCode F (Fin (4 * m)),
        C.IsSelfDual ∧ Module.finrank F C = 2 * m ∧
        δ ≤ ((C : Set (Fin (4 * m) → F)).hammingMinDist : ℝ) / (4 * m : ℝ) := by
  set q := Fintype.card F
  have hq_ge : 2 ≤ q := Fintype.one_lt_card
  have hq_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge
  have hlog_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by linarith)
  have hH' : Real.qaryEntropy q δ < (1 / 2 : ℝ) * Real.log (q : ℝ) := by
    rwa [div_lt_iff₀ hlog_pos] at hH
  set α : ℝ := (1 / 2 : ℝ) * Real.log (q : ℝ) - Real.qaryEntropy q δ
  have hα_pos : 0 < α := sub_pos.mpr hH'
  refine ⟨Nat.ceil (Real.log 2 / (4 * α)) + 1, fun m hmM hm1 ↦ ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  set d : ℕ := Nat.ceil (δ * (4 * (m : ℝ)))
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
    have hle : δ * (4 * (m : ℝ)) ≤ 0 := by simpa [d, h0] using Nat.le_ceil (δ * (4 * (m : ℝ)))
    linarith [mul_pos hδ0 (mul_pos (by norm_num : (0 : ℝ) < 4) hm_pos)]
  have hdn : d ≤ 4 * m := Nat.ceil_le.mpr (by
    have hδ_lt_one : δ < 1 := by
      have : (0 : ℝ) < 1 / (q : ℝ) := by positivity
      linarith
    push_cast; nlinarith)
  have hd_sub_lt : ((d - 1 : ℕ) : ℝ) ≤ δ * ((4 * m : ℕ) : ℝ) := by
    have hceil := Nat.ceil_lt_add_one (a := δ * (4 * (m : ℝ))) (by positivity)
    rw [Nat.cast_sub hd1, Nat.cast_one]; push_cast; linarith
  have hball := hammingBallVolume_le_exp_mul_qaryEntropy hq_ge hδ0 hδ1.le hd_sub_lt
  have hlog2_le : Real.log 2 ≤ ((4 * m : ℕ) : ℝ) * α := by
    have hceil_le : Real.log 2 / (4 * α) ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (Real.log 2 / (4 * α)) ≤ m))
    have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * α)).mp hceil_le
    push_cast; linarith
  have hexp_bound : Real.exp (((4 * m : ℕ) : ℝ) * Real.qaryEntropy q δ) ≤
      (1 / 2 : ℝ) * Real.exp (((4 * m : ℕ) : ℝ) * ((1 / 2 : ℝ) * Real.log (q : ℝ))) := by
    have hsub : ((4 * m : ℕ) : ℝ) * Real.qaryEntropy q δ + Real.log 2 ≤
        ((4 * m : ℕ) : ℝ) * ((1 / 2 : ℝ) * Real.log (q : ℝ)) := by
      have : ((4 * m : ℕ) : ℝ) * α = ((4 * m : ℕ) : ℝ) * ((1 / 2 : ℝ) * Real.log (q : ℝ)) -
          ((4 * m : ℕ) : ℝ) * Real.qaryEntropy q δ := by ring
      linarith
    have hexp := Real.exp_le_exp.mpr hsub
    rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hexp; linarith
  have hrhs_gt : (1 / 2 : ℝ) * Real.exp (((4 * m : ℕ) : ℝ) * ((1 / 2 : ℝ) * Real.log (q : ℝ))) <
      (((q - 1) * (q ^ (2 * m - 1) + 1) : ℕ) : ℝ) := by
    have hpow_exp : Real.exp (((4 * m : ℕ) : ℝ) * ((1 / 2 : ℝ) * Real.log (q : ℝ))) =
        (q : ℝ) ^ (2 * m) := by
      rw [← Real.exp_log (pow_pos (by linarith : (0 : ℝ) < q) (2 * m)), Real.log_pow]
      congr 1; push_cast; ring
    have hq_sub : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    have h2m_pow : (q : ℝ) ^ (2 * m) = (q : ℝ) * (q : ℝ) ^ (2 * m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ 2 * m), pow_succ']
    have hpow_pos : (0 : ℝ) < (q : ℝ) ^ (2 * m - 1) := by positivity
    rw [hpow_exp]; push_cast; rw [hq_sub, h2m_pow]; nlinarith
  have hvol_real : ((TauCeti.hammingBallVolume q (4 * m) (d - 1) - 1 : ℕ) : ℝ) <
      (((q - 1) * (q ^ (2 * m - 1) + 1) : ℕ) : ℝ) := by
    rw [Nat.cast_sub (TauCeti.hammingBallVolume_pos q (4 * m) (d - 1)), Nat.cast_one]; linarith
  obtain ⟨C, hCsd, hCdim, hCdist⟩ :=
    exists_isSelfDual_le_hammingMinDist hm1 hd1 hdn (by exact_mod_cast hvol_real)
  exact ⟨C, hCsd, hCdim, (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (m : ℝ))).mpr
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr hCdist))⟩

/-- **Pless–Pierce (1973) asymptotic Gilbert–Varshamov sequence theorem for self-dual codes**:
over any finite field `F`, there exists a single sequence of Euclidean self-dual linear codes
`C m` of block length `4 * (m + 1)` and dimension `2 * (m + 1)` whose relative minimum distance
eventually exceeds every `δ ∈ (0, 1 - 1 / q)` satisfying `h_q(δ) / log q < 1 / 2`. -/
theorem exists_selfDual_code_seq_gilbertVarshamov (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] :
    ∃ C : (m : ℕ) → TauCeti.LinearCode F (Fin (4 * (m + 1))),
      (∀ m, (C m).IsSelfDual) ∧
      (∀ m, Module.finrank F (C m) = 2 * (m + 1)) ∧
      (∀ δ : ℝ, 0 < δ → δ < 1 - 1 / (Fintype.card F : ℝ) →
        Real.qaryEntropy (Fintype.card F) δ / Real.log (Fintype.card F) < 1 / 2 →
        ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
          δ ≤ ((C m : Set (Fin (4 * (m + 1)) → F)).hammingMinDist : ℝ) / (4 * (m + 1) : ℝ)) := by
  classical
  set q := Fintype.card F
  have hq_ge : 2 ≤ q := Fintype.one_lt_card
  have hbest : ∀ m : ℕ, ∃ C : TauCeti.LinearCode F (Fin (4 * (m + 1))),
      C.IsSelfDual ∧ Module.finrank F C = 2 * (m + 1) ∧
      ∀ C' : TauCeti.LinearCode F (Fin (4 * (m + 1))), C'.IsSelfDual →
        (C' : Set (Fin (4 * (m + 1)) → F)).hammingMinDist ≤
          (C : Set (Fin (4 * (m + 1)) → F)).hammingMinDist := fun m ↦ by
    let SD : Finset (TauCeti.LinearCode F (Fin (4 * (m + 1)))) :=
      Finset.univ.filter fun C ↦ C.IsSelfDual
    have hSD_ne : SD.Nonempty := by
      have hvol : TauCeti.hammingBallVolume q (4 * (m + 1)) (1 - 1) - 1 <
          (q - 1) * (q ^ (2 * (m + 1) - 1) + 1) := by
        simp only [Nat.sub_self, TauCeti.hammingBallVolume_zero_right]
        exact Nat.mul_pos (by omega) (Nat.succ_pos _)
      obtain ⟨C₀, hC₀sd, -, -⟩ := exists_isSelfDual_le_hammingMinDist (F := F) (m := m + 1) (d := 1)
        (Nat.succ_pos m) le_rfl (by omega) hvol
      exact ⟨C₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC₀sd⟩⟩
    obtain ⟨C, hCSD, hmax⟩ := Finset.exists_max_image SD
      (fun D ↦ (D : Set (Fin (4 * (m + 1)) → F)).hammingMinDist) hSD_ne
    have hCsd : C.IsSelfDual := (Finset.mem_filter.mp hCSD).2
    have hCdim : Module.finrank F C = 2 * (m + 1) := by
      have := hCsd.two_mul_finrank_eq_card; rw [Fintype.card_fin] at this; omega
    exact ⟨C, hCsd, hCdim, fun C' hC'sd ↦
      hmax C' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC'sd⟩)⟩
  choose C hCsd hCdim hCmax using hbest
  refine ⟨C, hCsd, hCdim, fun δ hδ0 hδ1 hH ↦ ?_⟩
  obtain ⟨M₀, hM₀⟩ := exists_isSelfDual_relDist_ge_of_qaryEntropy_lt_half hδ0 hδ1 hH
  refine ⟨M₀, fun m hm ↦ ?_⟩
  obtain ⟨C', hC'sd, -, hC'dist⟩ := hM₀ (m + 1) (by omega) (Nat.succ_pos m)
  have hle : ((C' : Set (Fin (4 * (m + 1)) → F)).hammingMinDist : ℝ) ≤
      ((C m : Set (Fin (4 * (m + 1)) → F)).hammingMinDist : ℝ) := by
    exact_mod_cast hCmax m C' hC'sd
  have hC'dist' : δ ≤ ((C' : Set (Fin (4 * (m + 1)) → F)).hammingMinDist : ℝ) /
      (4 * ((m : ℝ) + 1)) := by simpa [Nat.cast_add, Nat.cast_one] using hC'dist
  exact hC'dist'.trans (div_le_div_of_nonneg_right hle (by positivity))

end UnifiedAndAsymptotic

end InformationTheory
