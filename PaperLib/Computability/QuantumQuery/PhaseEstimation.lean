module

public import PaperLib.Computability.QuantumQuery.Adaptive
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Fourier Transform, Grover Rotation Algebra, and Phase-Estimation Kernel

This module provides the domain-agnostic unitary primitives and analytic Dirichlet/Fejér-kernel
estimates underlying Brassard–Høyer–Mosca–Tapp (2000) quantum phase/amplitude estimation and
Grover search inside Heinrich's quantum query model (`QuantumQuery`).

## Main declarations

- `QuantumQuery.qftPhase`, `QuantumQuery.qftUnitary`: discrete Quantum Fourier Transform on
  `EuclideanSpace ℂ (Fin M)` for `M ≥ 1`, with orthogonality `sum_qftPhase_delta`.
- `QuantumQuery.planeRotation`, `QuantumQuery.reflectUnitVec`, `QuantumQuery.phaseFlip`,
  `QuantumQuery.unitaryFromZeroReal`: elementary 2D rotations, Householder reflections, and
  diagonal phase-flip unitaries.
- `QuantumQuery.grover_iterate_pow`: exact 2D invariant-subspace rotation formula for powers of
  the Grover iterate $G = (2|A_0\rangle\langle A_0| - I) S_\chi$.
- `QuantumQuery.bhmt_qpe_prob_ge`: exact $8 / \pi^2$ Dirichlet-kernel lower bound on the
  quantum phase-estimation success probability for arbitrary $M \ge 1$ and $\theta \in [0, \pi/2]$.

## References

* Linjian Ma, Chao Yang, *Low Rank Approximation in Simulations of Quantum Algorithms*,
  arXiv:2104.11396 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace QuantumQuery

/-! ### Discrete Quantum Fourier Transform, rotations, and Householder reflections -/

section UnitaryPrimitives

/-- Phase factor $\exp(2 \pi i a b / M)$ of the $M$-point discrete Quantum Fourier Transform. -/
noncomputable def qftPhase (M : ℕ) (a b : ℤ) : ℂ :=
  Complex.exp (Complex.I * ((2 * Real.pi * (a * b : ℤ) : ℝ) / (M : ℝ)))

theorem qftPhase_def (M : ℕ) (a b : ℤ) :
    qftPhase M a b = Complex.exp (Complex.I * ((2 * Real.pi * (a * b : ℤ) : ℝ) / (M : ℝ))) :=
  rfl

@[simp]
theorem qftPhase_zero_left (M : ℕ) (b : ℤ) : qftPhase M 0 b = 1 := by
  simp [qftPhase_def]

@[simp]
theorem qftPhase_zero_right (M : ℕ) (a : ℤ) : qftPhase M a 0 = 1 := by
  simp [qftPhase_def]

/-- Negating the first index of `qftPhase` conjugates the Fourier phase factor. -/
theorem qftPhase_neg_left (M : ℕ) (a b : ℤ) :
    qftPhase M (-a) b = star (qftPhase M a b) := by
  let θ : ℝ := (2 * Real.pi * (a * b : ℤ)) / (M : ℝ)
  have h1 : Complex.I * ((2 * Real.pi * ((-a) * b : ℤ) : ℝ) / (M : ℝ)) =
      -((θ : ℂ) * Complex.I) := by dsimp only [θ]; push_cast; ring
  have h2 : Complex.I * ((2 * Real.pi * (a * b : ℤ) : ℝ) / (M : ℝ)) =
      (θ : ℂ) * Complex.I := by dsimp only [θ]; push_cast; ring
  dsimp only [qftPhase]
  rw [h1, h2, Complex.star_def, ← Complex.exp_conj]
  congr 1; simp

private lemma sum_qftPhase_orthog {M : ℕ} (hM : 1 ≤ M) (d : ℤ) (hd : ¬ ((M : ℤ) ∣ d)) :
    ∑ k : Fin M, qftPhase M d k.val = 0 := by
  let r : ℂ := Complex.exp (Complex.I * ((2 * Real.pi * (d : ℝ)) / (M : ℝ)))
  have hterm : ∀ k : ℕ, qftPhase M d k = r ^ k := fun k ↦ by
    dsimp only [qftPhase, r]; rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring
  have hr_ne : r ≠ 1 := by
    intro hr1
    have hsin := Complex.norm_exp_I_mul_ofReal_sub_one ((2 * Real.pi * (d : ℝ)) / (M : ℝ))
    rw [show Complex.exp (Complex.I * ↑(2 * Real.pi * (d : ℝ) / (M : ℝ))) = r by
      dsimp [r]; push_cast; rfl, hr1, sub_self, norm_zero] at hsin
    have hsin0 : Real.sin (Real.pi * (d : ℝ) / (M : ℝ)) = 0 := by
      have h2 : ‖2 * Real.sin ((2 * Real.pi * (d : ℝ) / (M : ℝ)) / 2)‖ = 0 := hsin.symm
      rw [norm_eq_zero, mul_eq_zero] at h2
      rcases h2 with h20 | h2s
      · norm_num at h20
      · convert h2s using 2; ring
    rcases Real.sin_eq_zero_iff.mp hsin0 with ⟨m, hm⟩
    have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hdm : (d : ℝ) = (m : ℝ) * (M : ℝ) := by
      have := congrArg (fun x ↦ x * (M : ℝ) / Real.pi) hm
      field_simp [hM_ne, hpi_ne] at this; linarith
    exact hd ⟨m, by exact_mod_cast (by linarith : (d : ℝ) = (M : ℝ) * (m : ℝ))⟩
  have hrM : r ^ M = 1 := by
    dsimp only [r]; rw [← Complex.exp_natCast_mul]
    have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hexp : (M : ℂ) * (Complex.I * ((2 * Real.pi * (d : ℝ)) / (M : ℝ))) =
        (d : ℤ) * (2 * Real.pi * Complex.I) := by
      have hreal : (M : ℝ) * ((2 * Real.pi * (d : ℝ)) / (M : ℝ)) = (d : ℝ) * (2 * Real.pi) := by
        field_simp [hM_ne]
      calc (M : ℂ) * (Complex.I * ((2 * Real.pi * (d : ℝ)) / (M : ℝ)))
          = (((M : ℝ) * ((2 * Real.pi * (d : ℝ)) / (M : ℝ)) : ℝ) : ℂ) * Complex.I := by
              push_cast; ring
        _ = (((d : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by rw [hreal]
        _ = (d : ℤ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ qftPhase M d k) M]
  simp_rw [hterm]; rw [geom_sum_eq hr_ne, hrM, sub_self, zero_div]

/-- Orthogonality of discrete Fourier characters on `Fin M`. -/
theorem sum_qftPhase_delta {M : ℕ} (hM : 1 ≤ M) (j₁ j₂ : Fin M) :
    ∑ k : Fin M, star (qftPhase M j₁.val k.val) * qftPhase M j₂.val k.val =
      if j₁ = j₂ then (M : ℂ) else 0 := by
  have hmerge : ∀ k : Fin M,
      star (qftPhase M j₁.val k.val) * qftPhase M j₂.val k.val =
        qftPhase M ((j₂.val : ℤ) - (j₁.val : ℤ)) k.val := fun k ↦ by
    rw [← qftPhase_neg_left]; dsimp only [qftPhase]
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp_rw [hmerge]
  by_cases h : j₁ = j₂
  · subst h; simp [qftPhase]
  · simp only [h, ↓reduceIte]
    apply sum_qftPhase_orthog hM
    rintro ⟨m, hm⟩
    have hj₁ := j₁.isLt; have hj₂ := j₂.isLt
    have hlt : |(j₂.val : ℤ) - (j₁.val : ℤ)| < M := abs_lt.mpr ⟨by omega, by omega⟩
    rcases eq_or_ne m 0 with rfl | hm0
    · simp only [mul_zero, sub_eq_zero, Nat.cast_inj] at hm; exact h (Fin.ext hm.symm)
    · have hge : (M : ℤ) ≤ |(M : ℤ) * m| := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg M)]
        exact le_mul_of_one_le_right (Nat.cast_nonneg M) (Int.one_le_abs hm0)
      rw [← hm] at hge; linarith

/-- Discrete Quantum Fourier Transform on `EuclideanSpace ℂ (Fin M)` for `M ≥ 1`. -/
noncomputable def qftUnitary {M : ℕ} (hM : 1 ≤ M) :
    EuclideanSpace ℂ (Fin M) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin M) := by
  let scale : ℝ := (Real.sqrt M)⁻¹
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hscale_sq : ((scale : ℂ) * (scale : ℂ)) * (M : ℂ) = 1 := by
    have hreal : scale * scale * (M : ℝ) = 1 := by
      dsimp only [scale]
      rw [← mul_inv, Real.mul_self_sqrt (le_of_lt hM_pos), inv_mul_cancel₀ (ne_of_gt hM_pos)]
    exact_mod_cast hreal
  have hsymm_phase : ∀ a b : ℤ, qftPhase M a b = qftPhase M b a :=
    fun a b ↦ by dsimp only [qftPhase]; rw [mul_comm a b]
  let fwd : EuclideanSpace ℂ (Fin M) →ₗ[ℂ] EuclideanSpace ℂ (Fin M) :=
    { toFun := fun v ↦ WithLp.toLp 2
        (fun y ↦ (scale : ℂ) * ∑ j : Fin M, qftPhase M j.val y.val * v.ofLp j)
      map_add' := fun v w ↦ by ext y; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        ext y; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring }
  let bwd : EuclideanSpace ℂ (Fin M) →ₗ[ℂ] EuclideanSpace ℂ (Fin M) :=
    { toFun := fun v ↦ WithLp.toLp 2
        (fun j ↦ (scale : ℂ) * ∑ y : Fin M, star (qftPhase M j.val y.val) * v.ofLp y)
      map_add' := fun v w ↦ by ext j; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        ext j; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ ↦ by ring }
  have hleft : Function.LeftInverse bwd fwd := fun v ↦ by
    ext j; simp only [fwd, bwd, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
    have hsum : (∑ y : Fin M, star (qftPhase M j.val y.val) *
        ((scale : ℂ) * ∑ k : Fin M, qftPhase M k.val y.val * v.ofLp k)) =
        (scale : ℂ) * ∑ k : Fin M,
          (∑ y : Fin M, star (qftPhase M j.val y.val) * qftPhase M k.val y.val) * v.ofLp k := by
      calc _ = ∑ y : Fin M, ∑ k : Fin M,
            (scale : ℂ) * ((star (qftPhase M j.val y.val) * qftPhase M k.val y.val) * v.ofLp k) :=
          Finset.sum_congr rfl fun y _ ↦ by
            rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
        _ = ∑ k : Fin M, ∑ y : Fin M, _ := Finset.sum_comm
        _ = _ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [Finset.sum_mul, Finset.mul_sum]
    rw [hsum]; simp_rw [sum_qftPhase_delta hM j]; simp [← mul_assoc, hscale_sq]
  have hright : Function.RightInverse bwd fwd := fun v ↦ by
    ext y; simp only [fwd, bwd, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
    have hsum : (∑ j : Fin M, qftPhase M j.val y.val *
        ((scale : ℂ) * ∑ z : Fin M, star (qftPhase M j.val z.val) * v.ofLp z)) =
        (scale : ℂ) * ∑ z : Fin M,
          (∑ j : Fin M, star (qftPhase M z.val j.val) * qftPhase M y.val j.val) * v.ofLp z := by
      calc _ = ∑ j : Fin M, ∑ z : Fin M,
            (scale : ℂ) * ((star (qftPhase M z.val j.val) * qftPhase M y.val j.val) * v.ofLp z) :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun z _ ↦ by
              rw [hsymm_phase j.val y.val, hsymm_phase j.val z.val]; ring
        _ = ∑ z : Fin M, ∑ j : Fin M, _ := Finset.sum_comm
        _ = _ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun z _ ↦ by rw [Finset.sum_mul, Finset.mul_sum]
    rw [hsum]; simp_rw [sum_qftPhase_delta hM _ y]; simp [← mul_assoc, hscale_sq]
  refine LinearEquiv.isometryOfInner (LinearEquiv.mk fwd bwd hleft hright) fun u v ↦ ?_
  simp only [LinearEquiv.coe_mk, fwd, LinearMap.coe_mk, AddHom.coe_mk, PiLp.inner_apply,
    RCLike.inner_apply]
  have hstar_scale : (starRingEnd ℂ) (scale : ℂ) = (scale : ℂ) := Complex.conj_ofReal scale
  have hexpand :
      (∑ y : Fin M,
        ((scale : ℂ) * ∑ k : Fin M, qftPhase M k.val y.val * v.ofLp k) *
          (starRingEnd ℂ) ((scale : ℂ) * ∑ j : Fin M, qftPhase M j.val y.val * u.ofLp j)) =
      ∑ j : Fin M, ∑ k : Fin M,
        (((scale : ℂ) * (scale : ℂ)) *
          ∑ y : Fin M, star (qftPhase M j.val y.val) * qftPhase M k.val y.val) *
          (v.ofLp k * (starRingEnd ℂ) (u.ofLp j)) := by
    calc _ = ∑ y : Fin M, ∑ j : Fin M, ∑ k : Fin M,
          ((scale : ℂ) * (scale : ℂ)) *
            (star (qftPhase M j.val y.val) * qftPhase M k.val y.val) *
            (v.ofLp k * (starRingEnd ℂ) (u.ofLp j)) := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [map_mul, hstar_scale, map_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [map_mul, Complex.star_def]; ring
      _ = ∑ j : Fin M, ∑ y : Fin M, ∑ k : Fin M, _ := Finset.sum_comm
      _ = ∑ j : Fin M, ∑ k : Fin M, ∑ y : Fin M, _ :=
        Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
        rw [Finset.mul_sum, Finset.sum_mul]
  rw [hexpand]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [sum_qftPhase_delta hM j]; simp [hscale_sq]

theorem qftUnitary_apply {M : ℕ} (hM : 1 ≤ M)
    (v : EuclideanSpace ℂ (Fin M)) (y : Fin M) :
    (qftUnitary hM v).ofLp y =
      (((Real.sqrt M)⁻¹ : ℝ) : ℂ) * ∑ j : Fin M, qftPhase M j.val y.val * v.ofLp j := rfl

theorem qftUnitary_symm_apply {M : ℕ} (hM : 1 ≤ M)
    (v : EuclideanSpace ℂ (Fin M)) (y : Fin M) :
    ((qftUnitary hM).symm v).ofLp y =
      (((Real.sqrt M)⁻¹ : ℝ) : ℂ) * ∑ j : Fin M, star (qftPhase M y.val j.val) * v.ofLp j := rfl

@[simp]
theorem qftUnitary_single_zero {M : ℕ} (hM : 1 ≤ M) (y : Fin M) :
    (qftUnitary hM (EuclideanSpace.single ⟨0, hM⟩ 1)).ofLp y = (((Real.sqrt M)⁻¹ : ℝ) : ℂ) := by
  change (((Real.sqrt M)⁻¹ : ℝ) : ℂ) * ∑ j : Fin M,
    qftPhase M j.val y.val * (EuclideanSpace.single ⟨0, hM⟩ (1 : ℂ)).ofLp j = _
  simp [qftPhase]

/-- 2D plane rotation unitary on `EuclideanSpace ℂ (Fin 2)` by real angle `φ`, sending
`|0⟩ ↦ cos φ |0⟩ + sin φ |1⟩` and `|1⟩ ↦ -sin φ |0⟩ + cos φ |1⟩`. -/
noncomputable def planeRotation (φ : ℝ) :
    EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2) := by
  let rot (θ : ℝ) : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    { toFun := fun v ↦ WithLp.toLp 2 fun b ↦
        if b = 0 then (Real.cos θ : ℂ) * v.ofLp 0 - (Real.sin θ : ℂ) * v.ofLp 1
        else (Real.sin θ : ℂ) * v.ofLp 0 + (Real.cos θ : ℂ) * v.ofLp 1
      map_add' := fun v w ↦ by ext b; fin_cases b <;> simp <;> ring
      map_smul' := fun c v ↦ by ext b; fin_cases b <;> simp <;> ring }
  have htrig : (Real.cos φ : ℂ) ^ 2 + (Real.sin φ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq φ
  have hinv : ∀ s : ℝ, (Real.cos s : ℂ) ^ 2 + (Real.sin s : ℂ) ^ 2 = 1 →
      Function.LeftInverse (rot (-s)) (rot s) := fun s hs v ↦ by
    ext b; fin_cases b <;>
      simp only [rot, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, Fin.zero_eta,
        Fin.isValue, ↓reduceIte, Fin.mk_one, one_ne_zero, Real.cos_neg, Real.sin_neg,
        Complex.ofReal_neg]
    · calc _ = ((Real.cos s : ℂ) ^ 2 + (Real.sin s : ℂ) ^ 2) * v.ofLp 0 := by ring
        _ = v.ofLp 0 := by rw [hs, one_mul]
    · calc _ = ((Real.cos s : ℂ) ^ 2 + (Real.sin s : ℂ) ^ 2) * v.ofLp 1 := by ring
        _ = v.ofLp 1 := by rw [hs, one_mul]
  have hright : Function.RightInverse (rot (-φ)) (rot φ) := fun v ↦ by
    have h := hinv (-φ) (by simp [Real.cos_neg, Real.sin_neg]) v
    simpa [neg_neg] using h
  refine LinearEquiv.isometryOfInner
    (LinearEquiv.mk (rot φ) (rot (-φ)) (hinv φ htrig) hright) fun u v ↦ ?_
  simp only [LinearEquiv.coe_mk, rot, LinearMap.coe_mk, AddHom.coe_mk, PiLp.inner_apply,
    RCLike.inner_apply, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero,
    map_sub, map_add, map_mul, Complex.conj_ofReal]
  calc _ = ((Real.cos φ : ℂ) ^ 2 + (Real.sin φ : ℂ) ^ 2) *
          (v.ofLp 0 * (starRingEnd ℂ) (u.ofLp 0) + v.ofLp 1 * (starRingEnd ℂ) (u.ofLp 1)) := by
        ring
    _ = _ := by rw [htrig, one_mul]

@[simp]
theorem planeRotation_single_zero (φ : ℝ) :
    planeRotation φ (EuclideanSpace.single 0 1) =
      (Real.cos φ : ℂ) • EuclideanSpace.single 0 1 +
        (Real.sin φ : ℂ) • EuclideanSpace.single 1 1 := by
  ext b; fin_cases b <;>
    simp [planeRotation, EuclideanSpace.single]

/-- Householder reflection $2 |u\rangle\langle u| - I$ around a unit vector `u` in a complex
Hilbert space. -/
noncomputable def reflectUnitVec {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u : H) (hu : ‖u‖ = 1) : H ≃ₗᵢ[ℂ] H := by
  have huu : inner ℂ u u = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, hu, RCLike.ofReal_one, one_pow]
  let ref : H →ₗ[ℂ] H :=
    { toFun := fun v ↦ (2 * inner ℂ u v) • u - v
      map_add' := fun v w ↦ by rw [inner_add_right, mul_add, add_smul]; abel
      map_smul' := fun c v ↦ by
        rw [inner_smul_right, RingHom.id_apply, smul_sub, smul_smul]; congr 2; ring }
  have hinv : Function.LeftInverse ref ref := fun v ↦ by
    dsimp only [ref, LinearMap.coe_mk, AddHom.coe_mk]
    rw [inner_sub_right, inner_smul_right, huu, mul_one,
      show 2 * (2 * inner ℂ u v - inner ℂ u v) = 2 * inner ℂ u v by ring]; abel
  refine LinearEquiv.isometryOfInner (LinearEquiv.mk ref ref hinv hinv) fun x y ↦ ?_
  dsimp only [LinearEquiv.coe_mk, ref, LinearMap.coe_mk, AddHom.coe_mk]
  rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right, huu, mul_one, ← inner_conj_symm x u]
  simp only [map_mul, map_ofNat]; ring

theorem reflectUnitVec_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u : H) (hu : ‖u‖ = 1) (v : H) :
    reflectUnitVec u hu v = (2 * inner ℂ u v) • u - v := rfl

@[simp]
theorem reflectUnitVec_self {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u : H) (hu : ‖u‖ = 1) : reflectUnitVec u hu u = u := by
  have huu : inner ℂ u u = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, hu, RCLike.ofReal_one, one_pow]
  rw [reflectUnitVec_apply, huu, mul_one, two_smul, add_sub_cancel_right]

/-- A Householder reflection `reflectUnitVec u hu` negates any vector orthogonal to `u`. -/
theorem reflectUnitVec_orthog {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u : H) (hu : ‖u‖ = 1) {v : H} (huv : inner ℂ u v = 0) :
    reflectUnitVec u hu v = -v := by
  rw [reflectUnitVec_apply, huv, mul_zero, zero_smul, zero_sub]

/-- Conjugating `reflectUnitVec u hu` by a linear isometry equivalence `A` reflects around `A u`. -/
theorem reflectUnitVec_conj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H ≃ₗᵢ[ℂ] H) (u : H) (hu : ‖u‖ = 1) :
    (A.symm.trans (reflectUnitVec u hu)).trans A =
      reflectUnitVec (A u) (by rw [LinearIsometryEquiv.norm_map, hu]) := by
  ext v
  simp only [LinearIsometryEquiv.trans_apply, reflectUnitVec_apply, map_sub, map_smul,
    LinearIsometryEquiv.apply_symm_apply]
  have hinner : inner ℂ u (A.symm v) = inner ℂ (A u) v := by
    calc inner ℂ u (A.symm v) = inner ℂ (A u) (A (A.symm v)) := (A.inner_map_map _ _).symm
      _ = inner ℂ (A u) v := by rw [LinearIsometryEquiv.apply_symm_apply]
  rw [hinner]

private lemma norm_sq_smul_add_smul_of_orthonormal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {u v : H} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : inner ℂ u v = 0)
    (x y : ℂ) : ‖x • u + y • v‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  have hvu : inner ℂ v u = 0 := by rw [← inner_conj_symm, huv, map_zero]
  have h1 : (inner ℂ (x • u + y • v) (x • u + y • v) : ℂ) = ((‖x‖ ^ 2 + ‖y‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hu, hv, huv, hvu]
    simp only [RCLike.ofReal_one, one_pow, mul_one, mul_zero, add_zero, zero_add]
    rw [Complex.conj_mul', Complex.conj_mul']; push_cast; ring
  have hr := congrArg Complex.re h1
  rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
    Complex.ofReal_re, Complex.ofReal_re] at hr
  exact hr

/-- Abstract 2D Grover rotation step: if `ψ₀ ⊥ ψ₁` are unit vectors with
`A₀ = cos θ • ψ₀ + sin θ • ψ₁`, `Sχ` fixes `ψ₀` and negates `ψ₁`, and `R = reflectUnitVec A₀`,
then `G = R ∘ Sχ` maps `A₀` to `cos((2j+1)θ) • ψ₀ + sin((2j+1)θ) • ψ₁` after `j` iterations. -/
theorem grover_iterate_pow {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ψ₀ ψ₁ : H) (θ : ℝ) (h00 : ‖ψ₀‖ = 1) (h11 : ‖ψ₁‖ = 1) (h01 : inner ℂ ψ₀ ψ₁ = 0)
    (Sχ : H ≃ₗᵢ[ℂ] H) (hS0 : Sχ ψ₀ = ψ₀) (hS1 : Sχ ψ₁ = -ψ₁) :
    let a0 : H := (Real.cos θ : ℂ) • ψ₀ + (Real.sin θ : ℂ) • ψ₁
    have ha0 : ‖a0‖ = 1 := by
      have hsq : ‖a0‖ ^ 2 = 1 := by
        rw [norm_sq_smul_add_smul_of_orthonormal h00 h11 h01, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
        exact Real.cos_sq_add_sin_sq θ
      nlinarith [norm_nonneg a0]
    let G : H ≃ₗᵢ[ℂ] H := Sχ.trans (reflectUnitVec a0 ha0)
    ∀ j : ℕ, (G ^ j) a0 =
      (Real.cos ((2 * j + 1 : ℝ) * θ) : ℂ) • ψ₀ +
        (Real.sin ((2 * j + 1 : ℝ) * θ) : ℂ) • ψ₁ := by
  intro a0 ha0 G j
  have h10 : inner ℂ ψ₁ ψ₀ = 0 := by rw [← inner_conj_symm, h01, map_zero]
  have hstep : ∀ φ : ℝ,
      G ((Real.cos φ : ℂ) • ψ₀ + (Real.sin φ : ℂ) • ψ₁) =
        (Real.cos (φ + 2 * θ) : ℂ) • ψ₀ + (Real.sin (φ + 2 * θ) : ℂ) • ψ₁ := fun φ ↦ by
    have hS : Sχ ((Real.cos φ : ℂ) • ψ₀ + (Real.sin φ : ℂ) • ψ₁) =
        (Real.cos φ : ℂ) • ψ₀ - (Real.sin φ : ℂ) • ψ₁ := by
      rw [map_add, map_smul, map_smul, hS0, hS1, smul_neg, sub_eq_add_neg]
    have hinner : inner ℂ a0 ((Real.cos φ : ℂ) • ψ₀ - (Real.sin φ : ℂ) • ψ₁) =
        (Real.cos (φ + θ) : ℂ) := by
      dsimp only [a0]
      rw [inner_sub_right, inner_add_left, inner_add_left, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, inner_smul_left,
        inner_smul_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, h00, h11,
        h01, h10]
      simp only [Complex.conj_ofReal, RCLike.ofReal_one, one_pow, mul_one, mul_zero, add_zero,
        zero_add, Real.cos_add]
      push_cast; ring
    change reflectUnitVec a0 ha0 (Sχ _) = _
    rw [hS, reflectUnitVec_apply, hinner]; dsimp only [a0]
    have hc : 2 * Real.cos (φ + θ) * Real.cos θ - Real.cos φ = Real.cos (φ + 2 * θ) := by
      have h1 := Real.cos_add (φ + θ) θ; have h2 := Real.cos_sub (φ + θ) θ
      rw [show φ + θ + θ = φ + 2 * θ by ring] at h1
      rw [show φ + θ - θ = φ by ring] at h2; linarith
    have hs : 2 * Real.cos (φ + θ) * Real.sin θ + Real.sin φ = Real.sin (φ + 2 * θ) := by
      have h1 := Real.sin_add (φ + θ) θ; have h2 := Real.sin_sub (φ + θ) θ
      rw [show φ + θ + θ = φ + 2 * θ by ring] at h1
      rw [show φ + θ - θ = φ by ring] at h2; linarith
    have hcC : (2 * (Real.cos (φ + θ) : ℂ) * (Real.cos θ : ℂ) - (Real.cos φ : ℂ)) =
        (Real.cos (φ + 2 * θ) : ℂ) := by exact_mod_cast hc
    have hsC : (2 * (Real.cos (φ + θ) : ℂ) * (Real.sin θ : ℂ) + (Real.sin φ : ℂ)) =
        (Real.sin (φ + 2 * θ) : ℂ) := by exact_mod_cast hs
    rw [smul_add, smul_smul, smul_smul, ← hcC, ← hsC, sub_smul, add_smul]; abel
  induction j with
  | zero => simp [a0]
  | succ k ih =>
    have hpow : (G ^ (k + 1)) a0 = G ((G ^ k) a0) := by rw [pow_succ']; rfl
    rw [hpow, ih, hstep]
    have harg : (2 * (k : ℝ) + 1) * θ + 2 * θ = (2 * ((k + 1 : ℕ) : ℝ) + 1) * θ := by
      push_cast; ring
    rw [harg]

/-- Abstract QPE Fourier-slice norm-squared identity for 2D Grover rotation: if `a0 = v0 + v1` is
a unit vector with `v0 ⊥ v1`, `Sχ v0 = v0`, `Sχ v1 = -v1`, `‖v1‖² = a` (`0 ≤ a ≤ 1`), and
`G = Sχ.trans (reflectUnitVec a0 ha0)`, then for any `M ≥ 1` and `y : Fin M`, the inverse-QFT
Fourier combination `M⁻¹ • ∑ j : Fin M, star (qftPhase M y j) • (G ^ j) a0` has squared norm equal
to the symmetrized Dirichlet kernel at `θ = arcsin √a`. -/
theorem grover_qpe_slice_norm_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (a0 v0 v1 : H) (ha0 : ‖a0‖ = 1) (hsplit : a0 = v0 + v1) (horth : inner ℂ v0 v1 = 0)
    (Sχ : H ≃ₗᵢ[ℂ] H) (hS0 : Sχ v0 = v0) (hS1 : Sχ v1 = -v1)
    {a : ℝ} (ha_nn : 0 ≤ a) (ha_le : a ≤ 1) (hv1 : ‖v1‖ ^ 2 = a)
    {M : ℕ} (hM : 1 ≤ M) (y : Fin M) :
    let G : H ≃ₗᵢ[ℂ] H := Sχ.trans (reflectUnitVec a0 ha0)
    let θ : ℝ := Real.arcsin (Real.sqrt a)
    ‖((M : ℝ)⁻¹ : ℂ) • ∑ j : Fin M, star (qftPhase M y.val j.val) • (G ^ j.val) a0‖ ^ 2 =
      (1 / 2) * ((M : ℝ)⁻¹ ^ 2 * ‖∑ j : Fin M,
        Complex.exp (Complex.I * (2 * (j.val : ℝ) * θ)) * star (qftPhase M y.val j.val)‖ ^ 2 +
        (M : ℝ)⁻¹ ^ 2 * ‖∑ j : Fin M,
          Complex.exp (Complex.I * (2 * (-1 : ℝ) * (j.val : ℝ) * θ)) *
            star (qftPhase M y.val j.val)‖ ^ 2) := by
  intro G θ
  have hM_posR : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hnorm_invM : ‖((M : ℝ)⁻¹ : ℂ)‖ = (M : ℝ)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hM_posR)]
  let sliceY : H := ((M : ℝ)⁻¹ : ℂ) • ∑ j : Fin M, star (qftPhase M y.val j.val) • (G ^ j.val) a0
  change ‖sliceY‖ ^ 2 = _
  have hv0_norm_sq : ‖v0‖ ^ 2 = 1 - a := by
    have hpyth : ‖a0‖ ^ 2 = ‖v0‖ ^ 2 + ‖v1‖ ^ 2 := by
      have horth' : inner ℂ v1 v0 = 0 := by rw [← inner_conj_symm, horth, map_zero]
      have h : (inner ℂ a0 a0 : ℂ) = (inner ℂ v0 v0 : ℂ) + (inner ℂ v1 v1 : ℂ) := by
        rw [hsplit, inner_add_left, inner_add_right, inner_add_right, horth, horth']; ring
      have hr := congrArg Complex.re h
      simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
        Complex.add_re, Complex.ofReal_re] at hr
      exact hr
    rw [ha0, one_pow, hv1] at hpyth; linarith
  have hθ_sin : Real.sin θ = Real.sqrt a :=
    Real.sin_arcsin (by linarith [Real.sqrt_nonneg a]) (Real.sqrt_le_one.mpr ha_le)
  have hθ_cos : Real.cos θ = Real.sqrt (1 - a) := by
    dsimp only [θ]; rw [Real.cos_arcsin, Real.sq_sqrt ha_nn]
  by_cases ha0_eq : a = 0
  · have hθz : θ = 0 := by dsimp only [θ]; rw [ha0_eq, Real.sqrt_zero, Real.arcsin_zero]
    have hv1z : v1 = 0 := norm_eq_zero.mp (by rw [ha0_eq] at hv1; nlinarith [norm_nonneg v1])
    have hSa0 : Sχ a0 = a0 := by rw [hsplit, hv1z, add_zero, hS0]
    have hGfa0 : G a0 = a0 := by
      dsimp only [G]; rw [LinearIsometryEquiv.trans_apply, hSa0, reflectUnitVec_self]
    have hGfpow : ∀ r : ℕ, (G ^ r) a0 = a0 := by
      intro r; induction r with
      | zero => rfl
      | succ s ih => rw [pow_succ']; change G ((G ^ s) a0) = a0; rw [ih, hGfa0]
    have hslice : sliceY =
        (((M : ℝ)⁻¹ : ℂ) * ∑ j : Fin M, star (qftPhase M y.val j.val)) • a0 := by
      dsimp only [sliceY]; simp_rw [hGfpow, ← Finset.sum_smul, smul_smul]
    rw [hslice, norm_smul, ha0, mul_one, norm_mul, hnorm_invM, mul_pow, hθz]
    simp only [mul_zero, Complex.ofReal_zero, Complex.exp_zero, one_mul]; ring
  · by_cases ha1_eq : a = 1
    · have hθpi : θ = Real.pi / 2 := by dsimp only [θ]; rw [ha1_eq, Real.sqrt_one, Real.arcsin_one]
      have hv0z : v0 = 0 :=
        norm_eq_zero.mp (by rw [ha1_eq, sub_self] at hv0_norm_sq; nlinarith [norm_nonneg v0])
      have hSa0 : Sχ a0 = -a0 := by rw [hsplit, hv0z, zero_add, hS1]
      have hGfa0 : G a0 = -a0 := by
        dsimp only [G]; rw [LinearIsometryEquiv.trans_apply, hSa0, map_neg, reflectUnitVec_self]
      have hGfpow : ∀ r : ℕ, (G ^ r) a0 = ((-1 : ℂ) ^ r) • a0 := by
        intro r; induction r with
        | zero => simp
        | succ s ih =>
          rw [pow_succ']; change G ((G ^ s) a0) = _
          rw [ih, map_smul, hGfa0, smul_neg, pow_succ', neg_one_mul, neg_smul]
      have hexp_pos : ∀ j : Fin M,
          Complex.exp (Complex.I * (2 * (j.val : ℝ) * ((Real.pi / 2 : ℝ) : ℂ))) =
            (-1 : ℂ) ^ j.val :=
        fun j ↦ by
          rw [show Complex.I * (2 * (j.val : ℝ) * ((Real.pi / 2 : ℝ) : ℂ)) =
              (j.val : ℂ) * (Real.pi * Complex.I) by push_cast; ring,
            Complex.exp_natCast_mul, Complex.exp_pi_mul_I]
      have hexp_neg : ∀ j : Fin M,
          Complex.exp (Complex.I * (2 * (-1 : ℝ) * (j.val : ℝ) * ((Real.pi / 2 : ℝ) : ℂ))) =
            (-1 : ℂ) ^ j.val :=
        fun j ↦ by
          rw [show Complex.I * (2 * (-1 : ℝ) * (j.val : ℝ) * ((Real.pi / 2 : ℝ) : ℂ)) =
              (j.val : ℂ) * (-(Real.pi * Complex.I)) by push_cast; ring,
            Complex.exp_natCast_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
      have hslice : sliceY =
          (((M : ℝ)⁻¹ : ℂ) *
            ∑ j : Fin M, ((-1 : ℂ) ^ j.val) * star (qftPhase M y.val j.val)) • a0 := by
        dsimp only [sliceY]
        have hterm : ∀ j : Fin M, star (qftPhase M y.val j.val) • (G ^ j.val) a0 =
            (((-1 : ℂ) ^ j.val) * star (qftPhase M y.val j.val)) • a0 := fun j ↦ by
          rw [hGfpow, smul_smul, mul_comm]
        simp_rw [hterm, ← Finset.sum_smul, smul_smul]
      rw [hslice, norm_smul, ha0, mul_one, norm_mul, hnorm_invM, mul_pow, hθpi]
      simp_rw [hexp_pos, hexp_neg]; ring
    · have ha_pos : 0 < a := lt_of_le_of_ne ha_nn (Ne.symm ha0_eq)
      have ha_lt1 : a < 1 := lt_of_le_of_ne ha_le ha1_eq
      have hv0_norm : ‖v0‖ = Real.sqrt (1 - a) := by
        have := Real.sqrt_sq (norm_nonneg v0); rw [hv0_norm_sq] at this; exact this.symm
      have hv1_norm : ‖v1‖ = Real.sqrt a := by
        have := Real.sqrt_sq (norm_nonneg v1); rw [hv1] at this; exact this.symm
      have hc_pos : 0 < Real.sqrt (1 - a) := Real.sqrt_pos.mpr (by linarith)
      have hs_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha_pos
      let ψ₀ : H := (((Real.sqrt (1 - a))⁻¹ : ℝ) : ℂ) • v0
      let ψ₁ : H := (((Real.sqrt a)⁻¹ : ℝ) : ℂ) • v1
      have hψ0_norm : ‖ψ₀‖ = 1 := by
        dsimp only [ψ₀]; rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          hv0_norm, inv_mul_cancel₀ (ne_of_gt hc_pos)]
      have hψ1_norm : ‖ψ₁‖ = 1 := by
        dsimp only [ψ₁]; rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          hv1_norm, inv_mul_cancel₀ (ne_of_gt hs_pos)]
      have hψ01_orth : inner ℂ ψ₀ ψ₁ = 0 := by
        dsimp only [ψ₀, ψ₁]; rw [inner_smul_left, inner_smul_right, horth, mul_zero, mul_zero]
      have hψ0_Sχ : Sχ ψ₀ = ψ₀ := by dsimp only [ψ₀]; rw [map_smul, hS0]
      have hψ1_Sχ : Sχ ψ₁ = -ψ₁ := by dsimp only [ψ₁]; rw [map_smul, hS1, smul_neg]
      have ha0_eq_comb : a0 = (Real.cos θ : ℂ) • ψ₀ + (Real.sin θ : ℂ) • ψ₁ := by
        dsimp only [ψ₀, ψ₁]
        rw [hθ_cos, hθ_sin, smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
          mul_inv_cancel₀ (ne_of_gt hc_pos), mul_inv_cancel₀ (ne_of_gt hs_pos),
          Complex.ofReal_one, one_smul, one_smul, ← hsplit]
      have hGpow : ∀ j : ℕ, (G ^ j) a0 =
          (Real.cos ((2 * j + 1 : ℝ) * θ) : ℂ) • ψ₀ +
            (Real.sin ((2 * j + 1 : ℝ) * θ) : ℂ) • ψ₁ := by
        have hgrover := grover_iterate_pow ψ₀ ψ₁ θ hψ0_norm hψ1_norm hψ01_orth Sχ hψ0_Sχ hψ1_Sχ
        dsimp only at hgrover
        let a0' : H := (Real.cos θ : ℂ) • ψ₀ + (Real.sin θ : ℂ) • ψ₁
        have ha0' : ‖a0'‖ = 1 := by dsimp only [a0']; rw [← ha0_eq_comb]; exact ha0
        have hG_match : G = Sχ.trans (reflectUnitVec a0' ha0') := by
          dsimp only [G]; congr 1; ext v; simp [reflectUnitVec_apply, a0', ha0_eq_comb]
        intro j
        calc (G ^ j) a0 = (Sχ.trans (reflectUnitVec a0' ha0') ^ j) a0 := by rw [hG_match]
          _ = (Sχ.trans (reflectUnitVec a0' ha0') ^ j) a0' := congrArg _ ha0_eq_comb
          _ = _ := hgrover j
      let e_p (j : Fin M) : ℂ := Complex.exp (Complex.I * (2 * (j.val : ℝ) * θ))
      let e_n (j : Fin M) : ℂ := Complex.exp (Complex.I * (2 * (-1 : ℝ) * (j.val : ℝ) * θ))
      let S_pos : ℂ := ∑ j : Fin M, e_p j * star (qftPhase M y.val j.val)
      let S_neg : ℂ := ∑ j : Fin M, e_n j * star (qftPhase M y.val j.val)
      let s2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
      have hs2_sq : s2 * s2 = (2 : ℂ)⁻¹ := by
        dsimp only [s2]
        rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
      have hs2_norm_sq : ‖s2‖ ^ 2 = 2⁻¹ := by
        dsimp only [s2]
        rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      let c_pos : ℂ := ((M : ℝ)⁻¹ : ℂ) * s2 * Complex.exp (Complex.I * (θ : ℂ)) * S_pos
      let c_neg : ℂ := ((M : ℝ)⁻¹ : ℂ) * s2 * Complex.exp (-(Complex.I * (θ : ℂ))) * S_neg
      let c0 : ℂ := s2 * (c_pos + c_neg)
      let c1 : ℂ := s2 * Complex.I * (c_neg - c_pos)
      have hslice_ψ : sliceY = c0 • ψ₀ + c1 • ψ₁ := by
        dsimp only [sliceY]
        have hterm : ∀ j : Fin M,
            (G ^ j.val) a0 =
              ((2 : ℂ)⁻¹ * (Complex.exp (Complex.I * (θ : ℂ)) * e_p j +
                Complex.exp (-(Complex.I * (θ : ℂ))) * e_n j)) • ψ₀ +
              ((2 : ℂ)⁻¹ * Complex.I * (Complex.exp (-(Complex.I * (θ : ℂ))) * e_n j -
                Complex.exp (Complex.I * (θ : ℂ)) * e_p j)) • ψ₁ := fun j ↦ by
          rw [hGpow j.val]
          let α : ℝ := (2 * (j.val : ℝ) + 1) * θ
          have hp : Complex.exp (Complex.I * (θ : ℂ)) * e_p j =
              Complex.exp ((α : ℂ) * Complex.I) := by
            dsimp only [e_p, α]; rw [← Complex.exp_add]; congr 1; push_cast; ring
          have hm : Complex.exp (-(Complex.I * (θ : ℂ))) * e_n j =
              Complex.exp (-((α : ℂ) * Complex.I)) := by
            dsimp only [e_n, α]; rw [← Complex.exp_add]; congr 1; push_cast; ring
          rw [hp, hm]
          congr 2
          · change (Real.cos α : ℂ) = _
            rw [Complex.ofReal_cos, Complex.cos,
              show -(α : ℂ) * Complex.I = -((α : ℂ) * Complex.I) by ring]
            ring
          · change (Real.sin α : ℂ) = _
            rw [Complex.ofReal_sin, Complex.sin, show -(α : ℂ) * Complex.I = -((α : ℂ) * Complex.I)
              by ring]
            ring
        simp_rw [hterm, smul_add, Finset.sum_add_distrib, smul_add, smul_smul, ← Finset.sum_smul,
          smul_smul]
        congr 2
        · dsimp only [c0, c_pos, c_neg, S_pos, S_neg]
          rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
            Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← hs2_sq]; ring
        · dsimp only [c1, c_pos, c_neg, S_pos, S_neg]
          rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
            Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← hs2_sq]; ring
      have hpyth01 : ‖sliceY‖ ^ 2 = ‖c0‖ ^ 2 + ‖c1‖ ^ 2 := by
        rw [hslice_ψ]
        exact norm_sq_smul_add_smul_of_orthonormal hψ0_norm hψ1_norm hψ01_orth c0 c1
      have hpara : ‖c0‖ ^ 2 + ‖c1‖ ^ 2 = ‖c_pos‖ ^ 2 + ‖c_neg‖ ^ 2 := by
        dsimp only [c0, c1]
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, mul_pow, mul_pow, hs2_norm_sq,
          norm_sub_rev c_neg c_pos, ← mul_add]
        simp only [Complex.sq_norm, Complex.normSq_add, Complex.normSq_sub]; ring
      have hnorm_pos : ‖c_pos‖ ^ 2 = (1 / 2) * ((M : ℝ)⁻¹ ^ 2 * ‖S_pos‖ ^ 2) := by
        dsimp only [c_pos]
        have hexp1 : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
          rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
        rw [norm_mul, norm_mul, norm_mul, hexp1, mul_one, hnorm_invM, mul_pow, mul_pow,
          hs2_norm_sq]; ring
      have hnorm_neg : ‖c_neg‖ ^ 2 = (1 / 2) * ((M : ℝ)⁻¹ ^ 2 * ‖S_neg‖ ^ 2) := by
        dsimp only [c_neg]
        have hexp1 : ‖Complex.exp (-(Complex.I * (θ : ℂ)))‖ = 1 := by
          rw [show -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
        rw [norm_mul, norm_mul, norm_mul, hexp1, mul_one, hnorm_invM, mul_pow, mul_pow,
          hs2_norm_sq]; ring
      rw [hpyth01, hpara, hnorm_pos, hnorm_neg]; dsimp only [S_pos, S_neg, e_p, e_n]; ring

/-- Sign-flipping diagonal unitary on `EuclideanSpace ℂ α` negating coordinates satisfying `p`. -/
noncomputable def phaseFlip {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α where
  toFun v := WithLp.toLp 2 (fun a ↦ if p a then -v.ofLp a else v.ofLp a)
  invFun v := WithLp.toLp 2 (fun a ↦ if p a then -v.ofLp a else v.ofLp a)
  map_add' v w := by ext a; by_cases h : p a <;> simp [h]; ring
  map_smul' c v := by ext a; by_cases h : p a <;> simp [h]
  left_inv v := by ext a; by_cases h : p a <;> simp [h]
  right_inv v := by ext a; by_cases h : p a <;> simp [h]
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases h : p a <;> simp [h]

@[simp]
theorem phaseFlip_apply {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p]
    (v : EuclideanSpace ℂ α) (a : α) :
    (phaseFlip p v).ofLp a = if p a then -v.ofLp a else v.ofLp a := rfl

/-- Unitary on `EuclideanSpace ℂ (Fin n)` sending `|0⟩` to any unit vector `v`
with `v.ofLp 0 ∈ ℝ_{\ge 0}` (in particular, a uniform superposition over `Fin N ⊆ Fin (2^k)`). -/
noncomputable def unitaryFromZeroReal {n : ℕ} (hn : 0 < n) (v : EuclideanSpace ℂ (Fin n))
    (hv : ‖v‖ = 1) (hv0 : ∃ r : ℝ, 0 ≤ r ∧ v.ofLp ⟨0, hn⟩ = (r : ℂ)) :
    EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) := by
  let e0 : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have hinner : inner ℂ e0 v = v.ofLp ⟨0, hn⟩ := by
    simp [e0, EuclideanSpace.inner_single_left]
  let w : EuclideanSpace ℂ (Fin n) := e0 + v
  have hw_pos : 0 < ‖w‖ := by
    rcases hv0 with ⟨r, hr0, hr⟩
    have hsq : ‖w‖ ^ 2 = 2 + 2 * r := by
      have h1 : (inner ℂ w w : ℂ) = ((2 + 2 * r : ℝ) : ℂ) := by
        dsimp only [w]
        rw [inner_add_left, inner_add_right, inner_add_right, inner_self_eq_norm_sq_to_K,
          inner_self_eq_norm_sq_to_K, he0, hv, hinner, ← inner_conj_symm v e0, hinner, hr]
        simp only [RCLike.ofReal_one, one_pow, Complex.conj_ofReal]
        push_cast; ring
      have hre := congrArg Complex.re h1
      rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
        Complex.ofReal_re, Complex.ofReal_re] at hre
      exact hre
    nlinarith [norm_nonneg w]
  let u : EuclideanSpace ℂ (Fin n) := ((‖w‖⁻¹ : ℝ) : ℂ) • w
  have hu : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hw_pos)),
      inv_mul_cancel₀ (ne_of_gt hw_pos)]
  exact reflectUnitVec u hu

@[simp]
theorem unitaryFromZeroReal_zero {n : ℕ} (hn : 0 < n) (v : EuclideanSpace ℂ (Fin n))
    (hv : ‖v‖ = 1) (hv0 : ∃ r : ℝ, 0 ≤ r ∧ v.ofLp ⟨0, hn⟩ = (r : ℂ)) :
    unitaryFromZeroReal hn v hv hv0 (EuclideanSpace.single ⟨0, hn⟩ 1) = v := by
  rcases hv0 with ⟨r, hr0, hr⟩
  let e0 : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have hinner : inner ℂ e0 v = (r : ℂ) := by
    simp [e0, EuclideanSpace.inner_single_left, hr]
  let w : EuclideanSpace ℂ (Fin n) := e0 + v
  have hsq : ‖w‖ ^ 2 = 2 + 2 * r := by
    have h1 : (inner ℂ w w : ℂ) = ((2 + 2 * r : ℝ) : ℂ) := by
      dsimp only [w]
      rw [inner_add_left, inner_add_right, inner_add_right, inner_self_eq_norm_sq_to_K,
        inner_self_eq_norm_sq_to_K, he0, hv, hinner, ← inner_conj_symm v e0, hinner]
      simp only [RCLike.ofReal_one, one_pow, Complex.conj_ofReal]; push_cast; ring
    have hre := congrArg Complex.re h1
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
      Complex.ofReal_re, Complex.ofReal_re] at hre
    exact hre
  have hw_pos : 0 < ‖w‖ := by nlinarith [norm_nonneg w]
  have hwe0 : inner ℂ w e0 = ((1 + r : ℝ) : ℂ) := by
    dsimp only [w]
    rw [inner_add_left, inner_self_eq_norm_sq_to_K, he0, ← inner_conj_symm v e0, hinner]
    simp only [RCLike.ofReal_one, one_pow, Complex.conj_ofReal]; push_cast; ring
  have hcoef : 2 * (((‖w‖⁻¹ : ℝ) : ℂ) * ((1 + r : ℝ) : ℂ)) * ((‖w‖⁻¹ : ℝ) : ℂ) = 1 := by
    have hreal : 2 * (‖w‖⁻¹ * (1 + r)) * ‖w‖⁻¹ = 1 := by
      have hwne : ‖w‖ ≠ 0 := ne_of_gt hw_pos
      calc 2 * (‖w‖⁻¹ * (1 + r)) * ‖w‖⁻¹ = (2 + 2 * r) / ‖w‖ ^ 2 := by field_simp [hwne]
        _ = 1 := by rw [hsq, div_self (by linarith)]
    exact_mod_cast hreal
  change (2 * inner ℂ (((‖w‖⁻¹ : ℝ) : ℂ) • w) e0) • (((‖w‖⁻¹ : ℝ) : ℂ) • w) - e0 = v
  rw [inner_smul_left, Complex.conj_ofReal, hwe0, smul_smul, hcoef, one_smul]
  dsimp only [w]; abel

/-- Concatenate two alternating unitary sequences on an arbitrary Hilbert space `H`. -/
noncomputable def appendBlockSeq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n₁ n₂ : ℕ} (U₁ : Fin (n₁ + 1) → (H ≃ₗᵢ[ℂ] H)) (U₂ : Fin (n₂ + 1) → (H ≃ₗᵢ[ℂ] H)) :
    Fin (n₁ + n₂ + 1) → (H ≃ₗᵢ[ℂ] H) :=
  fun i ↦
    if h : i.val < n₁ then U₁ ⟨i.val, Nat.lt_succ_of_lt h⟩
    else if i.val = n₁ then (U₁ (Fin.last n₁)).trans (U₂ 0)
    else U₂ ⟨i.val - n₁, by omega⟩

/-- Evaluating `appendBlockSeq U₁ U₂` composes the block evaluations of `U₁` and `U₂`. -/
theorem evalBlockSeq_appendBlockSeq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (B : H ≃ₗᵢ[ℂ] H) {n₁ n₂ : ℕ}
    (U₁ : Fin (n₁ + 1) → (H ≃ₗᵢ[ℂ] H)) (U₂ : Fin (n₂ + 1) → (H ≃ₗᵢ[ℂ] H)) :
    evalBlockSeq B (n₁ + n₂) (appendBlockSeq U₁ U₂) =
      (evalBlockSeq B n₁ U₁).trans (evalBlockSeq B n₂ U₂) := by
  induction n₂ with
  | zero =>
    cases n₁ with
    | zero => simp [appendBlockSeq, evalBlockSeq_zero]
    | succ k =>
      have hcast : (fun j : Fin (k + 1) ↦ appendBlockSeq U₁ U₂ j.castSucc) =
          fun j ↦ U₁ j.castSucc := by
        funext j; simp only [appendBlockSeq, Fin.val_castSucc, j.isLt, ↓reduceDIte]; rfl
      have hlast : appendBlockSeq U₁ U₂ (Fin.last (k + 1)) =
          (U₁ (Fin.last (k + 1))).trans (U₂ 0) := by simp [appendBlockSeq]
      simp only [Nat.add_zero, evalBlockSeq_succ, evalBlockSeq_zero, hcast, hlast]
      exact (LinearIsometryEquiv.trans_assoc _ _ _).symm
  | succ k ih =>
    have hcast : (fun j : Fin (n₁ + k + 1) ↦ appendBlockSeq U₁ U₂ j.castSucc) =
        appendBlockSeq U₁ (fun j : Fin (k + 1) ↦ U₂ j.castSucc) := by
      funext j; simp only [appendBlockSeq, Fin.val_castSucc]; split_ifs <;> rfl
    have hlast : appendBlockSeq U₁ U₂ (Fin.last (n₁ + (k + 1))) = U₂ (Fin.last (k + 1)) := by
      have h1 : ¬ n₁ + (k + 1) < n₁ := by omega
      have h2 : n₁ + (k + 1) ≠ n₁ := by omega
      simp only [appendBlockSeq, Fin.val_last, h1, h2, ↓reduceDIte, ↓reduceIte]; congr 1; ext; simp
    have hstep : evalBlockSeq B (n₁ + (k + 1)) (appendBlockSeq U₁ U₂) =
        ((evalBlockSeq B (n₁ + k) (fun j ↦ appendBlockSeq U₁ U₂ j.castSucc)).trans B).trans
          (appendBlockSeq U₁ U₂ (Fin.last (n₁ + (k + 1)))) := rfl
    rw [hstep, hcast, hlast, ih (fun j ↦ U₂ j.castSucc), evalBlockSeq_succ]
    ext v; rfl

end UnitaryPrimitives

/-! ### Exact BHMT Dirichlet/Fejér-kernel $8 / \pi^2$ probability bound -/

section BhmtKernel

/-- Analytic Fejér-kernel lower bound: for $t \in (0, 1)$,
$(\sin(\pi t) / (\pi t))^2 + (\sin(\pi t) / (\pi (1 - t)))^2 \ge 8 / \pi^2$. -/
private lemma bhmt_fejer_pair_ge {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    8 / Real.pi ^ 2 ≤
      (Real.sin (Real.pi * t) / (Real.pi * t)) ^ 2 +
        (Real.sin (Real.pi * t) / (Real.pi * (1 - t))) ^ 2 := by
  suffices hhalf : ∀ s : ℝ, 0 < s → s ≤ 1 / 2 →
      8 / Real.pi ^ 2 ≤
        (Real.sin (Real.pi * s) / (Real.pi * s)) ^ 2 +
          (Real.sin (Real.pi * s) / (Real.pi * (1 - s))) ^ 2 by
    by_cases h : t ≤ 1 / 2
    · exact hhalf t ht0 h
    · have h3 := hhalf (1 - t) (by linarith) (by linarith)
      have hsin : Real.sin (Real.pi * (1 - t)) = Real.sin (Real.pi * t) := by
        rw [show Real.pi * (1 - t) = Real.pi - Real.pi * t by ring, Real.sin_pi_sub]
      rw [hsin, show 1 - (1 - t) = t by ring, add_comm] at h3
      exact h3
  intro s hs0 hs1
  have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hs1' : 0 < 1 - s := by linarith
  by_cases hcut : s ≤ 1 / 4
  · have hps_le : Real.pi * s ≤ 3.15 / 4 := by nlinarith
    have hps_pos : 0 < Real.pi * s := by positivity
    have hsin_ge : Real.pi * s - (Real.pi * s) ^ 3 / 6 ≤ Real.sin (Real.pi * s) :=
      (Real.sin_gt_sub_cube hps_pos).le
    have hq_ge : 1 - (Real.pi * s) ^ 2 / 6 ≤ Real.sin (Real.pi * s) / (Real.pi * s) := by
      rw [le_div_iff₀ hps_pos]
      calc (1 - (Real.pi * s) ^ 2 / 6) * (Real.pi * s)
          = Real.pi * s - (Real.pi * s) ^ 3 / 6 := by ring
        _ ≤ Real.sin (Real.pi * s) := hsin_ge
    have hps2 : (Real.pi * s) ^ 2 ≤ (3.15 / 4) ^ 2 := sq_le_sq' (by linarith) hps_le
    have hq0 : 0 ≤ 1 - (Real.pi * s) ^ 2 / 6 := by nlinarith
    have hsq1 : (1 - (Real.pi * s) ^ 2 / 6) ^ 2 ≤
        (Real.sin (Real.pi * s) / (Real.pi * s)) ^ 2 := by nlinarith
    have h8pi : 8 / Real.pi ^ 2 < 8 / (3.14 : ℝ) ^ 2 := by gcongr
    by_cases hcut2 : s ≤ 11 / 50
    · have hps' : Real.pi * s ≤ 3.15 * (11 / 50) := by nlinarith
      have hps2' : (Real.pi * s) ^ 2 ≤ (3.15 * (11 / 50)) ^ 2 := sq_le_sq' (by linarith) hps'
      have hval : 8 / (3.14 : ℝ) ^ 2 ≤ (1 - (Real.pi * s) ^ 2 / 6) ^ 2 := by nlinarith
      linarith [sq_nonneg (Real.sin (Real.pi * s) / (Real.pi * (1 - s)))]
    · have hcut2' : 11 / 50 < s := lt_of_not_ge hcut2
      have hratio : Real.sin (Real.pi * s) / (Real.pi * (1 - s)) =
          (Real.sin (Real.pi * s) / (Real.pi * s)) * (s / (1 - s)) := by
        field_simp [ne_of_gt hpi_pos, ne_of_gt hs0, ne_of_gt hs1']
      rw [hratio, mul_pow, ← mul_one_add]
      have hbase : (4 / 5 : ℝ) ≤ (1 - (Real.pi * s) ^ 2 / 6) ^ 2 := by nlinarith
      have hfrac : (11 / 39 : ℝ) ≤ s / (1 - s) := by
        rw [div_le_div_iff₀ (by norm_num) hs1']; linarith
      have hfac : (1 + (11 / 39 : ℝ) ^ 2) ≤ 1 + (s / (1 - s)) ^ 2 := by nlinarith
      have hprod : 8 / (3.14 : ℝ) ^ 2 ≤ (4 / 5 : ℝ) * (1 + (11 / 39 : ℝ) ^ 2) := by norm_num
      nlinarith
  · have hcut' : 1 / 4 < s := lt_of_not_ge hcut
    let u : ℝ := 1 / 2 - s
    have hu0 : 0 ≤ u := by dsimp [u]; linarith
    have hu1 : u ≤ 1 / 4 := by dsimp [u]; linarith
    have hcos : Real.sin (Real.pi * s) = Real.cos (Real.pi * u) := by
      dsimp [u]; rw [show Real.pi * s = Real.pi / 2 - Real.pi * u by ring, Real.sin_pi_div_two_sub]
    have hcos_ge : 1 - 5 * u ^ 2 ≤ Real.cos (Real.pi * u) := by
      have h1 := Real.one_sub_sq_div_two_le_cos (x := Real.pi * u)
      have hpi2 : Real.pi ^ 2 ≤ 10 := by nlinarith
      nlinarith [sq_nonneg u]
    have h15pos : 0 ≤ 1 - 5 * u ^ 2 := by nlinarith
    have hsin_sq : (1 - 5 * u ^ 2) ^ 2 ≤ Real.sin (Real.pi * s) ^ 2 := by
      rw [hcos]; nlinarith
    have hsum_inv : 1 / (Real.pi * s) ^ 2 + 1 / (Real.pi * (1 - s)) ^ 2 =
        (8 / Real.pi ^ 2) * ((1 + 4 * u ^ 2) / (1 - 4 * u ^ 2) ^ 2) := by
      have ha : (1 / 2 - u : ℝ) ≠ 0 := by linarith
      have hb : (1 / 2 + u : ℝ) ≠ 0 := by linarith
      have ha2 : (1 / 2 - u : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 ha
      have hb2 : (1 / 2 + u : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hb
      have h14u : (1 - 4 * u ^ 2 : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (by nlinarith)
      have hpi2 : Real.pi ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hpi_pos)
      rw [show 1 - s = 1 / 2 + u by dsimp [u]; ring, show s = 1 / 2 - u by dsimp [u]; ring]
      have h1 : 1 / (Real.pi * (1 / 2 - u)) ^ 2 + 1 / (Real.pi * (1 / 2 + u)) ^ 2 =
          (Real.pi ^ 2)⁻¹ * (1 / (1 / 2 - u) ^ 2 + 1 / (1 / 2 + u) ^ 2) := by
        rw [mul_pow, mul_pow, ← div_div, ← div_div]; ring
      have h2 : 1 / (1 / 2 - u) ^ 2 + 1 / (1 / 2 + u) ^ 2 =
          8 * ((1 + 4 * u ^ 2) / (1 - 4 * u ^ 2) ^ 2) := by
        have hadd : 1 / (1 / 2 - u) ^ 2 + 1 / (1 / 2 + u) ^ 2 =
            ((1 / 2 + u) ^ 2 + (1 / 2 - u) ^ 2) / ((1 / 2 - u) ^ 2 * (1 / 2 + u) ^ 2) := by
          rw [div_add_div _ _ ha2 hb2]; ring
        rw [hadd, mul_div_assoc', div_eq_div_iff (mul_ne_zero ha2 hb2) h14u]; ring
      rw [h1, h2]; ring
    have hpoly : 1 ≤ (1 - 5 * u ^ 2) ^ 2 * ((1 + 4 * u ^ 2) / (1 - 4 * u ^ 2) ^ 2) := by
      have hden : 0 < (1 - 4 * u ^ 2) ^ 2 := by nlinarith
      rw [mul_div_assoc', one_le_div hden]
      have hu2 : u ^ 2 ≤ 1 / 16 := by nlinarith
      nlinarith [sq_nonneg u, sq_nonneg (u ^ 2)]
    calc 8 / Real.pi ^ 2
        ≤ (8 / Real.pi ^ 2) *
            ((1 - 5 * u ^ 2) ^ 2 * ((1 + 4 * u ^ 2) / (1 - 4 * u ^ 2) ^ 2)) := by
          nlinarith [div_pos (by norm_num : (0 : ℝ) < 8) (sq_pos_of_pos hpi_pos)]
      _ = (1 - 5 * u ^ 2) ^ 2 * (1 / (Real.pi * s) ^ 2 + 1 / (Real.pi * (1 - s)) ^ 2) := by
          rw [hsum_inv]; ring
      _ ≤ Real.sin (Real.pi * s) ^ 2 * (1 / (Real.pi * s) ^ 2 + 1 / (Real.pi * (1 - s)) ^ 2) :=
          mul_le_mul_of_nonneg_right hsin_sq (by positivity)
      _ = (Real.sin (Real.pi * s) / (Real.pi * s)) ^ 2 +
            (Real.sin (Real.pi * s) / (Real.pi * (1 - s))) ^ 2 := by
          rw [mul_add, div_pow, div_pow]; ring

/-- Exact BHMT Dirichlet-kernel probability lower bound: for `M ≥ 1` and `θ ∈ [0, π/2]`,
the set of `y : Fin M` with `|sin²(π y / M) - sin² θ| ≤ 2π sin θ / M + π² / M²`
carries QPE probability at least `8 / π²`. -/
theorem bhmt_qpe_prob_ge {M : ℕ} (hM : 1 ≤ M) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi / 2) :
    let ker (σ : ℝ) (y : Fin M) : ℝ :=
      (M : ℝ)⁻¹ ^ 2 * ‖∑ j : Fin M,
        Complex.exp (Complex.I * (2 * σ * (j.val : ℝ) * θ)) *
          star (qftPhase M y.val j.val)‖ ^ 2
    8 / Real.pi ^ 2 ≤
      ∑ y ∈ Finset.univ.filter (fun y : Fin M ↦
          |Real.sin (Real.pi * (y.val : ℝ) / M) ^ 2 - Real.sin θ ^ 2| ≤
            2 * Real.pi * Real.sin θ / M + Real.pi ^ 2 / (M : ℝ) ^ 2),
        (1 / 2) * (ker 1 y + ker (-1) y) := by
  intro ker
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hker_nonneg : ∀ σ y, 0 ≤ ker σ y := fun σ y ↦ by dsimp [ker]; positivity
  have hneg1sq : ∀ n : ℕ, ((-1 : ℝ) ^ n) ^ 2 = 1 := fun n ↦ by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hker_eq : ∀ (σ : ℝ) (y : Fin M),
      let Δ : ℝ := σ * θ / Real.pi - (y.val : ℝ) / M
      ker σ y = if Real.sin (Real.pi * Δ) = 0 then 1
        else (Real.sin (Real.pi * M * Δ) / (M * Real.sin (Real.pi * Δ))) ^ 2 := by
    intro σ y Δ
    let α : ℝ := 2 * Real.pi * Δ
    let r : ℂ := Complex.exp (Complex.I * (α : ℂ))
    have hterm : ∀ j : ℕ,
        Complex.exp (Complex.I * (2 * σ * (j : ℝ) * θ)) * star (qftPhase M y.val j) = r ^ j := by
      intro j
      rw [← qftPhase_neg_left]; dsimp only [qftPhase, r, α, Δ]
      rw [← Complex.exp_add, ← Complex.exp_natCast_mul]
      congr 1
      have hreal : 2 * σ * (j : ℝ) * θ + 2 * Real.pi * ((-(y.val : ℤ) * (j : ℤ) : ℤ) : ℝ) / M =
          (j : ℝ) * (2 * Real.pi * (σ * θ / Real.pi - (y.val : ℝ) / M)) := by
        push_cast; field_simp [ne_of_gt hpi_pos, ne_of_gt hM_pos]; ring
      have hC : ((2 * σ * (j : ℝ) * θ +
            2 * Real.pi * ((-(y.val : ℤ) * (j : ℤ) : ℤ) : ℝ) / M : ℝ) : ℂ) =
          (((j : ℝ) * (2 * Real.pi * (σ * θ / Real.pi - (y.val : ℝ) / M)) : ℝ) : ℂ) :=
        congrArg ((↑) : ℝ → ℂ) hreal
      calc Complex.I * (2 * ↑σ * ↑j * ↑θ) +
            Complex.I * (↑(2 * Real.pi * ↑(-(y.val : ℤ) * (j : ℤ))) / ↑M)
          = Complex.I * ((2 * σ * (j : ℝ) * θ +
              2 * Real.pi * ((-(y.val : ℤ) * (j : ℤ) : ℤ) : ℝ) / M : ℝ) : ℂ) := by
              push_cast; ring
        _ = Complex.I *
              (((j : ℝ) * (2 * Real.pi * (σ * θ / Real.pi - (y.val : ℝ) / M)) : ℝ) : ℂ) := by
              rw [hC]
        _ = (j : ℂ) * (Complex.I * ↑(2 * Real.pi * (σ * θ / Real.pi - (y.val : ℝ) / M))) := by
              push_cast; ring
    have hsum : (∑ j : Fin M,
        Complex.exp (Complex.I * (2 * σ * (j.val : ℝ) * θ)) * star (qftPhase M y.val j.val)) =
        ∑ j ∈ Finset.range M, r ^ j := by
      rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
        Complex.exp (Complex.I * (2 * σ * (j : ℝ) * θ)) * star (qftPhase M y.val j)) M]
      exact Finset.sum_congr rfl fun j _ ↦ hterm j
    have hnorm_rsub : ‖r - 1‖ = 2 * |Real.sin (Real.pi * Δ)| := by
      dsimp only [r, α]
      rw [Complex.norm_exp_I_mul_ofReal_sub_one, show 2 * Real.pi * Δ / 2 = Real.pi * Δ by ring,
        Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hnorm_rMsub : ‖r ^ M - 1‖ = 2 * |Real.sin (Real.pi * M * Δ)| := by
      dsimp only [r, α]
      rw [← Complex.exp_natCast_mul, show (M : ℂ) * (Complex.I * ↑(2 * Real.pi * Δ)) =
          Complex.I * ↑(2 * Real.pi * M * Δ) by push_cast; ring,
        Complex.norm_exp_I_mul_ofReal_sub_one,
        show 2 * Real.pi * M * Δ / 2 = Real.pi * M * Δ by ring,
        Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    dsimp only [ker]; rw [hsum]
    by_cases hsin : Real.sin (Real.pi * Δ) = 0
    · simp only [hsin, ↓reduceIte]
      have hr1 : r = 1 :=
        sub_eq_zero.mp (norm_eq_zero.mp (by rw [hnorm_rsub, hsin, abs_zero, mul_zero]))
      simp only [hr1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        Complex.norm_natCast, ← mul_pow, inv_mul_cancel₀ (ne_of_gt hM_pos), one_pow]
    · simp only [hsin, ↓reduceIte]
      have hr_ne : r ≠ 1 := fun h ↦ by
        rw [h, sub_self, norm_zero] at hnorm_rsub
        exact hsin (abs_eq_zero.mp (by linarith))
      rw [geom_sum_eq hr_ne, norm_div, hnorm_rMsub, hnorm_rsub, div_pow, mul_pow, mul_pow,
        sq_abs, sq_abs]
      have h4 : (2 : ℝ) ^ 2 ≠ 0 := by norm_num
      field_simp [ne_of_gt hM_pos, hsin, h4]
  have hgood : ∀ y : Fin M,
      |Real.sin (Real.pi * (y.val : ℝ) / M) - Real.sin θ| ≤ Real.pi / M →
      |Real.sin (Real.pi * (y.val : ℝ) / M) ^ 2 - Real.sin θ ^ 2| ≤
        2 * Real.pi * Real.sin θ / M + Real.pi ^ 2 / (M : ℝ) ^ 2 := by
    intro y hdiff
    rw [show Real.sin (Real.pi * (y.val : ℝ) / M) ^ 2 - Real.sin θ ^ 2 =
        (Real.sin (Real.pi * (y.val : ℝ) / M) - Real.sin θ) *
          (Real.sin (Real.pi * (y.val : ℝ) / M) + Real.sin θ) by ring, abs_mul]
    have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith)
    have hsum_le : |Real.sin (Real.pi * (y.val : ℝ) / M) + Real.sin θ| ≤
        2 * Real.sin θ + Real.pi / M := by
      have htri := abs_add_le (Real.sin (Real.pi * (y.val : ℝ) / M) - Real.sin θ) (2 * Real.sin θ)
      rw [show Real.sin (Real.pi * (y.val : ℝ) / M) - Real.sin θ + 2 * Real.sin θ =
            Real.sin (Real.pi * (y.val : ℝ) / M) + Real.sin θ by ring] at htri
      have habs2 : |2 * Real.sin θ| = 2 * Real.sin θ := abs_of_nonneg (by linarith)
      linarith
    calc _ ≤ (Real.pi / M) * (2 * Real.sin θ + Real.pi / M) :=
          mul_le_mul hdiff hsum_le (abs_nonneg _) (by positivity)
      _ = 2 * Real.pi * Real.sin θ / M + Real.pi ^ 2 / (M : ℝ) ^ 2 := by ring
  have hgood_pos : ∀ y : Fin M, |(y.val : ℝ) / M - θ / Real.pi| ≤ 1 / M →
      |Real.sin (Real.pi * (y.val : ℝ) / M) - Real.sin θ| ≤ Real.pi / M := fun y hy ↦ by
    have h1 := Real.abs_sin_sub_sin_le (Real.pi * (y.val : ℝ) / M) θ
    have h2 : Real.pi * (y.val : ℝ) / M - θ = Real.pi * ((y.val : ℝ) / M - θ / Real.pi) := by
      field_simp [ne_of_gt hpi_pos]
    rw [h2, abs_mul, abs_of_pos hpi_pos] at h1
    calc _ ≤ Real.pi * (1 / M) := h1.trans (mul_le_mul_of_nonneg_left hy (le_of_lt hpi_pos))
      _ = Real.pi / M := by ring
  have hgood_neg : ∀ y : Fin M, |(M - (y.val : ℝ)) / M - θ / Real.pi| ≤ 1 / M →
      |Real.sin (Real.pi * (y.val : ℝ) / M) - Real.sin θ| ≤ Real.pi / M := fun y hy ↦ by
    rw [show Real.sin (Real.pi * (y.val : ℝ) / M) = Real.sin (Real.pi * ((M - (y.val : ℝ)) / M)) by
      rw [show Real.pi * ((M - (y.val : ℝ)) / M) = Real.pi - Real.pi * (y.val : ℝ) / M by
        field_simp [ne_of_gt hM_pos], Real.sin_pi_sub]]
    have h1 := Real.abs_sin_sub_sin_le (Real.pi * ((M - (y.val : ℝ)) / M)) θ
    have h2 : Real.pi * ((M - (y.val : ℝ)) / M) - θ =
        Real.pi * ((M - (y.val : ℝ)) / M - θ / Real.pi) := by field_simp [ne_of_gt hpi_pos]
    rw [h2, abs_mul, abs_of_pos hpi_pos] at h1
    calc _ ≤ Real.pi * (1 / M) := h1.trans (mul_le_mul_of_nonneg_left hy (le_of_lt hpi_pos))
      _ = Real.pi / M := by ring
  let G : Finset (Fin M) := Finset.univ.filter fun y : Fin M ↦
    |Real.sin (Real.pi * (y.val : ℝ) / M) ^ 2 - Real.sin θ ^ 2| ≤
      2 * Real.pi * Real.sin θ / M + Real.pi ^ 2 / (M : ℝ) ^ 2
  suffices hboth : (8 / Real.pi ^ 2 ≤ ∑ y ∈ G, ker 1 y) ∧ (8 / Real.pi ^ 2 ≤ ∑ y ∈ G, ker (-1) y) by
    have hsplit : ∑ y ∈ G, (1 / 2) * (ker 1 y + ker (-1) y) =
        (1 / 2) * (∑ y ∈ G, ker 1 y + ∑ y ∈ G, ker (-1) y) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
    change 8 / Real.pi ^ 2 ≤ ∑ y ∈ G, (1 / 2) * (ker 1 y + ker (-1) y)
    rw [hsplit]; linarith [hboth.1, hboth.2]
  have h8pi_le1 : 8 / Real.pi ^ 2 ≤ 1 := by
    rw [div_le_one (sq_pos_of_pos hpi_pos)]; nlinarith [Real.pi_gt_d2]
  have hMθ_le : (M : ℝ) * θ / Real.pi ≤ (M : ℝ) / 2 := by
    rw [div_le_div_iff₀ hpi_pos (by norm_num : (0 : ℝ) < 2)]; nlinarith
  have hker_sum_ge : ∀ (σ : ℝ), (σ = 1 ∨ σ = -1) → 8 / Real.pi ^ 2 ≤ ∑ y ∈ G, ker σ y := by
    intro σ hσ
    by_cases hM1 : M = 1
    · subst hM1
      let y0 : Fin 1 := ⟨0, by omega⟩
      have hy0_mem : y0 ∈ G := by
        simp only [G, Finset.mem_filter, Finset.mem_univ, true_and, y0, Nat.cast_zero, mul_zero,
          Real.sin_zero, zero_pow (by norm_num : 2 ≠ 0), zero_sub, abs_neg,
          Nat.cast_one, div_one, one_pow]
        rw [abs_of_nonneg (sq_nonneg (Real.sin θ))]
        have hsn := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith)
        have h1 : Real.sin θ ^ 2 ≤ 1 := by nlinarith [Real.sin_le_one θ]
        have h2 : 0 ≤ 2 * Real.pi * Real.sin θ := mul_nonneg (by positivity) hsn
        nlinarith [Real.pi_gt_d2]
      have hker0 : ker σ y0 = 1 := by dsimp [ker]; simp [qftPhase]
      calc 8 / Real.pi ^ 2 ≤ 1 := h8pi_le1
        _ = ker σ y0 := hker0.symm
        _ ≤ ∑ y ∈ G, ker σ y := Finset.single_le_sum (fun y _ ↦ hker_nonneg σ y) hy0_mem
    have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast (show 2 ≤ M by omega)
    let u : ℝ := if σ = 1 then M * θ / Real.pi else M - M * θ / Real.pi
    have hu0 : 0 ≤ u := by
      rcases hσ with rfl | rfl
      · simp only [u, ↓reduceIte]; positivity
      · simp only [u, show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte]; linarith
    have huM : u ≤ M := by
      rcases hσ with rfl | rfl
      · simp only [u, ↓reduceIte]; linarith
      · simp only [u, show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte]
        linarith [div_nonneg (mul_nonneg (le_of_lt hM_pos) hθ0) (le_of_lt hpi_pos)]
    have hmem_of_close : ∀ y : Fin M, |(y.val : ℝ) - u| ≤ 1 → y ∈ G := fun y hy ↦ by
      simp only [G, Finset.mem_filter, Finset.mem_univ, true_and]
      apply hgood y
      rcases hσ with rfl | rfl
      · apply hgood_pos y; simp only [u, ↓reduceIte] at hy
        rw [show (y.val : ℝ) / M - θ / Real.pi = ((y.val : ℝ) - M * θ / Real.pi) / M by
          field_simp [ne_of_gt hM_pos], abs_div, abs_of_pos hM_pos]
        exact div_le_div_of_nonneg_right hy (le_of_lt hM_pos)
      · apply hgood_neg y; simp only [u, show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte] at hy
        rw [show (M - (y.val : ℝ)) / M - θ / Real.pi = -((y.val : ℝ) - (M - M * θ / Real.pi)) / M by
          field_simp [ne_of_gt hM_pos]; ring, abs_div, abs_neg, abs_of_pos hM_pos]
        exact div_le_div_of_nonneg_right hy (le_of_lt hM_pos)
    have hker_of_u : ∀ y : Fin M,
        ker σ y = if Real.sin (Real.pi * ((u - y.val) / M)) = 0 then 1
          else (Real.sin (Real.pi * (u - y.val)) /
            (M * Real.sin (Real.pi * ((u - y.val) / M)))) ^ 2 := fun y ↦ by
      rw [hker_eq σ y]
      have hΔ : (σ * θ / Real.pi - (y.val : ℝ) / M) = (u - y.val) / M ∨
          (σ * θ / Real.pi - (y.val : ℝ) / M) = (u - y.val) / M - 1 := by
        rcases hσ with rfl | rfl
        · left; simp only [u, ↓reduceIte]; field_simp [ne_of_gt hM_pos]
        · right; simp only [u, show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte]
          field_simp [ne_of_gt hM_pos]; ring
      rcases hΔ with hΔ | hΔ
      · rw [hΔ, show Real.pi * M * ((u - y.val) / M) = Real.pi * (u - y.val) by
          field_simp [ne_of_gt hM_pos]]
      · rw [hΔ]
        have hs1 : Real.sin (Real.pi * ((u - y.val) / M - 1)) =
            -Real.sin (Real.pi * ((u - y.val) / M)) := by rw [mul_sub, mul_one, Real.sin_sub_pi]
        have hs2 : Real.sin (Real.pi * M * ((u - y.val) / M - 1)) =
            (-1 : ℝ) ^ M * Real.sin (Real.pi * (u - y.val)) := by
          rw [show Real.pi * M * ((u - y.val) / M - 1) =
            Real.pi * (u - y.val) - (M : ℝ) * Real.pi by field_simp [ne_of_gt hM_pos],
            Real.sin_sub_nat_mul_pi]
        rw [hs1, hs2]
        by_cases hz : Real.sin (Real.pi * ((u - y.val) / M)) = 0
        · simp [hz]
        · simp only [neg_eq_zero, hz, ↓reduceIte]
          rw [mul_neg, div_neg, neg_sq, mul_div_assoc, mul_pow, hneg1sq, one_mul]
    let k : ℕ := Nat.floor u
    have hk_le : (k : ℝ) ≤ u := Nat.floor_le hu0
    have hu_lt : u < k + 1 := Nat.lt_floor_add_one u
    by_cases hint : (k : ℝ) = u
    · let y₀ : Fin M := ⟨k % M, Nat.mod_lt k (by omega)⟩
      have hy₀_mem : y₀ ∈ G := by
        by_cases hkM : k < M
        · exact hmem_of_close y₀ (by simp [y₀, Nat.mod_eq_of_lt hkM, hint])
        · have hk_eq : k = M := by
            have : k ≤ M := by exact_mod_cast (hint.symm ▸ huM)
            omega
          have hy0 : y₀.val = 0 := by simp [y₀, hk_eq]
          simp only [G, Finset.mem_filter, Finset.mem_univ, true_and]
          apply hgood y₀
          have hθ0' : θ = 0 := by
            rcases hσ with rfl | rfl
            · exfalso; simp only [u, ↓reduceIte] at hint
              have : (k : ℝ) = M := by exact_mod_cast hk_eq
              linarith
            · simp only [u, show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte] at hint
              have : (k : ℝ) = M := by exact_mod_cast hk_eq
              have h1 : (M : ℝ) * θ / Real.pi = 0 := by linarith
              have h2 := (div_eq_zero_iff.mp h1).resolve_right (ne_of_gt hpi_pos)
              exact (mul_eq_zero.mp h2).resolve_left (ne_of_gt hM_pos)
          simp [hy0, hθ0', div_nonneg (le_of_lt hpi_pos) (le_of_lt hM_pos)]
      have hker1 : ker σ y₀ = 1 := by
        rw [hker_of_u y₀]
        have hsin0 : Real.sin (Real.pi * ((u - y₀.val) / M)) = 0 := by
          rw [← hint]
          have hdiv : ((k : ℝ) - (y₀.val : ℝ)) / M = (k / M : ℕ) := by
            have hmodR : (k : ℝ) = M * ((k / M : ℕ) : ℝ) + (y₀.val : ℝ) := by
              dsimp [y₀]; exact_mod_cast (Nat.div_add_mod k M).symm
            field_simp [ne_of_gt hM_pos]; linarith
          rw [hdiv, mul_comm, Real.sin_nat_mul_pi]
        simp [hsin0]
      calc 8 / Real.pi ^ 2 ≤ 1 := h8pi_le1
        _ = ker σ y₀ := hker1.symm
        _ ≤ ∑ y ∈ G, ker σ y := Finset.single_le_sum (fun y _ ↦ hker_nonneg σ y) hy₀_mem
    · have hk_lt_u : (k : ℝ) < u := lt_of_le_of_ne hk_le hint
      have hk_lt_M : k < M := by exact_mod_cast (hk_lt_u.trans_le huM)
      let t : ℝ := u - k
      have ht0 : 0 < t := by dsimp [t]; linarith
      have ht1 : t < 1 := by dsimp [t]; linarith
      let y₀ : Fin M := ⟨k, hk_lt_M⟩
      let y₁ : Fin M := ⟨(k + 1) % M, Nat.mod_lt _ (by omega)⟩
      have hy₀_mem : y₀ ∈ G := hmem_of_close y₀ (by
        rw [show (y₀.val : ℝ) - u = -t by dsimp [y₀, t]; ring, abs_neg, abs_of_pos ht0]; linarith)
      have hy₁_mem : y₁ ∈ G := by
        by_cases hk1 : k + 1 < M
        · apply hmem_of_close y₁
          rw [show (y₁.val : ℝ) - u = 1 - t by
            dsimp [y₁, t]; rw [Nat.mod_eq_of_lt hk1]; push_cast; ring,
            abs_of_pos (by linarith)]; linarith
        · have hk_eq : k + 1 = M := by omega
          have hy1 : y₁.val = 0 := by simp [y₁, hk_eq]
          simp only [G, Finset.mem_filter, Finset.mem_univ, true_and]
          apply hgood y₁
          have hM_u : M - u = 1 - t := by
            have : (k : ℝ) + 1 = M := by exact_mod_cast hk_eq
            dsimp [t]; linarith
          rcases hσ with rfl | rfl
          · exfalso
            simp only [u, ↓reduceIte] at hk_lt_u
            have : (k : ℝ) + 1 = M := by exact_mod_cast hk_eq
            linarith
          · apply hgood_pos y₁
            simp only [u, show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte] at hM_u
            rw [hy1, Nat.cast_zero, zero_div, zero_sub, abs_neg,
              abs_of_nonneg (div_nonneg hθ0 (le_of_lt hpi_pos))]
            have h1 : θ / Real.pi = (1 - t) / M := by
              have h2 : (M : ℝ) * θ / Real.pi = 1 - t := by linarith
              calc θ / Real.pi = ((M : ℝ) * θ / Real.pi) / M := by
                    field_simp [ne_of_gt hM_pos]
                _ = (1 - t) / M := by rw [h2]
            rw [h1]; exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hM_pos)
      have hne : y₀ ≠ y₁ := fun heq ↦ by
        have hv := congrArg Fin.val heq; dsimp [y₀, y₁] at hv
        by_cases hk1 : k + 1 < M
        · rw [Nat.mod_eq_of_lt hk1] at hv; omega
        · have : k + 1 = M := by omega
          rw [this, Nat.mod_self] at hv; omega
      have hker_y0 : (Real.sin (Real.pi * t) / (Real.pi * t)) ^ 2 ≤ ker σ y₀ := by
        rw [hker_of_u y₀, show u - (y₀.val : ℝ) = t from rfl]
        have hsin_pos : 0 < Real.sin (Real.pi * (t / M)) :=
          Real.sin_pos_of_pos_of_lt_pi (by positivity)
            (by have : t / M < 1 := (div_lt_one hM_pos).mpr (by linarith); nlinarith)
        simp only [ne_of_gt hsin_pos, ↓reduceIte]
        have hsin_le : (M : ℝ) * Real.sin (Real.pi * (t / M)) ≤ Real.pi * t := by
          calc _ ≤ (M : ℝ) * (Real.pi * (t / M)) :=
                mul_le_mul_of_nonneg_left (Real.sin_le (by positivity)) (le_of_lt hM_pos)
            _ = Real.pi * t := by field_simp [ne_of_gt hM_pos]
        have hsin_nn : 0 ≤ Real.sin (Real.pi * t) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith)
        have hdiv_le := div_le_div_of_nonneg_left hsin_nn (by positivity) hsin_le
        nlinarith [div_nonneg hsin_nn (by positivity : 0 ≤ Real.pi * t)]
      have hker_y1 : (Real.sin (Real.pi * t) / (Real.pi * (1 - t))) ^ 2 ≤ ker σ y₁ := by
        rw [hker_of_u y₁]
        have hsub : u - (y₁.val : ℝ) = -(1 - t) ∨ u - (y₁.val : ℝ) = M - (1 - t) := by
          by_cases hk1 : k + 1 < M
          · left; dsimp [y₁, t]; rw [Nat.mod_eq_of_lt hk1]; push_cast; ring
          · right; have hk_eq : k + 1 = M := by omega
            dsimp [y₁, t]; rw [hk_eq, Nat.mod_self]; simp
            have : (k : ℝ) + 1 = M := by exact_mod_cast hk_eq
            linarith
        have hsin_pos : 0 < Real.sin (Real.pi * ((1 - t) / M)) :=
          Real.sin_pos_of_pos_of_lt_pi (by positivity)
            (by have : (1 - t) / M < 1 := (div_lt_one hM_pos).mpr (by linarith); nlinarith)
        have hsin_nn : 0 ≤ Real.sin (Real.pi * t) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith)
        have hnum_eq : |Real.sin (Real.pi * (u - (y₁.val : ℝ)))| = Real.sin (Real.pi * t) := by
          rcases hsub with h | h
          · rw [h, mul_neg, Real.sin_neg, abs_neg,
              show Real.pi * (1 - t) = Real.pi - Real.pi * t by ring,
              Real.sin_pi_sub, abs_of_nonneg hsin_nn]
          · rw [h, show Real.pi * (M - (1 - t)) = -(Real.pi * (1 - t)) + (M : ℝ) * Real.pi by ring,
              Real.sin_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
              Real.sin_neg, abs_neg, show Real.pi * (1 - t) = Real.pi - Real.pi * t by ring,
              Real.sin_pi_sub, abs_of_nonneg hsin_nn]
        have hden_eq : |Real.sin (Real.pi * ((u - (y₁.val : ℝ)) / M))| =
            Real.sin (Real.pi * ((1 - t) / M)) := by
          rcases hsub with h | h
          · rw [h, neg_div, mul_neg, Real.sin_neg, abs_neg, abs_of_pos hsin_pos]
          · rw [h, show Real.pi * ((M - (1 - t)) / M) =
                Real.pi - Real.pi * ((1 - t) / M) by field_simp [ne_of_gt hM_pos],
              Real.sin_pi_sub, abs_of_pos hsin_pos]
        have hden_ne : Real.sin (Real.pi * ((u - (y₁.val : ℝ)) / M)) ≠ 0 := fun h0 ↦ by
          rw [h0, abs_zero] at hden_eq; linarith
        simp only [hden_ne, ↓reduceIte]
        have hsq_eq : (Real.sin (Real.pi * (u - (y₁.val : ℝ))) /
            (M * Real.sin (Real.pi * ((u - (y₁.val : ℝ)) / M)))) ^ 2 =
            (Real.sin (Real.pi * t) / (M * Real.sin (Real.pi * ((1 - t) / M)))) ^ 2 := by
          rw [← sq_abs (Real.sin (Real.pi * (u - (y₁.val : ℝ))) / _), abs_div, abs_mul,
            abs_of_pos hM_pos, hnum_eq, hden_eq]
        rw [hsq_eq]
        have hsin_le : (M : ℝ) * Real.sin (Real.pi * ((1 - t) / M)) ≤ Real.pi * (1 - t) := by
          calc _ ≤ (M : ℝ) * (Real.pi * ((1 - t) / M)) :=
                mul_le_mul_of_nonneg_left (Real.sin_le (by positivity)) (le_of_lt hM_pos)
            _ = Real.pi * (1 - t) := by field_simp [ne_of_gt hM_pos]
        have hdiv_le := div_le_div_of_nonneg_left hsin_nn (by positivity) hsin_le
        nlinarith [div_nonneg hsin_nn (by positivity : 0 ≤ Real.pi * (1 - t))]
      have hpair_sub : ({y₀, y₁} : Finset (Fin M)) ⊆ G := fun y hy ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> assumption
      have hsum_pair : ker σ y₀ + ker σ y₁ ≤ ∑ y ∈ G, ker σ y := by
        calc _ = ∑ y ∈ ({y₀, y₁} : Finset (Fin M)), ker σ y := (Finset.sum_pair hne).symm
          _ ≤ ∑ y ∈ G, ker σ y :=
              Finset.sum_le_sum_of_subset_of_nonneg hpair_sub fun y _ _ ↦ hker_nonneg σ y
      linarith [bhmt_fejer_pair_ge ht0 ht1]
  exact ⟨hker_sum_ge 1 (Or.inl rfl), hker_sum_ge (-1) (Or.inr rfl)⟩

end BhmtKernel

end QuantumQuery

end
