module

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Homeomorph.Defs

/-!
# Positive-Orthant Hyperspherical Coordinates: Parametrization and Jacobian

This module defines the open positive orthant `PaperLib.MeasureTheory.posOrthant`, the angular box
`PaperLib.MeasureTheory.orthantAngleBox`, the spherical parameter domain
`PaperLib.MeasureTheory.orthantSphericalDomain`, the inductive hyperspherical parametrization
`PaperLib.MeasureTheory.orthantSpherical`, its explicit inverse
`PaperLib.MeasureTheory.orthantSphericalInv`, the homeomorphism
`PaperLib.MeasureTheory.orthantSphericalHomeomorph`, the Jacobian density
`PaperLib.MeasureTheory.orthantSphericalJacobian`, and the exact product power-weight factorization
`PaperLib.MeasureTheory.prod_orthantSpherical_rpow`.

The change-of-variables `lintegral` and Bochner `integral` theorems built on this parametrization
live in `PaperLib.MeasureTheory.Integral.OrthantSpherical.Basic`.

## Main definitions

* `PaperLib.MeasureTheory.posOrthant`, `PaperLib.MeasureTheory.orthantAngleBox`,
  `PaperLib.MeasureTheory.orthantSphericalDomain`: open domains `(0, ∞)^N`, `(0, π / 2)^n`, and
  `(0, ∞) × (0, π / 2)^n`.
* `PaperLib.MeasureTheory.orthantSpherical`, `PaperLib.MeasureTheory.orthantSphericalInv`,
  `PaperLib.MeasureTheory.orthantSphericalHomeomorph`: inductive hyperspherical parametrization,
  explicit inverse, and homeomorphism `orthantSphericalDomain n ≃ₜ posOrthant (n + 1)`.
* `PaperLib.MeasureTheory.orthantSphericalJacobian`: Jacobian density
  `r ^ n * ∏ j, (cos (θ j)) ^ (n - (j.val + 1))`.

## Main results

* `PaperLib.MeasureTheory.isOpen_posOrthant`, `PaperLib.MeasureTheory.volume_orthantAngleBox`,
  `PaperLib.MeasureTheory.isOpen_orthantSphericalDomain`: topological, measurability, and volume
  API for the open orthant domains.
* `PaperLib.MeasureTheory.orthantSpherical_castSucc`,
  `PaperLib.MeasureTheory.orthantSpherical_last`,
  `PaperLib.MeasureTheory.sum_sq_orthantSpherical`, `PaperLib.MeasureTheory.orthantSpherical_pos`:
  closed-form coordinate formulas, radial norm identity, and positivity.
* `PaperLib.MeasureTheory.orthantSpherical_orthantSphericalInv`,
  `PaperLib.MeasureTheory.orthantSphericalInv_orthantSpherical`,
  `PaperLib.MeasureTheory.orthantSpherical_bijOn`: invertibility and bijection on open domains.
* `PaperLib.MeasureTheory.prod_orthantSpherical_rpow`: exact power-weight factorization of
  `∏ j, (x j) ^ (α j)`.

## References

* L. E. Blumenson, *A Derivation of n-Dimensional Spherical Coordinates*,
  Amer. Math. Monthly 67 (1960), 63–66, `doi:10.2307/2308932`.
* E. M. Stein and G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*,
  Princeton University Press, 1971, `doi:10.1515/9781400883899`.
* H. Federer, *Geometric Measure Theory*, Springer-Verlag, 1996,
  `doi:10.1007/978-3-642-62010-2`.
* D. L. Cohn, *Measure Theory*, 2nd ed., Birkhäuser, 2013,
  `doi:10.1007/978-1-4614-6956-8`.
* Tianyang He, Zhiwen Liu, Ting Yu, *The Weighted $\boldsymbol{L}^{\boldsymbol{p}}$ estimates
  for the fractional Hardy operator and a class of integral operators on the Heisenberg group*,
  arXiv:2607.10154 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped ENNReal Real Topology
open Set Real MeasureTheory

namespace PaperLib.MeasureTheory

/-! ### Domains: Positive Orthant and Angular Box -/

/-- The open positive orthant `(0, ∞)^N` inside `Fin N → ℝ`. -/
@[expose] def posOrthant (N : ℕ) : Set (Fin N → ℝ) :=
  {x | ∀ j, 0 < x j}

@[simp]
theorem mem_posOrthant {N : ℕ} {x : Fin N → ℝ} : x ∈ posOrthant N ↔ ∀ j, 0 < x j :=
  Iff.rfl

theorem posOrthant_eq_univ_pi (N : ℕ) :
    posOrthant N = Set.univ.pi (fun _ : Fin N ↦ Set.Ioi (0 : ℝ)) := by
  ext x; simp [posOrthant]

theorem isOpen_posOrthant (N : ℕ) : IsOpen (posOrthant N) := by
  rw [posOrthant_eq_univ_pi]
  exact isOpen_set_pi Set.finite_univ (fun _ _ ↦ isOpen_Ioi)

theorem measurableSet_posOrthant (N : ℕ) : MeasurableSet (posOrthant N) :=
  (isOpen_posOrthant N).measurableSet

/-- The open angular box `(0, π / 2)^n` inside `Fin n → ℝ`. -/
@[expose] def orthantAngleBox (n : ℕ) : Set (Fin n → ℝ) :=
  {θ | ∀ i, θ i ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)}

@[simp]
theorem mem_orthantAngleBox {n : ℕ} {θ : Fin n → ℝ} :
    θ ∈ orthantAngleBox n ↔ ∀ i, θ i ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) :=
  Iff.rfl

theorem orthantAngleBox_eq_univ_pi (n : ℕ) :
    orthantAngleBox n = Set.univ.pi (fun _ : Fin n ↦ Set.Ioo (0 : ℝ) (Real.pi / 2)) := by
  ext θ; simp [orthantAngleBox]

theorem isOpen_orthantAngleBox (n : ℕ) : IsOpen (orthantAngleBox n) := by
  rw [orthantAngleBox_eq_univ_pi]
  exact isOpen_set_pi Set.finite_univ (fun _ _ ↦ isOpen_Ioo)

theorem measurableSet_orthantAngleBox (n : ℕ) : MeasurableSet (orthantAngleBox n) :=
  (isOpen_orthantAngleBox n).measurableSet

theorem orthantAngleBox_zero : orthantAngleBox 0 = Set.univ := by
  ext θ; simp [orthantAngleBox]

theorem volume_orthantAngleBox (n : ℕ) :
    volume (orthantAngleBox n) = (ENNReal.ofReal (Real.pi / 2)) ^ n := by
  rw [orthantAngleBox_eq_univ_pi]
  change Measure.pi (fun _ : Fin n ↦ (volume : Measure ℝ)) _ = _
  rw [Measure.pi_pi]
  simp [Real.volume_Ioo]

/-- The spherical parameter domain `(0, ∞) × (0, π / 2)^n`. -/
@[expose] def orthantSphericalDomain (n : ℕ) : Set (ℝ × (Fin n → ℝ)) :=
  Set.Ioi (0 : ℝ) ×ˢ orthantAngleBox n

theorem orthantSphericalDomain_def (n : ℕ) :
    orthantSphericalDomain n = Set.Ioi (0 : ℝ) ×ˢ orthantAngleBox n :=
  rfl

@[simp]
theorem mem_orthantSphericalDomain {n : ℕ} {p : ℝ × (Fin n → ℝ)} :
    p ∈ orthantSphericalDomain n ↔ 0 < p.1 ∧ p.2 ∈ orthantAngleBox n :=
  Iff.rfl

theorem isOpen_orthantSphericalDomain (n : ℕ) : IsOpen (orthantSphericalDomain n) :=
  isOpen_Ioi.prod (isOpen_orthantAngleBox n)

theorem measurableSet_orthantSphericalDomain (n : ℕ) :
    MeasurableSet (orthantSphericalDomain n) :=
  (isOpen_orthantSphericalDomain n).measurableSet

private lemma cos_pos_of_mem_angleBox {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) :
    0 < Real.cos θ :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩

private lemma sin_pos_of_mem_angleBox {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) :
    0 < Real.sin θ :=
  Real.sin_pos_of_pos_of_lt_pi hθ.1 (lt_trans hθ.2 (half_lt_self Real.pi_pos))

/-! ### Inductive Hyperspherical Parametrization -/

/-- Inductive positive-orthant hyperspherical parametrization
`(r, θ) ↦ x ∈ Fin (n + 1) → ℝ`:
* `orthantSpherical 0 r _ = ![r]`,
* `orthantSpherical (n + 1) r θ` splits off `x 0 = r * sin (θ 0)` and applies
  `orthantSpherical n` with radius `r * cos (θ 0)` and angles `Fin.tail θ`. -/
@[expose] noncomputable def orthantSpherical : (n : ℕ) → ℝ → (Fin n → ℝ) → Fin (n + 1) → ℝ
  | 0, r, _ => fun _ ↦ r
  | n + 1, r, θ =>
      Fin.cons (r * Real.sin (θ 0)) (orthantSpherical n (r * Real.cos (θ 0)) (Fin.tail θ))

@[simp]
theorem orthantSpherical_zero_apply (r : ℝ) (θ : Fin 0 → ℝ) (j : Fin 1) :
    orthantSpherical 0 r θ j = r := rfl

@[simp]
theorem orthantSpherical_succ_zero (n : ℕ) (r : ℝ) (θ : Fin (n + 1) → ℝ) :
    orthantSpherical (n + 1) r θ 0 = r * Real.sin (θ 0) := rfl

@[simp]
theorem orthantSpherical_succ_succ (n : ℕ) (r : ℝ) (θ : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    orthantSpherical (n + 1) r θ j.succ =
      orthantSpherical n (r * Real.cos (θ 0)) (Fin.tail θ) j := rfl

theorem orthantSpherical_succ_eq (n : ℕ) (r : ℝ) (θ : Fin (n + 1) → ℝ) :
    orthantSpherical (n + 1) r θ =
      Fin.cons (r * Real.sin (θ 0)) (orthantSpherical n (r * Real.cos (θ 0)) (Fin.tail θ)) := rfl

/-- Closed-form formula for the first `n` coordinates:
`x_i = r * sin (θ_i) * ∏_{j < i} cos (θ_j)`. -/
theorem orthantSpherical_castSucc :
    ∀ (n : ℕ) (r : ℝ) (θ : Fin n → ℝ) (i : Fin n),
      orthantSpherical n r θ i.castSucc =
        r * Real.sin (θ i) * ∏ j ∈ Finset.Iio i, Real.cos (θ j)
  | 0, _, _, i => i.elim0
  | n + 1, r, θ, i => by
      refine Fin.cases ?_ ?_ i
      · have hempty : Finset.Iio (0 : Fin (n + 1)) = ∅ := by ext j; simp
        simp [orthantSpherical, hempty]
      · intro k
        have hk := orthantSpherical_castSucc n (r * Real.cos (θ 0)) (Fin.tail θ) k
        rw [show (k.succ).castSucc = (k.castSucc).succ from rfl, orthantSpherical_succ_succ, hk]
        have hprod :
            ∏ j ∈ Finset.Iio k.succ, Real.cos (θ j) =
              Real.cos (θ 0) * ∏ j ∈ Finset.Iio k, Real.cos (Fin.tail θ j) := by
          rw [← Finset.mul_prod_erase _ _ (by simp [Fin.succ_pos] : (0 : Fin (n + 1)) ∈ _)]
          congr 1; symm
          refine Finset.prod_bij (fun j _ ↦ j.succ) ?_ (fun _ _ _ _ h ↦ Fin.succ_injective _ h) ?_
            (fun _ _ ↦ rfl)
          · intro j hj; simp [Fin.succ_ne_zero, Fin.succ_lt_succ_iff, Finset.mem_Iio.mp hj]
          · intro j hj
            simp only [Finset.mem_erase, Finset.mem_Iio] at hj
            obtain ⟨m, rfl⟩ := Fin.exists_succ_eq.mpr hj.1
            exact ⟨m, by simpa [Fin.succ_lt_succ_iff] using hj.2, rfl⟩
        rw [hprod]; simp only [Fin.tail]; ring

/-- Closed-form formula for the last coordinate: `x_n = r * ∏ j, cos (θ_j)`. -/
theorem orthantSpherical_last :
    ∀ (n : ℕ) (r : ℝ) (θ : Fin n → ℝ),
      orthantSpherical n r θ (Fin.last n) = r * ∏ j : Fin n, Real.cos (θ j)
  | 0, r, θ => by simp [orthantSpherical]
  | n + 1, r, θ => by
      rw [show Fin.last (n + 1) = (Fin.last n).succ from rfl, orthantSpherical_succ_succ,
        orthantSpherical_last n (r * Real.cos (θ 0)) (Fin.tail θ), Fin.prod_univ_succ]
      simp only [Fin.tail]; ring

/-- Homogeneity of `orthantSpherical` in the radial coordinate. -/
theorem orthantSpherical_mul_left :
    ∀ (n : ℕ) (c r : ℝ) (θ : Fin n → ℝ) (j : Fin (n + 1)),
      orthantSpherical n (c * r) θ j = c * orthantSpherical n r θ j
  | 0, _, _, _, _ => rfl
  | n + 1, c, r, θ, j => Fin.cases (by simp [mul_assoc]) (fun k ↦ by
      simp only [orthantSpherical_succ_succ]
      rw [mul_assoc, orthantSpherical_mul_left n c (r * Real.cos (θ 0)) (Fin.tail θ) k]) j

/-- Radial sum-of-squares identity `∑ j, (orthantSpherical n r θ j) ^ 2 = r ^ 2`. -/
theorem sum_sq_orthantSpherical :
    ∀ (n : ℕ) (r : ℝ) (θ : Fin n → ℝ),
      ∑ j : Fin (n + 1), (orthantSpherical n r θ j) ^ 2 = r ^ 2
  | 0, r, _ => by simp
  | n + 1, r, θ => by
      rw [Fin.sum_univ_succ]
      simp only [orthantSpherical_succ_zero, orthantSpherical_succ_succ]
      rw [sum_sq_orthantSpherical n (r * Real.cos (θ 0)) (Fin.tail θ)]
      have hsc := Real.sin_sq_add_cos_sq (θ 0); nlinarith

/-- Every coordinate of `orthantSpherical n r θ` is strictly positive on
`(0, ∞) × (0, π / 2)^n`. -/
theorem orthantSpherical_pos :
    ∀ {n : ℕ} {r : ℝ} {θ : Fin n → ℝ},
      0 < r → θ ∈ orthantAngleBox n → ∀ j : Fin (n + 1), 0 < orthantSpherical n r θ j
  | 0, _, _, hr, _, _ => hr
  | _ + 1, _, _, hr, hθ, j => Fin.cases
      (mul_pos hr (sin_pos_of_mem_angleBox (hθ 0)))
      (fun k ↦ orthantSpherical_pos (mul_pos hr (cos_pos_of_mem_angleBox (hθ 0)))
        (fun i ↦ hθ i.succ) k) j

theorem orthantSpherical_mem_posOrthant {n : ℕ} {r : ℝ} {θ : Fin n → ℝ}
    (hp : (r, θ) ∈ orthantSphericalDomain n) : orthantSpherical n r θ ∈ posOrthant (n + 1) :=
  orthantSpherical_pos hp.1 hp.2

theorem continuous_orthantSpherical :
    ∀ n : ℕ, Continuous (fun p : ℝ × (Fin n → ℝ) ↦ orthantSpherical n p.1 p.2)
  | 0 => continuous_pi fun _ ↦ continuous_fst
  | n + 1 => continuous_pi fun j ↦ Fin.cases
      (continuous_fst.mul
        (Real.continuous_sin.comp ((continuous_apply 0).comp continuous_snd)))
      (fun k ↦ ((continuous_apply k).comp (continuous_orthantSpherical n)).comp <|
        (continuous_fst.mul
          (Real.continuous_cos.comp ((continuous_apply 0).comp continuous_snd))).prodMk
          (continuous_pi fun i ↦ (continuous_apply i.succ).comp continuous_snd)) j

theorem measurable_orthantSpherical (n : ℕ) :
    Measurable (fun p : ℝ × (Fin n → ℝ) ↦ orthantSpherical n p.1 p.2) :=
  (continuous_orthantSpherical n).measurable

/-! ### Explicit Inverse, Bijection, and Homeomorphism -/

/-- Explicit inductive inverse `posOrthant (n + 1) → orthantSphericalDomain n`
of `orthantSpherical n`, constructed using `Real.sqrt` and `Real.arcsin`. -/
noncomputable def orthantSphericalInv : (n : ℕ) → (Fin (n + 1) → ℝ) → ℝ × (Fin n → ℝ)
  | 0, x => (x 0, Fin.elim0)
  | n + 1, x =>
      let p := orthantSphericalInv n (Fin.tail x)
      let r := Real.sqrt ((x 0) ^ 2 + p.1 ^ 2)
      (r, Fin.cons (Real.arcsin (x 0 / r)) p.2)

@[simp]
theorem orthantSphericalInv_zero (x : Fin 1 → ℝ) :
    orthantSphericalInv 0 x = (x 0, Fin.elim0) := by rfl

theorem orthantSphericalInv_fst_eq_sqrt :
    ∀ (n : ℕ) {x : Fin (n + 1) → ℝ}, x ∈ posOrthant (n + 1) →
      (orthantSphericalInv n x).1 = Real.sqrt (∑ j : Fin (n + 1), (x j) ^ 2)
  | 0, x, hx => by
      simp only [orthantSphericalInv]; rw [Fin.sum_univ_one]; exact (Real.sqrt_sq (hx 0).le).symm
  | n + 1, x, hx => by
      have ih := orthantSphericalInv_fst_eq_sqrt n (x := Fin.tail x) (fun i ↦ hx i.succ)
      dsimp only [orthantSphericalInv]
      rw [ih, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
      conv_rhs => rw [Fin.sum_univ_succ]
      rfl

theorem orthantSphericalInv_mem_domain :
    ∀ {n : ℕ} {x : Fin (n + 1) → ℝ}, x ∈ posOrthant (n + 1) →
      orthantSphericalInv n x ∈ orthantSphericalDomain n
  | 0, x, hx => ⟨hx 0, fun i ↦ i.elim0⟩
  | n + 1, x, hx => by
      have ih := orthantSphericalInv_mem_domain (x := Fin.tail x) (fun i ↦ hx i.succ)
      set p := orthantSphericalInv n (Fin.tail x)
      set r := Real.sqrt ((x 0) ^ 2 + p.1 ^ 2)
      have hx0 : 0 < x 0 := hx 0
      have hp1 : 0 < p.1 := ih.1
      have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
      have hdiv_lt : x 0 / r < 1 := (div_lt_one hr).mpr <| by
        rw [← Real.sqrt_sq hx0.le]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_right _ (sq_pos_of_pos hp1))
      refine ⟨hr, fun i ↦ Fin.cases ?_ (fun k ↦ ih.2 k) i⟩
      exact ⟨Real.arcsin_pos.mpr (div_pos hx0 hr), Real.arcsin_lt_pi_div_two.mpr hdiv_lt⟩

theorem orthantSpherical_orthantSphericalInv :
    ∀ {n : ℕ} {x : Fin (n + 1) → ℝ}, x ∈ posOrthant (n + 1) →
      orthantSpherical n (orthantSphericalInv n x).1 (orthantSphericalInv n x).2 = x
  | 0, x, _ => by ext j; rw [Fin.eq_zero j]; rfl
  | n + 1, x, hx => by
      have ih := orthantSpherical_orthantSphericalInv (x := Fin.tail x) (fun i ↦ hx i.succ)
      have ih_dom := orthantSphericalInv_mem_domain (x := Fin.tail x) (fun i ↦ hx i.succ)
      set p := orthantSphericalInv n (Fin.tail x)
      set r := Real.sqrt ((x 0) ^ 2 + p.1 ^ 2)
      have hx0 : 0 < x 0 := hx 0
      have hp1 : 0 < p.1 := ih_dom.1
      have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
      have hdiv_le : x 0 / r ≤ 1 := (div_le_one hr).mpr <| by
        rw [← Real.sqrt_sq hx0.le]
        exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
      have hrcos : r * Real.cos (Real.arcsin (x 0 / r)) = p.1 := by
        rw [Real.cos_arcsin]
        have hr_sq : r ^ 2 = (x 0) ^ 2 + p.1 ^ 2 := Real.sq_sqrt (by positivity)
        have hsub : 1 - (x 0 / r) ^ 2 = (p.1 / r) ^ 2 := by field_simp [hr.ne']; linarith
        rw [hsub, Real.sqrt_sq (div_nonneg hp1.le hr.le)]; field_simp [hr.ne']
      ext j; refine Fin.cases ?_ (fun k ↦ ?_) j
      · change r * Real.sin (Real.arcsin (x 0 / r)) = x 0
        rw [Real.sin_arcsin (by linarith [div_pos hx0 hr]) hdiv_le]; field_simp [hr.ne']
      · change orthantSpherical n (r * Real.cos (Real.arcsin (x 0 / r))) p.2 k = x k.succ
        rw [hrcos]; exact congr_fun ih k

theorem orthantSphericalInv_orthantSpherical :
    ∀ {n : ℕ} {r : ℝ} {θ : Fin n → ℝ},
      0 < r → θ ∈ orthantAngleBox n →
        orthantSphericalInv n (orthantSpherical n r θ) = (r, θ)
  | 0, _, _, _, _ => Prod.ext rfl (funext fun i ↦ i.elim0)
  | n + 1, r, θ, hr, hθ => by
      have h0 := hθ 0
      have ih := orthantSphericalInv_orthantSpherical (θ := Fin.tail θ)
        (mul_pos hr (cos_pos_of_mem_angleBox h0)) (fun i ↦ hθ i.succ)
      have htail_eq : Fin.tail (orthantSpherical (n + 1) r θ) =
          orthantSpherical n (r * Real.cos (θ 0)) (Fin.tail θ) := rfl
      have hr_eq : Real.sqrt ((r * Real.sin (θ 0)) ^ 2 + (r * Real.cos (θ 0)) ^ 2) = r := by
        have hsc := Real.sin_sq_add_cos_sq (θ 0)
        rw [show (r * Real.sin (θ 0)) ^ 2 + (r * Real.cos (θ 0)) ^ 2 = r ^ 2 by nlinarith,
          Real.sqrt_sq hr.le]
      have hθ0_eq : Real.arcsin (r * Real.sin (θ 0) / r) = θ 0 := by
        rw [mul_div_cancel_left₀ _ hr.ne']
        exact Real.arcsin_sin (by linarith [h0.1, Real.pi_pos]) h0.2.le
      apply Prod.ext
      · change Real.sqrt ((r * Real.sin (θ 0)) ^ 2 +
          (orthantSphericalInv n (Fin.tail (orthantSpherical (n + 1) r θ))).1 ^ 2) = r
        rw [htail_eq, ih]; exact hr_eq
      · change Fin.cons (Real.arcsin ((r * Real.sin (θ 0)) /
            Real.sqrt ((r * Real.sin (θ 0)) ^ 2 +
              (orthantSphericalInv n (Fin.tail (orthantSpherical (n + 1) r θ))).1 ^ 2)))
          (orthantSphericalInv n (Fin.tail (orthantSpherical (n + 1) r θ))).2 = θ
        rw [htail_eq, ih, hr_eq, hθ0_eq]; exact Fin.cons_self_tail θ

theorem continuousOn_orthantSphericalInv :
    ∀ n : ℕ, ContinuousOn (orthantSphericalInv n) (posOrthant (n + 1))
  | 0 => ((continuous_apply 0).continuousOn).prodMk continuousOn_const
  | n + 1 => by
      have hp : ContinuousOn (fun x ↦ orthantSphericalInv n (Fin.tail x)) (posOrthant (n + 2)) :=
        (continuousOn_orthantSphericalInv n).comp
          (continuous_pi fun i ↦ continuous_apply i.succ).continuousOn (fun _ hx i ↦ hx i.succ)
      have hr : ContinuousOn
          (fun x ↦ Real.sqrt ((x 0) ^ 2 + (orthantSphericalInv n (Fin.tail x)).1 ^ 2))
          (posOrthant (n + 2)) :=
        Real.continuous_sqrt.comp_continuousOn <|
          (((continuous_apply 0).pow 2).continuousOn).add
            ((continuous_fst.comp_continuousOn hp).pow 2)
      have hr_ne : ∀ x ∈ posOrthant (n + 2),
          Real.sqrt ((x 0) ^ 2 + (orthantSphericalInv n (Fin.tail x)).1 ^ 2) ≠ 0 := by
        intro x hx; have hx0 : 0 < x 0 := hx 0; exact (Real.sqrt_pos.mpr (by positivity)).ne'
      refine hr.prodMk (continuousOn_pi.mpr fun i ↦ Fin.cases ?_ (fun k ↦ ?_) i)
      · exact Real.continuous_arcsin.comp_continuousOn
          (((continuous_apply 0).continuousOn).div hr hr_ne)
      · exact ((continuous_apply k).comp continuous_snd).comp_continuousOn hp

/-- `orthantSpherical n` is a bijection from `orthantSphericalDomain n` onto
`posOrthant (n + 1)`. -/
theorem orthantSpherical_bijOn (n : ℕ) :
    Set.BijOn (fun p : ℝ × (Fin n → ℝ) ↦ orthantSpherical n p.1 p.2)
      (orthantSphericalDomain n) (posOrthant (n + 1)) := by
  refine ⟨fun _ hp ↦ orthantSpherical_mem_posOrthant hp, ?_, fun x hx ↦
    ⟨orthantSphericalInv n x, orthantSphericalInv_mem_domain hx,
      orthantSpherical_orthantSphericalInv hx⟩⟩
  rintro ⟨r₁, θ₁⟩ hp₁ ⟨r₂, θ₂⟩ hp₂ h
  dsimp only at h
  rw [← orthantSphericalInv_orthantSpherical hp₁.1 hp₁.2,
    ← orthantSphericalInv_orthantSpherical hp₂.1 hp₂.2, h]

/-- Homeomorphism between the spherical parameter domain `(0, ∞) × (0, π / 2)^n` and the
open positive orthant `(0, ∞)^{n+1}`. -/
noncomputable def orthantSphericalHomeomorph (n : ℕ) :
    orthantSphericalDomain n ≃ₜ posOrthant (n + 1) where
  toFun p := ⟨orthantSpherical n p.val.1 p.val.2, orthantSpherical_mem_posOrthant p.property⟩
  invFun x := ⟨orthantSphericalInv n x.val, orthantSphericalInv_mem_domain x.property⟩
  left_inv p := Subtype.ext (orthantSphericalInv_orthantSpherical p.property.1 p.property.2)
  right_inv x := Subtype.ext (orthantSpherical_orthantSphericalInv x.property)
  continuous_toFun :=
    ((continuous_orthantSpherical n).comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (continuousOn_orthantSphericalInv n).domRestrict.subtype_mk _

@[simp]
theorem orthantSphericalHomeomorph_apply (n : ℕ) (p : orthantSphericalDomain n) :
    (orthantSphericalHomeomorph n p : Fin (n + 1) → ℝ) =
      orthantSpherical n p.val.1 p.val.2 := by rfl

@[simp]
theorem orthantSphericalHomeomorph_symm_apply (n : ℕ) (x : posOrthant (n + 1)) :
    ((orthantSphericalHomeomorph n).symm x : ℝ × (Fin n → ℝ)) =
      orthantSphericalInv n x.val := by rfl

/-! ### Jacobian Density and Power-Weight Factorization -/

/-- Jacobian density of `orthantSpherical n`:
`J_n(r, θ) = r ^ n * ∏ j : Fin n, (cos (θ j)) ^ (n - (j.val + 1))`. -/
@[expose] noncomputable def orthantSphericalJacobian (n : ℕ) (r : ℝ) (θ : Fin n → ℝ) : ℝ :=
  r ^ n * ∏ j : Fin n, (Real.cos (θ j)) ^ (n - (j.val + 1))

@[simp]
theorem orthantSphericalJacobian_zero (r : ℝ) (θ : Fin 0 → ℝ) :
    orthantSphericalJacobian 0 r θ = 1 := by
  simp [orthantSphericalJacobian]

theorem orthantSphericalJacobian_succ (n : ℕ) (r : ℝ) (θ : Fin (n + 1) → ℝ) :
    orthantSphericalJacobian (n + 1) r θ =
      r * orthantSphericalJacobian n (r * Real.cos (θ 0)) (Fin.tail θ) := by
  simp only [orthantSphericalJacobian, Fin.prod_univ_succ, Fin.val_zero, Fin.val_succ]
  have h0 : n + 1 - (0 + 1) = n := by omega
  have hs : ∀ j : Fin n, n + 1 - (j.val + 1 + 1) = n - (j.val + 1) := fun j ↦ by omega
  simp_rw [h0, hs, Fin.tail]; rw [mul_pow, pow_succ]; ring

theorem orthantSphericalJacobian_pos {n : ℕ} {r : ℝ} {θ : Fin n → ℝ}
    (hr : 0 < r) (hθ : θ ∈ orthantAngleBox n) : 0 < orthantSphericalJacobian n r θ :=
  mul_pos (pow_pos hr n) (Finset.prod_pos fun j _ ↦ pow_pos (cos_pos_of_mem_angleBox (hθ j)) _)

theorem orthantSphericalJacobian_nonneg {n : ℕ} {r : ℝ} {θ : Fin n → ℝ}
    (hr : 0 ≤ r) (hθ : θ ∈ orthantAngleBox n) : 0 ≤ orthantSphericalJacobian n r θ :=
  mul_nonneg (pow_nonneg hr n)
    (Finset.prod_nonneg fun j _ ↦ pow_nonneg (cos_pos_of_mem_angleBox (hθ j)).le _)

theorem orthantSphericalJacobian_le :
    ∀ {n : ℕ} {r : ℝ} {θ : Fin n → ℝ},
      0 ≤ r → θ ∈ orthantAngleBox n → orthantSphericalJacobian n r θ ≤ r ^ n
  | 0, _, _, _, _ => by simp
  | n + 1, r, θ, hr, hθ => by
      have hcos_pos := cos_pos_of_mem_angleBox (hθ 0)
      rw [orthantSphericalJacobian_succ, pow_succ']
      refine mul_le_mul_of_nonneg_left ?_ hr
      calc
        orthantSphericalJacobian n (r * Real.cos (θ 0)) (Fin.tail θ)
          ≤ (r * Real.cos (θ 0)) ^ n :=
            orthantSphericalJacobian_le (mul_nonneg hr hcos_pos.le) (fun i ↦ hθ i.succ)
        _ ≤ r ^ n := pow_le_pow_left₀ (mul_nonneg hr hcos_pos.le)
            (mul_le_of_le_one_right hr (Real.cos_le_one _)) n

theorem continuous_orthantSphericalJacobian (n : ℕ) :
    Continuous (fun p : ℝ × (Fin n → ℝ) ↦ orthantSphericalJacobian n p.1 p.2) := by
  unfold orthantSphericalJacobian; fun_prop

/-- Exact factorization of the product power weight `∏ j, (x j) ^ (α j)` in hyperspherical
coordinates on `(0, ∞) × (0, π / 2)^n`. -/
theorem prod_orthantSpherical_rpow :
    ∀ (n : ℕ) {r : ℝ} {θ : Fin n → ℝ},
      0 < r → θ ∈ orthantAngleBox n → ∀ (α : Fin (n + 1) → ℝ),
        ∏ j : Fin (n + 1), (orthantSpherical n r θ j) ^ (α j) =
          r ^ (∑ j : Fin (n + 1), α j) *
            ∏ i : Fin n, (Real.sin (θ i)) ^ (α i.castSucc) *
              (Real.cos (θ i)) ^ (∑ j : Fin (n + 1) with i.val < j.val, α j)
  | 0, _, _, _, _, _ => by simp
  | n + 1, r, θ, hr, hθ, α => by
      have h0 := hθ 0
      have hsin : 0 < Real.sin (θ 0) := sin_pos_of_mem_angleBox h0
      have hcos : 0 < Real.cos (θ 0) := cos_pos_of_mem_angleBox h0
      rw [Fin.prod_univ_succ]
      simp only [orthantSpherical_succ_zero, orthantSpherical_succ_succ]
      have ih := prod_orthantSpherical_rpow n (θ := Fin.tail θ)
        (mul_pos hr hcos) (fun i ↦ hθ i.succ) (Fin.tail α)
      change (r * Real.sin (θ 0)) ^ α 0 *
        (∏ j : Fin (n + 1), orthantSpherical n (r * Real.cos (θ 0)) (Fin.tail θ) j ^ Fin.tail α j)
        = _
      rw [ih, Real.mul_rpow hr.le hsin.le, Real.mul_rpow hr.le hcos.le]
      conv_rhs => rw [Fin.sum_univ_succ, Real.rpow_add hr, Fin.prod_univ_succ]
      have hsum_succ : ∀ (m : ℕ),
          (∑ j : Fin (n + 2) with m < j.val, α j) =
            ∑ j : Fin (n + 1) with m ≤ j.val, Fin.tail α j := by
        intro m
        refine (Finset.sum_bij (fun (j : Fin (n + 1)) _ ↦ j.succ) ?_
          (fun _ _ _ _ h ↦ Fin.succ_injective _ h) ?_ (fun _ _ ↦ rfl)).symm
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ] at hj ⊢; omega
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr (Fin.ne_of_gt (by omega : 0 < j.val))
          exact ⟨k, by simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Fin.val_succ] at hj ⊢; omega, rfl⟩
      have hsum0 : (∑ j : Fin (n + 2) with (0 : Fin (n + 1)).val < j.val, α j) =
          ∑ j : Fin (n + 1), Fin.tail α j := by
        calc
          (∑ j : Fin (n + 2) with (0 : Fin (n + 1)).val < j.val, α j)
            = ∑ j : Fin (n + 2) with 0 < j.val, α j := by
                refine Finset.sum_congr (by ext j; simp) (fun _ _ ↦ rfl)
          _ = ∑ j : Fin (n + 1) with 0 ≤ j.val, Fin.tail α j := hsum_succ 0
          _ = ∑ j : Fin (n + 1), Fin.tail α j :=
                Finset.sum_congr (by ext j; simp) (fun _ _ ↦ rfl)
      have hsum_i : ∀ i : Fin n, (∑ j : Fin (n + 2) with i.succ.val < j.val, α j) =
          ∑ j : Fin (n + 1) with i.val < j.val, Fin.tail α j := by
        intro i
        calc
          (∑ j : Fin (n + 2) with i.succ.val < j.val, α j)
            = ∑ j : Fin (n + 2) with i.val + 1 < j.val, α j :=
                Finset.sum_congr (by ext j; simp [Fin.val_succ]) (fun _ _ ↦ rfl)
          _ = ∑ j : Fin (n + 1) with i.val + 1 ≤ j.val, Fin.tail α j := hsum_succ (i.val + 1)
          _ = ∑ j : Fin (n + 1) with i.val < j.val, Fin.tail α j :=
                Finset.sum_congr (by
                  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
                  (fun _ _ ↦ rfl)
      simp_rw [hsum0, hsum_i]
      change r ^ α 0 * Real.sin (θ 0) ^ α 0 *
          ((r ^ (∑ j : Fin (n + 1), α j.succ) * Real.cos (θ 0) ^ (∑ j : Fin (n + 1), α j.succ)) *
            ∏ i : Fin n, Real.sin (θ i.succ) ^ α i.succ.castSucc *
              Real.cos (θ i.succ) ^ ∑ j with i.val < j.val, Fin.tail α j) =
        (r ^ α 0 * r ^ (∑ j : Fin (n + 1), α j.succ)) *
          ((Real.sin (θ 0) ^ α 0 * Real.cos (θ 0) ^ (∑ j : Fin (n + 1), α j.succ)) *
            ∏ i : Fin n, Real.sin (θ i.succ) ^ α i.succ.castSucc *
              Real.cos (θ i.succ) ^ ∑ j with i.val < j.val, Fin.tail α j)
      ring
end PaperLib.MeasureTheory
