module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Operator.Mul
public import TauCeti.Analysis.Complex.Determinant

import PaperLib.Analysis.Complex.PoincareBohl
import TauCeti.LinearAlgebra.Complex.Determinant

/-!
# Multivariable Rouché's Theorem on `Fin n → ℂ`

Building on the Poincaré--Bohl zero-existence theorem in
`PaperLib.Analysis.Complex.PoincareBohl`, this module establishes real-determinant identities
for complex-linear maps and diagonal operators, characterizes frontiers of finite products of open
sets, and proves multivariable Rouché's theorem on `Fin n → ℂ` in symmetric, asymmetric,
complex-differentiable multi-zero, and product-domain forms, together with positive and
hypothesis-sharpness witnesses on `Fin 2 → ℂ`.

## Main declarations

* `ContinuousLinearMap.det_restrictScalars_eq_norm_sq`,
  `ContinuousLinearMap.det_restrictScalars_pos`,
  `ContinuousLinearMap.det_restrictScalars_mul`,
  `ContinuousLinearMap.det_restrictScalars_mul_pos`: real-determinant identities for complex
  continuous linear maps and scalar multiplication.
* `Set.mem_frontier_univ_pi_iff`: characterization of the frontier of a finite product of open
  sets.
* `Complex.diagCLM`, `Complex.diagCLM_def`, `Complex.diagCLM_apply`, `Complex.det_diagCLM`,
  `Complex.det_restrictScalars_diagCLM`, `Complex.det_restrictScalars_diagCLM_pos`: diagonal
  complex continuous linear endomorphisms of `Fin n → ℂ` and their complex and real determinants.
* `Complex.exists_eq_zero_of_multivariableRouche_symm`,
  `Complex.exists_eq_zero_of_multivariableRouche`,
  `Complex.exists_eq_zero_of_multivariableRouche_symm_complex`,
  `Complex.exists_eq_zero_of_multivariableRouche_product`: multivariable Rouché's theorems on
  `Fin n → ℂ` (valid for all `n : ℕ`, including `n = 0`).
* `Complex.exists_eq_zero_perturbedId_unitPolydisc_finTwo`,
  `Complex.not_exists_eq_zero_shift_unitPolydisc_finTwo`,
  `Complex.not_exists_eq_zero_const_unitPolydisc_finTwo`,
  `Complex.not_exists_eq_zero_degenerate_unitPolydisc_finTwo`: nontrivial positive and
  hypothesis-sharpness witnesses on `Fin 2 → ℂ`.

## References

* Sebastian Eterović, Adele Padgett, *Some equations involving the gamma function*,
  arXiv:2310.01658 (2023) (source licensed under CC BY 4.0).
-/

public section

open Bornology Filter Set Topology

/-! ### Complex-linear real determinants and product frontiers -/

namespace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The real determinant of a complex continuous linear endomorphism equals the squared norm of its
complex determinant. -/
theorem det_restrictScalars_eq_norm_sq (L : E →L[ℂ] E) :
    (L.restrictScalars ℝ).det = ‖L.det‖ ^ 2 := by
  rw [det, coe_restrictScalars, LinearMap.det_restrictScalars_eq_normSq,
    Complex.normSq_eq_norm_sq, det]

/-- A complex continuous linear endomorphism with nonzero complex determinant has strictly positive
real determinant. -/
theorem det_restrictScalars_pos {L : E →L[ℂ] E} (hL : L.det ≠ 0) :
    0 < (L.restrictScalars ℝ).det := by
  rw [det_restrictScalars_eq_norm_sq]
  exact sq_pos_of_pos (norm_pos_iff.mpr hL)

/-- Multiplication by `c : ℂ`, restricted to an `ℝ`-linear map of `ℂ`, has determinant
`‖c‖ ^ 2`. -/
theorem det_restrictScalars_mul (c : ℂ) :
    ((ContinuousLinearMap.mul ℂ ℂ c).restrictScalars ℝ).det = ‖c‖ ^ 2 := by
  have heq : ContinuousLinearMap.mul ℂ ℂ c = ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c := by
    ext
    simp [mul_comm]
  rw [heq, det_restrictScalars_smulRight_one]

/-- Multiplication by a nonzero complex number `c ≠ 0`, restricted to an `ℝ`-linear map of `ℂ`, has
strictly positive determinant. -/
theorem det_restrictScalars_mul_pos {c : ℂ} (hc : c ≠ 0) :
    0 < ((ContinuousLinearMap.mul ℂ ℂ c).restrictScalars ℝ).det := by
  rw [det_restrictScalars_mul]
  exact sq_pos_of_pos (norm_pos_iff.mpr hc)

end ContinuousLinearMap

namespace Set

/-- **Frontier of a finite product of open sets**: for open sets `s i` indexed by a finite type `ι`,
a point `z` lies in `frontier (Set.univ.pi s)` if and only if every coordinate lies in
`closure (s i)` and at least one coordinate lies in `frontier (s i)`. -/
theorem mem_frontier_univ_pi_iff {ι : Type*} [Finite ι] {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] {s : ∀ i, Set (X i)} (hs : ∀ i, IsOpen (s i))
    {z : ∀ i, X i} :
    z ∈ frontier (univ.pi s) ↔ (∀ i, z i ∈ closure (s i)) ∧ ∃ i, z i ∈ frontier (s i) := by
  have hopen : IsOpen (univ.pi s) := isOpen_set_pi finite_univ fun i _ ↦ hs i
  rw [frontier, hopen.interior_eq, closure_pi_set]
  simp only [Set.mem_sdiff, mem_univ_pi, not_forall]
  constructor
  · rintro ⟨hcl, i, hi⟩
    exact ⟨hcl, i, by rw [frontier, (hs i).interior_eq]; exact ⟨hcl i, hi⟩⟩
  · rintro ⟨hcl, i, hi⟩
    rw [frontier, (hs i).interior_eq] at hi
    exact ⟨hcl, i, hi.2⟩

end Set

/-! ### Multivariable Rouché's theorem on `Fin n → ℂ` -/

namespace Complex

/-- The diagonal `ℂ`-linear continuous endomorphism of `Fin n → ℂ` multiplying coordinate `k` by
`c k`. -/
noncomputable def diagCLM {n : ℕ} (c : Fin n → ℂ) : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) :=
  ContinuousLinearMap.pi fun k ↦
    (ContinuousLinearMap.mul ℂ ℂ (c k)).comp (ContinuousLinearMap.proj (R := ℂ) k)

/-- Definitional formula for `Complex.diagCLM`. -/
theorem diagCLM_def {n : ℕ} (c : Fin n → ℂ) :
    diagCLM c = ContinuousLinearMap.pi fun k ↦
      (ContinuousLinearMap.mul ℂ ℂ (c k)).comp (ContinuousLinearMap.proj (R := ℂ) k) := by
  unfold diagCLM
  rfl

/-- Coordinate evaluation of `Complex.diagCLM`. -/
@[simp, grind =]
theorem diagCLM_apply {n : ℕ} (c z : Fin n → ℂ) (k : Fin n) :
    diagCLM c z k = c k * z k := by
  rw [diagCLM_def]
  rfl

/-- The complex determinant of `Complex.diagCLM c` is the product `∏ k, c k`. -/
theorem det_diagCLM {n : ℕ} (c : Fin n → ℂ) : (diagCLM c).det = ∏ k, c k := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Pi.basisFun ℂ (Fin n))]
  have hmat : LinearMap.toMatrix (Pi.basisFun ℂ (Fin n)) (Pi.basisFun ℂ (Fin n))
      (diagCLM c : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) = Matrix.diagonal c := by
    ext i j
    simp [Matrix.diagonal_apply, Pi.single_apply]
  rw [hmat, Matrix.det_diagonal]

/-- The real determinant of `Complex.diagCLM c`, restricted to an `ℝ`-linear map of `Fin n → ℂ`,
equals `∏ k, ‖c k‖ ^ 2`. -/
theorem det_restrictScalars_diagCLM {n : ℕ} (c : Fin n → ℂ) :
    ((diagCLM c).restrictScalars ℝ).det = ∏ k, ‖c k‖ ^ 2 := by
  rw [ContinuousLinearMap.det_restrictScalars_eq_norm_sq, det_diagCLM, norm_prod, Finset.prod_pow]

/-- If every diagonal entry `c k` is nonzero, then `(Complex.diagCLM c).restrictScalars ℝ` has
strictly positive real determinant. -/
theorem det_restrictScalars_diagCLM_pos {n : ℕ} {c : Fin n → ℂ} (hc : ∀ k, c k ≠ 0) :
    0 < ((diagCLM c).restrictScalars ℝ).det := by
  rw [det_restrictScalars_diagCLM]
  exact Finset.prod_pos fun k _ ↦ sq_pos_of_pos (norm_pos_iff.mpr (hc k))

/-- If `‖b - a‖ < ‖a‖ + ‖b‖` in a real normed space, then the segment `(1 - t) • a + t • b` never
hits `0` for `t ∈ [0, 1]`. -/
private theorem convex_comb_ne_zero_of_norm_sub_lt_add {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {a b : V} (h : ‖b - a‖ < ‖a‖ + ‖b‖) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 - t) • a + t • b ≠ 0 := by
  intro hzero
  have hb : (1 - t) • (b - a) = b := by
    have h1 : (1 - t) • (b - a) = b - ((1 - t) • a + t • b) := by module
    rw [h1, hzero, sub_zero]
  have ha : t • (b - a) = -a := by
    have h2 : t • (b - a) = ((1 - t) • a + t • b) - a := by module
    rw [h2, hzero, zero_sub]
  have hnb : ‖b‖ = (1 - t) * ‖b - a‖ := by
    calc
      ‖b‖ = ‖(1 - t) • (b - a)‖ := by rw [hb]
      _ = (1 - t) * ‖b - a‖ := by rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ht.2)]
  have hna : ‖a‖ = t * ‖b - a‖ := by
    calc
      ‖a‖ = ‖-a‖ := (norm_neg a).symm
      _ = ‖t • (b - a)‖ := by rw [ha]
      _ = t * ‖b - a‖ := by rw [norm_smul, Real.norm_of_nonneg ht.1]
  linarith

/-- **Symmetric multivariable Rouché's theorem on `Fin n → ℂ`**: let `Ω ⊆ Fin n → ℂ` be bounded
open, and let `f, g : (Fin n → ℂ) → (Fin n → ℂ)` be continuous on `closure Ω` such that at every
boundary point `z ∈ frontier Ω` some coordinate `k : Fin n` satisfies
`‖g z k - f z k‖ < ‖f z k‖ + ‖g z k‖`. If `f` has a unique zero `x₀ ∈ Ω` at which `f` has an
`ℝ`-linear Fréchet derivative `f'` with `f'.det ≠ 0`, then `g` has a zero in `Ω`. -/
theorem exists_eq_zero_of_multivariableRouche_symm {n : ℕ} {Ω : Set (Fin n → ℂ)}
    (hΩ : IsOpen Ω) (hbdd : IsBounded Ω) {f g : (Fin n → ℂ) → (Fin n → ℂ)}
    {f' : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)} {x₀ : Fin n → ℂ}
    (hf : ContinuousOn f (closure Ω)) (hg : ContinuousOn g (closure Ω))
    (hrouche : ∀ z ∈ frontier Ω, ∃ k : Fin n, ‖g z k - f z k‖ < ‖f z k‖ + ‖g z k‖)
    (hx₀ : x₀ ∈ Ω) (hf0 : f x₀ = 0) (huniq : ∀ x ∈ Ω, f x = 0 → x = x₀)
    (hderiv : HasFDerivAt f f' x₀) (hdet : f'.det ≠ 0) :
    ∃ w ∈ Ω, g w = 0 := by
  refine exists_eq_zero_of_poincareBohl_unique_regular hΩ hbdd hf hg ?_ hx₀ hf0 huniq hderiv hdet
  intro z hz t ht hzero
  obtain ⟨k, hk⟩ := hrouche z hz
  have hzk : (1 - t) • f z k + t • g z k = 0 := by
    simpa using congrFun hzero k
  exact convex_comb_ne_zero_of_norm_sub_lt_add hk ht hzk

/-- **Multivariable Rouché's theorem on `Fin n → ℂ` (asymmetric form)**: let `Ω ⊆ Fin n → ℂ` be
bounded open, and let `f, g : (Fin n → ℂ) → (Fin n → ℂ)` be continuous on `closure Ω` such that
at every boundary point `z ∈ frontier Ω` some coordinate `k : Fin n` satisfies
`‖g z k - f z k‖ < ‖f z k‖`. If `f` has a unique zero `x₀ ∈ Ω` at which `f` has an `ℝ`-linear
Fréchet derivative `f'` with `f'.det ≠ 0`, then `g` has a zero in `Ω`. -/
theorem exists_eq_zero_of_multivariableRouche {n : ℕ} {Ω : Set (Fin n → ℂ)}
    (hΩ : IsOpen Ω) (hbdd : IsBounded Ω) {f g : (Fin n → ℂ) → (Fin n → ℂ)}
    {f' : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)} {x₀ : Fin n → ℂ}
    (hf : ContinuousOn f (closure Ω)) (hg : ContinuousOn g (closure Ω))
    (hrouche : ∀ z ∈ frontier Ω, ∃ k : Fin n, ‖g z k - f z k‖ < ‖f z k‖)
    (hx₀ : x₀ ∈ Ω) (hf0 : f x₀ = 0) (huniq : ∀ x ∈ Ω, f x = 0 → x = x₀)
    (hderiv : HasFDerivAt f f' x₀) (hdet : f'.det ≠ 0) :
    ∃ w ∈ Ω, g w = 0 :=
  exists_eq_zero_of_multivariableRouche_symm hΩ hbdd hf hg
    (fun z hz ↦ (hrouche z hz).imp fun _ hk ↦ lt_add_of_lt_of_nonneg hk (norm_nonneg _))
    hx₀ hf0 huniq hderiv hdet

/-- **Multivariable Rouché's theorem for complex-differentiable regular zeros**: let
`Ω ⊆ Fin n → ℂ` be bounded open, and let `f, g : (Fin n → ℂ) → (Fin n → ℂ)` be continuous on
`closure Ω` such that at every `z ∈ frontier Ω` some coordinate `k : Fin n` satisfies
`‖g z k - f z k‖ < ‖f z k‖ + ‖g z k‖`. If `f` has at least one zero in `Ω` and every zero
`x ∈ f ⁻¹' {0} ∩ Ω` has a `ℂ`-linear Fréchet derivative `f' x` with `(f' x).det ≠ 0`, then `g`
has a zero in `Ω`. -/
theorem exists_eq_zero_of_multivariableRouche_symm_complex {n : ℕ} {Ω : Set (Fin n → ℂ)}
    (hΩ : IsOpen Ω) (hbdd : IsBounded Ω) {f g : (Fin n → ℂ) → (Fin n → ℂ)}
    {f' : (Fin n → ℂ) → (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)}
    (hf : ContinuousOn f (closure Ω)) (hg : ContinuousOn g (closure Ω))
    (hrouche : ∀ z ∈ frontier Ω, ∃ k : Fin n, ‖g z k - f z k‖ < ‖f z k‖ + ‖g z k‖)
    (hne : (f ⁻¹' {0} ∩ Ω).Nonempty)
    (hderiv : ∀ x ∈ f ⁻¹' {0} ∩ Ω, HasFDerivAt f (f' x) x)
    (hdet : ∀ x ∈ f ⁻¹' {0} ∩ Ω, (f' x).det ≠ 0) :
    ∃ w ∈ Ω, g w = 0 := by
  refine exists_eq_zero_of_poincareBohl_finite_pos_det hΩ hbdd hf hg ?_ hne
    (fun x hx ↦ (hderiv x hx).restrictScalars ℝ)
    (fun x hx ↦ ContinuousLinearMap.det_restrictScalars_pos (hdet x hx))
  intro z hz t ht hzero
  obtain ⟨k, hk⟩ := hrouche z hz
  have hzk : (1 - t) • f z k + t • g z k = 0 := by
    simpa using congrFun hzero k
  exact convex_comb_ne_zero_of_norm_sub_lt_add hk ht hzk

/-- **Product-domain multivariable Rouché's theorem on `Fin n → ℂ`**: let
`Ω = Set.univ.pi Ω_coord` be a product of bounded open subsets of `ℂ`, let `φ k : ℂ → ℂ` be
continuous on `closure (Ω_coord k)` with a unique zero `x₀ k ∈ Ω_coord k` at which `φ k` has
nonzero complex derivative `φ' k`, and let `g : (Fin n → ℂ) → (Fin n → ℂ)` be continuous on
`closure Ω` satisfying `∀ z ∈ frontier Ω, ∃ k : Fin n, ‖g z k - φ k (z k)‖ < ‖φ k (z k)‖`. Then
`g` has a zero in `Ω`. -/
theorem exists_eq_zero_of_multivariableRouche_product {n : ℕ} {Ω_coord : Fin n → Set ℂ}
    (hopen : ∀ k, IsOpen (Ω_coord k)) (hbdd : ∀ k, IsBounded (Ω_coord k))
    {φ : Fin n → ℂ → ℂ} {φ' x₀ : Fin n → ℂ} {g : (Fin n → ℂ) → (Fin n → ℂ)}
    (hφ_cont : ∀ k, ContinuousOn (φ k) (closure (Ω_coord k)))
    (hx₀ : ∀ k, x₀ k ∈ Ω_coord k) (hφ_zero : ∀ k, φ k (x₀ k) = 0)
    (hφ_uniq : ∀ k, ∀ z ∈ Ω_coord k, φ k z = 0 → z = x₀ k)
    (hφ_deriv : ∀ k, HasDerivAt (φ k) (φ' k) (x₀ k)) (hφ'_ne : ∀ k, φ' k ≠ 0)
    (hg : ContinuousOn g (closure (univ.pi Ω_coord)))
    (hrouche : ∀ z ∈ frontier (univ.pi Ω_coord), ∃ k : Fin n, ‖g z k - φ k (z k)‖ < ‖φ k (z k)‖) :
    ∃ w ∈ univ.pi Ω_coord, g w = 0 := by
  let Ω : Set (Fin n → ℂ) := univ.pi Ω_coord
  let f : (Fin n → ℂ) → (Fin n → ℂ) := fun z k ↦ φ k (z k)
  have hΩ_open : IsOpen Ω := isOpen_set_pi finite_univ fun k _ ↦ hopen k
  have hΩ_bdd : IsBounded Ω := isBounded_pi.2 (Or.inr hbdd)
  have hf_cont : ContinuousOn f (closure Ω) := by
    rw [closure_pi_set]
    exact continuousOn_pi.2 fun k ↦
      (hφ_cont k).comp (continuous_apply k).continuousOn fun z hz ↦ hz k trivial
  have hderiv_C : HasFDerivAt f (diagCLM φ') x₀ := by
    rw [diagCLM_def]
    refine hasFDerivAt_pi.2 fun k ↦ ?_
    have hmul : ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (φ' k) =
        ContinuousLinearMap.mul ℂ ℂ (φ' k) := by
      ext
      simp [mul_comm]
    have h1 : HasFDerivAt (φ k) (ContinuousLinearMap.mul ℂ ℂ (φ' k)) (x₀ k) := by
      rw [← hmul]
      exact (hφ_deriv k).hasFDerivAt
    have hproj : HasFDerivAt (fun z : Fin n → ℂ ↦ z k)
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) k) x₀ :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) k).hasFDerivAt
    exact h1.comp x₀ hproj
  refine exists_eq_zero_of_multivariableRouche hΩ_open hΩ_bdd hf_cont hg hrouche
    (fun k _ ↦ hx₀ k) (funext hφ_zero)
    (fun x hx hfx ↦ funext fun k ↦ hφ_uniq k (x k) (hx k trivial) (congrFun hfx k))
    (hderiv_C.restrictScalars ℝ) (det_restrictScalars_diagCLM_pos hφ'_ne).ne'

/-! ### Nontrivial positive and sharpness witnesses on `Fin 2 → ℂ` -/

section Witnesses

/-- **Nontrivial positive witness on `Fin 2 → ℂ`**: the coupled nonlinear perturbation
`g z k = z k + (1 / 4) * z (k + 1) ^ 2 + 1 / 4` of the identity vanishes at a point of the unit
polydisc `Set.univ.pi (fun _ : Fin 2 ↦ Metric.ball 0 1)` (while `g 0 ≠ 0`). -/
theorem exists_eq_zero_perturbedId_unitPolydisc_finTwo :
    let Ω : Set (Fin 2 → ℂ) := univ.pi fun _ ↦ Metric.ball (0 : ℂ) 1
    let g : (Fin 2 → ℂ) → (Fin 2 → ℂ) := fun z k ↦ z k + (1 / 4 : ℂ) * z (k + 1) ^ 2 + 1 / 4
    g 0 ≠ 0 ∧ ∃ w ∈ Ω, g w = 0 := by
  intro Ω g
  refine ⟨?_, ?_⟩
  · intro h0
    have h := congrFun h0 0
    norm_num [g] at h
  · refine exists_eq_zero_of_multivariableRouche_product
      (Ω_coord := fun _ : Fin 2 ↦ Metric.ball (0 : ℂ) 1)
      (φ := fun _ z ↦ z) (φ' := fun _ ↦ 1) (x₀ := 0)
      (fun _ ↦ Metric.isOpen_ball) (fun _ ↦ Metric.isBounded_ball)
      (fun _ ↦ continuous_id.continuousOn) (fun _ ↦ Metric.mem_ball_self zero_lt_one)
      (fun _ ↦ rfl) (fun _ _ _ hz ↦ hz) (fun _ ↦ hasDerivAt_id 0) (fun _ ↦ one_ne_zero)
      (by fun_prop) ?_
    intro z hz
    rw [mem_frontier_univ_pi_iff (fun _ ↦ Metric.isOpen_ball)] at hz
    obtain ⟨hcl, k, hk⟩ := hz
    have hcl_norm : ∀ j : Fin 2, ‖z j‖ ≤ 1 := fun j ↦ by
      have hj := hcl j
      rw [closure_ball (0 : ℂ) one_ne_zero, Metric.mem_closedBall, dist_zero_right] at hj
      exact hj
    have hknorm : ‖z k‖ = 1 := by
      rw [frontier_ball (0 : ℂ) one_ne_zero, Metric.mem_sphere, dist_zero_right] at hk
      exact hk
    refine ⟨k, ?_⟩
    have hdiff : g z k - z k = (1 / 4 : ℂ) * z (k + 1) ^ 2 + 1 / 4 := by
      simp only [g]
      ring
    rw [hdiff, hknorm]
    have h1 : ‖(1 / 4 : ℂ) * z (k + 1) ^ 2 + 1 / 4‖ ≤
        ‖(1 / 4 : ℂ) * z (k + 1) ^ 2‖ + ‖(1 / 4 : ℂ)‖ := norm_add_le _ _
    have h2 : ‖(1 / 4 : ℂ) * z (k + 1) ^ 2‖ ≤ 1 / 4 := by
      rw [norm_mul, norm_pow]
      have hc : ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) := by norm_num
      have hsq : ‖z (k + 1)‖ ^ 2 ≤ 1 := by
        nlinarith [hcl_norm (k + 1), norm_nonneg (z (k + 1))]
      rw [hc]
      nlinarith
    have hc : ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) := by norm_num
    linarith

/-- **Sharpness witness (asymmetric `≤` fails on `Fin 2 → ℂ`)**: on the unit polydisc `Ω` in
`Fin 2 → ℂ`, `f z = z` has a unique regular zero at `0` and `g z k = z k - 1` satisfies the weak
boundary inequality `∀ z ∈ frontier Ω, ∃ k, ‖g z k - f z k‖ ≤ ‖f z k‖`, yet `g` has no zero in
`Ω`. -/
theorem not_exists_eq_zero_shift_unitPolydisc_finTwo :
    let Ω : Set (Fin 2 → ℂ) := univ.pi fun _ ↦ Metric.ball (0 : ℂ) 1
    let f : (Fin 2 → ℂ) → (Fin 2 → ℂ) := id
    let g : (Fin 2 → ℂ) → (Fin 2 → ℂ) := fun z k ↦ z k - 1
    (∀ z ∈ frontier Ω, ∃ k : Fin 2, ‖g z k - f z k‖ ≤ ‖f z k‖) ∧
      ¬ ∃ w ∈ Ω, g w = 0 := by
  intro Ω f g
  refine ⟨?_, ?_⟩
  · intro z hz
    rw [mem_frontier_univ_pi_iff (fun _ ↦ Metric.isOpen_ball)] at hz
    obtain ⟨_, k, hk⟩ := hz
    rw [frontier_ball (0 : ℂ) one_ne_zero, Metric.mem_sphere, dist_zero_right] at hk
    refine ⟨k, ?_⟩
    have hdiff : g z k - f z k = -1 := by simp [f, g]
    rw [hdiff, norm_neg, norm_one]
    simp [f, hk]
  · rintro ⟨w, hwΩ, hgw⟩
    have hw0 : ‖w 0‖ < 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using hwΩ 0 trivial
    have h0 : w 0 - 1 = 0 := congrFun hgw 0
    have hw1 : w 0 = 1 := sub_eq_zero.mp h0
    rw [hw1, norm_one] at hw0
    exact lt_irrefl _ hw0

/-- **Sharpness witness (symmetric `≤` fails on `Fin 2 → ℂ`)**: on the unit polydisc `Ω` in
`Fin 2 → ℂ`, `f z = z` has a unique regular zero at `0` and the constant map `g z = fun _ ↦ 1`
satisfies `∀ z ∈ frontier Ω, ∃ k, ‖g z k - f z k‖ ≤ ‖f z k‖ + ‖g z k‖`, yet `g` has no zero in
`Ω`. -/
theorem not_exists_eq_zero_const_unitPolydisc_finTwo :
    let Ω : Set (Fin 2 → ℂ) := univ.pi fun _ ↦ Metric.ball (0 : ℂ) 1
    let f : (Fin 2 → ℂ) → (Fin 2 → ℂ) := id
    let g : (Fin 2 → ℂ) → (Fin 2 → ℂ) := fun _ _ ↦ 1
    (∀ z ∈ frontier Ω, ∃ k : Fin 2, ‖g z k - f z k‖ ≤ ‖f z k‖ + ‖g z k‖) ∧
      ¬ ∃ w ∈ Ω, g w = 0 := by
  intro Ω f g
  refine ⟨fun z _ ↦ ⟨0, ?_⟩, ?_⟩
  · simpa [add_comm] using norm_sub_le (g z 0) (f z 0)
  · rintro ⟨w, _, hgw⟩
    have h0 : (1 : ℂ) = 0 := congrFun hgw 0
    exact one_ne_zero h0

/-- **Sharpness witness (non-degeneracy `f'.det ≠ 0` is essential on `Fin 2 → ℂ`)**: on the unit
polydisc `Ω` in `Fin 2 → ℂ`, `f z k = (‖z k‖ ^ 2 : ℂ)` has unique zero `0 ∈ Ω` (with vanishing
derivative) and `g z k = ((‖z k‖ ^ 2 + 1 / 2 : ℝ) : ℂ)` satisfies the strict Rouché boundary
condition `∀ z ∈ frontier Ω, ∃ k, ‖g z k - f z k‖ < ‖f z k‖`, yet `g` has no zero in `Ω`. -/
theorem not_exists_eq_zero_degenerate_unitPolydisc_finTwo :
    let Ω : Set (Fin 2 → ℂ) := univ.pi fun _ ↦ Metric.ball (0 : ℂ) 1
    let f : (Fin 2 → ℂ) → (Fin 2 → ℂ) := fun z k ↦ ((‖z k‖ ^ 2 : ℝ) : ℂ)
    let g : (Fin 2 → ℂ) → (Fin 2 → ℂ) := fun z k ↦ ((‖z k‖ ^ 2 + 1 / 2 : ℝ) : ℂ)
    (0 ∈ Ω ∧ f 0 = 0 ∧ ∀ x ∈ Ω, f x = 0 → x = 0) ∧
      (∀ z ∈ frontier Ω, ∃ k : Fin 2, ‖g z k - f z k‖ < ‖f z k‖) ∧
      ¬ ∃ w ∈ Ω, g w = 0 := by
  intro Ω f g
  refine ⟨⟨fun _ _ ↦ Metric.mem_ball_self zero_lt_one, by ext; simp [f], ?_⟩, ?_, ?_⟩
  · intro x _ hfx
    ext k
    have hk : ((‖x k‖ ^ 2 : ℝ) : ℂ) = 0 := congrFun hfx k
    have hr : ‖x k‖ ^ 2 = 0 := by exact_mod_cast hk
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hr)
  · intro z hz
    rw [mem_frontier_univ_pi_iff (fun _ ↦ Metric.isOpen_ball)] at hz
    obtain ⟨_, k, hk⟩ := hz
    rw [frontier_ball (0 : ℂ) one_ne_zero, Metric.mem_sphere, dist_zero_right] at hk
    refine ⟨k, ?_⟩
    have hdiff : g z k - f z k = ((1 / 2 : ℝ) : ℂ) := by
      simp [f, g]
    rw [hdiff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    simp [f, hk]
    norm_num
  · rintro ⟨w, _, hgw⟩
    have h0 : ((‖w 0‖ ^ 2 + 1 / 2 : ℝ) : ℂ) = 0 := congrFun hgw 0
    have hr : ‖w 0‖ ^ 2 + 1 / 2 = 0 := by exact_mod_cast h0
    linarith [sq_nonneg ‖w 0‖]

end Witnesses

end Complex
