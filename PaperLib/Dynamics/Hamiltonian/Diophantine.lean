module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.Standard

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Diophantine Frequency Vectors and Linear Homological Equations

This module develops the arithmetic, symplectic, Fourier-analytic, and Laplace-resolvent theory of
Diophantine frequency vectors and linear homological equations in Hamiltonian perturbation theory:

- Lattice $\ell^1$-norm (`Dynamics.intL1Norm`), integer-frequency pairing (`Dynamics.freqPairing`),
  and $(\gamma, \tau)$-Diophantine frequency vectors (`Dynamics.IsDiophantineVector`), together with
  quantitative small-divisor bounds (`Dynamics.IsDiophantineVector.inv_abs_freqPairing_le`),
  $\mathbb{Z}$- and $\mathbb{Q}$-linear independence
  (`Dynamics.IsDiophantineVector.linearIndependent_int`,
  `Dynamics.IsDiophantineVector.linearIndependent_rat`), parameter monotonicity, scalar rescaling,
  and index-equivalence invariance.
- Symplectic realization of constant directional Lie derivatives on $V \times V$ via the linear
  momentum Hamiltonian (`Dynamics.linearMomentumHamiltonian`), its constant Hamiltonian vector field
  (`Dynamics.stdSymplecticForm_hamiltonianVectorField_linearMomentumHamiltonian`), and its Poisson
  bracket action on position observables
  (`Dynamics.stdSymplecticForm_poissonBracket_comp_fst_linearMomentumHamiltonian`).
- Explicit nontrivial positive and negative planar witnesses: the quadratic irrational vector
  $(1, \sqrt{2})$ is $(\frac{1}{2}, 1)$-Diophantine (`Dynamics.isDiophantineVector_one_sqrt_two`),
  whereas the resonant vector $(1, 1)$ is never Diophantine
  (`Dynamics.not_isDiophantineVector_one_one`).
- Rüssmann's analytic strip summability estimate for the Fourier homological solution
  (`Dynamics.homologicalFourierSol`, `Dynamics.rpow_mul_exp_neg_le`,
  `Dynamics.summable_norm_homologicalFourierSol_mul_exp`,
  `Dynamics.tsum_norm_homologicalFourierSol_mul_exp_le`,
  `Dynamics.russmann_homologicalFourierSol_estimate`).
- Global inversion and uniqueness of the hyperbolic normal homological equation
  $(\partial_\omega + \lambda)w = g$ on bounded continuous functions via the Laplace resolvent
  (`Dynamics.laplaceResolvent`, `Dynamics.integrableOn_laplaceResolvent_integrand`,
  `Dynamics.abs_laplaceResolvent_le`, `Dynamics.laplaceResolvent_periodic`,
  `Dynamics.hasDerivAt_laplaceResolvent_line`,
  `Dynamics.eq_laplaceResolvent_of_bounded_hasDerivAt`,
  `Dynamics.hyperbolic_normal_homological_resolvent`).

## Main declarations

- `Dynamics.intL1Norm`, `Dynamics.freqPairing`, `Dynamics.IsDiophantineVector`: lattice
  $\ell^1$-norm, frequency pairing, and $(\gamma, \tau)$-Diophantine condition.
- `Dynamics.IsDiophantineVector.linearIndependent_int`,
  `Dynamics.IsDiophantineVector.linearIndependent_rat`: integral and rational independence of
  Diophantine coordinates.
- `Dynamics.linearMomentumHamiltonian`,
  `Dynamics.stdSymplecticForm_hamiltonianVectorField_linearMomentumHamiltonian`,
  `Dynamics.stdSymplecticForm_poissonBracket_comp_fst_linearMomentumHamiltonian`: symplectic Lie
  derivative representation on $V \times V$.
- `Dynamics.isDiophantineVector_one_sqrt_two`, `Dynamics.not_isDiophantineVector_one_one`:
  nontrivial positive and negative Diophantine witnesses on $\mathrm{Fin}\,2 \to \mathbb{R}$.
- `Dynamics.homologicalFourierSol`, `Dynamics.rpow_mul_exp_neg_le`,
  `Dynamics.tsum_norm_homologicalFourierSol_mul_exp_le`,
  `Dynamics.russmann_homologicalFourierSol_estimate`: Fourier homological inverse and Rüssmann
  analytic strip summability bound.
- `Dynamics.laplaceResolvent`, `Dynamics.hasDerivAt_laplaceResolvent_line`,
  `Dynamics.eq_laplaceResolvent_of_bounded_hasDerivAt`,
  `Dynamics.hyperbolic_normal_homological_resolvent`: Laplace resolvent solution and uniqueness for
  hyperbolic normal homological equations.

## References

* Álvaro Fernández-Mora, Àlex Haro, Rafael de la Llave, Josep-Maria Mondelo, *Simultaneous
  computation of whiskered tori and their whiskers in Hamiltonian systems using flow maps*,
  arXiv:2507.06123 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

/-! ### Lattice $\ell^1$-norm, frequency pairing, and Diophantine frequency vectors -/

section DiophantineVector

variable {ι : Type*} [Fintype ι]

/-- The lattice $\ell^1$-norm $|k|_1 = \sum_{i \in \iota} |k_i|$ of an integer multi-index
$k : \iota \to \mathbb{Z}$ over a finite index type $\iota$. -/
def intL1Norm (k : ι → ℤ) : ℕ :=
  ∑ i : ι, (k i).natAbs

/-- Definitional formula for `Dynamics.intL1Norm`. -/
lemma intL1Norm_def (k : ι → ℤ) : intL1Norm k = ∑ i : ι, (k i).natAbs :=
  rfl

/-- The lattice $\ell^1$-norm of the zero multi-index is $0$. -/
@[simp, grind =]
lemma intL1Norm_zero : intL1Norm (0 : ι → ℤ) = 0 := by
  simp [intL1Norm]

/-- The lattice $\ell^1$-norm is invariant under negation. -/
@[simp, grind =]
lemma intL1Norm_neg (k : ι → ℤ) : intL1Norm (-k) = intL1Norm k := by
  simp [intL1Norm]

/-- The lattice $\ell^1$-norm of $k$ vanishes if and only if $k = 0$. -/
@[simp, grind =]
lemma intL1Norm_eq_zero {k : ι → ℤ} : intL1Norm k = 0 ↔ k = 0 := by
  simp [intL1Norm, Finset.sum_eq_zero_iff, funext_iff]

/-- The lattice $\ell^1$-norm of $k$ is strictly positive if and only if $k \ne 0$. -/
lemma intL1Norm_pos_iff {k : ι → ℤ} : 0 < intL1Norm k ↔ k ≠ 0 :=
  Nat.pos_iff_ne_zero.trans (not_congr intL1Norm_eq_zero)

/-- A multi-index $k$ has lattice $\ell^1$-norm at least $1$ if and only if $k \ne 0$. -/
lemma one_le_intL1Norm_iff {k : ι → ℤ} : 1 ≤ intL1Norm k ↔ k ≠ 0 :=
  Nat.one_le_iff_ne_zero.trans (not_congr intL1Norm_eq_zero)

/-- Triangle inequality for the integer lattice $\ell^1$-norm. -/
lemma intL1Norm_add_le (k l : ι → ℤ) : intL1Norm (k + l) ≤ intL1Norm k + intL1Norm l := by
  rw [intL1Norm_def, intL1Norm_def, intL1Norm_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ Int.natAbs_add_le (k i) (l i)

/-- Real cast of `Dynamics.intL1Norm` as $\sum_{i \in \iota} |k_i|$. -/
lemma cast_intL1Norm (k : ι → ℤ) : (intL1Norm k : ℝ) = ∑ i : ι, |(k i : ℝ)| := by
  rw [intL1Norm_def, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc
    ((k i).natAbs : ℝ) = (((k i).natAbs : ℤ) : ℝ) := (Int.cast_natCast _).symm
    _ = |(k i : ℝ)| := by rw [Int.natCast_natAbs, Int.cast_abs]

/-- Invariance of `Dynamics.intL1Norm` under reindexing along a bijection. -/
@[simp, grind =]
lemma intL1Norm_comp_equiv {ι' : Type*} [Fintype ι'] (e : ι' ≃ ι) (k : ι → ℤ) :
    intL1Norm (k ∘ e) = intL1Norm k :=
  Fintype.sum_equiv e (fun j ↦ (k (e j)).natAbs) (fun i ↦ (k i).natAbs) fun _ ↦ rfl

/-- The canonical pairing $\langle k, \omega \rangle = \sum_{i \in \iota} k_i \omega_i$ between an
integer multi-index $k : \iota \to \mathbb{Z}$ and a real frequency vector
$\omega : \iota \to \mathbb{R}$. -/
def freqPairing (k : ι → ℤ) (ω : ι → ℝ) : ℝ :=
  ∑ i : ι, (k i : ℝ) * ω i

/-- Definitional formula for `Dynamics.freqPairing`. -/
lemma freqPairing_def (k : ι → ℤ) (ω : ι → ℝ) :
    freqPairing k ω = ∑ i : ι, (k i : ℝ) * ω i :=
  rfl

/-- Pairing the zero multi-index with any frequency vector yields $0$. -/
@[simp, grind =]
lemma freqPairing_zero_left (ω : ι → ℝ) : freqPairing (0 : ι → ℤ) ω = 0 := by
  simp [freqPairing]

/-- Pairing any multi-index with the zero frequency vector yields $0$. -/
@[simp, grind =]
lemma freqPairing_zero_right (k : ι → ℤ) : freqPairing k (0 : ι → ℝ) = 0 := by
  simp [freqPairing]

/-- Negating the integer multi-index negates the frequency pairing. -/
@[simp, grind =]
lemma freqPairing_neg_left (k : ι → ℤ) (ω : ι → ℝ) : freqPairing (-k) ω = -freqPairing k ω := by
  simp [freqPairing, ← Finset.sum_neg_distrib]

/-- Negating the frequency vector negates the frequency pairing. -/
@[simp, grind =]
lemma freqPairing_neg_right (k : ι → ℤ) (ω : ι → ℝ) : freqPairing k (-ω) = -freqPairing k ω := by
  simp [freqPairing, ← Finset.sum_neg_distrib]

/-- `Dynamics.freqPairing` is additive in the integer multi-index argument. -/
lemma freqPairing_add_left (k l : ι → ℤ) (ω : ι → ℝ) :
    freqPairing (k + l) ω = freqPairing k ω + freqPairing l ω := by
  simp [freqPairing, add_mul, Finset.sum_add_distrib]

/-- `Dynamics.freqPairing` is homogeneous in the frequency vector argument. -/
lemma freqPairing_smul_right (k : ι → ℤ) (c : ℝ) (ω : ι → ℝ) :
    freqPairing k (c • ω) = c * freqPairing k ω := by
  rw [freqPairing_def, freqPairing_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Invariance of `Dynamics.freqPairing` under reindexing along a bijection. -/
@[simp, grind =]
lemma freqPairing_comp_equiv {ι' : Type*} [Fintype ι'] (e : ι' ≃ ι) (k : ι → ℤ) (ω : ι → ℝ) :
    freqPairing (k ∘ e) (ω ∘ e) = freqPairing k ω :=
  Fintype.sum_equiv e (fun j ↦ ((k (e j) : ℝ) * ω (e j))) (fun i ↦ (k i : ℝ) * ω i) fun _ ↦ rfl

/-- A frequency vector $\omega : \iota \to \mathbb{R}$ over a finite index type $\iota$ is
$(\gamma, \tau)$-Diophantine if $\gamma > 0$, $\tau \ge 0$, and
$|\langle k, \omega \rangle| \ge \gamma |k|_1^{-\tau}$ for all $k \in \mathbb{Z}^\iota \setminus
\{0\}$. -/
def IsDiophantineVector (ω : ι → ℝ) (γ τ : ℝ) : Prop :=
  0 < γ ∧ 0 ≤ τ ∧ ∀ k : ι → ℤ, k ≠ 0 → γ * (intL1Norm k : ℝ) ^ (-τ) ≤ |freqPairing k ω|

/-- Definitional formula for `Dynamics.IsDiophantineVector`. -/
lemma isDiophantineVector_def (ω : ι → ℝ) (γ τ : ℝ) :
    IsDiophantineVector ω γ τ =
      (0 < γ ∧ 0 ≤ τ ∧ ∀ k : ι → ℤ, k ≠ 0 → γ * (intL1Norm k : ℝ) ^ (-τ) ≤ |freqPairing k ω|) :=
  rfl

/-- Characterization of `Dynamics.IsDiophantineVector` via its defining small-divisor bound. -/
@[simp, grind =]
lemma isDiophantineVector_iff {ω : ι → ℝ} {γ τ : ℝ} :
    IsDiophantineVector ω γ τ ↔
      0 < γ ∧ 0 ≤ τ ∧ ∀ k : ι → ℤ, k ≠ 0 → γ * (intL1Norm k : ℝ) ^ (-τ) ≤ |freqPairing k ω| :=
  Iff.rfl

/-- Positivity of the Diophantine constant $\gamma$ for a $(\gamma, \tau)$-Diophantine vector. -/
lemma IsDiophantineVector.gamma_pos {ω : ι → ℝ} {γ τ : ℝ} (hω : IsDiophantineVector ω γ τ) :
    0 < γ :=
  hω.1

/-- Nonnegativity of the Diophantine exponent $\tau$ for a $(\gamma, \tau)$-Diophantine vector. -/
lemma IsDiophantineVector.tau_nonneg {ω : ι → ℝ} {γ τ : ℝ} (hω : IsDiophantineVector ω γ τ) :
    0 ≤ τ :=
  hω.2.1

/-- Lower bound $|\langle k, \omega \rangle| \ge \gamma |k|_1^{-\tau}$ for $k \ne 0$. -/
lemma IsDiophantineVector.le_abs_freqPairing {ω : ι → ℝ} {γ τ : ℝ}
    (hω : IsDiophantineVector ω γ τ) {k : ι → ℤ} (hk : k ≠ 0) :
    γ * (intL1Norm k : ℝ) ^ (-τ) ≤ |freqPairing k ω| :=
  hω.2.2 k hk

/-- Strict positivity of $|\langle k, \omega \rangle|$ for every nonzero integer vector $k$. -/
lemma IsDiophantineVector.abs_freqPairing_pos {ω : ι → ℝ} {γ τ : ℝ}
    (hω : IsDiophantineVector ω γ τ) {k : ι → ℤ} (hk : k ≠ 0) :
    0 < |freqPairing k ω| := by
  have hk_pos : (0 : ℝ) < intL1Norm k := by exact_mod_cast intL1Norm_pos_iff.mpr hk
  exact (mul_pos hω.gamma_pos (Real.rpow_pos_of_pos hk_pos (-τ))).trans_le
    (hω.le_abs_freqPairing hk)

/-- Nonresonance: every $(\gamma, \tau)$-Diophantine vector satisfies
$\langle k, \omega \rangle \ne 0$ for all $k \in \mathbb{Z}^\iota \setminus \{0\}$. -/
theorem IsDiophantineVector.freqPairing_ne_zero {ω : ι → ℝ} {γ τ : ℝ}
    (hω : IsDiophantineVector ω γ τ) {k : ι → ℤ} (hk : k ≠ 0) :
    freqPairing k ω ≠ 0 :=
  abs_pos.mp (hω.abs_freqPairing_pos hk)

/-- Quantitative small-divisor upper bound
$|\langle k, \omega \rangle|^{-1} \le \gamma^{-1} |k|_1^\tau$ for all
$k \in \mathbb{Z}^\iota \setminus \{0\}$. -/
theorem IsDiophantineVector.inv_abs_freqPairing_le {ω : ι → ℝ} {γ τ : ℝ}
    (hω : IsDiophantineVector ω γ τ) {k : ι → ℤ} (hk : k ≠ 0) :
    |freqPairing k ω|⁻¹ ≤ γ⁻¹ * (intL1Norm k : ℝ) ^ τ := by
  have hk_pos : (0 : ℝ) < intL1Norm k := by exact_mod_cast intL1Norm_pos_iff.mpr hk
  have hpos : 0 < γ * (intL1Norm k : ℝ) ^ (-τ) :=
    mul_pos hω.gamma_pos (Real.rpow_pos_of_pos hk_pos (-τ))
  have hinv := inv_anti₀ hpos (hω.le_abs_freqPairing hk)
  rwa [mul_inv, Real.rpow_neg hk_pos.le, inv_inv] at hinv

/-- The coordinates of any $(\gamma, \tau)$-Diophantine vector $\omega : \iota \to \mathbb{R}$ are
linearly independent over $\mathbb{Z}$. -/
theorem IsDiophantineVector.linearIndependent_int {ω : ι → ℝ} {γ τ : ℝ}
    (hω : IsDiophantineVector ω γ τ) :
    LinearIndependent ℤ ω := by
  rw [Fintype.linearIndependent_iff]
  intro k hk i
  by_contra hki
  have hk_ne : k ≠ 0 := fun hk0 ↦ hki (congrFun hk0 i)
  apply hω.freqPairing_ne_zero hk_ne
  rw [freqPairing_def]
  simpa [zsmul_eq_mul] using hk

/-- The coordinates of any $(\gamma, \tau)$-Diophantine vector $\omega : \iota \to \mathbb{R}$ are
linearly independent over $\mathbb{Q}$. -/
theorem IsDiophantineVector.linearIndependent_rat {ω : ι → ℝ} {γ τ : ℝ}
    (hω : IsDiophantineVector ω γ τ) :
    LinearIndependent ℚ ω := by
  rw [Fintype.linearIndependent_iff]
  intro r hr i
  let D : ℕ := ∏ j : ι, (r j).den
  have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.prod_pos fun j _ ↦ (r j).pos).ne'
  let k : ι → ℤ := fun j ↦ (r j).num * ((D / (r j).den : ℕ) : ℤ)
  have hk_cast : ∀ j : ι, (k j : ℝ) = (r j : ℝ) * (D : ℝ) := by
    intro j
    have hdvd : (r j).den ∣ D := Finset.dvd_prod_of_mem (fun l : ι ↦ (r l).den) (Finset.mem_univ j)
    have hmul : ((r j).den : ℝ) * ((D / (r j).den : ℕ) : ℝ) = (D : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' hdvd
    have hden_ne : ((r j).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (r j).den_nz
    rw [Rat.cast_def, ← hmul]
    simp only [k, Int.cast_mul, Int.cast_natCast]
    field_simp [hden_ne]
  have hk_sum : ∑ j : ι, k j • ω j = 0 := by
    have hr' : ∑ j : ι, (r j : ℝ) * ω j = 0 := by simpa [Rat.smul_def] using hr
    calc
      ∑ j : ι, k j • ω j = ∑ j : ι, ((r j : ℝ) * (D : ℝ)) * ω j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [zsmul_eq_mul, hk_cast j]
      _ = (D : ℝ) * ∑ j : ι, (r j : ℝ) * ω j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = 0 := by rw [hr', mul_zero]
  have hki : k i = 0 := Fintype.linearIndependent_iff.mp hω.linearIndependent_int k hk_sum i
  have hri : (r i : ℝ) * (D : ℝ) = 0 := by
    rw [← hk_cast i, hki, Int.cast_zero]
  exact Rat.cast_eq_zero.mp ((mul_eq_zero.mp hri).resolve_right hD_ne)

/-- Monotonicity of the Diophantine condition: if $0 < \gamma' \le \gamma$ and $\tau \le \tau'$,
every $(\gamma, \tau)$-Diophantine vector is $(\gamma', \tau')$-Diophantine. -/
theorem IsDiophantineVector.mono {ω : ι → ℝ} {γ τ γ' τ' : ℝ}
    (hω : IsDiophantineVector ω γ τ) (hγ' : 0 < γ') (hγ : γ' ≤ γ) (hτ : τ ≤ τ') :
    IsDiophantineVector ω γ' τ' := by
  refine ⟨hγ', hω.tau_nonneg.trans hτ, fun k hk ↦ ?_⟩
  have hk1 : (1 : ℝ) ≤ intL1Norm k := by exact_mod_cast one_le_intL1Norm_iff.mpr hk
  have hrpow : (intL1Norm k : ℝ) ^ (-τ') ≤ (intL1Norm k : ℝ) ^ (-τ) :=
    Real.rpow_le_rpow_of_exponent_le hk1 (neg_le_neg hτ)
  have hpos : 0 ≤ (intL1Norm k : ℝ) ^ (-τ') := Real.rpow_nonneg (zero_le_one.trans hk1) (-τ')
  exact (mul_le_mul hγ hrpow hpos hω.gamma_pos.le).trans (hω.le_abs_freqPairing hk)

/-- Nonzero scalar rescaling: if $\omega$ is $(\gamma, \tau)$-Diophantine and $c \ne 0$, then
$c\omega$ is $(|c|\gamma, \tau)$-Diophantine. -/
theorem IsDiophantineVector.smul {ω : ι → ℝ} {γ τ c : ℝ}
    (hω : IsDiophantineVector ω γ τ) (hc : c ≠ 0) :
    IsDiophantineVector (c • ω) (|c| * γ) τ := by
  refine ⟨mul_pos (abs_pos.mpr hc) hω.gamma_pos, hω.tau_nonneg, fun k hk ↦ ?_⟩
  rw [freqPairing_smul_right, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hω.le_abs_freqPairing hk) (abs_nonneg c)

/-- Negating a frequency vector preserves the $(\gamma, \tau)$-Diophantine condition. -/
@[grind =]
lemma isDiophantineVector_neg_iff {ω : ι → ℝ} {γ τ : ℝ} :
    IsDiophantineVector (-ω) γ τ ↔ IsDiophantineVector ω γ τ := by
  simp [IsDiophantineVector]

/-- Reindexing invariance of `Dynamics.IsDiophantineVector` across a bijection of index types. -/
@[grind =]
lemma isDiophantineVector_comp_equiv_iff {ι' : Type*} [Fintype ι'] (e : ι' ≃ ι)
    {ω : ι → ℝ} {γ τ : ℝ} :
    IsDiophantineVector (ω ∘ e) γ τ ↔ IsDiophantineVector ω γ τ := by
  refine ⟨fun h ↦ ⟨h.gamma_pos, h.tau_nonneg, fun k hk ↦ ?_⟩,
    fun h ↦ ⟨h.gamma_pos, h.tau_nonneg, fun k' hk' ↦ ?_⟩⟩
  · have hk' : k ∘ e ≠ 0 := fun h0 ↦ hk (by ext i; simpa using congrFun h0 (e.symm i))
    have h1 : intL1Norm (k ∘ e) = intL1Norm k := intL1Norm_comp_equiv e k
    have h2 : freqPairing (k ∘ e) (ω ∘ e) = freqPairing k ω := freqPairing_comp_equiv e k ω
    have hb := h.le_abs_freqPairing hk'
    rwa [h1, h2] at hb
  · let k : ι → ℤ := k' ∘ e.symm
    have hk : k ≠ 0 := fun h0 ↦ hk' (by ext j; simpa [k] using congrFun h0 (e j))
    have hke : k ∘ e = k' := by ext j; simp [k]
    have h1 : intL1Norm k' = intL1Norm k := by rw [← hke, intL1Norm_comp_equiv]
    have h2 : freqPairing k' (ω ∘ e) = freqPairing k ω := by rw [← hke, freqPairing_comp_equiv]
    rw [h1, h2]
    exact h.le_abs_freqPairing hk

end DiophantineVector

/-! ### Linear momentum Hamiltonians and symplectic Lie derivatives on $V \times V$ -/

section LinearHamiltonian

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The linear integrable momentum Hamiltonian $H_\xi(q, p) = \langle \xi, p \rangle_{\mathbb{R}}$
on the cotangent phase space $V \times V$ of a real inner product space $V$. -/
def linearMomentumHamiltonian (ξ : V) (x : V × V) : ℝ :=
  ⟪ξ, x.2⟫_ℝ

/-- Definitional formula for `Dynamics.linearMomentumHamiltonian`. -/
lemma linearMomentumHamiltonian_def (ξ : V) (x : V × V) :
    linearMomentumHamiltonian ξ x = ⟪ξ, x.2⟫_ℝ :=
  rfl

/-- Evaluation of `Dynamics.linearMomentumHamiltonian` on a phase-space pair $(q, p)$. -/
@[simp, grind =]
lemma linearMomentumHamiltonian_apply (ξ : V) (q p : V) :
    linearMomentumHamiltonian ξ (q, p) = ⟪ξ, p⟫_ℝ :=
  rfl

/-- The linear momentum Hamiltonian with direction $\xi = 0$ vanishes identically. -/
@[simp, grind =]
lemma linearMomentumHamiltonian_zero (x : V × V) :
    linearMomentumHamiltonian (0 : V) x = 0 := by
  simp [linearMomentumHamiltonian]

/-- The Fréchet derivative of `Dynamics.linearMomentumHamiltonian` at $x \in V \times V$. -/
lemma hasFDerivAt_linearMomentumHamiltonian (ξ : V) (x : V × V) :
    HasFDerivAt (linearMomentumHamiltonian ξ)
      ((innerSL ℝ (0 : V)).coprod (innerSL ℝ ξ)) x := by
  have hlin : HasFDerivAt (linearMomentumHamiltonian ξ)
      ((innerSL ℝ ξ).comp (ContinuousLinearMap.snd ℝ V V)) x :=
    (innerSL ℝ ξ).hasFDerivAt.comp x hasFDerivAt_snd
  convert hlin using 1
  exact ContinuousLinearMap.ext fun v ↦ by simp

/-- On the cotangent phase space $V \times V$ with standard symplectic form $\omega_0$, the
Hamiltonian vector field of $H_\xi(q, p) = \langle \xi, p \rangle$ is the constant translation
field $(\xi, 0)$. -/
@[simp, grind =]
theorem stdSymplecticForm_hamiltonianVectorField_linearMomentumHamiltonian
    [FiniteDimensional ℝ V] (ξ : V) (x : V × V) :
    (TauCeti.stdSymplecticForm (V := V)).hamiltonianVectorField
      (linearMomentumHamiltonian ξ) x = (ξ, 0) := by
  simpa using TauCeti.stdSymplecticForm_hamiltonianVectorField
    (hasFDerivAt_linearMomentumHamiltonian ξ x)

/-- For any position observable $f : V \to \mathbb{R}$ differentiable at $q$, its Poisson bracket
with the linear momentum Hamiltonian $H_\xi(q, p) = \langle \xi, p \rangle$ equals the directional
derivative $df(q)(\xi)$. -/
theorem stdSymplecticForm_poissonBracket_comp_fst_linearMomentumHamiltonian
    [FiniteDimensional ℝ V] {f : V → ℝ} {x : V × V} (hf : DifferentiableAt ℝ f x.1) (ξ : V) :
    (TauCeti.stdSymplecticForm (V := V)).poissonBracket
      (fun y : V × V ↦ f y.1) (linearMomentumHamiltonian ξ) x = fderiv ℝ f x.1 ξ := by
  have hcomp : HasFDerivAt (fun y : V × V ↦ f y.1)
      ((fderiv ℝ f x.1).comp (ContinuousLinearMap.fst ℝ V V)) x :=
    hf.hasFDerivAt.comp x hasFDerivAt_fst
  rw [TauCeti.SymplecticForm.poissonBracket_eq_fderiv,
    stdSymplecticForm_hamiltonianVectorField_linearMomentumHamiltonian, hcomp.fderiv]
  rfl

end LinearHamiltonian

/-! ### Quadratic Diophantine witness $(1, \sqrt{2})$ and resonant non-witness $(1, 1)$ -/

section PlanarWitnesses

private lemma sq_ne_two_mul_sq {m n : ℕ} (hn : 0 < n) : m ^ 2 ≠ 2 * n ^ 2 := by
  induction n using Nat.strong_induction_on generalizing m with
  | ind n ih =>
    intro hmn
    have hm2 : 2 ∣ m := Nat.prime_two.dvd_of_dvd_pow ⟨n ^ 2, hmn⟩
    rcases hm2 with ⟨k, rfl⟩
    have hn2 : n ^ 2 = 2 * k ^ 2 := by nlinarith
    have hk0 : 0 < k := by nlinarith
    have hkn : k < n := by nlinarith
    exact ih k hkn hk0 hn2

/-- The quadratic irrational planar frequency vector $(1, \sqrt{2}) \in \mathbb{R}^2$ is
$(\frac{1}{2}, 1)$-Diophantine. -/
theorem isDiophantineVector_one_sqrt_two :
    IsDiophantineVector ![1, Real.sqrt 2] (1 / 2) 1 := by
  refine ⟨by norm_num, by norm_num, fun k hk ↦ ?_⟩
  set a : ℤ := k 0
  set b : ℤ := k 1
  have hab_ne : ¬ (a = 0 ∧ b = 0) := by
    rintro ⟨ha, hb⟩
    apply hk
    ext i
    fin_cases i <;> assumption
  have hnorm : (intL1Norm k : ℝ) = |(a : ℝ)| + |(b : ℝ)| := by
    rw [cast_intL1Norm, Fin.sum_univ_two]
  have hpair : freqPairing k ![1, Real.sqrt 2] = (a : ℝ) + (b : ℝ) * Real.sqrt 2 := by
    rw [freqPairing_def, Fin.sum_univ_two]
    simp [a, b]
  rw [hnorm, hpair, Real.rpow_neg_one]
  by_cases hb : b = 0
  · have ha : a ≠ 0 := fun ha ↦ hab_ne ⟨ha, hb⟩
    have ha1 : (1 : ℝ) ≤ |(a : ℝ)| := by exact_mod_cast Int.one_le_abs ha
    have hinv_le : (|(a : ℝ)| + |((0 : ℤ) : ℝ)|)⁻¹ ≤ 1 := by
      rw [Int.cast_zero, abs_zero, add_zero]
      exact inv_le_one_of_one_le₀ ha1
    rw [hb, Int.cast_zero, zero_mul, add_zero]
    linarith
  · have hnorm_int : a ^ 2 - 2 * b ^ 2 ≠ 0 := by
      intro hsub
      have heq : a.natAbs ^ 2 = 2 * b.natAbs ^ 2 := by
        zify
        rw [sq_abs, sq_abs]
        linarith
      exact sq_ne_two_mul_sq (Int.natAbs_pos.mpr hb) heq
    have hone_le : (1 : ℝ) ≤ |(a : ℝ) ^ 2 - 2 * (b : ℝ) ^ 2| := by
      have h1 : (1 : ℤ) ≤ |a ^ 2 - 2 * b ^ 2| := Int.one_le_abs hnorm_int
      exact_mod_cast h1
    have hprod : ((a : ℝ) + (b : ℝ) * Real.sqrt 2) * ((a : ℝ) - (b : ℝ) * Real.sqrt 2) =
        (a : ℝ) ^ 2 - 2 * (b : ℝ) ^ 2 := by
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith
    have hsqrt_le : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hconj_le : |(a : ℝ) - (b : ℝ) * Real.sqrt 2| ≤ 2 * (|(a : ℝ)| + |(b : ℝ)|) := by
      calc
        |(a : ℝ) - (b : ℝ) * Real.sqrt 2|
          ≤ |(a : ℝ)| + |(b : ℝ) * Real.sqrt 2| := abs_sub _ _
        _ = |(a : ℝ)| + |(b : ℝ)| * Real.sqrt 2 := by
            rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
        _ ≤ 2 * (|(a : ℝ)| + |(b : ℝ)|) := by
            nlinarith [abs_nonneg (a : ℝ), abs_nonneg (b : ℝ)]
    have hmul_one : (2 * (|(a : ℝ)| + |(b : ℝ)|)) * |(a : ℝ) + (b : ℝ) * Real.sqrt 2| ≥ 1 := by
      calc
        (1 : ℝ) ≤ |(a : ℝ) ^ 2 - 2 * (b : ℝ) ^ 2| := hone_le
        _ = |((a : ℝ) + (b : ℝ) * Real.sqrt 2) * ((a : ℝ) - (b : ℝ) * Real.sqrt 2)| := by
            rw [hprod]
        _ = |(a : ℝ) + (b : ℝ) * Real.sqrt 2| * |(a : ℝ) - (b : ℝ) * Real.sqrt 2| :=
            abs_mul _ _
        _ ≤ |(a : ℝ) + (b : ℝ) * Real.sqrt 2| * (2 * (|(a : ℝ)| + |(b : ℝ)|)) :=
            mul_le_mul_of_nonneg_left hconj_le (abs_nonneg _)
        _ = (2 * (|(a : ℝ)| + |(b : ℝ)|)) * |(a : ℝ) + (b : ℝ) * Real.sqrt 2| := mul_comm _ _
    have hden_pos : 0 < |(a : ℝ)| + |(b : ℝ)| := by
      have hb_pos : 0 < |(b : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hb)
      linarith [abs_nonneg (a : ℝ)]
    have hrew : (1 / 2 : ℝ) * (|(a : ℝ)| + |(b : ℝ)|)⁻¹ = (2 * (|(a : ℝ)| + |(b : ℝ)|))⁻¹ := by
      field_simp [hden_pos.ne']
    rw [hrew]
    exact (inv_le_iff_one_le_mul₀' (by positivity)).mpr hmul_one

/-- The resonant planar frequency vector $(1, 1) \in \mathbb{R}^2$ is not $(\gamma,
\tau)$-Diophantine for any $\gamma, \tau \in \mathbb{R}$. -/
theorem not_isDiophantineVector_one_one (γ τ : ℝ) :
    ¬ IsDiophantineVector ![1, 1] γ τ := by
  intro h
  let k : Fin 2 → ℤ := ![1, -1]
  have hk : k ≠ 0 := by
    intro hk0
    have h0 : k 0 = 0 := congrFun hk0 0
    simp [k] at h0
  apply h.freqPairing_ne_zero hk
  rw [freqPairing_def, Fin.sum_univ_two]
  simp [k]

/-- Nontrivial positive witness for `Dynamics.IsDiophantineVector` on $\mathrm{Fin}\,2 \to
\mathbb{R}$. -/
theorem exists_nontrivial_isDiophantineVector :
    ∃ (ω : Fin 2 → ℝ) (γ τ : ℝ), IsDiophantineVector ω γ τ :=
  ⟨![1, Real.sqrt 2], 1 / 2, 1, isDiophantineVector_one_sqrt_two⟩

/-- Nontrivial negative witness for `Dynamics.IsDiophantineVector` on $\mathrm{Fin}\,2 \to
\mathbb{R}$. -/
theorem exists_nontrivial_not_isDiophantineVector :
    ∃ ω : Fin 2 → ℝ, ∀ γ τ : ℝ, ¬ IsDiophantineVector ω γ τ :=
  ⟨![1, 1], not_isDiophantineVector_one_one⟩

end PlanarWitnesses

/-! ### Rüssmann's analytic strip summability estimate for Fourier homological equations -/

section RussmannEstimate

/-- Elementary convex optimization bound $x^\alpha e^{-\beta x} \le (\alpha / (e\beta))^\alpha$
for all $\alpha \ge 0$, $\beta > 0$, and $x > 0$ (with $0^0 = 1$ at $\alpha = 0$). -/
theorem rpow_mul_exp_neg_le {α β x : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hx : 0 < x) :
    x ^ α * Real.exp (-β * x) ≤ (α / (Real.exp 1 * β)) ^ α := by
  rcases hα.eq_or_lt with rfl | hα_pos
  · simp only [Real.rpow_zero, one_mul]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  · have hu_pos : 0 < β * x / α := by positivity
    have h1 : β * x / α ≤ Real.exp (-1) * Real.exp (β * x / α) := by
      calc
        β * x / α = (β * x / α - 1) + 1 := by ring
        _ ≤ Real.exp (β * x / α - 1) := Real.add_one_le_exp _
        _ = Real.exp (-1) * Real.exp (β * x / α) := by
            rw [sub_eq_neg_add, Real.exp_add]
    have hpow := Real.rpow_le_rpow hu_pos.le h1 hα_pos.le
    have h_lhs : (β * x / α) ^ α = (β / α) ^ α * x ^ α := by
      rw [show β * x / α = (β / α) * x by ring,
        Real.mul_rpow (by positivity) hx.le]
    have h_rhs : (Real.exp (-1) * Real.exp (β * x / α)) ^ α =
        (Real.exp 1)⁻¹ ^ α * Real.exp (β * x) := by
      rw [Real.mul_rpow (Real.exp_nonneg _) (Real.exp_nonneg _), Real.exp_neg,
        ← Real.exp_mul, div_mul_cancel₀ _ hα_pos.ne']
    rw [h_lhs, h_rhs] at hpow
    have hscale : 0 < (α / β) ^ α * Real.exp (-β * x) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hpow hscale.le
    have hcancel_lhs :
        ((α / β) ^ α * Real.exp (-β * x)) * ((β / α) ^ α * x ^ α) =
          x ^ α * Real.exp (-β * x) := by
      have hab : (α / β) ^ α * (β / α) ^ α = 1 := by
        rw [← Real.mul_rpow (by positivity) (by positivity),
          div_mul_div_cancel₀ hβ.ne', div_self hα_pos.ne', Real.one_rpow]
      calc
        ((α / β) ^ α * Real.exp (-β * x)) * ((β / α) ^ α * x ^ α)
          = ((α / β) ^ α * (β / α) ^ α) * (x ^ α * Real.exp (-β * x)) := by ring
        _ = x ^ α * Real.exp (-β * x) := by rw [hab, one_mul]
    have hcancel_rhs :
        ((α / β) ^ α * Real.exp (-β * x)) * ((Real.exp 1)⁻¹ ^ α * Real.exp (β * x)) =
          (α / (Real.exp 1 * β)) ^ α := by
      have hexp : Real.exp (-β * x) * Real.exp (β * x) = 1 := by
        rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
      have hbase : (α / β) ^ α * (Real.exp 1)⁻¹ ^ α = (α / (Real.exp 1 * β)) ^ α := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        congr 1
        ring
      calc
        ((α / β) ^ α * Real.exp (-β * x)) * ((Real.exp 1)⁻¹ ^ α * Real.exp (β * x))
          = ((α / β) ^ α * (Real.exp 1)⁻¹ ^ α) * (Real.exp (-β * x) * Real.exp (β * x)) := by
              ring
        _ = (α / (Real.exp 1 * β)) ^ α := by rw [hexp, mul_one, hbase]
    rwa [hcancel_lhs, hcancel_rhs] at hmul

private lemma summable_int_pow_natAbs {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun m : ℤ ↦ r ^ m.natAbs) := by
  refine Summable.of_nat_of_neg ?_ ?_
  · simpa using summable_geometric_of_lt_one hr0 hr1
  · simpa using summable_geometric_of_lt_one hr0 hr1

private lemma tsum_int_pow_natAbs {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' m : ℤ, r ^ m.natAbs) = (1 + r) / (1 - r) := by
  let f : ℤ → ℝ := fun m ↦ r ^ m.natAbs
  have hg : Summable (fun n : ℕ ↦ r ^ n) := summable_geometric_of_lt_one hr0 hr1
  have h1 : Summable (fun n : ℕ ↦ f n) := by simpa [f] using hg
  have h2 : Summable (fun n : ℕ ↦ f (-n)) := by simpa [f] using hg
  change (∑' m : ℤ, f m) = (1 + r) / (1 - r)
  rw [Summable.tsum_of_nat_of_neg (f := f) h1 h2]
  have hs1 : (∑' n : ℕ, f n) = (1 - r)⁻¹ := by
    simpa [f] using tsum_geometric_of_lt_one hr0 hr1
  have hs2 : (∑' n : ℕ, f (-n)) = (1 - r)⁻¹ := by
    simpa [f] using tsum_geometric_of_lt_one hr0 hr1
  have hs0 : f 0 = 1 := by simp [f]
  rw [hs1, hs2, hs0]
  have hsub : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
  field_simp [hsub]
  ring

private def optionIntEquiv (α : Type*) : (Option α → ℤ) ≃ ℤ × (α → ℤ) where
  toFun k := (k none, fun a ↦ k (some a))
  invFun p := Option.elim' p.1 p.2
  left_inv k := by
    ext x
    cases x <;> rfl
  right_inv p := by
    ext <;> rfl

private lemma summable_and_tsum_pow_intL1Norm {ι : Type*} [Fintype ι] {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k : ι → ℤ ↦ r ^ intL1Norm k) ∧
      (∑' k : ι → ℤ, r ^ intL1Norm k) = ((1 + r) / (1 - r)) ^ Fintype.card ι := by
  refine Fintype.induction_empty_option
    (P := fun α _ ↦ Summable (fun k : α → ℤ ↦ r ^ intL1Norm k) ∧
      (∑' k : α → ℤ, r ^ intL1Norm k) = ((1 + r) / (1 - r)) ^ Fintype.card α)
    ?_ ?_ ?_ ι
  · intro α β _ e ih
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    let E : (β → ℤ) ≃ (α → ℤ) :=
      { toFun k := k ∘ e
        invFun k := k ∘ e.symm
        left_inv k := by ext b; simp
        right_inv k := by ext a; simp }
    have hfun : (fun k : β → ℤ ↦ r ^ intL1Norm k) =
        (fun k : α → ℤ ↦ r ^ intL1Norm k) ∘ E := by
      ext k
      simp [E, intL1Norm_comp_equiv e k]
    have hcard : Fintype.card β = Fintype.card α := Fintype.card_congr e.symm
    refine ⟨?_, ?_⟩
    · rw [hfun]
      exact E.summable_iff.mpr ih.1
    · calc
        (∑' k : β → ℤ, r ^ intL1Norm k)
          = ∑' k : β → ℤ, r ^ intL1Norm (E k) :=
              tsum_congr fun k ↦ by rw [show E k = k ∘ e from rfl, intL1Norm_comp_equiv e k]
        _ = ∑' k : α → ℤ, r ^ intL1Norm k := E.tsum_eq (fun k : α → ℤ ↦ r ^ intL1Norm k)
        _ = ((1 + r) / (1 - r)) ^ Fintype.card β := by rw [ih.2, hcard]
  · refine ⟨Summable.of_finite, ?_⟩
    rw [tsum_fintype, Finset.univ_unique, Finset.sum_singleton,
      intL1Norm_eq_zero.mpr (Subsingleton.elim _ _), pow_zero, Fintype.card_eq_zero, pow_zero]
  · intro α _ ih
    let E := optionIntEquiv α
    let prodFn : ℤ × (α → ℤ) → ℝ := fun p ↦ r ^ p.1.natAbs * r ^ intL1Norm p.2
    have h1d := summable_int_pow_natAbs hr0 hr1
    have hprod_sum : Summable prodFn :=
      h1d.mul_of_nonneg ih.1 (fun _ ↦ pow_nonneg hr0 _) (fun _ ↦ pow_nonneg hr0 _)
    have hsplit : ∀ k : Option α → ℤ, r ^ intL1Norm k = prodFn (E k) := by
      intro k
      rw [intL1Norm_def, Fintype.sum_option, pow_add]
      rfl
    refine ⟨?_, ?_⟩
    · rw [show (fun k : Option α → ℤ ↦ r ^ intL1Norm k) = prodFn ∘ E by ext k; exact hsplit k]
      exact E.summable_iff.mpr hprod_sum
    · calc
        (∑' k : Option α → ℤ, r ^ intL1Norm k)
          = ∑' k : Option α → ℤ, prodFn (E k) := tsum_congr hsplit
        _ = ∑' p : ℤ × (α → ℤ), prodFn p := E.tsum_eq prodFn
        _ = ((1 + r) / (1 - r)) ^ Fintype.card (Option α) := by
              rw [← h1d.tsum_mul_tsum ih.1 hprod_sum,
                tsum_int_pow_natAbs hr0 hr1, ih.2, Fintype.card_option, pow_succ']

variable {ι : Type*} [Fintype ι]

/-- Fourier-space inverse $\hat{u}_k$ solving the linear homological equation
$(i\langle k, \omega \rangle)\hat{u}_k = \hat{g}_k$ with zero mean $\hat{u}_0 = 0$: defined as $0$
at $k = 0$ and $\hat{g}_k / (i\langle k, \omega \rangle)$ for $k \ne 0$. -/
noncomputable def homologicalFourierSol (ω : ι → ℝ) (gHat : (ι → ℤ) → ℂ) (k : ι → ℤ) : ℂ :=
  @ite ℂ (k = 0) (Classical.propDecidable (k = 0)) 0
    (gHat k / (Complex.I * (freqPairing k ω : ℂ)))

/-- Definitional formula for `Dynamics.homologicalFourierSol`. -/
lemma homologicalFourierSol_def (ω : ι → ℝ) (gHat : (ι → ℤ) → ℂ) (k : ι → ℤ) :
    homologicalFourierSol ω gHat k =
      @ite ℂ (k = 0) (Classical.propDecidable (k = 0)) 0
        (gHat k / (Complex.I * (freqPairing k ω : ℂ))) :=
  rfl

/-- The zeroth Fourier mode of `Dynamics.homologicalFourierSol` is $0$. -/
@[simp, grind =]
lemma homologicalFourierSol_zero (ω : ι → ℝ) (gHat : (ι → ℤ) → ℂ) :
    homologicalFourierSol ω gHat 0 = 0 := by
  simp [homologicalFourierSol]

/-- Explicit formula for `Dynamics.homologicalFourierSol` at any nonzero multi-index $k \ne 0$. -/
@[grind =]
lemma homologicalFourierSol_of_ne_zero (ω : ι → ℝ) (gHat : (ι → ℤ) → ℂ) {k : ι → ℤ}
    (hk : k ≠ 0) :
    homologicalFourierSol ω gHat k = gHat k / (Complex.I * (freqPairing k ω : ℂ)) := by
  simp [homologicalFourierSol, hk]

/-- The Fourier homological solution for zero data vanishes identically. -/
@[simp, grind =]
lemma homologicalFourierSol_zero_fun (ω : ι → ℝ) (k : ι → ℤ) :
    homologicalFourierSol ω (fun _ ↦ 0) k = 0 := by
  by_cases hk : k = 0 <;> simp [homologicalFourierSol, hk]

/-- When $\omega$ is $(\gamma, \tau)$-Diophantine and $\hat{g}_0 = 0$, the Fourier family
`Dynamics.homologicalFourierSol` solves $(i\langle k, \omega \rangle)\hat{u}_k = \hat{g}_k$ for all
$k \in \mathbb{Z}^\iota$. -/
theorem mul_homologicalFourierSol_eq {ω : ι → ℝ} {γ τ : ℝ} {gHat : (ι → ℤ) → ℂ}
    (hω : IsDiophantineVector ω γ τ) (hg0 : gHat 0 = 0) (k : ι → ℤ) :
    (Complex.I * (freqPairing k ω : ℂ)) * homologicalFourierSol ω gHat k = gHat k := by
  by_cases hk : k = 0
  · subst hk
    simp [hg0]
  · rw [homologicalFourierSol_of_ne_zero ω gHat hk]
    have hne : Complex.I * (freqPairing k ω : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (hω.freqPairing_ne_zero hk))
    exact mul_div_cancel₀ (gHat k) hne

/-- Uniqueness of the zero-mean Fourier homological solution when $\omega$ is
$(\gamma, \tau)$-Diophantine. -/
theorem eq_homologicalFourierSol_of_mul_eq {ω : ι → ℝ} {γ τ : ℝ} {gHat uHat : (ι → ℤ) → ℂ}
    (hω : IsDiophantineVector ω γ τ) (hu0 : uHat 0 = 0)
    (hu : ∀ k : ι → ℤ, (Complex.I * (freqPairing k ω : ℂ)) * uHat k = gHat k) :
    uHat = homologicalFourierSol ω gHat := by
  ext k
  by_cases hk : k = 0
  · subst hk
    simp [hu0]
  · rw [homologicalFourierSol_of_ne_zero ω gHat hk, ← hu k]
    have hne : Complex.I * (freqPairing k ω : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (hω.freqPairing_ne_zero hk))
    exact (mul_div_cancel_left₀ (uHat k) hne).symm

private lemma norm_homologicalFourierSol_mul_exp_le {ω : ι → ℝ} {γ τ s σ M : ℝ}
    {gHat : (ι → ℤ) → ℂ} (hω : IsDiophantineVector ω γ τ) (hσ : 0 < σ) (hM : 0 ≤ M)
    (hg : ∀ k : ι → ℤ, k ≠ 0 → ‖gHat k‖ ≤ M * Real.exp (-s * intL1Norm k)) (k : ι → ℤ) :
    ‖homologicalFourierSol ω gHat k‖ * Real.exp ((s - σ) * intL1Norm k) ≤
      γ⁻¹ * M * (2 * τ / (Real.exp 1 * σ)) ^ τ * (Real.exp (-(σ / 2))) ^ intL1Norm k := by
  have hγ_inv : 0 ≤ γ⁻¹ := inv_nonneg.mpr hω.gamma_pos.le
  have hfac_nonneg : 0 ≤ (2 * τ / (Real.exp 1 * σ)) ^ τ :=
    Real.rpow_nonneg (div_nonneg (mul_nonneg zero_le_two hω.tau_nonneg) (by positivity)) τ
  by_cases hk : k = 0
  · subst hk
    simp only [homologicalFourierSol_zero, norm_zero, zero_mul, intL1Norm_zero, pow_zero, mul_one]
    exact mul_nonneg (mul_nonneg hγ_inv hM) hfac_nonneg
  · rw [homologicalFourierSol_of_ne_zero ω gHat hk, norm_div, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, div_eq_mul_inv]
    have hk_pos : (0 : ℝ) < intL1Norm k := by exact_mod_cast intL1Norm_pos_iff.mpr hk
    have h1 := mul_le_mul (hg k hk) (hω.inv_abs_freqPairing_le hk) (inv_nonneg.mpr (abs_nonneg _))
      (mul_nonneg hM (Real.exp_nonneg _))
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg ((s - σ) * intL1Norm k))
    have hrpow_bound :
        (intL1Norm k : ℝ) ^ τ * Real.exp (-(σ / 2) * intL1Norm k) ≤
          (2 * τ / (Real.exp 1 * σ)) ^ τ := by
      have hb := rpow_mul_exp_neg_le hω.tau_nonneg (half_pos hσ) hk_pos
      convert hb using 2
      field_simp [hσ.ne']
    have hexp_split :
        Real.exp (-s * intL1Norm k) * Real.exp ((s - σ) * intL1Norm k) =
          Real.exp (-(σ / 2) * intL1Norm k) * (Real.exp (-(σ / 2))) ^ intL1Norm k := by
      rw [← Real.exp_add, ← Real.exp_natCast_mul, ← Real.exp_add]
      congr 1
      ring
    calc
      ‖gHat k‖ * |freqPairing k ω|⁻¹ * Real.exp ((s - σ) * intL1Norm k)
        ≤ M * Real.exp (-s * intL1Norm k) * (γ⁻¹ * (intL1Norm k : ℝ) ^ τ) *
            Real.exp ((s - σ) * intL1Norm k) := h2
      _ = γ⁻¹ * M * ((intL1Norm k : ℝ) ^ τ * Real.exp (-(σ / 2) * intL1Norm k)) *
            (Real.exp (-(σ / 2))) ^ intL1Norm k := by
            calc
              M * Real.exp (-s * intL1Norm k) * (γ⁻¹ * (intL1Norm k : ℝ) ^ τ) *
                  Real.exp ((s - σ) * intL1Norm k)
                = γ⁻¹ * M * (intL1Norm k : ℝ) ^ τ *
                    (Real.exp (-s * intL1Norm k) * Real.exp ((s - σ) * intL1Norm k)) := by ring
              _ = γ⁻¹ * M * ((intL1Norm k : ℝ) ^ τ * Real.exp (-(σ / 2) * intL1Norm k)) *
                    (Real.exp (-(σ / 2))) ^ intL1Norm k := by
                    rw [hexp_split]
                    ring
      _ ≤ γ⁻¹ * M * (2 * τ / (Real.exp 1 * σ)) ^ τ * (Real.exp (-(σ / 2))) ^ intL1Norm k := by
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (Real.exp_nonneg _) _)
            exact mul_le_mul_of_nonneg_left hrpow_bound (mul_nonneg hγ_inv hM)

/-- Summability of the weighted Fourier homological solution
$(|\hat{u}_k| e^{(s - \sigma)|k|_1})_{k \in \mathbb{Z}^\iota}$ on a shrunk analytic strip. -/
theorem summable_norm_homologicalFourierSol_mul_exp {ω : ι → ℝ} {γ τ s σ M : ℝ}
    {gHat : (ι → ℤ) → ℂ} (hω : IsDiophantineVector ω γ τ) (hσ : 0 < σ) (hM : 0 ≤ M)
    (hg : ∀ k : ι → ℤ, k ≠ 0 → ‖gHat k‖ ≤ M * Real.exp (-s * intL1Norm k)) :
    Summable (fun k : ι → ℤ ↦ ‖homologicalFourierSol ω gHat k‖ *
      Real.exp ((s - σ) * intL1Norm k)) := by
  have hr0 : 0 ≤ Real.exp (-(σ / 2)) := Real.exp_nonneg _
  have hr1 : Real.exp (-(σ / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hdom := (summable_and_tsum_pow_intL1Norm (ι := ι) hr0 hr1).1.mul_left
    (γ⁻¹ * M * (2 * τ / (Real.exp 1 * σ)) ^ τ)
  exact Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))
    (norm_homologicalFourierSol_mul_exp_le hω hσ hM hg) hdom

/-- Rüssmann's quantitative small-divisor strip summability bound for the weighted Fourier
homological solution: the weighted $\ell^1$-norm is at most
$\gamma^{-1} M (2\tau / (e\sigma))^\tau (1 + 4/\sigma)^{|\iota|}$. -/
theorem tsum_norm_homologicalFourierSol_mul_exp_le {ω : ι → ℝ} {γ τ s σ M : ℝ}
    {gHat : (ι → ℤ) → ℂ} (hω : IsDiophantineVector ω γ τ) (hσ : 0 < σ) (hM : 0 ≤ M)
    (hg : ∀ k : ι → ℤ, k ≠ 0 → ‖gHat k‖ ≤ M * Real.exp (-s * intL1Norm k)) :
    (∑' k : ι → ℤ, ‖homologicalFourierSol ω gHat k‖ * Real.exp ((s - σ) * intL1Norm k)) ≤
      γ⁻¹ * M * (2 * τ / (Real.exp 1 * σ)) ^ τ * (1 + 4 / σ) ^ Fintype.card ι := by
  set r : ℝ := Real.exp (-(σ / 2))
  set C₀ : ℝ := γ⁻¹ * M * (2 * τ / (Real.exp 1 * σ)) ^ τ
  have hC₀ : 0 ≤ C₀ := mul_nonneg (mul_nonneg (inv_nonneg.mpr hω.gamma_pos.le) hM)
    (Real.rpow_nonneg (div_nonneg (mul_nonneg zero_le_two hω.tau_nonneg) (by positivity)) τ)
  have hr0 : 0 ≤ r := Real.exp_nonneg _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  obtain ⟨hsum_pow, htsum_pow⟩ := summable_and_tsum_pow_intL1Norm (ι := ι) hr0 hr1
  have hsum_lhs := summable_norm_homologicalFourierSol_mul_exp hω hσ hM hg
  have htsum_le := Summable.tsum_le_tsum
    (norm_homologicalFourierSol_mul_exp_le hω hσ hM hg) hsum_lhs (hsum_pow.mul_left C₀)
  rw [tsum_mul_left, htsum_pow] at htsum_le
  have hgeom_le : (1 + r) / (1 - r) ≤ 1 + 4 / σ := by
    have hexp_lb : 1 + σ / 2 ≤ Real.exp (σ / 2) := by
      simpa [add_comm] using Real.add_one_le_exp (σ / 2)
    have hr_inv : r = (Real.exp (σ / 2))⁻¹ := by
      simp [r, Real.exp_neg]
    have hexp_gt : 1 < Real.exp (σ / 2) := by linarith
    have hfrac_eq : (1 + r) / (1 - r) = 1 + 2 / (Real.exp (σ / 2) - 1) := by
      rw [hr_inv]
      have hne1 : Real.exp (σ / 2) ≠ 0 := (Real.exp_pos _).ne'
      have hne2 : Real.exp (σ / 2) - 1 ≠ 0 := sub_ne_zero.mpr hexp_gt.ne'
      field_simp [hne1, hne2]
      ring
    rw [hfrac_eq]
    have hdiv_le : 2 / (Real.exp (σ / 2) - 1) ≤ 4 / σ := by
      rw [div_le_div_iff₀ (by linarith) hσ]
      linarith
    linarith
  have hpow_le : ((1 + r) / (1 - r)) ^ Fintype.card ι ≤ (1 + 4 / σ) ^ Fintype.card ι :=
    pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) hgeom_le _
  exact htsum_le.trans (mul_le_mul_of_nonneg_left hpow_le hC₀)

/-- Combined Rüssmann small-divisor theorem for Fourier homological equations: algebraic solution,
zero-mean uniqueness, summability on any shrunk strip, and explicit norm bound. -/
theorem russmann_homologicalFourierSol_estimate {ω : ι → ℝ} {γ τ s σ M : ℝ}
    {gHat : (ι → ℤ) → ℂ} (hω : IsDiophantineVector ω γ τ) (hσ : 0 < σ) (hM : 0 ≤ M)
    (hg0 : gHat 0 = 0)
    (hg : ∀ k : ι → ℤ, k ≠ 0 → ‖gHat k‖ ≤ M * Real.exp (-s * intL1Norm k)) :
    (∀ k : ι → ℤ, (Complex.I * (freqPairing k ω : ℂ)) * homologicalFourierSol ω gHat k = gHat k) ∧
      (∀ uHat : (ι → ℤ) → ℂ, uHat 0 = 0 →
        (∀ k : ι → ℤ, (Complex.I * (freqPairing k ω : ℂ)) * uHat k = gHat k) →
          uHat = homologicalFourierSol ω gHat) ∧
      Summable (fun k : ι → ℤ ↦ ‖homologicalFourierSol ω gHat k‖ *
        Real.exp ((s - σ) * intL1Norm k)) ∧
      (∑' k : ι → ℤ, ‖homologicalFourierSol ω gHat k‖ * Real.exp ((s - σ) * intL1Norm k)) ≤
        γ⁻¹ * M * (2 * τ / (Real.exp 1 * σ)) ^ τ * (1 + 4 / σ) ^ Fintype.card ι :=
  ⟨mul_homologicalFourierSol_eq hω hg0,
    fun _ hu0 hu ↦ eq_homologicalFourierSol_of_mul_eq hω hu0 hu,
    summable_norm_homologicalFourierSol_mul_exp hω hσ hM hg,
    tsum_norm_homologicalFourierSol_mul_exp_le hω hσ hM hg⟩

end RussmannEstimate

/-! ### Hyperbolic normal homological equation via the Laplace resolvent -/

section LaplaceResolvent

/-- The Laplace resolvent $w(\theta) = \int_0^\infty e^{-\lambda t} g(\theta - t\omega)\,dt$
inverting the hyperbolic normal homological operator $\partial_\omega + \lambda$. -/
noncomputable def laplaceResolvent {E : Type*} [Sub E] [SMul ℝ E]
    (lam : ℝ) (ω : E) (g : E → ℝ) (θ : E) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * g (θ - t • ω)

/-- Definitional formula for `Dynamics.laplaceResolvent`. -/
lemma laplaceResolvent_def {E : Type*} [Sub E] [SMul ℝ E]
    (lam : ℝ) (ω : E) (g : E → ℝ) (θ : E) :
    laplaceResolvent lam ω g θ = ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * g (θ - t • ω) :=
  rfl

/-- The Laplace resolvent of the zero function vanishes identically. -/
@[simp, grind =]
lemma laplaceResolvent_zero {E : Type*} [Sub E] [SMul ℝ E] (lam : ℝ) (ω : E) (θ : E) :
    laplaceResolvent lam ω (fun _ ↦ 0) θ = 0 := by
  simp [laplaceResolvent]

/-- Closed-form evaluation of `Dynamics.laplaceResolvent` on constant functions when
$\lambda > 0$. -/
theorem laplaceResolvent_const {E : Type*} [Sub E] [SMul ℝ E] {lam : ℝ} (hlam : 0 < lam)
    (ω : E) (c : ℝ) (θ : E) :
    laplaceResolvent lam ω (fun _ ↦ c) θ = lam⁻¹ * c := by
  rw [laplaceResolvent_def]
  simp_rw [mul_comm _ c]
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0]
  simp [div_eq_mul_inv, mul_comm]

/-- Translation periodicity of `Dynamics.laplaceResolvent`: any period vector $p$ of $g$ is a
period vector of $w = \mathrm{laplaceResolvent}\,\lambda\,\omega\,g$. -/
theorem laplaceResolvent_add_period {E : Type*} [AddCommGroup E] [SMul ℝ E]
    {lam : ℝ} {ω p : E} {g : E → ℝ} (hp : ∀ θ : E, g (θ + p) = g θ) (θ : E) :
    laplaceResolvent lam ω g (θ + p) = laplaceResolvent lam ω g θ := by
  rw [laplaceResolvent_def, laplaceResolvent_def]
  congr 1
  ext t
  rw [show θ + p - t • ω = (θ - t • ω) + p by abel, hp]

/-- `Function.Periodic` wrapper for `Dynamics.laplaceResolvent_add_period`. -/
theorem laplaceResolvent_periodic {E : Type*} [AddCommGroup E] [SMul ℝ E]
    {lam : ℝ} {ω p : E} {g : E → ℝ} (hp : Function.Periodic g p) :
    Function.Periodic (laplaceResolvent lam ω g) p :=
  laplaceResolvent_add_period hp

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [IsTopologicalAddGroup E]
  [Module ℝ E] [ContinuousSMul ℝ E]

private lemma integrableOn_exp_mul_shift_Ioi {lam M : ℝ} (ω : E) {g : E → ℝ}
    (hlam : 0 < lam) (hg_cont : Continuous g) (hg_bdd : ∀ θ : E, |g θ| ≤ M) (θ : E) (c : ℝ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-lam * t) * g (θ - t • ω)) (Ioi c) := by
  have hM : 0 ≤ M := (abs_nonneg (g 0)).trans (hg_bdd 0)
  have hdom : IntegrableOn (fun t : ℝ ↦ M * Real.exp (-lam * t)) (Ioi c) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) c).const_mul M
  have hcont : Continuous (fun t : ℝ ↦ Real.exp (-lam * t) * g (θ - t • ω)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (hg_cont.comp (continuous_const.sub (continuous_id.smul continuous_const)))
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
  exact mul_le_mul_of_nonneg_right (hg_bdd _) (Real.exp_nonneg _)

/-- For $\lambda > 0$ and bounded continuous $g$, the Laplace resolvent integrand
$t \mapsto e^{-\lambda t} g(\theta - t\omega)$ is integrable on $(0, \infty)$. -/
theorem integrableOn_laplaceResolvent_integrand {lam M : ℝ} (ω : E) {g : E → ℝ}
    (hlam : 0 < lam) (hg_cont : Continuous g) (hg_bdd : ∀ θ : E, |g θ| ≤ M) (θ : E) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-lam * t) * g (θ - t • ω)) (Ioi 0) :=
  integrableOn_exp_mul_shift_Ioi ω hlam hg_cont hg_bdd θ 0

/-- Supremum bound $|w(\theta)| \le \lambda^{-1} M$ for the Laplace resolvent of a continuous
function bounded by $M$. -/
theorem abs_laplaceResolvent_le {lam M : ℝ} (ω : E) {g : E → ℝ}
    (hlam : 0 < lam) (hg_cont : Continuous g) (hg_bdd : ∀ θ : E, |g θ| ≤ M) (θ : E) :
    |laplaceResolvent lam ω g θ| ≤ lam⁻¹ * M := by
  have hint := (integrableOn_laplaceResolvent_integrand ω hlam hg_cont hg_bdd θ).norm
  have hdom : IntegrableOn (fun t : ℝ ↦ M * Real.exp (-lam * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0).const_mul M
  calc
    |laplaceResolvent lam ω g θ|
      = ‖∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * g (θ - t • ω)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ t in Ioi (0 : ℝ), ‖Real.exp (-lam * t) * g (θ - t • ω)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioi (0 : ℝ), M * Real.exp (-lam * t) := by
        refine setIntegral_mono_on hint hdom measurableSet_Ioi fun t _ ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
        exact mul_le_mul_of_nonneg_right (hg_bdd _) (Real.exp_nonneg _)
    _ = M * ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) := integral_const_mul M _
    _ = lam⁻¹ * M := by
        rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0]
        simp [div_eq_mul_inv]
        ring

private lemma laplaceResolvent_add_smul {lam M : ℝ} (ω : E) {g : E → ℝ}
    (hlam : 0 < lam) (hg_cont : Continuous g) (hg_bdd : ∀ θ : E, |g θ| ≤ M) (θ : E) (s : ℝ) :
    laplaceResolvent lam ω g (θ + s • ω) =
      Real.exp (-lam * s) *
        (laplaceResolvent lam ω g θ + ∫ r in (0 : ℝ)..s, Real.exp (lam * r) * g (θ + r • ω)) := by
  let F : ℝ → ℝ := fun u ↦ Real.exp (-lam * u) * g (θ - u • ω)
  have hF_cont : Continuous F :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (hg_cont.comp (continuous_const.sub (continuous_id.smul continuous_const)))
  have hF_int : ∀ c : ℝ, IntegrableOn F (Ioi c) :=
    integrableOn_exp_mul_shift_Ioi ω hlam hg_cont hg_bdd θ
  have hshift_integrand : ∀ t : ℝ,
      Real.exp (-lam * t) * g (θ + s • ω - t • ω) = Real.exp (-lam * s) * F (t - s) := by
    intro t
    have hvec : θ + s • ω - t • ω = θ - (t - s) • ω := by
      rw [sub_smul]
      abel
    have hexp : Real.exp (-lam * t) = Real.exp (-lam * s) * Real.exp (-lam * (t - s)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    simp only [F, hvec, hexp, mul_assoc]
  have hmap : (∫ t in Ioi (0 : ℝ), F (t - s)) = ∫ u in Ioi (-s), F u := by
    let emb : MeasurableEmbedding (fun t : ℝ ↦ t + -s) :=
      (Homeomorph.addRight (-s)).isClosedEmbedding.measurableEmbedding
    have h1 := emb.setIntegral_map (μ := volume) F (Ioi (-s))
    rw [map_add_right_eq_self (volume : Measure ℝ) (-s)] at h1
    have hpre : (fun t : ℝ ↦ t + -s) ⁻¹' Ioi (-s) = Ioi (0 : ℝ) := by
      ext t
      simp
    simpa [hpre, sub_eq_add_neg] using h1.symm
  have hsplit : (∫ u in Ioi (-s), F u) =
      (∫ u in Ioi (0 : ℝ), F u) + ∫ u in (-s)..(0 : ℝ), F u := by
    rcases le_total 0 s with hs | hs
    · have hns : -s ≤ 0 := neg_nonpos.mpr hs
      have hunion : Ioc (-s) (0 : ℝ) ∪ Ioi (0 : ℝ) = Ioi (-s) := Ioc_union_Ioi_eq_Ioi hns
      have hdisj : Disjoint (Ioc (-s) (0 : ℝ)) (Ioi (0 : ℝ)) := Ioc_disjoint_Ioi le_rfl
      have hIoc_int : IntegrableOn F (Ioc (-s) 0) := hF_cont.integrableOn_Ioc
      rw [← hunion, setIntegral_union hdisj measurableSet_Ioi hIoc_int (hF_int 0),
        intervalIntegral.integral_of_le hns, add_comm]
    · have hns : 0 ≤ -s := neg_nonneg.mpr hs
      have hunion : Ioc (0 : ℝ) (-s) ∪ Ioi (-s) = Ioi (0 : ℝ) := Ioc_union_Ioi_eq_Ioi hns
      have hdisj : Disjoint (Ioc (0 : ℝ) (-s)) (Ioi (-s)) := Ioc_disjoint_Ioi le_rfl
      have hIoc_int : IntegrableOn F (Ioc 0 (-s)) := hF_cont.integrableOn_Ioc
      have h0_eq : (∫ u in Ioi (0 : ℝ), F u) =
          (∫ u in Ioc (0 : ℝ) (-s), F u) + ∫ u in Ioi (-s), F u := by
        rw [← hunion, setIntegral_union hdisj measurableSet_Ioi hIoc_int (hF_int (-s))]
      have hivl : (∫ u in (-s)..(0 : ℝ), F u) = -∫ u in Ioc (0 : ℝ) (-s), F u := by
        rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hns]
      linarith
  have hneg_ivl : (∫ u in (-s)..(0 : ℝ), F u) =
      ∫ r in (0 : ℝ)..s, Real.exp (lam * r) * g (θ + r • ω) := by
    have hcomp := (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := s) (f := F)).symm
    rw [neg_zero] at hcomp
    refine hcomp.trans (intervalIntegral.integral_congr fun r _ ↦ ?_)
    dsimp [F]
    rw [neg_smul, sub_neg_eq_add]
    congr 2
    ring
  calc
    laplaceResolvent lam ω g (θ + s • ω)
      = ∫ t in Ioi (0 : ℝ), Real.exp (-lam * s) * F (t - s) := by
          rw [laplaceResolvent_def]
          exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ hshift_integrand t
    _ = Real.exp (-lam * s) * ∫ t in Ioi (0 : ℝ), F (t - s) := integral_const_mul _ _
    _ = Real.exp (-lam * s) *
          (laplaceResolvent lam ω g θ + ∫ r in (0 : ℝ)..s, Real.exp (lam * r) * g (θ + r • ω)) := by
          rw [hmap, hsplit, hneg_ivl, laplaceResolvent_def]

/-- Directional derivative along $\omega$: for every $\theta \in E$ and $s \in \mathbb{R}$, the
function $\tau \mapsto w(\theta + \tau\omega)$ has derivative
$g(\theta + s\omega) - \lambda w(\theta + s\omega)$ at $\tau = s$. -/
theorem hasDerivAt_laplaceResolvent_line {lam M : ℝ} (ω : E) {g : E → ℝ}
    (hlam : 0 < lam) (hg_cont : Continuous g) (hg_bdd : ∀ θ : E, |g θ| ≤ M) (θ : E) (s : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ laplaceResolvent lam ω g (θ + τ • ω))
      (g (θ + s • ω) - lam * laplaceResolvent lam ω g (θ + s • ω)) s := by
  let G : ℝ → ℝ := fun r ↦ Real.exp (lam * r) * g (θ + r • ω)
  have hG_cont : Continuous G :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (hg_cont.comp (continuous_const.add (continuous_id.smul continuous_const)))
  have hexp_d : HasDerivAt (fun τ : ℝ ↦ Real.exp (-lam * τ)) (-lam * Real.exp (-lam * s)) s := by
    simpa [mul_comm] using (((hasDerivAt_id s).const_mul (-lam)).exp)
  have hint_d : HasDerivAt
      (fun τ : ℝ ↦ laplaceResolvent lam ω g θ + ∫ r in (0 : ℝ)..τ, G r) (G s) s :=
    (hG_cont.integral_hasStrictDerivAt 0 s).hasDerivAt.const_add (laplaceResolvent lam ω g θ)
  have hprod_d := hexp_d.mul hint_d
  have hfun_eq : (fun τ : ℝ ↦ laplaceResolvent lam ω g (θ + τ • ω)) =
      fun τ : ℝ ↦ Real.exp (-lam * τ) *
        (laplaceResolvent lam ω g θ + ∫ r in (0 : ℝ)..τ, G r) := by
    ext τ
    exact laplaceResolvent_add_smul ω hlam hg_cont hg_bdd θ τ
  rw [hfun_eq]
  convert hprod_d using 1
  rw [laplaceResolvent_add_smul ω hlam hg_cont hg_bdd θ s]
  have hcancel : Real.exp (-lam * s) * G s = g (θ + s • ω) := by
    dsimp [G]
    rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
  linear_combination -hcancel

/-- Directional derivative at $s = 0$: $s \mapsto w(\theta + s\omega)$ has derivative
$g(\theta) - \lambda w(\theta)$ at $s = 0$. -/
theorem hasDerivAt_laplaceResolvent_line_zero {lam M : ℝ} (ω : E) {g : E → ℝ}
    (hlam : 0 < lam) (hg_cont : Continuous g) (hg_bdd : ∀ θ : E, |g θ| ≤ M) (θ : E) :
    HasDerivAt (fun s : ℝ ↦ laplaceResolvent lam ω g (θ + s • ω))
      (g θ - lam * laplaceResolvent lam ω g θ) 0 := by
  simpa using hasDerivAt_laplaceResolvent_line ω hlam hg_cont hg_bdd θ 0

/-- Pointwise hyperbolic normal homological identity
$\left.\frac{d}{ds}\right|_{s=0} w(\theta + s\omega) + \lambda w(\theta) = g(\theta)$. -/
theorem deriv_laplaceResolvent_line_zero_add {lam M : ℝ} (ω : E) {g : E → ℝ}
    (hlam : 0 < lam) (hg_cont : Continuous g) (hg_bdd : ∀ θ : E, |g θ| ≤ M) (θ : E) :
    deriv (fun s : ℝ ↦ laplaceResolvent lam ω g (θ + s • ω)) 0 +
      lam * laplaceResolvent lam ω g θ = g θ := by
  rw [(hasDerivAt_laplaceResolvent_line_zero ω hlam hg_cont hg_bdd θ).deriv]
  ring

/-- Global uniqueness of bounded solutions to the hyperbolic normal homological equation
$(\partial_\omega + \lambda)w = g$ for $\lambda > 0$. -/
theorem eq_laplaceResolvent_of_bounded_hasDerivAt {lam M B : ℝ} {ω : E} {g w : E → ℝ}
    (hlam : 0 < lam) (hg_cont : Continuous g) (hg_bdd : ∀ θ : E, |g θ| ≤ M)
    (hw_bdd : ∀ θ : E, |w θ| ≤ B)
    (hw_deriv : ∀ (θ : E) (s : ℝ),
      HasDerivAt (fun τ : ℝ ↦ w (θ + τ • ω)) (g (θ + s • ω) - lam * w (θ + s • ω)) s) :
    w = laplaceResolvent lam ω g := by
  ext θ
  let ϕ : ℝ → ℝ := fun s ↦
    Real.exp (lam * s) * (w (θ + s • ω) - laplaceResolvent lam ω g (θ + s • ω))
  have hϕ_deriv : ∀ s : ℝ, HasDerivAt ϕ 0 s := by
    intro s
    have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (lam * τ)) (lam * Real.exp (lam * s)) s := by
      simpa [mul_comm] using (((hasDerivAt_id s).const_mul lam).exp)
    have hdiff := (hw_deriv θ s).sub (hasDerivAt_laplaceResolvent_line ω hlam hg_cont hg_bdd θ s)
    convert hexp.mul hdiff using 1
    simp only [Pi.sub_apply]
    ring
  have hϕ_const : ∀ s : ℝ, ϕ s = ϕ 0 := fun s ↦
    is_const_of_deriv_eq_zero (fun τ ↦ (hϕ_deriv τ).differentiableAt)
      (fun τ ↦ (hϕ_deriv τ).deriv) s 0
  have hC_nonneg : 0 ≤ B + lam⁻¹ * M := by
    have hB : 0 ≤ B := (abs_nonneg (w 0)).trans (hw_bdd 0)
    have hM : 0 ≤ M := (abs_nonneg (g 0)).trans (hg_bdd 0)
    positivity
  have hϕ_bound : ∀ s : ℝ, ‖ϕ s‖ ≤ Real.exp (lam * s) * (B + lam⁻¹ * M) := by
    intro s
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
    calc
      |w (θ + s • ω) - laplaceResolvent lam ω g (θ + s • ω)|
        ≤ |w (θ + s • ω)| + |laplaceResolvent lam ω g (θ + s • ω)| := abs_sub _ _
      _ ≤ B + lam⁻¹ * M :=
          add_le_add (hw_bdd _) (abs_laplaceResolvent_le ω hlam hg_cont hg_bdd _)
  have h_lim : Tendsto ϕ atBot (𝓝 0) := by
    have hexp_lim : Tendsto (fun s : ℝ ↦ Real.exp (lam * s) * (B + lam⁻¹ * M)) atBot (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atBot hlam tendsto_id)).mul_const (B + lam⁻¹ * M)
    exact squeeze_zero_norm hϕ_bound hexp_lim
  have hϕ_const_lim : Tendsto ϕ atBot (𝓝 (ϕ 0)) :=
    tendsto_const_nhds.congr fun s ↦ (hϕ_const s).symm
  have hϕ0 : ϕ 0 = 0 := tendsto_nhds_unique hϕ_const_lim h_lim
  simpa [ϕ, sub_eq_zero] using hϕ0

/-- Complete hyperbolic normal homological theorem via the Laplace resolvent: integrability,
supremum norm bound $\lambda^{-1} M$, preservation of periods, directional derivative identity,
and uniqueness among bounded functions. -/
theorem hyperbolic_normal_homological_resolvent {lam M : ℝ} (ω : E) {g : E → ℝ}
    (hlam : 0 < lam) (hg_cont : Continuous g) (hg_bdd : ∀ θ : E, |g θ| ≤ M) :
    (∀ θ : E, IntegrableOn (fun t : ℝ ↦ Real.exp (-lam * t) * g (θ - t • ω)) (Ioi 0) ∧
        |laplaceResolvent lam ω g θ| ≤ lam⁻¹ * M) ∧
      (∀ p : E, (∀ θ : E, g (θ + p) = g θ) →
        ∀ θ : E, laplaceResolvent lam ω g (θ + p) = laplaceResolvent lam ω g θ) ∧
      (∀ θ : E, HasDerivAt (fun s : ℝ ↦ laplaceResolvent lam ω g (θ + s • ω))
          (g θ - lam * laplaceResolvent lam ω g θ) 0 ∧
        deriv (fun s : ℝ ↦ laplaceResolvent lam ω g (θ + s • ω)) 0 +
          lam * laplaceResolvent lam ω g θ = g θ) ∧
      (∀ (w : E → ℝ) (B : ℝ), (∀ θ : E, |w θ| ≤ B) →
        (∀ (θ : E) (s : ℝ), HasDerivAt (fun τ : ℝ ↦ w (θ + τ • ω))
          (g (θ + s • ω) - lam * w (θ + s • ω)) s) →
        w = laplaceResolvent lam ω g) :=
  ⟨fun θ ↦ ⟨integrableOn_laplaceResolvent_integrand ω hlam hg_cont hg_bdd θ,
      abs_laplaceResolvent_le ω hlam hg_cont hg_bdd θ⟩,
    fun _ hp θ ↦ laplaceResolvent_add_period hp θ,
    fun θ ↦ ⟨hasDerivAt_laplaceResolvent_line_zero ω hlam hg_cont hg_bdd θ,
      deriv_laplaceResolvent_line_zero_add ω hlam hg_cont hg_bdd θ⟩,
    fun _ _ hw_bdd hw_deriv ↦
      eq_laplaceResolvent_of_bounded_hasDerivAt hlam hg_cont hg_bdd hw_bdd hw_deriv⟩

end LaplaceResolvent


end Dynamics
