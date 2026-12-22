/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.BoxSineBasis
public import PaperLib.Analysis.Spectral.DirichletMaxMin.Basic

import PaperLib.Analysis.Spectral.DirichletMaxMin.WeylBounds

/-!
# Courant–Hilbert Weyl Eigenvalue Bounds for the Dirichlet Laplacian

Compatibility wrapper and unit-square benchmark module delegating the variational
identification of weak $H^1_0(\Omega)$ Dirichlet Laplacian eigenbases with
`TauCeti.PDE.dirichletVariationalEigenvalue` and explicit non-asymptotic Courant–Hilbert two-sided
power-law Weyl bounds $\lambda_n(\Omega) \asymp n^{2/d}$ to
`PaperLib.Analysis.Spectral.DirichletMaxMin.WeylBounds`.

## Main declarations

* `DirichletLaplacian.bessel_dirichletEnergy_sum_le`: Bessel-type Dirichlet energy inequality
  $\sum_{k < N} \kappa_k \langle e_k, v \rangle_{L^2(\Omega)}^2 \le \mathcal{E}_\Omega(v)$
  for any weak $H^1_0(\Omega)$ Dirichlet eigenbasis $(e_k, \kappa_k, u_k)$.
* `DirichletLaplacian.dirichletVariationalEigenvalue_succ_eq_of_hilbertBasis`: exact variational
  identification $\lambda_{n+1}(\Omega) = \kappa_n$ for any monotone weak $H^1_0(\Omega)$
  Dirichlet eigenbasis.
* `DirichletLaplacian.dirichletVariationalEigenvalue_openBox_succ_eq`,
  `DirichletLaplacian.exists_openBox_dirichletVariationalEigenvalue_eq`: variational identification
  of `TauCeti.PDE.dirichletVariationalEigenvalue` along monotone $\mathbb{N}$-enumerations of the
  product sine eigenvalues `TauCeti.PDE.openBoxDirichletEigenvalue`.
* `DirichletLaplacian.openBox_cube_eigenvalue_lower_bound`,
  `DirichletLaplacian.openBox_cube_eigenvalue_upper_bound`,
  `DirichletLaplacian.dirichletVariationalEigenvalue_openBox_cube_bounds`: explicit Courant–Hilbert
  Weyl bounds $(\pi/L)^2 (n+1)^{2/d} \le \lambda_{n+1}(Q) \le 4 d (\pi/L)^2 (n+1)^{2/d}$ on any
  $d$-dimensional open cube $Q$ of side length $L > 0$.
* `DirichletLaplacian.exists_openCube_subset_of_isOpen_nonempty`,
  `DirichletLaplacian.exists_subset_openCube_of_isBounded`: inner and outer open cube enclosures
  for nonempty open and bounded open sets in $\mathbb{R}^d$.
* `DirichletLaplacian.exists_courantHilbert_bounds_dirichletVariationalEigenvalue`,
  `DirichletLaplacian.exists_courantHilbert_bounds_of_hilbertBasis`,
  `DirichletLaplacian.exists_courantHilbert_ratio_bounds_of_hilbertBasis`,
  `DirichletLaplacian.exists_laplacian_hilbertBasis_courantHilbert_bounds`: global two-sided
  Courant–Hilbert Weyl bounds and consecutive eigenvalue ratio enclosures on arbitrary nonempty
  bounded open domains $\Omega \subseteq \mathbb{R}^d$ ($d \ge 1$).
* `DirichletLaplacian.dirichletVariationalEigenvalue_unitSquareDomain_one`,
  `DirichletLaplacian.dirichletVariationalEigenvalue_top_eq_zero`,
  `DirichletLaplacian.not_exists_courantHilbert_lower_bound_top`: concrete non-vacuity benchmark on
  $(0, 1)^2$ and sharpness witness on $\Omega = \mathbb{R}^d$ (in particular $\mathbb{R}^1$)
  showing boundedness is essential.

## References

* Subhankar Mondal, M. Thamban Nair, *A source identification problem in a bi-parabolic
  equation: convergence rates and some optimal results*, arXiv:2304.08035 (2023) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace DirichletLaplacian

open Bornology Filter _root_.MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ENNReal InnerProductSpace Real Topology

/-! ### Variational Identification for Weak $H^1_0(\Omega)$ Dirichlet Eigenbases -/

section EigenbasisIdentification

/-- **Bessel-type Dirichlet energy inequality**: for any weak $H^1_0(\Omega)$ Dirichlet eigenbasis
$(e_k, \kappa_k, u_k)$ and any $v \in H^1_0(\Omega)$, the partial energy sum
$\sum_{k < N} \kappa_k \langle e_k, v \rangle_{L^2(\Omega)}^2$ is bounded above by the Dirichlet
energy $\mathcal{E}_\Omega(v)$. -/
theorem bessel_dirichletEnergy_sum_le {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    {κ : ℕ → ℝ} {u : ℕ → W1p0 volume Ω 2}
    (hval : ∀ k, W1p.value (u k : W1p volume Ω 2) = basis k)
    (heig : ∀ (k : ℕ) (v : W1p0 volume Ω 2),
      energyFormH1 (fun _ ↦ 1) 0 0 (u k : W1p volume Ω 2) (v : W1p volume Ω 2) =
        κ k * ⟪basis k, W1p.value (v : W1p volume Ω 2)⟫_ℝ)
    (v : W1p0 volume Ω 2) (N : ℕ) :
    ∑ k ∈ Finset.range N, κ k * (basis.repr (W1p.value (v : W1p volume Ω 2)) k) ^ 2 ≤
      dirichletEnergy v :=
  TauCeti.PDE.bessel_dirichletEnergy_sum_le basis hval heig v N

/-- **Variational identification for weak $H^1_0(\Omega)$ Dirichlet eigenbases**: if $(e_k)$ is a
Hilbert basis of $L^2(\Omega)$ represented by weak $H^1_0(\Omega)$ eigenfunctions $u_k$ with
nondecreasing eigenvalues $\kappa_k$, then $\lambda_{n+1}(\Omega) = \kappa_n$ for every
$n \in \mathbb{N}$. -/
theorem dirichletVariationalEigenvalue_succ_eq_of_hilbertBasis {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    {κ : ℕ → ℝ} {u : ℕ → W1p0 volume Ω 2}
    (hmono : Monotone κ)
    (hval : ∀ k, W1p.value (u k : W1p volume Ω 2) = basis k)
    (heig : ∀ (k : ℕ) (v : W1p0 volume Ω 2),
      energyFormH1 (fun _ ↦ 1) 0 0 (u k : W1p volume Ω 2) (v : W1p volume Ω 2) =
        κ k * ⟪basis k, W1p.value (v : W1p volume Ω 2)⟫_ℝ)
    (n : ℕ) :
    dirichletVariationalEigenvalue Ω (n + 1) = κ n :=
  TauCeti.PDE.dirichletVariationalEigenvalue_succ_eq_of_hilbertBasis basis hmono hval heig n

end EigenbasisIdentification

/-! ### Exact Variational Identification and Courant–Hilbert Weyl Bounds on Open Boxes -/

section BoxAndCubeBounds

/-- Variational identification of `TauCeti.PDE.dirichletVariationalEigenvalue` on an arbitrary
nonempty open coordinate box along any nondecreasing $\mathbb{N}$-enumeration `e` of
`TauCeti.PDE.openBoxDirichletEigenvalue`. -/
theorem dirichletVariationalEigenvalue_openBox_succ_eq {d : ℕ}
    {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    {e : ℕ ≃ (Fin d → ℕ)} (hmono : Monotone (openBoxDirichletEigenvalue a b ∘ e)) (n : ℕ) :
    dirichletVariationalEigenvalue (openBox a b) (n + 1) =
      (openBoxDirichletEigenvalue a b ∘ e) n :=
  TauCeti.PDE.dirichletVariationalEigenvalue_openBox_succ_eq hab hmono n

/-- Existence of a monotone $\mathbb{N}$-enumeration of the open-box Dirichlet sine Hilbert basis
matching `TauCeti.PDE.dirichletVariationalEigenvalue` at every index `n + 1`. -/
theorem exists_openBox_dirichletVariationalEigenvalue_eq {d : ℕ} [NeZero d]
    {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) :
    ∃ (e : ℕ ≃ (Fin d → ℕ))
      (B : HilbertBasis ℕ ℝ
        (Lp ℝ 2 (volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin d)))))),
      Monotone (openBoxDirichletEigenvalue a b ∘ e) ∧
      Tendsto (openBoxDirichletEigenvalue a b ∘ e) atTop atTop ∧
      (∀ n, B n = openBoxSineHilbertBasis hab (e n)) ∧
      ∀ n, dirichletVariationalEigenvalue (openBox a b) (n + 1) =
        (openBoxDirichletEigenvalue a b ∘ e) n :=
  TauCeti.PDE.exists_openBox_dirichletVariationalEigenvalue_eq hab

/-- **Lower Courant–Hilbert Weyl bound on an open cube**: for an open cube `openBox a b` in
$\mathbb{R}^d$ ($d \ge 1$) of side length $L > 0$ and any monotone enumeration `e` of its Dirichlet
eigenvalues, $(\pi / L)^2 (n + 1)^{2/d} \le (\lambda \circ e)(n)$ for every $n \in \mathbb{N}$. -/
theorem openBox_cube_eigenvalue_lower_bound {d : ℕ} [NeZero d]
    {a b : Fin d → ℝ} {L : ℝ} (hL : 0 < L) (hcube : ∀ i, b i - a i = L)
    {e : ℕ ≃ (Fin d → ℕ)} (hmono : Monotone (openBoxDirichletEigenvalue a b ∘ e)) (n : ℕ) :
    (Real.pi / L) ^ 2 * ((n + 1 : ℝ) ^ (2 / (d : ℝ))) ≤
      (openBoxDirichletEigenvalue a b ∘ e) n :=
  TauCeti.PDE.openBox_cube_eigenvalue_lower_bound hL hcube hmono n

/-- **Upper Courant–Hilbert Weyl bound on an open cube**: for an open cube `openBox a b` in
$\mathbb{R}^d$ ($d \ge 1$) of side length $L > 0$ and any monotone enumeration `e` of its Dirichlet
eigenvalues, $(\lambda \circ e)(n) \le 4 d (\pi / L)^2 (n + 1)^{2/d}$ for every
$n \in \mathbb{N}$. -/
theorem openBox_cube_eigenvalue_upper_bound {d : ℕ} [NeZero d]
    {a b : Fin d → ℝ} {L : ℝ} (hL : 0 < L) (hcube : ∀ i, b i - a i = L)
    {e : ℕ ≃ (Fin d → ℕ)} (hmono : Monotone (openBoxDirichletEigenvalue a b ∘ e)) (n : ℕ) :
    (openBoxDirichletEigenvalue a b ∘ e) n ≤
      4 * (d : ℝ) * (Real.pi / L) ^ 2 * ((n + 1 : ℝ) ^ (2 / (d : ℝ))) :=
  TauCeti.PDE.openBox_cube_eigenvalue_upper_bound hL hcube hmono n

/-- **Two-sided Courant–Hilbert Weyl bounds for `dirichletVariationalEigenvalue` on an open cube**:
$(\pi/L)^2 (n+1)^{2/d} \le \lambda_{n+1}(Q) \le 4 d (\pi/L)^2 (n+1)^{2/d}$. -/
theorem dirichletVariationalEigenvalue_openBox_cube_bounds {d : ℕ} [NeZero d]
    {a b : Fin d → ℝ} {L : ℝ} (hL : 0 < L) (hcube : ∀ i, b i - a i = L) (n : ℕ) :
    (Real.pi / L) ^ 2 * ((n + 1 : ℝ) ^ (2 / (d : ℝ))) ≤
      dirichletVariationalEigenvalue (openBox a b) (n + 1) ∧
    dirichletVariationalEigenvalue (openBox a b) (n + 1) ≤
      4 * (d : ℝ) * (Real.pi / L) ^ 2 * ((n + 1 : ℝ) ^ (2 / (d : ℝ))) :=
  TauCeti.PDE.dirichletVariationalEigenvalue_openBox_cube_bounds hL hcube n

end BoxAndCubeBounds

/-! ### Global Courant–Hilbert Weyl Bounds on Arbitrary Nonempty Bounded Open Domains -/

section GlobalWeylBounds

/-- Every nonempty open set $\Omega \subseteq \mathbb{R}^d$ contains a nonempty open coordinate
cube `openBox a b ≤ Ω` of positive side length $L > 0$. -/
theorem exists_openCube_subset_of_isOpen_nonempty {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    ∃ (a b : Fin d → ℝ) (L : ℝ), 0 < L ∧ (∀ i, b i - a i = L) ∧ openBox a b ≤ Ω :=
  TauCeti.PDE.exists_openCube_subset_of_isOpen_nonempty hΩ

/-- Every bounded open set $\Omega \subseteq \mathbb{R}^d$ is contained in a nonempty open
coordinate cube `Ω ≤ openBox a b` of positive side length $L > 0$. -/
theorem exists_subset_openCube_of_isBounded {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ (a b : Fin d → ℝ) (L : ℝ), 0 < L ∧ (∀ i, b i - a i = L) ∧ Ω ≤ openBox a b :=
  TauCeti.PDE.exists_subset_openCube_of_isBounded hΩ

/-- **Global Courant–Hilbert Weyl bounds for `dirichletVariationalEigenvalue`**: for any nonempty
bounded open domain $\Omega \subseteq \mathbb{R}^d$ ($d \ge 1$), there exist constants
$e_1, e_2 > 0$ such that $e_1 (n + 1)^{2/d} \le \lambda_{n+1}(\Omega) \le e_2 (n + 1)^{2/d}$ for
all $n \in \mathbb{N}$. -/
theorem exists_courantHilbert_bounds_dirichletVariationalEigenvalue {d : ℕ} [NeZero d]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega_ne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hOmega_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ e₁ e₂ : ℝ, 0 < e₁ ∧ 0 < e₂ ∧ ∀ n : ℕ,
      e₁ * ((n + 1 : ℝ) ^ (2 / (d : ℝ))) ≤ dirichletVariationalEigenvalue Ω (n + 1) ∧
      dirichletVariationalEigenvalue Ω (n + 1) ≤ e₂ * ((n + 1 : ℝ) ^ (2 / (d : ℝ))) :=
  TauCeti.PDE.exists_courantHilbert_bounds_dirichletVariationalEigenvalue hOmega_ne hOmega_bdd

/-- **Global Courant–Hilbert Weyl bounds for any weak Dirichlet eigenbasis**: on any nonempty
bounded open domain $\Omega \subseteq \mathbb{R}^d$ ($d \ge 1$), any monotone weak $H^1_0(\Omega)$
Dirichlet eigenbasis $(\kappa_n)$ satisfies $e_1 (n + 1)^{2/d} \le \kappa_n \le e_2 (n + 1)^{2/d}$
for all $n \in \mathbb{N}$ with constants $e_1, e_2 > 0$. -/
theorem exists_courantHilbert_bounds_of_hilbertBasis {d : ℕ} [NeZero d]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega_ne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hOmega_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    {κ : ℕ → ℝ} {u : ℕ → W1p0 volume Ω 2}
    (hmono : Monotone κ)
    (hval : ∀ k, W1p.value (u k : W1p volume Ω 2) = basis k)
    (heig : ∀ (k : ℕ) (v : W1p0 volume Ω 2),
      energyFormH1 (fun _ ↦ 1) 0 0 (u k : W1p volume Ω 2) (v : W1p volume Ω 2) =
        κ k * ⟪basis k, W1p.value (v : W1p volume Ω 2)⟫_ℝ) :
    ∃ e₁ e₂ : ℝ, 0 < e₁ ∧ 0 < e₂ ∧ ∀ n : ℕ,
      e₁ * ((n + 1 : ℝ) ^ (2 / (d : ℝ))) ≤ κ n ∧
      κ n ≤ e₂ * ((n + 1 : ℝ) ^ (2 / (d : ℝ))) :=
  TauCeti.PDE.exists_courantHilbert_bounds_of_hilbertBasis
    hOmega_ne hOmega_bdd basis hmono hval heig

/-- **Consecutive eigenvalue ratio bounds**: for any monotone weak $H^1_0(\Omega)$ Dirichlet
eigenbasis on a nonempty bounded open domain $\Omega \subseteq \mathbb{R}^d$ ($d \ge 1$), there
exist $e_1, e_2 > 0$ such that for every $n \in \mathbb{N}$,
$(e_1/e_2) (1/2)^{2/d} \le (e_1/e_2) ((n+1)/(n+2))^{2/d} \le \kappa_n / \kappa_{n+1} \le 1 \le
e_2/e_1$. -/
theorem exists_courantHilbert_ratio_bounds_of_hilbertBasis {d : ℕ} [NeZero d]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega_ne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hOmega_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    {κ : ℕ → ℝ} {u : ℕ → W1p0 volume Ω 2}
    (hmono : Monotone κ)
    (hval : ∀ k, W1p.value (u k : W1p volume Ω 2) = basis k)
    (heig : ∀ (k : ℕ) (v : W1p0 volume Ω 2),
      energyFormH1 (fun _ ↦ 1) 0 0 (u k : W1p volume Ω 2) (v : W1p volume Ω 2) =
        κ k * ⟪basis k, W1p.value (v : W1p volume Ω 2)⟫_ℝ) :
    ∃ e₁ e₂ : ℝ, 0 < e₁ ∧ 0 < e₂ ∧ ∀ n : ℕ,
      (e₁ / e₂) * (1 / 2 : ℝ) ^ (2 / (d : ℝ)) ≤
        (e₁ / e₂) * (((n + 1 : ℝ) / (n + 2 : ℝ)) ^ (2 / (d : ℝ))) ∧
      (e₁ / e₂) * (((n + 1 : ℝ) / (n + 2 : ℝ)) ^ (2 / (d : ℝ))) ≤ κ n / κ (n + 1) ∧
      κ n / κ (n + 1) ≤ 1 ∧
      κ n / κ (n + 1) ≤ e₂ / e₁ :=
  TauCeti.PDE.exists_courantHilbert_ratio_bounds_of_hilbertBasis
    hOmega_ne hOmega_bdd basis hmono hval heig

/-- **Existence of a weak Dirichlet Laplacian eigenbasis satisfying Courant–Hilbert Weyl bounds**:
combines `TauCeti.PDE.exists_hilbertBasis_nat_isDirichletEigenvalue_laplacian_monotone` with the
global Courant–Hilbert bounds and variational identification on any nonempty bounded open domain
$\Omega \subseteq \mathbb{R}^d$ ($d \ge 1$). -/
theorem exists_laplacian_hilbertBasis_courantHilbert_bounds {d : ℕ} [NeZero d]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega_ne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hOmega_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ (basis : HilbertBasis ℕ ℝ
        (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
      (κ : ℕ → ℝ) (u : ℕ → W1p0 volume Ω 2) (e₁ e₂ : ℝ),
      0 < κ 0 ∧ Monotone κ ∧ Tendsto κ atTop atTop ∧ 0 < e₁ ∧ 0 < e₂ ∧
      (∀ k, W1p.value (u k : W1p volume Ω 2) = basis k) ∧
      (∀ (k : ℕ) (v : W1p0 volume Ω 2),
        energyFormH1 (fun _ ↦ 1) 0 0 (u k : W1p volume Ω 2) (v : W1p volume Ω 2) =
          κ k * ⟪basis k, W1p.value (v : W1p volume Ω 2)⟫_ℝ) ∧
      (∀ n : ℕ, dirichletVariationalEigenvalue Ω (n + 1) = κ n ∧
        e₁ * ((n + 1 : ℝ) ^ (2 / (d : ℝ))) ≤ κ n ∧
        κ n ≤ e₂ * ((n + 1 : ℝ) ^ (2 / (d : ℝ)))) := by
  obtain ⟨basis, κ, u, hpos, hmono, htend, hval, hbilin, -, -, hvar, e₁, e₂, he₁, he₂, hweyl⟩ :=
    TauCeti.PDE.exists_dirichletEigenbasis_laplacian_with_weyl_bounds hOmega_bdd hOmega_ne
  refine ⟨basis, κ, u, e₁, e₂, hpos 0, hmono, htend, he₁, he₂, hval, fun k v ↦ ?_,
    fun n ↦ ⟨hvar n, ?_⟩⟩
  · simpa only [dirichletBilin_eq_energyFormH1, dirichletL2Inner_def, hval k] using hbilin k v
  · simpa only [Nat.cast_add, Nat.cast_one] using hweyl n

end GlobalWeylBounds

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Exact principal variational Dirichlet eigenvalue on `TauCeti.PDE.unitSquareDomain`:
$\lambda_1((0, 1)^2) = 2 \pi^2$. -/
theorem dirichletVariationalEigenvalue_unitSquareDomain_one :
    dirichletVariationalEigenvalue unitSquareDomain 1 = 2 * Real.pi ^ 2 := by
  obtain ⟨hcoeff, hcoercive⟩ := exists_isCoercive_laplacian_of_isBounded (n := 1)
    (isBounded_openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1))
  rw [unitSquareDomain_def,
    dirichletVariationalEigenvalue_one_eq_firstDirichletEigenvalue hcoeff hcoercive
      ((nonempty_openBox_iff _ _).2 fun _ ↦ zero_lt_one),
    firstDirichletEigenvalue_laplacian_openBox (fun _ ↦ zero_lt_one) hcoeff hcoercive,
    Fin.sum_univ_two]
  simp only [sub_zero, div_one]
  ring

private theorem exists_openBox_cube_eigenbasis_bounds {d : ℕ} [NeZero d]
    {a b : Fin d → ℝ} {L : ℝ} (hL : 0 < L) (hcube : ∀ i, b i - a i = L) :
    ∃ (B : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict
        (openBox a b : Set (EuclideanSpace ℝ (Fin d))))))
      (κ : ℕ → ℝ) (u : ℕ → W1p0 volume (openBox a b) 2),
      Monotone κ ∧ Tendsto κ atTop atTop ∧
      (∀ k, W1p.value (u k : W1p volume (openBox a b) 2) = B k) ∧
      (∀ (k : ℕ) (v : W1p0 volume (openBox a b) 2),
        energyFormH1 (fun _ ↦ 1) 0 0 (u k : W1p volume (openBox a b) 2)
            (v : W1p volume (openBox a b) 2) =
          κ k * ⟪B k, W1p.value (v : W1p volume (openBox a b) 2)⟫_ℝ) ∧
      ∀ n : ℕ,
        dirichletVariationalEigenvalue (openBox a b) (n + 1) = κ n ∧
        (Real.pi / L) ^ 2 * ((n + 1 : ℝ) ^ (2 / (d : ℝ))) ≤ κ n ∧
        κ n ≤ 4 * (d : ℝ) * (Real.pi / L) ^ 2 * ((n + 1 : ℝ) ^ (2 / (d : ℝ))) := by
  have hab : ∀ i, a i < b i := fun i ↦ sub_pos.1 (by rw [hcube i]; exact hL)
  refine (exists_openBox_dirichletVariationalEigenvalue_eq hab).elim fun e h ↦
    h.elim fun B h ↦ ?_
  have hex : ∀ k : ℕ, ∃ uk : W1p0 volume (openBox a b) 2,
      W1p.value (uk : W1p volume (openBox a b) 2) = B k ∧
      ∀ v : W1p0 volume (openBox a b) 2,
        energyFormH1 (fun _ ↦ 1) 0 0
            (uk : W1p volume (openBox a b) 2) (v : W1p volume (openBox a b) 2) =
          (openBoxDirichletEigenvalue a b ∘ e) k *
            ⟪B k, W1p.value (v : W1p volume (openBox a b) 2)⟫_ℝ := fun k ↦ by
    obtain ⟨uk, huk_val, huk_eig⟩ := exists_w1p0_openBoxSineHilbertBasis hab (e k)
    exact ⟨uk, huk_val.trans (h.2.2.1 k).symm, fun v ↦ by
      rw [huk_eig v, huk_val, ← h.2.2.1 k]; rfl⟩
  choose u hu_val hu_eig using hex
  refine ⟨B, openBoxDirichletEigenvalue a b ∘ e, u, h.1, h.2.1, hu_val, hu_eig, fun n ↦ ?_⟩
  have hcubeB := dirichletVariationalEigenvalue_openBox_cube_bounds hL hcube n
  rw [h.2.2.2 n] at hcubeB
  exact ⟨h.2.2.2 n, hcubeB.1, hcubeB.2⟩

/-- Concrete non-vacuity witness on `(0, 1)^2`: `TauCeti.PDE.unitSquareDomain` admits a monotone
weak $H^1_0((0, 1)^2)$ Dirichlet eigenbasis matching `TauCeti.PDE.dirichletVariationalEigenvalue`,
with $\kappa_0 = 2 \pi^2$ and explicit linear Courant–Hilbert bounds
$\pi^2 (n + 1) \le \lambda_{n+1}((0, 1)^2) \le 8 \pi^2 (n + 1)$. -/
example :
    ∃ (B : HilbertBasis ℕ ℝ
        (Lp ℝ 2 (volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))))))
      (κ : ℕ → ℝ) (u : ℕ → W1p0 volume unitSquareDomain 2),
      Monotone κ ∧ Tendsto κ atTop atTop ∧
      (∀ k, W1p.value (u k : W1p volume unitSquareDomain 2) = B k) ∧
      (∀ (k : ℕ) (v : W1p0 volume unitSquareDomain 2),
        energyFormH1 (fun _ ↦ 1) 0 0 (u k : W1p volume unitSquareDomain 2)
            (v : W1p volume unitSquareDomain 2) =
          κ k * ⟪B k, W1p.value (v : W1p volume unitSquareDomain 2)⟫_ℝ) ∧
      κ 0 = 2 * Real.pi ^ 2 ∧
      ∀ n : ℕ,
        dirichletVariationalEigenvalue unitSquareDomain (n + 1) = κ n ∧
        Real.pi ^ 2 * (n + 1 : ℝ) ≤ κ n ∧
        κ n ≤ 8 * Real.pi ^ 2 * (n + 1 : ℝ) := by
  rw [unitSquareDomain_def]
  refine (exists_openBox_cube_eigenbasis_bounds
    (a := fun _ : Fin 2 ↦ (0 : ℝ)) (b := fun _ ↦ 1) zero_lt_one (fun _ ↦ sub_zero 1)).elim
    fun B h ↦ h.elim fun κ h ↦ h.elim fun u h ↦ ?_
  have hκ0 : κ 0 = 2 * Real.pi ^ 2 := by
    rw [← (h.2.2.2.2 0).1, zero_add, ← unitSquareDomain_def,
      dirichletVariationalEigenvalue_unitSquareDomain_one]
  refine ⟨B, κ, u, h.1, h.2.1, h.2.2.1, h.2.2.2.1, hκ0, fun n ↦ ?_⟩
  obtain ⟨hident, hlow, hhigh⟩ := h.2.2.2.2 n
  have hpow : (n + 1 : ℝ) ^ (2 / ((2 : ℕ) : ℝ)) = (n + 1 : ℝ) := by
    rw [Nat.cast_ofNat, div_self two_ne_zero, Real.rpow_one]
  rw [hpow, div_one] at hlow
  rw [hpow, Nat.cast_ofNat, div_one] at hhigh
  exact ⟨hident, hlow, hhigh.trans_eq (by ring)⟩

/-- **Vanishing of variational eigenvalues on the whole space**: for every $d \ge 1$ and
$n \in \mathbb{N}$, `dirichletVariationalEigenvalue ⊤ (n + 1) = 0`. -/
theorem dirichletVariationalEigenvalue_top_eq_zero {d : ℕ} [NeZero d] (n : ℕ) :
    dirichletVariationalEigenvalue (⊤ : Opens (EuclideanSpace ℝ (Fin d))) (n + 1) = 0 :=
  TauCeti.PDE.dirichletVariationalEigenvalue_top_eq_zero n

/-- **Sharpness of boundedness on `EuclideanSpace ℝ (Fin 1)`**: on $\Omega = \mathbb{R}^1$
(`⊤`), $\lambda_1(\mathbb{R}^1) = 0$, refuting any positive lower Courant–Hilbert bound
$e_1 > 0$. -/
theorem not_exists_courantHilbert_lower_bound_top :
    dirichletVariationalEigenvalue (⊤ : Opens (EuclideanSpace ℝ (Fin 1))) 1 = 0 ∧
    ¬ ∃ e₁ : ℝ, 0 < e₁ ∧ ∀ n : ℕ,
      e₁ * ((n + 1 : ℝ) ^ (2 / (1 : ℝ))) ≤
        dirichletVariationalEigenvalue (⊤ : Opens (EuclideanSpace ℝ (Fin 1))) (n + 1) :=
  TauCeti.PDE.not_exists_courantHilbert_lower_bound_top

end Witnesses

end DirichletLaplacian

end
