module

public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerPositivity

import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevBasis
import PaperLib.Analysis.OrthogonalPolynomials.ClassicalLinearization
import Mathlib.Topology.Order.IntermediateValue

/-!
# Discrete Orthogonal Polynomials, Christoffel Kernels, and Gegenbauer Cones

Develops finite-node discrete orthogonal polynomial systems on strictly increasing real grids,
descending Christoffel kernel positivity, and multiplicative cone closure of normalized spherical
Gegenbauer polynomials under standard Lean axioms:

1. **Spherical Gegenbauer leading coefficients and product expansions**:
   `PaperLib.OrthogonalPolynomials.coeff_sphericalGegenbauerPoly_diag_pos` and
   `PaperLib.OrthogonalPolynomials.exists_nonneg_sphericalGegenbauerPoly_mul` prove strict
   positivity of `[X^k] P_k^{(D)}` and expand every product `P_a^{(D)} * P_b^{(D)}` (`D ≥ 2`) with
   nonnegative coefficients via Chebyshev product-to-sum (`D = 2`) and Dougall linearization
   (`D ≥ 3`).
2. **Discrete orthogonal polynomial systems and rightmost-node positivity**:
   `PaperLib.OrthogonalPolynomials.IsDiscreteOrthogonal` formalizes degree-graded polynomial
   families orthogonal with respect to positive weights on `t_0 < ⋯ < t_{r-1}`, establishing
   positive squared norms (`IsDiscreteOrthogonal.normSq_pos`), degree-graded spanning
   (`IsDiscreteOrthogonal.exists_span`), and strict positivity `Q_j(t_{r-1}) > 0` at the top node
   (`IsDiscreteOrthogonal.eval_last_pos`).
3. **Descending Christoffel steps and partial nodal cone membership**:
   `PaperLib.OrthogonalPolynomials.IsDiscreteOrthogonal.christoffel_step` and
   `PaperLib.OrthogonalPolynomials.IsDiscreteOrthogonal.partialNodal_inCone` show that the
   Christoffel kernel at the rightmost node preserves any convex polynomial cone containing the
   initial orthogonal family and yields cone membership of every partial nodal product
   `∏_{i < r} (X - t_i)` (`1 ≤ r < m`).

## Main definitions

* `PaperLib.OrthogonalPolynomials.IsDiscreteOrthogonal`: degree-graded polynomial family with
  positive leading coefficients orthogonal on `r` finite real nodes.

## Main results

* `PaperLib.OrthogonalPolynomials.coeff_sphericalGegenbauerPoly_diag_pos`,
  `PaperLib.OrthogonalPolynomials.exists_nonneg_sphericalGegenbauerPoly_mul`
* `PaperLib.OrthogonalPolynomials.IsDiscreteOrthogonal.normSq_pos`,
  `PaperLib.OrthogonalPolynomials.IsDiscreteOrthogonal.exists_span`,
  `PaperLib.OrthogonalPolynomials.IsDiscreteOrthogonal.eval_last_pos`
* `PaperLib.OrthogonalPolynomials.IsDiscreteOrthogonal.christoffel_step`,
  `PaperLib.OrthogonalPolynomials.IsDiscreteOrthogonal.partialNodal_inCone`

## References

* G. Szegő, *Orthogonal Polynomials*, 4th ed., American Mathematical Society Colloquium
  Publications, vol. 23, Providence, RI, 1975, Sections 2.2 and 3.3.
* H. Cohn and A. Kumar, *Universally optimal distribution of points on spheres*, J. Amer. Math.
  Soc. **20** (2007), no. 1, 99–148, Sections 4–5.
* Sergiy Borodachov, *Min-Max Polarization for Certain Classes of Sharp Configurations on the
  Sphere*, arXiv:2203.13756 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset
open scoped Polynomial

attribute [local instance 10] Classical.propDecidable

namespace PaperLib.OrthogonalPolynomials

/-! ### 1. Spherical Gegenbauer Leading Coefficients and Product Positivity -/

/-- For ambient dimension $D \ge 2$, the degree-$k$ coefficient of the normalized spherical
Gegenbauer polynomial $P_k^{(D)}$ is strictly positive. -/
theorem coeff_sphericalGegenbauerPoly_diag_pos {D : ℕ} (hD : 2 ≤ D) (k : ℕ) :
    0 < (Polynomial.sphericalGegenbauerPoly ℝ D k).coeff k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => simp
    | 1 => simp
    | m + 2 =>
      rw [Polynomial.sphericalGegenbauerPoly_add_two, Polynomial.coeff_sub,
        Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt
          (lt_of_le_of_lt (Polynomial.natDegree_sphericalGegenbauerPoly_le ℝ D m) (by omega)),
        mul_zero, sub_zero, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
      have hD_real : (2 : ℝ) ≤ D := by exact_mod_cast hD
      have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      exact mul_pos (div_pos (by linarith) (by linarith)) (ih (m + 1) (by omega))

/-- For ambient dimension $D \ge 2$ and degrees $a, b \in \mathbb{N}$, the product
$P_a^{(D)} P_b^{(D)}$ expands as a nonnegative linear combination of $P_0^{(D)}, \dots,
P_{a+b}^{(D)}$. -/
theorem exists_nonneg_sphericalGegenbauerPoly_mul {D : ℕ} (hD : 2 ≤ D) (a b : ℕ) :
    ∃ c : ℕ → ℝ, (∀ l : ℕ, 0 ≤ c l) ∧
      Polynomial.sphericalGegenbauerPoly ℝ D a * Polynomial.sphericalGegenbauerPoly ℝ D b =
        ∑ l ∈ Finset.range (a + b + 1),
          Polynomial.C (c l) * Polynomial.sphericalGegenbauerPoly ℝ D l := by
  by_cases hD2 : D = 2
  · subst hD2
    have hmul := Polynomial.Chebyshev.T_mul_T_nat_real a b
    rw [← Nat.cast_add, ← Polynomial.sphericalGegenbauerPoly_two_dim_eq_chebyshevT ℝ a,
      ← Polynomial.sphericalGegenbauerPoly_two_dim_eq_chebyshevT ℝ b,
      ← Polynomial.sphericalGegenbauerPoly_two_dim_eq_chebyshevT ℝ (a + b),
      ← Polynomial.sphericalGegenbauerPoly_two_dim_eq_chebyshevT ℝ (Int.natAbs ((a : ℤ) - b)),
      Polynomial.smul_eq_C_mul, mul_add] at hmul
    let d := Int.natAbs ((a : ℤ) - b)
    have hab_mem : a + b ∈ Finset.range (a + b + 1) := Finset.mem_range.mpr (Nat.lt_succ_self _)
    have hd_mem : d ∈ Finset.range (a + b + 1) := Finset.mem_range.mpr (by dsimp [d]; omega)
    refine ⟨fun l ↦ (if l = a + b then (1 / 2 : ℝ) else 0) +
        (if l = d then (1 / 2 : ℝ) else 0),
      fun l ↦ by dsimp only; split_ifs <;> norm_num, ?_⟩
    have hsplit : (∑ l ∈ Finset.range (a + b + 1),
          Polynomial.C ((if l = a + b then (1 / 2 : ℝ) else 0) +
            (if l = d then (1 / 2 : ℝ) else 0)) *
            Polynomial.sphericalGegenbauerPoly ℝ 2 l) =
        (∑ l ∈ Finset.range (a + b + 1),
          Polynomial.C (if l = a + b then (1 / 2 : ℝ) else 0) *
            Polynomial.sphericalGegenbauerPoly ℝ 2 l) +
        ∑ l ∈ Finset.range (a + b + 1),
          Polynomial.C (if l = d then (1 / 2 : ℝ) else 0) *
            Polynomial.sphericalGegenbauerPoly ℝ 2 l := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [map_add, add_mul]
    have hsum1 : ∑ l ∈ Finset.range (a + b + 1),
        Polynomial.C (if l = a + b then (1 / 2 : ℝ) else 0) *
          Polynomial.sphericalGegenbauerPoly ℝ 2 l =
        Polynomial.C (1 / 2 : ℝ) * Polynomial.sphericalGegenbauerPoly ℝ 2 (a + b) := by
      rw [Finset.sum_eq_single (a + b) (fun l _ hl ↦ by simp [hl])
        (fun hnot ↦ absurd hab_mem hnot)]
      simp
    have hsum2 : ∑ l ∈ Finset.range (a + b + 1),
        Polynomial.C (if l = d then (1 / 2 : ℝ) else 0) *
          Polynomial.sphericalGegenbauerPoly ℝ 2 l =
        Polynomial.C (1 / 2 : ℝ) * Polynomial.sphericalGegenbauerPoly ℝ 2 d := by
      rw [Finset.sum_eq_single d (fun l _ hl ↦ by simp [hl])
        (fun hnot ↦ absurd hd_mem hnot)]
      simp
    rw [hsplit, hsum1, hsum2]
    exact hmul
  · have hD3 : 3 ≤ D := by omega
    set lam : ℝ := ((D : ℝ) - 2) / 2
    have hlam : 0 < lam := by
      have hD3' : (3 : ℝ) ≤ D := by exact_mod_cast hD3
      dsimp [lam]; linarith
    have hunit : ∀ n : ℕ, Polynomial.sphericalGegenbauerPoly ℝ D n =
        Polynomial.unitGegenbauerPoly lam n := fun n ↦ by
      rw [Polynomial.sphericalGegenbauerPoly_eq_C_mul_gegenbauerPoly ℝ hD3 n,
        Polynomial.unitGegenbauerPoly_def]
    let hb := Polynomial.degreeGradedBasis_unitGegenbauerPoly (by linarith : -1 / 2 < lam) hlam.ne'
    have hexp := Polynomial.mul_eq_sum_linearizationCoeff hb a b
    refine ⟨fun l ↦ Polynomial.linearizationCoeff (Polynomial.unitGegenbauerPoly lam) hb a b l,
      fun l ↦ Polynomial.linearizationCoeff_unitGegenbauerPoly_nonneg hlam a b l, ?_⟩
    simpa [← hunit] using hexp

/-! ### 2. Discrete Orthogonal Polynomial Systems and Rightmost-Node Positivity -/

/-- A sequence $Q : \mathbb{N} \to \mathbb{R}[X]$ is a positive-leading discrete orthogonal system
of order $r$ on nodes $t : \mathrm{Fin}\,r \to \mathbb{R}$ with weights $\omega : \mathrm{Fin}\,r
\to \mathbb{R}$ if $\deg Q_j = j$, $\mathrm{lc}(Q_j) > 0$ for $j < r$, and distinct members of
$\{Q_0, \dots, Q_{r-1}\}$ are orthogonal under $\sum_i \omega_i f(t_i) g(t_i)$. -/
def IsDiscreteOrthogonal (r : ℕ) (t : Fin r → ℝ) (ω : Fin r → ℝ) (Q : ℕ → ℝ[X]) : Prop :=
  (∀ j < r, (Q j).natDegree = j) ∧
  (∀ j < r, 0 < (Q j).leadingCoeff) ∧
  (∀ j < r, ∀ l < r, j ≠ l → ∑ i : Fin r, ω i * (Q j).eval (t i) * (Q l).eval (t i) = 0)

/-- Equivalence characterization of `PaperLib.OrthogonalPolynomials.IsDiscreteOrthogonal`. -/
theorem isDiscreteOrthogonal_iff (r : ℕ) (t : Fin r → ℝ) (ω : Fin r → ℝ) (Q : ℕ → ℝ[X]) :
    IsDiscreteOrthogonal r t ω Q ↔
      (∀ j < r, (Q j).natDegree = j) ∧
      (∀ j < r, 0 < (Q j).leadingCoeff) ∧
      (∀ j < r, ∀ l < r, j ≠ l → ∑ i : Fin r, ω i * (Q j).eval (t i) * (Q l).eval (t i) = 0) :=
  Iff.rfl

/-- Every polynomial sequence vacuously forms a discrete orthogonal system on zero nodes. -/
@[simp]
theorem isDiscreteOrthogonal_zero (t ω : Fin 0 → ℝ) (Q : ℕ → ℝ[X]) :
    IsDiscreteOrthogonal 0 t ω Q :=
  ⟨by simp, by simp, by simp⟩

private lemma isCoprime_X_sub_C_ne {a b : ℝ} (hab : a ≠ b) :
    IsCoprime (Polynomial.X - Polynomial.C a) (Polynomial.X - Polynomial.C b) := by
  have hsub : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  refine ⟨Polynomial.C ((b - a)⁻¹), -Polynomial.C ((b - a)⁻¹), ?_⟩
  calc Polynomial.C ((b - a)⁻¹) * (Polynomial.X - Polynomial.C a) +
        -Polynomial.C ((b - a)⁻¹) * (Polynomial.X - Polynomial.C b)
      = Polynomial.C ((b - a)⁻¹ * (b - a)) := by rw [map_mul, map_sub]; ring
    _ = 1 := by rw [inv_mul_cancel₀ hsub, map_one]

private lemma eq_zero_of_eval_zero_fin {r : ℕ} {t : Fin r → ℝ} (ht : StrictMono t) {p : ℝ[X]}
    (hdeg : p.natDegree < r) (hroot : ∀ i : Fin r, p.eval (t i) = 0) : p = 0 := by
  by_contra hp
  have hdvd : (∏ i : Fin r, (Polynomial.X - Polynomial.C (t i))) ∣ p :=
    Finset.prod_dvd_of_coprime
      (fun i _ j _ hij ↦ isCoprime_X_sub_C_ne (ht.injective.ne hij))
      (fun i _ ↦ Polynomial.dvd_iff_isRoot.mpr (hroot i))
  have hmonic : ∀ i ∈ (Finset.univ : Finset (Fin r)),
      (Polynomial.X - Polynomial.C (t i)).Monic :=
    fun i _ ↦ Polynomial.monic_X_sub_C (t i)
  have hp_ge := Polynomial.natDegree_le_of_dvd hdvd hp
  rw [Polynomial.natDegree_prod_of_monic _ _ hmonic] at hp_ge
  simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one] at hp_ge
  omega

/-- Strict positivity of the discrete squared norm $\sum_i \omega_i Q_j(t_i)^2$ for $j < r$. -/
theorem IsDiscreteOrthogonal.normSq_pos {r : ℕ} {t : Fin r → ℝ} (ht : StrictMono t)
    {ω : Fin r → ℝ} (hω : ∀ i, 0 < ω i) {Q : ℕ → ℝ[X]} (hQ : IsDiscreteOrthogonal r t ω Q)
    {j : ℕ} (hj : j < r) :
    0 < ∑ i : Fin r, ω i * ((Q j).eval (t i)) ^ 2 := by
  have hnn : ∀ i ∈ (Finset.univ : Finset (Fin r)), 0 ≤ ω i * ((Q j).eval (t i)) ^ 2 :=
    fun i _ ↦ mul_nonneg (hω i).le (sq_nonneg _)
  refine lt_of_le_of_ne (Finset.sum_nonneg hnn) fun hsum0 ↦ ?_
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0.symm
  have hroot : ∀ i : Fin r, (Q j).eval (t i) = 0 := fun i ↦
    sq_eq_zero_iff.mp ((mul_eq_zero.mp (h0 i (Finset.mem_univ i))).resolve_left (hω i).ne')
  have hQj0 := eq_zero_of_eval_zero_fin ht (by rw [hQ.1 j hj]; exact hj) hroot
  have hlead := hQ.2.1 j hj
  simp [hQj0] at hlead

/-- Degree-graded spanning property: every polynomial of degree $\le k < r$ is a real linear
combination of $Q_0, \dots, Q_k$. -/
theorem IsDiscreteOrthogonal.exists_span {r : ℕ} {t : Fin r → ℝ} {ω : Fin r → ℝ} {Q : ℕ → ℝ[X]}
    (hQ : IsDiscreteOrthogonal r t ω Q) :
    ∀ k < r, ∀ p : ℝ[X], p.natDegree ≤ k →
      ∃ α : ℕ → ℝ, p = ∑ j ∈ Finset.range (k + 1), Polynomial.C (α j) * Q j
  | 0, hk0, p, hp => by
    have hQ0_deg := hQ.1 0 hk0
    have hQ0_pos := hQ.2.1 0 hk0
    let q0 : ℝ := (Q 0).coeff 0
    have hq0_pos : 0 < q0 := by
      have h := hQ0_pos
      rwa [Polynomial.leadingCoeff, hQ0_deg] at h
    have hQ0_eq : Q 0 = Polynomial.C q0 :=
      Polynomial.eq_C_of_natDegree_eq_zero hQ0_deg
    refine ⟨fun _ ↦ p.coeff 0 / q0, ?_⟩
    conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp)]
    rw [Finset.range_one, Finset.sum_singleton]
    dsimp only
    rw [hQ0_eq, ← map_mul, div_mul_cancel₀ _ hq0_pos.ne']
  | k + 1, hk, p, hp => by
    have hQk_deg := hQ.1 (k + 1) hk
    have hQk_coeff : (Q (k + 1)).coeff (k + 1) = (Q (k + 1)).leadingCoeff := by
      rw [Polynomial.leadingCoeff, hQk_deg]
    have hQk_ne : (Q (k + 1)).coeff (k + 1) ≠ 0 := by
      rw [hQk_coeff]; exact (hQ.2.1 (k + 1) hk).ne'
    let c := p.coeff (k + 1) / (Q (k + 1)).coeff (k + 1)
    let p' := p - Polynomial.C c * Q (k + 1)
    have hp'_deg : p'.natDegree ≤ k := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      by_cases hm_eq : m = k + 1
      · subst hm_eq; dsimp [c]; rw [div_mul_cancel₀ _ hQk_ne, sub_self]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < m),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (Q (k + 1)).natDegree < m),
          mul_zero, sub_zero]
    obtain ⟨α, hα⟩ := hQ.exists_span k (by omega) p' hp'_deg
    refine ⟨fun j ↦ if j = k + 1 then c else α j, ?_⟩
    rw [Finset.sum_range_succ]
    simp only [↓reduceIte]
    have hsum_eq : ∑ j ∈ Finset.range (k + 1),
        Polynomial.C (if j = k + 1 then c else α j) * Q j = p' := by
      conv_rhs => rw [hα]
      exact Finset.sum_congr rfl fun j hj ↦ by
        simp [show j ≠ k + 1 by have := Finset.mem_range.mp hj; omega]
    rw [hsum_eq]; dsimp [p']; ring

private lemma sign_const_on_Icc_of_no_Ioo_roots {a b : ℝ} (hab : a ≤ b) (Q : ℝ[X])
    (hno : ∀ u ∈ Set.Ioo a b, Q.eval u ≠ 0) :
    (∀ x ∈ Set.Icc a b, 0 ≤ Q.eval x) ∨ (∀ x ∈ Set.Icc a b, Q.eval x ≤ 0) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rcases le_total 0 (Q.eval a) with h | h
    · exact Or.inl fun x hx ↦ by
        rw [(Set.mem_Icc.mp hx).1.antisymm (Set.mem_Icc.mp hx).2 |>.symm]; exact h
    · exact Or.inr fun x hx ↦ by
        rw [(Set.mem_Icc.mp hx).1.antisymm (Set.mem_Icc.mp hx).2 |>.symm]; exact h
  · have hopen : (∀ x ∈ Set.Ioo a b, 0 ≤ Q.eval x) ∨ (∀ x ∈ Set.Ioo a b, Q.eval x ≤ 0) := by
      by_contra! h
      obtain ⟨⟨x₁, hx₁, hx₁_neg⟩, ⟨x₂, hx₂, hx₂_pos⟩⟩ := h
      rcases lt_trichotomy x₁ x₂ with h12 | rfl | h21
      · obtain ⟨u, hu, hu0⟩ :=
          intermediate_value_Ioo h12.le Q.continuous.continuousOn ⟨hx₁_neg, hx₂_pos⟩
        exact hno u ⟨lt_trans hx₁.1 hu.1, lt_trans hu.2 hx₂.2⟩ hu0
      · linarith
      · obtain ⟨u, hu, hu0⟩ :=
          intermediate_value_Ioo' h21.le Q.continuous.continuousOn ⟨hx₁_neg, hx₂_pos⟩
        exact hno u ⟨lt_trans hx₂.1 hu.1, lt_trans hu.2 hx₁.2⟩ hu0
    rcases hopen with hpos | hneg
    · left
      have hcl : closure (Set.Ioo a b) ⊆ {x | 0 ≤ Q.eval x} :=
        closure_minimal hpos (isClosed_le continuous_const Q.continuous)
      rwa [closure_Ioo hlt.ne] at hcl
    · right
      have hcl : closure (Set.Ioo a b) ⊆ {x | Q.eval x ≤ 0} :=
        closure_minimal hneg (isClosed_le Q.continuous continuous_const)
      rwa [closure_Ioo hlt.ne] at hcl

private lemma exists_nodal_divisor_same_sign {a b : ℝ} (hab : a ≤ b) :
    ∀ (n : ℕ) {Q : ℝ[X]}, Q.natDegree ≤ n → Q ≠ 0 →
      ∃ S : Finset ℝ, (↑S : Set ℝ) ⊆ Set.Ioo a b ∧
        (∏ u ∈ S, (Polynomial.X - Polynomial.C u)) ∣ Q ∧
        ((∀ x ∈ Set.Icc a b,
            0 ≤ (Q * ∏ u ∈ S, (Polynomial.X - Polynomial.C u)).eval x) ∨
          (∀ x ∈ Set.Icc a b,
            (Q * ∏ u ∈ S, (Polynomial.X - Polynomial.C u)).eval x ≤ 0))
  | 0, Q, hdeg, _ => by
    refine ⟨∅, by simp, by simp, ?_⟩
    simp only [Finset.prod_empty, mul_one]
    have hQ : Q = Polynomial.C (Q.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)
    rw [hQ]
    rcases le_total 0 (Q.coeff 0) with h | h
    · exact Or.inl fun _ _ ↦ by simpa using h
    · exact Or.inr fun _ _ ↦ by simpa using h
  | n + 1, Q, hdeg, hQ_ne => by
    by_cases hroot : ∃ u ∈ Set.Ioo a b, Q.eval u = 0
    · obtain ⟨u, hu_mem, hu_root⟩ := hroot
      obtain ⟨Q₁, hQ₁_eq⟩ := Polynomial.dvd_iff_isRoot.mpr hu_root
      have hQ₁_ne : Q₁ ≠ 0 := fun h0 ↦ hQ_ne (by simp [hQ₁_eq, h0])
      have hQ₁_deg : Q₁.natDegree ≤ n := by
        have hmul_deg := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero u) hQ₁_ne
        rw [← hQ₁_eq, Polynomial.natDegree_X_sub_C] at hmul_deg
        omega
      obtain ⟨S₁, hS₁_sub, hS₁_dvd, hS₁_sign⟩ :=
        exists_nodal_divisor_same_sign hab n hQ₁_deg hQ₁_ne
      by_cases huS : u ∈ S₁
      · refine ⟨S₁.erase u, Set.Subset.trans (Finset.coe_subset.mpr (Finset.erase_subset u S₁))
          hS₁_sub, ?_, ?_⟩
        · have her := Finset.mul_prod_erase S₁ (fun v ↦ Polynomial.X - Polynomial.C v) huS
          obtain ⟨W, hW⟩ := hS₁_dvd
          refine ⟨(Polynomial.X - Polynomial.C u) ^ 2 * W, ?_⟩
          rw [hQ₁_eq, hW, ← her]; ring
        · have her := Finset.mul_prod_erase S₁ (fun v ↦ Polynomial.X - Polynomial.C v) huS
          have hprod_eq : Q * ∏ v ∈ S₁.erase u, (Polynomial.X - Polynomial.C v) =
              Q₁ * ∏ v ∈ S₁, (Polynomial.X - Polynomial.C v) := by
            rw [hQ₁_eq, ← her]; ring
          rwa [hprod_eq]
      · refine ⟨insert u S₁, ?_, ?_, ?_⟩
        · intro v hv
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp hv) with rfl | hv'
          · exact hu_mem
          · exact hS₁_sub hv'
        · rw [Finset.prod_insert huS, hQ₁_eq]
          exact mul_dvd_mul_left (Polynomial.X - Polynomial.C u) hS₁_dvd
        · have hprod_eq : Q * ∏ v ∈ insert u S₁, (Polynomial.X - Polynomial.C v) =
              (Polynomial.X - Polynomial.C u) ^ 2 *
                (Q₁ * ∏ v ∈ S₁, (Polynomial.X - Polynomial.C v)) := by
            rw [Finset.prod_insert huS, hQ₁_eq]; ring
          rw [hprod_eq]
          rcases hS₁_sign with hpos | hneg
          · left; intro x hx
            rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
              Polynomial.eval_X, Polynomial.eval_C]
            exact mul_nonneg (sq_nonneg _) (hpos x hx)
          · right; intro x hx
            rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
              Polynomial.eval_X, Polynomial.eval_C]
            exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hneg x hx)
    · push Not at hroot
      refine ⟨∅, by simp, by simp, ?_⟩
      simpa using sign_const_on_Icc_of_no_Ioo_roots hab Q hroot

/-- **Rightmost-Node Positivity for Discrete Orthogonal Polynomials**: for $r \ge 0$, strictly
increasing nodes $t : \mathrm{Fin}\,(r + 1) \to \mathbb{R}$, positive weights $\omega_i > 0$, and a
discrete orthogonal system $Q$, every $Q_j$ ($j < r + 1$) has $j$ simple zeros in $(t_0, t_r)$ and
therefore evaluates strictly positively at the top node $t_r$. -/
theorem IsDiscreteOrthogonal.eval_last_pos {r : ℕ} {t : Fin (r + 1) → ℝ} (ht : StrictMono t)
    {ω : Fin (r + 1) → ℝ} (hω : ∀ i, 0 < ω i) {Q : ℕ → ℝ[X]}
    (hQ : IsDiscreteOrthogonal (r + 1) t ω Q) {j : ℕ} (hj : j < r + 1) :
    0 < (Q j).eval (t (Fin.last r)) := by
  rcases eq_or_ne j 0 with rfl | hj_ne
  · have hdeg0 := hQ.1 0 hj
    have hpos0 := hQ.2.1 0 hj
    have hQ0 : Q 0 = Polynomial.C (Q 0).leadingCoeff := by
      conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
      rw [Polynomial.leadingCoeff, hdeg0]
    rw [hQ0, Polynomial.eval_C]
    exact hpos0
  · set a := t 0
    set b := t (Fin.last r)
    have hab : a ≤ b := ht.monotone (Fin.zero_le _)
    have ht_Icc : ∀ i : Fin (r + 1), t i ∈ Set.Icc a b := fun i ↦
      ⟨ht.monotone (Fin.zero_le i), ht.monotone (Fin.le_last i)⟩
    have hQj_deg := hQ.1 j hj
    have hQj_lead := hQ.2.1 j hj
    have hQj_ne : Q j ≠ 0 := fun h0 ↦ by simp [h0] at hQj_lead
    obtain ⟨S, hS_sub, hS_dvd, hS_sign⟩ :=
      exists_nodal_divisor_same_sign hab j hQj_deg.le hQj_ne
    let R : ℝ[X] := ∏ u ∈ S, (Polynomial.X - Polynomial.C u)
    have hR_monic : R.Monic :=
      Polynomial.monic_prod_of_monic _ _ fun u _ ↦ Polynomial.monic_X_sub_C u
    have hR_deg : R.natDegree = S.card := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun u _ ↦ Polynomial.monic_X_sub_C u]
      simp
    have hcard_le : S.card ≤ j := by
      rw [← hR_deg, ← hQj_deg]
      exact Polynomial.natDegree_le_of_dvd hS_dvd hQj_ne
    have hcard_eq : S.card = j := by
      refine le_antisymm hcard_le ?_
      by_contra! hlt
      obtain ⟨α, hα⟩ := hQ.exists_span S.card (hlt.trans hj) R hR_deg.le
      have horth_R : ∑ i : Fin (r + 1), ω i * (Q j * R).eval (t i) = 0 := by
        have hrew : (∑ i : Fin (r + 1), ω i * (Q j * R).eval (t i)) =
            ∑ l ∈ Finset.range (S.card + 1), α l *
              ∑ i : Fin (r + 1), ω i * (Q j).eval (t i) * (Q l).eval (t i) := by
          have hpt : ∀ i : Fin (r + 1), ω i * (Q j * R).eval (t i) =
              ∑ l ∈ Finset.range (S.card + 1),
                α l * (ω i * (Q j).eval (t i) * (Q l).eval (t i)) := fun i ↦ by
            have hR_ev : R.eval (t i) = ∑ l ∈ Finset.range (S.card + 1),
                α l * (Q l).eval (t i) := by
              conv_lhs => rw [hα, ← Polynomial.coe_evalRingHom, map_sum]
              exact Finset.sum_congr rfl fun l _ ↦ by simp
            rw [Polynomial.eval_mul, hR_ev, Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun l _ ↦ by ring
          simp_rw [hpt]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun l _ ↦ (Finset.mul_sum _ _ _).symm
        rw [hrew]
        refine Finset.sum_eq_zero fun l hl ↦ ?_
        have hl_lt : l < j := by have := Finset.mem_range.mp hl; omega
        rw [hQ.2.2 j hj l (hl_lt.trans hj) hl_lt.ne', mul_zero]
      have hall_prod0 : ∀ i : Fin (r + 1), (Q j * R).eval (t i) = 0 := by
        rcases hS_sign with hpos | hneg
        · have hnn : ∀ i ∈ (Finset.univ : Finset (Fin (r + 1))),
              0 ≤ ω i * (Q j * R).eval (t i) :=
            fun i _ ↦ mul_nonneg (hω i).le (hpos (t i) (ht_Icc i))
          have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp horth_R
          exact fun i ↦ (mul_eq_zero.mp (h0 i (Finset.mem_univ i))).resolve_left (hω i).ne'
        · have hnn : ∀ i ∈ (Finset.univ : Finset (Fin (r + 1))),
              0 ≤ -(ω i * (Q j * R).eval (t i)) :=
            fun i _ ↦ neg_nonneg.mpr
              (mul_nonpos_of_nonneg_of_nonpos (hω i).le (hneg (t i) (ht_Icc i)))
          have hsum_neg : ∑ i : Fin (r + 1), -(ω i * (Q j * R).eval (t i)) = 0 := by
            rw [Finset.sum_neg_distrib, horth_R, neg_zero]
          have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum_neg
          exact fun i ↦ (mul_eq_zero.mp (neg_eq_zero.mp (h0 i (Finset.mem_univ i)))).resolve_left
            (hω i).ne'
      have hall_Qj0 : ∀ i : Fin (r + 1), (Q j).eval (t i) = 0 := fun i ↦ by
        have hp := hall_prod0 i
        rw [Polynomial.eval_mul] at hp
        rcases mul_eq_zero.mp hp with h1 | h2
        · exact h1
        · obtain ⟨W, hW⟩ := hS_dvd
          rw [hW, Polynomial.eval_mul, h2, zero_mul]
      exact hQj_ne (eq_zero_of_eval_zero_fin ht (by rw [hQj_deg]; exact hj) hall_Qj0)
    obtain ⟨W, hW⟩ := hS_dvd
    have hW_ne : W ≠ 0 := fun h0 ↦ hQj_ne (by simp [hW, h0])
    have hW_deg : W.natDegree = 0 := by
      have hmul_deg := Polynomial.natDegree_mul hR_monic.ne_zero hW_ne
      rw [← hW, hQj_deg, hR_deg, hcard_eq] at hmul_deg
      omega
    have hW_eq : W = Polynomial.C (Q j).leadingCoeff := by
      have h1 : W = Polynomial.C W.leadingCoeff := by
        conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hW_deg]
        rw [Polynomial.leadingCoeff, hW_deg]
      have h2 : (Q j).leadingCoeff = W.leadingCoeff := by
        rw [hW, Polynomial.leadingCoeff_mul, hR_monic.leadingCoeff, one_mul]
      rwa [← h2] at h1
    rw [hW, hW_eq, mul_comm, Polynomial.eval_mul, Polynomial.eval_C]
    have hR_b : R.eval b = ∏ u ∈ S, (b - u) := by
      dsimp [R]; rw [Polynomial.eval_prod]
      exact Finset.prod_congr rfl fun u _ ↦ by simp
    rw [hR_b]
    exact mul_pos hQj_lead (Finset.prod_pos fun u hu ↦ sub_pos.mpr (hS_sub hu).2)

/-! ### 3. Descending Christoffel Kernel Step and Partial Nodal Products -/

private lemma inCone_sum {ι : Type*} {InCone : ℝ[X] → Prop} (h0 : InCone 0)
    (hadd : ∀ {p q : ℝ[X]}, InCone p → InCone q → InCone (p + q))
    (s : Finset ι) (f : ι → ℝ[X]) (hf : ∀ i ∈ s, InCone (f i)) :
    InCone (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact hadd (hf i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- **Descending Christoffel Kernel Step**: given a discrete orthogonal system $Q$ on $r + 1$
strictly increasing nodes ($r \ge 1$) whose first $r + 1$ polynomials belong to a convex cone
`InCone`, the Christoffel kernel $Q'_k = \sum_{j=0}^k \frac{Q_j(t_r)}{\|Q_j\|^2} Q_j$ forms a
discrete orthogonal system on the first $r$ nodes with positive weights $\omega'_i = \omega_i (t_r
- t_i)$, stays in `InCone`, and certifies that $\prod_{i=0}^{r-1} (X - t_i)$ belongs to `InCone`. -/
theorem IsDiscreteOrthogonal.christoffel_step {r : ℕ} (hr : 1 ≤ r)
    {t : Fin (r + 1) → ℝ} (ht : StrictMono t)
    {ω : Fin (r + 1) → ℝ} (hω : ∀ i, 0 < ω i)
    {Q : ℕ → ℝ[X]} (hQ : IsDiscreteOrthogonal (r + 1) t ω Q)
    {InCone : ℝ[X] → Prop} (h0 : InCone 0)
    (hadd : ∀ {p q : ℝ[X]}, InCone p → InCone q → InCone (p + q))
    (hsmul : ∀ {c : ℝ} {p : ℝ[X]}, 0 ≤ c → InCone p → InCone (Polynomial.C c * p))
    (hQ_cone : ∀ j < r + 1, InCone (Q j)) :
    let t' : Fin r → ℝ := fun i ↦ t i.castSucc
    let ω' : Fin r → ℝ := fun i ↦ ω i.castSucc * (t (Fin.last r) - t i.castSucc)
    (∀ i : Fin r, 0 < ω' i) ∧
    InCone (∏ i : Fin r, (Polynomial.X - Polynomial.C (t' i))) ∧
    ∃ Q' : ℕ → ℝ[X], IsDiscreteOrthogonal r t' ω' Q' ∧ ∀ j < r, InCone (Q' j) := by
  intro t' ω'
  have hω'_pos : ∀ i : Fin r, 0 < ω' i := fun i ↦
    mul_pos (hω i.castSucc) (sub_pos.mpr (ht (Fin.castSucc_lt_last i)))
  let Nsq : ℕ → ℝ := fun j ↦ ∑ i : Fin (r + 1), ω i * ((Q j).eval (t i)) ^ 2
  let c : ℕ → ℝ := fun j ↦ (Q j).eval (t (Fin.last r)) / Nsq j
  have hc_pos : ∀ j < r + 1, 0 < c j := fun j hj ↦
    div_pos (hQ.eval_last_pos ht hω hj) (hQ.normSq_pos ht hω hj)
  let Q' : ℕ → ℝ[X] := fun k ↦ ∑ j ∈ Finset.range (k + 1), Polynomial.C (c j) * Q j
  have hQ'_cone : ∀ k < r + 1, InCone (Q' k) := fun k hk ↦
    inCone_sum h0 hadd _ _ fun j hj ↦ by
      have hj_lt : j < r + 1 := by have := Finset.mem_range.mp hj; omega
      exact hsmul (hc_pos j hj_lt).le (hQ_cone j hj_lt)
  have hQ'_deg_lead : ∀ k < r + 1, (Q' k).natDegree = k ∧ 0 < (Q' k).leadingCoeff :=
    fun k hk ↦ by
      have hdeg_le : (Q' k).natDegree ≤ k := by
        dsimp [Q']
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
        have hj_le : j ≤ k := by have := Finset.mem_range.mp hj; omega
        exact (Polynomial.natDegree_C_mul_le _ _).trans (by rw [hQ.1 j (by omega)]; exact hj_le)
      have hcoeff_k : (Q' k).coeff k = c k * (Q k).leadingCoeff := by
        dsimp [Q']
        rw [← Polynomial.lcoeff_apply, map_sum, Finset.sum_range_succ, Polynomial.lcoeff_apply,
          Polynomial.coeff_C_mul]
        have hlow : ∑ j ∈ Finset.range k,
            (Polynomial.lcoeff ℝ k) (Polynomial.C (c j) * Q j) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            rw [Polynomial.lcoeff_apply]
            exact Polynomial.coeff_eq_zero_of_natDegree_lt
              ((Polynomial.natDegree_C_mul_le _ _).trans_lt
                (by rw [hQ.1 j (by have := Finset.mem_range.mp hj; omega)]
                    exact Finset.mem_range.mp hj))
        rw [hlow, zero_add, Polynomial.leadingCoeff, hQ.1 k hk]
      have hcoeff_pos : 0 < (Q' k).coeff k := by
        rw [hcoeff_k]; exact mul_pos (hc_pos k hk) (hQ.2.1 k hk)
      have hdeg_eq : (Q' k).natDegree = k :=
        le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero hcoeff_pos.ne')
      exact ⟨hdeg_eq, by rwa [Polynomial.leadingCoeff, hdeg_eq]⟩
  -- Step 1: Reproducing kernel identity at `t (Fin.last r)`.
  have hrepro : ∀ k < r + 1, ∀ p : ℝ[X], p.natDegree ≤ k →
      ∑ i : Fin (r + 1), ω i * (Q' k).eval (t i) * p.eval (t i) = p.eval (t (Fin.last r)) :=
    fun k hk p hp ↦ by
      obtain ⟨α, hα⟩ := hQ.exists_span k hk p hp
      have hp_ev : ∀ x : ℝ, p.eval x = ∑ l ∈ Finset.range (k + 1), α l * (Q l).eval x := fun x ↦ by
        conv_lhs => rw [hα, ← Polynomial.coe_evalRingHom, map_sum]
        exact Finset.sum_congr rfl fun l _ ↦ by simp
      have hQ'_ev : ∀ x : ℝ, (Q' k).eval x = ∑ j ∈ Finset.range (k + 1), c j * (Q j).eval x :=
        fun x ↦ by
          dsimp [Q']; rw [← Polynomial.coe_evalRingHom, map_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by simp
      have hpt : ∀ i : Fin (r + 1), ω i * (Q' k).eval (t i) * p.eval (t i) =
          ∑ j ∈ Finset.range (k + 1), ∑ l ∈ Finset.range (k + 1),
            c j * α l * (ω i * (Q j).eval (t i) * (Q l).eval (t i)) := fun i ↦ by
        rw [hQ'_ev, hp_ev, mul_assoc, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ ↦ by ring
      simp_rw [hpt]
      rw [Finset.sum_comm]
      have hswap : ∀ j ∈ Finset.range (k + 1),
          (∑ i : Fin (r + 1), ∑ l ∈ Finset.range (k + 1),
              c j * α l * (ω i * (Q j).eval (t i) * (Q l).eval (t i))) =
            α j * (Q j).eval (t (Fin.last r)) := fun j hj ↦ by
        have hj_lt : j < r + 1 := by have := Finset.mem_range.mp hj; omega
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum]
        rw [Finset.sum_eq_single j
          (fun l hl hlj ↦ by
            have hl_lt : l < r + 1 := by have := Finset.mem_range.mp hl; omega
            rw [hQ.2.2 j hj_lt l hl_lt hlj.symm, mul_zero])
          (fun hnot ↦ absurd hj hnot)]
        have hsq_eq : (∑ i : Fin (r + 1), ω i * (Q j).eval (t i) * (Q j).eval (t i)) = Nsq j :=
          Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hsq_eq]
        dsimp [c]
        have hN_ne : Nsq j ≠ 0 := (hQ.normSq_pos ht hω hj_lt).ne'
        field_simp [hN_ne]
      rw [Finset.sum_congr rfl hswap, hp_ev]
  -- Step 2: Orthogonality of `Q'` on the reduced nodes `t'` with weights `ω'`.
  have hQ'_ortho_lt : ∀ k < r, ∀ l < k,
      ∑ i : Fin r, ω' i * (Q' k).eval (t' i) * (Q' l).eval (t' i) = 0 := fun k hk l hlk ↦ by
    let p : ℝ[X] := (Polynomial.C (t (Fin.last r)) - Polynomial.X) * Q' l
    have hp_deg : p.natDegree ≤ k := by
      have h1 : (Polynomial.C (t (Fin.last r)) - Polynomial.X).natDegree ≤ 1 :=
        (Polynomial.natDegree_sub_le _ _).trans (by simp)
      have h2 : (Q' l).natDegree = l := (hQ'_deg_lead l (by omega)).1
      exact Polynomial.natDegree_mul_le.trans (by omega)
    have hsum_full := hrepro k (by omega) p hp_deg
    rw [Fin.sum_univ_castSucc] at hsum_full
    have hlast_zero : p.eval (t (Fin.last r)) = 0 := by simp [p]
    rw [hlast_zero, mul_zero, add_zero] at hsum_full
    have hcongr : (∑ i : Fin r, ω' i * (Q' k).eval (t' i) * (Q' l).eval (t' i)) =
        ∑ i : Fin r, ω i.castSucc * (Q' k).eval (t i.castSucc) * p.eval (t i.castSucc) :=
      Finset.sum_congr rfl fun i _ ↦ by
        dsimp [ω', t', p]
        simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
        ring
    rw [hcongr, hsum_full]
  have hQ'_ortho : IsDiscreteOrthogonal r t' ω' Q' := by
    refine ⟨fun j hj ↦ (hQ'_deg_lead j (by omega)).1,
      fun j hj ↦ (hQ'_deg_lead j (by omega)).2, fun j hj l hl hjl ↦ ?_⟩
    rcases lt_or_gt_of_ne hjl with hlt | hgt
    · rw [← hQ'_ortho_lt l hl j hlt]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    · exact hQ'_ortho_lt j hj l hgt
  -- Step 3: Vanishing of `Q' r` on `t'` and identification with `∏ i, (X - t' i)`.
  have hnodal_roots : ∀ i₀ : Fin r, (Q' r).eval (t' i₀) = 0 := fun i₀ ↦ by
    let p : ℝ[X] := (Polynomial.C (t (Fin.last r)) - Polynomial.X) *
      ∏ l ∈ (Finset.univ : Finset (Fin r)).erase i₀, (Polynomial.X - Polynomial.C (t' l))
    have hp_deg : p.natDegree ≤ r := by
      have h1 : (Polynomial.C (t (Fin.last r)) - Polynomial.X).natDegree ≤ 1 :=
        (Polynomial.natDegree_sub_le _ _).trans (by simp)
      have h2 : (∏ l ∈ (Finset.univ : Finset (Fin r)).erase i₀,
          (Polynomial.X - Polynomial.C (t' l))).natDegree ≤ r - 1 := by
        refine (Polynomial.natDegree_prod_le _ _).trans ?_
        have hlin : ∀ l ∈ (Finset.univ : Finset (Fin r)).erase i₀,
            (Polynomial.X - Polynomial.C (t' l)).natDegree ≤ 1 :=
          fun l _ ↦ by rw [Polynomial.natDegree_X_sub_C]
        have hcard : ((Finset.univ : Finset (Fin r)).erase i₀).card = r - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
        exact (Finset.sum_le_sum hlin).trans (by simp [hcard])
      exact Polynomial.natDegree_mul_le.trans (by omega)
    have hsum_full := hrepro r (Nat.lt_succ_self r) p hp_deg
    rw [Fin.sum_univ_castSucc] at hsum_full
    have hp_last : p.eval (t (Fin.last r)) = 0 := by simp [p]
    rw [hp_last, mul_zero, add_zero] at hsum_full
    have hp_other : ∀ i : Fin r, i ≠ i₀ → p.eval (t' i) = 0 := fun i hi ↦ by
      dsimp [p]
      rw [Polynomial.eval_mul, Polynomial.eval_prod,
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩) (by simp), mul_zero]
    rw [Finset.sum_eq_single i₀
      (fun i _ hi ↦ by rw [hp_other i hi, mul_zero])
      (fun hnot ↦ absurd (Finset.mem_univ i₀) hnot)] at hsum_full
    have hp_i₀ : p.eval (t' i₀) ≠ 0 := by
      dsimp [p]
      rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_prod]
      refine mul_ne_zero (sub_ne_zero.mpr (ht (Fin.castSucc_lt_last i₀)).ne')
        (Finset.prod_ne_zero_iff.mpr fun l hl ↦ ?_)
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      have hne : i₀.castSucc ≠ l.castSucc :=
        Fin.castSucc_injective r |>.ne (Finset.ne_of_mem_erase hl).symm
      exact sub_ne_zero.mpr (ht.injective.ne hne)
    exact ((mul_eq_zero.mp ((mul_eq_zero.mp hsum_full).resolve_right hp_i₀)).resolve_left
      (hω i₀.castSucc).ne')
  let Φ : ℝ[X] := ∏ i : Fin r, (Polynomial.X - Polynomial.C (t' i))
  have hΦ_eq : Φ = Polynomial.C ((Q' r).leadingCoeff)⁻¹ * Q' r := by
    have hQr_deg := (hQ'_deg_lead r (Nat.lt_succ_self r)).1
    have hQr_lead := (hQ'_deg_lead r (Nat.lt_succ_self r)).2
    have hΦ_monic : Φ.Monic :=
      Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C (t' i)
    have hΦ_deg : Φ.natDegree = r := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C (t' i)]
      simp
    let diff := Φ - Polynomial.C ((Q' r).leadingCoeff)⁻¹ * Q' r
    have hdiff_deg : diff.natDegree < r := by
      by_cases hd0 : diff = 0
      · rw [hd0, Polynomial.natDegree_zero]; omega
      · refine lt_of_le_of_ne ?_ fun heq ↦ ?_
        · exact (Polynomial.natDegree_sub_le _ _).trans
            (max_le hΦ_deg.le ((Polynomial.natDegree_C_mul_le _ _).trans hQr_deg.le))
        · have hlc : diff.coeff r = 0 := by
            change (Φ - Polynomial.C ((Q' r).leadingCoeff)⁻¹ * Q' r).coeff r = 0
            rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul,
              show Φ.coeff r = 1 by
                rw [← hΦ_monic.leadingCoeff, Polynomial.leadingCoeff, hΦ_deg],
              show (Q' r).coeff r = (Q' r).leadingCoeff by
                rw [Polynomial.leadingCoeff, hQr_deg],
              inv_mul_cancel₀ hQr_lead.ne', sub_self]
          exact Polynomial.leadingCoeff_ne_zero.mpr hd0
            (by rwa [Polynomial.leadingCoeff, heq])
    have ht'_mono : StrictMono t' := fun i j hij ↦ ht (Fin.castSucc_lt_castSucc_iff.mpr hij)
    have hdiff_roots : ∀ i : Fin r, diff.eval (t' i) = 0 := fun i ↦ by
      dsimp [diff, Φ]
      rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, hnodal_roots i, mul_zero,
        sub_zero, Polynomial.eval_prod, Finset.prod_eq_zero (Finset.mem_univ i) (by simp)]
    exact sub_eq_zero.mp (eq_zero_of_eval_zero_fin ht'_mono hdiff_deg hdiff_roots)
  refine ⟨hω'_pos, ?_, Q', hQ'_ortho, fun j hj ↦ hQ'_cone j (by omega)⟩
  change InCone Φ
  rw [hΦ_eq]
  exact hsmul (inv_nonneg.mpr (hQ'_deg_lead r (Nat.lt_succ_self r)).2.le)
    (hQ'_cone r (Nat.lt_succ_self r))

/-- **Iterated Descending Christoffel Positivity for Partial Nodal Products**: if $Q$ is a discrete
orthogonal system on $m$ strictly increasing nodes $t_0 < \dots < t_{m-1}$ with positive weights
$\omega_i > 0$ and $Q_0, \dots, Q_{m-1}$ belong to a convex polynomial cone `InCone`, then every
partial nodal product $\prod_{i < r} (X - t_i)$ for $1 \le r < m$ belongs to `InCone`. -/
theorem IsDiscreteOrthogonal.partialNodal_inCone {m : ℕ} {t : Fin m → ℝ} (ht : StrictMono t)
    {ω : Fin m → ℝ} (hω : ∀ i, 0 < ω i) {Q : ℕ → ℝ[X]} (hQ : IsDiscreteOrthogonal m t ω Q)
    {InCone : ℝ[X] → Prop} (h0 : InCone 0)
    (hadd : ∀ {p q : ℝ[X]}, InCone p → InCone q → InCone (p + q))
    (hsmul : ∀ {c : ℝ} {p : ℝ[X]}, 0 ≤ c → InCone p → InCone (Polynomial.C c * p))
    (hQ_cone : ∀ j < m, InCone (Q j)) {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r < m) :
    InCone (∏ i : Fin r, (Polynomial.X - Polynomial.C (t (Fin.castLE hr2.le i)))) := by
  let tSub : ∀ s ≤ m, Fin s → ℝ := fun s hs i ↦ t (Fin.castLE hs i)
  have htSub_mono : ∀ s (hs : s ≤ m), StrictMono (tSub s hs) := fun _ _ _ _ hij ↦ ht hij
  have hind : ∀ n : ℕ, n < m →
      (∃ (ωn : Fin (m - n) → ℝ) (Qn : ℕ → ℝ[X]),
        (∀ i, 0 < ωn i) ∧
        IsDiscreteOrthogonal (m - n) (tSub (m - n) (Nat.sub_le m n)) ωn Qn ∧
        (∀ j < m - n, InCone (Qn j))) ∧
      (0 < n → InCone
        (∏ i : Fin (m - n),
          (Polynomial.X - Polynomial.C (tSub (m - n) (Nat.sub_le m n) i)))) := by
    intro n
    induction n with
    | zero =>
      intro _
      simp only [Nat.sub_zero, lt_self_iff_false, IsEmpty.forall_iff, and_true]
      exact ⟨ω, Q, hω, hQ, hQ_cone⟩
    | succ k ih =>
      intro hk
      obtain ⟨⟨ωk, Qk, hωk_pos, hQk_ortho, hQk_cone⟩, _⟩ := ih (by omega)
      let tCast : Fin ((m - (k + 1)) + 1) → ℝ := tSub ((m - (k + 1)) + 1) (by omega)
      let ωCast : Fin ((m - (k + 1)) + 1) → ℝ := fun i ↦ ωk ⟨i.val, by omega⟩
      have hQk_cast : IsDiscreteOrthogonal ((m - (k + 1)) + 1) tCast ωCast Qk := by
        refine ⟨fun j hj ↦ hQk_ortho.1 j (by omega),
          fun j hj ↦ hQk_ortho.2.1 j (by omega), fun j hj l hl hjl ↦ ?_⟩
        rw [← hQk_ortho.2.2 j (by omega) l (by omega) hjl]
        exact Finset.sum_bij (fun i _ ↦ ⟨i.val, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
          (fun i₁ _ i₂ _ h12 ↦ Fin.ext (Fin.mk.inj h12))
          (fun i _ ↦ ⟨⟨i.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun _ _ ↦ rfl)
      obtain ⟨hω'_pos, hΦ_cone, Q', hQ'_ortho, hQ'_cone⟩ :=
        hQk_cast.christoffel_step (by omega : 1 ≤ m - (k + 1))
          (htSub_mono ((m - (k + 1)) + 1) (by omega))
          (fun i ↦ hωk_pos ⟨i.val, by omega⟩) h0 hadd hsmul
          (fun j hj ↦ hQk_cone j (by omega))
      exact ⟨⟨_, Q', hω'_pos, hQ'_ortho, hQ'_cone⟩, fun _ ↦ hΦ_cone⟩
  have hinst := (hind (m - r) (by omega)).2 (by omega)
  have hprod_eq : (∏ i : Fin (m - (m - r)),
        (Polynomial.X - Polynomial.C (tSub (m - (m - r)) (Nat.sub_le m (m - r)) i))) =
      ∏ i : Fin r, (Polynomial.X - Polynomial.C (t (Fin.castLE hr2.le i))) :=
    Finset.prod_bij (fun i _ ↦ ⟨i.val, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun i₁ _ i₂ _ h12 ↦ Fin.ext (Fin.mk.inj h12))
      (fun i _ ↦ ⟨⟨i.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)
  rwa [hprod_eq] at hinst

end PaperLib.OrthogonalPolynomials

end
