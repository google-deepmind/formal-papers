/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Topology.LocallyClosed
public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.SimplicialCone
public import TauCeti.Analysis.Polynomial.ContinuityOfRoots.Basic
public import TauCeti.Geometry.RealAlgebraic.CAD.Existence

/-!
# Analytic and Algebraic Lifting Lemmas for Semialgebraic Triangulation

This module establishes the algebraic and analytic tools required to lift a triangulation of a
compact semialgebraic base `S_base ⊆ ℝⁿ` across a cylindrical algebraic decomposition to a compact
semialgebraic set `S ⊆ ℝⁿ⁺¹`: invertible quasi-monic linear shears, single-cell containment for
open simplices over triangulated CAD closures, continuous extension of real root functions to a
closed standard simplex, and face-restriction/coincidence-locus structure for delineated roots.

## Main declarations

* `AlgebraicGeometry.shearLinearEquiv`, `AlgebraicGeometry.shearHomeomorph`,
  `AlgebraicGeometry.shearPoly`, `AlgebraicGeometry.isSemialgebraic_preimage_shearLinearEquiv`,
  `AlgebraicGeometry.shearLinearEquiv_zero`, `AlgebraicGeometry.shearLinearEquiv_one_ne_refl`, and
  `AlgebraicGeometry.exists_shear_constant_degree`: invertible linear shears on `ℝⁿ⁺¹`, basic
  non-vacuity witnesses, and existence of a shear making every nonzero member of a finite real
  polynomial family quasi-monic of constant degree in `X 0` across all base fibers.
* `AlgebraicGeometry.isConnected_openFace_standardSimplex` and
  `AlgebraicGeometry.exists_unique_cad_cell_of_closure_subcomplex`: connectedness of open faces of
  standard simplices and single-cell containment for open simplices of a triangulation whose CAD
  cell closures are cut out by precomplexes.
* `AlgebraicGeometry.exists_continuous_extension_root_standardSimplex`: continuous extension of a
  real root function from the open interior of a nonempty standard simplex for a continuous family
  of real polynomials of constant degree to the entire closed simplex.
* `AlgebraicGeometry.exists_unique_delineation_index_on_openFace` and
  `AlgebraicGeometry.exists_coincidence_finset_of_face_indices`: unique delineation section on
  every nonempty open face and downward-closed finite face decomposition of the coincidence locus
  of two continuous functions on a standard simplex.
-/

public section

noncomputable section

open Set Topology MvPolynomial Polynomial TauCeti TauCeti.SetLike AbstractSimplicialComplex

namespace AlgebraicGeometry

/-! ### Linear shear making a finite polynomial family quasi-monic in `X 0` -/

/-- Invertible linear shear on `ℝⁿ⁺¹` fixing coordinate `0` and shifting `y_{i+1} ↦ y_{i+1} +
y_0 v_i`. -/
def shearLinearEquiv {n : ℕ} (v : Fin n → ℝ) : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ) where
  toFun y := Fin.cons (y 0) fun i ↦ y i.succ + y 0 * v i
  invFun z := Fin.cons (z 0) fun i ↦ z i.succ - z 0 * v i
  map_add' y₁ y₂ := by
    ext k
    refine Fin.cases ?_ (fun i ↦ ?_) k
    · simp
    · simp; ring
  map_smul' c y := by
    ext k
    refine Fin.cases ?_ (fun i ↦ ?_) k
    · simp
    · simp; ring
  left_inv y := by
    ext k
    refine Fin.cases ?_ (fun i ↦ ?_) k <;> simp
  right_inv z := by
    ext k
    refine Fin.cases ?_ (fun i ↦ ?_) k <;> simp

/-- Applying `shearLinearEquiv v` preserves coordinate `0`. -/
@[simp]
theorem shearLinearEquiv_apply_zero {n : ℕ} (v : Fin n → ℝ) (y : Fin (n + 1) → ℝ) :
    shearLinearEquiv v y 0 = y 0 := by
  simp [shearLinearEquiv]

/-- Applying `shearLinearEquiv v` shifts coordinate `i.succ` by `y 0 * v i`. -/
@[simp]
theorem shearLinearEquiv_apply_succ {n : ℕ} (v : Fin n → ℝ) (y : Fin (n + 1) → ℝ) (i : Fin n) :
    shearLinearEquiv v y i.succ = y i.succ + y 0 * v i := by
  simp [shearLinearEquiv]

/-- The linear shear with zero shear vector is the identity linear equivalence. -/
@[simp]
theorem shearLinearEquiv_zero {n : ℕ} :
    shearLinearEquiv (0 : Fin n → ℝ) = LinearEquiv.refl ℝ (Fin (n + 1) → ℝ) := by
  ext y k
  refine Fin.cases ?_ (fun i ↦ ?_) k <;> simp

/-- A nonzero linear shear on `Fin 2 → ℝ` is not the identity linear equivalence. -/
theorem shearLinearEquiv_one_ne_refl :
    shearLinearEquiv (1 : Fin 1 → ℝ) ≠ LinearEquiv.refl ℝ (Fin 2 → ℝ) := by
  intro h
  have h1 := congrArg (fun e ↦ e ![1, 0] 1) h
  simp [shearLinearEquiv] at h1

/-- The linear shear `shearLinearEquiv v` as a homeomorphism of `ℝⁿ⁺¹`. -/
@[expose]
def shearHomeomorph {n : ℕ} (v : Fin n → ℝ) : (Fin (n + 1) → ℝ) ≃ₜ (Fin (n + 1) → ℝ) where
  toEquiv := (shearLinearEquiv v).toEquiv
  continuous_toFun := by
    refine continuous_pi fun k ↦ ?_
    refine Fin.cases ?_ (fun i ↦ ?_) k
    · simpa [shearLinearEquiv] using continuous_apply (0 : Fin (n + 1))
    · change Continuous fun y : Fin (n + 1) → ℝ ↦ y i.succ + y 0 * v i
      exact (continuous_apply i.succ).add
        ((continuous_apply (0 : Fin (n + 1))).mul continuous_const)
  continuous_invFun := by
    refine continuous_pi fun k ↦ ?_
    refine Fin.cases ?_ (fun i ↦ ?_) k
    · simpa [shearLinearEquiv] using continuous_apply (0 : Fin (n + 1))
    · change Continuous fun y : Fin (n + 1) → ℝ ↦ y i.succ - y 0 * v i
      exact (continuous_apply i.succ).sub
        ((continuous_apply (0 : Fin (n + 1))).mul continuous_const)

/-- Evaluating `shearHomeomorph v` agrees with `shearLinearEquiv v`. -/
@[simp]
theorem shearHomeomorph_apply {n : ℕ} (v : Fin n → ℝ) (y : Fin (n + 1) → ℝ) :
    shearHomeomorph v y = shearLinearEquiv v y := rfl

/-- Evaluating `(shearHomeomorph v).symm` agrees with `(shearLinearEquiv v).symm`. -/
@[simp]
theorem shearHomeomorph_symm_apply {n : ℕ} (v : Fin n → ℝ) (z : Fin (n + 1) → ℝ) :
    (shearHomeomorph v).symm z = (shearLinearEquiv v).symm z := rfl

/-- Polynomial pullback along `shearLinearEquiv v`: sends `X 0 ↦ X 0` and
`X (i + 1) ↦ X (i + 1) + v i * X 0`. -/
def shearPoly {n : ℕ} (v : Fin n → ℝ) :
    MvPolynomial (Fin (n + 1)) ℝ →ₐ[ℝ] MvPolynomial (Fin (n + 1)) ℝ :=
  MvPolynomial.aeval (Fin.cons (MvPolynomial.X 0) fun i ↦
    MvPolynomial.X i.succ + MvPolynomial.C (v i) * MvPolynomial.X 0)

/-- Evaluating the sheared polynomial `shearPoly v p` at `y` equals evaluating `p` at
`shearLinearEquiv v y`. -/
@[simp]
theorem eval_shearPoly {n : ℕ} (v : Fin n → ℝ) (y : Fin (n + 1) → ℝ)
    (p : MvPolynomial (Fin (n + 1)) ℝ) :
    MvPolynomial.eval y (shearPoly v p) = MvPolynomial.eval (shearLinearEquiv v y) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [shearPoly]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p k hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    refine Fin.cases ?_ (fun i ↦ ?_) k
    · simp [shearPoly]
    · simp [shearPoly, mul_comm]

/-- Preimage of a semialgebraic set under `shearLinearEquiv v` is semialgebraic. -/
theorem isSemialgebraic_preimage_shearLinearEquiv {n : ℕ} (v : Fin n → ℝ)
    {S : Set (Fin (n + 1) → ℝ)} (hS : IsSemialgebraic S) :
    IsSemialgebraic (shearLinearEquiv v ⁻¹' S) := by
  let q : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℝ :=
    Fin.cons (MvPolynomial.X 0) fun i ↦
      MvPolynomial.X i.succ + MvPolynomial.C (v i) * MvPolynomial.X 0
  have hq : (fun y ↦ fun k ↦ MvPolynomial.eval y (q k)) = shearLinearEquiv v := by
    ext y k
    refine Fin.cases ?_ (fun i ↦ ?_) k
    · simp [q]
    · simp [q, mul_comm]
  rw [← hq]
  exact hS.preimage_eval q

private theorem natDegree_add_C_mul_X_pow_le (a b : ℝ) (k : ℕ) :
    ((Polynomial.C a + Polynomial.C b * Polynomial.X) ^ k).natDegree ≤ k := by
  calc ((Polynomial.C a + Polynomial.C b * Polynomial.X) ^ k).natDegree
      ≤ k * (Polynomial.C a + Polynomial.C b * Polynomial.X).natDegree := natDegree_pow_le
    _ ≤ k * 1 := Nat.mul_le_mul_left k <|
        (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_mul_le).trans (by simp)))
    _ = k := mul_one k

private theorem coeff_add_C_mul_X_pow (a b : ℝ) (k : ℕ) :
    ((Polynomial.C a + Polynomial.C b * Polynomial.X) ^ k).coeff k = b ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_add, coeff_add]
    have h1 : (((Polynomial.C a + Polynomial.C b * Polynomial.X) ^ k) * Polynomial.C a).coeff
        (k + 1) = 0 := by
      refine coeff_eq_zero_of_natDegree_lt ?_
      calc (((Polynomial.C a + Polynomial.C b * Polynomial.X) ^ k) * Polynomial.C a).natDegree
          ≤ ((Polynomial.C a + Polynomial.C b * Polynomial.X) ^ k).natDegree +
              (Polynomial.C a).natDegree := natDegree_mul_le
        _ ≤ k + 0 := Nat.add_le_add (natDegree_add_C_mul_X_pow_le a b k) (by simp)
        _ < k + 1 := Nat.lt_succ_self k
    rw [h1, zero_add, ← mul_assoc, Polynomial.coeff_mul_X, mul_comm _ (Polynomial.C b),
      Polynomial.coeff_C_mul, ih, pow_succ']

private theorem finsupp_degree_eq_succ {n : ℕ} (m : Fin (n + 1) →₀ ℕ) :
    m.degree = m 0 + ∑ i : Fin n, m i.succ := by
  rw [Finsupp.degree_apply,
    Finset.sum_subset (Finset.subset_univ m.support) fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi,
    Fin.sum_univ_succ]

private theorem natDegree_prod_le {α : Type*} (s : Finset α) (f : α → ℝ[X]) (d : α → ℕ)
    (hd : ∀ i ∈ s, (f i).natDegree ≤ d i) :
    (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, d i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    refine (natDegree_mul_le).trans ?_
    exact Nat.add_le_add (hd a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hd i (Finset.mem_insert_of_mem hi))

private theorem coeff_mul_sum_of_natDegree_le {f g : ℝ[X]} {d₁ d₂ : ℕ}
    (hf : f.natDegree ≤ d₁) (hg : g.natDegree ≤ d₂) :
    (f * g).coeff (d₁ + d₂) = f.coeff d₁ * g.coeff d₂ := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (d₁, d₂)]
  · intro x hx hne
    have hsum : x.1 + x.2 = d₁ + d₂ := Finset.mem_antidiagonal.mp hx
    by_cases h1 : d₁ < x.1
    · rw [coeff_eq_zero_of_natDegree_lt (hf.trans_lt h1), zero_mul]
    · have h2 : d₂ < x.2 := by
        by_contra hle
        apply hne
        exact Prod.ext (by omega) (by omega)
      rw [coeff_eq_zero_of_natDegree_lt (hg.trans_lt h2), mul_zero]
  · intro hnot
    exact (hnot (Finset.mem_antidiagonal.mpr rfl)).elim

private theorem coeff_prod_sum_eq {α : Type*} (s : Finset α) (f : α → ℝ[X]) (d : α → ℕ)
    (hd : ∀ i ∈ s, (f i).natDegree ≤ d i) :
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (f i).coeff (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    have hdeg_a := hd a (Finset.mem_insert_self a s)
    have hdeg_s := natDegree_prod_le s f d (fun i hi ↦ hd i (Finset.mem_insert_of_mem hi))
    rw [coeff_mul_sum_of_natDegree_le hdeg_a hdeg_s,
      ih (fun i hi ↦ hd i (Finset.mem_insert_of_mem hi))]

private theorem fiber_shearPoly_eq_aeval {n : ℕ} (v x : Fin n → ℝ)
    (p : MvPolynomial (Fin (n + 1)) ℝ) :
    (MvPolynomial.finSuccEquiv ℝ n (shearPoly v p)).map (MvPolynomial.eval x) =
      MvPolynomial.aeval (Fin.cons Polynomial.X fun i ↦
        Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X) p := by
  let L : MvPolynomial (Fin (n + 1)) ℝ →ₐ[ℝ] ℝ[X] :=
    (Polynomial.mapAlgHom (MvPolynomial.aeval x)).comp
      ((MvPolynomial.finSuccEquiv ℝ n).toAlgHom.comp (shearPoly v))
  have hL : L = MvPolynomial.aeval (Fin.cons Polynomial.X fun i ↦
      Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X) := by
    refine MvPolynomial.algHom_ext fun k ↦ ?_
    refine Fin.cases ?_ (fun i ↦ ?_) k
    · simp [L, shearPoly, MvPolynomial.finSuccEquiv_X_zero]
    · simp [L, shearPoly, MvPolynomial.finSuccEquiv_apply, Polynomial.map_add, Polynomial.map_mul]
  have heq : (MvPolynomial.finSuccEquiv ℝ n (shearPoly v p)).map (MvPolynomial.eval x) = L p := rfl
  rw [heq, hL]

private theorem exists_eval_homogeneousComponent_ne_zero {n : ℕ}
    {p : MvPolynomial (Fin (n + 1)) ℝ} (hp : p ≠ 0) :
    MvPolynomial.aeval (Fin.cons (1 : MvPolynomial (Fin n) ℝ) MvPolynomial.X)
      (MvPolynomial.homogeneousComponent p.totalDegree p) ≠ 0 := by
  classical
  set d := p.totalDegree
  have hex : ∃ m ∈ p.support, m.degree = d := by
    have hne : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp
    obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image p.support (fun m ↦ m.sum fun _ k ↦ k) hne
    refine ⟨m, hm, le_antisymm (MvPolynomial.le_totalDegree hm) ?_⟩
    exact Finset.sup_le fun m' hm' ↦ hmax m' hm'
  obtain ⟨m₀, hm₀, hm₀d⟩ := hex
  let tailExp (m : Fin (n + 1) →₀ ℕ) : Fin n →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm fun i ↦ m i.succ
  have htail_apply (m : Fin (n + 1) →₀ ℕ) (i : Fin n) : tailExp m i = m i.succ := rfl
  have htail_inj {m₁ m₂ : Fin (n + 1) →₀ ℕ}
      (h1 : m₁.degree = d) (h2 : m₂.degree = d)
      (ht : tailExp m₁ = tailExp m₂) : m₁ = m₂ := by
    ext k
    refine Fin.cases ?_ (fun i ↦ congrArg (fun f ↦ f i) ht) k
    have hs1 : m₁ 0 + ∑ i : Fin n, m₁ i.succ = d := (finsupp_degree_eq_succ m₁).symm.trans h1
    have hs2 : m₂ 0 + ∑ i : Fin n, m₂ i.succ = d := (finsupp_degree_eq_succ m₂).symm.trans h2
    have hsum : ∑ i : Fin n, m₁ i.succ = ∑ i : Fin n, m₂ i.succ :=
      Finset.sum_congr rfl fun i _ ↦ congrArg (fun f ↦ f i) ht
    omega
  let q : MvPolynomial (Fin n) ℝ :=
    MvPolynomial.aeval (Fin.cons (1 : MvPolynomial (Fin n) ℝ) MvPolynomial.X)
      (MvPolynomial.homogeneousComponent d p)
  intro hq0
  have hcoeff0 : q.coeff (tailExp m₀) = 0 := by simp [q, hq0]
  have hmon (m : Fin (n + 1) →₀ ℕ) (a : ℝ) :
      MvPolynomial.aeval (Fin.cons (1 : MvPolynomial (Fin n) ℝ) MvPolynomial.X)
        (MvPolynomial.monomial m a) = MvPolynomial.monomial (tailExp m) a := by
    rw [MvPolynomial.aeval_monomial, MvPolynomial.monomial_eq, MvPolynomial.algebraMap_eq]
    congr 1
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_succ]
    simp [htail_apply]
  have hq_sum : q = ∑ m ∈ (MvPolynomial.homogeneousComponent d p).support,
      MvPolynomial.monomial (tailExp m) ((MvPolynomial.homogeneousComponent d p).coeff m) := by
    dsimp only [q]
    conv_lhs => rw [(MvPolynomial.homogeneousComponent d p).as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun m _ ↦ hmon m _
  have hm₀_mem : m₀ ∈ (MvPolynomial.homogeneousComponent d p).support := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_homogeneousComponent]
    simp only [hm₀d, ↓reduceIte]
    exact MvPolynomial.mem_support_iff.mp hm₀
  have hcoeff_val : q.coeff (tailExp m₀) = p.coeff m₀ := by
    rw [hq_sum, MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single m₀]
    · simp [MvPolynomial.coeff_monomial, MvPolynomial.coeff_homogeneousComponent, hm₀d]
    · intro m hm hmne
      have hne_tail : tailExp m ≠ tailExp m₀ := by
        intro heq
        have hmd : m.degree = d := by
          by_contra hne
          have h0 := MvPolynomial.coeff_homogeneousComponent d p m
          simp only [hne, ↓reduceIte] at h0
          exact MvPolynomial.mem_support_iff.mp hm h0
        exact hmne (htail_inj hmd hm₀d heq)
      simp [MvPolynomial.coeff_monomial, hne_tail.symm]
    · intro hnot; exact (hnot hm₀_mem).elim
  rw [hcoeff_val] at hcoeff0
  exact (MvPolynomial.mem_support_iff.mp hm₀) hcoeff0

/-- **Quasi-monic linear shear.** Given finitely many real polynomials in `n + 1` variables, there
exists a shear vector `v : Fin n → ℝ` such that every nonzero `p ∈ P₀`, after pullback by
`shearPoly v` and splitting off `X 0`, specializes on every fiber `x : Fin n → ℝ` to a nonzero
univariate polynomial of constant degree `p.totalDegree`. -/
theorem exists_shear_constant_degree {n : ℕ} (P₀ : Finset (MvPolynomial (Fin (n + 1)) ℝ)) :
    ∃ v : Fin n → ℝ, ∀ p ∈ P₀, p ≠ 0 → ∀ x : Fin n → ℝ,
      ((MvPolynomial.finSuccEquiv ℝ n (shearPoly v p)).map (MvPolynomial.eval x)).degree =
        (p.totalDegree : WithBot ℕ) ∧
      (MvPolynomial.finSuccEquiv ℝ n (shearPoly v p)).map (MvPolynomial.eval x) ≠ 0 := by
  classical
  let topDehomog (p : MvPolynomial (Fin (n + 1)) ℝ) : MvPolynomial (Fin n) ℝ :=
    MvPolynomial.aeval (Fin.cons (1 : MvPolynomial (Fin n) ℝ) MvPolynomial.X)
      (MvPolynomial.homogeneousComponent p.totalDegree p)
  let Q : MvPolynomial (Fin n) ℝ := ∏ p ∈ P₀.filter (· ≠ 0), topDehomog p
  have hQne : Q ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun p hp ↦ ?_
    exact exists_eval_homogeneousComponent_ne_zero (Finset.mem_filter.mp hp).2
  obtain ⟨v, hv⟩ : ∃ v : Fin n → ℝ, MvPolynomial.eval v Q ≠ 0 := by
    by_contra h
    push Not at h
    exact hQne (MvPolynomial.funext fun v ↦ by simp [h v])
  refine ⟨v, fun p hp hpne x ↦ ?_⟩
  have hv_p : MvPolynomial.eval v (topDehomog p) ≠ 0 := by
    have hp_mem : p ∈ P₀.filter (· ≠ 0) := Finset.mem_filter.mpr ⟨hp, hpne⟩
    intro h0
    apply hv
    rw [map_prod]
    exact Finset.prod_eq_zero hp_mem h0
  set d := p.totalDegree
  let f : ℝ[X] := (MvPolynomial.finSuccEquiv ℝ n (shearPoly v p)).map (MvPolynomial.eval x)
  have hf_eq : f = MvPolynomial.aeval (Fin.cons Polynomial.X fun i ↦
      Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X) p :=
    fiber_shearPoly_eq_aeval v x p
  let Φ : MvPolynomial (Fin (n + 1)) ℝ →ₐ[ℝ] ℝ[X] :=
    MvPolynomial.aeval (Fin.cons Polynomial.X fun i ↦
      Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X)
  have hmon_deg (m : Fin (n + 1) →₀ ℕ) (a : ℝ) :
      (Φ (MvPolynomial.monomial m a)).natDegree ≤ m.degree := by
    rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), finsupp_degree_eq_succ m, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    calc (Polynomial.C a * (Polynomial.X ^ m 0 *
            ∏ i : Fin n, (Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X) ^ m i.succ)
            ).natDegree
        ≤ (Polynomial.C a).natDegree +
            (Polynomial.X ^ m 0 * ∏ i : Fin n,
              (Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X) ^ m i.succ).natDegree :=
          natDegree_mul_le
      _ ≤ 0 + ((Polynomial.X ^ m 0).natDegree +
            (∏ i : Fin n, (Polynomial.C (x i) +
              Polynomial.C (v i) * Polynomial.X) ^ m i.succ).natDegree) := by
          simp only [natDegree_C, zero_add]
          exact natDegree_mul_le
      _ ≤ m 0 + ∑ i : Fin n, m i.succ := by
          rw [zero_add]
          exact Nat.add_le_add (natDegree_X_pow_le _)
            (natDegree_prod_le Finset.univ _ _ fun i _ ↦ natDegree_add_C_mul_X_pow_le _ _ _)
  have hmon_coeff (m : Fin (n + 1) →₀ ℕ) (a : ℝ) (hm : m.degree = d) :
      (Φ (MvPolynomial.monomial m a)).coeff d =
        MvPolynomial.eval (Fin.cons 1 v) (MvPolynomial.monomial m a) := by
    rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq,
      MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, one_pow, one_mul, Polynomial.coeff_C_mul]
    congr 1
    have hsum : m 0 + ∑ i : Fin n, m i.succ = d := (finsupp_degree_eq_succ m).symm.trans hm
    rw [← hsum, coeff_X_pow_mul']
    simpa [coeff_add_C_mul_X_pow] using
      coeff_prod_sum_eq Finset.univ
        (fun i : Fin n ↦ (Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X) ^ m i.succ)
        (fun i : Fin n ↦ m i.succ) (fun i _ ↦ natDegree_add_C_mul_X_pow_le _ _ _)
  have hdeg_le : f.natDegree ≤ d := by
    rw [hf_eq]
    conv_lhs => rw [p.as_sum, map_sum]
    refine natDegree_sum_le_of_forall_le _ _ fun m hm ↦ ?_
    exact (hmon_deg m _).trans (MvPolynomial.le_totalDegree hm)
  have hcoeff_d : f.coeff d = MvPolynomial.eval v (topDehomog p) := by
    have heval_top : MvPolynomial.eval v (topDehomog p) =
        MvPolynomial.eval (Fin.cons 1 v) (MvPolynomial.homogeneousComponent d p) := by
      dsimp only [topDehomog]
      have : (MvPolynomial.aeval v).comp
          (MvPolynomial.aeval (Fin.cons (1 : MvPolynomial (Fin n) ℝ) MvPolynomial.X)) =
          MvPolynomial.aeval (Fin.cons (1 : ℝ) v) := by
        refine MvPolynomial.algHom_ext fun k ↦ ?_
        refine Fin.cases ?_ (fun i ↦ ?_) k <;> simp
      exact DFunLike.congr_fun this (MvPolynomial.homogeneousComponent d p)
    rw [heval_top, hf_eq]
    conv_lhs => rw [p.as_sum, map_sum]
    have hsum_coeff :
        (∑ m ∈ p.support, Φ (MvPolynomial.monomial m (p.coeff m))).coeff d =
          ∑ m ∈ p.support, (Φ (MvPolynomial.monomial m (p.coeff m))).coeff d :=
      map_sum (Polynomial.lcoeff ℝ d) _ _
    rw [hsum_coeff]
    have hrhs : MvPolynomial.eval (Fin.cons 1 v) (MvPolynomial.homogeneousComponent d p) =
        ∑ m ∈ p.support, if m.degree = d then
          MvPolynomial.eval (Fin.cons 1 v) (MvPolynomial.monomial m (p.coeff m))
        else 0 := by
      rw [MvPolynomial.homogeneousComponent_apply, map_sum, Finset.sum_filter]
    rw [hrhs]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    split_ifs with hmd
    · exact hmon_coeff m _ hmd
    · refine coeff_eq_zero_of_natDegree_lt ?_
      exact (hmon_deg m _).trans_lt (lt_of_le_of_ne (MvPolynomial.le_totalDegree hm) hmd)
  have hf_ne : f ≠ 0 := by
    intro hf0
    apply hv_p
    rw [← hcoeff_d, hf0, coeff_zero]
  have hf_natDeg : f.natDegree = d :=
    le_antisymm hdeg_le (le_natDegree_of_ne_zero (hcoeff_d ▸ hv_p))
  exact ⟨by rw [Polynomial.degree_eq_natDegree hf_ne, hf_natDeg], hf_ne⟩

/-! ### Open simplex convexity and single-cell containment for CADs -/

/-- A convex combination of two points of `StandardSimplex σ` lies in `StandardSimplex σ`. -/
private def simplexSegment {ι : Type*} {σ : Finset ι} (t₁ t₂ : StandardSimplex σ)
    (s : unitInterval) : StandardSimplex σ :=
  StandardSimplex.lineMap t₁ t₂ s

private theorem simplexSegment_apply {ι : Type*} {σ : Finset ι} (t₁ t₂ : StandardSimplex σ)
    (s : unitInterval) (v : ι) :
    (simplexSegment t₁ t₂ s).val v = (1 - (s : ℝ)) * t₁.val v + (s : ℝ) * t₂.val v := by
  simp [simplexSegment, StandardSimplex.coe_lineMap, AffineMap.lineMap_apply_module]

private theorem continuous_simplexSegment {ι : Type*} {σ : Finset ι} (t₁ t₂ : StandardSimplex σ) :
    Continuous (simplexSegment t₁ t₂) := by
  refine continuous_to_standardSimplex fun v ↦ ?_
  have h : (fun s : unitInterval ↦ (simplexSegment t₁ t₂ s).val v) =
      fun s : unitInterval ↦ (1 - (s : ℝ)) * t₁.val v + (s : ℝ) * t₂.val v := by
    ext s; exact simplexSegment_apply t₁ t₂ s v
  rw [h]
  exact ((continuous_const.sub continuous_subtypeVal).mul continuous_const).add
    (continuous_subtypeVal.mul continuous_const)

private theorem support_simplexSegment_of_open {ι : Type*} {σ : Finset ι}
    {t₁ t₂ : StandardSimplex σ} (h₁ : t₁.val.support = σ) (h₂ : t₂.val.support = σ)
    (s : unitInterval) : (simplexSegment t₁ t₂ s).val.support = σ := by
  refine Finset.Subset.antisymm (StandardSimplex.support_subset _) fun v hv ↦ ?_
  rw [Finsupp.mem_support_iff, simplexSegment_apply]
  have h1pos : 0 < t₁.val v :=
    (StandardSimplex.nonneg t₁ v).lt_of_ne' (Finsupp.mem_support_iff.mp (by rw [h₁]; exact hv))
  have h2pos : 0 < t₂.val v :=
    (StandardSimplex.nonneg t₂ v).lt_of_ne' (Finsupp.mem_support_iff.mp (by rw [h₂]; exact hv))
  have hpos : 0 < (1 - (s : ℝ)) * t₁.val v + (s : ℝ) * t₂.val v := by
    by_cases hs0 : (s : ℝ) = 0
    · rw [hs0, sub_zero, one_mul, zero_mul, add_zero]; exact h1pos
    · have hspos : 0 < (s : ℝ) := s.property.1.lt_of_ne' hs0
      have h1nn : 0 ≤ (1 - (s : ℝ)) * t₁.val v := mul_nonneg (sub_nonneg.mpr s.property.2) h1pos.le
      have h2p : 0 < (s : ℝ) * t₂.val v := mul_pos hspos h2pos
      linarith
  exact hpos.ne'

/-- The open face `{t : StandardSimplex σ | t.1.support = τ}` of a nonempty face `τ ⊆ σ` is
connected. -/
theorem isConnected_openFace_standardSimplex {ι : Type*} {σ τ : Finset ι}
    (hτne : τ.Nonempty) (hτσ : τ ⊆ σ) :
    IsConnected {t : StandardSimplex σ | t.val.support = τ} := by
  classical
  let incl : StandardSimplex τ → StandardSimplex σ := fun u ↦
    mkStandardSimplex u.val (StandardSimplex.nonneg u) (StandardSimplex.sum_eq_one u)
      ((StandardSimplex.support_subset u).trans hτσ)
  have hincl_cont : Continuous incl :=
    continuous_to_standardSimplex fun v ↦ continuous_standardSimplex_coord τ v
  have himg : {t : StandardSimplex σ | t.val.support = τ} =
      incl '' {u : StandardSimplex τ | u.val.support = τ} := by
    ext t
    constructor
    · intro ht
      refine ⟨mkStandardSimplex t.val (StandardSimplex.nonneg t) (StandardSimplex.sum_eq_one t)
        (by rw [ht]), ?_, Subtype.ext rfl⟩
      exact ht
    · rintro ⟨u, hu, rfl⟩
      exact hu
  rw [himg]
  refine IsConnected.image ?_ incl hincl_cont.continuousOn
  refine isConnected_iff_connectedSpace.mpr ?_
  have hne : Nonempty {u : StandardSimplex τ // u.val.support = τ} :=
    ⟨⟨simplexBarycenter hτne, support_simplexBarycenter hτne⟩⟩
  have hpath : PathConnectedSpace {u : StandardSimplex τ // u.val.support = τ} :=
    ⟨hne, fun u₁ u₂ ↦ ⟨{
      toFun := fun s ↦ ⟨simplexSegment u₁.val u₂.val s,
        support_simplexSegment_of_open u₁.property u₂.property s⟩
      continuous_toFun := (continuous_simplexSegment u₁.val u₂.val).subtype_mk _
      source' := Subtype.ext (StandardSimplex.lineMap_zero _ _)
      target' := Subtype.ext (StandardSimplex.lineMap_one _ _) }⟩⟩
  exact hpath.connectedSpace

/-- **Single-cell containment for triangulated CAD closures.** If a triangulation
`ψ : Realization K ≃ₜ S` satisfies `(ψ x : Fin n → ℝ) ∈ closure C ↔ x.1.support ∈ Q C hC` for a
precomplex `Q C hC` on every cell `C` of a CAD `𝒟` of `ℝⁿ`, then every open simplex
`{x : Realization K | x.1.support = σ}` (`σ ∈ K`) maps into a unique CAD cell `C ∈ 𝒟`. -/
theorem exists_unique_cad_cell_of_closure_subcomplex {ι : Type*} {n : ℕ}
    {𝒟 : Set (Set (Fin n → ℝ))} (h𝒟 : IsCAD n 𝒟)
    {K : AbstractSimplicialComplex ι} {S : Set (Fin n → ℝ)} (ψ : Realization K ≃ₜ S)
    (Q : ∀ C ∈ 𝒟, PreAbstractSimplicialComplex ι)
    (hQ : ∀ C (hC : C ∈ 𝒟) (x : Realization K),
      (ψ x : Fin n → ℝ) ∈ closure C ↔ x.val.support ∈ Q C hC)
    {σ : Finset ι} (hσ : σ ∈ K) :
    ∃! C, C ∈ 𝒟 ∧ ∀ x : Realization K, x.val.support = σ → (ψ x : Fin n → ℝ) ∈ C := by
  classical
  have hσne : σ.Nonempty := (K.isRelLowerSet_faces hσ).1
  let O : Set (StandardSimplex σ) := {t : StandardSimplex σ | t.val.support = σ}
  have hOconn : IsConnected O := isConnected_openFace_standardSimplex hσne Subset.rfl
  let f : O → Fin n → ℝ := fun t ↦ (ψ (faceInclusion K ⟨σ, hσ⟩ t.val) : Fin n → ℝ)
  have hf_cont : Continuous f :=
    continuous_subtypeVal.comp (ψ.continuous.comp
      ((continuous_faceInclusion K ⟨σ, hσ⟩).comp continuous_subtypeVal))
  have hf_open_preimage (C : Set (Fin n → ℝ)) (hC : C ∈ 𝒟) : IsOpen (f ⁻¹' C) := by
    by_cases hne : (f ⁻¹' C).Nonempty
    · obtain ⟨t₀, ht₀C⟩ := hne
      have hσQ : σ ∈ Q C hC := by
        have hmem : (ψ (faceInclusion K ⟨σ, hσ⟩ t₀.val) : Fin n → ℝ) ∈ closure C :=
          subset_closure ht₀C
        have hsupp : (faceInclusion K ⟨σ, hσ⟩ t₀.val).val.support = σ := by
          rw [faceInclusion_val]; exact t₀.property
        rw [hQ C hC, hsupp] at hmem
        exact hmem
      have hsub_cl : ∀ t : O, f t ∈ closure C := fun t ↦ by
        rw [hQ C hC]
        have hsupp : (faceInclusion K ⟨σ, hσ⟩ t.val).val.support = σ := by
          rw [faceInclusion_val]; exact t.property
        rw [hsupp]; exact hσQ
      have hlc : IsLocallyClosed C := h𝒟.isLocallyClosed hC
      obtain ⟨U, F, hU, hF, rfl⟩ := hlc
      have hpre : f ⁻¹' (U ∩ F) = f ⁻¹' U := by
        ext t
        refine ⟨fun ht ↦ ht.1, fun ht ↦ ⟨ht, ?_⟩⟩
        have hclF : closure (U ∩ F) ⊆ F := closure_minimal inter_subset_right hF
        exact hclF (hsub_cl t)
      rw [hpre]
      exact hU.preimage hf_cont
    · rw [not_nonempty_iff_eq_empty.mp hne]
      exact isOpen_empty
  let b₀ : O := ⟨simplexBarycenter hσne, support_simplexBarycenter hσne⟩
  obtain ⟨C₀, ⟨hC₀, hb₀C₀⟩, hC₀uniq⟩ := h𝒟.isPartition.2 (f b₀)
  have hpre_univ : f ⁻¹' C₀ = univ := by
    have hconnSpace : ConnectedSpace O := isConnected_iff_connectedSpace.mp hOconn
    have hA_open : IsOpen (f ⁻¹' C₀) := hf_open_preimage C₀ hC₀
    have hB_open : IsOpen (⋃ C ∈ 𝒟 \ {C₀}, f ⁻¹' C) :=
      isOpen_biUnion fun C hC ↦ hf_open_preimage C hC.1
    have hdisj : Disjoint (f ⁻¹' C₀) (⋃ C ∈ 𝒟 \ {C₀}, f ⁻¹' C) := by
      refine disjoint_left.mpr fun t htA htB ↦ ?_
      obtain ⟨C, hC, htC⟩ := mem_iUnion₂.mp htB
      have hdisjC : Disjoint C₀ C := h𝒟.isPartition.pairwiseDisjoint hC₀ hC.1 (Ne.symm hC.2)
      exact disjoint_left.mp hdisjC htA htC
    have hcov : (f ⁻¹' C₀) ∪ (⋃ C ∈ 𝒟 \ {C₀}, f ⁻¹' C) = univ := by
      ext t
      simp only [mem_union, mem_preimage, mem_iUnion, mem_sdiff, mem_singleton_iff, mem_univ,
        iff_true]
      obtain ⟨C, ⟨hC, htC⟩, _⟩ := h𝒟.isPartition.2 (f t)
      by_cases hEq : C = C₀
      · left; exact hEq ▸ htC
      · right; exact ⟨C, ⟨hC, hEq⟩, htC⟩
    have hA_closed : IsClosed (f ⁻¹' C₀) := by
      have hcompl : (f ⁻¹' C₀)ᶜ = ⋃ C ∈ 𝒟 \ {C₀}, f ⁻¹' C := by
        ext t
        constructor
        · intro ht
          have := hcov ▸ mem_univ t
          exact this.resolve_left ht
        · intro ht htA
          exact disjoint_left.mp hdisj htA ht
      rw [← isOpen_compl_iff, hcompl]
      exact hB_open
    exact IsClopen.eq_univ ⟨hA_closed, hA_open⟩ ⟨b₀, hb₀C₀⟩
  refine ⟨C₀, ⟨hC₀, fun x hx ↦ ?_⟩, fun C ⟨hC, hxC⟩ ↦ ?_⟩
  · let t : O := ⟨mkStandardSimplex x.val (Realization.nonneg K x) (Realization.sum_eq_one K x)
      (by rw [hx]), hx⟩
    have hfx : f t = (ψ x : Fin n → ℝ) := by
      dsimp only [f]
      congr 2; apply Subtype.ext; rw [faceInclusion_val]; rfl
    rw [← hfx]
    have ht_mem : t ∈ f ⁻¹' C₀ := by rw [hpre_univ]; exact mem_univ t
    exact ht_mem
  · have hmem : f b₀ ∈ C := hxC (faceInclusion K ⟨σ, hσ⟩ b₀.val) (by
      rw [faceInclusion_val]; exact b₀.property)
    exact hC₀uniq C ⟨hC, hmem⟩

/-! ### Continuous extension of real root functions to a closed standard simplex -/

/-- Coordinates on `StandardSimplex σ` embed `StandardSimplex σ` into `σ → ℝ`, giving a basis of
open convex box neighborhoods around every point `t₀ : StandardSimplex σ`. -/
private theorem exists_box_nhds_standardSimplex {ι : Type*} {σ : Finset ι}
    {t₀ : StandardSimplex σ} {U : Set (StandardSimplex σ)} (hU : U ∈ 𝓝 t₀) :
    ∃ δ > 0, {t : StandardSimplex σ | ∀ v ∈ σ, |t.val v - t₀.val v| < δ} ⊆ U := by
  let coord : StandardSimplex σ → (σ → ℝ) := fun t v ↦ t.val v.val
  have hcont : Continuous coord :=
    continuous_pi fun v ↦ continuous_standardSimplex_coord σ v.val
  have hinj : Function.Injective coord := fun t₁ t₂ h ↦ by
    apply Subtype.ext; ext v
    by_cases hv : v ∈ σ
    · exact congrFun h ⟨v, hv⟩
    · have h1 : t₁.val v = 0 := Finsupp.notMem_support_iff.mp fun h' ↦
        hv (StandardSimplex.support_subset t₁ h')
      have h2 : t₂.val v = 0 := Finsupp.notMem_support_iff.mp fun h' ↦
        hv (StandardSimplex.support_subset t₂ h')
      rw [h1, h2]
  have hemb : IsClosedEmbedding coord := hcont.isClosedEmbedding hinj
  rw [hemb.isInducing.nhds_eq_comap] at hU
  obtain ⟨V, hV, hVU⟩ := hU
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨δ, hδ, fun t ht ↦ hVU (hball ?_)⟩
  rw [Metric.mem_ball, dist_pi_lt_iff hδ]
  intro v
  rw [Real.dist_eq]
  exact ht v.val v.property

/-- **Continuous extension of real root functions across the boundary of a standard simplex.**
For a nonempty finite set `σ`, let `Q : StandardSimplex σ → ℝ[X]` be a family of real polynomials
of constant degree `d` with continuous coefficients `coeff j` (`j ≤ d`), and let `f` be a
continuous real root function defined on the open interior
`{t : StandardSimplex σ // t.1.support = σ}`. Then `f` extends to a continuous root function on
all of `StandardSimplex σ`. -/
theorem exists_continuous_extension_root_standardSimplex {ι : Type*} {σ : Finset ι}
    (hσ : σ.Nonempty) (Q : StandardSimplex σ → ℝ[X]) (d : ℕ)
    (hdeg : ∀ t, (Q t).degree = (d : WithBot ℕ))
    (hcoeff : ∀ j ≤ d, Continuous fun t ↦ (Q t).coeff j)
    (f : {t : StandardSimplex σ // t.val.support = σ} → ℝ)
    (hf_cont : Continuous f) (hf_root : ∀ t, (Q t.val).IsRoot (f t)) :
    ∃ g : StandardSimplex σ → ℝ,
      Continuous g ∧
      (∀ t (ht : t.val.support = σ), g t = f ⟨t, ht⟩) ∧
      ∀ t, (Q t).IsRoot (g t) := by
  classical
  let O : Set (StandardSimplex σ) := {t : StandardSimplex σ | t.val.support = σ}
  let b : StandardSimplex σ := simplexBarycenter hσ
  have hbO : b ∈ O := support_simplexBarycenter hσ
  -- Every box neighborhood around `t₀` intersects `O` in a nonempty connected set.
  have hbox_conn (t₀ : StandardSimplex σ) {δ : ℝ} (hδ : 0 < δ) :
      IsConnected ({t : StandardSimplex σ | ∀ v ∈ σ, |t.val v - t₀.val v| < δ} ∩ O) := by
    let W := {t : StandardSimplex σ | ∀ v ∈ σ, |t.val v - t₀.val v| < δ} ∩ O
    have hWne : W.Nonempty := by
      let lamVal : ℝ := min (δ / 2) (1 / 2)
      have hlam0 : 0 < lamVal := lt_min (half_pos hδ) (by norm_num)
      have hlam1 : lamVal < 1 := (min_le_right _ _).trans_lt (by norm_num)
      let lam : unitInterval := ⟨lamVal, hlam0.le, hlam1.le⟩
      refine ⟨simplexSegment t₀ b lam, fun v hv ↦ ?_, ?_⟩
      · rw [simplexSegment_apply]
        have hdiff : (1 - lamVal) * t₀.val v + lamVal * b.val v - t₀.val v =
            lamVal * (b.val v - t₀.val v) := by ring
        rw [show (lam : ℝ) = lamVal from rfl, hdiff, abs_mul, abs_of_pos hlam0]
        have hle1 : |b.val v - t₀.val v| ≤ 1 := by
          have hb0 := StandardSimplex.nonneg b v
          have hb1 := standardSimplex_le_one b v
          have ht0 := StandardSimplex.nonneg t₀ v
          have ht1 := standardSimplex_le_one t₀ v
          rw [abs_le]; constructor <;> linarith
        calc lamVal * |b.val v - t₀.val v| ≤ lamVal * 1 := mul_le_mul_of_nonneg_left hle1 hlam0.le
          _ = lamVal := mul_one _
          _ ≤ δ / 2 := min_le_left _ _
          _ < δ := half_lt_self hδ
      · refine Finset.Subset.antisymm (StandardSimplex.support_subset _) fun v hv ↦ ?_
        rw [Finsupp.mem_support_iff, simplexSegment_apply]
        have hbpos : 0 < b.val v := (StandardSimplex.nonneg b v).lt_of_ne'
          (Finsupp.mem_support_iff.mp (by rw [show b.val.support = σ from hbO]; exact hv))
        have h1nn : 0 ≤ (1 - (lam : ℝ)) * t₀.val v :=
          mul_nonneg (sub_nonneg.mpr lam.property.2) (StandardSimplex.nonneg t₀ v)
        have h2p : 0 < (lam : ℝ) * b.val v := mul_pos hlam0 hbpos
        linarith
    refine isConnected_iff_connectedSpace.mpr ?_
    have hpath : PathConnectedSpace W := by
      refine ⟨hWne.to_subtype, fun u₁ u₂ ↦ ⟨{
        toFun := fun s ↦ ⟨simplexSegment u₁.val u₂.val s,
          ⟨fun v hv ↦ ?_, support_simplexSegment_of_open u₁.property.2 u₂.property.2 s⟩⟩
        continuous_toFun := (continuous_simplexSegment u₁.val u₂.val).subtype_mk _
        source' := Subtype.ext (StandardSimplex.lineMap_zero _ _)
        target' := Subtype.ext (StandardSimplex.lineMap_one _ _) }⟩⟩
      rw [simplexSegment_apply]
      have h1 : |u₁.val.val v - t₀.val v| < δ := u₁.property.1 v hv
      have h2 : |u₂.val.val v - t₀.val v| < δ := u₂.property.1 v hv
      have h1s : 0 ≤ 1 - (s : ℝ) := sub_nonneg.mpr s.property.2
      have hrew : (1 - (s : ℝ)) * u₁.val.val v + (s : ℝ) * u₂.val.val v - t₀.val v =
          (1 - (s : ℝ)) * (u₁.val.val v - t₀.val v) + (s : ℝ) * (u₂.val.val v - t₀.val v) := by ring
      rw [hrew]
      calc |(1 - (s : ℝ)) * (u₁.val.val v - t₀.val v) + (s : ℝ) * (u₂.val.val v - t₀.val v)|
          ≤ |(1 - (s : ℝ)) * (u₁.val.val v - t₀.val v)| + |(s : ℝ) * (u₂.val.val v - t₀.val v)| :=
            abs_add_le _ _
        _ = (1 - (s : ℝ)) * |u₁.val.val v - t₀.val v| + (s : ℝ) * |u₂.val.val v - t₀.val v| := by
            rw [abs_mul, abs_mul, abs_of_nonneg h1s, abs_of_nonneg s.property.1]
        _ < (1 - (s : ℝ)) * δ + (s : ℝ) * δ := by
            by_cases hs0 : (s : ℝ) = 0
            · rw [hs0, sub_zero, one_mul, zero_mul, add_zero, one_mul, zero_mul, add_zero]
              exact h1
            · have hspos : 0 < (s : ℝ) := s.property.1.lt_of_ne' hs0
              exact add_lt_add_of_le_of_lt
                (mul_le_mul_of_nonneg_left h1.le h1s) (mul_lt_mul_of_pos_left h2 hspos)
        _ = δ := by ring
    exact hpath.connectedSpace
  -- Complexified polynomial family `Q_ℂ t := (Q t).map (algebraMap ℝ ℂ)`.
  let Qℂ : StandardSimplex σ → ℂ[X] := fun t ↦ (Q t).map (algebraMap ℝ ℂ)
  have hQℂ_deg (t : StandardSimplex σ) : (Qℂ t).degree = (d : WithBot ℕ) := by
    rw [Polynomial.degree_map_eq_of_injective Complex.ofReal_injective, hdeg t]
  have hQℂ_coeff (j : ℕ) (hj : j ≤ d) : Continuous fun t ↦ (Qℂ t).coeff j := by
    have heq : (fun t ↦ (Qℂ t).coeff j) = fun t ↦ ((Q t).coeff j : ℂ) := by
      ext t; simp [Qℂ]
    rw [heq]
    exact Complex.continuous_ofReal.comp (hcoeff j hj)
  -- At every point `t₀ : StandardSimplex σ`, `f` converges along `O` to a real root of `Q t₀`.
  have hlim (t₀ : StandardSimplex σ) :
      ∃ r₀ : ℝ, (Q t₀).IsRoot r₀ ∧
        ∀ ε > 0, ∃ δ > 0, ∀ t : StandardSimplex σ, (ht : t.val.support = σ) →
          (∀ v ∈ σ, |t.val v - t₀.val v| < δ) → |f ⟨t, ht⟩ - r₀| < ε := by
    let R₀ : Finset ℂ := (Qℂ t₀).roots.toFinset
    -- Choose `ε₀ > 0` less than `1/3` of the minimum separation between distinct roots in `R₀`.
    let pairs : Finset (ℂ × ℂ) := (R₀ ×ˢ R₀).filter fun p ↦ p.1 ≠ p.2
    let ε₀ : ℝ :=
      if h : pairs.Nonempty then
        ((pairs.image fun p ↦ ‖p.1 - p.2‖).min' (h.image _)) / 3
      else 1
    have hε₀_pos : 0 < ε₀ := by
      dsimp only [ε₀]
      split_ifs with hp
      · refine div_pos ?_ (by norm_num)
        refine (Finset.lt_min'_iff _ _).mpr fun y hy ↦ ?_
        obtain ⟨p, hp', rfl⟩ := Finset.mem_image.mp hy
        exact norm_sub_pos_iff.mpr (Finset.mem_filter.mp hp').2
      · exact zero_lt_one
    have hε₀_sep {z w : ℂ} (hz : z ∈ R₀) (hw : w ∈ R₀) (hne : z ≠ w) : 3 * ε₀ ≤ ‖z - w‖ := by
      have hmem : (z, w) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hz, hw⟩, hne⟩
      have hp : pairs.Nonempty := ⟨(z, w), hmem⟩
      dsimp only [ε₀]
      simp only [hp, ↓reduceDIte]
      have hle := Finset.min'_le (pairs.image fun p ↦ ‖p.1 - p.2‖) ‖z - w‖
        (Finset.mem_image_of_mem _ hmem)
      linarith
    -- Helper: for any `ε > 0`, there is `δ > 0` such that on the `δ`-box around `t₀`,
    -- every `f t` (`t ∈ O`) is within `< ε` of some complex root `z ∈ R₀`.
    have hnear (ε : ℝ) (hε : 0 < ε) :
        ∃ δ > 0, ∀ t : StandardSimplex σ, (ht : t.val.support = σ) →
          (∀ v ∈ σ, |t.val v - t₀.val v| < δ) → ∃ z ∈ R₀, ‖(f ⟨t, ht⟩ : ℂ) - z‖ < ε := by
      have hev := Polynomial.eventually_exists_C_mul_prod_X_sub_C_norm_sub_lt
        (B := StandardSimplex σ) (F := Qℂ) (x₀ := t₀) (d := d)
        (fun j hj ↦ (hQℂ_coeff j hj).continuousAt)
        (Filter.Eventually.of_forall hQℂ_deg) hε
      obtain ⟨δ, hδ, hbox⟩ := exists_box_nhds_standardSimplex hev
      refine ⟨δ, hδ, fun t ht hdist ↦ ?_⟩
      obtain ⟨a, b', hfa, hgb, hab⟩ := hbox hdist
      have hrootC : (Qℂ t).IsRoot (f ⟨t, ht⟩ : ℂ) := by
        rw [Polynomial.IsRoot, Polynomial.eval_map,
          show ((f ⟨t, ht⟩ : ℝ) : ℂ) = algebraMap ℝ ℂ (f ⟨t, ht⟩) from rfl,
          Polynomial.eval₂_at_apply]
        have hr : (Q t).eval (f ⟨t, ht⟩) = 0 := hf_root ⟨t, ht⟩
        simp [hr]
      have hne_lc : (Qℂ t).leadingCoeff ≠ 0 := by
        intro h0
        have hQt0 : Qℂ t = 0 := Polynomial.leadingCoeff_eq_zero.mp h0
        have hdeg0 := hQℂ_deg t
        rw [hQt0, Polynomial.degree_zero] at hdeg0
        exact WithBot.bot_ne_coe hdeg0
      have hprod0 : (∏ i : Fin d, ((f ⟨t, ht⟩ : ℂ) - b' i)) = 0 := by
        have heval := congrArg (Polynomial.eval (f ⟨t, ht⟩ : ℂ)) hgb
        rw [hrootC.eq_zero, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod] at heval
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at heval
        exact (mul_eq_zero.mp heval.symm).resolve_left hne_lc
      obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp hprod0
      have hfeq : (f ⟨t, ht⟩ : ℂ) = b' i := sub_eq_zero.mp hi
      have hai_root : (Qℂ t₀).IsRoot (a i) := by
        rw [Polynomial.IsRoot, hfa, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _), mul_zero]
      have hQ0ne : Qℂ t₀ ≠ 0 := by
        intro h0
        have := hQℂ_deg t₀
        rw [h0, Polynomial.degree_zero] at this
        exact WithBot.bot_ne_coe this
      have hai_mem : a i ∈ R₀ := by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ0ne]
        exact hai_root
      refine ⟨a i, hai_mem, ?_⟩
      rw [hfeq, norm_sub_rev]
      exact hab i
    -- Apply `hnear ε₀` and use connectedness of `W₀` to pick a unique root `z₀ ∈ R₀`.
    obtain ⟨δ₀, hδ₀, hnear₀⟩ := hnear ε₀ hε₀_pos
    let W₀ : Set (StandardSimplex σ) := {t | ∀ v ∈ σ, |t.val v - t₀.val v| < δ₀} ∩ O
    have hW₀conn : IsConnected W₀ := hbox_conn t₀ hδ₀
    obtain ⟨t₁, ht₁W₀⟩ := hW₀conn.nonempty
    obtain ⟨z₀, hz₀R₀, hz₀t₁⟩ := hnear₀ t₁ ht₁W₀.2 ht₁W₀.1
    have hball_all : ∀ t : StandardSimplex σ, (ht : t.val.support = σ) →
        (∀ v ∈ σ, |t.val v - t₀.val v| < δ₀) → ‖(f ⟨t, ht⟩ : ℂ) - z₀‖ < ε₀ := by
      let gW : W₀ → ℂ := fun u ↦ (f ⟨u.val, u.property.2⟩ : ℂ)
      have hgW_cont : Continuous gW :=
        Complex.continuous_ofReal.comp (hf_cont.comp (continuous_subtypeVal.subtype_mk _))
      have hA_open : IsOpen (gW ⁻¹' Metric.ball z₀ ε₀) :=
        Metric.isOpen_ball.preimage hgW_cont
      have hB_open : IsOpen (⋃ z ∈ R₀.erase z₀, gW ⁻¹' Metric.ball z ε₀) :=
        isOpen_biUnion fun z _ ↦ Metric.isOpen_ball.preimage hgW_cont
      have hdisj : Disjoint (gW ⁻¹' Metric.ball z₀ ε₀)
          (⋃ z ∈ R₀.erase z₀, gW ⁻¹' Metric.ball z ε₀) := by
        refine disjoint_left.mpr fun u huA huB ↦ ?_
        obtain ⟨z, hz, huB'⟩ := mem_iUnion₂.mp huB
        have hz_ne : z ≠ z₀ := (Finset.mem_erase.mp hz).1
        have hz_mem : z ∈ R₀ := (Finset.mem_erase.mp hz).2
        have hsep := hε₀_sep hz_mem hz₀R₀ hz_ne
        have h1 : ‖gW u - z₀‖ < ε₀ := by simpa [dist_eq_norm] using Metric.mem_ball.mp huA
        have h2 : ‖gW u - z‖ < ε₀ := by simpa [dist_eq_norm] using Metric.mem_ball.mp huB'
        have htri : ‖z - z₀‖ ≤ ‖gW u - z‖ + ‖gW u - z₀‖ := by
          calc ‖z - z₀‖ = ‖(gW u - z₀) - (gW u - z)‖ := by congr 1; ring
            _ ≤ ‖gW u - z₀‖ + ‖gW u - z‖ := norm_sub_le _ _
            _ = ‖gW u - z‖ + ‖gW u - z₀‖ := add_comm _ _
        linarith
      have hcov : (gW ⁻¹' Metric.ball z₀ ε₀) ∪
          (⋃ z ∈ R₀.erase z₀, gW ⁻¹' Metric.ball z ε₀) = univ := by
        ext u
        simp only [mem_union, mem_preimage, Metric.mem_ball, mem_iUnion, mem_univ, iff_true]
        obtain ⟨z, hzR, hzu⟩ := hnear₀ u.val u.property.2 u.property.1
        by_cases hEq : z = z₀
        · left; simpa [gW, hEq, dist_eq_norm] using hzu
        · right; exact ⟨z, Finset.mem_erase.mpr ⟨hEq, hzR⟩, by simpa [gW, dist_eq_norm] using hzu⟩
      have hconnSpace : ConnectedSpace W₀ := isConnected_iff_connectedSpace.mp hW₀conn
      have hA_closed : IsClosed (gW ⁻¹' Metric.ball z₀ ε₀) := by
        have hcompl : (gW ⁻¹' Metric.ball z₀ ε₀)ᶜ =
            ⋃ z ∈ R₀.erase z₀, gW ⁻¹' Metric.ball z ε₀ := by
          ext u
          constructor
          · intro hu; exact (hcov ▸ mem_univ u).resolve_left hu
          · intro hu huA; exact disjoint_left.mp hdisj huA hu
        rw [← isOpen_compl_iff, hcompl]
        exact hB_open
      have huniv : gW ⁻¹' Metric.ball z₀ ε₀ = univ :=
        IsClopen.eq_univ ⟨hA_closed, hA_open⟩ ⟨⟨t₁, ht₁W₀⟩, by simpa [gW, dist_eq_norm] using hz₀t₁⟩
      intro t ht hdist
      have hmem : (⟨t, hdist, ht⟩ : W₀) ∈ gW ⁻¹' Metric.ball z₀ ε₀ := huniv ▸ mem_univ _
      simpa [gW, dist_eq_norm] using hmem
    -- For every `ε > 0`, on a small box around `t₀`, `‖(f t : ℂ) - z₀‖ < ε`.
    have hcloseC (ε : ℝ) (hε : 0 < ε) :
        ∃ δ > 0, ∀ t : StandardSimplex σ, (ht : t.val.support = σ) →
          (∀ v ∈ σ, |t.val v - t₀.val v| < δ) → ‖(f ⟨t, ht⟩ : ℂ) - z₀‖ < ε := by
      let ε' := min ε ε₀
      have hε'pos : 0 < ε' := lt_min hε hε₀_pos
      obtain ⟨δ', hδ', hnear'⟩ := hnear ε' hε'pos
      refine ⟨min δ' δ₀, lt_min hδ' hδ₀, fun t ht hdist ↦ ?_⟩
      have h1 : ‖(f ⟨t, ht⟩ : ℂ) - z₀‖ < ε₀ :=
        hball_all t ht fun v hv ↦ (hdist v hv).trans_le (min_le_right _ _)
      obtain ⟨z, hzR, hz⟩ := hnear' t ht fun v hv ↦ (hdist v hv).trans_le (min_le_left _ _)
      have hz_eq : z = z₀ := by
        by_contra hne
        have hsep := hε₀_sep hzR hz₀R₀ hne
        have htri : ‖z - z₀‖ ≤ ‖(f ⟨t, ht⟩ : ℂ) - z‖ + ‖(f ⟨t, ht⟩ : ℂ) - z₀‖ := by
          calc ‖z - z₀‖ = ‖((f ⟨t, ht⟩ : ℂ) - z₀) - ((f ⟨t, ht⟩ : ℂ) - z)‖ := by congr 1; ring
            _ ≤ ‖(f ⟨t, ht⟩ : ℂ) - z₀‖ + ‖(f ⟨t, ht⟩ : ℂ) - z‖ := norm_sub_le _ _
            _ = ‖(f ⟨t, ht⟩ : ℂ) - z‖ + ‖(f ⟨t, ht⟩ : ℂ) - z₀‖ := add_comm _ _
        have hε'le : ε' ≤ ε₀ := min_le_right _ _
        linarith
      rw [← hz_eq]
      exact hz.trans_le (min_le_left _ _)
    -- Deduce `z₀.im = 0`, so `z₀.re` is a real root of `Q t₀` and the limit of `f`.
    have him0 : z₀.im = 0 := by
      by_contra hne
      have hpos : 0 < |z₀.im| := abs_pos.mpr hne
      obtain ⟨δ, hδ, hcl⟩ := hcloseC |z₀.im| hpos
      obtain ⟨t, htbox, htO⟩ := (hbox_conn t₀ hδ).nonempty
      have hlt := hcl t htO htbox
      have hle : |z₀.im| ≤ ‖(f ⟨t, htO⟩ : ℂ) - z₀‖ := by
        have : |((f ⟨t, htO⟩ : ℂ) - z₀).im| ≤ ‖(f ⟨t, htO⟩ : ℂ) - z₀‖ := Complex.abs_im_le_norm _
        simpa using this
      linarith
    have hz₀_real : (z₀.re : ℂ) = z₀ := Complex.ext rfl (by simp [him0])
    have hQ0ne : Qℂ t₀ ≠ 0 := by
      intro h0
      have := hQℂ_deg t₀
      rw [h0, Polynomial.degree_zero] at this
      exact WithBot.bot_ne_coe this
    have hz₀_rootC : (Qℂ t₀).IsRoot (z₀.re : ℂ) := by
      rw [hz₀_real]
      exact (Polynomial.mem_roots hQ0ne).mp (Multiset.mem_toFinset.mp hz₀R₀)
    have hr₀_root : (Q t₀).IsRoot z₀.re := by
      rw [Polynomial.IsRoot] at hz₀_rootC ⊢
      rw [Polynomial.eval_map, show (z₀.re : ℂ) = algebraMap ℝ ℂ z₀.re from rfl,
        Polynomial.eval₂_at_apply] at hz₀_rootC
      exact Complex.ofReal_injective (by simpa using hz₀_rootC)
    refine ⟨z₀.re, hr₀_root, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, hcl⟩ := hcloseC ε hε
    refine ⟨δ, hδ, fun t ht hdist ↦ ?_⟩
    have hlt := hcl t ht hdist
    have hle : |f ⟨t, ht⟩ - z₀.re| ≤ ‖(f ⟨t, ht⟩ : ℂ) - z₀‖ := by
      have : |((f ⟨t, ht⟩ : ℂ) - z₀).re| ≤ ‖(f ⟨t, ht⟩ : ℂ) - z₀‖ := Complex.abs_re_le_norm _
      simpa using this
    exact hle.trans_lt hlt
  choose g hg_root hg_lim using hlim
  refine ⟨g, ?_, ?_, hg_root⟩
  · -- Continuity of `g` at every `t₀ : StandardSimplex σ`.
    refine continuous_iff_continuousAt.mpr fun t₀ ↦ ?_
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hcl⟩ := hg_lim t₀ (ε / 2) (half_pos hε)
    have hbox_open : IsOpen {t : StandardSimplex σ | ∀ v ∈ σ, |t.val v - t₀.val v| < δ} := by
      have heq : {t : StandardSimplex σ | ∀ v ∈ σ, |t.val v - t₀.val v| < δ} =
          ⋂ v ∈ σ, {t : StandardSimplex σ | |t.val v - t₀.val v| < δ} := by
        ext t; simp
      rw [heq]
      exact isOpen_biInter_finset fun v _ ↦
        isOpen_lt ((continuous_standardSimplex_coord σ v).sub continuous_const).abs continuous_const
    have ht₀_box : t₀ ∈ {t : StandardSimplex σ | ∀ v ∈ σ, |t.val v - t₀.val v| < δ} := fun v _ ↦ by
      simpa using hδ
    filter_upwards [hbox_open.mem_nhds ht₀_box] with t₁ ht₁
    rw [Real.dist_eq]
    obtain ⟨δ₁, hδ₁, hcl₁⟩ := hg_lim t₁ (ε / 2) (half_pos hε)
    let gap : ℝ := (σ.image fun v ↦ δ - |t₁.val v - t₀.val v|).min' (hσ.image _)
    have hgap_pos : 0 < gap := by
      refine (Finset.lt_min'_iff _ _).mpr fun y hy ↦ ?_
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      exact sub_pos.mpr (ht₁ v hv)
    let δ' : ℝ := min δ₁ gap
    have hδ'_pos : 0 < δ' := lt_min hδ₁ hgap_pos
    obtain ⟨t, ht_box, htO⟩ := (hbox_conn t₁ hδ'_pos).nonempty
    have ht_box₁ : ∀ v ∈ σ, |t.val v - t₁.val v| < δ₁ := fun v hv ↦
      (ht_box v hv).trans_le (min_le_left _ _)
    have ht_box₀ : ∀ v ∈ σ, |t.val v - t₀.val v| < δ := fun v hv ↦ by
      have h1 : |t.val v - t₁.val v| < gap := (ht_box v hv).trans_le (min_le_right _ _)
      have h2 : gap ≤ δ - |t₁.val v - t₀.val v| :=
        Finset.min'_le _ _ (Finset.mem_image_of_mem _ hv)
      have htri : |t.val v - t₀.val v| ≤ |t.val v - t₁.val v| + |t₁.val v - t₀.val v| := by
        have := abs_add_le (t.val v - t₁.val v) (t₁.val v - t₀.val v)
        simpa [sub_add_sub_cancel] using this
      linarith
    have hlt₁ : |f ⟨t, htO⟩ - g t₁| < ε / 2 := hcl₁ t htO ht_box₁
    have hlt₀ : |f ⟨t, htO⟩ - g t₀| < ε / 2 := hcl t htO ht_box₀
    have htri : |g t₁ - g t₀| ≤ |f ⟨t, htO⟩ - g t₁| + |f ⟨t, htO⟩ - g t₀| := by
      have hrew : g t₁ - g t₀ = (f ⟨t, htO⟩ - g t₀) - (f ⟨t, htO⟩ - g t₁) := by ring
      rw [hrew]
      calc |(f ⟨t, htO⟩ - g t₀) - (f ⟨t, htO⟩ - g t₁)|
          ≤ |f ⟨t, htO⟩ - g t₀| + |f ⟨t, htO⟩ - g t₁| := abs_sub _ _
        _ = |f ⟨t, htO⟩ - g t₁| + |f ⟨t, htO⟩ - g t₀| := add_comm _ _
    linarith
  · intro t₀ ht₀
    by_contra hne
    have hpos : 0 < |g t₀ - f ⟨t₀, ht₀⟩| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨δ, hδ, hcl⟩ := hg_lim t₀ (|g t₀ - f ⟨t₀, ht₀⟩| / 2) (half_pos hpos)
    have hself : ∀ v ∈ σ, |t₀.val v - t₀.val v| < δ := fun v _ ↦ by simpa using hδ
    have hlt := hcl t₀ ht₀ hself
    rw [abs_sub_comm] at hlt
    linarith

/-! ### Face restriction indices and coincidence locus -/

/-- If a continuous function `g : StandardSimplex σ → ℝ` is a root of a nowhere-zero member `P k`
of a delineated family `P` along a continuous map `φ` on a nonempty open face `τ ⊆ σ`, then `g`
agrees with a unique section `D.root a ∘ φ` on that entire open face. -/
theorem exists_unique_delineation_index_on_openFace {ι α X : Type*} [TopologicalSpace X]
    {σ τ : Finset ι} (hτne : τ.Nonempty) (hτσ : τ ⊆ σ)
    {P : α → X → ℝ[X]} (D : Delineation P)
    (φ : {t : StandardSimplex σ // t.val.support = τ} → X) (hφ : Continuous φ)
    (g : StandardSimplex σ → ℝ) (hg : Continuous g)
    (k : α) (hk : ∀ x : X, P k x ≠ 0)
    (hroot : ∀ t : {t : StandardSimplex σ // t.val.support = τ}, (P k (φ t)).IsRoot (g t.val)) :
    ∃! a : Fin D.count, ∀ t : {t : StandardSimplex σ // t.val.support = τ},
      g t.val = D.root a (φ t) := by
  classical
  let O := {t : StandardSimplex σ // t.val.support = τ}
  have hOconn : IsConnected {t : StandardSimplex σ | t.val.support = τ} :=
    isConnected_openFace_standardSimplex hτne hτσ
  have hconnSpace : ConnectedSpace O := isConnected_iff_connectedSpace.mp hOconn
  obtain ⟨t₀, ht₀⟩ := hOconn.nonempty
  let u₀ : O := ⟨t₀, ht₀⟩
  let E : Fin D.count → Set O := fun a ↦ {u : O | g u.val = D.root a (φ u)}
  have hE_closed (a : Fin D.count) : IsClosed (E a) :=
    isClosed_eq (hg.comp continuous_subtypeVal) ((D.continuous_root a).comp hφ)
  have hE_disj {a b : Fin D.count} (hab : a ≠ b) : Disjoint (E a) (E b) := by
    refine disjoint_left.mpr fun u hua hub ↦ hab ?_
    have heq : D.root a (φ u) = D.root b (φ u) := hua.symm.trans hub
    exact (D.strictMono_root (φ u)).injective heq
  have hE_cov (u : O) : ∃ a : Fin D.count, u ∈ E a := by
    obtain ⟨a, ha⟩ := D.exists_root_eq k (φ u) (hk (φ u)) (g u.val) (hroot u)
    exact ⟨a, ha.symm⟩
  obtain ⟨a₀, ha₀⟩ := hE_cov u₀
  have hE_open : IsOpen (E a₀) := by
    have hcompl : (E a₀)ᶜ = ⋃ b ∈ (Finset.univ : Finset (Fin D.count)).erase a₀, E b := by
      ext u
      simp only [mem_compl_iff, mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · intro hu
        obtain ⟨b, hb⟩ := hE_cov u
        refine ⟨b, ?_, hb⟩
        intro hEq
        exact hu (hEq ▸ hb)
      · rintro ⟨b, hba, hbu⟩ hua
        exact disjoint_left.mp (hE_disj hba) hbu hua
    rw [← isClosed_compl_iff, hcompl]
    exact isClosed_biUnion_finset fun b _ ↦ hE_closed b
  have hEa₀_univ : E a₀ = univ := IsClopen.eq_univ ⟨hE_closed a₀, hE_open⟩ ⟨u₀, ha₀⟩
  refine ⟨a₀, fun u ↦ ?_, fun b hb ↦ ?_⟩
  · have hu : u ∈ E a₀ := by rw [hEa₀_univ]; exact mem_univ u
    exact hu
  · have heq : D.root b (φ u₀) = D.root a₀ (φ u₀) := (hb u₀).symm.trans ha₀
    exact (D.strictMono_root (φ u₀)).injective heq

/-- If two continuous functions `g₀, g₁ : StandardSimplex σ → ℝ` satisfy `g₀ t < g₁ t` on the
open interior `{t | t.1.support = σ}` and have constant equality or disequality on every nonempty
open face `τ ⊆ σ`, then the coincidence locus `{t | g₀ t = g₁ t}` is cut out by a finite set `FZ`
of proper faces of `σ` that is downward-closed among nonempty faces. -/
theorem exists_coincidence_finset_of_face_indices {ι : Type*} {σ : Finset ι}
    (g₀ g₁ : StandardSimplex σ → ℝ) (hg₀ : Continuous g₀) (hg₁ : Continuous g₁)
    (hstrict : ∀ t : StandardSimplex σ, t.val.support = σ → g₀ t < g₁ t)
    (hface : ∀ τ ⊆ σ, τ.Nonempty →
      (∀ t : StandardSimplex σ, t.val.support = τ → g₀ t = g₁ t) ∨
      (∀ t : StandardSimplex σ, t.val.support = τ → g₀ t ≠ g₁ t)) :
    ∃ FZ : Finset (Finset ι),
      (∀ τ ∈ FZ, τ ⊆ σ ∧ τ ≠ σ) ∧
      (∀ τ ∈ FZ, ∀ τ', τ' ⊆ τ → τ'.Nonempty → τ' ∈ FZ) ∧
      (∀ t : StandardSimplex σ, g₀ t = g₁ t ↔ t.val.support ∈ FZ) := by
  classical
  let FZ : Finset (Finset ι) := σ.powerset.filter fun τ ↦
    τ.Nonempty ∧ ∀ t : StandardSimplex σ, t.val.support = τ → g₀ t = g₁ t
  have hmem_FZ {τ : Finset ι} :
      τ ∈ FZ ↔ τ ⊆ σ ∧ τ.Nonempty ∧ ∀ t : StandardSimplex σ, t.val.support = τ → g₀ t = g₁ t := by
    simp [FZ]
  refine ⟨FZ, ?_, ?_, ?_⟩
  · intro τ hτ
    obtain ⟨hτσ, hτne, hτeq⟩ := hmem_FZ.mp hτ
    refine ⟨hτσ, fun hEq ↦ ?_⟩
    subst hEq
    let b := simplexBarycenter hτne
    have hlt := hstrict b (support_simplexBarycenter hτne)
    have heq := hτeq b (support_simplexBarycenter hτne)
    linarith
  · intro τ hτ τ' hτ'τ hτ'ne
    obtain ⟨hτσ, hτne, hτeq⟩ := hmem_FZ.mp hτ
    have hτ'σ : τ' ⊆ σ := hτ'τ.trans hτσ
    refine hmem_FZ.mpr ⟨hτ'σ, hτ'ne, ?_⟩
    rcases hface τ' hτ'σ hτ'ne with heq | hne
    · exact heq
    · exfalso
      -- Approximate the barycenter of `τ'` from the interior of `τ`.
      let b' : StandardSimplex σ :=
        mkStandardSimplex (simplexBarycenter hτ'ne).val
          (StandardSimplex.nonneg _) (StandardSimplex.sum_eq_one _)
          ((StandardSimplex.support_subset _).trans hτ'σ)
      let b : StandardSimplex σ :=
        mkStandardSimplex (simplexBarycenter hτne).val
          (StandardSimplex.nonneg _) (StandardSimplex.sum_eq_one _)
          ((StandardSimplex.support_subset _).trans hτσ)
      have hb'_supp : b'.val.support = τ' := support_simplexBarycenter hτ'ne
      have hb_supp : b.val.support = τ := support_simplexBarycenter hτne
      have hseg_supp (s : unitInterval) (hs : 0 < (s : ℝ)) :
          (simplexSegment b' b s).val.support = τ := by
        refine Finset.Subset.antisymm (fun v hv ↦ ?_) (fun v hv ↦ ?_)
        · rw [Finsupp.mem_support_iff, simplexSegment_apply] at hv
          by_contra hvτ
          have h1 : b'.val v = 0 := Finsupp.notMem_support_iff.mp fun h ↦
            hvτ (hτ'τ (hb'_supp ▸ h))
          have h2 : b.val v = 0 := Finsupp.notMem_support_iff.mp (hb_supp ▸ hvτ)
          rw [h1, h2, mul_zero, mul_zero, add_zero] at hv
          exact hv rfl
        · rw [Finsupp.mem_support_iff, simplexSegment_apply]
          have hbpos : 0 < b.val v := (StandardSimplex.nonneg b v).lt_of_ne'
            (Finsupp.mem_support_iff.mp (hb_supp ▸ hv))
          have h1nn : 0 ≤ (1 - (s : ℝ)) * b'.val v :=
            mul_nonneg (sub_nonneg.mpr s.property.2) (StandardSimplex.nonneg b' v)
          have h2p : 0 < (s : ℝ) * b.val v := mul_pos hs hbpos
          linarith
      -- Take the limit as `s → 0⁺` to obtain `g₀ b' = g₁ b'`.
      have hdiff_cont : Continuous (fun s : unitInterval ↦
          g₀ (simplexSegment b' b s) - g₁ (simplexSegment b' b s)) :=
        (hg₀.comp (continuous_simplexSegment b' b)).sub (hg₁.comp (continuous_simplexSegment b' b))
      have hne0 : g₀ b' - g₁ b' ≠ 0 := sub_ne_zero.mpr (hne b' hb'_supp)
      have hval0 : (fun s : unitInterval ↦
          g₀ (simplexSegment b' b s) - g₁ (simplexSegment b' b s)) 0 ≠ 0 := by
        simpa [simplexSegment, StandardSimplex.lineMap_zero] using hne0
      have hopen : IsOpen {s : unitInterval |
          g₀ (simplexSegment b' b s) - g₁ (simplexSegment b' b s) ≠ 0} :=
        isOpen_ne.preimage hdiff_cont
      have hnhds : {s : unitInterval |
          g₀ (simplexSegment b' b s) - g₁ (simplexSegment b' b s) ≠ 0} ∈ 𝓝 (0 : unitInterval) :=
        hopen.mem_nhds hval0
      rw [Metric.mem_nhds_iff] at hnhds
      obtain ⟨δ, hδ, hball⟩ := hnhds
      let lamVal : ℝ := min (δ / 2) (1 / 2)
      have hlam0 : 0 < lamVal := lt_min (half_pos hδ) (by norm_num)
      have hlam1 : lamVal ≤ 1 := (min_le_right _ _).trans (by norm_num)
      let lam : unitInterval := ⟨lamVal, hlam0.le, hlam1⟩
      have hlam_mem : lam ∈ Metric.ball (0 : unitInterval) δ := by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
        change |lamVal - 0| < δ
        rw [sub_zero, abs_of_pos hlam0]
        exact (min_le_left _ _).trans_lt (half_lt_self hδ)
      have hnz := hball hlam_mem
      have hzero : g₀ (simplexSegment b' b lam) - g₁ (simplexSegment b' b lam) = 0 :=
        sub_eq_zero.mpr (hτeq _ (hseg_supp lam hlam0))
      exact hnz hzero
  · intro t
    have ht_sub : t.val.support ⊆ σ := StandardSimplex.support_subset t
    have ht_ne : t.val.support.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hsum := StandardSimplex.sum_eq_one t
      rw [Finsupp.sum, hempty, Finset.sum_empty] at hsum
      exact zero_ne_one hsum
    constructor
    · intro heq
      refine hmem_FZ.mpr ⟨ht_sub, ht_ne, ?_⟩
      rcases hface t.val.support ht_sub ht_ne with h1 | h2
      · exact h1
      · exact absurd heq (h2 t rfl)
    · intro hmem
      exact (hmem_FZ.mp hmem).2.2 t rfl

end AlgebraicGeometry

end
