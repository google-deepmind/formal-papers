module

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.GenericRigidity
public import Mathlib.Algebra.MvPolynomial.PDeriv

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Derivation.Basic
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.Topology.Algebra.MvPolynomial.Aeval

/-!
# Algebraic Generic Regular Value Theorem and Local Algebraic Uniqueness

This module develops (under standard Lean axioms) algebraic machinery for planar generic global
rigidity:

1. **Algebraic Generic Regular Value Theorem**: For a family of rational polynomials
   $F \colon \tau \to \mathbb{Q}[X_\sigma]$ whose Jacobian matrix at a $\mathbb{Q}$-generic point
   $p \colon \sigma \to \mathbb{R}$ has linearly independent rows, the image values $F(p)$ are
   algebraically independent over $\mathbb{Q}$, and every $q \colon \sigma \to \mathbb{R}$ with
   $F(q) = F(p)$ also has full-rank Jacobian $DF(q)$.
2. **Algebraic Relation Local Uniqueness**: If $F \colon \sigma \to \mathbb{Q}[X_\sigma]$ satisfies
   that $F(p)$ is $\mathbb{Q}$-generic, $g \in \mathbb{Q}[X_\sigma]$, and $\Psi$ is continuous at
   $p$ with $F \circ \Psi = F$ near $p$ and $g(\Psi(p)) = g(p)$, then $g \circ \Psi = g$ near $p$.
-/

@[expose] public section

open scoped EuclideanGeometry InnerProductSpace Matrix

namespace EuclideanGeometry

section GenericRegularValue

private lemma totalDegree_pderiv_lt {τ : Type*}
    {Q : MvPolynomial τ ℚ} {i : τ} (hne : MvPolynomial.pderiv i Q ≠ 0) :
    (MvPolynomial.pderiv i Q).totalDegree < Q.totalDegree := by
  classical
  rw [MvPolynomial.totalDegree]
  have hne_supp : (MvPolynomial.pderiv i Q).support.Nonempty :=
    MvPolynomial.support_nonempty.mpr hne
  rw [Finset.sup_lt_iff (Nat.pos_of_ne_zero fun h0 ↦ ?_)]
  · intro s hs
    have hcoeff : Q.coeff (s + Finsupp.single i 1) ≠ 0 := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hs
      exact left_ne_zero_of_mul hs
    have hmem : s + Finsupp.single i 1 ∈ Q.support := MvPolynomial.mem_support_iff.mpr hcoeff
    have hle : (s + Finsupp.single i 1).sum (fun _ e ↦ e) ≤ Q.totalDegree :=
      MvPolynomial.le_totalDegree hmem
    have hsum : (s + Finsupp.single i 1).sum (fun _ e ↦ e) = s.sum (fun _ e ↦ e) + 1 := by
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
    omega
  · obtain ⟨s, hs⟩ := hne_supp
    have hcoeff : Q.coeff (s + Finsupp.single i 1) ≠ 0 := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hs
      exact left_ne_zero_of_mul hs
    have hle : (s + Finsupp.single i 1).sum (fun _ e ↦ e) ≤ Q.totalDegree :=
      MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hcoeff)
    have hsum : (s + Finsupp.single i 1).sum (fun _ e ↦ e) = s.sum (fun _ e ↦ e) + 1 := by
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
    omega

/-- Jacobian criterion for algebraic independence over $\mathbb{Q}$: if $p$ is $\mathbb{Q}$-generic
and the Jacobian of $F \colon \tau \to \mathbb{Q}[X_\sigma]$ at $p$ has linearly independent rows,
then the image coordinates $i \mapsto F_i(p)$ are algebraically independent over $\mathbb{Q}$. -/
theorem algebraicIndependent_aeval_of_jacobian_linearIndependent
    {σ τ : Type*} [Finite σ] [Finite τ]
    (F : τ → MvPolynomial σ ℚ) {p : σ → ℝ} (hp : AlgebraicIndependent ℚ p)
    (hJ : LinearIndependent ℝ
      (Matrix.of fun (i : τ) (j : σ) ↦ MvPolynomial.aeval p (MvPolynomial.pderiv j (F i))).row) :
    AlgebraicIndependent ℚ (fun i : τ ↦ MvPolynomial.aeval p (F i)) := by
  classical
  cases nonempty_fintype σ
  cases nonempty_fintype τ
  rw [algebraicIndependent_iff]
  intro Q hQ
  induction hdeg : Q.totalDegree using Nat.strong_induction_on generalizing Q with
  | ind n ih =>
    have hbind : MvPolynomial.aeval F Q = 0 := by
      apply algebraicIndependent_iff.mp hp
      rwa [MvPolynomial.comp_aeval_apply]
    have hderiv_zero : ∀ i : τ,
        MvPolynomial.aeval (fun k : τ ↦ MvPolynomial.aeval p (F k))
          (MvPolynomial.pderiv i Q) = 0 := by
      have hlin : ∑ i : τ,
          (MvPolynomial.aeval (fun k : τ ↦ MvPolynomial.aeval p (F k))
            (MvPolynomial.pderiv i Q)) •
            (Matrix.of fun (r : τ) (j : σ) ↦
              MvPolynomial.aeval p (MvPolynomial.pderiv j (F r))).row i = 0 := by
        ext j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.row_apply,
          Matrix.of_apply]
        have hpd := congrArg (MvPolynomial.aeval p) (congrArg (MvPolynomial.pderiv j) hbind)
        rw [map_zero, map_zero, MvPolynomial.pderiv_aeval, map_sum] at hpd
        simpa only [map_mul, MvPolynomial.comp_aeval_apply] using hpd
      exact Fintype.linearIndependent_iff.mp hJ _ hlin
    have hpderiv_eq_zero : ∀ i : τ, MvPolynomial.pderiv i Q = 0 := fun i ↦ by
      by_contra hne
      have hlt : (MvPolynomial.pderiv i Q).totalDegree < n :=
        hdeg ▸ totalDegree_pderiv_lt hne
      exact hne (ih _ hlt (MvPolynomial.pderiv i Q) (hderiv_zero i) rfl)
    have hC := MvPolynomial.eq_C_constantCoeff_of_forall_pderiv_eq_zero hpderiv_eq_zero
    rw [hC, MvPolynomial.aeval_C] at hQ
    have hc0 : MvPolynomial.constantCoeff Q = 0 := (map_eq_zero (algebraMap ℚ ℝ)).mp hQ
    rw [hC, hc0, map_zero]

private lemma aeval_coe_intermediateField {σ : Type*} {K : IntermediateField ℚ ℝ}
    (q : σ → K) (R : MvPolynomial σ ℚ) :
    ((MvPolynomial.aeval q R : K) : ℝ) = MvPolynomial.aeval (fun i ↦ (q i : ℝ)) R :=
  MvPolynomial.comp_aeval_apply q K.val R

private noncomputable def polyDeriv {K : IntermediateField ℚ ℝ} (D : Derivation ℚ K ℝ) (α v : ℝ)
    (f : Polynomial K) : ℝ :=
  (∑ i ∈ f.support, D (f.coeff i) * α ^ i) + Polynomial.aeval α f.derivative * v

private lemma polyDeriv_leibniz {K : IntermediateField ℚ ℝ} (D : Derivation ℚ K ℝ) (α v : ℝ) :
    (∀ f g : Polynomial K, polyDeriv D α v (f + g) = polyDeriv D α v f + polyDeriv D α v g) ∧
    (∀ f g : Polynomial K, polyDeriv D α v (f * g) =
      Polynomial.aeval α f * polyDeriv D α v g + Polynomial.aeval α g * polyDeriv D α v f) ∧
    (∀ c : K, polyDeriv D α v (Polynomial.C c) = D c) ∧
    (polyDeriv D α v Polynomial.X = v) := by
  have hsum_eq : ∀ (f : Polynomial K) (N : ℕ), f.natDegree < N →
      ∑ i ∈ f.support, D (f.coeff i) * α ^ i = ∑ i ∈ Finset.range N, D (f.coeff i) * α ^ i := by
    intro f N hN
    refine Finset.sum_subset (fun i hi ↦ Finset.mem_range.mpr
      (lt_of_le_of_lt (Polynomial.le_natDegree_of_mem_supp i hi) hN)) fun i _ hi ↦ ?_
    rw [Polynomial.notMem_support_iff.mp hi, map_zero, zero_mul]
  have hadd : ∀ f g : Polynomial K,
      polyDeriv D α v (f + g) = polyDeriv D α v f + polyDeriv D α v g := fun f g ↦ by
    let N := max f.natDegree g.natDegree + 1
    have hfg : (f + g).natDegree < N :=
      lt_of_le_of_lt (Polynomial.natDegree_add_le f g) (Nat.lt_succ_self _)
    dsimp only [polyDeriv]
    rw [hsum_eq (f + g) N hfg, hsum_eq f N (by omega), hsum_eq g N (by omega)]
    simp only [Polynomial.coeff_add, map_add, add_mul, Finset.sum_add_distrib]
    ring
  have hC : ∀ c : K, polyDeriv D α v (Polynomial.C c) = D c := fun c ↦ by
    dsimp only [polyDeriv]
    rw [hsum_eq (Polynomial.C c) 1 (by simp), Finset.sum_range_one]
    simp
  have hX : polyDeriv D α v Polynomial.X = v := by
    dsimp only [polyDeriv]
    rw [hsum_eq Polynomial.X 2 (by simp), Finset.sum_range_succ, Finset.sum_range_one]
    simp [Derivation.map_one_eq_zero]
  have hC_mul : ∀ (c : K) (g : Polynomial K),
      polyDeriv D α v (Polynomial.C c * g) =
        (c : ℝ) * polyDeriv D α v g + Polynomial.aeval α g * D c := fun c g ↦ by
    let N := g.natDegree + 1
    have hcg : (Polynomial.C c * g).natDegree < N :=
      lt_of_le_of_lt (Polynomial.natDegree_C_mul_le c g) (Nat.lt_succ_self _)
    dsimp only [polyDeriv]
    rw [hsum_eq (Polynomial.C c * g) N hcg, hsum_eq g N (by omega)]
    have hleib : ∑ i ∈ Finset.range N, D ((Polynomial.C c * g).coeff i) * α ^ i =
        (c : ℝ) * (∑ i ∈ Finset.range N, D (g.coeff i) * α ^ i) +
          Polynomial.aeval α g * D c := by
      have haev : Polynomial.aeval α g = ∑ i ∈ Finset.range N, (g.coeff i : ℝ) * α ^ i := by
        rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self g.natDegree)]
        exact Finset.sum_congr rfl fun i _ ↦ rfl
      rw [haev, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Polynomial.coeff_C_mul, Derivation.leibniz, Algebra.smul_def, Algebra.smul_def,
        IntermediateField.algebraMap_apply, IntermediateField.algebraMap_apply]
      ring
    rw [hleib, Polynomial.derivative_C_mul, map_mul, Polynomial.aeval_C,
      IntermediateField.algebraMap_apply]
    ring
  have hX_mul : ∀ g : Polynomial K,
      polyDeriv D α v (Polynomial.X * g) =
        α * polyDeriv D α v g + Polynomial.aeval α g * v := fun g ↦ by
    let N := g.natDegree + 2
    have hXg : (Polynomial.X * g).natDegree < N := by
      calc (Polynomial.X * g).natDegree
          ≤ Polynomial.X.natDegree + g.natDegree := Polynomial.natDegree_mul_le
        _ < N := by simp [N]; omega
    dsimp only [polyDeriv]
    rw [hsum_eq (Polynomial.X * g) N hXg, hsum_eq g (g.natDegree + 1) (by omega)]
    have hshift : ∑ i ∈ Finset.range N, D ((Polynomial.X * g).coeff i) * α ^ i =
        α * ∑ i ∈ Finset.range (g.natDegree + 1), D (g.coeff i) * α ^ i := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp only [Polynomial.coeff_X_mul_zero, map_zero, zero_mul, add_zero,
        Polynomial.coeff_X_mul, pow_succ']
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hshift, Polynomial.derivative_mul, Polynomial.derivative_X, one_mul, map_add, map_mul,
      Polynomial.aeval_X]
    ring
  have hmul : ∀ f g : Polynomial K,
      polyDeriv D α v (f * g) =
        Polynomial.aeval α f * polyDeriv D α v g + Polynomial.aeval α g * polyDeriv D α v f := by
    intro f g
    induction f using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
      rw [add_mul, hadd, hp₁, hp₂, map_add, hadd]; ring
    | monomial n c =>
      induction n with
      | zero =>
        simp only [Polynomial.monomial_zero_left]
        rw [hC_mul, hC, Polynomial.aeval_C, IntermediateField.algebraMap_apply]
      | succ n ih =>
        rw [show Polynomial.monomial (n + 1) c = Polynomial.X * Polynomial.monomial n c by
          rw [Polynomial.X_mul_monomial], mul_assoc, hX_mul, ih, hX_mul]
        simp only [map_mul, Polynomial.aeval_X]
        ring
  exact ⟨hadd, hmul, hC, hX⟩

private lemma exists_derivation_extend_algebraic {K : IntermediateField ℚ ℝ}
    (D : Derivation ℚ K ℝ) {α : ℝ} (halg : IsAlgebraic K α) :
    ∃ D' : Derivation ℚ ((IntermediateField.adjoin (↥K) ({α} : Set ℝ)).restrictScalars ℚ) ℝ,
      ∀ x : K, D' ⟨x.val, IntermediateField.adjoin.algebraMap_mem (↥K) {α} x⟩ = D x := by
  classical
  let L : IntermediateField (↥K) ℝ := IntermediateField.adjoin (↥K) ({α} : Set ℝ)
  let Lℚ : IntermediateField ℚ ℝ := L.restrictScalars ℚ
  let m : Polynomial K := minpoly K α
  have hint : IsIntegral K α := halg.isIntegral
  have hm_pos : 0 < m.natDegree := minpoly.natDegree_pos hint
  have hm_deriv_ne : Polynomial.aeval α m.derivative ≠ 0 := by
    intro h0
    have hderiv_ne : m.derivative ≠ 0 := by
      intro hd0
      have hdeg := Polynomial.derivative_eq_zero.mp hd0
      omega
    have hlt : m.derivative.natDegree < m.natDegree :=
      Polynomial.natDegree_derivative_lt (Nat.ne_of_gt hm_pos)
    have hdvd : m ∣ m.derivative := minpoly.dvd K α h0
    have hle : m.natDegree ≤ m.derivative.natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd hderiv_ne
    omega
  let v : ℝ := -(∑ i ∈ m.support, D (m.coeff i) * α ^ i) / Polynomial.aeval α m.derivative
  obtain ⟨hadd, hmul, hC, _⟩ := polyDeriv_leibniz D α v
  have hδm : polyDeriv D α v m = 0 := by
    dsimp only [polyDeriv, v]
    field_simp [hm_deriv_ne]
    ring
  have hsurj : ∀ x : Lℚ, ∃ f : Polynomial K, Polynomial.aeval α f = (x : ℝ) := fun x ↦ by
    have hx : (x : ℝ) ∈ Algebra.adjoin (↥K) ({α} : Set ℝ) := by
      have hmem : (x : ℝ) ∈ L.toSubalgebra := x.property
      rwa [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic halg] at hmem
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
    exact hx
  have hwd : ∀ {f g : Polynomial K}, Polynomial.aeval α f = Polynomial.aeval α g →
      polyDeriv D α v f = polyDeriv D α v g := by
    intro f g hfg
    have hsub0 : Polynomial.aeval α (f - g) = 0 := by rw [map_sub, hfg, sub_self]
    obtain ⟨q, hq⟩ := minpoly.dvd K α hsub0
    have h0 : polyDeriv D α v (f - g) = 0 := by
      rw [hq, hmul, minpoly.aeval K α, hδm, zero_mul, mul_zero, add_zero]
    have hadd' : polyDeriv D α v (f - g) + polyDeriv D α v g = polyDeriv D α v f := by
      rw [← hadd, sub_add_cancel]
    linarith
  let toFun : Lℚ → ℝ := fun x ↦ polyDeriv D α v (hsurj x).choose
  have htoFun : ∀ (x : Lℚ) (f : Polynomial K), Polynomial.aeval α f = (x : ℝ) →
      toFun x = polyDeriv D α v f := fun x f hf ↦ hwd ((hsurj x).choose_spec.trans hf.symm)
  have hfun_add : ∀ x y : Lℚ, toFun (x + y) = toFun x + toFun y := fun x y ↦ by
    obtain ⟨f, hf⟩ := hsurj x
    obtain ⟨g, hg⟩ := hsurj y
    rw [htoFun (x + y) (f + g) (by simp [hf, hg]), htoFun x f hf, htoFun y g hg, hadd]
  have hfun_smul : ∀ (r : ℚ) (x : Lℚ), toFun (r • x) = r • toFun x := fun r x ↦ by
    obtain ⟨f, hf⟩ := hsurj x
    have hrf : Polynomial.aeval α (Polynomial.C (algebraMap ℚ K r) * f) = ((r • x : Lℚ) : ℝ) := by
      simp only [map_mul, Polynomial.aeval_C, hf, IntermediateField.algebraMap_apply]
      change ((r : ℚ) : ℝ) * (x : ℝ) = ((r : ℚ) : ℝ) * (x : ℝ)
      rfl
    rw [htoFun (r • x) _ hrf, htoFun x f hf, hmul, hC, Derivation.map_algebraMap, mul_zero,
      add_zero, Polynomial.aeval_C, IntermediateField.algebraMap_apply]
    change ((r : ℚ) : ℝ) * polyDeriv D α v f = r • polyDeriv D α v f
    rw [Rat.smul_def]
  have hfun_one : toFun 1 = 0 := by
    rw [htoFun 1 (Polynomial.C 1) (by simp), hC, Derivation.map_one_eq_zero]
  have hfun_leib : ∀ x y : Lℚ, toFun (x * y) = x • toFun y + y • toFun x := fun x y ↦ by
    obtain ⟨f, hf⟩ := hsurj x
    obtain ⟨g, hg⟩ := hsurj y
    rw [htoFun (x * y) (f * g) (by simp [hf, hg]), htoFun x f hf, htoFun y g hg, hmul, hf, hg]
    simp only [Algebra.smul_def, IntermediateField.algebraMap_apply]
  let D' : Derivation ℚ Lℚ ℝ :=
    { toFun := toFun
      map_add' := hfun_add
      map_smul' := hfun_smul
      map_one_eq_zero' := hfun_one
      leibniz' := hfun_leib }
  refine ⟨D', fun x ↦ ?_⟩
  exact (htoFun ⟨x.val, IntermediateField.adjoin.algebraMap_mem (↥K) {α} x⟩ (Polynomial.C x)
    (by simp)).trans (hC x)

private lemma exists_derivation_extend_transcendental {K : IntermediateField ℚ ℝ}
    (D : Derivation ℚ K ℝ) {α : ℝ} (htrans : Transcendental K α) (v : ℝ) :
    ∃ D' : Derivation ℚ ((IntermediateField.adjoin (↥K) ({α} : Set ℝ)).restrictScalars ℚ) ℝ,
      (∀ x : K, D' ⟨x.val, IntermediateField.adjoin.algebraMap_mem (↥K) {α} x⟩ = D x) ∧
      D' ⟨α, IntermediateField.mem_adjoin_simple_self (↥K) α⟩ = v := by
  classical
  let L : IntermediateField (↥K) ℝ := IntermediateField.adjoin (↥K) ({α} : Set ℝ)
  let Lℚ : IntermediateField ℚ ℝ := L.restrictScalars ℚ
  obtain ⟨hadd, hmul, hC, hX⟩ := polyDeriv_leibniz D α v
  have haev_inj : ∀ {f : Polynomial K}, Polynomial.aeval α f = 0 → f = 0 := by
    intro f hf
    by_contra hne
    exact htrans ⟨f, hne, hf⟩
  have hsurj : ∀ x : Lℚ, ∃ fg : Polynomial K × Polynomial K,
      fg.2 ≠ 0 ∧ (x : ℝ) * Polynomial.aeval α fg.2 = Polynomial.aeval α fg.1 := fun x ↦ by
    have hmem : (x : ℝ) ∈ IntermediateField.adjoin (↥K) ({α} : Set ℝ) := x.property
    have hsub : (IntermediateField.adjoin (↥K) ({α} : Set ℝ) : Set ℝ) ⊆
        {r : ℝ | ∃ fg : Polynomial K × Polynomial K,
          fg.2 ≠ 0 ∧ r * Polynomial.aeval α fg.2 = Polynomial.aeval α fg.1} := by
      let S : Subfield ℝ :=
        { carrier := {r : ℝ | ∃ fg : Polynomial K × Polynomial K,
            fg.2 ≠ 0 ∧ r * Polynomial.aeval α fg.2 = Polynomial.aeval α fg.1}
          mul_mem' := fun {a b} ⟨⟨f₁, g₁⟩, hg₁, h₁⟩ ⟨⟨f₂, g₂⟩, hg₂, h₂⟩ ↦
            ⟨⟨f₁ * f₂, g₁ * g₂⟩, mul_ne_zero hg₁ hg₂, by
              simp only [map_mul]; linear_combination b * Polynomial.aeval α g₂ * h₁ +
                Polynomial.aeval α f₁ * h₂⟩
          one_mem' := ⟨⟨1, 1⟩, one_ne_zero, by simp⟩
          add_mem' := fun {a b} ⟨⟨f₁, g₁⟩, hg₁, h₁⟩ ⟨⟨f₂, g₂⟩, hg₂, h₂⟩ ↦
            ⟨⟨f₁ * g₂ + f₂ * g₁, g₁ * g₂⟩, mul_ne_zero hg₁ hg₂, by
              simp only [map_add, map_mul]; linear_combination
                Polynomial.aeval α g₂ * h₁ + Polynomial.aeval α g₁ * h₂⟩
          zero_mem' := ⟨⟨0, 1⟩, one_ne_zero, by simp⟩
          neg_mem' := fun {a} ⟨⟨f, g⟩, hg, h⟩ ↦ ⟨⟨-f, g⟩, hg, by simp [← h]⟩
          inv_mem' := fun {a} ⟨⟨f, g⟩, hg, h⟩ ↦ by
            by_cases ha : a = 0
            · subst ha; exact ⟨⟨0, 1⟩, one_ne_zero, by simp⟩
            · have hf : f ≠ 0 := fun hf0 ↦ by
                rw [hf0, map_zero] at h
                exact ha ((mul_eq_zero.mp h).resolve_right (fun hg0 ↦ hg (haev_inj hg0)))
              exact ⟨⟨g, f⟩, hf, by
                have haev_f : Polynomial.aeval α f ≠ 0 := fun hf0 ↦ hf (haev_inj hf0)
                field_simp [ha]; linarith⟩ }
      have hK_le : K.toSubfield ≤ S := fun c hc ↦
        ⟨⟨Polynomial.C ⟨c, hc⟩, 1⟩, one_ne_zero, by simp⟩
      let S' : IntermediateField (↥K) ℝ :=
        { S with algebraMap_mem' := fun c ↦ hK_le c.property }
      have hα_mem : α ∈ (S' : Set ℝ) := ⟨⟨Polynomial.X, 1⟩, one_ne_zero, by simp⟩
      have hle : IntermediateField.adjoin (↥K) ({α} : Set ℝ) ≤ S' :=
        IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hα_mem)
      exact hle
    exact hsub hmem
  have hwd : ∀ {f₁ g₁ f₂ g₂ : Polynomial K} (hg₁ : g₁ ≠ 0) (hg₂ : g₂ ≠ 0),
      Polynomial.aeval α f₁ * Polynomial.aeval α g₂ =
        Polynomial.aeval α f₂ * Polynomial.aeval α g₁ →
      (polyDeriv D α v f₁ * Polynomial.aeval α g₁ - Polynomial.aeval α f₁ * polyDeriv D α v g₁) /
          (Polynomial.aeval α g₁) ^ 2 =
        (polyDeriv D α v f₂ * Polynomial.aeval α g₂ - Polynomial.aeval α f₂ * polyDeriv D α v g₂) /
          (Polynomial.aeval α g₂) ^ 2 := by
    intro f₁ g₁ f₂ g₂ hg₁ hg₂ heq
    have hpoly : f₁ * g₂ = f₂ * g₁ := by
      apply sub_eq_zero.mp
      apply haev_inj
      simp only [map_sub, map_mul, heq, sub_self]
    have hδ := congrArg (polyDeriv D α v) hpoly
    rw [hmul, hmul] at hδ
    have hg₁' : Polynomial.aeval α g₁ ≠ 0 := fun h0 ↦ hg₁ (haev_inj h0)
    have hg₂' : Polynomial.aeval α g₂ ≠ 0 := fun h0 ↦ hg₂ (haev_inj h0)
    field_simp [hg₁', hg₂']
    linear_combination Polynomial.aeval α g₁ * Polynomial.aeval α g₂ * hδ -
      (Polynomial.aeval α g₁ * polyDeriv D α v g₂ + Polynomial.aeval α g₂ * polyDeriv D α v g₁) *
        heq
  let toFun : Lℚ → ℝ := fun x ↦
    let fg := (hsurj x).choose
    (polyDeriv D α v fg.1 * Polynomial.aeval α fg.2 -
        Polynomial.aeval α fg.1 * polyDeriv D α v fg.2) /
      (Polynomial.aeval α fg.2) ^ 2
  have htoFun : ∀ (x : Lℚ) (f g : Polynomial K), g ≠ 0 →
      (x : ℝ) * Polynomial.aeval α g = Polynomial.aeval α f →
      toFun x = (polyDeriv D α v f * Polynomial.aeval α g -
          Polynomial.aeval α f * polyDeriv D α v g) /
        (Polynomial.aeval α g) ^ 2 := by
    intro x f g hg hx
    have h0 := (hsurj x).choose_spec
    refine hwd h0.1 hg ?_
    linear_combination Polynomial.aeval α g * h0.2.symm -
      Polynomial.aeval α (hsurj x).choose.2 * hx.symm
  have hfun_add : ∀ x y : Lℚ, toFun (x + y) = toFun x + toFun y := fun x y ↦ by
    obtain ⟨⟨f₁, g₁⟩, hg₁, h₁⟩ := hsurj x
    obtain ⟨⟨f₂, g₂⟩, hg₂, h₂⟩ := hsurj y
    dsimp only at hg₁ h₁ hg₂ h₂
    have hsum : ((x + y : Lℚ) : ℝ) * Polynomial.aeval α (g₁ * g₂) =
        Polynomial.aeval α (f₁ * g₂ + f₂ * g₁) := by
      simp only [IntermediateField.coe_add, map_add, map_mul]
      linear_combination Polynomial.aeval α g₂ * h₁ + Polynomial.aeval α g₁ * h₂
    rw [htoFun (x + y) _ _ (mul_ne_zero hg₁ hg₂) hsum, htoFun x _ _ hg₁ h₁,
      htoFun y _ _ hg₂ h₂, hadd, hmul, hmul, hmul]
    have hg₁' : Polynomial.aeval α g₁ ≠ 0 := fun h0 ↦ hg₁ (haev_inj h0)
    have hg₂' : Polynomial.aeval α g₂ ≠ 0 := fun h0 ↦ hg₂ (haev_inj h0)
    simp only [map_add, map_mul]
    field_simp [hg₁', hg₂']
    ring
  have hfun_smul : ∀ (r : ℚ) (x : Lℚ), toFun (r • x) = r • toFun x := fun r x ↦ by
    obtain ⟨⟨f, g⟩, hg, h⟩ := hsurj x
    dsimp only at hg h
    have hrf : ((r • x : Lℚ) : ℝ) * Polynomial.aeval α g =
        Polynomial.aeval α (Polynomial.C (algebraMap ℚ K r) * f) := by
      simp only [map_mul, Polynomial.aeval_C, IntermediateField.algebraMap_apply]
      change ((r : ℚ) : ℝ) * (x : ℝ) * Polynomial.aeval α g =
        ((r : ℚ) : ℝ) * Polynomial.aeval α f
      rw [mul_assoc, h]
    rw [htoFun (r • x) _ _ hg hrf, htoFun x _ _ hg h, hmul, hC, Derivation.map_algebraMap,
      mul_zero, add_zero, map_mul, Polynomial.aeval_C, IntermediateField.algebraMap_apply]
    change (((r : ℚ) : ℝ) * polyDeriv D α v f * Polynomial.aeval α g -
      ((r : ℚ) : ℝ) * Polynomial.aeval α f * polyDeriv D α v g) /
        Polynomial.aeval α g ^ 2 =
      r • ((polyDeriv D α v f * Polynomial.aeval α g -
          Polynomial.aeval α f * polyDeriv D α v g) /
        Polynomial.aeval α g ^ 2)
    rw [Rat.smul_def]; ring
  have hfun_one : toFun 1 = 0 := by
    rw [htoFun 1 1 1 one_ne_zero (by simp), show (1 : Polynomial K) = Polynomial.C 1 from rfl,
      hC, Derivation.map_one_eq_zero]
    simp
  have hfun_leib : ∀ x y : Lℚ, toFun (x * y) = x • toFun y + y • toFun x := fun x y ↦ by
    obtain ⟨⟨f₁, g₁⟩, hg₁, h₁⟩ := hsurj x
    obtain ⟨⟨f₂, g₂⟩, hg₂, h₂⟩ := hsurj y
    dsimp only at hg₁ h₁ hg₂ h₂
    have hprod : ((x * y : Lℚ) : ℝ) * Polynomial.aeval α (g₁ * g₂) =
        Polynomial.aeval α (f₁ * f₂) := by
      simp only [IntermediateField.coe_mul, map_mul]
      linear_combination (y : ℝ) * Polynomial.aeval α g₂ * h₁ +
        Polynomial.aeval α f₁ * h₂
    rw [htoFun (x * y) _ _ (mul_ne_zero hg₁ hg₂) hprod, htoFun x _ _ hg₁ h₁,
      htoFun y _ _ hg₂ h₂, hmul, hmul]
    have hg₁' : Polynomial.aeval α g₁ ≠ 0 := fun h0 ↦ hg₁ (haev_inj h0)
    have hg₂' : Polynomial.aeval α g₂ ≠ 0 := fun h0 ↦ hg₂ (haev_inj h0)
    simp only [Algebra.smul_def, IntermediateField.algebraMap_apply, map_mul]
    have hx : (x : ℝ) = Polynomial.aeval α f₁ / Polynomial.aeval α g₁ :=
      eq_div_of_mul_eq hg₁' h₁
    have hy : (y : ℝ) = Polynomial.aeval α f₂ / Polynomial.aeval α g₂ :=
      eq_div_of_mul_eq hg₂' h₂
    rw [hx, hy]
    field_simp [hg₁', hg₂']
    ring
  let D' : Derivation ℚ Lℚ ℝ :=
    { toFun := toFun
      map_add' := hfun_add
      map_smul' := hfun_smul
      map_one_eq_zero' := hfun_one
      leibniz' := hfun_leib }
  refine ⟨D', fun x ↦ ?_, ?_⟩
  · change toFun ⟨x.val, IntermediateField.adjoin.algebraMap_mem (↥K) {α} x⟩ = D x
    rw [htoFun ⟨x.val, IntermediateField.adjoin.algebraMap_mem (↥K) {α} x⟩ (Polynomial.C x) 1
      one_ne_zero (by simp), show (1 : Polynomial K) = Polynomial.C 1 from rfl, hC, hC,
      Derivation.map_one_eq_zero]
    simp
  · change toFun ⟨α, IntermediateField.mem_adjoin_simple_self (↥K) α⟩ = v
    rw [htoFun ⟨α, IntermediateField.mem_adjoin_simple_self (↥K) α⟩ Polynomial.X 1
      one_ne_zero (by simp), show (1 : Polynomial K) = Polynomial.C 1 from rfl, hX, hC,
      Derivation.map_one_eq_zero]
    simp

private lemma exists_derivation_extend_finset {K : IntermediateField ℚ ℝ}
    (D : Derivation ℚ K ℝ) (s : Finset ℝ) :
    ∃ (L : IntermediateField ℚ ℝ) (hKL : K ≤ L) (D' : Derivation ℚ L ℝ),
      (∀ x ∈ s, x ∈ L) ∧ ∀ x : K, D' ⟨x.val, hKL x.property⟩ = D x := by
  classical
  induction s using Finset.induction_on generalizing K with
  | empty => exact ⟨K, le_rfl, D, by simp, fun _ ↦ rfl⟩
  | @insert a s ha ih =>
    obtain ⟨L₁, hKL₁, D₁, hsL₁, hD₁⟩ := ih D
    let L₂ : IntermediateField ℚ ℝ :=
      (IntermediateField.adjoin (↥L₁) ({a} : Set ℝ)).restrictScalars ℚ
    have hL₁L₂ : L₁ ≤ L₂ := fun x hx ↦
      IntermediateField.adjoin.algebraMap_mem (↥L₁) {a} ⟨x, hx⟩
    have haL₂ : a ∈ L₂ := IntermediateField.mem_adjoin_simple_self (↥L₁) a
    by_cases halg : IsAlgebraic (↥L₁) a
    · obtain ⟨D₂, hD₂⟩ := exists_derivation_extend_algebraic D₁ halg
      refine ⟨L₂, hKL₁.trans hL₁L₂, D₂, fun x hx ↦ ?_,
        fun x ↦ (hD₂ ⟨x.val, hKL₁ x.property⟩).trans (hD₁ x)⟩
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · exact haL₂
      · exact hL₁L₂ (hsL₁ x hxs)
    · obtain ⟨D₂, hD₂, _⟩ := exists_derivation_extend_transcendental D₁ halg 0
      refine ⟨L₂, hKL₁.trans hL₁L₂, D₂, fun x hx ↦ ?_,
        fun x ↦ (hD₂ ⟨x.val, hKL₁ x.property⟩).trans (hD₁ x)⟩
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · exact haL₂
      · exact hL₁L₂ (hsL₁ x hxs)

private lemma coeff_mul_X_pow_eq {τ : Type*} (P : MvPolynomial τ ℚ) (a : τ) (k : ℕ)
    (m : τ →₀ ℕ) :
    (P * (MvPolynomial.X a) ^ k).coeff m =
      if k ≤ m a then P.coeff (m - Finsupp.single a k) else 0 := by
  classical
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, MvPolynomial.coeff_mul_X']
    by_cases h1 : a ∈ m.support
    · simp only [h1, ↓reduceIte, ih]
      have hma_pos : 1 ≤ m a := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp h1)
      have hma_sub : (m - Finsupp.single a 1 : τ →₀ ℕ) a = m a - 1 := by
        simp [Finsupp.tsub_apply, Finsupp.single_eq_same]
      have hiff : k ≤ (m - Finsupp.single a 1 : τ →₀ ℕ) a ↔ k + 1 ≤ m a := by omega
      have hsub_eq :
          m - Finsupp.single a 1 - Finsupp.single a k = m - Finsupp.single a (k + 1) := by
        ext x
        simp only [Finsupp.tsub_apply, Finsupp.single_apply]
        split_ifs <;> omega
      simp only [hiff, hsub_eq]
    · have hma0 : m a = 0 := Finsupp.notMem_support_iff.mp h1
      have hnot : ¬ k + 1 ≤ m a := by omega
      simp only [h1, hnot, ↓reduceIte]

private lemma coeff_rename_subtype_eq_zero {τ : Type*} {s : Finset τ} {a : τ} (ha : a ∉ s)
    (P : MvPolynomial s ℚ) {m : τ →₀ ℕ} (hma : m a ≠ 0) :
    (MvPolynomial.rename Subtype.val P).coeff m = 0 := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [MvPolynomial.rename_monomial, MvPolynomial.coeff_monomial]
    have hne : d.mapDomain Subtype.val ≠ m := fun heq ↦ by
      have h0 : d.mapDomain Subtype.val a = 0 := by
        rw [Finsupp.mapDomain_of_notMem_range]
        rintro ⟨⟨x, hx⟩, rfl⟩
        exact ha hx
      exact hma (heq ▸ h0)
    exact ite_eq_right hne.symm
  | add P₁ P₂ h₁ h₂ =>
    rw [map_add, AddMonoidAlgebra.coeff_add, add_apply, h₁, h₂, add_zero]

private lemma transcendental_of_algebraicIndependent_notMem {τ : Type*}
    {y : τ → ℝ} (hy : AlgebraicIndependent ℚ y) {s : Finset τ} {a : τ} (ha : a ∉ s) :
    Transcendental (IntermediateField.adjoin ℚ (y '' (s : Set τ))) (y a) := by
  classical
  intro ⟨f, hf_ne, hf_eval⟩
  let K : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ (y '' (s : Set τ))
  have hsub : ∀ x ∈ K, ∃ (P Q : MvPolynomial s ℚ),
      MvPolynomial.aeval (fun i : s ↦ y i.val) Q ≠ 0 ∧
      x * MvPolynomial.aeval (fun i : s ↦ y i.val) Q =
          MvPolynomial.aeval (fun i : s ↦ y i.val) P := by
    let S : Subfield ℝ :=
      { carrier := {x : ℝ | ∃ (P Q : MvPolynomial s ℚ),
          MvPolynomial.aeval (fun i : s ↦ y i.val) Q ≠ 0 ∧
          x * MvPolynomial.aeval (fun i : s ↦ y i.val) Q =
              MvPolynomial.aeval (fun i : s ↦ y i.val) P}
        mul_mem' := fun {u v} ⟨P₁, Q₁, hQ₁, h₁⟩ ⟨P₂, Q₂, hQ₂, h₂⟩ ↦
          ⟨P₁ * P₂, Q₁ * Q₂, by simp [hQ₁, hQ₂], by
            simp only [map_mul]; linear_combination
              v * MvPolynomial.aeval (fun i : s ↦ y i.val) Q₂ * h₁ +
              MvPolynomial.aeval (fun i : s ↦ y i.val) P₁ * h₂⟩
        one_mem' := ⟨1, 1, by simp, by simp⟩
        add_mem' := fun {u v} ⟨P₁, Q₁, hQ₁, h₁⟩ ⟨P₂, Q₂, hQ₂, h₂⟩ ↦
          ⟨P₁ * Q₂ + P₂ * Q₁, Q₁ * Q₂, by simp [hQ₁, hQ₂], by
            simp only [map_add, map_mul]; linear_combination
              MvPolynomial.aeval (fun i : s ↦ y i.val) Q₂ * h₁ +
              MvPolynomial.aeval (fun i : s ↦ y i.val) Q₁ * h₂⟩
        zero_mem' := ⟨0, 1, by simp, by simp⟩
        neg_mem' := fun {u} ⟨P, Q, hQ, h⟩ ↦ ⟨-P, Q, hQ, by simp [← h]⟩
        inv_mem' := fun {u} ⟨P, Q, hQ, h⟩ ↦ by
          by_cases hu : u = 0
          · subst hu; exact ⟨0, 1, by simp, by simp⟩
          · have hP : MvPolynomial.aeval (fun i : s ↦ y i.val) P ≠ 0 := fun h0 ↦ by
              rw [h0] at h; exact hu ((mul_eq_zero.mp h).resolve_right hQ)
            exact ⟨Q, P, hP, by field_simp [hu]; linarith⟩ }
    let S' : IntermediateField ℚ ℝ :=
      { S with algebraMap_mem' := fun r ↦ ⟨MvPolynomial.C r, 1, by simp, by simp⟩ }
    have hle : K ≤ S' := IntermediateField.adjoin_le_iff.mpr (by
      rintro _ ⟨i, hi, rfl⟩
      exact ⟨MvPolynomial.X ⟨i, hi⟩, 1, by simp, by simp⟩)
    exact fun x hx ↦ hle hx
  choose P Q hQ hPQ using fun i : Fin (f.natDegree +
      1) ↦ hsub (f.coeff i.val).val (f.coeff i.val).property
  let D : MvPolynomial s ℚ := ∏ i : Fin (f.natDegree + 1), Q i
  let embed : MvPolynomial s ℚ →ₐ[ℚ] MvPolynomial τ ℚ := MvPolynomial.rename Subtype.val
  let R : MvPolynomial τ ℚ :=
    ∑ i : Fin (f.natDegree + 1),
      embed (P i * ∏ j ∈ Finset.univ.erase i, Q j) * (MvPolynomial.X a) ^ i.val
  have hR_eval : MvPolynomial.aeval y R = 0 := by
    have hmul0 : MvPolynomial.aeval (fun i : s ↦ y i.val) D * Polynomial.aeval (y a) f = 0 := by
      rw [hf_eval, mul_zero]
    rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self f.natDegree), Finset.mul_sum,
      ← Fin.sum_univ_eq_sum_range] at hmul0
    rw [← hmul0, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [map_mul, map_pow, MvPolynomial.aeval_X, embed, MvPolynomial.aeval_rename,
      Algebra.smul_def, IntermediateField.algebraMap_apply]
    have hDsplit : MvPolynomial.aeval (fun j : s ↦ y j.val) D =
        MvPolynomial.aeval (fun j : s ↦ y j.val) (Q i) *
          MvPolynomial.aeval (fun j : s ↦ y j.val) (∏ j ∈ Finset.univ.erase i, Q j) := by
      dsimp only [D]
      rw [← Finset.mul_prod_erase Finset.univ Q (Finset.mem_univ i), map_mul]
    have hci : ((f.coeff i.val : K) : ℝ) * MvPolynomial.aeval (fun j : s ↦ y j.val) (Q i) =
        MvPolynomial.aeval (fun j : s ↦ y j.val) (P i) := hPQ i
    rw [hDsplit]
    change MvPolynomial.aeval (fun j : s ↦ y j.val) (P i) *
        MvPolynomial.aeval (fun j : s ↦ y j.val) (∏ j ∈ Finset.univ.erase i, Q j) * y a ^ i.val =
      MvPolynomial.aeval (fun j : s ↦ y j.val) (Q i) *
        MvPolynomial.aeval (fun j : s ↦ y j.val) (∏ j ∈ Finset.univ.erase i, Q j) *
        (((f.coeff i.val : K) : ℝ) * y a ^ i.val)
    linear_combination (MvPolynomial.aeval (fun j : s ↦ y j.val) (∏ j ∈ Finset.univ.erase i, Q j) *
      y a ^ i.val) * hci.symm
  have hR0 : R = 0 := algebraicIndependent_iff.mp hy R hR_eval
  have hf_lead : f.coeff f.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf_ne
  let iTop : Fin (f.natDegree + 1) := ⟨f.natDegree, Nat.lt_succ_self _⟩
  have hPtop_ne : P iTop ≠ 0 := fun h0 ↦ by
    have h1 := hPQ iTop
    rw [h0, map_zero] at h1
    exact hf_lead (Subtype.ext ((mul_eq_zero.mp h1).resolve_right (hQ iTop)))
  have hterm_ne : P iTop * ∏ j ∈ Finset.univ.erase iTop, Q j ≠ 0 := by
    refine mul_ne_zero hPtop_ne (Finset.prod_ne_zero_iff.mpr fun j _ hQj ↦ ?_)
    exact hQ j (by rw [hQj, map_zero])
  obtain ⟨m, hm⟩ : ∃ m : s →₀ ℕ,
      (P iTop * ∏ j ∈ Finset.univ.erase iTop, Q j).coeff m ≠ 0 := by
    by_contra! hall
    exact hterm_ne (MvPolynomial.ext _ _ fun m ↦ by
      rw [AddMonoidAlgebra.coeff_zero, zero_apply]; exact hall m)
  let m' : τ →₀ ℕ := m.mapDomain Subtype.val + Finsupp.single a f.natDegree
  have hm'_a : m' a = f.natDegree := by
    simp only [m', add_apply, Finsupp.single_eq_same]
    have h0 : m.mapDomain Subtype.val a = 0 := by
      rw [Finsupp.mapDomain_of_notMem_range]
      rintro ⟨⟨x, hx⟩, rfl⟩
      exact ha hx
    omega
  have hcoeff0 : R.coeff m' = 0 := by
    rw [hR0, AddMonoidAlgebra.coeff_zero, zero_apply]
  rw [MvPolynomial.coeff_sum] at hcoeff0
  have hterm_eq : ∀ i : Fin (f.natDegree + 1),
      (embed (P i * ∏ j ∈ Finset.univ.erase i, Q j) * (MvPolynomial.X a) ^ i.val).coeff m' =
      if i = iTop then (P iTop * ∏ j ∈ Finset.univ.erase iTop, Q j).coeff m else 0 := by
    intro i
    rw [coeff_mul_X_pow_eq]
    by_cases hle : i.val ≤ m' a
    · simp only [hle, ↓reduceIte]
      by_cases hi : i = iTop
      · subst hi
        simp only [↓reduceIte]
        have hsub_eq : m' - Finsupp.single a iTop.val = m.mapDomain Subtype.val := by
          ext x
          simp only [m', iTop, Finsupp.tsub_apply, add_apply, Finsupp.single_apply]
          split_ifs <;> omega
        rw [hsub_eq]
        exact MvPolynomial.coeff_rename_mapDomain Subtype.val Subtype.val_injective _ _
      · simp only [hi, ↓reduceIte]
        have hlt : i.val < f.natDegree := Nat.lt_of_le_of_ne (by omega) (fun h ↦ hi (Fin.ext h))
        have hpos : (m' - Finsupp.single a i.val : τ →₀ ℕ) a ≠ 0 := by
          simp only [Finsupp.tsub_apply, Finsupp.single_eq_same, hm'_a]
          omega
        exact coeff_rename_subtype_eq_zero ha _ hpos
    · omega
  simp_rw [hterm_eq] at hcoeff0
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hcoeff0
  exact hm hcoeff0

private lemma exists_derivation_on_algebraicIndependent {τ : Type*} [DecidableEq τ]
    {y : τ → ℝ} (hy : AlgebraicIndependent ℚ y) (s : Finset τ) (i₀ : τ) :
    ∃ D : Derivation ℚ (IntermediateField.adjoin ℚ (y '' (s : Set τ))) ℝ,
      ∀ (i : τ) (hi : i ∈ s),
        D ⟨y i, IntermediateField.subset_adjoin _ _ ⟨i, hi, rfl⟩⟩ =
          if i = i₀ then 1 else 0 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, fun i hi ↦ (Finset.notMem_empty i hi).elim⟩
  | @insert a s ha ih =>
    obtain ⟨D, hD⟩ := ih
    let K := IntermediateField.adjoin ℚ (y '' (s : Set τ))
    have htrans : Transcendental K (y a) := transcendental_of_algebraicIndependent_notMem hy ha
    obtain ⟨D', hD'K, hD'a⟩ :=
      exists_derivation_extend_transcendental D htrans (if a = i₀ then 1 else 0)
    have hKeq : (IntermediateField.adjoin (↥K) ({y a} : Set ℝ)).restrictScalars ℚ =
        IntermediateField.adjoin ℚ (y '' ((insert a s : Finset τ) : Set τ)) := by
      rw [Finset.coe_insert, Set.image_insert_eq, Set.insert_eq, Set.union_comm,
        ← IntermediateField.adjoin_adjoin_left]
    let e : (IntermediateField.adjoin ℚ (y '' ((insert a s : Finset τ) : Set τ))) ≃ₐ[ℚ]
        (IntermediateField.adjoin (↥K) ({y a} : Set ℝ)).restrictScalars ℚ :=
      IntermediateField.equivOfEq hKeq.symm
    let D'' : Derivation ℚ
        (IntermediateField.adjoin ℚ (y '' ((insert a s : Finset τ) : Set τ))) ℝ :=
      { toFun := fun x ↦ D' (e x)
        map_add' := fun x₁ x₂ ↦ by simp [map_add]
        map_smul' := fun r x ↦ by
          have h1 : e (r • x) = r • e x := e.toLinearMap.map_smul r x
          have h2 : D' (r • e x) = r • D' (e x) := D'.toLinearMap.map_smul r (e x)
          exact (congrArg D' h1).trans h2
        map_one_eq_zero' := by simp [Derivation.map_one_eq_zero]
        leibniz' := fun x₁ x₂ ↦ by
          change D' (e (x₁ * x₂)) = x₁ • D' (e x₂) + x₂ • D' (e x₁)
          rw [map_mul, Derivation.leibniz]
          rfl }
    refine ⟨D'', fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact hD'a
    · exact (hD'K ⟨y i, IntermediateField.subset_adjoin _ _ ⟨i, his, rfl⟩⟩).trans (hD i his)

/-- **Algebraic Generic Regular Value Theorem**: let $F \colon \tau \to \mathbb{Q}[X_\sigma]$ be a
finite family of rational polynomials whose Jacobian matrix at a $\mathbb{Q}$-generic point
$p \colon \sigma \to \mathbb{R}$ has linearly independent rows. Then at **every** point
$q \colon \sigma \to \mathbb{R}$ with $F(q) = F(p)$, the Jacobian matrix $DF(q)$ also has linearly
independent rows. -/
theorem generic_jacobian_linearIndependent_rows
    {σ τ : Type*} [Finite σ] [Finite τ]
    (F : τ → MvPolynomial σ ℚ) {p q : σ → ℝ} (hp : AlgebraicIndependent ℚ p)
    (hJ : LinearIndependent ℝ
      (Matrix.of fun (i : τ) (j : σ) ↦ MvPolynomial.aeval p (MvPolynomial.pderiv j (F i))).row)
    (hFp : ∀ i : τ, MvPolynomial.aeval q (F i) = MvPolynomial.aeval p (F i)) :
    LinearIndependent ℝ
      (Matrix.of fun (i : τ) (j : σ) ↦ MvPolynomial.aeval q (MvPolynomial.pderiv j (F i))).row := by
  classical
  cases nonempty_fintype σ
  cases nonempty_fintype τ
  have hy_indep : AlgebraicIndependent ℚ (fun i : τ ↦ MvPolynomial.aeval p (F i)) :=
    algebraicIndependent_aeval_of_jacobian_linearIndependent F hp hJ
  let Jq : Matrix τ σ ℝ :=
    Matrix.of fun (i : τ) (j : σ) ↦ MvPolynomial.aeval q (MvPolynomial.pderiv j (F i))
  have hcol : ∀ i₀ : τ, ∃ r : σ → ℝ, Jq *ᵥ r = Pi.single i₀ 1 := fun i₀ ↦ by
    obtain ⟨D₀, hD₀⟩ := exists_derivation_on_algebraicIndependent hy_indep Finset.univ i₀
    obtain ⟨L, hKL, D, hqL, hDK⟩ :=
      exists_derivation_extend_finset D₀ (Finset.univ.image q)
    let qL : σ → L := fun j ↦ ⟨q j, hqL (q j) (Finset.mem_image_of_mem q (Finset.mem_univ j))⟩
    refine ⟨fun j ↦ D (qL j), funext fun i ↦ ?_⟩
    have hFi_eq : MvPolynomial.aeval qL (F i) =
        ⟨MvPolynomial.aeval p (F i), hKL (IntermediateField.subset_adjoin _ _
          ⟨i, Finset.mem_univ i, rfl⟩)⟩ := by
      apply Subtype.ext
      rw [aeval_coe_intermediateField]
      exact hFp i
    have hchain := Derivation.map_aeval_eq_sum D qL (F i)
    rw [hFi_eq, hDK ⟨MvPolynomial.aeval p (F i), IntermediateField.subset_adjoin _ _
      ⟨i, Finset.mem_univ i, rfl⟩⟩, hD₀ i (Finset.mem_univ i)] at hchain
    simp_rw [Algebra.smul_def, IntermediateField.algebraMap_apply,
      aeval_coe_intermediateField] at hchain
    simpa [Matrix.mulVec, dotProduct, Jq, qL, Pi.single_apply, eq_comm] using hchain.symm
  choose R hR using hcol
  rw [Fintype.linearIndependent_iff]
  intro c hc i₀
  have hdot : c ⬝ᵥ (Jq *ᵥ R i₀) = 0 := by
    rw [Matrix.dotProduct_mulVec]
    have h0 : c ᵥ* Jq = 0 := funext fun j ↦ by
      simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.row_apply, Jq] using congr_fun hc j
    rw [h0, zero_dotProduct]
  rw [hR i₀] at hdot
  simpa [dotProduct, Pi.single_apply] using hdot

end GenericRegularValue

section AlgebraicLocalUniqueness

private lemma exists_mvPolynomial_relation_of_card_lt {σ : Type*} [Finite σ]
    (F : σ → MvPolynomial σ ℚ) (g : MvPolynomial σ ℚ) :
    ∃ Q : MvPolynomial (Option σ) ℚ, Q ≠ 0 ∧ MvPolynomial.aeval (Option.rec g F) Q = 0 := by
  classical
  cases nonempty_fintype σ
  let H : Option σ → MvPolynomial σ ℚ := Option.rec g F
  let n : ℕ := Fintype.card σ
  let d : ℕ := 1 + Finset.univ.sup (fun x : Option σ ↦ (H x).totalDegree)
  have hd_pos : 0 < d := by dsimp only [d]; omega
  have hdeg_le : ∀ x : Option σ, (H x).totalDegree ≤ d := fun x ↦ by
    have hle : (H x).totalDegree ≤ Finset.univ.sup (fun y : Option σ ↦ (H y).totalDegree) :=
      Finset.le_sup (f := fun y : Option σ ↦ (H y).totalDegree) (Finset.mem_univ x)
    dsimp only [d]; omega
  let M : ℕ := ((n + 1) * d) ^ n + 1
  have hM_pos : 0 < M := by dsimp only [M]; omega
  let K : ℕ := (n + 1) * d * M
  have hK_lt : K ^ n < M ^ (n + 1) := by
    have hpow : K ^ n = ((n + 1) * d) ^ n * M ^ n := by
      dsimp only [K]; rw [mul_pow]
    rw [hpow, pow_succ']
    exact Nat.mul_lt_mul_of_pos_right (by dsimp only [M]; omega) (Nat.pow_pos hM_pos)
  let A := Option σ → Fin M
  let B := σ → Fin K
  have hcard_lt : Fintype.card B < Fintype.card A := by
    simp only [A, B, Fintype.card_fun, Fintype.card_fin, Fintype.card_option]
    exact hK_lt
  let monom : A → MvPolynomial σ ℚ := fun e ↦ ∏ x : Option σ, (H x) ^ (e x).val
  have hmonom_deg : ∀ e : A, (monom e).totalDegree < K := fun e ↦ by
    have h1 : (monom e).totalDegree ≤ ∑ x : Option σ, ((H x) ^ (e x).val).totalDegree :=
      MvPolynomial.totalDegree_finsetProd _ _
    have h2 : ∑ x : Option σ, ((H x) ^ (e x).val).totalDegree ≤
        ∑ x : Option σ, (e x).val * (H x).totalDegree :=
      Finset.sum_le_sum fun x _ ↦ MvPolynomial.totalDegree_pow _ _
    have h3 : ∑ x : Option σ, (e x).val * (H x).totalDegree ≤ ∑ _x : Option σ, (M - 1) * d := by
      refine Finset.sum_le_sum fun x _ ↦ Nat.mul_le_mul ?_ (hdeg_le x)
      have := (e x).isLt; omega
    have h4 : ∑ _x : Option σ, (M - 1) * d = (n + 1) * ((M - 1) * d) := by
      simp [n]
    have h5 : (n + 1) * ((M - 1) * d) < K := by
      dsimp only [K]
      have h1' : (M - 1) < M := by omega
      have h2' : (n + 1) * d > 0 := Nat.mul_pos (Nat.succ_pos n) hd_pos
      calc (n + 1) * ((M - 1) * d) = (n + 1) * d * (M - 1) := by ring
        _ < (n + 1) * d * M := Nat.mul_lt_mul_of_pos_left h1' h2'
    omega
  let toFinsuppB : B → (σ →₀ ℕ) := fun b ↦ Finsupp.equivFunOnFinite.symm (fun j ↦ (b j).val)
  let T : (A → ℚ) →ₗ[ℚ] (B → ℚ) :=
    { toFun := fun c b ↦ (∑ e : A, c e • monom e).coeff (toFinsuppB b)
      map_add' := fun c₁ c₂ ↦ funext fun b ↦ by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, AddMonoidAlgebra.coeff_add,
          add_apply]
      map_smul' := fun r c ↦ funext fun b ↦ by
        simp only [Pi.smul_apply, smul_assoc, ← Finset.smul_sum, AddMonoidAlgebra.coeff_smul,
          smul_apply, RingHom.id_apply] }
  have hnot_inj : ¬ Function.Injective T := fun hinj ↦ by
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at hle
    omega
  have hker_ne : LinearMap.ker T ≠ ⊥ := fun hbot ↦
    hnot_inj (LinearMap.ker_eq_bot.mp hbot)
  obtain ⟨c, hc_ker, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hsum_zero : ∑ e : A, c e • monom e = 0 := by
    ext m
    rw [AddMonoidAlgebra.coeff_zero, zero_apply]
    by_cases hm : ∀ j : σ, m j < K
    · let b : B := fun j ↦ ⟨m j, hm j⟩
      have hbm : toFinsuppB b = m := by
        ext j; simp [toFinsuppB, b]
      rw [← hbm]
      exact congr_fun (LinearMap.mem_ker.mp hc_ker) b
    · push Not at hm
      obtain ⟨j, hj⟩ := hm
      rw [MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      rw [AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul]
      have h0 : (monom e).coeff m = 0 := by
        by_contra hne
        have hmem : m ∈ (monom e).support := MvPolynomial.mem_support_iff.mpr hne
        have hle1 : m j ≤ m.sum (fun _ k ↦ k) := by
          by_cases hmj : j ∈ m.support
          · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmj
          · rw [Finsupp.notMem_support_iff.mp hmj]; exact Nat.zero_le _
        have hle2 : m.sum (fun _ k ↦ k) ≤ (monom e).totalDegree :=
          MvPolynomial.le_totalDegree hmem
        have hlt := hmonom_deg e
        omega
      rw [h0, mul_zero]
  let toFinsuppA : A → (Option σ →₀ ℕ) := fun e ↦ Finsupp.equivFunOnFinite.symm (fun x ↦ (e x).val)
  have htoFinsuppA_inj : Function.Injective toFinsuppA := fun e₁ e₂ h ↦ funext fun x ↦
    Fin.ext (by simpa [toFinsuppA] using DFunLike.congr_fun h x)
  let Q : MvPolynomial (Option σ) ℚ :=
    ∑ e : A, MvPolynomial.monomial (toFinsuppA e) (c e)
  refine ⟨Q, ?_, ?_⟩
  · intro hQ0
    have ⟨e₀, he₀⟩ : ∃ e₀ : A, c e₀ ≠ 0 := Function.ne_iff.mp hc_ne
    have hcoeff := congrArg (fun P : MvPolynomial (Option σ) ℚ ↦ P.coeff (toFinsuppA e₀)) hQ0
    simp only [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, AddMonoidAlgebra.coeff_zero,
      zero_apply] at hcoeff
    rw [Finset.sum_eq_single e₀] at hcoeff
    · simp only [↓reduceIte] at hcoeff; exact he₀ hcoeff
    · intro e _ he
      have hne : toFinsuppA e ≠ toFinsuppA e₀ := fun heq ↦ he (htoFinsuppA_inj heq)
      exact ite_eq_right hne.symm
    · intro h; exact (h (Finset.mem_univ e₀)).elim
  · simp only [Q, map_sum, MvPolynomial.aeval_monomial]
    rw [← hsum_zero]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [← Algebra.smul_def]
    congr 1
    rw [Finsupp.prod, Finset.prod_subset (Finset.subset_univ _)]
    · refine Finset.prod_congr rfl fun x _ ↦ ?_
      simp [toFinsuppA, H]
    · intro x _ hx
      rw [Finsupp.notMem_support_iff.mp hx, pow_zero]

private lemma eval₂_aeval_optionEquivLeft {σ : Type*}
    (F : σ → MvPolynomial σ ℚ) (g : MvPolynomial σ ℚ) (Q : MvPolynomial (Option σ) ℚ) :
    (MvPolynomial.optionEquivLeft ℚ σ Q).eval₂ (MvPolynomial.aeval F).toRingHom g =
      MvPolynomial.aeval (Option.rec g F) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    simp [MvPolynomial.optionEquivLeft_C, Polynomial.eval₂_C]
  | add P₁ P₂ h₁ h₂ =>
    rw [map_add, Polynomial.eval₂_add, h₁, h₂, map_add]
  | mul_X P x hP =>
    cases x with
    | none =>
      rw [map_mul, MvPolynomial.optionEquivLeft_X_none, Polynomial.eval₂_mul, Polynomial.eval₂_X,
        hP, map_mul, MvPolynomial.aeval_X]
    | some i =>
      rw [map_mul, MvPolynomial.optionEquivLeft_X_some, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        hP, map_mul, MvPolynomial.aeval_X]
      simp

private lemma continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [heq]
    exact Continuous.add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Local Algebraic Relation Uniqueness**: if $F \colon \sigma \to \mathbb{Q}[X_\sigma]$ has
algebraically independent values at a $\mathbb{Q}$-generic point $p \colon \sigma \to \mathbb{R}$,
$g \in \mathbb{Q}[X_\sigma]$, and $\Psi$ is continuous at $p$ with $F(\Psi(r)) = F(r)$ near $p$
and $g(\Psi(p)) = g(p)$, then $g(\Psi(r)) = g(r)$ near $p$. -/
theorem eventually_eq_of_algebraic_dependence_at_generic
    {σ : Type*} [Finite σ]
    (F : σ → MvPolynomial σ ℚ) (g : MvPolynomial σ ℚ) {p : σ → ℝ}
    (hp : AlgebraicIndependent ℚ p)
    (hFp_indep : AlgebraicIndependent ℚ (fun i : σ ↦ MvPolynomial.aeval p (F i)))
    {Ψ : (σ → ℝ) → (σ → ℝ)} (hΨ_cont : ContinuousAt Ψ p)
    (hΨ_F : ∀ᶠ r in nhds p, ∀ i : σ, MvPolynomial.aeval (Ψ r) (F i) = MvPolynomial.aeval r (F i))
    (hΨ_gp : MvPolynomial.aeval (Ψ p) g = MvPolynomial.aeval p g) :
    ∀ᶠ r in nhds p, MvPolynomial.aeval (Ψ r) g = MvPolynomial.aeval r g := by
  classical
  cases nonempty_fintype σ
  obtain ⟨Q, hQ_ne, hQ_zero⟩ := exists_mvPolynomial_relation_of_card_lt F g
  let P₀ : Polynomial (MvPolynomial σ ℚ) := MvPolynomial.optionEquivLeft ℚ σ Q
  have hP₀_ne : P₀ ≠ 0 := by
    intro h0
    exact hQ_ne ((MvPolynomial.optionEquivLeft ℚ σ).injective (by simpa [P₀] using h0))
  have hP₀_eval : P₀.eval₂ (MvPolynomial.aeval F).toRingHom g = 0 := by
    rw [eval₂_aeval_optionEquivLeft, hQ_zero]
  let S : ℕ → Prop := fun k ↦
    ∃ P : Polynomial (MvPolynomial σ ℚ),
      P ≠ 0 ∧ P.natDegree = k ∧ P.eval₂ (MvPolynomial.aeval F).toRingHom g = 0
  have hS : ∃ k, S k := ⟨P₀.natDegree, P₀, hP₀_ne, rfl, hP₀_eval⟩
  let kmin := Nat.find hS
  obtain ⟨P, hP_ne, hP_deg, hP_eval⟩ := Nat.find_spec hS
  have hkmin_pos : 0 < kmin := by
    by_contra hk0
    have hdeg0 : P.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0] at hP_ne hP_eval
    have hc_ne : P.coeff 0 ≠ 0 := fun h0 ↦ hP_ne (by rw [h0, map_zero])
    rw [Polynomial.eval₂_C] at hP_eval
    have hzero : MvPolynomial.aeval (fun i : σ ↦ MvPolynomial.aeval p (F i)) (P.coeff 0) = 0 := by
      rw [← MvPolynomial.comp_aeval_apply F (MvPolynomial.aeval p),
        show MvPolynomial.aeval F (P.coeff 0) = 0 from hP_eval, map_zero]
    exact hc_ne (algebraicIndependent_iff.mp hFp_indep (P.coeff 0) hzero)
  have hPderiv_ne : P.derivative ≠ 0 := by
    intro h0
    have hc := congrArg (fun R : Polynomial (MvPolynomial σ ℚ) ↦ R.coeff (P.natDegree - 1)) h0
    rw [Polynomial.coeff_derivative, Polynomial.coeff_zero,
      show P.natDegree - 1 + 1 = P.natDegree by omega] at hc
    have hcast : ((P.natDegree - 1 : ℕ) : MvPolynomial σ ℚ) + 1 =
        (P.natDegree : MvPolynomial σ ℚ) := by
      have h := congrArg (Nat.cast (R := MvPolynomial σ ℚ))
        (show P.natDegree - 1 + 1 = P.natDegree by omega)
      simpa only [Nat.cast_add, Nat.cast_one] using h
    rw [hcast] at hc
    have hlead : P.coeff P.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
    have hnat : (P.natDegree : MvPolynomial σ ℚ) ≠ 0 := by
      rw [show (P.natDegree : MvPolynomial σ ℚ) = MvPolynomial.C (P.natDegree : ℚ) by simp]
      intro hC0
      have hq0 : (P.natDegree : ℚ) = 0 := MvPolynomial.C_injective σ ℚ (by simpa using hC0)
      have hn0 : P.natDegree = 0 := Nat.cast_eq_zero.mp hq0
      omega
    exact (mul_eq_zero.mp hc).elim hlead hnat
  have hPderiv_lt : P.derivative.natDegree < kmin := by
    dsimp only [kmin]
    rw [← hP_deg]
    exact Polynomial.natDegree_derivative_lt (by omega)
  have hPderiv_eval_ne : P.derivative.eval₂ (MvPolynomial.aeval F).toRingHom g ≠ 0 := by
    intro h0
    exact Nat.find_min hS hPderiv_lt ⟨P.derivative, hPderiv_ne, rfl, h0⟩
  have hderiv_p_ne :
      MvPolynomial.aeval p (P.derivative.eval₂ (MvPolynomial.aeval F).toRingHom g) ≠ 0 := by
    intro h0
    exact hPderiv_eval_ne (algebraicIndependent_iff.mp hp _ h0)
  let φ : (σ → ℝ) → Polynomial ℝ := fun r ↦
    P.map (MvPolynomial.aeval (fun i : σ ↦ MvPolynomial.aeval r (F i))).toRingHom
  have hφ_eval : ∀ r : σ → ℝ, (φ r).eval (MvPolynomial.aeval r g) = 0 := fun r ↦ by
    dsimp only [φ]
    rw [Polynomial.eval_map]
    have hhom : (MvPolynomial.aeval (R := ℚ) r).toRingHom.comp
          (MvPolynomial.aeval (R := ℚ) F).toRingHom =
        (MvPolynomial.aeval (R := ℚ) (fun i : σ ↦ MvPolynomial.aeval r (F i))).toRingHom :=
      RingHom.ext fun p ↦ MvPolynomial.comp_aeval_apply F (MvPolynomial.aeval r) p
    rw [← hhom]
    have hhom_eval := Polynomial.hom_eval₂ P (MvPolynomial.aeval (R := ℚ) F).toRingHom
      (MvPolynomial.aeval (R := ℚ) r).toRingHom g
    rw [hP_eval, map_zero] at hhom_eval
    exact hhom_eval.symm
  have hφ_deriv : ∀ (r : σ → ℝ) (t : ℝ),
      (φ r).derivative.eval t =
        ∑ k ∈ P.derivative.support,
          MvPolynomial.aeval r (MvPolynomial.aeval F (P.derivative.coeff k)) * t ^ k := by
    intro r t
    dsimp only [φ]
    rw [Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [MvPolynomial.comp_aeval_apply]
  have hderiv_at_p :
      (φ p).derivative.eval (MvPolynomial.aeval p g) ≠ 0 := by
    rw [hφ_deriv]
    have heq : ∑ k ∈ P.derivative.support,
        MvPolynomial.aeval p (MvPolynomial.aeval F (P.derivative.coeff k)) *
          (MvPolynomial.aeval p g) ^ k =
        MvPolynomial.aeval p (P.derivative.eval₂ (MvPolynomial.aeval F).toRingHom g) := by
      rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by simp
    rw [heq]
    exact hderiv_p_ne
  let Dmap : (σ → ℝ) × ℝ → ℝ := fun rt ↦ (φ rt.1).derivative.eval rt.2
  have hDmap_cont : Continuous Dmap := by
    have heq : Dmap = fun rt ↦ ∑ k ∈ P.derivative.support,
        MvPolynomial.aeval rt.1 (MvPolynomial.aeval F (P.derivative.coeff k)) * rt.2 ^ k := by
      funext rt; exact hφ_deriv rt.1 rt.2
    rw [heq]
    refine continuous_finset_sum_real _ _ fun k _ ↦ ?_
    exact Continuous.mul ((MvPolynomial.continuous_aeval _).comp continuous_fst)
      (continuous_snd.pow k)
  have hnhds : {rt : (σ → ℝ) × ℝ | Dmap rt ≠ 0} ∈ nhds (p, MvPolynomial.aeval p g) :=
    (isOpen_ne.preimage hDmap_cont).mem_nhds hderiv_at_p
  rw [nhds_prod_eq] at hnhds
  obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.mp hnhds
  obtain ⟨δ, hδ_pos, hball_V⟩ := Metric.mem_nhds_iff.mp hV
  have hg_cont : Continuous (fun r : σ → ℝ ↦ MvPolynomial.aeval r g) :=
    MvPolynomial.continuous_aeval g
  have hgr_ball : ∀ᶠ r in nhds p, MvPolynomial.aeval r g ∈ Metric.ball (MvPolynomial.aeval p g) δ :=
    hg_cont.continuousAt.eventually (Metric.ball_mem_nhds _ hδ_pos)
  have hgΨ_ball : ∀ᶠ r in nhds p,
      MvPolynomial.aeval (Ψ r) g ∈ Metric.ball (MvPolynomial.aeval p g) δ := by
    have hcomp : ContinuousAt (fun r ↦ MvPolynomial.aeval (Ψ r) g) p :=
      hg_cont.continuousAt.comp hΨ_cont
    rw [← hΨ_gp]
    exact hcomp.eventually (Metric.ball_mem_nhds _ hδ_pos)
  filter_upwards [hU, hΨ_F, hgr_ball, hgΨ_ball] with r hrU hrF hgr hgrΨ
  have hφ_eq : φ (Ψ r) = φ r := by
    dsimp only [φ]
    congr 1
    apply MvPolynomial.ringHom_ext
    · intro a; simp
    · intro i; simp [hrF i]
  have hr1 : (φ r).eval (MvPolynomial.aeval r g) = 0 := hφ_eval r
  have hr2 : (φ r).eval (MvPolynomial.aeval (Ψ r) g) = 0 := by
    rw [← hφ_eq]; exact hφ_eval (Ψ r)
  by_contra hne
  have hrolle : ∀ a b : ℝ, a < b → a ∈ Metric.ball (MvPolynomial.aeval p g) δ →
      b ∈ Metric.ball (MvPolynomial.aeval p g) δ →
      (φ r).eval a = (φ r).eval b → False := fun a b hab ha hb hfab ↦ by
    obtain ⟨c, hc, hderiv0⟩ := exists_hasDerivAt_eq_zero hab
      (fun x _ ↦ ((φ r).hasDerivAt x).continuousAt.continuousWithinAt) hfab
      (fun x _ ↦ (φ r).hasDerivAt x)
    have hc_ball : c ∈ Metric.ball (MvPolynomial.aeval p g) δ := by
      rw [Metric.mem_ball, Real.dist_eq] at ha hb ⊢
      rw [abs_lt] at ha hb ⊢
      constructor <;> linarith [hc.1, hc.2]
    have hne0 : Dmap (r, c) ≠ 0 := hUV (Set.mk_mem_prod hrU (hball_V hc_ball))
    exact hne0 hderiv0
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hrolle _ _ hlt hgrΨ hgr (hr2.trans hr1.symm)
  · exact hrolle _ _ hgt hgr hgrΨ (hr1.trans hr2.symm)

end AlgebraicLocalUniqueness

end EuclideanGeometry
