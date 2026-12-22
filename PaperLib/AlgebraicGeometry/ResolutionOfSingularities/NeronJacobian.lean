/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.NeronSmooth
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Jacobian Clearing and Unified Elkik Lifting Core

This module provides the polynomial and Jacobian machinery underlying the Elkik lifting core
for Néron–Popescu general desingularization: explicit quadratic multivariate Taylor expansions,
unpacking standard smooth algebras into concrete `Fin`-indexed presentations with Jacobian
right inverses, and denominator clearing from a principal localization to a global finitely
presented presentation.

## Main declarations

* `Algebra.exists_mvPolynomial_taylor_quad`: explicit quadratic multivariate Taylor expansion for
  `p(a + t · v)` over any commutative ring.
* `Algebra.mvPolynomial_eval₂_sub_mem_ideal`: polynomial evaluation `MvPolynomial.eval₂` preserves
  congruence modulo an ideal.
* `Algebra.exists_mvPolynomial_eval_add_mul`: first-order congruence of `p(a + t · v)` with `p(a)`
  modulo `t`.
* `Algebra.smooth_localizationAway_det`: localizing `A[X₁,…,Xₙ] ⧸ (f₁,…,fₘ)` away from a maximal
  `m × m` Jacobian minor is smooth over `A`.
* `Algebra.exists_standardSmooth_presentation`: unpacks an `IsStandardSmooth` algebra into a
  concrete `Fin m`-relation presentation with an invertible Jacobian minor modulo `(f)`.
* `Algebra.exists_jacobian_right_inv_of_unit_det`: builds an `n × m` matrix `H` with
  `J_f · H ≡ h · I_m (mod (f))` from `u · det J[:, col] ≡ h (mod (f))`.
* `Algebra.exists_denominator_cleared_presentation`: turns a smooth factorization of `B → R_s`
  into a global finitely presented algebra `D = A[X] ⧸ (f, g)` factoring `B → R` with `h ∈ A[X]`
  mapping to `s^L`, a Jacobian right inverse modulo `(f)`, `h · g_l ∈ (f)`, and `D_h` smooth.
-/

public section

open MvPolynomial

universe u

namespace Algebra

/-! ### 1. Multivariate Taylor Expansion and Congruence Helpers -/

section Taylor

/-- Explicit quadratic Taylor expansion for `p(a + t · v)` in any commutative ring `R`. -/
theorem exists_mvPolynomial_taylor_quad {R : Type*} [CommRing R] {n : ℕ}
    (p : MvPolynomial (Fin n) R) (a v : Fin n → R) (t : R) :
    ∃ q : R, MvPolynomial.eval (fun k ↦ a k + t * v k) p =
      MvPolynomial.eval a p +
        t * (∑ k : Fin n, MvPolynomial.eval a (MvPolynomial.pderiv k p) * v k) +
        t ^ 2 * q := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    refine ⟨0, ?_⟩
    simp
  | add p₁ p₂ h₁ h₂ =>
    obtain ⟨q₁, hq₁⟩ := h₁
    obtain ⟨q₂, hq₂⟩ := h₂
    refine ⟨q₁ + q₂, ?_⟩
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    rw [hq₁, hq₂]
    ring
  | mul_X p j hp =>
    obtain ⟨q, hq⟩ := hp
    let A := MvPolynomial.eval a p
    let B := ∑ k : Fin n, MvPolynomial.eval a (MvPolynomial.pderiv k p) * v k
    refine ⟨B * v j + a j * q + t * v j * q, ?_⟩
    have hsum : ∑ k : Fin n, MvPolynomial.eval a (MvPolynomial.pderiv k (p * X j)) * v k =
        A * v j + B * a j := by
      have hterm (k : Fin n) :
          MvPolynomial.eval a (MvPolynomial.pderiv k (p * X j)) * v k =
            (MvPolynomial.eval a (MvPolynomial.pderiv k p) * v k) * a j +
              (if k = j then A * v j else 0) := by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
          MvPolynomial.eval_X, MvPolynomial.pderiv_X]
        by_cases hkj : k = j
        · subst hkj
          simp [A]; ring
        · simp [hkj]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      ring
    rw [map_mul, MvPolynomial.eval_X, map_mul, MvPolynomial.eval_X, hq, hsum]
    dsimp only [A, B]
    ring

/-- If two tuples `a, b : ι → R` agree modulo an ideal `I` of `R`, then `MvPolynomial.eval₂ f a p`
and `MvPolynomial.eval₂ f b p` agree modulo `I`. -/
theorem mvPolynomial_eval₂_sub_mem_ideal {A R : Type*} [CommRing A] [CommRing R]
    {ι : Type*} (f : A →+* R) (I : Ideal R) (p : MvPolynomial ι A) {a b : ι → R}
    (hab : ∀ k, a k - b k ∈ I) :
    MvPolynomial.eval₂ f a p - MvPolynomial.eval₂ f b p ∈ I := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    simp
  | add p₁ p₂ h₁ h₂ =>
    rw [MvPolynomial.eval₂_add, MvPolynomial.eval₂_add]
    have : MvPolynomial.eval₂ f a p₁ + MvPolynomial.eval₂ f a p₂ -
        (MvPolynomial.eval₂ f b p₁ + MvPolynomial.eval₂ f b p₂) =
        (MvPolynomial.eval₂ f a p₁ - MvPolynomial.eval₂ f b p₁) +
          (MvPolynomial.eval₂ f a p₂ - MvPolynomial.eval₂ f b p₂) := by ring
    rw [this]
    exact I.add_mem h₁ h₂
  | mul_X p j hp =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X,
      MvPolynomial.eval₂_X]
    have : MvPolynomial.eval₂ f a p * a j - MvPolynomial.eval₂ f b p * b j =
        (MvPolynomial.eval₂ f a p - MvPolynomial.eval₂ f b p) * a j +
          MvPolynomial.eval₂ f b p * (a j - b j) := by ring
    rw [this]
    exact I.add_mem (I.mul_mem_right _ hp) (I.mul_mem_left _ (hab j))

/-- Evaluating a polynomial at `a + t · v` agrees with `eval a` modulo `t`. -/
theorem exists_mvPolynomial_eval_add_mul {R : Type*} [CommRing R] {n : ℕ}
    (p : MvPolynomial (Fin n) R) (a v : Fin n → R) (t : R) :
    ∃ q : R, MvPolynomial.eval (fun k ↦ a k + t * v k) p = MvPolynomial.eval a p + t * q := by
  obtain ⟨q₂, hq₂⟩ := exists_mvPolynomial_taylor_quad p a v t
  refine ⟨(∑ k : Fin n, MvPolynomial.eval a (MvPolynomial.pderiv k p) * v k) + t * q₂, ?_⟩
  rw [hq₂]; ring

end Taylor

/-! ### 2. Standard Smooth Presentations and Jacobian Right Inverses -/

section StandardSmooth

/-- Localizing `A[X₁,…,Xₙ] ⧸ (f₁,…,fₘ)` away from the `m × m` Jacobian minor selected by an
injective column map `col : Fin m → Fin n` is smooth over `A`. -/
theorem smooth_localizationAway_det {A : Type u} [CommRing A] {n m : ℕ}
    (f : Fin m → MvPolynomial (Fin n) A) (col : Fin m → Fin n) (hcol : Function.Injective col) :
    Algebra.Smooth A (Localization.Away (Ideal.Quotient.mk (Ideal.span (Set.range f))
      (Matrix.det (Matrix.of fun i j : Fin m ↦ MvPolynomial.pderiv (col j) (f i))))) := by
  classical
  let I : Ideal (MvPolynomial (Fin n) A) := Ideal.span (Set.range f)
  let B := MvPolynomial (Fin n) A ⧸ I
  let Δ : MvPolynomial (Fin n) A :=
    Matrix.det (Matrix.of fun i j : Fin m ↦ MvPolynomial.pderiv (col j) (f i))
  let P := Algebra.PreSubmersivePresentation.naive (v := f) col hcol
  have hP_jac : P.jacobian = Ideal.Quotient.mk I Δ := by
    rw [P.jacobian_eq_jacobiMatrix_det]
    change Ideal.Quotient.mk I P.jacobiMatrix.det = Ideal.Quotient.mk I Δ
    congr 1
    rw [← Matrix.det_transpose]
    congr 1
    ext i j
    simp [P]
  let L := Localization.Away (Ideal.Quotient.mk I Δ)
  have hL : IsLocalization.Away P.jacobian L := by rw [hP_jac]; infer_instance
  have hstd : Algebra.IsStandardSmoothOfRelativeDimension P.dimension A L :=
    P.isStandardSmoothOfRelativeDimension_localizationAway L
  have : Algebra.IsStandardSmooth A L := hstd.isStandardSmooth
  infer_instance

/-- Unpack an `IsStandardSmooth` algebra into a concrete `Fin m`-relation presentation with
an explicit Jacobian minor that is invertible modulo the relations. -/
theorem exists_standardSmooth_presentation {A C : Type u} [CommRing A] [CommRing C]
    [Algebra A C] [Algebra.IsStandardSmooth A C] :
    ∃ (n m : ℕ) (f : Fin m → MvPolynomial (Fin n) A) (col : Fin m → Fin n)
      (u : MvPolynomial (Fin n) A),
      Function.Injective col ∧
      u * Matrix.det (Matrix.of fun i j : Fin m ↦ MvPolynomial.pderiv (col j) (f i)) - 1 ∈
        Ideal.span (Set.range f) ∧
      Nonempty ((MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f)) ≃ₐ[A] C) := by
  classical
  obtain ⟨ι, σ, hσ_fin, hι_fin, ⟨P₀⟩⟩ :=
    Algebra.IsStandardSmooth.out (R := A) (S := C)
  let : Fintype ι := Fintype.ofFinite ι
  let : Fintype σ := Fintype.ofFinite σ
  let n := Fintype.card ι
  let m := Fintype.card σ
  let P := P₀.reindex (Fintype.equivFin ι).symm (Fintype.equivFin σ).symm
  let f : Fin m → MvPolynomial (Fin n) A := P.relation
  let col : Fin m → Fin n := P.map
  have hcol : Function.Injective col := P.map_inj
  let I : Ideal (MvPolynomial (Fin n) A) := Ideal.span (Set.range f)
  have hker : P.ker = I := P.span_range_relation_eq_ker.symm
  let e : (MvPolynomial (Fin n) A ⧸ I) ≃ₐ[A] C :=
    (Ideal.quotientEquivAlgOfEq A hker.symm).trans (P.quotientEquiv.restrictScalars A)
  let Δ : MvPolynomial (Fin n) A :=
    Matrix.det (Matrix.of fun i j : Fin m ↦ MvPolynomial.pderiv (col j) (f i))
  have hΔ_eq : e (Ideal.Quotient.mk I Δ) = P.jacobian := by
    rw [P.jacobian_eq_jacobiMatrix_det]
    have hdet : Δ = P.jacobiMatrix.det := by
      dsimp only [Δ]
      rw [← Matrix.det_transpose]
      congr 1
      ext i j : 1
      simp [P, col, f, Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
    rw [hdet]
    change P.quotientEquiv (Ideal.Quotient.mk P.ker P.jacobiMatrix.det) =
      algebraMap P.Ring C P.jacobiMatrix.det
    rfl
  obtain ⟨v, hv⟩ := P.jacobian_isUnit.exists_left_inv
  obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (e.symm v)
  have hu_e : e (Ideal.Quotient.mk I u) = v := by rw [hu, AlgEquiv.apply_symm_apply]
  have hunit : u * Δ - 1 ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    apply e.injective
    rw [map_zero, map_sub, map_mul, map_one, map_sub, map_mul, map_one, hu_e, hΔ_eq, hv, sub_self]
  exact ⟨n, m, f, col, u, hcol, hunit, ⟨e⟩⟩

/-- From an injective column selection `col` and `u * det J[:, col] - h ∈ (f)`, build an
`n × m` matrix `H` satisfying `J_f * H ≡ h • I_m (mod (f))`. -/
theorem exists_jacobian_right_inv_of_unit_det {A : Type*} [CommRing A] {n m : ℕ}
    (f : Fin m → MvPolynomial (Fin n) A) (col : Fin m → Fin n) (hcol : Function.Injective col)
    (u h : MvPolynomial (Fin n) A)
    (hu : u * Matrix.det (Matrix.of fun i j : Fin m ↦ MvPolynomial.pderiv (col j) (f i)) - h ∈
      Ideal.span (Set.range f)) :
    ∃ H : Matrix (Fin n) (Fin m) (MvPolynomial (Fin n) A),
      ∀ i j : Fin m,
        (∑ k : Fin n, MvPolynomial.pderiv k (f i) * H k j) - (if i = j then h else 0) ∈
          Ideal.span (Set.range f) := by
  classical
  let J : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) A) :=
    Matrix.of fun i j ↦ MvPolynomial.pderiv (col j) (f i)
  let adj := Matrix.adjugate J
  let H : Matrix (Fin n) (Fin m) (MvPolynomial (Fin n) A) :=
    Matrix.of fun k j ↦ if hk : ∃ l : Fin m, col l = k then u * adj hk.choose j else 0
  refine ⟨H, fun i j ↦ ?_⟩
  have hsum : ∑ k : Fin n, MvPolynomial.pderiv k (f i) * H k j =
      u * (J * adj) i j := by
    rw [Matrix.mul_apply, Finset.mul_sum]
    have hsplit : ∑ k : Fin n, MvPolynomial.pderiv k (f i) * H k j =
        ∑ k ∈ Finset.univ.image col, MvPolynomial.pderiv k (f i) * H k j := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
      have hne : ¬ ∃ l : Fin m, col l = k := by
        rintro ⟨l, rfl⟩
        exact hk (Finset.mem_image_of_mem col (Finset.mem_univ l))
      simp [H, hne]
    rw [hsplit, Finset.sum_image (fun a _ b _ hab ↦ hcol hab)]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hex : ∃ l' : Fin m, col l' = col l := ⟨l, rfl⟩
    have hch : hex.choose = l := hcol hex.choose_spec
    simp only [H, Matrix.of_apply, hex, ↓reduceDIte, hch, J]
    ring
  rw [hsum, Matrix.mul_adjugate, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simpa [J] using hu
  · simp [hij]

end StandardSmooth

/-! ### 3. Homogenization and Denominator-Clearing Lemmas -/

section DenominatorClearing

/-- Homogenizes a polynomial `p ∈ A[Y₁,…,Y_{n₁}]` of total degree `≤ d` into
`A[T, Z₁,…,Z_{n₁}]` so that substituting `Z_β ↦ T^N · Y_β` recovers `T^(N*d) · p(Y)`. -/
private noncomputable def homogPoly {A : Type*} [CommRing A] {n₁ : ℕ} (N d : ℕ)
    (p : MvPolynomial (Fin n₁) A) : MvPolynomial (Unit ⊕ Fin n₁) A := by
  classical
  exact ∑ e ∈ p.support,
    MvPolynomial.C (p.coeff e) *
      (X (Sum.inl ()) : MvPolynomial (Unit ⊕ Fin n₁) A) ^ (N * (d - e.sum fun _ k ↦ k)) *
      ∏ β : Fin n₁, (X (Sum.inr β) : MvPolynomial (Unit ⊕ Fin n₁) A) ^ (e β)

private lemma aeval_homogPoly {A R : Type*} [CommRing A] [CommRing R] [Algebra A R] {n₁ : ℕ}
    (N d : ℕ) (p : MvPolynomial (Fin n₁) A) (hd : p.totalDegree ≤ d)
    (t : R) (y : Fin n₁ → R) :
    MvPolynomial.aeval (Sum.elim (fun _ ↦ t) (fun β ↦ t ^ N * y β)) (homogPoly N d p) =
      t ^ (N * d) * MvPolynomial.aeval y p := by
  classical
  simp only [homogPoly, map_sum, map_mul, map_pow, map_prod, MvPolynomial.aeval_C,
    MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr]
  conv_rhs => rw [p.as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hle : (e.sum fun _ k ↦ k) ≤ d :=
    le_trans (Finset.le_sup (f := fun s : Fin n₁ →₀ ℕ ↦ s.sum fun _ k ↦ k) he) hd
  rw [MvPolynomial.aeval_monomial]
  have hprod : ∏ β : Fin n₁, (t ^ N * y β) ^ (e β) =
      t ^ (N * (e.sum fun _ k ↦ k)) * ∏ β : Fin n₁, (y β) ^ (e β) := by
    simp_rw [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum]
    congr 1
    rw [← Finset.mul_sum]
    congr 2
    exact (Finsupp.sum_fintype e (fun _ k ↦ k) (fun _ ↦ rfl)).symm
  rw [hprod]
  have hexp : N * (d - e.sum fun _ k ↦ k) + N * (e.sum fun _ k ↦ k) = N * d := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hle]
  have hprod_finsupp : e.prod (fun β k ↦ y β ^ k) = ∏ β : Fin n₁, (y β) ^ (e β) :=
    Finsupp.prod_fintype e (fun β k ↦ y β ^ k) (fun _ ↦ pow_zero _)
  rw [hprod_finsupp]
  calc algebraMap A R (p.coeff e) * t ^ (N * (d - e.sum fun _ k ↦ k)) *
        (t ^ (N * (e.sum fun _ k ↦ k)) * ∏ β : Fin n₁, y β ^ e β)
      = t ^ (N * (d - e.sum fun _ k ↦ k) + N * (e.sum fun _ k ↦ k)) *
        (algebraMap A R (p.coeff e) * ∏ β : Fin n₁, y β ^ e β) := by rw [pow_add]; ring
    _ = t ^ (N * d) * (algebraMap A R (p.coeff e) * ∏ β : Fin n₁, y β ^ e β) := by rw [hexp]

private lemma pderiv_X_pow_self {A : Type*} [CommRing A] {ι : Type*}
    (i : ι) (k : ℕ) :
    MvPolynomial.pderiv i ((X i : MvPolynomial ι A) ^ k) =
      (k : MvPolynomial ι A) * (X i : MvPolynomial ι A) ^ (k - 1) := by
  classical
  rw [Derivation.leibniz_pow, MvPolynomial.pderiv_X, Pi.single_eq_same, nsmul_eq_mul, smul_eq_mul,
    mul_one]

private lemma pderiv_X_pow_ne {A : Type*} [CommRing A] {ι : Type*}
    {i j : ι} (hij : j ≠ i) (k : ℕ) :
    MvPolynomial.pderiv i ((X j : MvPolynomial ι A) ^ k) = 0 := by
  classical
  rw [Derivation.leibniz_pow, MvPolynomial.pderiv_X, Pi.single_eq_of_ne hij]
  simp

private lemma aeval_pderiv_homogPoly {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]
    {n₁ : ℕ} (N d : ℕ) (p : MvPolynomial (Fin n₁) A)
    (hd : p.totalDegree ≤ d) (hd1 : 1 ≤ d)
    (t : R) (y : Fin n₁ → R) (β₀ : Fin n₁) :
    MvPolynomial.aeval (Sum.elim (fun _ ↦ t) (fun β ↦ t ^ N * y β))
        (MvPolynomial.pderiv (Sum.inr β₀) (homogPoly N d p)) =
      t ^ (N * d - N) * MvPolynomial.aeval y (MvPolynomial.pderiv β₀ p) := by
  classical
  simp only [homogPoly, map_sum]
  conv_rhs => rw [p.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hle : (e.sum fun _ k ↦ k) ≤ d :=
    le_trans (Finset.le_sup (f := fun s : Fin n₁ →₀ ℕ ↦ s.sum fun _ k ↦ k) he) hd
  have hmul_const :
      MvPolynomial.pderiv (Sum.inr β₀)
          (MvPolynomial.C (p.coeff e) *
            (X (Sum.inl ()) : MvPolynomial (Unit ⊕ Fin n₁) A) ^
              (N * (d - e.sum fun _ k ↦ k)) *
            ∏ β : Fin n₁, (X (Sum.inr β) : MvPolynomial (Unit ⊕ Fin n₁) A) ^ (e β)) =
        MvPolynomial.C (p.coeff e) *
          (X (Sum.inl ()) : MvPolynomial (Unit ⊕ Fin n₁) A) ^ (N * (d - e.sum fun _ k ↦ k)) *
          MvPolynomial.pderiv (Sum.inr β₀)
            (∏ β : Fin n₁,
              (X (Sum.inr β) : MvPolynomial (Unit ⊕ Fin n₁) A) ^ (e β)) := by
    rw [Derivation.leibniz, Derivation.leibniz, MvPolynomial.pderiv_C,
      pderiv_X_pow_ne (by simp)]
    simp [smul_eq_mul]
  rw [hmul_const]
  have hprod_deriv :
      MvPolynomial.pderiv (Sum.inr β₀)
          (∏ β : Fin n₁, (X (Sum.inr β) : MvPolynomial (Unit ⊕ Fin n₁) A) ^ (e β)) =
        (e β₀ : MvPolynomial (Unit ⊕ Fin n₁) A) *
          (X (Sum.inr β₀)) ^ (e β₀ - 1) *
          ∏ β ∈ Finset.univ.erase β₀, (X (Sum.inr β)) ^ (e β) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ β₀), Derivation.leibniz]
    have hrest : MvPolynomial.pderiv (Sum.inr β₀)
        (∏ β ∈ Finset.univ.erase β₀,
          (X (Sum.inr β) : MvPolynomial (Unit ⊕ Fin n₁) A) ^ (e β)) = 0 := by
      have hgen (s : Finset (Fin n₁)) (hs : β₀ ∉ s) :
          MvPolynomial.pderiv (Sum.inr β₀)
            (∏ β ∈ s, (X (Sum.inr β) : MvPolynomial (Unit ⊕ Fin n₁) A) ^ (e β)) = 0 := by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Derivation.leibniz,
            ih (fun h ↦ hs (Finset.mem_insert_of_mem h))]
          have hne : (Sum.inr a : Unit ⊕ Fin n₁) ≠ Sum.inr β₀ := fun h ↦
            hs (Finset.mem_insert.mpr (Or.inl (Sum.inr.inj h).symm))
          rw [pderiv_X_pow_ne hne]
          simp
      exact hgen _ (Finset.notMem_erase β₀ _)
    rw [hrest, smul_zero, zero_add, pderiv_X_pow_self]
    simp only [smul_eq_mul]
    ring
  rw [hprod_deriv]
  have hmon_deriv : MvPolynomial.pderiv β₀ (MvPolynomial.monomial e (p.coeff e)) =
      MvPolynomial.C (p.coeff e) * (e β₀ : MvPolynomial (Fin n₁) A) *
        (X β₀) ^ (e β₀ - 1) *
        ∏ β ∈ Finset.univ.erase β₀, (X β) ^ (e β) := by
    have hmon_eq : MvPolynomial.monomial e (p.coeff e) =
        MvPolynomial.C (p.coeff e) *
          ∏ β : Fin n₁, (X β : MvPolynomial (Fin n₁) A) ^ (e β) := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype e _ (fun _ ↦ pow_zero _)]
    rw [hmon_eq, Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, add_zero,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ β₀), Derivation.leibniz]
    have hrest : MvPolynomial.pderiv β₀
        (∏ β ∈ Finset.univ.erase β₀, (X β : MvPolynomial (Fin n₁) A) ^ (e β)) = 0 := by
      have hgen (s : Finset (Fin n₁)) (hs : β₀ ∉ s) :
          MvPolynomial.pderiv β₀
            (∏ β ∈ s, (X β : MvPolynomial (Fin n₁) A) ^ (e β)) = 0 := by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Derivation.leibniz,
            ih (fun h ↦ hs (Finset.mem_insert_of_mem h))]
          have hne : a ≠ β₀ := fun h ↦ hs (Finset.mem_insert.mpr (Or.inl h.symm))
          rw [pderiv_X_pow_ne hne]
          simp
      exact hgen _ (Finset.notMem_erase β₀ _)
    rw [hrest, smul_zero, zero_add, pderiv_X_pow_self]
    simp only [smul_eq_mul]
    ring
  rw [hmon_deriv]
  by_cases he0 : e β₀ = 0
  · simp [he0]
  · have he1 : 1 ≤ e β₀ := Nat.one_le_iff_ne_zero.mpr he0
    have hsum_eq :
        (e β₀ - 1) + ∑ β ∈ Finset.univ.erase β₀, e β = (e.sum fun _ k ↦ k) - 1 := by
      have hfull : e β₀ + ∑ β ∈ Finset.univ.erase β₀, e β = e.sum fun _ k ↦ k := by
        rw [Finset.add_sum_erase _ _ (Finset.mem_univ β₀)]
        exact (Finsupp.sum_fintype e (fun _ k ↦ k) (fun _ ↦ rfl)).symm
      omega
    have hsum_pos : 1 ≤ e.sum fun _ k ↦ k := by
      have : e β₀ ≤ e.sum fun _ k ↦ k := by
        rw [Finsupp.sum_fintype e (fun _ k ↦ k) (fun _ ↦ rfl)]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ β₀)
      omega
    simp only [map_mul, map_pow, map_natCast, map_prod, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Sum.elim_inl, Sum.elim_inr]
    have hprod_t :
        (t ^ N * y β₀) ^ (e β₀ - 1) *
            ∏ β ∈ Finset.univ.erase β₀, (t ^ N * y β) ^ e β =
          t ^ (N * ((e.sum fun _ k ↦ k) - 1)) *
            (y β₀ ^ (e β₀ - 1) * ∏ β ∈ Finset.univ.erase β₀, y β ^ e β) := by
      simp_rw [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum]
      calc t ^ (N * (e β₀ - 1)) * y β₀ ^ (e β₀ - 1) *
            (t ^ (∑ x ∈ Finset.univ.erase β₀, N * e x) *
              ∏ x ∈ Finset.univ.erase β₀, y x ^ e x)
          = t ^ (N * (e β₀ - 1) + ∑ x ∈ Finset.univ.erase β₀, N * e x) *
            (y β₀ ^ (e β₀ - 1) *
              ∏ x ∈ Finset.univ.erase β₀, y x ^ e x) := by rw [pow_add]; ring
        _ = t ^ (N * ((e.sum fun _ k ↦ k) - 1)) *
            (y β₀ ^ (e β₀ - 1) * ∏ x ∈ Finset.univ.erase β₀, y x ^ e x) := by
            congr 2
            rw [← Finset.mul_sum, ← Nat.mul_add, hsum_eq]
    have hexp : N * (d - e.sum fun _ k ↦ k) + N * ((e.sum fun _ k ↦ k) - 1) = N * d - N := by
      have hsub : (d - e.sum fun _ k ↦ k) + ((e.sum fun _ k ↦ k) - 1) = d - 1 := by omega
      rw [← Nat.mul_add, hsub, Nat.mul_sub, mul_one]
    calc algebraMap A R (p.coeff e) * t ^ (N * (d - e.sum fun _ k ↦ k)) *
          ((e β₀ : R) * (t ^ N * y β₀) ^ (e β₀ - 1) *
            ∏ x ∈ Finset.univ.erase β₀, (t ^ N * y x) ^ e x)
        = algebraMap A R (p.coeff e) * (e β₀ : R) * t ^ (N * (d - e.sum fun _ k ↦ k)) *
          ((t ^ N * y β₀) ^ (e β₀ - 1) *
            ∏ x ∈ Finset.univ.erase β₀, (t ^ N * y x) ^ e x) := by ring
      _ = t ^ (N * (d - e.sum fun _ k ↦ k) + N * ((e.sum fun _ k ↦ k) - 1)) *
          (algebraMap A R (p.coeff e) * (e β₀ : R) * y β₀ ^ (e β₀ - 1) *
            ∏ x ∈ Finset.univ.erase β₀, y x ^ e x) := by
          rw [hprod_t, pow_add]; ring
      _ = t ^ (N * d - N) *
          (algebraMap A R (p.coeff e) * (e β₀ : R) * y β₀ ^ (e β₀ - 1) *
            ∏ x ∈ Finset.univ.erase β₀, y x ^ e x) := by rw [hexp]

private noncomputable def dcTpoly {A : Type u} [CommRing A] {n n₀ n₁ : ℕ}
    (eVar : Fin n ≃ (Unit ⊕ Fin n₁) ⊕ Fin n₀) : MvPolynomial (Fin n) A :=
  X (eVar.symm (Sum.inl (Sum.inl ())))

private noncomputable def dcRenTZ {A : Type u} [CommRing A] {n n₀ n₁ : ℕ}
    (eVar : Fin n ≃ (Unit ⊕ Fin n₁) ⊕ Fin n₀) :
    MvPolynomial (Unit ⊕ Fin n₁) A →ₐ[A] MvPolynomial (Fin n) A :=
  MvPolynomial.rename (eVar.symm ∘ Sum.inl)

private noncomputable def dcF {A : Type u} [CommRing A] {n m n₀ n₁ m₁ : ℕ}
    (eVar : Fin n ≃ (Unit ⊕ Fin n₁) ⊕ Fin n₀) (eRel : Fin m ≃ Fin m₁ ⊕ Fin n₀)
    (q : Fin m₁ → MvPolynomial (Fin n₁) A) (P : Fin n₀ → MvPolynomial (Fin n₁) A)
    (N d K₀ : ℕ) : Fin m → MvPolynomial (Fin n) A := fun r ↦
  match eRel r with
  | Sum.inl j => dcTpoly eVar ^ K₀ * dcRenTZ eVar (homogPoly N d (q j))
  | Sum.inr α =>
      dcTpoly eVar ^ K₀ *
        (dcTpoly eVar ^ (N * d) * X (eVar.symm (Sum.inr α)) -
          dcRenTZ eVar (homogPoly N d (P α)))

private noncomputable def dcValCT {A : Type u} [CommRing A] {n n₀ n₁ m₁ : ℕ}
    (eVar : Fin n ≃ (Unit ⊕ Fin n₁) ⊕ Fin n₀)
    (q : Fin m₁ → MvPolynomial (Fin n₁) A) (P : Fin n₀ → MvPolynomial (Fin n₁) A)
    (N : ℕ) :
    Fin n →
      Localization.Away
        (X () : MvPolynomial Unit (MvPolynomial (Fin n₁) A ⧸ Ideal.span (Set.range q))) :=
  let Cpres := MvPolynomial (Fin n₁) A ⧸ Ideal.span (Set.range q)
  let CT := Localization.Away (X () : MvPolynomial Unit Cpres)
  let tCT : CT := algebraMap (MvPolynomial Unit Cpres) CT (X ())
  fun k ↦
    match eVar k with
    | Sum.inl (Sum.inl ()) => tCT
    | Sum.inl (Sum.inr β) =>
        tCT ^ N * algebraMap Cpres CT (Ideal.Quotient.mk (Ideal.span (Set.range q)) (X β))
    | Sum.inr α =>
        algebraMap Cpres CT (Ideal.Quotient.mk (Ideal.span (Set.range q)) (P α))

private noncomputable def dcToCTPoly {A : Type u} [CommRing A] {n n₀ n₁ m₁ : ℕ}
    (eVar : Fin n ≃ (Unit ⊕ Fin n₁) ⊕ Fin n₀)
    (q : Fin m₁ → MvPolynomial (Fin n₁) A) (P : Fin n₀ → MvPolynomial (Fin n₁) A)
    (N : ℕ) :
    MvPolynomial (Fin n) A →ₐ[A]
      Localization.Away
        (X () : MvPolynomial Unit (MvPolynomial (Fin n₁) A ⧸ Ideal.span (Set.range q))) :=
  MvPolynomial.aeval (dcValCT eVar q P N)

private theorem dcToCTPoly_renTZ {A : Type u} [CommRing A] {n n₀ n₁ m₁ : ℕ}
    (eVar : Fin n ≃ (Unit ⊕ Fin n₁) ⊕ Fin n₀)
    (q : Fin m₁ → MvPolynomial (Fin n₁) A) (P : Fin n₀ → MvPolynomial (Fin n₁) A)
    (N : ℕ) (p : MvPolynomial (Unit ⊕ Fin n₁) A) :
    let Cpres := MvPolynomial (Fin n₁) A ⧸ Ideal.span (Set.range q)
    let CT := Localization.Away (X () : MvPolynomial Unit Cpres)
    let tCT : CT := algebraMap (MvPolynomial Unit Cpres) CT (X ())
    dcToCTPoly eVar q P N (dcRenTZ eVar p) =
      MvPolynomial.aeval (Sum.elim (fun _ ↦ tCT)
        (fun β ↦ tCT ^ N * algebraMap Cpres CT (Ideal.Quotient.mk _ (X β)))) p := by
  simp only [dcToCTPoly, dcRenTZ, MvPolynomial.aeval_rename]
  congr 1; ext v; cases v <;> simp [dcValCT]

private theorem denominator_cleared_loc_equiv {A : Type u} [CommRing A]
    {n m n₀ n₁ m₁ : ℕ}
    (eVar : Fin n ≃ (Unit ⊕ Fin n₁) ⊕ Fin n₀) (eRel : Fin m ≃ Fin m₁ ⊕ Fin n₀)
    (q : Fin m₁ → MvPolynomial (Fin n₁) A) (P : Fin n₀ → MvPolynomial (Fin n₁) A)
    (N d K₀ : ℕ)
    (hd_q : ∀ j : Fin m₁, (q j).totalDegree ≤ d)
    (hd_P : ∀ α : Fin n₀, (P α).totalDegree ≤ d) :
    let If : Ideal (MvPolynomial (Fin n) A) := Ideal.span (Set.range (dcF eVar eRel q P N d K₀))
    let D₀ := MvPolynomial (Fin n) A ⧸ If
    let tD₀ : D₀ := Ideal.Quotient.mk If (dcTpoly eVar)
    let Cpres := MvPolynomial (Fin n₁) A ⧸ Ideal.span (Set.range q)
    let CT := Localization.Away (X () : MvPolynomial Unit Cpres)
    ∃ eLD : Localization.Away tD₀ ≃ₐ[A] CT,
      ∀ p : MvPolynomial (Fin n) A,
        eLD (algebraMap D₀ (Localization.Away tD₀) (Ideal.Quotient.mk If p)) =
          dcToCTPoly eVar q P N p := by
  intro If D₀ tD₀ Cpres CT
  let Tpoly := dcTpoly (A := A) eVar
  let renTZ := dcRenTZ (A := A) eVar
  let f := dcF eVar eRel q P N d K₀
  let q₀ : MvPolynomial (Fin n) A →ₐ[A] D₀ := Ideal.Quotient.mkₐ A If
  let tCT : CT := algebraMap (MvPolynomial Unit Cpres) CT (X ())
  have htCT_unit : IsUnit tCT :=
    IsLocalization.Away.algebraMap_isUnit (X () : MvPolynomial Unit Cpres)
  let toCTPoly := dcToCTPoly eVar q P N
  have htoCT_ker : If ≤ RingHom.ker toCTPoly.toRingHom := by
    rw [Ideal.span_le]
    rintro _ ⟨r, rfl⟩
    simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    dsimp only [f, dcF]
    cases hrel : eRel r with
    | inl j =>
      simp only [map_mul, map_pow]
      rw [show toCTPoly (dcRenTZ eVar (homogPoly N d (q j))) =
        MvPolynomial.aeval (Sum.elim (fun _ ↦ tCT)
          (fun β ↦ tCT ^ N * algebraMap Cpres CT (Ideal.Quotient.mk _ (X β))))
          (homogPoly N d (q j)) from dcToCTPoly_renTZ eVar q P N _]
      rw [aeval_homogPoly N d (q j) (hd_q j)]
      have hq0 : MvPolynomial.aeval
          (fun β ↦ algebraMap Cpres CT (Ideal.Quotient.mk (Ideal.span (Set.range q)) (X β)))
          (q j) = 0 := by
        have hcomp_q : MvPolynomial.aeval
            (fun β ↦ algebraMap Cpres CT (Ideal.Quotient.mk (Ideal.span (Set.range q)) (X β))) =
            (IsScalarTower.toAlgHom A Cpres CT).comp
              (Ideal.Quotient.mkₐ A (Ideal.span (Set.range q))) := by
          ext β; simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, IsScalarTower.coe_toAlgHom']
          rfl
        rw [hcomp_q, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self j)), map_zero]
      rw [hq0, mul_zero, mul_zero]
    | inr α =>
      simp only [map_mul, map_pow, map_sub]
      rw [show toCTPoly (dcRenTZ eVar (homogPoly N d (P α))) =
        MvPolynomial.aeval (Sum.elim (fun _ ↦ tCT)
          (fun β ↦ tCT ^ N * algebraMap Cpres CT (Ideal.Quotient.mk _ (X β))))
          (homogPoly N d (P α)) from dcToCTPoly_renTZ eVar q P N _]
      rw [aeval_homogPoly N d (P α) (hd_P α)]
      have hT_ct : toCTPoly (dcTpoly eVar) = tCT := by
        simp only [toCTPoly, dcToCTPoly, dcTpoly, MvPolynomial.aeval_X, dcValCT,
          Equiv.apply_symm_apply]; rfl
      have hW_ct : toCTPoly (X (eVar.symm (Sum.inr α))) =
          algebraMap Cpres CT (Ideal.Quotient.mk (Ideal.span (Set.range q)) (P α)) := by
        simp only [toCTPoly, dcToCTPoly, MvPolynomial.aeval_X, dcValCT,
          Equiv.apply_symm_apply]; rfl
      have hP_eval : MvPolynomial.aeval
          (fun β ↦ algebraMap Cpres CT (Ideal.Quotient.mk (Ideal.span (Set.range q)) (X β)))
          (P α) = algebraMap Cpres CT (Ideal.Quotient.mk _ (P α)) := by
        have hcomp_p : MvPolynomial.aeval
            (fun β ↦ algebraMap Cpres CT (Ideal.Quotient.mk (Ideal.span (Set.range q)) (X β))) =
            (IsScalarTower.toAlgHom A Cpres CT).comp
              (Ideal.Quotient.mkₐ A (Ideal.span (Set.range q))) := by
          ext β; simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, IsScalarTower.coe_toAlgHom']
          rfl
        rw [hcomp_p]; rfl
      rw [hT_ct, hW_ct, hP_eval, sub_self, mul_zero]
  let toCT₀ : D₀ →ₐ[A] CT := Ideal.Quotient.liftₐ If toCTPoly fun p hp ↦ htoCT_ker hp
  have htoCT₀_t : IsUnit (toCT₀ tD₀) := by
    have : toCT₀ tD₀ = tCT := by
      change toCTPoly Tpoly = tCT
      simp only [toCTPoly, dcToCTPoly, Tpoly, dcTpoly, MvPolynomial.aeval_X, dcValCT,
        Equiv.apply_symm_apply]; rfl
    rw [this]; exact htCT_unit
  let toCT : Localization.Away tD₀ →ₐ[A] CT :=
    IsLocalization.Away.liftAlgHom tD₀ htoCT₀_t
  let LD₀ := Localization.Away tD₀
  let tLD : LD₀ := algebraMap D₀ LD₀ tD₀
  have htLD_unit : IsUnit tLD := IsLocalization.Away.algebraMap_isUnit tD₀
  let tInv : LD₀ := ↑(htLD_unit.unit⁻¹)
  have htLD_mul_inv : tLD * tInv = 1 := htLD_unit.mul_val_inv
  let yLD : Fin n₁ → LD₀ := fun β ↦
    tInv ^ N * algebraMap D₀ LD₀ (q₀ (X (eVar.symm (Sum.inl (Sum.inr β)))))
  have hyLD_spec (β : Fin n₁) :
      tLD ^ N * yLD β = algebraMap D₀ LD₀ (q₀ (X (eVar.symm (Sum.inl (Sum.inr β))))) := by
    dsimp only [yLD]
    rw [← mul_assoc, ← mul_pow, htLD_mul_inv, one_pow, one_mul]
  let fromCpresPoly : MvPolynomial (Fin n₁) A →ₐ[A] LD₀ := MvPolynomial.aeval yLD
  have hfromC_ker : Ideal.span (Set.range q) ≤ RingHom.ker fromCpresPoly.toRingHom := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      fromCpresPoly]
    have hfj0 : algebraMap D₀ LD₀ (q₀ (f (eRel.symm (Sum.inl j)))) = 0 := by
      have : q₀ (f (eRel.symm (Sum.inl j))) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.subset_span (Set.mem_range_self (eRel.symm (Sum.inl j))))
      rw [this, map_zero]
    have hfj_eq : algebraMap D₀ LD₀ (q₀ (f (eRel.symm (Sum.inl j)))) =
        tLD ^ K₀ * (tLD ^ (N * d) * MvPolynomial.aeval yLD (q j)) := by
      simp only [f, dcF, Equiv.apply_symm_apply, map_mul, map_pow]
      congr 1
      have hren : algebraMap D₀ LD₀ (q₀ (renTZ (homogPoly N d (q j)))) =
          MvPolynomial.aeval (Sum.elim (fun _ ↦ tLD) (fun β ↦ tLD ^ N * yLD β))
            (homogPoly N d (q j)) := by
        have hcomp_ld : ((IsScalarTower.toAlgHom A D₀ LD₀).comp q₀).comp renTZ =
            MvPolynomial.aeval (Sum.elim (fun _ ↦ tLD) (fun β ↦ tLD ^ N * yLD β)) := by
          ext v; cases v with
          | inl u =>
            cases u
            simp only [AlgHom.comp_apply, renTZ, dcRenTZ, MvPolynomial.rename_X,
              Function.comp_apply, MvPolynomial.aeval_X, Sum.elim_inl]
            rfl
          | inr β => simp [renTZ, dcRenTZ, hyLD_spec β]
        exact AlgHom.congr_fun hcomp_ld (homogPoly N d (q j))
      rw [hren, aeval_homogPoly N d (q j) (hd_q j)]
    rw [hfj_eq] at hfj0
    have hu_pow : IsUnit (tLD ^ K₀ * tLD ^ (N * d)) :=
      (htLD_unit.pow K₀).mul (htLD_unit.pow (N * d))
    rw [← mul_assoc] at hfj0
    exact hu_pow.mul_right_eq_zero.mp hfj0
  let fromCpres : Cpres →ₐ[A] LD₀ :=
    Ideal.Quotient.liftₐ (Ideal.span (Set.range q)) fromCpresPoly fun p hp ↦ hfromC_ker hp
  let fromCTPoly : MvPolynomial Unit Cpres →ₐ[A] LD₀ :=
    { MvPolynomial.eval₂Hom fromCpres.toRingHom (fun _ ↦ tLD) with
      commutes' := fun a ↦ by
        change MvPolynomial.eval₂ fromCpres.toRingHom (fun _ ↦ tLD)
          (MvPolynomial.C (algebraMap A Cpres a)) = algebraMap A LD₀ a
        rw [MvPolynomial.eval₂_C]
        exact AlgHom.commutes fromCpres a }
  have hfromCT_t : IsUnit (fromCTPoly (X ())) := by
    change IsUnit (MvPolynomial.eval₂ fromCpres.toRingHom (fun _ ↦ tLD) (X ()))
    rw [MvPolynomial.eval₂_X]
    exact htLD_unit
  let fromCT : CT →ₐ[A] LD₀ :=
    IsLocalization.Away.liftAlgHom (X () : MvPolynomial Unit Cpres) hfromCT_t
  have hW_eq (α : Fin n₀) :
      algebraMap D₀ LD₀ (q₀ (X (eVar.symm (Sum.inr α)))) =
        fromCpres (Ideal.Quotient.mk _ (P α)) := by
    have hfα0 : algebraMap D₀ LD₀ (q₀ (f (eRel.symm (Sum.inr α)))) = 0 := by
      have : q₀ (f (eRel.symm (Sum.inr α))) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨eRel.symm (Sum.inr α), rfl⟩)
      rw [this, map_zero]
    have hfα_eq : algebraMap D₀ LD₀ (q₀ (f (eRel.symm (Sum.inr α)))) =
        tLD ^ K₀ * (tLD ^ (N * d) * (algebraMap D₀ LD₀ (q₀ (X (eVar.symm (Sum.inr α)))) -
          fromCpres (Ideal.Quotient.mk _ (P α)))) := by
      simp only [f, dcF, Equiv.apply_symm_apply, map_mul, map_pow, map_sub]
      have hren : algebraMap D₀ LD₀ (q₀ (renTZ (homogPoly N d (P α)))) =
          tLD ^ (N * d) * fromCpres (Ideal.Quotient.mk _ (P α)) := by
        have hcomp_ld : ((IsScalarTower.toAlgHom A D₀ LD₀).comp q₀).comp renTZ =
            MvPolynomial.aeval (Sum.elim (fun _ ↦ tLD) (fun β ↦ tLD ^ N * yLD β)) := by
          ext v; cases v with
          | inl u =>
            cases u
            simp only [AlgHom.comp_apply, renTZ, dcRenTZ, MvPolynomial.rename_X,
              Function.comp_apply, MvPolynomial.aeval_X, Sum.elim_inl]
            rfl
          | inr β => simp [renTZ, dcRenTZ, hyLD_spec β]
        rw [show algebraMap D₀ LD₀ (q₀ (renTZ (homogPoly N d (P α)))) =
          MvPolynomial.aeval (Sum.elim (fun _ ↦ tLD) (fun β ↦ tLD ^ N * yLD β))
            (homogPoly N d (P α)) from AlgHom.congr_fun hcomp_ld _]
        rw [aeval_homogPoly N d (P α) (hd_P α)]
        rfl
      rw [hren, show algebraMap D₀ LD₀ (q₀ (dcTpoly eVar)) = tLD from rfl]; ring
    rw [hfα_eq, ← mul_assoc] at hfα0
    have hu_pow : IsUnit (tLD ^ K₀ * tLD ^ (N * d)) :=
      (htLD_unit.pow K₀).mul (htLD_unit.pow (N * d))
    exact sub_eq_zero.mp (hu_pow.mul_right_eq_zero.mp hfα0)
  have hfrom_to : fromCT.comp toCT = AlgHom.id A LD₀ := by
    apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers tD₀)
    apply RingHom.ext
    intro d₀
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective d₀
    change ((fromCT.comp toCT).comp (IsScalarTower.toAlgHom A D₀ LD₀)).comp q₀ p =
      ((IsScalarTower.toAlgHom A D₀ LD₀).comp q₀) p
    congr 1
    ext k
    simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom']
    have hstep : toCT (algebraMap D₀ LD₀ (q₀ (X k))) = toCT₀ (q₀ (X k)) :=
      IsLocalization.lift_eq _ _
    rw [hstep]
    have hto0 : toCT₀ (q₀ (X k)) = dcValCT eVar q P N k := by
      change toCTPoly (X k) = dcValCT eVar q P N k
      exact MvPolynomial.aeval_X (dcValCT eVar q P N) k
    rw [hto0]
    cases hk : eVar k with
    | inl v =>
      cases v with
      | inl u =>
        have hk_eq : k = eVar.symm (Sum.inl (Sum.inl ())) := by rw [← hk, Equiv.symm_apply_apply]
        simp only [dcValCT, hk]
        have : fromCT (algebraMap (MvPolynomial Unit Cpres) CT (X ())) = fromCTPoly (X ()) :=
          IsLocalization.lift_eq _ _
        rw [this]
        change MvPolynomial.eval₂ fromCpres.toRingHom (fun _ ↦ tLD) (X ()) = _
        rw [MvPolynomial.eval₂_X, hk_eq]
        rfl
      | inr β =>
        have hk_eq : k = eVar.symm (Sum.inl (Sum.inr β)) := by rw [← hk, Equiv.symm_apply_apply]
        simp only [dcValCT, hk, map_mul, map_pow]
        have ht_im : fromCT tCT = tLD := by
          have : fromCT (algebraMap (MvPolynomial Unit Cpres) CT (X ())) = fromCTPoly (X ()) :=
            IsLocalization.lift_eq _ _
          rw [show tCT = algebraMap (MvPolynomial Unit Cpres) CT (X ()) from rfl, this]
          change MvPolynomial.eval₂ fromCpres.toRingHom (fun _ ↦ tLD) (X ()) = tLD
          rw [MvPolynomial.eval₂_X]
        have hY_im : fromCT (algebraMap Cpres CT (Ideal.Quotient.mk _ (X β))) = yLD β := by
          have hlift : fromCT (algebraMap (MvPolynomial Unit Cpres) CT
              (MvPolynomial.C (Ideal.Quotient.mk (Ideal.span (Set.range q)) (X β)))) =
              fromCTPoly (MvPolynomial.C (Ideal.Quotient.mk (Ideal.span (Set.range q)) (X β))) :=
            IsLocalization.lift_eq _ _
          change fromCT (algebraMap (MvPolynomial Unit Cpres) CT
            (MvPolynomial.C (Ideal.Quotient.mk (Ideal.span (Set.range q)) (X β)))) = yLD β
          rw [hlift]
          change MvPolynomial.eval₂ fromCpres.toRingHom (fun _ ↦ tLD)
            (MvPolynomial.C (Ideal.Quotient.mk (Ideal.span (Set.range q)) (X β))) = yLD β
          rw [MvPolynomial.eval₂_C]
          exact MvPolynomial.aeval_X yLD β
        rw [ht_im, hY_im, hyLD_spec β, hk_eq]
    | inr α =>
      have hk_eq : k = eVar.symm (Sum.inr α) := by rw [← hk, Equiv.symm_apply_apply]
      simp only [dcValCT, hk]
      have hlift : fromCT (algebraMap (MvPolynomial Unit Cpres) CT
          (MvPolynomial.C (Ideal.Quotient.mk (Ideal.span (Set.range q)) (P α)))) =
          fromCTPoly (MvPolynomial.C (Ideal.Quotient.mk (Ideal.span (Set.range q)) (P α))) :=
        IsLocalization.lift_eq _ _
      change fromCT (algebraMap (MvPolynomial Unit Cpres) CT
        (MvPolynomial.C (Ideal.Quotient.mk (Ideal.span (Set.range q)) (P α)))) = _
      rw [hlift]
      change MvPolynomial.eval₂ fromCpres.toRingHom (fun _ ↦ tLD)
        (MvPolynomial.C (Ideal.Quotient.mk (Ideal.span (Set.range q)) (P α))) = _
      rw [MvPolynomial.eval₂_C, hk_eq]
      exact (hW_eq α).symm
  have htoCT₀_q₀ (p : MvPolynomial (Fin n) A) : toCT₀ (q₀ p) = toCTPoly p := rfl
  have hto_from : toCT.comp fromCT = AlgHom.id A CT := by
    apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers (X () : MvPolynomial Unit Cpres))
    apply RingHom.ext
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
      have hC_step (x : MvPolynomial (Fin n₁) A) :
          toCT (fromCT (algebraMap (MvPolynomial Unit Cpres) CT
            (MvPolynomial.C (Ideal.Quotient.mk (Ideal.span (Set.range q)) x)))) =
            algebraMap (MvPolynomial Unit Cpres) CT
              (MvPolynomial.C (Ideal.Quotient.mk (Ideal.span (Set.range q)) x)) := by
        have h1 : fromCT (algebraMap (MvPolynomial Unit Cpres) CT
            (MvPolynomial.C (Ideal.Quotient.mk (Ideal.span (Set.range q)) x))) =
            fromCpres (Ideal.Quotient.mk (Ideal.span (Set.range q)) x) := by
          rw [show fromCT (algebraMap (MvPolynomial Unit Cpres) CT _) = fromCTPoly _ from
            IsLocalization.lift_eq _ _]
          change MvPolynomial.eval₂ fromCpres.toRingHom (fun _ ↦ tLD) (MvPolynomial.C _) = _
          rw [MvPolynomial.eval₂_C]; rfl
        rw [h1]
        change (toCT.comp (fromCpres.comp (Ideal.Quotient.mkₐ A _))) x =
          ((IsScalarTower.toAlgHom A Cpres CT).comp (Ideal.Quotient.mkₐ A _)) x
        congr 1
        ext β
        simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom']
        have hfrom_x : fromCpres (Ideal.Quotient.mkₐ A (Ideal.span (Set.range q)) (X β)) =
            yLD β := by
          change fromCpresPoly (X β) = yLD β
          exact MvPolynomial.aeval_X yLD β
        rw [hfrom_x]
        apply htCT_unit.pow N |>.mul_left_cancel
        have ht_to : toCT tLD = tCT := by
          have : toCT (algebraMap D₀ LD₀ tD₀) = toCT₀ tD₀ := IsLocalization.lift_eq _ _
          rw [show tLD = algebraMap D₀ LD₀ tD₀ from rfl, this,
            show tD₀ = q₀ Tpoly from rfl, htoCT₀_q₀]
          simp only [toCTPoly, dcToCTPoly, Tpoly, dcTpoly, MvPolynomial.aeval_X, dcValCT,
            Equiv.apply_symm_apply]; rfl
        have hstep : toCT (tLD ^ N * yLD β) =
            toCT₀ (q₀ (X (eVar.symm (Sum.inl (Sum.inr β))))) := by
          rw [hyLD_spec β]
          exact IsLocalization.lift_eq _ _
        calc tCT ^ N * toCT (yLD β)
            = toCT tLD ^ N * toCT (yLD β) := by rw [ht_to]
          _ = toCT (tLD ^ N * yLD β) := by rw [← map_pow, ← map_mul]
          _ = toCT₀ (q₀ (X (eVar.symm (Sum.inl (Sum.inr β))))) := hstep
          _ = tCT ^ N * algebraMap Cpres CT (Ideal.Quotient.mk _ (X β)) := by
              rw [htoCT₀_q₀]
              simp only [toCTPoly, dcToCTPoly, MvPolynomial.aeval_X, dcValCT,
                Equiv.apply_symm_apply]; rfl
      exact hC_step r
    | add p₁ p₂ h₁ h₂ =>
      simp only [RingHom.comp_apply, RingHom.coe_coe, AlgHom.comp_apply,
        AlgHom.id_apply, map_add] at h₁ h₂ ⊢
      rw [h₁, h₂]
    | mul_X p u hp =>
      cases u
      simp only [RingHom.comp_apply, RingHom.coe_coe, AlgHom.comp_apply,
        AlgHom.id_apply, map_mul] at hp ⊢
      rw [hp]
      congr 1
      have h1 : fromCT (algebraMap (MvPolynomial Unit Cpres) CT (X ())) = tLD := by
        rw [show fromCT (algebraMap (MvPolynomial Unit Cpres) CT (X ())) = fromCTPoly (X ()) from
          IsLocalization.lift_eq _ _]
        change MvPolynomial.eval₂ fromCpres.toRingHom (fun _ ↦ tLD) (X ()) = tLD
        rw [MvPolynomial.eval₂_X]
      rw [h1]
      have h2 : toCT (algebraMap D₀ LD₀ tD₀) = toCT₀ tD₀ := IsLocalization.lift_eq _ _
      rw [show tLD = algebraMap D₀ LD₀ tD₀ from rfl, h2,
        show tD₀ = q₀ Tpoly from rfl, htoCT₀_q₀]
      simp only [toCTPoly, dcToCTPoly, Tpoly, dcTpoly, MvPolynomial.aeval_X, dcValCT,
        Equiv.apply_symm_apply]; rfl
  refine ⟨AlgEquiv.ofAlgHom toCT fromCT hto_from hfrom_to, fun p ↦ ?_⟩
  change toCT (algebraMap D₀ LD₀ (q₀ p)) = toCTPoly p
  rw [show toCT (algebraMap D₀ LD₀ (q₀ p)) = toCT₀ (q₀ p) from IsLocalization.lift_eq _ _]
  rfl

private theorem denominator_cleared_det_unit {A : Type u} [CommRing A]
    {n m n₀ n₁ m₁ : ℕ}
    (eVar : Fin n ≃ (Unit ⊕ Fin n₁) ⊕ Fin n₀) (eRel : Fin m ≃ Fin m₁ ⊕ Fin n₀)
    (q : Fin m₁ → MvPolynomial (Fin n₁) A) (P : Fin n₀ → MvPolynomial (Fin n₁) A)
    (col : Fin m₁ → Fin n₁) (u_q : MvPolynomial (Fin n₁) A)
    (hu_q : u_q * (Matrix.of fun i j : Fin m₁ ↦ MvPolynomial.pderiv (col j) (q i)).det - 1 ∈
      Ideal.span (Set.range q))
    (N d K₀ : ℕ) (hd1 : 1 ≤ d)
    (hd_q : ∀ j : Fin m₁, (q j).totalDegree ≤ d)
    (eLD : Localization.Away
        (Ideal.Quotient.mk (Ideal.span (Set.range (dcF eVar eRel q P N d K₀)))
          (dcTpoly eVar)) ≃ₐ[A]
      Localization.Away
        (X () : MvPolynomial Unit (MvPolynomial (Fin n₁) A ⧸ Ideal.span (Set.range q))))
    (heLD : ∀ p : MvPolynomial (Fin n) A,
      eLD (algebraMap
        (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range (dcF eVar eRel q P N d K₀)))
        (Localization.Away
          (Ideal.Quotient.mk (Ideal.span (Set.range (dcF eVar eRel q P N d K₀)))
            (dcTpoly eVar)))
        (Ideal.Quotient.mk (Ideal.span (Set.range (dcF eVar eRel q P N d K₀))) p)) =
      dcToCTPoly eVar q P N p) :
    let If := Ideal.span (Set.range (dcF eVar eRel q P N d K₀))
    let D₀ := MvPolynomial (Fin n) A ⧸ If
    let LD₀ := Localization.Away (Ideal.Quotient.mk If (dcTpoly eVar))
    let colF : Fin m → Fin n := fun r ↦
      match eRel r with
      | Sum.inl j => eVar.symm (Sum.inl (Sum.inr (col j)))
      | Sum.inr α => eVar.symm (Sum.inr α)
    let Δf : MvPolynomial (Fin n) A :=
      Matrix.det (Matrix.of fun r c ↦ MvPolynomial.pderiv (colF c) (dcF eVar eRel q P N d K₀ r))
    IsUnit (algebraMap D₀ LD₀ (Ideal.Quotient.mk If Δf)) := by
  intro If D₀ LD₀ colF Δf
  let Cpres := MvPolynomial (Fin n₁) A ⧸ Ideal.span (Set.range q)
  let CT := Localization.Away (X () : MvPolynomial Unit Cpres)
  let tCT : CT := algebraMap (MvPolynomial Unit Cpres) CT (X ())
  have htCT_unit : IsUnit tCT :=
    IsLocalization.Away.algebraMap_isUnit (X () : MvPolynomial Unit Cpres)
  let toCTPoly := dcToCTPoly eVar q P N
  let Tpoly := dcTpoly (A := A) eVar
  let renTZ := dcRenTZ (A := A) eVar
  let f := dcF eVar eRel q P N d K₀
  suffices h : IsUnit (eLD (algebraMap D₀ LD₀ (Ideal.Quotient.mk If Δf))) by
    simpa using h.map eLD.symm.toRingHom
  rw [heLD Δf]
  let Mblock : Matrix (Fin m₁ ⊕ Fin n₀) (Fin m₁ ⊕ Fin n₀) CT :=
    Matrix.of fun a b ↦ toCTPoly (MvPolynomial.pderiv (colF (eRel.symm b)) (f (eRel.symm a)))
  have hdet_eq : toCTPoly Δf = Mblock.det := by
    change toCTPoly.toRingHom
      (Matrix.det (Matrix.of fun r c ↦ MvPolynomial.pderiv (colF c) (f r))) = Mblock.det
    rw [RingHom.map_det]
    have hre : Mblock =
        (toCTPoly.toRingHom.mapMatrix
          (Matrix.of fun r c ↦ MvPolynomial.pderiv (colF c) (f r))).submatrix
          eRel.symm eRel.symm := by
      ext a b; rfl
    rw [hre, Matrix.det_submatrix_equiv_self]
  rw [hdet_eq]
  have hM_ul (j₁ j₂ : Fin m₁) :
      Mblock (Sum.inl j₁) (Sum.inl j₂) =
        tCT ^ (K₀ + (N * d - N)) *
          algebraMap Cpres CT
            (Ideal.Quotient.mk _ (MvPolynomial.pderiv (col j₂) (q j₁))) := by
    simp only [Mblock, Matrix.of_apply, f, dcF, colF, Equiv.apply_symm_apply]
    have hT_deriv :
        MvPolynomial.pderiv (eVar.symm (Sum.inl (Sum.inr (col j₂)))) (Tpoly ^ K₀) = 0 := by
      dsimp only [Tpoly, dcTpoly]
      rw [Derivation.leibniz_pow, MvPolynomial.pderiv_X, Pi.single_eq_of_ne]
      · simp
      · intro heq; have := eVar.symm.injective heq; cases this
    rw [Derivation.leibniz, hT_deriv, smul_zero, add_zero, smul_eq_mul, map_mul, map_pow]
    have hpderiv_ren :
        MvPolynomial.pderiv (eVar.symm (Sum.inl (Sum.inr (col j₂))))
            (renTZ (homogPoly N d (q j₁))) =
          renTZ (MvPolynomial.pderiv (Sum.inr (col j₂)) (homogPoly N d (q j₁))) := by
      have hinj : Function.Injective (eVar.symm ∘ Sum.inl : Unit ⊕ Fin n₁ → Fin n) :=
        eVar.symm.injective.comp Sum.inl_injective
      exact MvPolynomial.pderiv_rename hinj (Sum.inr (col j₂)) (homogPoly N d (q j₁))
    rw [hpderiv_ren, dcToCTPoly_renTZ, aeval_pderiv_homogPoly N d (q j₁) (hd_q j₁) hd1]
    have hT_val : toCTPoly Tpoly = tCT := by
      simp only [toCTPoly, dcToCTPoly, Tpoly, dcTpoly, MvPolynomial.aeval_X, dcValCT,
        Equiv.apply_symm_apply]; rfl
    have hp_eval : MvPolynomial.aeval
        (fun β ↦ algebraMap Cpres CT (Ideal.Quotient.mk (Ideal.span (Set.range q)) (X β)))
        (MvPolynomial.pderiv (col j₂) (q j₁)) =
        algebraMap Cpres CT (Ideal.Quotient.mk _ (MvPolynomial.pderiv (col j₂) (q j₁))) := by
      have hcomp_p : MvPolynomial.aeval
          (fun β ↦ algebraMap Cpres CT (Ideal.Quotient.mk (Ideal.span (Set.range q)) (X β))) =
          (IsScalarTower.toAlgHom A Cpres CT).comp
            (Ideal.Quotient.mkₐ A (Ideal.span (Set.range q))) := by
        ext β; simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, IsScalarTower.coe_toAlgHom']
        rfl
      rw [hcomp_p]; rfl
    rw [hT_val, hp_eval, pow_add, mul_assoc]
  have hM_ur (j₁ : Fin m₁) (α : Fin n₀) : Mblock (Sum.inl j₁) (Sum.inr α) = 0 := by
    simp only [Mblock, Matrix.of_apply, f, dcF, colF, Equiv.apply_symm_apply]
    have h1 : MvPolynomial.pderiv (eVar.symm (Sum.inr α)) (Tpoly ^ K₀) = 0 := by
      dsimp only [Tpoly, dcTpoly]
      rw [Derivation.leibniz_pow, MvPolynomial.pderiv_X, Pi.single_eq_of_ne]
      · simp
      · intro heq; have := eVar.symm.injective heq; cases this
    have h2 :
        MvPolynomial.pderiv (eVar.symm (Sum.inr α)) (renTZ (homogPoly N d (q j₁))) = 0 := by
      refine MvPolynomial.pderiv_eq_zero_of_notMem_vars ?_
      intro hmem
      obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hmem)
      have := eVar.symm.injective hv
      cases this
    rw [Derivation.leibniz, h1, h2, smul_zero, smul_zero, add_zero, map_zero]
  have hM_lr (α₁ α₂ : Fin n₀) :
      Mblock (Sum.inr α₁) (Sum.inr α₂) =
        if α₁ = α₂ then tCT ^ (K₀ + N * d) else 0 := by
    simp only [Mblock, Matrix.of_apply, f, dcF, colF, Equiv.apply_symm_apply]
    have h1 : MvPolynomial.pderiv (eVar.symm (Sum.inr α₂)) (Tpoly ^ K₀) = 0 := by
      dsimp only [Tpoly, dcTpoly]
      rw [Derivation.leibniz_pow, MvPolynomial.pderiv_X, Pi.single_eq_of_ne]
      · simp
      · intro heq; have := eVar.symm.injective heq; cases this
    have h2 : MvPolynomial.pderiv (eVar.symm (Sum.inr α₂)) (Tpoly ^ (N * d)) = 0 := by
      dsimp only [Tpoly, dcTpoly]
      rw [Derivation.leibniz_pow, MvPolynomial.pderiv_X, Pi.single_eq_of_ne]
      · simp
      · intro heq; have := eVar.symm.injective heq; cases this
    have h3 : MvPolynomial.pderiv (eVar.symm (Sum.inr α₂))
        (renTZ (homogPoly N d (P α₁))) = 0 := by
      refine MvPolynomial.pderiv_eq_zero_of_notMem_vars ?_
      intro hmem
      obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hmem)
      have := eVar.symm.injective hv
      cases this
    rw [Derivation.leibniz, h1, smul_zero, add_zero, map_sub, h3, sub_zero,
      Derivation.leibniz, h2, smul_zero, add_zero, MvPolynomial.pderiv_X]
    by_cases hα : α₁ = α₂
    · subst hα
      simp only [Pi.single_eq_same, smul_eq_mul, mul_one, ite_true, map_mul, map_pow]
      have hT_val : toCTPoly Tpoly = tCT := by
        simp only [toCTPoly, dcToCTPoly, Tpoly, dcTpoly, MvPolynomial.aeval_X, dcValCT,
          Equiv.apply_symm_apply]; rfl
      rw [hT_val, pow_add]
    · simp [hα]
  have hdet_blocks : Mblock.det =
      (Matrix.of fun j₁ j₂ : Fin m₁ ↦ Mblock (Sum.inl j₁) (Sum.inl j₂)).det *
      (Matrix.of fun α₁ α₂ : Fin n₀ ↦ Mblock (Sum.inr α₁) (Sum.inr α₂)).det := by
    have hEq : Mblock = Matrix.fromBlocks
        (Matrix.of fun j₁ j₂ : Fin m₁ ↦ Mblock (Sum.inl j₁) (Sum.inl j₂))
        (0 : Matrix (Fin m₁) (Fin n₀) CT)
        (Matrix.of fun α j ↦ Mblock (Sum.inr α) (Sum.inl j))
        (Matrix.of fun α₁ α₂ : Fin n₀ ↦ Mblock (Sum.inr α₁) (Sum.inr α₂)) := by
      ext a b; cases a <;> cases b <;> simp [hM_ur]
    conv_lhs => rw [hEq]
    rw [Matrix.det_fromBlocks_zero₁₂]
  rw [hdet_blocks]
  apply IsUnit.mul
  · have hUL : (Matrix.of fun j₁ j₂ : Fin m₁ ↦ Mblock (Sum.inl j₁) (Sum.inl j₂)) =
        (tCT ^ (K₀ + (N * d - N))) •
          ((algebraMap Cpres CT).comp (Ideal.Quotient.mk (Ideal.span (Set.range q)))).mapMatrix
            (Matrix.of fun j₁ j₂ : Fin m₁ ↦ MvPolynomial.pderiv (col j₂) (q j₁)) := by
      ext j₁ j₂; simp [hM_ul]
    rw [hUL, Matrix.det_smul, Fintype.card_fin, ← RingHom.map_det]
    apply IsUnit.mul (htCT_unit.pow _ |>.pow _)
    have hΔq_unit : IsUnit (Ideal.Quotient.mk (Ideal.span (Set.range q))
        (Matrix.det (Matrix.of fun i j : Fin m₁ ↦ MvPolynomial.pderiv (col j) (q i)))) := by
      refine isUnit_iff_exists_inv'.mpr ⟨Ideal.Quotient.mk _ u_q, ?_⟩
      rw [← map_mul, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk _), ← map_sub,
        Ideal.Quotient.eq_zero_iff_mem]
      exact hu_q
    exact hΔq_unit.map (algebraMap Cpres CT)
  · have hLR :
        (Matrix.of fun α₁ α₂ : Fin n₀ ↦ Mblock (Sum.inr α₁) (Sum.inr α₂)) =
          Matrix.diagonal (fun _ : Fin n₀ ↦ tCT ^ (K₀ + N * d)) := by
      ext α₁ α₂; simp [hM_lr, Matrix.diagonal_apply]
    rw [hLR, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (htCT_unit.pow _).pow _

private theorem denominator_cleared_smooth_away {A Cpres : Type u} [CommRing A] [CommRing Cpres]
    [Algebra A Cpres] (hCpres_sm : Algebra.Smooth A Cpres)
    {n m m₀ : ℕ} (f : Fin m → MvPolynomial (Fin n) A) (g : Fin m₀ → MvPolynomial (Fin n) A)
    (Tpoly : MvPolynomial (Fin n) A) (L : ℕ) (hL1 : 1 ≤ L)
    (hg_vanish : ∀ l : Fin m₀,
      algebraMap (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f))
        (Localization.Away (Ideal.Quotient.mk (Ideal.span (Set.range f)) Tpoly))
        (Ideal.Quotient.mk _ (g l)) = 0)
    (eLD : Localization.Away (Ideal.Quotient.mk (Ideal.span (Set.range f)) Tpoly) ≃ₐ[A]
      Localization.Away (X () : MvPolynomial Unit Cpres)) :
    Algebra.Smooth A
      (Localization.Away
        (Ideal.Quotient.mk (Ideal.span (Set.range f ∪ Set.range g)) (Tpoly ^ L))) := by
  let If := Ideal.span (Set.range f)
  let Ifg := Ideal.span (Set.range f ∪ Set.range g)
  let D₀ := MvPolynomial (Fin n) A ⧸ If
  let D := MvPolynomial (Fin n) A ⧸ Ifg
  let q₀ : MvPolynomial (Fin n) A →ₐ[A] D₀ := Ideal.Quotient.mkₐ A If
  let tD₀ : D₀ := Ideal.Quotient.mk If Tpoly
  let LD₀ := Localization.Away tD₀
  let LD := Localization.Away (Ideal.Quotient.mk Ifg (Tpoly ^ L))
  let CT := Localization.Away (X () : MvPolynomial Unit Cpres)
  have hIf_le : If ≤ Ifg := Ideal.span_mono Set.subset_union_left
  let π : D₀ →ₐ[A] D := Ideal.Quotient.factorₐ A hIf_le
  have hπ_t : IsUnit (((IsScalarTower.toAlgHom A D LD).comp π) tD₀) := by
    have hpow : (algebraMap D LD (π tD₀)) ^ L =
        algebraMap D LD (Ideal.Quotient.mk Ifg (Tpoly ^ L)) := by
      rw [← map_pow]; rfl
    have hu : IsUnit ((algebraMap D LD (π tD₀)) ^ L) := by
      rw [hpow]; exact IsLocalization.Away.algebraMap_isUnit _
    exact (isUnit_pow_iff (by omega : L ≠ 0)).mp hu
  let fwd : LD₀ →ₐ[A] LD := IsLocalization.Away.liftAlgHom tD₀ hπ_t
  have hker_bwd :
      Ifg ≤ RingHom.ker ((IsScalarTower.toAlgHom A D₀ LD₀).comp q₀).toRingHom := by
    rw [Ideal.span_le]
    rintro p (⟨r, rfl⟩ | ⟨l, rfl⟩)
    · change algebraMap D₀ LD₀ (Ideal.Quotient.mk If (f r)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self r)), map_zero]
    · exact hg_vanish l
  let bwd₀ : D →ₐ[A] LD₀ :=
    Ideal.Quotient.liftₐ Ifg ((IsScalarTower.toAlgHom A D₀ LD₀).comp q₀)
      fun p hp ↦ hker_bwd hp
  have hbwd_h : IsUnit (bwd₀ (Ideal.Quotient.mk Ifg (Tpoly ^ L))) := by
    change IsUnit (algebraMap D₀ LD₀ (Ideal.Quotient.mk If (Tpoly ^ L)))
    rw [map_pow, map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit tD₀).pow L
  let bwd : LD →ₐ[A] LD₀ :=
    IsLocalization.Away.liftAlgHom (Ideal.Quotient.mk Ifg (Tpoly ^ L)) hbwd_h
  have hfb : fwd.comp bwd = AlgHom.id A LD := by
    apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers (Ideal.Quotient.mk Ifg (Tpoly ^ L)))
    apply RingHom.ext
    intro d_el
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective d_el
    have h1 : bwd (algebraMap D LD (Ideal.Quotient.mk Ifg p)) =
        algebraMap D₀ LD₀ (Ideal.Quotient.mk If p) := IsLocalization.lift_eq _ _
    have h2 : fwd (algebraMap D₀ LD₀ (Ideal.Quotient.mk If p)) =
        algebraMap D LD (π (Ideal.Quotient.mk If p)) := IsLocalization.lift_eq _ _
    change fwd (bwd (algebraMap D LD (Ideal.Quotient.mk Ifg p))) =
      algebraMap D LD (Ideal.Quotient.mk Ifg p)
    rw [h1, h2]; rfl
  have hbf : bwd.comp fwd = AlgHom.id A LD₀ := by
    apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers tD₀)
    apply RingHom.ext
    intro d₀
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective d₀
    have h1 : fwd (algebraMap D₀ LD₀ (Ideal.Quotient.mk If p)) =
        algebraMap D LD (Ideal.Quotient.mk Ifg p) := IsLocalization.lift_eq _ _
    have h2 : bwd (algebraMap D LD (Ideal.Quotient.mk Ifg p)) =
        algebraMap D₀ LD₀ (Ideal.Quotient.mk If p) := IsLocalization.lift_eq _ _
    change bwd (fwd (algebraMap D₀ LD₀ (Ideal.Quotient.mk If p))) =
      algebraMap D₀ LD₀ (Ideal.Quotient.mk If p)
    rw [h1, h2]
  let eEquiv : CT ≃ₐ[A] LD := eLD.symm.trans (AlgEquiv.ofAlgHom fwd bwd hfb hbf)
  have hCT_sm : Algebra.Smooth A CT := by
    have : Algebra.Smooth Cpres (MvPolynomial Unit Cpres) := inferInstance
    have : Algebra.Smooth (MvPolynomial Unit Cpres) CT :=
      ⟨Algebra.FormallySmooth.of_isLocalization
        (.powers (X () : MvPolynomial Unit Cpres)),
        IsLocalization.Away.finitePresentation (X () : MvPolynomial Unit Cpres)⟩
    have : Algebra.Smooth Cpres CT := Algebra.Smooth.comp Cpres (MvPolynomial Unit Cpres) CT
    exact Algebra.Smooth.comp A Cpres CT
  exact Algebra.Smooth.of_equiv eEquiv

/-- **Denominator-Clearing Lemma (Ring Element `s ∈ R`)**:
Given a finitely presented `A`-algebra `B` mapping to `R` via `φ`, an element `s ∈ R`, and a
smooth `A`-algebra factoring `B → R_s`, there exists a finitely presented `A`-algebra
`D = A[X₁,…,Xₙ] ⧸ (f, g)` factoring `φ` (`B → D → R`) together with `h ∈ A[X]` and a
Jacobian right-inverse matrix `H` such that `ψ(h) = s^L`, `J_f · H ≡ h · I (mod (f))`,
`h · g_l ∈ (f)`, and `D_h` is smooth over `A`. -/
theorem exists_denominator_cleared_presentation {A B R : Type u} [CommRing A] [CommRing B]
    [CommRing R] [Algebra A B] [Algebra A R] [Algebra.FinitePresentation A B]
    (φ : B →ₐ[A] R) (s : R)
    (hs_sm : ∃ (C : Type u) (_ : CommRing C) (_ : Algebra A C) (gC : B →ₐ[A] C)
      (ψC : C →ₐ[A] Localization.Away s),
      Algebra.Smooth A C ∧
      ψC.comp gC = (IsScalarTower.toAlgHom A R (Localization.Away s)).comp φ) :
    ∃ (n m t L : ℕ) (f : Fin m → MvPolynomial (Fin n) A)
      (g : Fin t → MvPolynomial (Fin n) A)
      (h : MvPolynomial (Fin n) A) (H : Matrix (Fin n) (Fin m) (MvPolynomial (Fin n) A))
      (ιD : B →ₐ[A] (MvPolynomial (Fin n) A ⧸
        Ideal.span (Set.range f ∪ Set.range g)))
      (ψD : (MvPolynomial (Fin n) A ⧸
        Ideal.span (Set.range f ∪ Set.range g)) →ₐ[A] R),
      ψD.comp ιD = φ ∧
      ψD (Ideal.Quotient.mk _ h) = s ^ L ∧
      (∀ i j : Fin m,
        (∑ k : Fin n, MvPolynomial.pderiv k (f i) * H k j) - (if i = j then h else 0) ∈
          Ideal.span (Set.range f)) ∧
      (∀ l : Fin t, h * g l ∈ Ideal.span (Set.range f)) ∧
      Algebra.Smooth A (Localization.Away (Ideal.Quotient.mk
        (Ideal.span (Set.range f ∪ Set.range g)) h)) := by
  classical
  -- Step 1: Replace `C` by a standard smooth `A`-algebra and unpack presentations of `B` and `C`.
  obtain ⟨C₀, _, _, gC₀, ψC₀, hC₀_sm, hC₀_comp⟩ := hs_sm
  obtain ⟨C, _, _, g₁, ψC, hC_std, hψC_comp⟩ := exists_isStandardSmooth_factorization ψC₀
  let gC : B →ₐ[A] C := g₁.comp gC₀
  have hcomp : ψC.comp gC = (IsScalarTower.toAlgHom A R (Localization.Away s)).comp φ := by
    dsimp only [gC]
    rw [← AlgHom.comp_assoc, hψC_comp, hC₀_comp]
  obtain ⟨n₀, m₀, eB_rel, ⟨eB⟩⟩ := exists_mvPolynomial_quotient_equiv (A := A) (B := B)
  obtain ⟨n₁, m₁, q, col, u_q, hcol, hu_q, ⟨eC⟩⟩ :=
    exists_standardSmooth_presentation (A := A) (C := C)
  let Bpres := MvPolynomial (Fin n₀) A ⧸ Ideal.span (Set.range eB_rel)
  let Cpres := MvPolynomial (Fin n₁) A ⧸ Ideal.span (Set.range q)
  let gBC : Bpres →ₐ[A] Cpres := eC.symm.toAlgHom.comp (gC.comp eB.toAlgHom)
  let ψCR : Cpres →ₐ[A] Localization.Away s := ψC.comp eC.toAlgHom
  let φB : Bpres →ₐ[A] R := φ.comp eB.toAlgHom
  have hBC_comm (α : Fin n₀) :
      ψCR (gBC (Ideal.Quotient.mk _ (X α))) =
        algebraMap R (Localization.Away s) (φB (Ideal.Quotient.mk _ (X α))) := by
    have := AlgHom.congr_fun hcomp (eB (Ideal.Quotient.mk _ (X α)))
    simpa [ψCR, gBC, φB] using this
  -- Pick polynomial lifts `P α ∈ A[Y]` of `gBC (X α)`.
  have hP_ex (α : Fin n₀) : ∃ p : MvPolynomial (Fin n₁) A,
      Ideal.Quotient.mk (Ideal.span (Set.range q)) p = gBC (Ideal.Quotient.mk _ (X α)) :=
    Ideal.Quotient.mk_surjective _
  choose P hP using hP_ex
  -- Pick a common denominator `s^N` for `ψCR (Y β)`.
  have hy_ex (β : Fin n₁) : ∃ (y : R) (k : ℕ),
      ψCR (Ideal.Quotient.mk _ (X β)) =
        IsLocalization.mk' (Localization.Away s) y
          (⟨s ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers s) := by
    obtain ⟨⟨y, t⟩, hy⟩ :=
      IsLocalization.surj (Submonoid.powers s) (ψCR (Ideal.Quotient.mk _ (X β)))
    obtain ⟨k, hk⟩ := t.property
    refine ⟨y, k, ?_⟩
    rw [IsLocalization.eq_mk'_iff_mul_eq]
    simpa [hk] using hy
  choose y₀ k₀ hy₀ using hy_ex
  let N : ℕ := max (Finset.univ.sup k₀) 1
  let y : Fin n₁ → R := fun β ↦ s ^ (N - k₀ β) * y₀ β
  have hy_eq (β : Fin n₁) :
      algebraMap R (Localization.Away s) (y β) =
        algebraMap R (Localization.Away s) (s ^ N) * ψCR (Ideal.Quotient.mk _ (X β)) := by
    have hle : k₀ β ≤ N := le_trans (Finset.le_sup (Finset.mem_univ β)) (le_max_left _ _)
    rw [hy₀ β]
    let tβ : Submonoid.powers s := ⟨s ^ k₀ β, ⟨k₀ β, rfl⟩⟩
    have hmul := IsLocalization.mk'_spec' (Localization.Away s) (y₀ β) tβ
    calc algebraMap R (Localization.Away s) (y β)
        = algebraMap R (Localization.Away s) (s ^ (N - k₀ β)) *
            algebraMap R (Localization.Away s) (y₀ β) := map_mul _ _ _
      _ = algebraMap R (Localization.Away s) (s ^ (N - k₀ β)) *
            (algebraMap R (Localization.Away s) (s ^ k₀ β) *
              IsLocalization.mk' (Localization.Away s) (y₀ β) tβ) := by
            rw [← hmul]
      _ = algebraMap R (Localization.Away s) (s ^ (N - k₀ β) * s ^ k₀ β) *
            IsLocalization.mk' (Localization.Away s) (y₀ β) tβ := by
            rw [map_mul, mul_assoc]
      _ = algebraMap R (Localization.Away s) (s ^ N) *
            IsLocalization.mk' (Localization.Away s) (y₀ β) tβ := by
            rw [← pow_add, Nat.sub_add_cancel hle]
  let w : Fin n₀ → R := fun α ↦ φB (Ideal.Quotient.mk _ (X α))
  -- Choose common degree bound `d ≥ 1`.
  let d : ℕ := max (max (Finset.univ.sup fun j ↦ (q j).totalDegree)
    (Finset.univ.sup fun α ↦ (P α).totalDegree)) 1
  have hd_q (j : Fin m₁) : (q j).totalDegree ≤ d :=
    le_trans (Finset.le_sup (f := fun j ↦ (q j).totalDegree) (Finset.mem_univ j))
      (le_trans (le_max_left _ _) (le_max_left _ _))
  have hd_P (α : Fin n₀) : (P α).totalDegree ≤ d :=
    le_trans (Finset.le_sup (f := fun α ↦ (P α).totalDegree) (Finset.mem_univ α))
      (le_trans (le_max_right _ _) (le_max_left _ _))
  have hd1 : 1 ≤ d := le_max_right _ _
  -- Check that homogenized `q j` and `s^(N*d)*w α - homog(P α)` vanish in `R_s`.
  have hq_loc (j : Fin m₁) :
      algebraMap R (Localization.Away s)
        (MvPolynomial.aeval (Sum.elim (fun _ : Unit ↦ s) y) (homogPoly N d (q j))) = 0 := by
    let yLoc : Fin n₁ → Localization.Away s := fun β ↦ ψCR (Ideal.Quotient.mk _ (X β))
    have hmap : algebraMap R (Localization.Away s)
        (MvPolynomial.aeval (Sum.elim (fun _ : Unit ↦ s) y) (homogPoly N d (q j))) =
        MvPolynomial.aeval (Sum.elim (fun _ : Unit ↦ algebraMap R (Localization.Away s) s)
          (fun β ↦ algebraMap R (Localization.Away s) s ^ N * yLoc β))
          (homogPoly N d (q j)) := by
      change ((IsScalarTower.toAlgHom A R (Localization.Away s)).comp
          (MvPolynomial.aeval (Sum.elim (fun _ : Unit ↦ s) y))) (homogPoly N d (q j)) = _
      have hcomp_eval : (IsScalarTower.toAlgHom A R (Localization.Away s)).comp
          (MvPolynomial.aeval (Sum.elim (fun _ : Unit ↦ s) y)) =
          MvPolynomial.aeval (Sum.elim (fun _ : Unit ↦ algebraMap R (Localization.Away s) s)
            (fun β ↦ algebraMap R (Localization.Away s) s ^ N * yLoc β)) := by
        ext v
        cases v with
        | inl u => simp
        | inr β =>
          simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, Sum.elim_inr,
            IsScalarTower.coe_toAlgHom', yLoc]
          rw [hy_eq β, map_pow]
      exact AlgHom.congr_fun hcomp_eval (homogPoly N d (q j))
    rw [hmap, aeval_homogPoly N d (q j) (hd_q j)]
    have hqj0 : MvPolynomial.aeval yLoc (q j) = 0 := by
      have hcomp_q : MvPolynomial.aeval yLoc =
          ψCR.comp (Ideal.Quotient.mkₐ A (Ideal.span (Set.range q))) := by
        ext β; simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, yLoc]; rfl
      rw [hcomp_q, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self j)), map_zero]
    rw [hqj0, mul_zero]
  have hP_loc (α : Fin n₀) :
      algebraMap R (Localization.Away s)
        (s ^ (N * d) * w α -
          MvPolynomial.aeval (Sum.elim (fun _ : Unit ↦ s) y) (homogPoly N d (P α))) = 0 := by
    let yLoc : Fin n₁ → Localization.Away s := fun β ↦ ψCR (Ideal.Quotient.mk _ (X β))
    have hmap : algebraMap R (Localization.Away s)
        (MvPolynomial.aeval (Sum.elim (fun _ : Unit ↦ s) y) (homogPoly N d (P α))) =
        MvPolynomial.aeval (Sum.elim (fun _ : Unit ↦ algebraMap R (Localization.Away s) s)
          (fun β ↦ algebraMap R (Localization.Away s) s ^ N * yLoc β))
          (homogPoly N d (P α)) := by
      change ((IsScalarTower.toAlgHom A R (Localization.Away s)).comp
          (MvPolynomial.aeval (Sum.elim (fun _ : Unit ↦ s) y))) (homogPoly N d (P α)) = _
      have hcomp_eval : (IsScalarTower.toAlgHom A R (Localization.Away s)).comp
          (MvPolynomial.aeval (Sum.elim (fun _ : Unit ↦ s) y)) =
          MvPolynomial.aeval (Sum.elim (fun _ : Unit ↦ algebraMap R (Localization.Away s) s)
            (fun β ↦ algebraMap R (Localization.Away s) s ^ N * yLoc β)) := by
        ext v
        cases v with
        | inl u => simp
        | inr β =>
          simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, Sum.elim_inr,
            IsScalarTower.coe_toAlgHom', yLoc]
          rw [hy_eq β, map_pow]
      exact AlgHom.congr_fun hcomp_eval (homogPoly N d (P α))
    rw [map_sub, map_mul, map_pow, hmap, aeval_homogPoly N d (P α) (hd_P α)]
    have hPα : MvPolynomial.aeval yLoc (P α) = algebraMap R (Localization.Away s) (w α) := by
      have hcomp_p : MvPolynomial.aeval yLoc =
          ψCR.comp (Ideal.Quotient.mkₐ A (Ideal.span (Set.range q))) := by
        ext β; simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, yLoc]; rfl
      rw [hcomp_p, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, hP α]
      exact hBC_comm α
    rw [hPα, sub_self]
  have hKq_ex (j : Fin m₁) : ∃ k : ℕ,
      s ^ k * MvPolynomial.aeval (Sum.elim (fun _ : Unit ↦ s) y) (homogPoly N d (q j)) = 0 := by
    obtain ⟨⟨_, ⟨k, rfl⟩⟩, hk⟩ :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers s) (Localization.Away s) _).mp (hq_loc j)
    exact ⟨k, hk⟩
  have hKP_ex (α : Fin n₀) : ∃ k : ℕ,
      s ^ k * (s ^ (N * d) * w α -
        MvPolynomial.aeval (Sum.elim (fun _ : Unit ↦ s) y) (homogPoly N d (P α))) = 0 := by
    obtain ⟨⟨_, ⟨k, rfl⟩⟩, hk⟩ :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers s) (Localization.Away s) _).mp (hP_loc α)
    exact ⟨k, hk⟩
  choose Kq hKq using hKq_ex
  choose KP hKP using hKP_ex
  let K₀ : ℕ := max (Finset.univ.sup Kq) (Finset.univ.sup KP)
  -- Step 2: Assemble variables `Fin n ≃ (Unit ⊕ Fin n₁) ⊕ Fin n₀` and relations `f`, `g`.
  let Var := (Unit ⊕ Fin n₁) ⊕ Fin n₀
  let eVar : Fin (Fintype.card Var) ≃ Var := (Fintype.equivFin Var).symm
  let Rel := Fin m₁ ⊕ Fin n₀
  let eRel : Fin (Fintype.card Rel) ≃ Rel := (Fintype.equivFin Rel).symm
  let n := Fintype.card Var
  let m := Fintype.card Rel
  let renTZ := dcRenTZ (A := A) eVar
  let renW : MvPolynomial (Fin n₀) A →ₐ[A] MvPolynomial (Fin n) A :=
    MvPolynomial.rename (eVar.symm ∘ Sum.inr)
  let Tpoly := dcTpoly (A := A) eVar
  let f := dcF eVar eRel q P N d K₀
  let g : Fin m₀ → MvPolynomial (Fin n) A := fun l ↦ renW (eB_rel l)
  let If : Ideal (MvPolynomial (Fin n) A) := Ideal.span (Set.range f)
  let D₀ := MvPolynomial (Fin n) A ⧸ If
  let q₀ : MvPolynomial (Fin n) A →ₐ[A] D₀ := Ideal.Quotient.mkₐ A If
  let tD₀ : D₀ := Ideal.Quotient.mk If Tpoly
  let LD₀ := Localization.Away tD₀
  let CT := Localization.Away (X () : MvPolynomial Unit Cpres)
  -- Step 3: `(D₀)_T ≃ₐ[A] C[T, T⁻¹]` via `denominator_cleared_loc_equiv`.
  obtain ⟨eLD, heLD⟩ := denominator_cleared_loc_equiv eVar eRel q P N d K₀ hd_q hd_P
  -- Step 4: `T^{L_g} · g l ∈ If` and `det J_f` is a unit in `LD₀`.
  have hg_vanish (l : Fin m₀) : algebraMap D₀ LD₀ (Ideal.Quotient.mk If (g l)) = 0 := by
    apply eLD.injective
    rw [map_zero, heLD (g l)]
    have hcomp_w : (dcToCTPoly eVar q P N).comp renW =
        ((IsScalarTower.toAlgHom A Cpres CT).comp gBC).comp
          (Ideal.Quotient.mkₐ A (Ideal.span (Set.range eB_rel))) := by
      ext α
      simp only [AlgHom.comp_apply, renW, MvPolynomial.rename_X, dcToCTPoly, MvPolynomial.aeval_X,
        Function.comp_apply, dcValCT, Equiv.apply_symm_apply, IsScalarTower.coe_toAlgHom', hP α]
      rfl
    change dcToCTPoly eVar q P N (renW (eB_rel l)) = 0
    rw [← AlgHom.comp_apply, hcomp_w, AlgHom.comp_apply, AlgHom.comp_apply,
      Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self l)),
      map_zero, map_zero]
  have hLg_ex (l : Fin m₀) : ∃ k : ℕ, Tpoly ^ k * g l ∈ If := by
    obtain ⟨⟨_, ⟨k, rfl⟩⟩, hk⟩ :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers tD₀) LD₀ _).mp (hg_vanish l)
    refine ⟨k, ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change q₀ (Tpoly ^ k * g l) = 0
    rw [map_mul, map_pow]
    exact hk
  choose Lg hLg using hLg_ex
  let colF : Fin m → Fin n := fun r ↦
    match eRel r with
    | Sum.inl j => eVar.symm (Sum.inl (Sum.inr (col j)))
    | Sum.inr α => eVar.symm (Sum.inr α)
  have hcolF : Function.Injective colF := by
    intro r₁ r₂ h
    apply eRel.injective
    cases hr₁ : eRel r₁ <;> cases hr₂ : eRel r₂ <;>
      simp only [colF, hr₁, hr₂, EmbeddingLike.apply_eq_iff_eq, reduceCtorEq] at h
    · exact congrArg Sum.inl (hcol (Sum.inr.inj (Sum.inl.inj h)))
    · exact congrArg Sum.inr (Sum.inr.inj h)
  let Jf : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) A) :=
    Matrix.of fun r c ↦ MvPolynomial.pderiv (colF c) (f r)
  let Δf : MvPolynomial (Fin n) A := Matrix.det Jf
  have hΔf_unit : IsUnit (algebraMap D₀ LD₀ (Ideal.Quotient.mk If Δf)) :=
    denominator_cleared_det_unit eVar eRel q P col u_q hu_q N d K₀ hd1 hd_q eLD heLD
  -- Extract `u_J` and `L_J` such that `u_J * Δf - T^{L_J} ∈ If`.
  obtain ⟨v_inv, hv_inv⟩ := hΔf_unit.exists_left_inv
  obtain ⟨⟨u_d, ⟨_, ⟨L₁, rfl⟩⟩⟩, hu_d⟩ :=
    IsLocalization.mk'_surjective (Submonoid.powers tD₀) v_inv
  obtain ⟨u_poly, rfl⟩ := Ideal.Quotient.mk_surjective u_d
  have hrel_ld : algebraMap D₀ LD₀ (Ideal.Quotient.mk If (u_poly * Δf - Tpoly ^ L₁)) = 0 := by
    have hmul := IsLocalization.mk'_spec' LD₀ (Ideal.Quotient.mk If u_poly)
      (⟨tD₀ ^ L₁, ⟨L₁, rfl⟩⟩ : Submonoid.powers tD₀)
    rw [map_sub, map_mul, map_pow, map_sub, map_mul, map_pow, sub_eq_zero]
    calc algebraMap D₀ LD₀ (Ideal.Quotient.mk If u_poly) *
          algebraMap D₀ LD₀ (Ideal.Quotient.mk If Δf)
        = (algebraMap D₀ LD₀ (tD₀ ^ L₁) * v_inv) *
            algebraMap D₀ LD₀ (Ideal.Quotient.mk If Δf) := by
            rw [← hu_d]; congr 1; exact hmul.symm
      _ = algebraMap D₀ LD₀ (tD₀ ^ L₁) *
            (v_inv * algebraMap D₀ LD₀ (Ideal.Quotient.mk If Δf)) := mul_assoc _ _ _
      _ = algebraMap D₀ LD₀ (tD₀ ^ L₁) * 1 := by rw [hv_inv]
      _ = algebraMap D₀ LD₀ (Ideal.Quotient.mk If Tpoly) ^ L₁ := by rw [mul_one, map_pow]
  obtain ⟨⟨_, ⟨L₂, rfl⟩⟩, hL₂⟩ :=
    (IsLocalization.map_eq_zero_iff (Submonoid.powers tD₀) LD₀ _).mp hrel_ld
  let L_J := L₁ + L₂
  have hLJ : (Tpoly ^ L₂ * u_poly) * Δf - Tpoly ^ L_J ∈ If := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have h1 : Ideal.Quotient.mk If ((Tpoly ^ L₂ * u_poly) * Δf - Tpoly ^ L_J) =
        tD₀ ^ L₂ * Ideal.Quotient.mk If (u_poly * Δf - Tpoly ^ L₁) := by
      simp only [map_sub, map_mul, map_pow, tD₀, L_J, pow_add]
      ring
    rw [h1]
    exact hL₂
  -- Choose final `L ≥ max(L_J, max Lg, 1)`.
  let L : ℕ := max (max L_J (Finset.univ.sup Lg)) 1
  have hLJ_le : L_J ≤ L := le_trans (le_max_left _ _) (le_max_left _ _)
  have hLg_le (l : Fin m₀) : Lg l ≤ L :=
    le_trans (Finset.le_sup (Finset.mem_univ l)) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hL1 : 1 ≤ L := le_max_right _ _
  let h : MvPolynomial (Fin n) A := Tpoly ^ L
  have hu_final : (Tpoly ^ (L - L_J) * (Tpoly ^ L₂ * u_poly)) * Δf - h ∈ If := by
    have : (Tpoly ^ (L - L_J) * (Tpoly ^ L₂ * u_poly)) * Δf - h =
        Tpoly ^ (L - L_J) * ((Tpoly ^ L₂ * u_poly) * Δf - Tpoly ^ L_J) := by
      dsimp only [h]
      rw [mul_sub, ← pow_add, Nat.sub_add_cancel hLJ_le, mul_assoc]
    rw [this]
    exact If.mul_mem_left _ hLJ
  obtain ⟨H, hH⟩ := exists_jacobian_right_inv_of_unit_det f colF hcolF
    (Tpoly ^ (L - L_J) * (Tpoly ^ L₂ * u_poly)) h hu_final
  have hg_final (l : Fin m₀) : h * g l ∈ If := by
    have : h * g l = Tpoly ^ (L - Lg l) * (Tpoly ^ Lg l * g l) := by
      dsimp only [h]
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (hLg_le l)]
    rw [this]
    exact If.mul_mem_left _ (hLg l)
  -- Step 5: Construct `D := A[X] ⧸ (f, g)`, `ιD : B → D`, `ψD : D → R`, and `D_h` smooth.
  let Ifg : Ideal (MvPolynomial (Fin n) A) := Ideal.span (Set.range f ∪ Set.range g)
  let D := MvPolynomial (Fin n) A ⧸ Ifg
  let qD : MvPolynomial (Fin n) A →ₐ[A] D := Ideal.Quotient.mkₐ A Ifg
  let ιD_pres : Bpres →ₐ[A] D :=
    Ideal.Quotient.liftₐ (Ideal.span (Set.range eB_rel)) (qD.comp renW) fun p hp ↦ by
      have hker : Ideal.span (Set.range eB_rel) ≤ RingHom.ker (qD.comp renW).toRingHom := by
        rw [Ideal.span_le]
        rintro _ ⟨l, rfl⟩
        change Ideal.Quotient.mk Ifg (g l) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.subset_span (Or.inr ⟨l, rfl⟩)
      exact hker hp
  let ιD : B →ₐ[A] D := ιD_pres.comp eB.symm.toAlgHom
  let valR : Fin n → R := fun k ↦
    match eVar k with
    | Sum.inl (Sum.inl ()) => s
    | Sum.inl (Sum.inr β) => y β
    | Sum.inr α => w α
  let ψPoly : MvPolynomial (Fin n) A →ₐ[A] R := MvPolynomial.aeval valR
  have hψ_renTZ (p : MvPolynomial (Unit ⊕ Fin n₁) A) :
      ψPoly (renTZ p) = MvPolynomial.aeval (Sum.elim (fun _ ↦ s) y) p := by
    simp only [ψPoly, renTZ, dcRenTZ, MvPolynomial.aeval_rename]
    congr 1; ext v; cases v <;> simp [valR]
  have hψ_ker : Ifg ≤ RingHom.ker ψPoly.toRingHom := by
    rw [Ideal.span_le]
    rintro p (⟨r, rfl⟩ | ⟨l, rfl⟩)
    · simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      dsimp only [f, dcF]
      cases hrel : eRel r with
      | inl j =>
        have hle : Kq j ≤ K₀ := le_trans (Finset.le_sup (Finset.mem_univ j)) (le_max_left _ _)
        simp only [map_mul, map_pow, ψPoly, MvPolynomial.aeval_X, dcTpoly, valR,
          Equiv.apply_symm_apply]
        rw [show MvPolynomial.aeval valR (dcRenTZ eVar (homogPoly N d (q j))) =
          MvPolynomial.aeval (Sum.elim (fun _ ↦ s) y) (homogPoly N d (q j)) from hψ_renTZ _]
        rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc, hKq j, mul_zero]
      | inr α =>
        have hle : KP α ≤ K₀ :=
          le_trans (Finset.le_sup (Finset.mem_univ α)) (le_max_right _ _)
        simp only [map_mul, map_pow, map_sub, ψPoly, MvPolynomial.aeval_X, dcTpoly, valR,
          Equiv.apply_symm_apply]
        rw [show MvPolynomial.aeval valR (dcRenTZ eVar (homogPoly N d (P α))) =
          MvPolynomial.aeval (Sum.elim (fun _ ↦ s) y) (homogPoly N d (P α)) from hψ_renTZ _]
        rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc, hKP α, mul_zero]
    · simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, g]
      have hcomp_rw : ψPoly.comp renW =
          φB.comp (Ideal.Quotient.mkₐ A (Ideal.span (Set.range eB_rel))) := by
        ext α
        simp only [AlgHom.comp_apply, renW, MvPolynomial.rename_X, ψPoly, MvPolynomial.aeval_X,
          Function.comp_apply, valR, Equiv.apply_symm_apply, w]
        rfl
      rw [← AlgHom.comp_apply, hcomp_rw, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self l)), map_zero]
  let ψD : D →ₐ[A] R := Ideal.Quotient.liftₐ Ifg ψPoly fun p hp ↦ hψ_ker hp
  have hψD_comp : ψD.comp ιD = φ := by
    have hpres : ψD.comp ιD_pres = φB := by
      apply AlgHom.toRingHom_injective
      apply Ideal.Quotient.ringHom_ext
      apply MvPolynomial.ringHom_ext
      · intro a
        change ψD (ιD_pres (algebraMap A Bpres a)) = φB (algebraMap A Bpres a)
        rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
      · intro α
        change ψPoly (renW (X α)) = w α
        simp [ψPoly, renW, valR]
    ext b
    change ψD (ιD_pres (eB.symm b)) = φ b
    rw [show ψD (ιD_pres (eB.symm b)) = φB (eB.symm b) from AlgHom.congr_fun hpres (eB.symm b)]
    simp [φB]
  have hψD_h : ψD (Ideal.Quotient.mk Ifg h) = s ^ L := by
    change ψPoly (Tpoly ^ L) = s ^ L
    simp [ψPoly, Tpoly, dcTpoly, valR]
  have hCpres_sm : Algebra.Smooth A Cpres := Algebra.Smooth.of_equiv eC.symm
  have hDh_sm : Algebra.Smooth A (Localization.Away (Ideal.Quotient.mk Ifg h)) :=
    denominator_cleared_smooth_away hCpres_sm f g Tpoly L hL1 hg_vanish eLD
  exact ⟨n, m, m₀, L, f, g, h, H, ιD, ψD, hψD_comp, hψD_h, hH, hg_final, hDh_sm⟩

end DenominatorClearing

end Algebra
