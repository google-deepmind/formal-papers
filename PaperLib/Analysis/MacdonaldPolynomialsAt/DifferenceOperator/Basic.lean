module

public import TauCeti.Combinatorics.Young.BetaNumbers
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Alternant

import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant

/-!
# Macdonald q-Shift Automorphisms and Vandermonde-Cleared Difference Operator

This module develops coordinate $q$-shift algebra endomorphisms and unit automorphisms on
multivariate polynomial rings together with the Vandermonde product, first Macdonald eigenvalue,
and Vandermonde-cleared first Macdonald $q$-difference operator over an arbitrary commutative ring,
establishing its rational evaluation formula and principal-specialization telescoping identity.

## Main declarations

- `MvPolynomial.qShift`, `MvPolynomial.qShiftAlgEquiv`: coordinate $q$-shift $R$-algebra
  endomorphism and unit automorphism on `MvPolynomial σ R`, with monomial, homogeneity,
  equivariance, and evaluation API (`MvPolynomial.qShift_eq_aeval_update`,
  `MvPolynomial.qShift_monomial`, `MvPolynomial.IsHomogeneous.qShift`,
  `MvPolynomial.rename_qShift`, `MvPolynomial.aeval_qShift`, `MvPolynomial.eval_qShift`).
- `TauCeti.vandermondeProd`, `TauCeti.vandermondeProd_succ`, `TauCeti.vandermondeProd_eq_alternant`,
  `TauCeti.vandermondeProd_eq_mul_erase`: Vandermonde product, recursive last-variable
  factorization, staircase alternant identification, and coordinate isolation.
- `TauCeti.macdonaldEigenvalue`: first Macdonald difference eigenvalue
  $\sum_{j=0}^{N-1} q^{\mu_j} t^{N - 1 - j}$ and specializations (`TauCeti.macdonaldEigenvalue_bot`,
  `TauCeti.macdonaldEigenvalue_one_left`, `TauCeti.macdonaldEigenvalue_one_right`,
  `TauCeti.macdonaldEigenvalue_self`, `TauCeti.macdonaldEigenvalue_two`).
- `TauCeti.macdonaldClearedOp`, `TauCeti.eval_vandermondeProd_ne_zero`,
  `TauCeti.eval_macdonaldClearedOp_div_vandermondeProd`,
  `TauCeti.eval_principal_macdonaldClearedOp`: Vandermonde-cleared first Macdonald difference
  operator, rational evaluation formula at injective tuples, and principal-specialization
  telescoping at $x_k = t^{N - k}$.

## Source correspondence

- foundational $q$-shift automorphisms and
  Vandermonde-cleared first Macdonald difference operator.
- `MvPolynomial.qShift`,
  `MvPolynomial.qShiftAlgEquiv`, `TauCeti.vandermondeProd`, `TauCeti.macdonaldEigenvalue`,
  `TauCeti.macdonaldClearedOp`.
- `MvPolynomial.qShift_eq_aeval_update`,
  `MvPolynomial.qShift_monomial`, `MvPolynomial.qShift_one_left`, `MvPolynomial.qShift_mul_left`,
  `MvPolynomial.qShift_comm`, `MvPolynomial.qShiftAlgEquiv_apply`,
  `MvPolynomial.qShiftAlgEquiv_symm_apply`, `MvPolynomial.IsHomogeneous.qShift`,
  `MvPolynomial.rename_qShift`, `MvPolynomial.aeval_qShift`, `MvPolynomial.eval_qShift`.
- `TauCeti.vandermondeProd_succ`,
  `TauCeti.vandermondeProd_eq_alternant`, `TauCeti.vandermondeProd_eq_mul_erase`,
  `TauCeti.eval_vandermondeProd_ne_zero`, `TauCeti.eval_macdonaldClearedOp_div_vandermondeProd`,
  `TauCeti.eval_principal_macdonaldClearedOp`.

## References

* Masatoshi Noumi, Ayako Sano, *An infinite family of higher-order difference operators that
  commute with Ruijsenaars operators of type A*, arXiv:2012.03135 (2021) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

namespace MvPolynomial

section CommSemiring

variable {σ τ R S : Type*} [CommSemiring R] [CommSemiring S]

/-- For a scalar $q \in R$ and an index $i : \sigma$, the coordinate $q$-shift $R$-algebra
endomorphism on $R[X_\sigma]$ sends $X_i$ to $q X_i$ and fixes $X_j$ for every $j \neq i$. -/
noncomputable def qShift (q : R) (i : σ) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R := by
  classical
  exact aeval (Function.update X i (C q * X i))

/-- Under decidable equality on $\sigma$, `MvPolynomial.qShift` is evaluation at the family
updating `MvPolynomial.X` at coordinate $i$ to $q X_i$. -/
theorem qShift_eq_aeval_update [DecidableEq σ] (q : R) (i : σ) :
    qShift q i = aeval (Function.update (X : σ → MvPolynomial σ R) i (C q * X i)) :=
  algHom_ext fun j ↦ by classical simp only [qShift, aeval_X]; by_cases h : j = i <;> simp [h]

/-- Applying `MvPolynomial.qShift q i` to the $i$-th indeterminate multiplies $X_i$ by $q$. -/
@[simp, grind =]
theorem qShift_X_self (q : R) (i : σ) : qShift q i (X i) = C q * X i := by classical simp [qShift]

/-- Applying `MvPolynomial.qShift q i` fixes every indeterminate $X_j$ with $j \neq i$. -/
@[simp, grind =]
theorem qShift_X_of_ne (q : R) {i j : σ} (h : j ≠ i) : qShift q i (X j) = X j := by
  classical simp [qShift, h]

/-- Under decidable equality on $\sigma$, `MvPolynomial.qShift` multiplies $X_j$ by $q$ when
$j = i$ and leaves $X_j$ unchanged otherwise. -/
theorem qShift_X [DecidableEq σ] (q : R) (i j : σ) :
    qShift q i (X j) = if j = i then C q * X i else X j := by
  by_cases h : j = i <;> simp [h]

/-- Coordinate $q$-shift fixes constant polynomials `C r`. -/
@[grind =]
theorem qShift_C (q : R) (i : σ) (r : R) : qShift q i (C r) = C r := by simp

/-- Applying `MvPolynomial.qShift` at coordinate $i$ scales a monomial $c X^d$ by $q^{d_i}$. -/
@[simp, grind =]
theorem qShift_monomial (q : R) (i : σ) (d : σ →₀ ℕ) (c : R) :
    qShift q i (monomial d c) = monomial d (c * q ^ d i) := by
  classical
  rw [monomial_eq, map_mul, qShift_C, Finsupp.prod, map_prod]
  have hprod : ∏ x ∈ d.support, qShift q i (X x ^ d x) =
      C (q ^ d i) * ∏ x ∈ d.support, (X x : MvPolynomial σ R) ^ d x := by
    by_cases hi : i ∈ d.support
    · rw [← Finset.mul_prod_erase _ _ hi,
        ← Finset.mul_prod_erase d.support (fun x ↦ X x ^ d x) hi,
        map_pow, qShift_X_self, mul_pow, ← map_pow, mul_assoc]
      congr 2
      exact Finset.prod_congr rfl fun x hx ↦ by
        rw [map_pow, qShift_X_of_ne q (Finset.ne_of_mem_erase hx)]
    · rw [Finsupp.notMem_support_iff.mp hi, pow_zero, map_one, one_mul]
      exact Finset.prod_congr rfl fun x hx ↦ by
        have hne : x ≠ i := fun h ↦ hi (h ▸ hx)
        rw [map_pow, qShift_X_of_ne q hne]
  rw [hprod, ← mul_assoc, ← map_mul, ← Finsupp.prod, ← monomial_eq]

/-- The coefficient of $X^d$ in `MvPolynomial.qShift q i f` equals `f.coeff d * q ^ d i`. -/
@[simp, grind =]
theorem coeff_qShift (q : R) (i : σ) (f : MvPolynomial σ R) (d : σ →₀ ℕ) :
    (qShift q i f).coeff d = f.coeff d * q ^ d i := by
  classical
  conv_lhs => rw [f.as_sum]
  rw [map_sum, coeff_sum]; simp only [qShift_monomial, coeff_monomial]; rw [Finset.sum_ite_eq]
  by_cases hd : d ∈ f.support
  · rw [ite_eq_left hd]
  · rw [ite_eq_right hd, Finsupp.notMem_support_iff.mp hd, zero_mul]

/-- Coordinate $1$-shift acts as the identity on every multivariate polynomial. -/
@[simp, grind =]
theorem qShift_one_left (i : σ) (f : MvPolynomial σ R) : qShift (1 : R) i f = f := by
  have h : qShift (1 : R) i = AlgHom.id R (MvPolynomial σ R) :=
    algHom_ext fun j ↦ by by_cases hj : j = i <;> simp [hj]
  exact DFunLike.congr_fun h f

/-- Coordinate $q$-shifts at the same variable compose multiplicatively in the shift parameter:
$T_{q_1 q_2, i}(f) = T_{q_1, i}(T_{q_2, i}(f))$. -/
theorem qShift_mul_left (q₁ q₂ : R) (i : σ) (f : MvPolynomial σ R) :
    qShift (q₁ * q₂) i f = qShift q₁ i (qShift q₂ i f) := by
  have h : qShift (q₁ * q₂) i = (qShift q₁ i).comp (qShift q₂ i) := algHom_ext fun j ↦ by
    by_cases hj : j = i; · subst hj; simp only [AlgHom.coe_comp, Function.comp_apply,
      qShift_X_self, map_mul, qShift_C, ← mul_assoc]; rw [mul_comm (C q₁) (C q₂)]
    simp [hj]
  exact DFunLike.congr_fun h f

/-- Coordinate $q$-shifts at arbitrary variables and parameters commute over any commutative
semiring. -/
theorem qShift_comm (q₁ q₂ : R) (i j : σ) (f : MvPolynomial σ R) :
    qShift q₁ i (qShift q₂ j f) = qShift q₂ j (qShift q₁ i f) := by
  have h : (qShift q₁ i).comp (qShift q₂ j) = (qShift q₂ j).comp (qShift q₁ i) :=
    algHom_ext fun k ↦ by
      by_cases hkj : k = j <;> by_cases hki : k = i
      · subst hkj; subst hki
        simp only [AlgHom.coe_comp, Function.comp_apply, qShift_X_self, map_mul, qShift_C,
          ← mul_assoc]
        rw [mul_comm (C q₁) (C q₂)]
      · subst hkj; simp [hki]
      · subst hki; simp [hkj]
      · simp [hkj, hki]
  exact DFunLike.congr_fun h f

/-- For a unit $q \in R^\times$ and a coordinate $i : \sigma$, `MvPolynomial.qShiftAlgEquiv q i`
is the $R$-algebra automorphism of $R[X_\sigma]$ sending $X_i \mapsto q X_i$ with inverse given by
shifting by $q^{-1}$. -/
noncomputable def qShiftAlgEquiv (q : Rˣ) (i : σ) :
    MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R :=
  AlgEquiv.ofAlgHom (qShift (q : R) i) (qShift (↑q⁻¹ : R) i)
    (AlgHom.ext fun f ↦ by simp [← qShift_mul_left])
    (AlgHom.ext fun f ↦ by simp [← qShift_mul_left])

/-- Forward action of `MvPolynomial.qShiftAlgEquiv q i` agrees with `MvPolynomial.qShift q i`. -/
@[simp, grind =]
theorem qShiftAlgEquiv_apply (q : Rˣ) (i : σ) (f : MvPolynomial σ R) :
    qShiftAlgEquiv q i f = qShift (q : R) i f := rfl

/-- Inverse evaluation of `MvPolynomial.qShiftAlgEquiv q i` applies `MvPolynomial.qShift q⁻¹ i`. -/
@[simp, grind =]
theorem qShiftAlgEquiv_symm_apply (q : Rˣ) (i : σ) (f : MvPolynomial σ R) :
    (qShiftAlgEquiv q i).symm f = qShift (↑q⁻¹ : R) i f := rfl

/-- Shifting by the unit `1 : Rˣ` yields the identity algebra automorphism `AlgEquiv.refl`. -/
@[simp]
theorem qShiftAlgEquiv_one (i : σ) : qShiftAlgEquiv (1 : Rˣ) i = AlgEquiv.refl := by ext f; simp

/-- Coordinate $q$-shift automorphisms at the same index multiply according to unit multiplication:
shifting by $q_2$ then $q_1$ equals shifting by $q_1 q_2$. -/
theorem qShiftAlgEquiv_mul (q₁ q₂ : Rˣ) (i : σ) :
    qShiftAlgEquiv (q₁ * q₂) i = (qShiftAlgEquiv q₂ i).trans (qShiftAlgEquiv q₁ i) := by
  ext f; simp [qShift_mul_left]

/-- Coordinate $q$-shift preserves homogeneity of any degree $n$. -/
theorem IsHomogeneous.qShift {f : MvPolynomial σ R} {n : ℕ} (hf : f.IsHomogeneous n)
    (q : R) (i : σ) : (MvPolynomial.qShift q i f).IsHomogeneous n :=
  fun _ hd ↦ hf fun h0 ↦ hd (by rw [coeff_qShift, h0, zero_mul])

/-- Mapping coefficients along a semiring homomorphism $\varphi : R \to+* S$ intertwines
`MvPolynomial.qShift q i` with `MvPolynomial.qShift (φ q) i`. -/
theorem map_qShift (φ : R →+* S) (q : R) (i : σ) (f : MvPolynomial σ R) :
    map φ (qShift q i f) = qShift (φ q) i (map φ f) := by
  have h : (map φ).comp (qShift q i).toRingHom = (qShift (φ q) i).toRingHom.comp (map φ) :=
    ringHom_ext (fun _ ↦ by simp) fun j ↦ by by_cases hj : j = i <;> simp [hj]
  exact DFunLike.congr_fun h f

/-- Variable renaming along an injective map intertwines coordinate $q$-shifts:
$\mathrm{rename}\,\pi (T_{q,i} f) = T_{q, \pi(i)} (\mathrm{rename}\,\pi f)$. -/
theorem rename_qShift {π : σ → τ} (hπ : Function.Injective π) (q : R) (i : σ)
    (f : MvPolynomial σ R) :
    rename π (qShift q i f) = qShift q (π i) (rename π f) := by
  have h : (rename π).comp (qShift q i) = (qShift q (π i)).comp (rename π) := algHom_ext fun j ↦ by
    by_cases hj : j = i; · subst hj; simp
    simp [hj, hπ.ne hj]
  exact DFunLike.congr_fun h f

/-- Evaluating a $q$-shifted polynomial in any commutative $R$-algebra $A$ rescales the $i$-th
evaluation coordinate by $q$. -/
theorem aeval_qShift {A : Type*} [CommSemiring A] [Algebra R A] [DecidableEq σ]
    (x : σ → A) (q : R) (i : σ) (f : MvPolynomial σ R) :
    aeval x (qShift q i f) = aeval (Function.update x i (q • x i)) f := by
  have h : (aeval x).comp (qShift q i) = aeval (Function.update x i (q • x i)) :=
    algHom_ext fun j ↦ by
      by_cases hj : j = i; · subst hj; simp [Algebra.smul_def]
      simp [hj]
  exact DFunLike.congr_fun h f

/-- Evaluating a $q$-shifted polynomial at $x : \sigma \to R$ agrees with evaluating the original
polynomial at the point obtained by scaling $x_i$ by $q$. -/
theorem eval_qShift [DecidableEq σ] (x : σ → R) (q : R) (i : σ) (f : MvPolynomial σ R) :
    eval x (qShift q i f) = eval (Function.update x i (q * x i)) f :=
  aeval_qShift x q i f

end CommSemiring

end MvPolynomial

namespace TauCeti

open MvPolynomial Finset

section Vandermonde

/-- The **Vandermonde product** $\Delta_N(X) = \prod_{0 \le k < l < N} (X_k - X_l)$ in $N$
variables over a commutative ring $R$. -/
noncomputable def vandermondeProd (N : ℕ) (R : Type*) [CommRing R] : MvPolynomial (Fin N) R :=
  ∏ k : Fin N, ∏ l ∈ Finset.Ioi k, (MvPolynomial.X k - MvPolynomial.X l)

/-- Explicit product formula defining `TauCeti.vandermondeProd` over a commutative ring $R$. -/
theorem vandermondeProd_def (N : ℕ) (R : Type*) [CommRing R] :
    vandermondeProd N R =
      ∏ k : Fin N, ∏ l ∈ Finset.Ioi k, (MvPolynomial.X k - MvPolynomial.X l) := rfl

/-- The $0$-variable Vandermonde product equals $1$. -/
@[simp, grind =]
theorem vandermondeProd_zero (R : Type*) [CommRing R] : vandermondeProd 0 R = 1 := by
  simp [vandermondeProd_def]

/-- The $1$-variable Vandermonde product equals $1$. -/
@[simp, grind =]
theorem vandermondeProd_one (R : Type*) [CommRing R] : vandermondeProd 1 R = 1 := by
  rw [vandermondeProd_def, Fin.prod_univ_one]
  have h : (Finset.Ioi (0 : Fin 1)) = ∅ := by ext l; simp [Fin.eq_zero l]
  rw [h, prod_empty]

/-- In two variables, the Vandermonde product equals $X_0 - X_1$. -/
theorem vandermondeProd_two (R : Type*) [CommRing R] :
    vandermondeProd 2 R = MvPolynomial.X 0 - MvPolynomial.X 1 := by
  rw [vandermondeProd_def, Fin.prod_univ_two, (by decide : Finset.Ioi (0 : Fin 2) = {1}),
    (by decide : Finset.Ioi (1 : Fin 2) = ∅), prod_singleton, prod_empty, mul_one]

/-- Splitting off the last variable `X (Fin.last n)` factors `TauCeti.vandermondeProd (n + 1) R`
into $\prod_{k=0}^{n-1} (X_k - X_n)$ times the renamed $n$-variable Vandermonde product. -/
theorem vandermondeProd_succ (n : ℕ) (R : Type*) [CommRing R] :
    vandermondeProd (n + 1) R =
      (∏ k : Fin n, (X k.castSucc - X (Fin.last n))) *
        rename Fin.castSucc (vandermondeProd n R) := by
  simp only [vandermondeProd_def, map_prod, map_sub, rename_X]
  rw [Fin.prod_univ_castSucc, (by ext l; simp [Fin.le_last] : Ioi (Fin.last n) = ∅),
    prod_empty, mul_one, ← prod_mul_distrib]
  refine prod_congr rfl fun k _ ↦ ?_
  let emb : Fin n ↪ Fin (n + 1) := ⟨Fin.castSucc, Fin.castSucc_injective n⟩
  have hset : Ioi k.castSucc = insert (Fin.last n) ((Ioi k).map emb) := by
    ext l; refine Fin.lastCases (by simp [Fin.castSucc_lt_last])
      (fun m ↦ by simp [emb, Fin.castSucc_lt_castSucc_iff, (Fin.castSucc_lt_last m).ne]) l
  rw [hset, prod_insert (by simp [emb, (Fin.castSucc_lt_last _).ne]), prod_map]; rfl

/-- The Vandermonde product $\prod_{k < l} (X_k - X_l)$ coincides with the staircase alternant
$a_\delta$ for $\delta_j = N - 1 - j$. -/
theorem vandermondeProd_eq_alternant (N : ℕ) (R : Type*) [CommRing R] :
    vandermondeProd N R = alternant (Fin N) R (fun j : Fin N ↦ N - 1 - (j : ℕ)) := by
  have hbot : ∀ i, (⊥ : _root_.YoungDiagram).rowLen i = 0 := fun i ↦ Nat.eq_zero_of_not_pos
    fun h ↦ _root_.YoungDiagram.notMem_bot _ (_root_.YoungDiagram.mem_iff_lt_rowLen.mpr h)
  have hbotc : (⊥ : _root_.YoungDiagram).colLen 0 = 0 := Nat.eq_zero_of_not_pos
    fun h ↦ _root_.YoungDiagram.notMem_bot _ (_root_.YoungDiagram.mem_iff_lt_colLen.mpr h)
  induction N with
  | zero => rw [vandermondeProd_zero, alternant_def]; simp
  | succ n ih =>
    have hshapes : _root_.YoungDiagram.interlacingShapes n ⊥ = {⊥} := by
      ext ν; simp only [_root_.YoungDiagram.mem_interlacingShapes, mem_singleton]
      refine ⟨fun h ↦ le_bot_iff.mp h.1.le, ?_⟩
      rintro rfl
      exact ⟨_root_.YoungDiagram.interlacedBy_iff.mpr fun i ↦ by simp [hbot], by simp [hbotc]⟩
    have hvan : alternant (Fin (n + 1)) R (fun j ↦ n - (j : ℕ)) =
        (∏ i : Fin n, (X i.castSucc - X (Fin.last n))) *
          rename Fin.castSucc (alternant (Fin n) R fun j ↦ n - 1 - (j : ℕ)) := by
      simpa [hshapes, hbot, _root_.YoungDiagram.betaNumber_def] using
        alternant_eq_prod_mul_sum_interlacingShapes (R := R) n ⊥ (by simp [hbotc])
    simp only [Nat.add_sub_cancel]
    rw [vandermondeProd_succ, ih, hvan]

/-- Isolating coordinate $i \in \mathrm{Fin}\,N$ in the Vandermonde product factors $\Delta_N(X)$
into $(-1)^i$, the sub-Vandermonde product avoiding $i$, and $\prod_{j \neq i} (X_i - X_j)$. -/
theorem vandermondeProd_eq_mul_erase {N : ℕ} {R : Type*} [CommRing R] (i : Fin N) :
    vandermondeProd N R =
      (-1) ^ (i : ℕ) *
        (∏ k : Fin N, ∏ l ∈ (Finset.Ioi k).filter (fun l ↦ k ≠ i ∧ l ≠ i),
          (MvPolynomial.X k - MvPolynomial.X l)) *
        ∏ j ∈ Finset.univ.erase i, (MvPolynomial.X i - MvPolynomial.X j) := by
  rw [vandermondeProd_def]
  have hsplit : ∀ k : Fin N,
      ∏ l ∈ Ioi k, (X k - X l : MvPolynomial (Fin N) R) =
        (∏ l ∈ (Ioi k).filter (fun l ↦ k ≠ i ∧ l ≠ i), (X k - X l)) *
          ∏ l ∈ (Ioi k).filter (fun l ↦ ¬(k ≠ i ∧ l ≠ i)), (X k - X l) :=
    fun k ↦ (prod_filter_mul_prod_filter_not (Ioi k) (fun l ↦ k ≠ i ∧ l ≠ i) _).symm
  simp_rw [hsplit, prod_mul_distrib]
  have hrem : (∏ k : Fin N, ∏ l ∈ (Ioi k).filter (fun l ↦ ¬(k ≠ i ∧ l ≠ i)),
        (X k - X l : MvPolynomial (Fin N) R)) =
      (-1) ^ (i : ℕ) * ∏ j ∈ univ.erase i, (X i - X j) := by
    have hfac : ∀ k : Fin N,
        (∏ l ∈ (Ioi k).filter (fun l ↦ ¬(k ≠ i ∧ l ≠ i)),
          (X k - X l : MvPolynomial (Fin N) R)) =
          if k < i then (X k - X i) else if k = i then ∏ l ∈ Ioi i, (X i - X l) else 1 := by
      intro k
      rcases lt_trichotomy k i with hki | rfl | hik
      · rw [ite_eq_left hki]
        have hf : (Ioi k).filter (fun l ↦ ¬(k ≠ i ∧ l ≠ i)) = {i} := by
          ext l; simp only [mem_filter, mem_Ioi, not_and_or, not_not, mem_singleton]
          exact ⟨fun ⟨_, h⟩ ↦ h.elim (fun h' ↦ absurd h' hki.ne) id,
            fun h ↦ ⟨h ▸ hki, Or.inr h⟩⟩
        rw [hf, prod_singleton]
      · simp only [lt_irrefl, ite_false, ite_true]
        have hf : (Ioi k).filter (fun l ↦ ¬(k ≠ k ∧ l ≠ k)) = Ioi k := by ext l; simp
        rw [hf]
      · rw [ite_eq_right hik.asymm, ite_eq_right hik.ne']
        have hf : (Ioi k).filter (fun l ↦ ¬(k ≠ i ∧ l ≠ i)) = ∅ := by
          ext l; simp only [mem_filter, mem_Ioi, not_and_or, not_not]
          refine ⟨?_, fun h ↦ absurd h (notMem_empty l)⟩
          exact fun ⟨hkl, h⟩ ↦ False.elim (h.elim hik.ne' fun hli ↦ hik.asymm (hli ▸ hkl))
        rw [hf, prod_empty]
    simp_rw [hfac]
    rw [← prod_filter_mul_prod_filter_not univ (· < i)]
    have hlt : ∏ k ∈ univ.filter (· < i),
        (if k < i then (X k - X i : MvPolynomial (Fin N) R)
          else if k = i then ∏ l ∈ Ioi i, (X i - X l) else 1) =
        (-1) ^ (i : ℕ) * ∏ k ∈ Iio i, (X i - X k) := by
      have hf1 : univ.filter (· < i) = Iio i := by ext k; simp
      rw [hf1]
      trans (∏ k ∈ Iio i, ((-1 : MvPolynomial (Fin N) R) * (X i - X k)))
      · exact prod_congr rfl fun k hk ↦ by rw [ite_eq_left (mem_Iio.mp hk)]; ring
      · rw [prod_mul_distrib, prod_const, Fin.card_Iio]
    have hge : ∏ k ∈ univ.filter (fun k ↦ ¬k < i),
        (if k < i then (X k - X i : MvPolynomial (Fin N) R)
          else if k = i then ∏ l ∈ Ioi i, (X i - X l) else 1) =
        ∏ l ∈ Ioi i, (X i - X l) := by
      rw [prod_eq_single i]
      · simp
      · intro k hk hki; simp only [mem_filter, mem_univ, true_and] at hk
        rw [ite_eq_right hk, ite_eq_right hki]
      · exact fun hi ↦ absurd (mem_filter.mpr ⟨mem_univ i, lt_irrefl i⟩) hi
    have hunion : Iio i ∪ Ioi i = univ.erase i := by
      ext j; simp only [mem_union, mem_Iio, mem_Ioi, mem_erase, mem_univ, and_true]
      exact ne_iff_lt_or_gt.symm
    have hdisj : Disjoint (Iio i) (Ioi i) :=
      disjoint_left.mpr fun _ hj1 hj2 ↦ (mem_Iio.mp hj1).asymm (mem_Ioi.mp hj2)
    rw [hlt, hge, mul_assoc, ← prod_union hdisj, hunion]
  rw [hrem]; ring

/-- Mapping coefficients along a ring homomorphism preserves `TauCeti.vandermondeProd`. -/
@[simp, grind =]
theorem map_vandermondeProd {N : ℕ} {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    MvPolynomial.map φ (vandermondeProd N R) = vandermondeProd N S := by
  simp [vandermondeProd_def]

end Vandermonde

section Eigenvalue

variable {R : Type*} [CommSemiring R]

/-- The **first Macdonald difference eigenvalue** $\sum_{j=0}^{N-1} q^{\mu_j} t^{N - 1 - j}$
associated to a Young diagram $\mu$ in $N$ variables over a commutative semiring $R$. -/
def macdonaldEigenvalue (N : ℕ) (q t : R) (μ : _root_.YoungDiagram) : R :=
  ∑ j : Fin N, q ^ μ.rowLen j * t ^ (N - 1 - (j : ℕ))

/-- Explicit sum formula defining `TauCeti.macdonaldEigenvalue` over a commutative semiring $R$. -/
theorem macdonaldEigenvalue_def (N : ℕ) (q t : R) (μ : _root_.YoungDiagram) :
    macdonaldEigenvalue N q t μ = ∑ j : Fin N, q ^ μ.rowLen j * t ^ (N - 1 - (j : ℕ)) := rfl

/-- For the empty Young diagram `⊥`, the first Macdonald eigenvalue equals
$\sum_{j=0}^{N-1} t^{N - 1 - j}$. -/
@[simp, grind =]
theorem macdonaldEigenvalue_bot (N : ℕ) (q t : R) :
    macdonaldEigenvalue N q t ⊥ = ∑ j : Fin N, t ^ (N - 1 - (j : ℕ)) := by
  have hbot : ∀ i, (⊥ : _root_.YoungDiagram).rowLen i = 0 := fun i ↦ Nat.eq_zero_of_not_pos
    fun h ↦ _root_.YoungDiagram.notMem_bot _ (_root_.YoungDiagram.mem_iff_lt_rowLen.mpr h)
  simp [macdonaldEigenvalue_def, hbot]

/-- At $q = 1$, the first Macdonald eigenvalue is independent of $\mu$ and equals
$\sum_{j=0}^{N-1} t^{N - 1 - j}$. -/
@[simp, grind =] theorem macdonaldEigenvalue_one_left (N : ℕ) (t : R) (μ : _root_.YoungDiagram) :
    macdonaldEigenvalue N 1 t μ = ∑ j : Fin N, t ^ (N - 1 - (j : ℕ)) := by
  simp [macdonaldEigenvalue_def]

/-- At $t = 1$, the first Macdonald eigenvalue simplifies to $\sum_{j=0}^{N-1} q^{\mu_j}$. -/
@[simp, grind =] theorem macdonaldEigenvalue_one_right (N : ℕ) (q : R) (μ : _root_.YoungDiagram) :
    macdonaldEigenvalue N q 1 μ = ∑ j : Fin N, q ^ μ.rowLen j := by
  simp [macdonaldEigenvalue_def]

/-- Along the Schur specialization $t = q$, the Macdonald eigenvalue equals
$\sum_{j=0}^{N-1} q^{\beta_j(\mu)}$ where $\beta_j(\mu) = \mu_j + (N - 1 - j)$ are the
beta-numbers of $\mu$ relative to $N$. -/
theorem macdonaldEigenvalue_self (N : ℕ) (q : R) (μ : _root_.YoungDiagram) :
    macdonaldEigenvalue N q q μ = ∑ j : Fin N, q ^ μ.betaNumber N j := by
  rw [macdonaldEigenvalue_def]
  exact sum_congr rfl fun j _ ↦ by rw [_root_.YoungDiagram.betaNumber_def, pow_add]

/-- In two variables, `TauCeti.macdonaldEigenvalue` equals $q^{\mu_0} t + q^{\mu_1}$. -/
theorem macdonaldEigenvalue_two (q t : R) (μ : _root_.YoungDiagram) :
    macdonaldEigenvalue 2 q t μ = q ^ μ.rowLen 0 * t + q ^ μ.rowLen 1 := by
  rw [macdonaldEigenvalue_def, Fin.sum_univ_two]; simp

end Eigenvalue

section ClearedOperator

/-- The **Vandermonde-cleared first Macdonald difference operator** $\widetilde{D}_N^1(q, t)$ on
$R[X_0, \dots, X_{N-1}]$, obtained by clearing denominators in $\Delta_N(X) \cdot D_N^1(q, t)$ via
`TauCeti.vandermondeProd_eq_mul_erase` so that it acts polynomial-linearly over an arbitrary
commutative ring $R$. -/
noncomputable def macdonaldClearedOp {N : ℕ} {R : Type*} [CommRing R] (q t : R) :
    MvPolynomial (Fin N) R →ₗ[R] MvPolynomial (Fin N) R where
  toFun f :=
    ∑ i : Fin N,
      (-1) ^ (i : ℕ) *
        (∏ k : Fin N, ∏ l ∈ (Finset.Ioi k).filter (fun l ↦ k ≠ i ∧ l ≠ i),
          (MvPolynomial.X k - MvPolynomial.X l)) *
        (∏ j ∈ Finset.univ.erase i, (MvPolynomial.C t * MvPolynomial.X i - MvPolynomial.X j)) *
        MvPolynomial.qShift q i f
  map_add' f g := by simp only [map_add, mul_add, Finset.sum_add_distrib]
  map_smul' r f := by
    simp only [AlgHom.map_smul_of_tower, RingHom.id_apply, mul_smul_comm, Finset.smul_sum]

/-- Explicit sum formula for `TauCeti.macdonaldClearedOp` applied to a polynomial $f$. -/
theorem macdonaldClearedOp_apply {N : ℕ} {R : Type*} [CommRing R] (q t : R)
    (f : MvPolynomial (Fin N) R) :
    macdonaldClearedOp q t f =
      ∑ i : Fin N,
        (-1) ^ (i : ℕ) *
          (∏ k : Fin N, ∏ l ∈ (Finset.Ioi k).filter (fun l ↦ k ≠ i ∧ l ≠ i),
            (MvPolynomial.X k - MvPolynomial.X l)) *
          (∏ j ∈ Finset.univ.erase i,
            (MvPolynomial.C t * MvPolynomial.X i - MvPolynomial.X j)) *
          MvPolynomial.qShift q i f :=
  rfl

/-- Mapping coefficients along a ring homomorphism $\varphi : R \to+* S$ intertwines
`TauCeti.macdonaldClearedOp q t` with `TauCeti.macdonaldClearedOp (φ q) (φ t)`. -/
theorem map_macdonaldClearedOp {N : ℕ} {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (q t : R) (f : MvPolynomial (Fin N) R) :
    MvPolynomial.map φ (macdonaldClearedOp q t f) =
      macdonaldClearedOp (φ q) (φ t) (MvPolynomial.map φ f) := by
  simp only [macdonaldClearedOp_apply, map_sum, map_mul, map_pow, map_neg, map_one, map_prod,
    map_sub, map_C, map_X, map_qShift]

/-- Explicit two-variable formula for `TauCeti.macdonaldClearedOp`:
$\widetilde{D}_2^1(q, t)(f) = (t X_0 - X_1) T_{q, 0} f - (t X_1 - X_0) T_{q, 1} f$. -/
theorem macdonaldClearedOp_two_apply {R : Type*} [CommRing R] (q t : R)
    (f : MvPolynomial (Fin 2) R) :
    macdonaldClearedOp q t f =
      (MvPolynomial.C t * MvPolynomial.X 0 - MvPolynomial.X 1) * MvPolynomial.qShift q 0 f -
        (MvPolynomial.C t * MvPolynomial.X 1 - MvPolynomial.X 0) * MvPolynomial.qShift q 1 f := by
  rw [macdonaldClearedOp_apply, Fin.sum_univ_two]
  have hf (a b : Fin 2) : (Ioi a).filter (fun l ↦ a ≠ b ∧ l ≠ b) = ∅ := by
    fin_cases a <;> fin_cases b <;> decide
  simp only [Fin.prod_univ_two, hf, (by decide : (univ : Finset (Fin 2)).erase 0 = {1}),
    (by decide : (univ : Finset (Fin 2)).erase 1 = {0}), prod_empty, prod_singleton,
    Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one, one_mul]; ring

/-- Evaluating `TauCeti.vandermondeProd` at a point $x : \mathrm{Fin}\,N \to K$ with pairwise
distinct coordinates in an integral domain $K$ yields a nonzero element. -/
theorem eval_vandermondeProd_ne_zero {N : ℕ} {K : Type*} [CommRing K] [IsDomain K]
    {x : Fin N → K} (hx : Function.Injective x) :
    MvPolynomial.eval x (vandermondeProd N K) ≠ 0 := by
  rw [vandermondeProd_def, map_prod]
  refine prod_ne_zero_iff.mpr fun k _ ↦ ?_
  rw [map_prod]; refine prod_ne_zero_iff.mpr fun l hl ↦ ?_
  rw [map_sub, eval_X, eval_X]; exact sub_ne_zero.mpr (hx.ne (mem_Ioi.mp hl).ne)

/-- Over a field $K$, dividing the evaluation of `TauCeti.macdonaldClearedOp q t f` by the nonzero
Vandermonde evaluation at any injective tuple $x : \mathrm{Fin}\,N \to K$ recovers Macdonald's
rational first difference operator
$\sum_{i=0}^{N-1} \left(\prod_{j \neq i} \frac{t x_i - x_j}{x_i - x_j}\right) f(x_0, \dots,
q x_i, \dots, x_{N-1})$. -/
theorem eval_macdonaldClearedOp_div_vandermondeProd {N : ℕ} {K : Type*} [Field K]
    (q t : K) (f : MvPolynomial (Fin N) K) {x : Fin N → K} (hx : Function.Injective x) :
    MvPolynomial.eval x (macdonaldClearedOp q t f) /
        MvPolynomial.eval x (vandermondeProd N K) =
      ∑ i : Fin N,
        (∏ j ∈ Finset.univ.erase i, ((t * x i - x j) / (x i - x j))) *
          MvPolynomial.eval (Function.update x i (q * x i)) f := by
  have hv_ne : eval x (vandermondeProd N K) ≠ 0 := eval_vandermondeProd_ne_zero hx
  rw [macdonaldClearedOp_apply, map_sum, div_eq_mul_inv, Finset.sum_mul]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← div_eq_mul_inv]
  have hv_i : eval x (vandermondeProd N K) =
      ((-1) ^ (i : ℕ) *
        ∏ k : Fin N, ∏ l ∈ (Ioi k).filter (fun l ↦ k ≠ i ∧ l ≠ i), (x k - x l)) *
        ∏ j ∈ univ.erase i, (x i - x j) := by
    simpa [map_mul, map_pow, map_neg, map_one, map_prod, map_sub, eval_X] using
      congrArg (eval x) (vandermondeProd_eq_mul_erase (R := K) i)
  have hA_ne : (-1 : K) ^ (i : ℕ) *
      (∏ k : Fin N, ∏ l ∈ (Ioi k).filter (fun l ↦ k ≠ i ∧ l ≠ i), (x k - x l)) ≠ 0 :=
    fun h0 ↦ hv_ne (by rw [hv_i, h0, zero_mul])
  simp only [map_mul, map_pow, map_neg, map_one, map_prod, map_sub, eval_C, eval_X, eval_qShift]
  rw [hv_i, mul_assoc ((-1 : K) ^ (i : ℕ) * _), mul_div_mul_left _ _ hA_ne,
    ← div_mul_eq_mul_div, prod_div_distrib]

/-- **Principal-specialization telescoping for `TauCeti.macdonaldClearedOp`.** Evaluating at the
geometric progression $x_k = t^{N - k}$ ($0 \le k \le N$) over any commutative ring $R$ annihilates
every summand $i \neq 0$ via the factor $t x_i - x_{i - 1} = 0$, leaving only the $i = 0$ term and
telescoping the product ratio into $\sum_{m=0}^N t^m$. -/
theorem eval_principal_macdonaldClearedOp {N : ℕ} {R : Type*} [CommRing R]
    (q t : R) (f : MvPolynomial (Fin (N + 1)) R) :
    MvPolynomial.eval (fun k : Fin (N + 1) ↦ t ^ (N - (k : ℕ))) (macdonaldClearedOp q t f) =
      (∑ m ∈ Finset.range (N + 1), t ^ m) *
        MvPolynomial.eval (fun k : Fin (N + 1) ↦ t ^ (N - (k : ℕ)))
          (vandermondeProd (N + 1) R) *
        MvPolynomial.eval
          (Function.update (fun k : Fin (N + 1) ↦ t ^ (N - (k : ℕ))) 0 (q * t ^ N)) f := by
  set x : Fin (N + 1) → R := fun k ↦ t ^ (N - (k : ℕ))
  simp only [macdonaldClearedOp_apply, map_sum, map_mul, map_pow, map_neg, map_one, map_prod,
    map_sub, eval_C, eval_X, eval_qShift]
  rw [Finset.sum_eq_single (0 : Fin (N + 1))]
  · have hx0 : x 0 = t ^ N := by simp [x]
    have hv := congrArg (eval x) (vandermondeProd_eq_mul_erase (R := R) (0 : Fin (N + 1)))
    simp only [map_mul, map_prod, map_sub, eval_X, Fin.val_zero, pow_zero, one_mul] at hv ⊢
    have hprod : ∏ j ∈ (univ : Finset (Fin (N + 1))).erase 0, (t * x 0 - x j) =
        (∑ m ∈ range (N + 1), t ^ m) *
          ∏ j ∈ (univ : Finset (Fin (N + 1))).erase 0, (x 0 - x j) := by
      let emb : Fin N ↪ Fin (N + 1) := ⟨Fin.succ, Fin.succ_injective N⟩
      have herase : ∀ g : Fin (N + 1) → R,
          ∏ j ∈ (univ : Finset (Fin (N + 1))).erase 0, g j = ∏ j : Fin N, g j.succ := fun g ↦ by
        have heq : (univ : Finset (Fin (N + 1))).erase 0 = univ.map emb := by
          ext k; refine Fin.cases ?_ (fun _ ↦ ?_) k <;> simp [emb]
        rw [heq, prod_map]; rfl
      rw [herase, herase]
      simp only [x, Fin.val_zero, Nat.sub_zero, Fin.val_succ]
      have hbij : ∀ g : ℕ → R,
          (∏ j : Fin N, g (N - ((j : ℕ) + 1))) = ∏ r ∈ range N, g r := fun g ↦ by
        calc (∏ j : Fin N, g (N - ((j : ℕ) + 1)))
            = ∏ j : Fin N, g (Fin.rev j : ℕ) := prod_congr rfl fun j _ ↦ by rw [Fin.val_rev]
          _ = ∏ j : Fin N, g (j : ℕ) := Equiv.prod_comp Fin.revPerm (fun j : Fin N ↦ g (j : ℕ))
          _ = ∏ r ∈ range N, g r := Fin.prod_univ_eq_prod_range g N
      rw [hbij (fun r ↦ t * t ^ N - t ^ r), hbij (fun r ↦ t ^ N - t ^ r)]
      rcases N with _ | M
      · simp
      · rw [prod_range_succ' (fun r ↦ t * t ^ (M + 1) - t ^ r) M,
          prod_range_succ (fun r ↦ t ^ (M + 1) - t ^ r) M]
        have hshift : ∏ k ∈ range M, (t * t ^ (M + 1) - t ^ (k + 1)) =
            t ^ M * ∏ k ∈ range M, (t ^ (M + 1) - t ^ k) := by
          trans (∏ k ∈ range M, (t * (t ^ (M + 1) - t ^ k)))
          · exact prod_congr rfl fun k _ ↦ by ring
          · rw [prod_mul_distrib, prod_const, card_range]
        have hgeom : t * t ^ (M + 1) - t ^ 0 = (∑ m ∈ range (M + 2), t ^ m) * (t - 1) :=
          (by ring : t * t ^ (M + 1) - t ^ 0 = t ^ (M + 2) - 1).trans (geom_sum_mul t (M + 2)).symm
        rw [hshift, hgeom]; ring
    rw [hv, hprod, hx0]; ring
  · intro i _ hi0
    have hi_pos : 0 < (i : ℕ) := Nat.pos_of_ne_zero fun h ↦ hi0 (Fin.ext h)
    let j : Fin (N + 1) := ⟨(i : ℕ) - 1, by omega⟩
    have hji : j ≠ i := fun h ↦ by have hval := congrArg Fin.val h; dsimp [j] at hval; omega
    have hj_mem : j ∈ (univ : Finset (Fin (N + 1))).erase i := mem_erase.mpr ⟨hji, mem_univ j⟩
    have hzero : t * x i - x j = 0 := by
      dsimp [x, j]
      have hexp : N - ((i : ℕ) - 1) = (N - (i : ℕ)) + 1 := by have := i.isLt; omega
      rw [hexp, pow_succ']; ring
    rw [prod_eq_zero hj_mem hzero, mul_zero, zero_mul]
  · exact fun h ↦ absurd (mem_univ _) h

end ClearedOperator

end TauCeti
