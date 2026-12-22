module

public import PaperLib.Combinatorics.Analytic.GeneratingSeries
public import PaperLib.Combinatorics.Analytic.LagrangeInversion
public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.Order.Partition.Finpartition

import Mathlib.Data.Fintype.Perm

/-!
# Unconditional Implicit Tree Series and the Formal Exponential Formula

This module extends formal Lagrange–Bürmann inversion to arbitrary formal power series over any
commutative ring (without any unit hypothesis on $\phi(0)$) and establishes the formal exponential
formula for exponential generating series over commutative $\mathbb{Q}$-algebras.

## Main declarations

- `PowerSeries.implicitTreeSeries`, `PowerSeries.implicitTreeSeries_eq_X_mul_subst`,
  `PowerSeries.eq_implicitTreeSeries_iff`, `PowerSeries.existsUnique_eq_X_mul_subst_of_commRing`,
  `PowerSeries.map_implicitTreeSeries`, `PowerSeries.implicitTreeSeries_eq_lagrangeSeries`:
  unconditional existence, uniqueness, and functoriality for $T(X) = X \cdot \phi(T(X))$.
- `PowerSeries.nsmul_coeff_succ_subst_implicitTreeSeries`,
  `PowerSeries.nsmul_coeff_succ_implicitTreeSeries`,
  `PowerSeries.nsmul_coeff_succ_implicitTreeSeries_pow`,
  `PowerSeries.coeff_succ_subst_implicitTreeSeries`, `PowerSeries.coeff_succ_implicitTreeSeries`:
  unconditional division-free and $\mathbb{Q}$-algebra Lagrange–Bürmann inversion.
- `PowerSeries.factorial_smul_coeff_egf_pow`, `PowerSeries.factorial_smul_coeff_exp_subst_egf`,
  `PowerSeries.coeff_exp_subst_egf`: labeled-map expansion of EGF powers and the formal exponential
  formula over set partitions `Finpartition (Finset.univ : Finset (Fin n))`.
- `PowerSeries.implicitTreeSeries_C_X_add_X`,
  `PowerSeries.factorial_smul_coeff_exp_subst_egf_bell`, `PowerSeries.card_finpartition_univ_fin`:
  non-unit constant-term witness and Bell-number set-partition enumeration.
-/

public section

open scoped Finset PowerSeries

namespace PowerSeries

/-! ### Unconditional implicit tree series -/

section ImplicitTree

variable {R : Type*} [CommRing R]

private theorem coeff_pow_eq_of_forall_coeff_eq {T₁ T₂ : R⟦X⟧} {n : ℕ}
    (h : ∀ k ≤ n, coeff k T₁ = coeff k T₂) (d : ℕ) :
    ∀ k ≤ n, coeff k (T₁ ^ d) = coeff k (T₂ ^ d) := by
  induction d with
  | zero => intro k _; simp
  | succ d ih =>
    intro k hk
    rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    have hij' : ij.1 + ij.2 = k := Finset.mem_antidiagonal.mp hij
    rw [ih ij.1 (by omega), h ij.2 (by omega)]

private theorem coeff_subst_eq_of_forall_coeff_eq (φ : R⟦X⟧) {T₁ T₂ : R⟦X⟧}
    (hT₁ : HasSubst T₁) (hT₂ : HasSubst T₂) {n : ℕ}
    (h : ∀ k ≤ n, coeff k T₁ = coeff k T₂) :
    coeff n (φ.subst T₁) = coeff n (φ.subst T₂) := by
  rw [coeff_subst' hT₁, coeff_subst' hT₂]
  exact finsum_congr fun d ↦ by rw [coeff_pow_eq_of_forall_coeff_eq h d n le_rfl]

private noncomputable def implicitTreeApprox (φ : R⟦X⟧) : ℕ → Polynomial R
  | 0 => 0
  | n + 1 =>
    implicitTreeApprox φ n +
      Polynomial.monomial (n + 1) (coeff n (φ.subst (implicitTreeApprox φ n : R⟦X⟧)))

private theorem coeff_implicitTreeApprox_of_gt (φ : R⟦X⟧) {n k : ℕ} (hk : n < k) :
    (implicitTreeApprox φ n).coeff k = 0 := by
  induction n with
  | zero => simp [implicitTreeApprox]
  | succ n ih =>
    simp [implicitTreeApprox, Polynomial.coeff_monomial,
      Finsupp.single_eq_of_ne' (by omega : n + 1 ≠ k), ih (by omega)]

private theorem coeff_implicitTreeApprox_of_le (φ : R⟦X⟧) {k n : ℕ} (hkn : k ≤ n) :
    (implicitTreeApprox φ n).coeff k = (implicitTreeApprox φ k).coeff k := by
  induction n with
  | zero => simp [Nat.le_zero.mp hkn]
  | succ n ih =>
    rcases eq_or_lt_of_le hkn with rfl | hlt
    · rfl
    · simp [implicitTreeApprox, Polynomial.coeff_monomial,
        Finsupp.single_eq_of_ne' (by omega : n + 1 ≠ k), ih (by omega)]

/-- The unconditional implicit tree solution series $T_\phi \in R\llbracket X \rrbracket$ attached
to an arbitrary formal power series $\phi \in R\llbracket X \rrbracket$ over any commutative ring
$R$, satisfying $T_\phi(0) = 0$ and $T_\phi(X) = X \cdot \phi(T_\phi(X))$ without requiring
$\phi(0)$ to be a unit. -/
noncomputable def implicitTreeSeries (φ : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (implicitTreeApprox φ n).coeff n

/-- The constant coefficient of `PowerSeries.implicitTreeSeries φ` is `0`. -/
@[simp, grind =]
theorem constantCoeff_implicitTreeSeries (φ : R⟦X⟧) :
    constantCoeff (implicitTreeSeries φ) = 0 := by
  simp [← coeff_zero_eq_constantCoeff_apply, implicitTreeSeries, implicitTreeApprox]

/-- Because `implicitTreeSeries φ` has zero constant term, it may be substituted into arbitrary
formal power series over $R$. -/
theorem hasSubst_implicitTreeSeries (φ : R⟦X⟧) : HasSubst (implicitTreeSeries φ) :=
  .of_constantCoeff_zero' (constantCoeff_implicitTreeSeries φ)

/-- The series `PowerSeries.implicitTreeSeries φ` satisfies the implicit functional equation
$T_\phi(X) = X \cdot \phi(T_\phi(X))$ over any commutative ring $R$. -/
theorem implicitTreeSeries_eq_X_mul_subst (φ : R⟦X⟧) :
    implicitTreeSeries φ = X * φ.subst (implicitTreeSeries φ) := by
  ext m
  cases m with
  | zero =>
    rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_implicitTreeSeries, map_mul, constantCoeff_X, zero_mul]
  | succ n =>
    rw [coeff_succ_X_mul, implicitTreeSeries, coeff_mk, implicitTreeApprox, Polynomial.coeff_add,
      coeff_implicitTreeApprox_of_gt φ (Nat.lt_succ_self n), zero_add, Polynomial.coeff_monomial,
      Finsupp.single_eq_same]
    have hP0 : constantCoeff (implicitTreeApprox φ n : R⟦X⟧) = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
        coeff_implicitTreeApprox_of_le φ (Nat.zero_le n)]
      simp [implicitTreeApprox]
    refine coeff_subst_eq_of_forall_coeff_eq φ (.of_constantCoeff_zero' hP0)
      (hasSubst_implicitTreeSeries φ) fun k hk ↦ ?_
    rw [Polynomial.coeff_coe, coeff_implicitTreeApprox_of_le φ hk, implicitTreeSeries, coeff_mk]

/-- **Unconditional implicit tree equation characterization.** Over any commutative ring $R$ and
for any $\phi \in R\llbracket X \rrbracket$, a formal power series $T \in R\llbracket X \rrbracket$
equals `implicitTreeSeries φ` if and only if $T(0) = 0$ and $T(X) = X \cdot \phi(T(X))$. -/
theorem eq_implicitTreeSeries_iff (φ : R⟦X⟧) {T : R⟦X⟧} :
    T = implicitTreeSeries φ ↔ constantCoeff T = 0 ∧ T = X * φ.subst T := by
  refine ⟨by rintro rfl; exact ⟨constantCoeff_implicitTreeSeries φ,
    implicitTreeSeries_eq_X_mul_subst φ⟩, fun ⟨hT0, hT⟩ ↦ ?_⟩
  ext n
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp [coeff_zero_eq_constantCoeff_apply, hT0]
    | succ k =>
      rw [hT, implicitTreeSeries_eq_X_mul_subst φ, coeff_succ_X_mul, coeff_succ_X_mul]
      exact coeff_subst_eq_of_forall_coeff_eq φ (.of_constantCoeff_zero' hT0)
        (hasSubst_implicitTreeSeries φ) fun j hj ↦ ih j (by omega)

/-- **Unconditional existence and uniqueness for the implicit tree equation.** Over any commutative
ring $R$ and for any $\phi \in R\llbracket X \rrbracket$, there exists a unique formal power series
$T \in R\llbracket X \rrbracket$ satisfying $T(0) = 0$ and $T(X) = X \cdot \phi(T(X))$. -/
theorem existsUnique_eq_X_mul_subst_of_commRing (φ : R⟦X⟧) :
    ∃! T : R⟦X⟧, constantCoeff T = 0 ∧ T = X * φ.subst T :=
  ⟨implicitTreeSeries φ, (eq_implicitTreeSeries_iff φ).mp rfl,
    fun _ h ↦ (eq_implicitTreeSeries_iff φ).mpr h⟩

/-- Applying any ring homomorphism to coefficients commutes with
`PowerSeries.implicitTreeSeries`. -/
@[simp]
theorem map_implicitTreeSeries {S : Type*} [CommRing S] (f : R →+* S) (φ : R⟦X⟧) :
    (implicitTreeSeries φ).map f = implicitTreeSeries (φ.map f) := by
  rw [eq_implicitTreeSeries_iff]
  refine ⟨by rw [← coeff_zero_eq_constantCoeff_apply, coeff_map,
    coeff_zero_eq_constantCoeff_apply, constantCoeff_implicitTreeSeries, map_zero], ?_⟩
  calc
    (implicitTreeSeries φ).map f
      = (X * φ.subst (implicitTreeSeries φ)).map f := by rw [← implicitTreeSeries_eq_X_mul_subst]
    _ = X * (φ.map f).subst ((implicitTreeSeries φ).map f) := by
      rw [map_mul, map_X, PowerSeries.map, map_subst (hasSubst_implicitTreeSeries φ),
        ← PowerSeries.map]

/-- Whenever $\phi(0)$ is a unit of $R$, `PowerSeries.implicitTreeSeries φ` coincides with
`PowerSeries.lagrangeSeries φ hφ`. -/
theorem implicitTreeSeries_eq_lagrangeSeries (φ : R⟦X⟧) (hφ : IsUnit (constantCoeff φ)) :
    implicitTreeSeries φ = lagrangeSeries φ hφ :=
  (eq_lagrangeSeries_iff φ hφ).mpr
    ⟨constantCoeff_implicitTreeSeries φ, implicitTreeSeries_eq_X_mul_subst φ⟩

/-- The implicit tree series of `0` is `0`. -/
@[simp]
theorem implicitTreeSeries_zero : implicitTreeSeries (0 : R⟦X⟧) = 0 := by
  refine ((eq_implicitTreeSeries_iff (0 : R⟦X⟧)).mpr ⟨map_zero _, ?_⟩).symm
  rw [← coe_substAlgHom HasSubst.zero', map_zero, mul_zero]

/-- The implicit tree series of `1` is `X`. -/
@[simp]
theorem implicitTreeSeries_one : implicitTreeSeries (1 : R⟦X⟧) = X := by
  refine ((eq_implicitTreeSeries_iff (1 : R⟦X⟧)).mpr ⟨constantCoeff_X, ?_⟩).symm
  rw [← coe_substAlgHom (.of_constantCoeff_zero' constantCoeff_X), map_one, mul_one]

/-! ### Unconditional division-free Lagrange–Bürmann inversion -/

private theorem map_derivative_eq {S : Type*} [CommRing S] (f : R →+* S) (g : R⟦X⟧) :
    PowerSeries.map f (d⁄dX g) = d⁄dX (PowerSeries.map f g) := by
  ext n; simp [coeff_derivative]

private theorem map_lb_lhs {S : Type*} [CommRing S] (f : R →+* S) (φ g : R⟦X⟧) (n : ℕ) :
    f ((n + 1) • coeff (n + 1) (g.subst (implicitTreeSeries φ))) =
      (n + 1) • coeff (n + 1) ((g.map f).subst (implicitTreeSeries (φ.map f))) := by
  rw [map_nsmul, ← coeff_map, PowerSeries.map, map_subst (hasSubst_implicitTreeSeries φ),
    ← PowerSeries.map, map_implicitTreeSeries]

private theorem map_lb_rhs {S : Type*} [CommRing S] (f : R →+* S) (φ g : R⟦X⟧) (n : ℕ) :
    f (coeff n (d⁄dX g * φ ^ (n + 1))) = coeff n (d⁄dX (g.map f) * (φ.map f) ^ (n + 1)) := by
  rw [← coeff_map, map_mul, map_pow, map_derivative_eq]

/-- **Unconditional Division-Free Lagrange–Bürmann Inversion Theorem.** Over *any* commutative ring
$R$, for *every* $\phi, g \in R\llbracket X \rrbracket$ (with no unit hypothesis on $\phi(0)$) and
every $n \in \mathbb{N}$,
$(n + 1) \cdot [X^{n+1}] g(T_\phi(X)) = [X^n]\bigl(g'(X) \phi(X)^{n+1}\bigr)$. -/
theorem nsmul_coeff_succ_subst_implicitTreeSeries (φ g : R⟦X⟧) (n : ℕ) :
    (n + 1) • coeff (n + 1) (g.subst (implicitTreeSeries φ)) =
      coeff n (d⁄dX g * φ ^ (n + 1)) := by
  let Φ : (MvPolynomial (ℕ ⊕ ℕ) ℤ)⟦X⟧ := PowerSeries.mk fun r ↦ MvPolynomial.X (Sum.inl r)
  let G : (MvPolynomial (ℕ ⊕ ℕ) ℤ)⟦X⟧ := PowerSeries.mk fun r ↦ MvPolynomial.X (Sum.inr r)
  let ι : MvPolynomial (ℕ ⊕ ℕ) ℤ →+* FractionRing (MvPolynomial (ℕ ⊕ ℕ) ℤ) :=
    algebraMap (MvPolynomial (ℕ ⊕ ℕ) ℤ) (FractionRing (MvPolynomial (ℕ ⊕ ℕ) ℤ))
  have hΦK : IsUnit (constantCoeff (Φ.map ι)) := by
    refine isUnit_iff_ne_zero.mpr fun h0 ↦ MvPolynomial.X_ne_zero (R := ℤ) (Sum.inl (β := ℕ) 0) ?_
    apply IsFractionRing.injective (MvPolynomial (ℕ ⊕ ℕ) ℤ)
      (FractionRing (MvPolynomial (ℕ ⊕ ℕ) ℤ))
    simp [Φ, ι, ← coeff_zero_eq_constantCoeff_apply] at h0
  have hD : (n + 1) • coeff (n + 1) (G.subst (implicitTreeSeries Φ)) =
      coeff n (d⁄dX G * Φ ^ (n + 1)) := by
    apply IsFractionRing.injective (MvPolynomial (ℕ ⊕ ℕ) ℤ)
      (FractionRing (MvPolynomial (ℕ ⊕ ℕ) ℤ))
    change ι _ = ι _
    rw [map_lb_lhs, map_lb_rhs, implicitTreeSeries_eq_lagrangeSeries (Φ.map ι) hΦK]
    exact nsmul_coeff_succ_subst_lagrangeSeries (Φ.map ι) (G.map ι) hΦK n
  let evalHom : MvPolynomial (ℕ ⊕ ℕ) ℤ →+* R :=
    MvPolynomial.eval₂Hom (Int.castRingHom R) (Sum.elim (fun r ↦ coeff r φ) (fun r ↦ coeff r g))
  have hΦ_map : Φ.map evalHom = φ := by ext r; simp [Φ, evalHom]
  have hG_map : G.map evalHom = g := by ext r; simp [G, evalHom]
  have hR := congrArg evalHom hD
  rwa [map_lb_lhs, map_lb_rhs, hG_map, hΦ_map] at hR

/-- **Unconditional first-power Lagrange–Bürmann inversion.** Over any commutative ring $R$, for
every $\phi \in R\llbracket X \rrbracket$ and every $n \in \mathbb{N}$,
$(n + 1) \cdot [X^{n+1}] T_\phi(X) = [X^n] \phi(X)^{n+1}$. -/
theorem nsmul_coeff_succ_implicitTreeSeries (φ : R⟦X⟧) (n : ℕ) :
    (n + 1) • coeff (n + 1) (implicitTreeSeries φ) = coeff n (φ ^ (n + 1)) := by
  simpa only [subst_X (hasSubst_implicitTreeSeries φ), derivative_X, one_mul] using
    nsmul_coeff_succ_subst_implicitTreeSeries φ X n

/-- The linear coefficient $[X^1] T_\phi(X)$ of `PowerSeries.implicitTreeSeries φ` equals
$\phi(0)$. -/
@[simp]
theorem coeff_one_implicitTreeSeries (φ : R⟦X⟧) :
    coeff 1 (implicitTreeSeries φ) = constantCoeff φ := by
  simpa [coeff_zero_eq_constantCoeff] using nsmul_coeff_succ_implicitTreeSeries φ 0

/-- **Unconditional higher-power Lagrange–Bürmann inversion.** Over any commutative ring $R$, for
every $\phi \in R\llbracket X \rrbracket$ and integers $1 \le k \le n + 1$,
$(n + 1) \cdot [X^{n+1}] T_\phi(X)^k = k \cdot [X^{n + 1 - k}] \phi(X)^{n+1}$. -/
theorem nsmul_coeff_succ_implicitTreeSeries_pow (φ : R⟦X⟧) {k n : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n + 1) :
    (n + 1) • coeff (n + 1) (implicitTreeSeries φ ^ k) =
      k • coeff (n + 1 - k) (φ ^ (n + 1)) := by
  have hT : HasSubst (implicitTreeSeries φ) := hasSubst_implicitTreeSeries φ
  have hsubst : ((X : R⟦X⟧) ^ k).subst (implicitTreeSeries φ) = implicitTreeSeries φ ^ k := by
    rw [← coe_substAlgHom hT, map_pow, coe_substAlgHom, subst_X hT]
  have h := nsmul_coeff_succ_subst_implicitTreeSeries φ (X ^ k) n
  rwa [hsubst, derivative_pow, derivative_X, mul_one, mul_assoc, ← nsmul_eq_mul, map_nsmul,
    coeff_X_pow_mul', ite_eq_left (by omega), show n - (k - 1) = n + 1 - k by omega] at h

/-- **Unconditional rational-algebra Lagrange–Bürmann inversion.** Over any commutative
$\mathbb{Q}$-algebra $R$, for every $\phi, g \in R\llbracket X \rrbracket$ and $n \in \mathbb{N}$,
$[X^{n+1}] g(T_\phi(X)) = \frac{1}{n + 1} [X^n]\bigl(g'(X) \phi(X)^{n+1}\bigr)$. -/
theorem coeff_succ_subst_implicitTreeSeries [Algebra ℚ R] (φ g : R⟦X⟧) (n : ℕ) :
    coeff (n + 1) (g.subst (implicitTreeSeries φ)) =
      algebraMap ℚ R (1 / (n + 1 : ℚ)) * coeff n (d⁄dX g * φ ^ (n + 1)) := by
  have hcast : ((n + 1 : ℕ) : R) = algebraMap ℚ R (n + 1 : ℚ) := by simp
  rw [← nsmul_coeff_succ_subst_implicitTreeSeries φ g n, nsmul_eq_mul, hcast,
    ← mul_assoc, ← map_mul, one_div_mul_cancel (by positivity), map_one, one_mul]

/-- **Unconditional rational-algebra Lagrange inversion for $T_\phi$.** Over any commutative
$\mathbb{Q}$-algebra $R$, for every $\phi \in R\llbracket X \rrbracket$ and $n \in \mathbb{N}$,
$[X^{n+1}] T_\phi(X) = \frac{1}{n + 1} [X^n] \phi(X)^{n+1}$. -/
theorem coeff_succ_implicitTreeSeries [Algebra ℚ R] (φ : R⟦X⟧) (n : ℕ) :
    coeff (n + 1) (implicitTreeSeries φ) =
      algebraMap ℚ R (1 / (n + 1 : ℚ)) * coeff n (φ ^ (n + 1)) := by
  simpa only [subst_X (hasSubst_implicitTreeSeries φ), derivative_X, one_mul] using
    coeff_succ_subst_implicitTreeSeries φ X n

/-- Nontrivial witness with a non-unit constant term in the polynomial ring $\mathbb{Z}[t]$:
for $\phi(X) = t + X \in \mathbb{Z}[t]\llbracket X \rrbracket$, $\phi(0) = t$ is not a unit of
$\mathbb{Z}[t]$, yet `implicitTreeSeries φ` exists and has $[X^{n+1}] T_\phi = t$ for all $n$. -/
theorem implicitTreeSeries_C_X_add_X :
    let φ : (Polynomial ℤ)⟦X⟧ := C Polynomial.X + X
    ¬ IsUnit (constantCoeff φ) ∧
      ∀ n : ℕ, coeff (n + 1) (implicitTreeSeries φ) = Polynomial.X := by
  let φ : (Polynomial ℤ)⟦X⟧ := C Polynomial.X + X
  refine ⟨fun hu ↦ ?_, fun n ↦ ?_⟩
  · have hdeg := Polynomial.natDegree_eq_zero_of_isUnit (by simpa [φ] using hu)
    simp at hdeg
  · let T : (Polynomial ℤ)⟦X⟧ := PowerSeries.mk fun k ↦ if k = 0 then 0 else Polynomial.X
    have hT0 : constantCoeff T = 0 := by rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]; simp
    have hTs : HasSubst T := .of_constantCoeff_zero' hT0
    have hsubst : φ.subst T = C Polynomial.X + T := by
      rw [show φ = C Polynomial.X + X from rfl, ← coe_substAlgHom hTs, map_add,
        coe_substAlgHom, subst_C, subst_X hTs]; rfl
    have hTeq : T = implicitTreeSeries φ := by
      rw [eq_implicitTreeSeries_iff]
      refine ⟨hT0, ?_⟩
      rw [hsubst]; ext m; rcases m with _ | _ | k <;> simp [T, coeff_succ_X_mul]
    rw [← hTeq, coeff_mk]; simp

end ImplicitTree

/-! ### Formal exponential formula and EGF power expansion -/

section SurjPartitions

private def partitionOfSurj {n m : ℕ} (f : Fin n → Fin m) (hf : Function.Surjective f) :
    Finpartition (Finset.univ : Finset (Fin n)) :=
  Finpartition.ofExistsUnique
    (Finset.univ.image fun j : Fin m ↦ Finset.univ.filter fun i : Fin n ↦ f i = j)
    (fun _ _ ↦ Finset.subset_univ _)
    (fun i _ ↦ ⟨Finset.univ.filter (fun x ↦ f x = f i),
      ⟨Finset.mem_image.mpr ⟨f i, Finset.mem_univ _, rfl⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩, fun B ⟨hB, hiB⟩ ↦ by
        rcases Finset.mem_image.mp hB with ⟨j, _, rfl⟩; rw [(Finset.mem_filter.mp hiB).2]⟩)
    (fun hemp ↦ by
      rcases Finset.mem_image.mp hemp with ⟨j, _, hj⟩
      rcases hf j with ⟨i, hi⟩
      exact Finset.notMem_empty i (hj ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))

private lemma parts_partitionOfSurj {n m : ℕ} (f : Fin n → Fin m) (hf : Function.Surjective f) :
    (partitionOfSurj f hf).parts =
      Finset.univ.image fun j : Fin m ↦ Finset.univ.filter fun i : Fin n ↦ f i = j := rfl

private lemma fiber_injective_of_surjective {n m : ℕ} {f : Fin n → Fin m}
    (hf : Function.Surjective f) :
    Function.Injective (fun j : Fin m ↦ Finset.univ.filter fun i : Fin n ↦ f i = j) := by
  intro j₁ j₂ h; dsimp only at h
  rcases hf j₁ with ⟨i, hi⟩
  have hi₂ : i ∈ Finset.univ.filter (fun x ↦ f x = j₂) :=
    h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
  exact hi.symm.trans (Finset.mem_filter.mp hi₂).2

private lemma card_parts_partitionOfSurj {n m : ℕ} {f : Fin n → Fin m}
    (hf : Function.Surjective f) : (partitionOfSurj f hf).parts.card = m := by
  rw [parts_partitionOfSurj, Finset.card_image_of_injective _ (fiber_injective_of_surjective hf),
    Finset.card_univ, Fintype.card_fin]

private noncomputable def surjFiberToFun {n m : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n)))
    (f : {f : {f : Fin n →
        Fin m // Function.Surjective f} // partitionOfSurj f.val f.property = P}) :
    Fin m ≃ P.parts :=
  Equiv.ofBijective
    (fun j ↦ ⟨Finset.univ.filter (fun i ↦ f.val.val i = j), by
      rw [← congrArg Finpartition.parts f.property, parts_partitionOfSurj]
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩)
    ⟨fun _ _ h ↦ fiber_injective_of_surjective f.val.property
        (congrArg Subtype.val h), fun ⟨_, hB⟩ ↦ by
      rw [← congrArg Finpartition.parts f.property, parts_partitionOfSurj] at hB
      rcases Finset.mem_image.mp hB with ⟨j, _, rfl⟩; exact ⟨j, rfl⟩⟩

private noncomputable def surjFiberEquiv {n m : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    {f : {f : Fin n → Fin m // Function.Surjective f} // partitionOfSurj f.val f.property = P} ≃
      (Fin m ≃ P.parts) where
  toFun := surjFiberToFun P
  invFun e :=
    let g : Fin n → Fin m := fun i ↦ e.symm ⟨P.part i, P.part_mem.mpr (Finset.mem_univ i)⟩
    have hg : Function.Surjective g := fun j ↦ by
      obtain ⟨i, hi⟩ := P.nonempty_of_mem_parts (e j).property
      have hsub : (⟨P.part i, P.part_mem.mpr (Finset.mem_univ i)⟩ : P.parts) = e j :=
        Subtype.ext (P.part_eq_of_mem (e j).property hi)
      exact ⟨i, by simp only [g, hsub, Equiv.symm_apply_apply]⟩
    have hP : partitionOfSurj g hg = P := by
      apply Finpartition.ext; rw [parts_partitionOfSurj]; ext B
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun hB ↦ ⟨e.symm ⟨B, hB⟩, by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, g, Equiv.symm_apply_eq,
          Equiv.apply_symm_apply, Subtype.mk.injEq]; exact P.part_eq_iff_mem hB⟩⟩
      have hEq : Finset.univ.filter (fun i ↦ g i = j) = (e j).val := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, g, Equiv.symm_apply_eq,
          Subtype.ext_iff]; exact P.part_eq_iff_mem (e j).property
      exact hj ▸ hEq ▸ (e j).property
    ⟨⟨g, hg⟩, hP⟩
  left_inv f := by
    apply Subtype.ext; apply Subtype.ext; funext i; dsimp only
    apply (surjFiberToFun P f).injective; rw [Equiv.apply_symm_apply]
    apply Subtype.ext; dsimp only [surjFiberToFun, Equiv.ofBijective_apply]
    have hmem : Finset.univ.filter (fun x ↦ f.val.val x = f.val.val i) ∈ P.parts := by
      rw [← congrArg Finpartition.parts f.property, parts_partitionOfSurj]
      exact Finset.mem_image.mpr ⟨f.val.val i, Finset.mem_univ _, rfl⟩
    exact P.part_eq_of_mem hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
  right_inv e := by
    apply Equiv.ext; intro j; apply Subtype.ext; ext x
    simp only [surjFiberToFun, Equiv.ofBijective_apply, Finset.mem_filter, Finset.mem_univ,
      true_and, Equiv.symm_apply_eq, Subtype.ext_iff]
    exact P.part_eq_iff_mem (e j).property

private lemma card_surj_fiber {n m : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n)))
    (hPm : P.parts.card = m) :
    (Finset.univ.filter fun f : {f : Fin n → Fin m // Function.Surjective f} ↦
        partitionOfSurj f.val f.property = P).card = m.factorial := by
  classical
  rw [← Fintype.card_subtype (p := fun f : {f : Fin n → Fin m // Function.Surjective f} ↦
    partitionOfSurj f.val f.property = P), Fintype.card_congr (surjFiberEquiv P)]
  have eP : Fin m ≃ P.parts := (Fintype.equivFinOfCardEq (by simpa using hPm)).symm
  rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin m)) eP.symm), Fintype.card_perm,
    Fintype.card_fin]

end SurjPartitions

section EgfPowSeq

variable {R : Type*} [CommRing R]

private def egfPowSeq (a : ℕ → R) (m n : ℕ) : R :=
  ∑ f : Fin n → Fin m, ∏ j : Fin m, a (Finset.univ.filter (fun i ↦ f i = j)).card

private lemma egfPowSeq_zero (a : ℕ → R) (n : ℕ) :
    egfPowSeq a 0 n = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp [egfPowSeq]
  | succ k =>
    have : IsEmpty (Fin (k + 1) → Fin 0) := ⟨fun f ↦ Fin.elim0 (f 0)⟩
    simp [egfPowSeq]

private lemma egfPowSeq_congr_equiv {α : Type*} [Fintype α] [DecidableEq α] (a : ℕ → R) (m : ℕ)
    {n : ℕ} (e : Fin n ≃ α) :
    (∑ g : α → Fin m, ∏ j : Fin m, a (Finset.univ.filter (fun x ↦ g x = j)).card) =
      egfPowSeq a m n := by
  rw [egfPowSeq]
  refine Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl (Fin m))) _ _ fun g ↦
    Finset.prod_congr rfl fun j _ ↦ congrArg a ?_
  refine Finset.card_bij (fun x _ ↦ e.symm x) (fun x hx ↦ ?_)
    (fun _ _ _ _ h ↦ e.symm.injective h) (fun i hi ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    simpa [Equiv.arrowCongr_apply] using hx
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact ⟨e i, by simpa [Equiv.arrowCongr_apply] using hi, e.symm_apply_apply i⟩

private lemma egfPowSeq_succ (a : ℕ → R) (m n : ℕ) :
    egfPowSeq a (m + 1) n =
      ∑ ij ∈ Finset.antidiagonal n, (n.choose ij.1 : R) * egfPowSeq a m ij.1 * a ij.2 := by
  classical
  let pre (f : Fin n → Fin (m + 1)) : Finset (Fin n) := Finset.univ.filter fun i ↦ f i ≠ Fin.last m
  have hfiber : ∀ S : Finset (Fin n),
      (∑ f ∈ Finset.univ.filter (fun f : Fin n → Fin (m + 1) ↦ pre f = S),
          ∏ j : Fin (m + 1), a (Finset.univ.filter (fun i ↦ f i = j)).card) =
        egfPowSeq a m S.card * a (n - S.card) := fun S ↦ by
    let eS : {f : Fin n → Fin (m + 1) // pre f = S} ≃ (S → Fin m) :=
      { toFun := fun f x ↦ ⟨(f.val x.val).val, by
          have hx : x.val ∈ pre f.val := by rw [f.property]; exact x.property
          have hne : (f.val x.val).val ≠ m := fun h ↦ (Finset.mem_filter.mp hx).2 (Fin.ext h)
          have hlt := (f.val x.val).isLt; omega⟩
        invFun := fun g ↦ ⟨fun i ↦ if hi : i ∈ S then (g ⟨i, hi⟩).castSucc else Fin.last m, by
          ext i; simp only [pre, Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs with hi
          · exact ⟨fun _ ↦ hi, fun _ ↦ Fin.castSucc_ne_last _⟩
          · simp [hi]⟩
        left_inv := fun ⟨f, hf⟩ ↦ by
          apply Subtype.ext; funext i; dsimp only
          split_ifs with hi
          · exact Fin.ext rfl
          · by_contra hne
            exact hi (hf ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ hne h.symm⟩)
        right_inv := fun g ↦ by funext ⟨i, hi⟩; exact Fin.ext (by simp [hi]) }
    rw [Finset.sum_subtype (Finset.univ.filter fun f ↦ pre f = S) (p := fun f ↦ pre f = S)
        (fun _ ↦ by simp),
      ← egfPowSeq_congr_equiv a m (S.orderIsoOfFin rfl).toEquiv, Finset.sum_mul]
    refine Fintype.sum_equiv eS _ _ fun ⟨f, hf⟩ ↦ ?_
    rw [Fin.prod_univ_castSucc]; congr 1
    · refine Finset.prod_congr rfl fun j _ ↦ congrArg a ?_
      refine Finset.card_bij (fun i hi ↦ ⟨i, ?_⟩) ?_ (fun _ _ _ _ h ↦ congrArg Subtype.val h) ?_
      · have hfi : f i = j.castSucc := (Finset.mem_filter.mp hi).2
        rw [← hf, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by rw [hfi]; exact Fin.castSucc_ne_last j⟩
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact Fin.ext (by simpa [eS] using congrArg Fin.val hi)
      · intro ⟨i, hiS⟩ hmem; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        exact ⟨i, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Fin.ext (by simpa [eS] using congrArg Fin.val hmem)⟩, rfl⟩
    · congr 1
      rw [show Finset.univ.filter (fun i ↦ f i = Fin.last m) = Sᶜ by
        ext i; simp [← hf, pre], Finset.card_compl, Fintype.card_fin]
  calc
    egfPowSeq a (m + 1) n
      = ∑ S : Finset (Fin n), egfPowSeq a m S.card * a (n - S.card) := by
        rw [egfPowSeq, ← Finset.sum_fiberwise_of_maps_to (g := pre) (t := Finset.univ)
          (fun _ _ ↦ Finset.mem_univ _)]
        exact Finset.sum_congr rfl fun S _ ↦ hfiber S
    _ = ∑ k ∈ Finset.range (n + 1), (n.choose k : R) * egfPowSeq a m k * a (n - k) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (n + 1))
          (fun S _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using S.card_le_univ)))]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2], Finset.sum_const,
          show Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card = k) =
            Finset.powersetCard k (Finset.univ : Finset (Fin n)) by
            ext S; simp [Finset.mem_powersetCard],
          Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
    _ = ∑ ij ∈ Finset.antidiagonal n, (n.choose ij.1 : R) * egfPowSeq a m ij.1 * a ij.2 := by
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j ↦ (n.choose i : R) * egfPowSeq a m i * a j) n]

private lemma prod_fiber_eq_zero_of_not_surjective {a : ℕ → R} (ha0 : a 0 = 0) {n m : ℕ}
    {f : Fin n → Fin m} (hf : ¬ Function.Surjective f) :
    (∏ j : Fin m, a (Finset.univ.filter (fun i ↦ f i = j)).card) = 0 := by
  have ⟨j₀, hj₀⟩ : ∃ j₀ : Fin m, ∀ i : Fin n, f i ≠ j₀ := by simpa [Function.Surjective] using hf
  refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
  rw [Finset.filter_eq_empty_iff.mpr fun i _ ↦ hj₀ i, Finset.card_empty, ha0]

private lemma prod_partitionOfSurj (a : ℕ → R) {n m : ℕ} {f : Fin n → Fin m}
    (hf : Function.Surjective f) :
    (∏ j : Fin m, a (Finset.univ.filter (fun i ↦ f i = j)).card) =
      ∏ B ∈ (partitionOfSurj f hf).parts, a #B := by
  rw [parts_partitionOfSurj,
    Finset.prod_image fun _ _ _ _ h ↦ fiber_injective_of_surjective hf h]

end EgfPowSeq

section ExponentialFormula

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private lemma inv_factorial_mul_factorial (k : ℕ) :
    algebraMap ℚ R (1 / (k.factorial : ℚ)) * (k.factorial : R) = 1 := by
  have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [← map_natCast (algebraMap ℚ R) k.factorial, ← map_mul, one_div_mul_cancel hkf, map_one]

private lemma egf_pow_eq_egf (a : ℕ → R) (m : ℕ) : (egf a) ^ m = egf (egfPowSeq a m) := by
  induction m with
  | zero =>
    ext n; rw [pow_zero, coeff_one, coeff_egf, egfPowSeq_zero]
    split_ifs with h
    · subst h; simp
    · simp
  | succ m ih =>
    rw [pow_succ, ih, egf_mul]; congr 1; funext n; exact (egfPowSeq_succ a m n).symm

/-- **Exponential generating series power formula.** Over any commutative $\mathbb{Q}$-algebra $R$,
for every sequence $a : \mathbb{N} \to R$ and integers $m, n \in \mathbb{N}$,
$n! \cdot [X^n] \widehat{\mathcal{E}}(a)(X)^m = \sum_{f : \mathrm{Fin}\, n \to \mathrm{Fin}\, m}
\prod_{j \in \mathrm{Fin}\, m} a\bigl(\lvert f^{-1}(\{j\}) \rvert\bigr)$. -/
theorem factorial_smul_coeff_egf_pow (a : ℕ → R) (m n : ℕ) :
    n.factorial • coeff n ((egf a) ^ m) =
      ∑ f : Fin n → Fin m, ∏ j : Fin m, a (Finset.univ.filter (fun i ↦ f i = j)).card := by
  rw [nsmul_eq_mul, egf_pow_eq_egf, ← coeff_laplaceTransform, laplaceTransform_egf, coeff_mk,
    egfPowSeq]

/-- **Formal Exponential Formula (factorial form).** Over any commutative $\mathbb{Q}$-algebra $R$,
for every sequence $a : \mathbb{N} \to R$ with $a_0 = 0$ and every $n \in \mathbb{N}$,
$n! \cdot [X^n] \exp\bigl(\widehat{\mathcal{E}}(a)(X)\bigr) = \sum_{P \in \Pi(\mathrm{Fin}\, n)}
\prod_{B \in P} a_{\lvert B \rvert}$. -/
theorem factorial_smul_coeff_exp_subst_egf {a : ℕ → R} (ha0 : a 0 = 0) (n : ℕ) :
    n.factorial • coeff n ((exp R).subst (egf a)) =
      ∑ P : Finpartition (Finset.univ : Finset (Fin n)), ∏ B ∈ P.parts, a #B := by
  classical
  have hcoeff_zero : ∀ m : ℕ, n < m → coeff n ((egf a) ^ m) = 0 := fun m hm ↦ by
    have hfac := factorial_smul_coeff_egf_pow a m n
    rw [Finset.sum_eq_zero fun f _ ↦ prod_fiber_eq_zero_of_not_surjective ha0 fun hsurj ↦ by
        have hle := Fintype.card_le_of_surjective f hsurj; simp only [Fintype.card_fin] at hle
        omega, nsmul_eq_mul] at hfac
    have hinv := congrArg (algebraMap ℚ R (1 / (n.factorial : ℚ)) * ·) hfac
    rwa [mul_zero, ← mul_assoc, inv_factorial_mul_factorial, one_mul] at hinv
  have hfin : coeff n ((exp R).subst (egf a)) =
      ∑ m ∈ Finset.range (n + 1), coeff m (exp R) * coeff n ((egf a) ^ m) := by
    rw [coeff_subst' (.of_constantCoeff_zero' (by simp [ha0])),
      finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))]
    · exact Finset.sum_congr rfl fun m _ ↦ by simp [smul_eq_mul]
    · intro m hm; simp only [Function.mem_support, smul_eq_mul, ne_eq] at hm
      simp only [Finset.coe_range, Set.mem_Iio]
      by_contra hge; exact hm (by rw [hcoeff_zero m (by omega), mul_zero])
  have hterm : ∀ m ∈ Finset.range (n + 1),
      algebraMap ℚ R (1 / (m.factorial : ℚ)) * (n.factorial • coeff n ((egf a) ^ m)) =
        ∑ P ∈ Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (Fin n)) ↦
          P.parts.card = m), ∏ B ∈ P.parts, a #B := fun m _ ↦ by
    rw [factorial_smul_coeff_egf_pow a m n]
    let surjSet : Finset (Fin n → Fin m) := Finset.univ.filter fun f ↦ Function.Surjective f
    rw [← Finset.sum_filter_of_ne (p := fun f : Fin n → Fin m ↦ Function.Surjective f)
        (fun f _ hne ↦ by by_contra hns; exact hne (prod_fiber_eq_zero_of_not_surjective ha0 hns)),
      Finset.sum_subtype surjSet (p := fun f : Fin n → Fin m ↦ Function.Surjective f)
        (fun f ↦ by simp [surjSet]) _,
      ← Finset.sum_fiberwise_of_maps_to
        (g := fun f : {f : Fin n →
            Fin m // Function.Surjective f} ↦ partitionOfSurj f.val f.property)
        (t := Finset.univ.filter fun P : Finpartition (Finset.univ : Finset (Fin n)) ↦
          P.parts.card = m)
        (fun f _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, card_parts_partitionOfSurj
            f.property⟩),
      Finset.mul_sum]
    · refine Finset.sum_congr rfl fun P hP ↦ ?_
      rw [Finset.sum_congr rfl fun f hf ↦ by
          rw [prod_partitionOfSurj a f.property, (Finset.mem_filter.mp hf).2],
        Finset.sum_const, card_surj_fiber P (Finset.mem_filter.mp hP).2, nsmul_eq_mul,
        ← mul_assoc, inv_factorial_mul_factorial, one_mul]
  calc
    n.factorial • coeff n ((exp R).subst (egf a))
      = ∑ m ∈ Finset.range (n + 1),
          algebraMap ℚ R (1 / (m.factorial : ℚ)) * (n.factorial • coeff n ((egf a) ^ m)) := by
        rw [hfin, Finset.smul_sum]
        exact Finset.sum_congr rfl fun m _ ↦ by
          rw [coeff_exp, nsmul_eq_mul, nsmul_eq_mul, mul_left_comm]
    _ = ∑ m ∈ Finset.range (n + 1),
          ∑ P ∈ Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (Fin n)) ↦
            P.parts.card = m), ∏ B ∈ P.parts, a #B := Finset.sum_congr rfl hterm
    _ = ∑ P : Finpartition (Finset.univ : Finset (Fin n)), ∏ B ∈ P.parts, a #B :=
        Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (n + 1))
          (g := fun P : Finpartition (Finset.univ : Finset (Fin n)) ↦ P.parts.card)
          (fun P _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using P.card_parts_le_card)))
          (fun P ↦ ∏ B ∈ P.parts, a #B)

/-- **Formal Exponential Formula (divided form).** Over any commutative $\mathbb{Q}$-algebra $R$,
for every sequence $a : \mathbb{N} \to R$ with $a_0 = 0$ and every $n \in \mathbb{N}$,
$[X^n] \exp\bigl(\widehat{\mathcal{E}}(a)(X)\bigr) = \frac{1}{n!} \sum_{P \in
\Pi(\mathrm{Fin}\, n)} \prod_{B \in P} a_{\lvert B \rvert}$. -/
theorem coeff_exp_subst_egf {a : ℕ → R} (ha0 : a 0 = 0) (n : ℕ) :
    coeff n ((exp R).subst (egf a)) =
      algebraMap ℚ R (1 / (n.factorial : ℚ)) *
        ∑ P : Finpartition (Finset.univ : Finset (Fin n)), ∏ B ∈ P.parts, a #B := by
  rw [← factorial_smul_coeff_exp_subst_egf ha0 n, nsmul_eq_mul, ← mul_assoc,
    inv_factorial_mul_factorial, one_mul]

/-- Non-vacuity witness for the formal exponential formula: taking $a_0 = 0$ and $a_k = 1$ for
$k \ge 1$ in $\mathbb{Q}$ yields $\exp(\exp(X) - 1)$, whose $n$-th exponential coefficient is the
$n$-th Bell number `Nat.bell n`. -/
theorem factorial_smul_coeff_exp_subst_egf_bell (n : ℕ) :
    n.factorial • coeff n ((exp ℚ).subst (egf fun k ↦ if k = 0 then (0 : ℚ) else 1)) =
      (Nat.bell n : ℚ) := by
  let a : ℕ → ℚ := fun k ↦ if k = 0 then 0 else 1
  have ha0 : a 0 = 0 := by simp [a]
  let B : ℚ⟦X⟧ := (exp ℚ).subst (egf a)
  let b : ℕ → ℚ := fun k ↦ k.factorial • coeff k B
  have hB_egf : B = egf b := by
    ext k; rw [coeff_egf, show b k = (k.factorial : ℚ) * coeff k B from nsmul_eq_mul _ _,
      ← mul_assoc, inv_factorial_mul_factorial, one_mul]
  have hderiv_B : d⁄dX B = B * exp ℚ := by
    have hda : d⁄dX (egf a) = exp ℚ := by
      rw [show egf a = exp ℚ - 1 by ext k; cases k <;> simp [a], map_sub, derivative_exp,
        derivative_one, sub_zero]
    rw [derivative_subst (.of_constantCoeff_zero' (by simp [ha0])), derivative_exp, hda]
  have hrec : ∀ k, b (k + 1) = ∑ ij ∈ Finset.antidiagonal k, (k.choose ij.1 : ℚ) * b ij.2 :=
    fun k ↦ by
      have hdiff : egf (fun m ↦ b (m + 1)) =
          egf (fun m ↦ ∑ ij ∈ Finset.antidiagonal m, (m.choose ij.1 : ℚ) * b ij.1 * 1) := by
        rw [← derivative_egf, ← hB_egf, hderiv_B, hB_egf, ← egf_const_one, egf_mul]
      have hcoef := congrArg (fun f ↦ coeff k (laplaceTransform f)) hdiff
      simp only [laplaceTransform_egf, coeff_mk, mul_one] at hcoef
      rw [hcoef, ← Finset.Nat.sum_antidiagonal_swap]
      refine Finset.sum_congr rfl fun ij hij ↦ ?_
      have hij' : ij.1 + ij.2 = k := Finset.mem_antidiagonal.mp hij
      rw [Prod.fst_swap, show ij.2 = k - ij.1 by omega, Nat.choose_symm (by omega),
        show k - ij.1 = ij.2 by omega]
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero =>
      simp only [Nat.factorial_zero, one_smul, coeff_zero_eq_constantCoeff_apply]
      have h0 := constantCoeff_subst_of_constantCoeff_zero (a := egf a)
        (by change constantCoeff (egf a) = 0; simp [ha0]) (exp ℚ)
      change MvPowerSeries.constantCoeff ((exp ℚ).subst (egf a)) = (Nat.bell 0 : ℚ)
      rw [h0, constantCoeff_exp]; simp
    | succ k =>
      change b (k + 1) = _
      rw [hrec k, Nat.bell_succ', Nat.cast_sum]
      refine Finset.sum_congr rfl fun ij hij ↦ ?_
      have hij' : ij.1 + ij.2 = k := Finset.mem_antidiagonal.mp hij
      rw [show b ij.2 = (Nat.bell ij.2 : ℚ) from ih ij.2 (by omega), Nat.cast_mul]

/-- The number of set partitions of `Fin n` equals the $n$-th Bell number `Nat.bell n`. -/
theorem card_finpartition_univ_fin (n : ℕ) :
    Fintype.card (Finpartition (Finset.univ : Finset (Fin n))) = Nat.bell n := by
  let a : ℕ → ℚ := fun k ↦ if k = 0 then 0 else 1
  have h1 := factorial_smul_coeff_exp_subst_egf (R := ℚ) (a := a) (by simp [a]) n
  have hprod : ∀ P : Finpartition (Finset.univ : Finset (Fin n)), (∏ B ∈ P.parts, a #B) = 1 :=
    fun P ↦ Finset.prod_eq_one fun B hB ↦ by
      simp [a, Finset.card_ne_zero.mpr (P.nonempty_of_mem_parts hB)]
  rw [show (∑ P : Finpartition (Finset.univ : Finset (Fin n)), ∏ B ∈ P.parts, a #B) =
      (Fintype.card (Finpartition (Finset.univ : Finset (Fin n))) : ℚ) by simp [hprod]] at h1
  exact Nat.cast_injective (R := ℚ) (h1.symm.trans (factorial_smul_coeff_exp_subst_egf_bell n))

end ExponentialFormula

end PowerSeries
