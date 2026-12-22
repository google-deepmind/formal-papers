module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.Algebra.MvPolynomial.HasseDeriv.Basic

import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The Fischer–Bombieri Inner Product, Differential Representation, and Pre-Hilbert Space

This module develops the foundational algebraic and pre-Hilbert theory of the Fischer–Bombieri
(apolar) pairing on `MvPolynomial σ R` and `MvPolynomial σ 𝕜`:
1. **Multi-index factorial and symmetric Fischer bilinear form**: `MvPolynomial.multiFactorial` and
   the symmetric bilinear pairing `MvPolynomial.fischerBilin` over any commutative semiring `R`,
   including monomial orthogonality and orthogonality of distinct homogeneous degrees.
2. **Constant-coefficient differential operator representation**: `MvPolynomial.diffOp` sending
   `X i` to `pderiv i` and `X^α` to `α! • hasseDeriv α`, with the constant-term identity
   `constantCoeff (diffOp p q) = fischerBilin σ R p q`.
3. **Sesquilinear Fischer–Bombieri inner product and pre-Hilbert carrier**:
   `MvPolynomial.fischerInner`, `MvPolynomial.fischerNorm`, positive definiteness, the
   `InnerProductSpace 𝕜` carrier `MvPolynomial.FischerSpace σ 𝕜` (`toFischer`, `equiv`,
   `innerCore`), Cauchy–Schwarz, and the triangle inequality.

## Main declarations

- `MvPolynomial.multiFactorial`, `MvPolynomial.fischerBilin`, `MvPolynomial.fischerBilin_monomial`,
  `MvPolynomial.IsHomogeneous.fischerBilin_eq_zero_of_ne`
- `MvPolynomial.diffOp`, `MvPolynomial.diffOp_C`, `MvPolynomial.diffOp_X`,
  `MvPolynomial.diffOp_mul`, `MvPolynomial.constantCoeff_diffOp_eq_fischerBilin`
- `MvPolynomial.fischerInner`, `MvPolynomial.fischerNorm`, `MvPolynomial.fischerInner_monomial`,
  `MvPolynomial.fischerInner_conj_symm`, `MvPolynomial.fischerNorm_eq_zero_iff`,
  `MvPolynomial.fischerInner_self_eq_zero_iff`
- `MvPolynomial.FischerSpace`, `MvPolynomial.FischerSpace.toFischer`,
  `MvPolynomial.FischerSpace.equiv`, `MvPolynomial.FischerSpace.equiv_apply`,
  `MvPolynomial.FischerSpace.equiv_symm_apply`, `MvPolynomial.FischerSpace.instNontrivial`,
  `MvPolynomial.FischerSpace.innerCore`, `MvPolynomial.norm_fischerInner_le`,
  `MvPolynomial.fischerNorm_add_le`

## References

* Xue Jiang, Yihe Gong, *Computing Groebner bases of ideal interpolation*, arXiv:2111.07340
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped InnerProductSpace

namespace MvPolynomial

/-! ### 1. Multi-Index Factorial and Symmetric Fischer Bilinear Form -/

section MultiFactorial
variable {σ : Type*}

/-- The multi-index factorial `α! = ∏_{i ∈ supp(α)} (α i)!` of `α : σ →₀ ℕ` (`0! = 1`). -/
def multiFactorial (α : σ →₀ ℕ) : ℕ := α.prod fun _ k ↦ k.factorial

/-- Definitional expansion of `multiFactorial` as `α.prod fun _ k ↦ k.factorial`. -/
theorem multiFactorial_def (α : σ →₀ ℕ) :
    multiFactorial α = α.prod fun _ k ↦ k.factorial := rfl

/-- The multi-index factorial of the zero multi-index is `1`. -/
@[simp, grind =] theorem multiFactorial_zero : multiFactorial (0 : σ →₀ ℕ) = 1 := rfl

/-- The multi-index factorial of a single-coordinate multi-index `Finsupp.single i k` is `k!`. -/
@[simp, grind =] theorem multiFactorial_single (i : σ) (k : ℕ) :
    multiFactorial (Finsupp.single i k) = k.factorial :=
  Finsupp.prod_single_index Nat.factorial_zero

/-- Incrementing coordinate `i` multiplies `multiFactorial α` by `α i + 1`. -/
@[simp, grind =] theorem multiFactorial_add_single (α : σ →₀ ℕ) (i : σ) :
    multiFactorial (α + Finsupp.single i 1) = (α i + 1) * multiFactorial α := by
  classical
  have hs : (α + Finsupp.single i 1).support ⊆ insert i α.support :=
    Finsupp.support_add.trans (Finset.union_subset (Finset.subset_insert i _)
      (Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.mpr
        (Finset.mem_insert_self i _))))
  rw [multiFactorial_def, multiFactorial_def,
    Finsupp.prod_of_support_subset _ hs _ (fun _ _ ↦ Nat.factorial_zero),
    Finsupp.prod_of_support_subset _ (Finset.subset_insert i _) _ (fun _ _ ↦ Nat.factorial_zero)]
  by_cases hi : i ∈ α.support
  · rw [Finset.insert_eq_of_mem hi, ← Finset.mul_prod_erase _ _ hi,
      ← Finset.mul_prod_erase α.support (fun j ↦ (α j).factorial) hi]
    simp only [add_apply, Finsupp.single_eq_same, Nat.factorial_succ, mul_assoc]; congr 2
    exact Finset.prod_congr rfl fun _ hj ↦ by
      rw [Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hj), add_zero]
  · rw [Finset.prod_insert hi, Finset.prod_insert hi]
    simp only [add_apply, Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp hi,
      zero_add, Nat.factorial_one, Nat.factorial_zero, one_mul]
    exact Finset.prod_congr rfl fun j hj ↦ by
      rw [Finsupp.single_eq_of_ne (show j ≠ i from fun h ↦ hi (h.symm ▸ hj)), add_zero]

/-- Every multi-index factorial is strictly positive (`α! ≥ 1`). -/
theorem multiFactorial_pos (α : σ →₀ ℕ) : 0 < multiFactorial α :=
  Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _

/-- Every multi-index factorial is nonzero. -/
theorem multiFactorial_ne_zero (α : σ →₀ ℕ) : multiFactorial α ≠ 0 := (multiFactorial_pos α).ne'

end MultiFactorial

section Bilinear
variable {σ R : Type*} [CommSemiring R]

private lemma sum_multiFactorial_coeff_eq_of_subset {s : Finset (σ →₀ ℕ)}
    (p q : MvPolynomial σ R) (hs : p.support ⊆ s) :
    (∑ α ∈ p.support, (multiFactorial α : R) * p.coeff α * q.coeff α) =
      ∑ α ∈ s, (multiFactorial α : R) * p.coeff α * q.coeff α :=
  Finset.sum_subset hs fun α _ hα ↦ by rw [notMem_support_iff.mp hα, mul_zero, zero_mul]

variable (σ R) in
/-- Symmetric Fischer bilinear form `⟨p, q⟩_{F, R} = ∑_{α ∈ supp(p)} α! c_α(p) c_α(q)` on
`MvPolynomial σ R` over any commutative semiring `R`. -/
noncomputable def fischerBilin : MvPolynomial σ R →ₗ[R] MvPolynomial σ R →ₗ[R] R :=
  LinearMap.mk₂ R (fun p q ↦ ∑ α ∈ p.support, (multiFactorial α : R) * p.coeff α * q.coeff α)
    (fun p₁ p₂ q ↦ by
      classical
      rw [sum_multiFactorial_coeff_eq_of_subset (p₁ + p₂) q support_add,
        sum_multiFactorial_coeff_eq_of_subset p₁ q Finset.subset_union_left,
        sum_multiFactorial_coeff_eq_of_subset p₂ q Finset.subset_union_right,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun α _ ↦ by
        change (multiFactorial α : R) * (p₁.coeff α + p₂.coeff α) * q.coeff α = _; ring)
    (fun r p q ↦ by
      classical
      rw [sum_multiFactorial_coeff_eq_of_subset (r • p) q support_smul, smul_eq_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]; ring)
    (fun p q₁ q₂ ↦ by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun α _ ↦ by
        change (multiFactorial α : R) * p.coeff α * (q₁.coeff α + q₂.coeff α) = _; ring)
    (fun r p q ↦ by
      rw [smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]; ring)

/-- Definitional expansion of `fischerBilin` as a sum over `p.support`. -/
theorem fischerBilin_def (p q : MvPolynomial σ R) :
    fischerBilin σ R p q = ∑ α ∈ p.support, (multiFactorial α : R) * p.coeff α * q.coeff α := rfl

/-- The Fischer bilinear form is symmetric: `fischerBilin σ R p q = fischerBilin σ R q p`. -/
theorem fischerBilin_comm (p q : MvPolynomial σ R) :
    fischerBilin σ R p q = fischerBilin σ R q p := by
  classical
  rw [fischerBilin_def, fischerBilin_def,
    sum_multiFactorial_coeff_eq_of_subset p q Finset.subset_union_left,
    sum_multiFactorial_coeff_eq_of_subset q p Finset.subset_union_right]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Monomial orthogonality and factorial evaluation for `fischerBilin`. -/
theorem fischerBilin_monomial [DecidableEq σ] (α β : σ →₀ ℕ) (a b : R) :
    fischerBilin σ R (monomial α a) (monomial β b) =
      if α = β then (multiFactorial α : R) * a * b else 0 := by
  classical
  rw [fischerBilin_def,
    sum_multiFactorial_coeff_eq_of_subset (monomial α a) (monomial β b) support_monomial_subset,
    Finset.sum_singleton, coeff_monomial, ite_eq_left rfl, coeff_monomial]
  by_cases h : α = β <;> simp [h]

/-- Pairing a constant polynomial `C a` on the left extracts `a * constantCoeff q`. -/
@[simp, grind =] theorem fischerBilin_C_left (a : R) (q : MvPolynomial σ R) :
    fischerBilin σ R (C a) q = a * constantCoeff q := by
  classical
  rw [← monomial_zero', fischerBilin_def,
    sum_multiFactorial_coeff_eq_of_subset (monomial 0 a) q support_monomial_subset]
  simp [constantCoeff_eq, mul_comm]

/-- Pairing a constant polynomial `C b` on the right extracts `constantCoeff p * b`. -/
@[simp, grind =] theorem fischerBilin_C_right (p : MvPolynomial σ R) (b : R) :
    fischerBilin σ R p (C b) = constantCoeff p * b := by
  rw [fischerBilin_comm, fischerBilin_C_left, mul_comm]

/-- Homogeneous polynomials of distinct degrees are orthogonal under `fischerBilin`. -/
theorem IsHomogeneous.fischerBilin_eq_zero_of_ne {p q : MvPolynomial σ R} {d e : ℕ}
    (hp : p.IsHomogeneous d) (hq : q.IsHomogeneous e) (hde : d ≠ e) :
    fischerBilin σ R p q = 0 := by
  rw [fischerBilin_def]
  refine Finset.sum_eq_zero fun α hα ↦ ?_
  have hdeg : α.degree = d := by rw [Finsupp.degree_eq_weight_one]; exact hp (mem_support_iff.mp hα)
  rw [hq.coeff_eq_zero (hdeg ▸ hde), mul_zero]

/-! ### 2. Constant-Coefficient Differential Operator Representation -/

/-- Constant-coefficient differential operator algebra homomorphism `p ↦ p(∂)` on
`MvPolynomial σ R`, sending `X i` to `(pderiv i).toLinearMap` and `X^α` to `α! • hasseDeriv α`. -/
noncomputable def diffOp : MvPolynomial σ R →ₐ[R] Module.End R (MvPolynomial σ R) :=
  let L : MvPolynomial σ R →ₗ[R] Module.End R (MvPolynomial σ R) :=
    Finsupp.lsum R (fun α ↦ LinearMap.smulRight (LinearMap.id : R →ₗ[R] R)
      (multiFactorial α • hasseDeriv α)) ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap
  have hL : ∀ (α : σ →₀ ℕ) (a : R), L (monomial α a) = a • (multiFactorial α • hasseDeriv α) :=
    fun α a ↦ by simp [L]
  AlgHom.ofLinearMap L (by rw [show (1 : MvPolynomial σ R) = monomial 0 1 from rfl, hL]; simp; rfl)
    (fun p q ↦ by
      refine MvPolynomial.induction_on' p (fun α a ↦ ?_)
        (fun _ _ hp₁ hp₂ ↦ by simp [add_mul, hp₁, hp₂])
      refine MvPolynomial.induction_on' q (fun β b ↦ ?_)
        (fun _ _ hq₁ hq₂ ↦ by simp [mul_add, hq₁, hq₂])
      rw [monomial_mul_monomial, hL, hL, hL]
      have hcomb : multiFactorial (α + β) =
          multiFactorial α * (multiFactorial β * α.prod fun j k ↦ (k + β j).choose k) := by
        classical
        have hu : α.support ⊆ α.support ∪ β.support := Finset.subset_union_left
        rw [multiFactorial_def, multiFactorial_def, multiFactorial_def,
          Finsupp.prod_of_support_subset α hu _ (fun _ _ ↦ Nat.factorial_zero),
          Finsupp.prod_of_support_subset β Finset.subset_union_right _
            (fun _ _ ↦ Nat.factorial_zero),
          Finsupp.prod_of_support_subset (α + β) Finsupp.support_add _
            (fun _ _ ↦ Nat.factorial_zero),
          Finsupp.prod_of_support_subset α hu (fun j k ↦ (k + β j).choose k)
            (fun _ _ ↦ Nat.choose_zero_right _),
          ← mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ ↦ by
          rw [add_apply, mul_comm ((α i).factorial * (β i).factorial), ← mul_assoc,
            Nat.choose_symm_add, Nat.add_choose_mul_factorial_mul_factorial]
      refine LinearMap.ext fun r ↦ ?_
      rw [mul_apply_eq_comp]; simp only [LinearMap.smul_apply, map_smul, map_nsmul]
      have hcomp := LinearMap.congr_fun (hasseDeriv_comp (R := R) α β) r
      simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hcomp
      rw [hcomp, hcomb]; simp only [← Nat.cast_smul_eq_nsmul R, smul_smul, Nat.cast_mul]
      exact congrArg (· • (hasseDeriv (α + β)) r) (by ring))

/-- `diffOp` sends a monomial `monomial α a` to `a • (multiFactorial α • hasseDeriv α)`. -/
@[simp, grind =] theorem diffOp_monomial (α : σ →₀ ℕ) (a : R) :
    diffOp (monomial α a) = a • (multiFactorial α • hasseDeriv α) := by simp [diffOp]

/-- `diffOp` sends a constant polynomial `C a` to scalar multiplication `a • 1`. -/
@[grind =] theorem diffOp_C (a : R) : diffOp (C a : MvPolynomial σ R) = a • 1 := by
  rw [← algebraMap_eq, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]

/-- `diffOp` sends each coordinate `X i` to formal partial differentiation `pderiv i`. -/
@[simp, grind =] theorem diffOp_X (i : σ) :
    diffOp (X i : MvPolynomial σ R) = (pderiv i).toLinearMap := by
  rw [show (X i : MvPolynomial σ R) = monomial (Finsupp.single i 1) 1 from rfl,
    diffOp_monomial, one_smul, multiFactorial_single, Nat.factorial_one]
  exact LinearMap.ext fun p ↦ by simpa using factorial_smul_hasseDeriv_single i 1 p

/-- `diffOp` sends polynomial multiplication to operator composition. -/
theorem diffOp_mul (p q : MvPolynomial σ R) : diffOp (p * q) = diffOp p * diffOp q :=
  map_mul diffOp p q

/-- Differential constant-term identity: `(p(∂) q)(0) = ⟨p, q⟩_{F, R}`. -/
theorem constantCoeff_diffOp_eq_fischerBilin (p q : MvPolynomial σ R) :
    constantCoeff (diffOp p q) = fischerBilin σ R p q := by
  classical
  refine MvPolynomial.induction_on' p (fun α a ↦ ?_) (fun _ _ hp₁ hp₂ ↦ by
    rw [map_add diffOp, LinearMap.add_apply, map_add constantCoeff, hp₁, hp₂,
      ← LinearMap.add_apply, ← map_add (fischerBilin σ R)])
  refine MvPolynomial.induction_on' q (fun β b ↦ ?_) (fun _ _ hq₁ hq₂ ↦ by
    rw [map_add (diffOp (monomial α a)), map_add constantCoeff, hq₁, hq₂,
      ← map_add (fischerBilin σ R (monomial α a))])
  rw [fischerBilin_monomial, diffOp_monomial]
  simp only [LinearMap.smul_apply, constantCoeff_eq, AddMonoidAlgebra.coeff_smul_apply,
    ← Nat.cast_smul_eq_nsmul R, smul_eq_mul, hasseDeriv_coeff, FunLike.coe_zero,
    Pi.zero_apply, zero_add, coeff_monomial]
  by_cases h : α = β
  · subst h
    have hch : (α.prod fun _ k ↦ k.choose k) = 1 := Finset.prod_eq_one fun _ _ ↦ Nat.choose_self _
    rw [ite_eq_left rfl, ite_eq_left rfl, hch, Nat.cast_one, one_mul]; ring
  · rw [ite_eq_right h, ite_eq_right h, mul_zero, mul_zero, mul_zero]

end Bilinear

/-! ### 3. Sesquilinear Fischer–Bombieri Inner Product and Pre-Hilbert Space -/

section Sesquilinear
variable {σ 𝕜 : Type*} [RCLike 𝕜]

private lemma sum_multiFactorial_sesq_eq_of_subset {s : Finset (σ →₀ ℕ)}
    (p q : MvPolynomial σ 𝕜) (hs : p.support ⊆ s) :
    (∑ α ∈ p.support, (multiFactorial α : 𝕜) * star (p.coeff α) * q.coeff α) =
      ∑ α ∈ s, (multiFactorial α : 𝕜) * star (p.coeff α) * q.coeff α :=
  Finset.sum_subset hs fun α _ hα ↦ by rw [notMem_support_iff.mp hα, star_zero, mul_zero, zero_mul]

/-- Sesquilinear Fischer–Bombieri inner product
`⟨p, q⟩_F = ∑_{α ∈ supp(p)} α! * conj (c_α(p)) * c_α(q)` on `MvPolynomial σ 𝕜`. -/
noncomputable def fischerInner (p q : MvPolynomial σ 𝕜) : 𝕜 :=
  ∑ α ∈ p.support, (multiFactorial α : 𝕜) * star (p.coeff α) * q.coeff α

/-- Definitional expansion of `fischerInner` as a sum over `p.support`. -/
theorem fischerInner_def (p q : MvPolynomial σ 𝕜) :
    fischerInner p q = ∑ α ∈ p.support, (multiFactorial α : 𝕜) * star (p.coeff α) * q.coeff α := rfl

/-- The Fischer norm `‖p‖_F = √(∑_{α ∈ supp(p)} α! * ‖c_α(p)‖^2)` induced by `fischerInner`. -/
noncomputable def fischerNorm (p : MvPolynomial σ 𝕜) : ℝ :=
  Real.sqrt (∑ α ∈ p.support, (multiFactorial α : ℝ) * ‖p.coeff α‖ ^ 2)

/-- Definitional expansion of `fischerNorm` as a square root of factorial-weighted squared norms. -/
theorem fischerNorm_def (p : MvPolynomial σ 𝕜) :
    fischerNorm p = Real.sqrt (∑ α ∈ p.support, (multiFactorial α : ℝ) * ‖p.coeff α‖ ^ 2) := rfl

/-- Expressing `fischerInner` via `fischerBilin` after conjugating the first polynomial. -/
theorem fischerInner_eq_fischerBilin_map_conj (p q : MvPolynomial σ 𝕜) :
    fischerInner p q = fischerBilin σ 𝕜 (map (starRingEnd 𝕜) p) q := by
  classical
  rw [fischerInner_def, fischerBilin_def,
    sum_multiFactorial_coeff_eq_of_subset _ q (support_map_subset _ _)]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [coeff_map, RCLike.star_def]

/-- Conjugate symmetry: `⟨q, p⟩_F = conj ⟨p, q⟩_F`. -/
theorem fischerInner_conj_symm (p q : MvPolynomial σ 𝕜) :
    star (fischerInner q p) = fischerInner p q := by
  classical
  rw [fischerInner_def, fischerInner_def,
    sum_multiFactorial_sesq_eq_of_subset q p Finset.subset_union_right,
    sum_multiFactorial_sesq_eq_of_subset p q Finset.subset_union_left, star_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [star_mul', star_star, star_natCast]; ring

/-- `fischerInner` vanishes when its first argument is `0`. -/
@[simp, grind =] theorem fischerInner_zero_left (q : MvPolynomial σ 𝕜) : fischerInner 0 q = 0 := by
  simp [fischerInner_def]

/-- `fischerInner` vanishes when its second argument is `0`. -/
@[simp, grind =] theorem fischerInner_zero_right (p : MvPolynomial σ 𝕜) : fischerInner p 0 = 0 := by
  simp [fischerInner_def]

/-- Additivity of `fischerInner` in its first argument. -/
theorem fischerInner_add_left (p₁ p₂ q : MvPolynomial σ 𝕜) :
    fischerInner (p₁ + p₂) q = fischerInner p₁ q + fischerInner p₂ q := by
  rw [fischerInner_eq_fischerBilin_map_conj, map_add, map_add, LinearMap.add_apply,
    ← fischerInner_eq_fischerBilin_map_conj, ← fischerInner_eq_fischerBilin_map_conj]

/-- Additivity of `fischerInner` in its second argument. -/
theorem fischerInner_add_right (p q₁ q₂ : MvPolynomial σ 𝕜) :
    fischerInner p (q₁ + q₂) = fischerInner p q₁ + fischerInner p q₂ := by
  rw [fischerInner_eq_fischerBilin_map_conj, map_add,
    ← fischerInner_eq_fischerBilin_map_conj, ← fischerInner_eq_fischerBilin_map_conj]

/-- Conjugate-homogeneity of `fischerInner` in its first argument:
`⟨c • p, q⟩_F = star c * ⟨p, q⟩_F`. -/
theorem fischerInner_smul_left (c : 𝕜) (p q : MvPolynomial σ 𝕜) :
    fischerInner (c • p) q = star c * fischerInner p q := by
  rw [fischerInner_eq_fischerBilin_map_conj, smul_eq_C_mul, map_mul, map_C, ← smul_eq_C_mul,
    map_smul, LinearMap.smul_apply, smul_eq_mul, RCLike.star_def,
    ← fischerInner_eq_fischerBilin_map_conj]

/-- Homogeneity of `fischerInner` in its second argument: `⟨p, c • q⟩_F = c * ⟨p, q⟩_F`. -/
theorem fischerInner_smul_right (c : 𝕜) (p q : MvPolynomial σ 𝕜) :
    fischerInner p (c • q) = c * fischerInner p q := by
  rw [fischerInner_eq_fischerBilin_map_conj, map_smul, smul_eq_mul,
    ← fischerInner_eq_fischerBilin_map_conj]

/-- Subtraction law for `fischerInner` in its first argument. -/
theorem fischerInner_sub_left (p₁ p₂ q : MvPolynomial σ 𝕜) :
    fischerInner (p₁ - p₂) q = fischerInner p₁ q - fischerInner p₂ q := by
  rw [fischerInner_eq_fischerBilin_map_conj, map_sub, map_sub, LinearMap.sub_apply,
    ← fischerInner_eq_fischerBilin_map_conj, ← fischerInner_eq_fischerBilin_map_conj]

/-- Subtraction law for `fischerInner` in its second argument. -/
theorem fischerInner_sub_right (p q₁ q₂ : MvPolynomial σ 𝕜) :
    fischerInner p (q₁ - q₂) = fischerInner p q₁ - fischerInner p q₂ := by
  rw [fischerInner_eq_fischerBilin_map_conj, map_sub,
    ← fischerInner_eq_fischerBilin_map_conj, ← fischerInner_eq_fischerBilin_map_conj]

/-- Pairing a constant polynomial `C a` on the left extracts `star a * constantCoeff q`. -/
@[simp, grind =] theorem fischerInner_C_left (a : 𝕜) (q : MvPolynomial σ 𝕜) :
    fischerInner (C a) q = star a * constantCoeff q := by
  rw [fischerInner_eq_fischerBilin_map_conj, map_C, fischerBilin_C_left, RCLike.star_def]

/-- Pairing a constant polynomial `C b` on the right extracts `star (constantCoeff p) * b`. -/
@[simp, grind =] theorem fischerInner_C_right (p : MvPolynomial σ 𝕜) (b : 𝕜) :
    fischerInner p (C b) = star (constantCoeff p) * b := by
  rw [← fischerInner_conj_symm, fischerInner_C_left, star_mul', star_star, mul_comm]

/-- Monomial orthogonality and factorial evaluation for `fischerInner`. -/
theorem fischerInner_monomial [DecidableEq σ] (α β : σ →₀ ℕ) (a b : 𝕜) :
    fischerInner (monomial α a) (monomial β b) =
      if α = β then (multiFactorial α : 𝕜) * star a * b else 0 := by
  rw [fischerInner_eq_fischerBilin_map_conj, map_monomial, fischerBilin_monomial, RCLike.star_def]

/-- Homogeneous polynomials of distinct degrees are orthogonal under `fischerInner`. -/
theorem IsHomogeneous.fischerInner_eq_zero_of_ne {p q : MvPolynomial σ 𝕜} {d e : ℕ}
    (hp : p.IsHomogeneous d) (hq : q.IsHomogeneous e) (hde : d ≠ e) :
    fischerInner p q = 0 := by
  rw [fischerInner_def]
  refine Finset.sum_eq_zero fun α hα ↦ ?_
  have hdeg : α.degree = d := by rw [Finsupp.degree_eq_weight_one]; exact hp (mem_support_iff.mp hα)
  rw [hq.coeff_eq_zero (hdeg ▸ hde), mul_zero]

/-- Self-pairing identity: `⟨p, p⟩_F = (‖p‖_F ^ 2 : 𝕜)`. -/
theorem fischerInner_self_eq_fischerNorm_sq (p : MvPolynomial σ 𝕜) :
    fischerInner p p = ((fischerNorm p ^ 2 : ℝ) : 𝕜) := by
  rw [fischerNorm_def, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity),
    fischerInner_def, RCLike.ofReal_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [mul_assoc, RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_mul, RCLike.ofReal_natCast,
      RCLike.ofReal_pow]

/-- Squared Fischer norm equals the real part of the self-pairing: `‖p‖_F ^ 2 = re ⟨p, p⟩_F`. -/
theorem fischerNorm_sq_eq_re_fischerInner (p : MvPolynomial σ 𝕜) :
    fischerNorm p ^ 2 = RCLike.re (fischerInner p p) := by
  rw [fischerInner_self_eq_fischerNorm_sq, RCLike.ofReal_re]

/-- The Fischer norm is nonnegative: `0 ≤ ‖p‖_F`. -/
theorem fischerNorm_nonneg (p : MvPolynomial σ 𝕜) : 0 ≤ fischerNorm p := Real.sqrt_nonneg _

/-- The Fischer norm of the zero polynomial is `0`. -/
@[simp, grind =] theorem fischerNorm_zero : fischerNorm (0 : MvPolynomial σ 𝕜) = 0 := by
  simp [fischerNorm_def]

/-- Positive definiteness of the Fischer norm: `‖p‖_F = 0 ↔ p = 0`. -/
@[simp, grind =] theorem fischerNorm_eq_zero_iff {p : MvPolynomial σ 𝕜} :
    fischerNorm p = 0 ↔ p = 0 := by
  have hnn : ∀ α ∈ p.support, 0 ≤ (multiFactorial α : ℝ) * ‖p.coeff α‖ ^ 2 := fun _ _ ↦ by
    positivity
  rw [fischerNorm_def, Real.sqrt_eq_zero (Finset.sum_nonneg hnn),
    Finset.sum_eq_zero_iff_of_nonneg hnn]
  refine ⟨fun h ↦ MvPolynomial.ext _ _ fun α ↦ ?_, fun hp ↦ by simp [hp]⟩
  by_cases hα : α ∈ p.support
  · simpa using sq_eq_zero_iff.mp
      ((mul_eq_zero.mp (h α hα)).resolve_left (Nat.cast_ne_zero.mpr (multiFactorial_ne_zero α)))
  · exact notMem_support_iff.mp hα

/-- Positive definiteness of the Fischer–Bombieri self-pairing: `⟨p, p⟩_F = 0 ↔ p = 0`. -/
@[simp, grind =] theorem fischerInner_self_eq_zero_iff {p : MvPolynomial σ 𝕜} :
    fischerInner p p = 0 ↔ p = 0 := by
  rw [fischerInner_self_eq_fischerNorm_sq, RCLike.ofReal_eq_zero, sq_eq_zero_iff,
    fischerNorm_eq_zero_iff]

variable (σ 𝕜) in
/-- One-field wrapper around `MvPolynomial σ 𝕜` endowed with the `NormedAddCommGroup` and
`InnerProductSpace 𝕜` instances induced by `fischerInner`. -/
@[ext] structure FischerSpace where
  /-- Underlying multivariate polynomial of an element of `FischerSpace`. -/
  ofFischer : MvPolynomial σ 𝕜

namespace FischerSpace

/-- Canonical constructor embedding `MvPolynomial σ 𝕜` into `FischerSpace σ 𝕜`. -/
def toFischer (p : MvPolynomial σ 𝕜) : FischerSpace σ 𝕜 := ⟨p⟩

/-- Unwrapping `toFischer p` recovers `p`. -/
@[simp, grind =] theorem ofFischer_toFischer (p : MvPolynomial σ 𝕜) :
    (toFischer p).ofFischer = p := rfl

/-- Re-wrapping `u.ofFischer` recovers `u`. -/
@[simp, grind =] theorem toFischer_ofFischer (u : FischerSpace σ 𝕜) :
    toFischer u.ofFischer = u := rfl

/-- `ofFischer` is injective on `FischerSpace σ 𝕜`. -/
theorem ofFischer_injective :
    Function.Injective (ofFischer (σ := σ) (𝕜 := 𝕜)) := fun _ _ ↦ FischerSpace.ext

/-- Zero element of `FischerSpace σ 𝕜`. -/
noncomputable instance instZero : Zero (FischerSpace σ 𝕜) := ⟨⟨0⟩⟩

/-- Addition on `FischerSpace σ 𝕜` inherited from `MvPolynomial`. -/
noncomputable instance instAdd : Add (FischerSpace σ 𝕜) := ⟨fun u v ↦ ⟨u.ofFischer + v.ofFischer⟩⟩

/-- Negation on `FischerSpace σ 𝕜` inherited from `MvPolynomial`. -/
noncomputable instance instNeg : Neg (FischerSpace σ 𝕜) := ⟨fun u ↦ ⟨-u.ofFischer⟩⟩

/-- Subtraction on `FischerSpace σ 𝕜` inherited from `MvPolynomial`. -/
noncomputable instance instSub : Sub (FischerSpace σ 𝕜) := ⟨fun u v ↦ ⟨u.ofFischer - v.ofFischer⟩⟩

/-- Scalar multiplication on `FischerSpace σ 𝕜` inherited from `MvPolynomial`. -/
noncomputable instance instSMul {M : Type*} [SMul M (MvPolynomial σ 𝕜)] :
    SMul M (FischerSpace σ 𝕜) := ⟨fun c u ↦ ⟨c • u.ofFischer⟩⟩

/-- Additive commutative group structure on `FischerSpace σ 𝕜` inherited from `MvPolynomial`. -/
noncomputable instance instAddCommGroup : AddCommGroup (FischerSpace σ 𝕜) :=
  ofFischer_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `𝕜`-module structure on `FischerSpace σ 𝕜` inherited from `MvPolynomial`. -/
noncomputable instance instModule : Module 𝕜 (FischerSpace σ 𝕜) :=
  Function.Injective.module 𝕜 ⟨⟨ofFischer, rfl⟩, fun _ _ ↦ rfl⟩ ofFischer_injective (fun _ _ ↦ rfl)

/-- `FischerSpace σ 𝕜` is nontrivial, witnessed by the images of `0` and `1`. -/
noncomputable instance instNontrivial : Nontrivial (FischerSpace σ 𝕜) :=
  ⟨⟨toFischer 0, toFischer 1, fun h ↦ zero_ne_one (congrArg ofFischer h)⟩⟩

/-- `toFischer` maps `0` to `0`. -/
@[simp, grind =] theorem toFischer_zero : toFischer (0 : MvPolynomial σ 𝕜) = 0 := rfl

/-- `toFischer` preserves polynomial addition. -/
@[simp, grind =] theorem toFischer_add (p q : MvPolynomial σ 𝕜) :
    toFischer (p + q) = toFischer p + toFischer q := rfl

/-- `toFischer` preserves negation. -/
@[simp, grind =] theorem toFischer_neg (p : MvPolynomial σ 𝕜) :
    toFischer (-p) = -toFischer p := rfl

/-- `toFischer` preserves subtraction. -/
@[simp, grind =] theorem toFischer_sub (p q : MvPolynomial σ 𝕜) :
    toFischer (p - q) = toFischer p - toFischer q := rfl

/-- `toFischer` preserves scalar multiplication by `𝕜`. -/
@[simp, grind =] theorem toFischer_smul (c : 𝕜) (p : MvPolynomial σ 𝕜) :
    toFischer (c • p) = c • toFischer p := rfl

/-- Linear equivalence identifying `MvPolynomial σ 𝕜` with `FischerSpace σ 𝕜`. -/
noncomputable def equiv : MvPolynomial σ 𝕜 ≃ₗ[𝕜] FischerSpace σ 𝕜 where
  toFun := toFischer
  invFun := ofFischer
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluating `equiv` on `p` yields `toFischer p`. -/
@[simp, grind =] theorem equiv_apply (p : MvPolynomial σ 𝕜) : equiv p = toFischer p := rfl

/-- Evaluating `equiv.symm` on `u` yields `u.ofFischer`. -/
@[simp, grind =] theorem equiv_symm_apply (u : FischerSpace σ 𝕜) :
    equiv.symm u = u.ofFischer := rfl

/-- `InnerProductSpace.Core` witness for the Fischer–Bombieri inner product on `FischerSpace`. -/
@[instance_reducible]
noncomputable def innerCore : InnerProductSpace.Core 𝕜 (FischerSpace σ 𝕜) where
  inner u v := fischerInner u.ofFischer v.ofFischer
  conj_inner_symm u v := by
    rw [← RCLike.star_def]; exact fischerInner_conj_symm u.ofFischer v.ofFischer
  re_inner_nonneg u := fischerNorm_sq_eq_re_fischerInner u.ofFischer ▸ sq_nonneg _
  add_left u v w := fischerInner_add_left u.ofFischer v.ofFischer w.ofFischer
  smul_left u v r := by
    rw [← RCLike.star_def]; exact fischerInner_smul_left r u.ofFischer v.ofFischer
  definite _ hu := FischerSpace.ext (fischerInner_self_eq_zero_iff.mp hu)

/-- Normed additive commutative group structure on `FischerSpace σ 𝕜` induced by `fischerNorm`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (FischerSpace σ 𝕜) :=
  @InnerProductSpace.Core.toNormedAddCommGroup 𝕜 (FischerSpace σ 𝕜) _ _ _ innerCore

/-- Pre-Hilbert `InnerProductSpace 𝕜` structure on `FischerSpace σ 𝕜`. -/
noncomputable instance instInnerProductSpace : InnerProductSpace 𝕜 (FischerSpace σ 𝕜) :=
  @InnerProductSpace.ofCore 𝕜 (FischerSpace σ 𝕜) _ _ _ innerCore.toCore

/-- The inner product of `toFischer p` and `toFischer q` equals `fischerInner p q`. -/
@[simp, grind =] theorem inner_toFischer (p q : MvPolynomial σ 𝕜) :
    ⟪toFischer p, toFischer q⟫_𝕜 = fischerInner p q := rfl

/-- The norm of `toFischer p` equals `fischerNorm p`. -/
@[simp, grind =] theorem norm_toFischer (p : MvPolynomial σ 𝕜) :
    ‖toFischer p‖ = fischerNorm p := by
  change Real.sqrt (RCLike.re (fischerInner p p)) = fischerNorm p
  rw [← fischerNorm_sq_eq_re_fischerInner, Real.sqrt_sq (fischerNorm_nonneg p)]

end FischerSpace

/-- **Cauchy–Schwarz inequality**: `‖⟨p, q⟩_F‖ ≤ ‖p‖_F * ‖q‖_F`. -/
theorem norm_fischerInner_le (p q : MvPolynomial σ 𝕜) :
    ‖fischerInner p q‖ ≤ fischerNorm p * fischerNorm q := by
  simpa only [FischerSpace.inner_toFischer, FischerSpace.norm_toFischer] using
    norm_inner_le_norm (𝕜 := 𝕜) (FischerSpace.toFischer p) (FischerSpace.toFischer q)

/-- **Triangle inequality**: `‖p + q‖_F ≤ ‖p‖_F + ‖q‖_F`. -/
theorem fischerNorm_add_le (p q : MvPolynomial σ 𝕜) :
    fischerNorm (p + q) ≤ fischerNorm p + fischerNorm q := by
  simpa only [← FischerSpace.toFischer_add, FischerSpace.norm_toFischer] using
    norm_add_le (FischerSpace.toFischer p) (FischerSpace.toFischer q)

/-- Positive homogeneity of the Fischer norm: `‖c • p‖_F = ‖c‖ * ‖p‖_F`. -/
@[simp, grind =] theorem fischerNorm_smul (c : 𝕜) (p : MvPolynomial σ 𝕜) :
    fischerNorm (c • p) = ‖c‖ * fischerNorm p := by
  simpa only [← FischerSpace.toFischer_smul, FischerSpace.norm_toFischer] using
    norm_smul c (FischerSpace.toFischer p)

/-- Invariance of the Fischer norm under negation: `‖-p‖_F = ‖p‖_F`. -/
@[simp, grind =] theorem fischerNorm_neg (p : MvPolynomial σ 𝕜) :
    fischerNorm (-p) = fischerNorm p := by
  simpa only [← FischerSpace.toFischer_neg, FischerSpace.norm_toFischer] using
    norm_neg (FischerSpace.toFischer p)

end Sesquilinear
end MvPolynomial
