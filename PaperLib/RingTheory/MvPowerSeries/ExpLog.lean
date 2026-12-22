module

public import Mathlib.RingTheory.PowerSeries.Log
public import TauCeti.RingTheory.Ideal.PrincipalUnitGroup
public import TauCeti.RingTheory.MvPowerSeries.Equiv
public import TauCeti.RingTheory.MvPowerSeries.HasseDeriv.Basic
public import TauCeti.RingTheory.MvPowerSeries.Substitution

import TauCeti.RingTheory.MvPowerSeries.Basic
import TauCeti.RingTheory.MvPowerSeries.Rename

/-!
# Algebraic Formal Taylor Expansion and Multivariate Exponential-Logarithm Calculus

This module develops the characteristic-free formal Taylor expansion of multivariate formal power
series via Hasse derivatives over arbitrary commutative rings and arbitrary variable index types,
followed by the multivariate formal exponential, logarithm, principal unit isomorphism, coordinate
partial differential equations, and formal binomial power calculus over commutative `ℚ`-algebras:

1. **Characteristic-free formal Taylor expansion (`MvPowerSeries.taylorSubst`,
   `MvPowerSeries.hasSubst_taylorSubst`, `MvPowerSeries.coeff_subst_taylorSubst`,
   `MvPowerSeries.coeff_sumAlgEquiv_subst_taylorSubst`)**: over any commutative ring `R` and any
   (not necessarily finite) index set `σ`, the diagonal-translation family
   `taylorSubst σ R : i ↦ X (Sum.inl i) + X (Sum.inr i)` in `MvPowerSeries (σ ⊕ σ) R` satisfies
   `MvPowerSeries.HasSubst` unconditionally and expands every `f : MvPowerSeries σ R` as
   `coeff (a.sumElim b) (subst (taylorSubst σ R) f) = coeff a (hasseDeriv b f)`, equivalently
   identifying the `b`-th outer coefficient under `MvPowerSeries.sumAlgEquiv` with `hasseDeriv b f`.
2. **Multivariate formal exponential, logarithm, principal units, and formal binomial series
   (`MvPowerSeries.formalExp`, `MvPowerSeries.formalLog`, `MvPowerSeries.principalUnitSubgroup`,
   `MvPowerSeries.formalBinom`)**: defined over any commutative `ℚ`-algebra `A` and any index type
   `σ` via univariate `PowerSeries.subst` into `PowerSeries.exp A` and `PowerSeries.log A`, together
   with the multiplicative subgroup `principalUnitSubgroup σ A ≤ (MvPowerSeries σ A)ˣ` of units with
   constant coefficient `1` (bridged to `TauCeti`'s `Ideal.principalUnitGroup`) and the formal
   binomial series `(1 + f) ^ a := formalExp (a • formalLog (1 + f))`.
3. **Mutual inverses, group isomorphism, differential equations, and formal binomial laws
   (`MvPowerSeries.formalLog_formalExp`, `MvPowerSeries.formalExp_formalLog`,
   `MvPowerSeries.formalExp_add`, `MvPowerSeries.formalLog_mul`, `MvPowerSeries.formalExpMulEquiv`,
   `MvPowerSeries.pderiv_formalExp`, `MvPowerSeries.mul_pderiv_formalLog`,
   `MvPowerSeries.formalBinom_add`, `MvPowerSeries.formalBinom_mul`,
   `MvPowerSeries.formalBinom_natCast`, `MvPowerSeries.one_add_mul_pderiv_formalBinom`)**: inverse
   identities and addition-to-multiplication functional equations (both for nilpotent perturbations
   and in `@[simp]` constant-free / principal-unit normal form), the canonical group isomorphism
   `Multiplicative (RingHom.ker constantCoeff) ≃* principalUnitSubgroup σ A`, coordinate partial
   differential identities via `PowerSeries.pderiv_subst`, algebraic laws of `formalBinom`, and
   nontrivial witnesses including the non-polynomial formal square root `(1 + X₀ + X₁) ^ (1 / 2)`
   in `MvPowerSeries (Fin 2) ℚ`.

## Main declarations

* `MvPowerSeries.taylorSubst`: the diagonal-translation family
  `i ↦ X (Sum.inl i) + X (Sum.inr i)` in `MvPowerSeries (σ ⊕ σ) R`.
* `MvPowerSeries.hasSubst_taylorSubst`: unconditional substitutability of `taylorSubst σ R` for
  arbitrary index type `σ`.
* `MvPowerSeries.coeff_subst_taylorSubst`,
  `MvPowerSeries.coeff_subst_taylorSubst_eq_prod_choose_mul`,
  `MvPowerSeries.coeff_sumAlgEquiv_subst_taylorSubst`: formal Taylor coefficient formulas in terms
  of multivariate Hasse derivatives `MvPowerSeries.hasseDeriv`.
* `MvPowerSeries.formalExp`, `MvPowerSeries.formalLog`, `MvPowerSeries.formalBinom`: multivariate
  formal exponential, logarithm, and binomial power series over a commutative `ℚ`-algebra.
* `MvPowerSeries.principalUnitSubgroup`: the subgroup of `(MvPowerSeries σ A)ˣ` consisting of units
  with constant coefficient `1`.
* `MvPowerSeries.formalExpMulEquiv`: the canonical multiplicative group isomorphism between
  `Multiplicative (RingHom.ker constantCoeff)` and `principalUnitSubgroup σ A`.
* `MvPowerSeries.pderiv_formalExp`, `MvPowerSeries.mul_pderiv_formalLog`,
  `MvPowerSeries.one_add_mul_pderiv_formalBinom`: coordinate partial differential equations for the
  formal exponential, logarithm, and binomial power series.
* `MvPowerSeries.formalBinom_half_X_add_X_sq`,
  `MvPowerSeries.formalBinom_half_X_add_X_notMem_range_coe`: concrete witness exhibiting a genuine
  non-polynomial formal power series square root of `1 + X 0 + X 1` over `ℚ`.

## References

* Ann du Crest de Villeneuve, *From the Adler--Moser polynomials to the polynomial tau functions
  of KdV*, arXiv:1709.05632 (2017) (source licensed under CC0 1.0).
-/

public section

noncomputable section

namespace MvPowerSeries

/-! ### Characteristic-Free Formal Taylor Expansion via Hasse Derivatives -/

section Taylor

variable (σ R : Type*) [CommRing R]

/-- The diagonal-translation substitution family `i ↦ X (Sum.inl i) + X (Sum.inr i)` in the
disjoint-union formal power series ring `MvPowerSeries (σ ⊕ σ) R`. -/
def taylorSubst : σ → MvPowerSeries (σ ⊕ σ) R :=
  fun i ↦ X (Sum.inl i) + X (Sum.inr i)

/-- Explicit formula for `MvPowerSeries.taylorSubst`. -/
theorem taylorSubst_def :
    taylorSubst σ R = fun i ↦ X (Sum.inl i) + X (Sum.inr i) :=
  (rfl)

variable {σ R}

/-- Pointwise evaluation of `MvPowerSeries.taylorSubst` at an index `i`. -/
@[simp, grind =]
theorem taylorSubst_apply (i : σ) :
    taylorSubst σ R i = X (Sum.inl i) + X (Sum.inr i) :=
  (rfl)

/-- Every component of `MvPowerSeries.taylorSubst` has vanishing constant coefficient. -/
theorem constantCoeff_taylorSubst (i : σ) :
    constantCoeff (taylorSubst σ R i) = 0 := by
  simp [taylorSubst_apply]

variable (σ R) in
/-- The diagonal-translation family `taylorSubst σ R` satisfies `MvPowerSeries.HasSubst` over any
commutative ring `R` and any (not necessarily finite) index set `σ`. -/
theorem hasSubst_taylorSubst : HasSubst (taylorSubst σ R) := by
  rw [taylorSubst_def]
  exact (HasSubst.X.comp_injective Sum.inl_injective).add
    (HasSubst.X.comp_injective Sum.inr_injective)

private theorem sumAlgEquiv_subst_taylorSubst_coe (P : MvPolynomial σ R) :
    sumAlgEquiv R R σ σ (subst (taylorSubst σ R) (P : MvPowerSeries σ R)) =
      ((MvPolynomial.map (MvPolynomial.coeToMvPowerSeries.ringHom (σ := σ) (R := R))
        (MvPolynomial.taylor (MvPolynomial.X : σ → MvPolynomial σ R)
          (MvPolynomial.map MvPolynomial.C P))) :
        MvPowerSeries σ (MvPowerSeries σ R)) := by
  rw [subst_coe]
  induction P using MvPolynomial.induction_on with
  | C r =>
    simp only [MvPolynomial.aeval_C, algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      MvPolynomial.map_C, MvPolynomial.taylor_C, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
      MvPolynomial.coe_C]
    simp
  | add p q hp hq =>
    simp [hp, hq]
  | mul_X p i hp =>
    simp [MvPolynomial.taylor_X, hp]

/-- Exchanging the left and right variable blocks of `σ ⊕ σ` leaves the formal Taylor translate
`subst (taylorSubst σ R) f` invariant. -/
theorem subst_taylorSubst_swap (f : MvPowerSeries σ R) :
    rename (Equiv.sumComm σ σ) (subst (taylorSubst σ R) f) = subst (taylorSubst σ R) f := by
  have hswap : HasSubst (X ∘ (Equiv.sumComm σ σ) : σ ⊕ σ → MvPowerSeries (σ ⊕ σ) R) :=
    HasSubst.X_comp (Equiv.sumComm σ σ)
  rw [rename_eq_subst, subst_comp_subst_apply (hasSubst_taylorSubst σ R) hswap]
  congr 1
  funext i
  rw [taylorSubst_apply, subst_add hswap, subst_X hswap, subst_X hswap]
  simp [add_comm]

/-- Coefficient of `X^b Y^a` in `subst (taylorSubst σ R) f` when the first block carries the
differentiation multi-index `b` and the second block carries `a`: it equals the `a`-th coefficient
of the `b`-th Hasse derivative `hasseDeriv b f`. -/
theorem coeff_subst_taylorSubst_swap (f : MvPowerSeries σ R) (a b : σ →₀ ℕ) :
    coeff (b.sumElim a) (subst (taylorSubst σ R) f) = coeff a (hasseDeriv b f) := by
  have hmon (m : σ →₀ ℕ) :
      coeff (b.sumElim a) (m.prod fun i k ↦ taylorSubst σ R i ^ k) =
        coeff a (hasseDeriv b (monomial m (1 : R))) := by
    let P : MvPolynomial σ R := MvPolynomial.monomial m 1
    have hsub : subst (taylorSubst σ R) (P : MvPowerSeries σ R) =
        m.prod fun i k ↦ taylorSubst σ R i ^ k := by
      rw [subst_coe, MvPolynomial.aeval_monomial, map_one, one_mul]
    rw [← hsub, ← coeff_coeff_sumAlgEquiv (R := R), sumAlgEquiv_subst_taylorSubst_coe,
      MvPolynomial.coeff_coe, MvPolynomial.coeff_map, MvPolynomial.coeff_taylor_X_map_C,
      MvPolynomial.coeToMvPowerSeries.ringHom_apply, ← hasseDeriv_coe]
    simp [P]
  rw [coeff_subst (hasSubst_taylorSubst σ R), finsum_eq_single _ (a + b)]
  · rw [hmon (a + b), coeff_hasseDeriv, coeff_monomial_same, mul_one, smul_eq_mul, mul_comm,
      coeff_hasseDeriv]
  · intro m hm
    rw [hmon m, coeff_hasseDeriv, coeff_monomial_ne (Ne.symm hm), mul_zero, smul_zero]

/-- **Characteristic-free formal Taylor expansion**: for any `f : MvPowerSeries σ R` over any
commutative ring `R` and any multi-indices `a b : σ →₀ ℕ`, the `(a, b)`-coefficient of
`subst (taylorSubst σ R) f` equals `coeff a (hasseDeriv b f)`. -/
theorem coeff_subst_taylorSubst (f : MvPowerSeries σ R) (a b : σ →₀ ℕ) :
    coeff (a.sumElim b) (subst (taylorSubst σ R) f) = coeff a (hasseDeriv b f) := by
  have heq : (b.sumElim a).equivMapDomain (Equiv.sumComm σ σ) = a.sumElim b := by
    ext (i | j) <;> simp
  rw [← subst_taylorSubst_swap f, ← heq, coeff_equivMapDomain_rename,
    coeff_subst_taylorSubst_swap]

/-- Explicit multi-index binomial-coefficient formula for the `(a, b)`-coefficient of the formal
Taylor translate `subst (taylorSubst σ R) f`. -/
theorem coeff_subst_taylorSubst_eq_prod_choose_mul (f : MvPowerSeries σ R) (a b : σ →₀ ℕ) :
    coeff (a.sumElim b) (subst (taylorSubst σ R) f) =
      ((b.prod fun i k ↦ (a i + k).choose k : ℕ) : R) * coeff (a + b) f := by
  rw [coeff_subst_taylorSubst, coeff_hasseDeriv]

/-- Under `MvPowerSeries.sumAlgEquiv`, the `b`-th outer coefficient of the formal Taylor translate
`subst (taylorSubst σ R) f` in `MvPowerSeries σ (MvPowerSeries σ R)` is the `b`-th Hasse derivative
`hasseDeriv b f`. -/
@[simp]
theorem coeff_sumAlgEquiv_subst_taylorSubst (f : MvPowerSeries σ R) (b : σ →₀ ℕ) :
    coeff b (sumAlgEquiv R R σ σ (subst (taylorSubst σ R) f)) = hasseDeriv b f := by
  ext a
  rw [coeff_coeff_sumAlgEquiv, coeff_subst_taylorSubst_swap]

/-- Symmetrically, exchanging the two variable blocks of `σ ⊕ σ` before applying
`MvPowerSeries.sumAlgEquiv` still yields `hasseDeriv b f` as the `b`-th outer coefficient. -/
theorem coeff_sumAlgEquiv_rename_sumComm_subst_taylorSubst
    (f : MvPowerSeries σ R) (b : σ →₀ ℕ) :
    coeff b (sumAlgEquiv R R σ σ (rename (Equiv.sumComm σ σ) (subst (taylorSubst σ R) f))) =
      hasseDeriv b f := by
  rw [subst_taylorSubst_swap, coeff_sumAlgEquiv_subst_taylorSubst]

end Taylor

/-! ### Principal Unit Subgroup of Multivariate Formal Power Series -/

section PrincipalUnits

variable (σ A : Type*) [Ring A]

/-- The multiplicative subgroup of principal units of `MvPowerSeries σ A`, consisting of units `u`
with `constantCoeff u = 1`. -/
def principalUnitSubgroup : Subgroup (MvPowerSeries σ A)ˣ where
  carrier := {u | constantCoeff (u : MvPowerSeries σ A) = 1}
  one_mem' := by simp
  mul_mem' {u v} hu hv := by simp_all
  inv_mem' {u} hu := by
    have h := congrArg (constantCoeff (σ := σ) (R := A)) u.inv_mul
    rw [map_mul, map_one, hu, mul_one] at h
    exact h

/-- Carrier characterization of `MvPowerSeries.principalUnitSubgroup`. -/
theorem principalUnitSubgroup_def :
    (principalUnitSubgroup σ A : Set (MvPowerSeries σ A)ˣ) =
      {u : (MvPowerSeries σ A)ˣ | constantCoeff (u : MvPowerSeries σ A) = 1} :=
  (rfl)

variable {σ A}

/-- Membership in `MvPowerSeries.principalUnitSubgroup σ A` means constant coefficient `1`. -/
@[simp, grind =]
theorem mem_principalUnitSubgroup_iff {u : (MvPowerSeries σ A)ˣ} :
    u ∈ principalUnitSubgroup σ A ↔ constantCoeff (u : MvPowerSeries σ A) = 1 :=
  Iff.rfl

variable (σ A) in
/-- `MvPowerSeries.principalUnitSubgroup σ A` coincides with `TauCeti`'s
`Ideal.principalUnitGroup` applied to the augmentation kernel `RingHom.ker constantCoeff`. -/
theorem principalUnitSubgroup_eq_principalUnitGroup :
    principalUnitSubgroup σ A =
      (RingHom.ker (constantCoeff (σ := σ) (R := A))).principalUnitGroup := by
  ext u
  simp [sub_eq_zero]

end PrincipalUnits

/-! ### Multivariate Formal Exponential, Logarithm, and Binomial Series -/

section Definitions

variable {σ A : Type*} [CommRing A] [Algebra ℚ A]

/-- The multivariate formal exponential series `Exp(f) = ∑ (1 / n!) f ^ n`, defined by substituting
`f` into the univariate exponential series `PowerSeries.exp A`. When `constantCoeff f` is nilpotent
(and in particular when `constantCoeff f = 0`), this evaluates the convergent formal series. -/
def formalExp (f : MvPowerSeries σ A) : MvPowerSeries σ A :=
  (PowerSeries.exp A).subst f

/-- Explicit formula for `MvPowerSeries.formalExp` in terms of `PowerSeries.exp`. -/
theorem formalExp_def (f : MvPowerSeries σ A) :
    formalExp f = (PowerSeries.exp A).subst f :=
  (rfl)

/-- The multivariate formal logarithm series `Log(u) = ∑ ((-1)^(n+1) / n) (u - 1) ^ n`, defined by
substituting `u - 1` into `PowerSeries.log A`. -/
def formalLog (u : MvPowerSeries σ A) : MvPowerSeries σ A :=
  (PowerSeries.log A).subst (u - 1)

/-- Explicit formula for `MvPowerSeries.formalLog` in terms of `PowerSeries.log`. -/
theorem formalLog_def (u : MvPowerSeries σ A) :
    formalLog u = (PowerSeries.log A).subst (u - 1) :=
  (rfl)

/-- The multivariate formal binomial power `(1 + f) ^ a := Exp(a • Log(1 + f))` for `a : A` and
`f : MvPowerSeries σ A`. -/
def formalBinom (a : A) (f : MvPowerSeries σ A) : MvPowerSeries σ A :=
  formalExp (a • formalLog (1 + f))

/-- Explicit formula for `MvPowerSeries.formalBinom` in terms of `formalExp` and `formalLog`. -/
theorem formalBinom_def (a : A) (f : MvPowerSeries σ A) :
    formalBinom a f = formalExp (a • formalLog (1 + f)) :=
  (rfl)

end Definitions

/-! ### Mutual Inverses, Functional Equations, and Naturality -/

section ExpLogTheory

variable {σ τ A B : Type*} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]

/-- If `constantCoeff f = 0`, then `constantCoeff (formalExp f) = 1`. -/
@[simp]
theorem constantCoeff_formalExp {f : MvPowerSeries σ A} (hf : constantCoeff f = 0) :
    constantCoeff (formalExp f) = 1 := by
  rw [formalExp_def, PowerSeries.constantCoeff_subst_of_constantCoeff_zero hf,
    PowerSeries.constantCoeff_exp, map_one]

/-- If `constantCoeff f` is nilpotent, then `constantCoeff (formalExp f - 1)` is nilpotent. -/
theorem isNilpotent_constantCoeff_formalExp_sub_one {f : MvPowerSeries σ A}
    (hf : IsNilpotent (constantCoeff f)) :
    IsNilpotent (constantCoeff (formalExp f - 1)) := by
  have heq : formalExp f - 1 = (PowerSeries.exp A - 1).subst f := by
    rw [formalExp_def, PowerSeries.subst_sub hf, ← PowerSeries.coe_substAlgHom hf, map_one]
  rw [heq, PowerSeries.subst_def]
  exact IsNilpotent_subst (PowerSeries.HasSubst.const hf) PowerSeries.HasSubst.exp_sub_one

/-- If `constantCoeff f` is nilpotent, then `formalExp f` is a unit in `MvPowerSeries σ A`. -/
theorem isUnit_formalExp_of_isNilpotent {f : MvPowerSeries σ A}
    (hf : IsNilpotent (constantCoeff f)) :
    IsUnit (formalExp f) := by
  rw [isUnit_iff_constantCoeff]
  have h := (isNilpotent_constantCoeff_formalExp_sub_one hf).isUnit_add_one
  rwa [map_sub, map_one, sub_add_cancel] at h

/-- If `constantCoeff f = 0`, then `formalExp f` is a unit in `MvPowerSeries σ A`. -/
theorem isUnit_formalExp {f : MvPowerSeries σ A} (hf : constantCoeff f = 0) :
    IsUnit (formalExp f) :=
  isUnit_formalExp_of_isNilpotent (hf ▸ IsNilpotent.zero)

/-- Left-inverse law `Log(Exp(f)) = f` whenever `constantCoeff f` is nilpotent. -/
theorem formalLog_formalExp_of_isNilpotent {f : MvPowerSeries σ A}
    (hf : IsNilpotent (constantCoeff f)) :
    formalLog (formalExp f) = f := by
  have heq : formalExp f - 1 = (PowerSeries.exp A - 1).subst f := by
    rw [formalExp_def, PowerSeries.subst_sub hf, ← PowerSeries.coe_substAlgHom hf, map_one]
  rw [formalLog_def, heq, ← PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.exp_sub_one hf,
    PowerSeries.subst_log_exp_sub_one, PowerSeries.subst_X hf]

/-- Left-inverse law `Log(Exp(f)) = f` for constant-free series `constantCoeff f = 0`. -/
@[simp]
theorem formalLog_formalExp {f : MvPowerSeries σ A} (hf : constantCoeff f = 0) :
    formalLog (formalExp f) = f :=
  formalLog_formalExp_of_isNilpotent (hf ▸ IsNilpotent.zero)

/-- If `constantCoeff (u - 1)` is nilpotent, then `constantCoeff (formalLog u)` is nilpotent. -/
theorem isNilpotent_constantCoeff_formalLog {u : MvPowerSeries σ A}
    (hu : IsNilpotent (constantCoeff (u - 1))) :
    IsNilpotent (constantCoeff (formalLog u)) := by
  rw [formalLog_def, PowerSeries.subst_def]
  exact IsNilpotent_subst (PowerSeries.HasSubst.const hu) PowerSeries.HasSubst.log

/-- If `constantCoeff u = 1`, then `constantCoeff (formalLog u) = 0`. -/
@[simp]
theorem constantCoeff_formalLog {u : MvPowerSeries σ A} (hu : constantCoeff u = 1) :
    constantCoeff (formalLog u) = 0 := by
  have hu0 : constantCoeff (u - 1) = 0 := by rw [map_sub, map_one, hu, sub_self]
  rw [formalLog_def, PowerSeries.constantCoeff_subst_eq_zero hu0 _ PowerSeries.constantCoeff_log]

/-- Right-inverse law `Exp(Log(u)) = u` whenever `constantCoeff (u - 1)` is nilpotent. -/
theorem formalExp_formalLog_of_isNilpotent {u : MvPowerSeries σ A}
    (hu : IsNilpotent (constantCoeff (u - 1))) :
    formalExp (formalLog u) = u := by
  rw [formalExp_def, formalLog_def,
    ← PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.log hu,
    PowerSeries.subst_exp_log, PowerSeries.subst_add hu, PowerSeries.subst_X hu,
    ← PowerSeries.coe_substAlgHom hu, map_one, add_sub_cancel]

/-- Right-inverse law `Exp(Log(u)) = u` when `constantCoeff u = 1`. -/
@[simp]
theorem formalExp_formalLog {u : MvPowerSeries σ A} (hu : constantCoeff u = 1) :
    formalExp (formalLog u) = u := by
  refine formalExp_formalLog_of_isNilpotent ?_
  rw [map_sub, map_one, hu, sub_self]
  exact IsNilpotent.zero

/-- `formalExp` is injective on multivariate power series with nilpotent constant coefficient. -/
theorem formalExp_inj_of_isNilpotent {f g : MvPowerSeries σ A}
    (hf : IsNilpotent (constantCoeff f)) (hg : IsNilpotent (constantCoeff g)) :
    formalExp f = formalExp g ↔ f = g :=
  ⟨fun h ↦ by rw [← formalLog_formalExp_of_isNilpotent hf, h,
      formalLog_formalExp_of_isNilpotent hg],
    congrArg formalExp⟩

/-- `formalLog` is injective on multivariate power series `u` with `constantCoeff (u - 1)`
nilpotent. -/
theorem formalLog_inj_of_isNilpotent {u v : MvPowerSeries σ A}
    (hu : IsNilpotent (constantCoeff (u - 1))) (hv : IsNilpotent (constantCoeff (v - 1))) :
    formalLog u = formalLog v ↔ u = v :=
  ⟨fun h ↦ by rw [← formalExp_formalLog_of_isNilpotent hu, h,
      formalExp_formalLog_of_isNilpotent hv],
    congrArg formalLog⟩

/-- Ring homomorphisms between commutative `ℚ`-algebras commute with `formalExp` on series with
nilpotent constant coefficient. -/
theorem map_formalExp {f : MvPowerSeries σ A} (hf : IsNilpotent (constantCoeff f))
    (φ : A →+* B) :
    map φ (formalExp f) = formalExp (map φ f) := by
  rw [formalExp_def, formalExp_def, PowerSeries.map_subst hf, PowerSeries.map_exp]

/-- Ring homomorphisms between commutative `ℚ`-algebras commute with `formalLog` when
`constantCoeff (u - 1)` is nilpotent. -/
theorem map_formalLog {u : MvPowerSeries σ A} (hu : IsNilpotent (constantCoeff (u - 1)))
    (φ : A →+* B) :
    map φ (formalLog u) = formalLog (map φ u) := by
  rw [formalLog_def, formalLog_def, PowerSeries.map_subst hu, PowerSeries.map_log, map_sub, map_one]

/-- Formal substitution commutes with `formalExp` for series with nilpotent constant coefficient. -/
theorem subst_formalExp {b : σ → MvPowerSeries τ A} (hb : HasSubst b)
    {f : MvPowerSeries σ A} (hf : IsNilpotent (constantCoeff f)) :
    subst b (formalExp f) = formalExp (subst b f) := by
  rw [formalExp_def, formalExp_def, subst_powerSeriesSubst hb hf]

/-- Formal substitution commutes with `formalLog` when `constantCoeff (u - 1)` is nilpotent. -/
theorem subst_formalLog {b : σ → MvPowerSeries τ A} (hb : HasSubst b)
    {u : MvPowerSeries σ A} (hu : IsNilpotent (constantCoeff (u - 1))) :
    subst b (formalLog u) = formalLog (subst b u) := by
  have h1 : subst b (u - 1) = subst b u - 1 := by
    rw [subst_sub hb, ← coe_substAlgHom hb, map_one]
  rw [formalLog_def, formalLog_def, subst_powerSeriesSubst hb hu, h1]

/-- The formal exponential of `0` is `1`. -/
@[simp]
theorem formalExp_zero : formalExp (0 : MvPowerSeries σ A) = 1 := by
  simp [formalExp_def, PowerSeries.subst_zero_eq_C_constantCoeff]

/-- The formal logarithm of `1` is `0`. -/
@[simp]
theorem formalLog_one : formalLog (1 : MvPowerSeries σ A) = 0 := by
  rw [formalLog_def, sub_self,
    PowerSeries.subst_zero_of_constantCoeff_zero PowerSeries.constantCoeff_log]

private theorem coeff_formalExp_X [DecidableEq σ] (i : σ) (d : σ →₀ ℕ) :
    coeff d (formalExp (X i : MvPowerSeries σ A)) =
      if d = Finsupp.single i (d i) then algebraMap ℚ A (1 / (d i).factorial) else 0 := by
  rw [formalExp_def, PowerSeries.coeff_subst_single, PowerSeries.coeff_exp]

private theorem formalExp_X0_add_X1 :
    formalExp (X 0 + X 1 : MvPowerSeries (Fin 2) A) =
      formalExp (X 0) * formalExp (X 1) := by
  ext d
  have h01 : PowerSeries.HasSubst (X 0 + X 1 : MvPowerSeries (Fin 2) A) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by simp)
  rw [formalExp_def, PowerSeries.coeff_subst h01, coeff_mul,
    finsum_eq_single _ (d 0 + d 1)]
  · rw [coeff_X_add_X_pow, ite_eq_left rfl, smul_eq_mul, PowerSeries.coeff_exp]
    have hprod : (Finsupp.single (0 : Fin 2) (d 0), Finsupp.single (1 : Fin 2) (d 1)) ∈
        Finset.antidiagonal d := by
      rw [Finset.mem_antidiagonal]
      ext s
      fin_cases s <;> simp
    rw [Finset.sum_eq_single _ (fun p hp hpne ↦ ?_) (fun h ↦ absurd hprod h)]
    · rw [coeff_formalExp_X, coeff_formalExp_X]
      simp only [Finsupp.single_eq_same, ↓reduceIte]
      rw [← map_natCast (algebraMap ℚ A), ← map_mul, ← map_mul]
      refine RingHom.congr_arg _ ?_
      have hle : d 0 ≤ d 0 + d 1 := Nat.le_add_right _ _
      have hdvd : (d 0).factorial * (d 1).factorial ∣ (d 0 + d 1).factorial := by
        simpa only [Nat.add_sub_cancel_left] using Nat.factorial_mul_factorial_dvd_factorial hle
      rw [Nat.choose_eq_factorial_div_factorial hle, Nat.add_sub_cancel_left,
        Nat.cast_div hdvd (Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.factorial_ne_zero _)
          (Nat.factorial_ne_zero _)))]
      have hf0 : ((d 0).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hf1 : ((d 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hf01 : ((d 0 + d 1).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      push_cast
      field_simp
    · rw [Finset.mem_antidiagonal] at hp
      rw [coeff_formalExp_X, coeff_formalExp_X]
      split_ifs with h1 h2
      · exfalso
        apply hpne
        have hp1 : p.1 0 = d 0 := by
          have := DFunLike.congr_fun hp 0
          rw [add_apply, h2, Finsupp.single_eq_of_ne (by decide), add_zero] at this
          exact this
        have hp2 : p.2 1 = d 1 := by
          have := DFunLike.congr_fun hp 1
          rw [add_apply, h1, Finsupp.single_eq_of_ne (by decide), zero_add] at this
          exact this
        exact Prod.ext (by rw [h1, hp1]) (by rw [h2, hp2])
      · exact mul_zero _
      · exact zero_mul _
      · exact zero_mul _
  · intro n hn
    rw [coeff_X_add_X_pow, ite_eq_right hn.symm, smul_zero]

/-- Addition-to-multiplication law `Exp(f + g) = Exp(f) * Exp(g)` for multivariate power series
with nilpotent constant coefficients. -/
theorem formalExp_add_of_isNilpotent {f g : MvPowerSeries σ A}
    (hf : IsNilpotent (constantCoeff f)) (hg : IsNilpotent (constantCoeff g)) :
    formalExp (f + g) = formalExp f * formalExp g := by
  have hfg : HasSubst ![f, g] := hasSubst_finTwo hf hg
  have h := congrArg (subst ![f, g]) (formalExp_X0_add_X1 (A := A))
  rw [subst_mul hfg,
    subst_formalExp hfg (PowerSeries.HasSubst.of_constantCoeff_zero (by simp)),
    subst_formalExp hfg (PowerSeries.HasSubst.X 0),
    subst_formalExp hfg (PowerSeries.HasSubst.X 1),
    subst_add hfg, subst_X hfg, subst_X hfg] at h
  exact h

/-- Addition-to-multiplication law `Exp(f + g) = Exp(f) * Exp(g)` for constant-free multivariate
power series (`constantCoeff f = 0` and `constantCoeff g = 0`). -/
theorem formalExp_add {f g : MvPowerSeries σ A}
    (hf : constantCoeff f = 0) (hg : constantCoeff g = 0) :
    formalExp (f + g) = formalExp f * formalExp g :=
  formalExp_add_of_isNilpotent (hf ▸ IsNilpotent.zero) (hg ▸ IsNilpotent.zero)

/-- `Exp(-f) * Exp(f) = 1` whenever `constantCoeff f` is nilpotent. -/
theorem formalExp_neg_mul_self_of_isNilpotent {f : MvPowerSeries σ A}
    (hf : IsNilpotent (constantCoeff f)) :
    formalExp (-f) * formalExp f = 1 := by
  have hnf : IsNilpotent (constantCoeff (-f)) := by
    rw [map_neg]
    exact hf.neg
  rw [← formalExp_add_of_isNilpotent hnf hf, neg_add_cancel, formalExp_zero]

/-- `Exp(f) * Exp(-f) = 1` whenever `constantCoeff f` is nilpotent. -/
theorem formalExp_mul_neg_self_of_isNilpotent {f : MvPowerSeries σ A}
    (hf : IsNilpotent (constantCoeff f)) :
    formalExp f * formalExp (-f) = 1 := by
  rw [mul_comm, formalExp_neg_mul_self_of_isNilpotent hf]

/-- `Exp(-f) * Exp(f) = 1` for constant-free series (`constantCoeff f = 0`). -/
theorem formalExp_neg_mul_self {f : MvPowerSeries σ A} (hf : constantCoeff f = 0) :
    formalExp (-f) * formalExp f = 1 :=
  formalExp_neg_mul_self_of_isNilpotent (hf ▸ IsNilpotent.zero)

/-- `Exp(f) * Exp(-f) = 1` for constant-free series (`constantCoeff f = 0`). -/
theorem formalExp_mul_neg_self {f : MvPowerSeries σ A} (hf : constantCoeff f = 0) :
    formalExp f * formalExp (-f) = 1 :=
  formalExp_mul_neg_self_of_isNilpotent (hf ▸ IsNilpotent.zero)

/-- Natural-multiple power law `Exp(n • f) = Exp(f) ^ n` when `constantCoeff f` is nilpotent. -/
theorem formalExp_nsmul_of_isNilpotent (n : ℕ) {f : MvPowerSeries σ A}
    (hf : IsNilpotent (constantCoeff f)) :
    formalExp (n • f) = formalExp f ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : IsNilpotent (constantCoeff (n • f)) := by
      rw [map_nsmul, nsmul_eq_mul]
      exact (Commute.all _ _).isNilpotent_mul_left hf
    rw [succ_nsmul, formalExp_add_of_isNilpotent hn hf, ih, pow_succ]

/-- Multiplication-to-addition law `Log(u * v) = Log(u) + Log(v)` when `constantCoeff (u - 1)` and
`constantCoeff (v - 1)` are nilpotent. -/
theorem formalLog_mul_of_isNilpotent {u v : MvPowerSeries σ A}
    (hu : IsNilpotent (constantCoeff (u - 1))) (hv : IsNilpotent (constantCoeff (v - 1))) :
    formalLog (u * v) = formalLog u + formalLog v := by
  have hlu := isNilpotent_constantCoeff_formalLog hu
  have hlv := isNilpotent_constantCoeff_formalLog hv
  rw [← formalLog_formalExp_of_isNilpotent (PowerSeries.HasSubst.add hlu hlv),
    formalExp_add_of_isNilpotent hlu hlv,
    formalExp_formalLog_of_isNilpotent hu, formalExp_formalLog_of_isNilpotent hv]

/-- Multiplication-to-addition law `Log(u * v) = Log(u) + Log(v)` when `constantCoeff u = 1` and
`constantCoeff v = 1`. -/
theorem formalLog_mul {u v : MvPowerSeries σ A}
    (hu : constantCoeff u = 1) (hv : constantCoeff v = 1) :
    formalLog (u * v) = formalLog u + formalLog v := by
  refine formalLog_mul_of_isNilpotent ?_ ?_
  · rw [map_sub, map_one, hu, sub_self]; exact IsNilpotent.zero
  · rw [map_sub, map_one, hv, sub_self]; exact IsNilpotent.zero

/-! ### Canonical Group Isomorphism Between Constant-Free Series and Principal Units -/

variable (σ A) in
/-- **Multivariate exponential-logarithm group isomorphism**: `formalExp` and `formalLog` assemble
into mutually inverse group isomorphisms between the additive group
`RingHom.ker (constantCoeff : MvPowerSeries σ A →+* A)` (viewed multiplicatively) and the
multiplicative subgroup `principalUnitSubgroup σ A` of principal units. -/
def formalExpMulEquiv :
    Multiplicative (RingHom.ker (constantCoeff (σ := σ) (R := A))) ≃*
      principalUnitSubgroup σ A where
  toFun f :=
    ⟨⟨formalExp (f.toAdd : MvPowerSeries σ A),
      formalExp (-(f.toAdd : MvPowerSeries σ A)),
      formalExp_mul_neg_self f.toAdd.property,
      formalExp_neg_mul_self f.toAdd.property⟩,
      constantCoeff_formalExp f.toAdd.property⟩
  invFun u :=
    .ofAdd ⟨formalLog ((u : (MvPowerSeries σ A)ˣ) : MvPowerSeries σ A),
      constantCoeff_formalLog u.property⟩
  left_inv f := Subtype.ext (formalLog_formalExp f.toAdd.property)
  right_inv u := Subtype.ext (Units.ext (formalExp_formalLog u.property))
  map_mul' f g := Subtype.ext (Units.ext (formalExp_add f.toAdd.property g.toAdd.property))

/-- Underlying power series of `formalExpMulEquiv σ A f` is `formalExp f.toAdd`. -/
@[simp, grind =]
theorem formalExpMulEquiv_apply
    (f : Multiplicative (RingHom.ker (constantCoeff (σ := σ) (R := A)))) :
    ((formalExpMulEquiv σ A f : (MvPowerSeries σ A)ˣ) : MvPowerSeries σ A) =
      formalExp (f.toAdd : MvPowerSeries σ A) :=
  (rfl)

/-- Underlying power series of `(formalExpMulEquiv σ A).symm u` is `formalLog u`. -/
@[simp, grind =]
theorem formalExpMulEquiv_symm_apply (u : principalUnitSubgroup σ A) :
    (((formalExpMulEquiv σ A).symm u).toAdd : MvPowerSeries σ A) =
      formalLog ((u : (MvPowerSeries σ A)ˣ) : MvPowerSeries σ A) :=
  (rfl)

/-! ### Partial Differential Equations for `formalExp` and `formalLog` -/

/-- Coordinate partial derivative of `formalExp f` when `constantCoeff f` is nilpotent:
`∂ᵢ(Exp(f)) = Exp(f) * ∂ᵢ f`. -/
theorem pderiv_formalExp_of_isNilpotent {f : MvPowerSeries σ A}
    (hf : IsNilpotent (constantCoeff f)) (i : σ) :
    pderiv i (formalExp f) = formalExp f * pderiv i f := by
  rw [formalExp_def, PowerSeries.pderiv_subst hf, PowerSeries.derivative_exp]

/-- Coordinate partial derivative of `formalExp f` when `constantCoeff f = 0`:
`∂ᵢ(Exp(f)) = Exp(f) * ∂ᵢ f`. -/
theorem pderiv_formalExp {f : MvPowerSeries σ A} (hf : constantCoeff f = 0) (i : σ) :
    pderiv i (formalExp f) = formalExp f * pderiv i f :=
  pderiv_formalExp_of_isNilpotent (hf ▸ IsNilpotent.zero) i

/-- Coordinate logarithmic derivative identity `u * ∂ᵢ(Log(u)) = ∂ᵢ u` whenever
`constantCoeff (u - 1)` is nilpotent. -/
theorem mul_pderiv_formalLog_of_isNilpotent {u : MvPowerSeries σ A}
    (hu : IsNilpotent (constantCoeff (u - 1))) (i : σ) :
    u * pderiv i (formalLog u) = pderiv i u := by
  rw [formalLog_def, PowerSeries.pderiv_subst hu]
  have hlog := congrArg (PowerSeries.substAlgHom hu)
    (PowerSeries.derivative_log_mul_one_add_X (A := A))
  simp only [map_mul, map_one, PowerSeries.coe_substAlgHom] at hlog
  have hadd : (1 + PowerSeries.X : PowerSeries A).subst (u - 1) = u := by
    rw [PowerSeries.subst_add hu, PowerSeries.subst_X hu,
      ← PowerSeries.coe_substAlgHom hu, map_one, add_sub_cancel]
  rw [hadd] at hlog
  have hdu : pderiv i (u - 1) = pderiv i u := by
    rw [map_sub, Derivation.map_one_eq_zero, sub_zero]
  rw [hdu]
  calc
    u * (PowerSeries.subst (u - 1) (PowerSeries.derivative (PowerSeries.log A)) * pderiv i u) =
        (PowerSeries.subst (u - 1) (PowerSeries.derivative (PowerSeries.log A)) * u) *
          pderiv i u := by ring
    _ = pderiv i u := by rw [hlog, one_mul]

/-- Coordinate logarithmic derivative identity `u * ∂ᵢ(Log(u)) = ∂ᵢ u` when
`constantCoeff u = 1`. -/
theorem mul_pderiv_formalLog {u : MvPowerSeries σ A} (hu : constantCoeff u = 1) (i : σ) :
    u * pderiv i (formalLog u) = pderiv i u := by
  refine mul_pderiv_formalLog_of_isNilpotent ?_ i
  rw [map_sub, map_one, hu, sub_self]
  exact IsNilpotent.zero

/-! ### Formal Binomial Series Laws -/

private theorem constantCoeff_one_add_of_eq_zero {R : Type*} [Semiring R]
    {f : MvPowerSeries σ R} (hf : constantCoeff f = 0) :
    constantCoeff (1 + f) = 1 := by
  rw [map_add, map_one, hf, add_zero]

private theorem constantCoeff_smul_formalLog_one_add (a : A) {f : MvPowerSeries σ A}
    (hf : constantCoeff f = 0) :
    constantCoeff (a • formalLog (1 + f)) = 0 := by
  rw [constantCoeff_smul, constantCoeff_formalLog (constantCoeff_one_add_of_eq_zero hf), smul_zero]

/-- For any `a : A` and any constant-free `f`, `constantCoeff (formalBinom a f) = 1`. -/
@[simp]
theorem constantCoeff_formalBinom (a : A) {f : MvPowerSeries σ A} (hf : constantCoeff f = 0) :
    constantCoeff (formalBinom a f) = 1 := by
  rw [formalBinom_def, constantCoeff_formalExp (constantCoeff_smul_formalLog_one_add a hf)]

/-- For any `a : A` and any constant-free `f`, `formalBinom a f` is a unit in
`MvPowerSeries σ A`. -/
theorem isUnit_formalBinom (a : A) {f : MvPowerSeries σ A} (hf : constantCoeff f = 0) :
    IsUnit (formalBinom a f) :=
  isUnit_formalExp (constantCoeff_smul_formalLog_one_add a hf)

/-- Taking `formalLog` of `formalBinom a f` recovers `a • formalLog (1 + f)` when
`constantCoeff f = 0`. -/
@[simp]
theorem formalLog_formalBinom (a : A) {f : MvPowerSeries σ A} (hf : constantCoeff f = 0) :
    formalLog (formalBinom a f) = a • formalLog (1 + f) := by
  rw [formalBinom_def, formalLog_formalExp (constantCoeff_smul_formalLog_one_add a hf)]

/-- `Binom(0, f) = 1` for every `f : MvPowerSeries σ A`. -/
@[simp]
theorem formalBinom_zero (f : MvPowerSeries σ A) :
    formalBinom (0 : A) f = 1 := by
  rw [formalBinom_def, zero_smul, formalExp_zero]

/-- `Binom(a, 0) = 1` for every scalar `a : A`. -/
@[simp]
theorem formalBinom_zero_right (a : A) :
    formalBinom a (0 : MvPowerSeries σ A) = 1 := by
  rw [formalBinom_def, add_zero, formalLog_one, smul_zero, formalExp_zero]

/-- `Binom(1, f) = 1 + f` whenever `constantCoeff f = 0`. -/
@[simp]
theorem formalBinom_one {f : MvPowerSeries σ A} (hf : constantCoeff f = 0) :
    formalBinom (1 : A) f = 1 + f := by
  rw [formalBinom_def, one_smul, formalExp_formalLog (constantCoeff_one_add_of_eq_zero hf)]

/-- Exponent addition law `Binom(a + b, f) = Binom(a, f) * Binom(b, f)` when
`constantCoeff f = 0`. -/
theorem formalBinom_add (a b : A) {f : MvPowerSeries σ A} (hf : constantCoeff f = 0) :
    formalBinom (a + b) f = formalBinom a f * formalBinom b f := by
  rw [formalBinom_def, add_smul,
    formalExp_add (constantCoeff_smul_formalLog_one_add a hf)
      (constantCoeff_smul_formalLog_one_add b hf),
    ← formalBinom_def, ← formalBinom_def]

/-- `Binom(-a, f) * Binom(a, f) = 1` whenever `constantCoeff f = 0`. -/
theorem formalBinom_neg_mul_self (a : A) {f : MvPowerSeries σ A} (hf : constantCoeff f = 0) :
    formalBinom (-a) f * formalBinom a f = 1 := by
  rw [← formalBinom_add (-a) a hf, neg_add_cancel, formalBinom_zero]

/-- Exponent multiplication (iterated power) law
`Binom(a * b, f) = Binom(b, Binom(a, f) - 1)` when `constantCoeff f = 0`. -/
theorem formalBinom_mul (a b : A) {f : MvPowerSeries σ A} (hf : constantCoeff f = 0) :
    formalBinom (a * b) f = formalBinom b (formalBinom a f - 1) := by
  rw [formalBinom_def b, add_sub_cancel, formalLog_formalBinom a hf, smul_smul, mul_comm b a,
    ← formalBinom_def]

/-- On natural-number exponents `n : ℕ`, `Binom(n, f) = (1 + f) ^ n` when `constantCoeff f = 0`. -/
@[simp]
theorem formalBinom_natCast (n : ℕ) {f : MvPowerSeries σ A} (hf : constantCoeff f = 0) :
    formalBinom (n : A) f = (1 + f) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, formalBinom_add (n : A) 1 hf, ih, formalBinom_one hf, pow_succ]

/-- Coordinate partial differential equation
`(1 + f) * ∂ᵢ(Binom(a, f)) = a • (Binom(a, f) * ∂ᵢ f)` for `constantCoeff f = 0`. -/
theorem one_add_mul_pderiv_formalBinom (a : A) {f : MvPowerSeries σ A}
    (hf : constantCoeff f = 0) (i : σ) :
    (1 + f) * pderiv i (formalBinom a f) = a • (formalBinom a f * pderiv i f) := by
  rw [formalBinom_def, pderiv_formalExp (constantCoeff_smul_formalLog_one_add a hf) i,
    ← formalBinom_def, Derivation.map_smul, mul_smul_comm, mul_smul_comm, mul_left_comm (1 + f),
    mul_pderiv_formalLog (constantCoeff_one_add_of_eq_zero hf) i, map_add,
    Derivation.map_one_eq_zero, zero_add]

end ExpLogTheory

/-! ### Non-Vacuity and Transcendence Witnesses -/

section Witnesses

/-- Over `ℚ`, `1 + X 0` defines a non-identity element of `principalUnitSubgroup (Fin 2) ℚ`,
while the scalar unit `C 2` does not belong to `principalUnitSubgroup (Fin 2) ℚ`. -/
theorem exists_mem_and_notMem_principalUnitSubgroup :
    (∃ u : (MvPowerSeries (Fin 2) ℚ)ˣ, u ∈ principalUnitSubgroup (Fin 2) ℚ ∧ u ≠ 1) ∧
      ∃ v : (MvPowerSeries (Fin 2) ℚ)ˣ, v ∉ principalUnitSubgroup (Fin 2) ℚ := by
  constructor
  · have hu : IsUnit (1 + X 0 : MvPowerSeries (Fin 2) ℚ) := by
      rw [isUnit_iff_constantCoeff]
      simp
    refine ⟨hu.unit, ?_, ?_⟩
    · simp [mem_principalUnitSubgroup_iff]
    · intro h1
      have hval : (1 + X 0 : MvPowerSeries (Fin 2) ℚ) = 1 := by
        simpa using congrArg Units.val h1
      have hc := congrArg (coeff (Finsupp.single (0 : Fin 2) 1)) hval
      simp [coeff_X] at hc
  · have hv : IsUnit (C 2 : MvPowerSeries (Fin 2) ℚ) := by
      rw [isUnit_iff_constantCoeff]
      simp
    refine ⟨hv.unit, ?_⟩
    simp [mem_principalUnitSubgroup_iff]

/-- The formal binomial half-power `formalBinom (1 / 2) (X 0 + X 1)` in
`MvPowerSeries (Fin 2) ℚ` squares to `1 + X 0 + X 1`. -/
theorem formalBinom_half_X_add_X_sq :
    formalBinom (1 / 2 : ℚ) (X 0 + X 1 : MvPowerSeries (Fin 2) ℚ) ^ 2 = 1 + (X 0 + X 1) := by
  have hf : constantCoeff (X 0 + X 1 : MvPowerSeries (Fin 2) ℚ) = 0 := by simp
  rw [sq, ← formalBinom_add (1 / 2 : ℚ) (1 / 2 : ℚ) hf, add_halves, formalBinom_one hf]

/-- The formal square root `formalBinom (1 / 2) (X 0 + X 1)` in `MvPowerSeries (Fin 2) ℚ` is a
genuine transcendental formal power series: it does not lie in the image of the polynomial ring
`MvPolynomial (Fin 2) ℚ`. -/
theorem formalBinom_half_X_add_X_notMem_range_coe :
    formalBinom (1 / 2 : ℚ) (X 0 + X 1 : MvPowerSeries (Fin 2) ℚ) ∉
      Set.range (MvPolynomial.coeToMvPowerSeries.ringHom (σ := Fin 2) (R := ℚ)) := by
  rintro ⟨P, hP⟩
  have hsq : (P : MvPowerSeries (Fin 2) ℚ) ^ 2 = 1 + (X 0 + X 1) := by
    rw [← formalBinom_half_X_add_X_sq, ← hP]
    rfl
  have hpoly : P ^ 2 = 1 + (MvPolynomial.X 0 + MvPolynomial.X 1) := by
    apply MvPolynomial.coe_injective (R := ℚ)
    simpa [MvPolynomial.coe_pow] using hsq
  let φ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] Polynomial ℚ :=
    MvPolynomial.aeval ![Polynomial.X, 0]
  have hφ : (φ P) ^ 2 = 1 + Polynomial.X := by
    simpa [φ, map_pow] using congrArg φ hpoly
  have hdeg := congrArg Polynomial.degree hφ
  have h1X : (1 + Polynomial.X : Polynomial ℚ).degree = 1 := by
    rw [add_comm, ← Polynomial.C_1, Polynomial.degree_X_add_C]
  rw [Polynomial.degree_pow, h1X] at hdeg
  cases h : (φ P).degree with
  | bot =>
    rw [h] at hdeg
    simp at hdeg
  | coe d =>
    rw [h, two_nsmul, ← WithBot.coe_add] at hdeg
    have hnat : d + d = 1 := WithBot.coe_inj.mp hdeg
    omega

end Witnesses

end MvPowerSeries

end

end
