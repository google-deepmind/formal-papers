module

public import PaperLib.RingTheory.PolynomialLaw.Algebra
public import PaperLib.RingTheory.PolynomialLaw.Decomposition
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.Algebra.MvPolynomial.Monomial

/-!
# Polynomial Laws on Finite Free Modules and Faithfulness of the Ground Map

When an `R`-module `M` admits a finite `R`-basis `b : Module.Basis ι R M`, scalar extension equips
`S ⊗[R] M` with `S`-linear coordinate forms `b.coordBaseChange S i : S ⊗[R] M →ₗ[S] S` decomposing
every tensor `x : S ⊗[R] M` uniquely as `∑ i, b.coordBaseChange S i x ⊗ₜ[R] b i`. Finitely supported
multi-index coefficient tables `c : (ι →₀ ℕ) →₀ N` then synthesize polynomial laws
`PolynomialLaw.ofCoeff b c : M →ₚₗ[R] N` inverse to `TauCeti`'s generic coefficient map
`PolynomialLaw.coeff R N b`.

Building on this synthesis map, we establish Roby's module and algebra isomorphisms on finite free
modules (`PolynomialLaw.coeffEquiv`, `PolynomialLaw.mvPolynomialTensorEquiv`,
`PolynomialLaw.mvPolynomialAlgEquiv`, and `PolynomialLaw.homogeneousMvPolynomialEquiv`) and prove
the ground-map faithfulness dichotomy: `PolynomialLaw.lground` is injective on `M →ₚₗ[R] R` over
every infinite integral domain `R`, whereas over every finite field `K` the `|K|`-th power law and
the identity law share the same ground map while remaining distinct polynomial laws.

## Main declarations

* `Module.Basis.coordBaseChange`: scalar-extended `S`-linear coordinate functional
  `S ⊗[R] M →ₗ[S] S` associated to `b : Module.Basis ι R M` and `i : ι`.
* `Module.Basis.sum_coordBaseChange_tmul_eq`: canonical decomposition
  `∑ i, b.coordBaseChange S i x ⊗ₜ[R] b i = x` for `[Fintype ι]`.
* `PolynomialLaw.ofCoeff`: synthesis of a polynomial law `M →ₚₗ[R] N` from a finitely supported
  multi-index coefficient table `(ι →₀ ℕ) →₀ N` relative to a finite basis `b`.
* `PolynomialLaw.coeffEquiv`, `PolynomialLaw.mvPolynomialTensorEquiv`: Roby's `R`-linear
  isomorphisms `(M →ₚₗ[R] N) ≃ₗ[R] ((ι →₀ ℕ) →₀ N)` and
  `(M →ₚₗ[R] N) ≃ₗ[R] MvPolynomial ι R ⊗[R] N`.
* `PolynomialLaw.mvPolynomialAlgEquiv`, `PolynomialLaw.homogeneousMvPolynomialEquiv`: Roby's
  `R`-algebra isomorphism `(M →ₚₗ[R] R) ≃ₐ[R] MvPolynomial ι R` and its degree-`d` homogeneous
  restriction `homogeneousSubmodule R M R d ≃ₗ[R] MvPolynomial.homogeneousSubmodule ι R d`.
* `PolynomialLaw.lground_injective_of_infinite`, `PolynomialLaw.ext_ground_of_infinite`:
  faithfulness of `PolynomialLaw.ground` on finite free modules over infinite integral domains.
* `PolynomialLaw.ground_power_card_eq_ground_id`, `PolynomialLaw.power_card_ne_id`,
  `PolynomialLaw.not_injective_lground_of_finiteField`: failure of ground-map injectivity over
  finite fields.

## References

* Francesca Balestrieri, *Degrees of closed points on hypersurfaces*, arXiv:2304.04562 (2023)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open TensorProduct

/-! ### Scalar-extended coordinate forms of a basis -/

namespace Module.Basis

section CoordBaseChange

variable {ι R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- Scalar-extended coordinate functional `S ⊗[R] M →ₗ[S] S` of an `R`-basis `b` of `M` at index
`i : ι`, sending a pure tensor `s ⊗ₜ[R] m` to `b.repr m i • s`. -/
def coordBaseChange (b : Module.Basis ι R M) (S : Type*) [CommSemiring S] [Algebra R S]
    (i : ι) : S ⊗[R] M →ₗ[S] S :=
  (Algebra.linearMap R S ∘ₗ b.coord i).liftBaseChange S

theorem coordBaseChange_def (b : Module.Basis ι R M) (S : Type*) [CommSemiring S] [Algebra R S]
    (i : ι) :
    b.coordBaseChange S i = (Algebra.linearMap R S ∘ₗ b.coord i).liftBaseChange S :=
  (rfl)

@[simp, grind =]
theorem coordBaseChange_tmul (b : Module.Basis ι R M) (S : Type*) [CommSemiring S] [Algebra R S]
    (i : ι) (s : S) (m : M) :
    b.coordBaseChange S i (s ⊗ₜ[R] m) = b.repr m i • s := by
  simp [coordBaseChange_def, Algebra.smul_def, mul_comm]

/-- Naturality of `Module.Basis.coordBaseChange` along any `R`-algebra homomorphism
`φ : S →ₐ[R] S'`. -/
@[simp, grind =]
theorem coordBaseChange_rTensor (b : Module.Basis ι R M) {S S' : Type*} [CommSemiring S]
    [Algebra R S] [CommSemiring S'] [Algebra R S'] (φ : S →ₐ[R] S') (i : ι) (x : S ⊗[R] M) :
    b.coordBaseChange S' i (φ.toLinearMap.rTensor M x) = φ (b.coordBaseChange S i x) := by
  induction x using TensorProduct.inductionOn with
  | tmul s m => simp [map_smul]
  | add x y hx hy => simp [hx, hy]

section Fintype

variable [Fintype ι]

/-- Extracting the `i`-th scalar-extended coordinate of `∑ j, s j ⊗ₜ[R] b j` recovers `s i`. -/
theorem coordBaseChange_sum_tmul (b : Module.Basis ι R M) (S : Type*) [CommSemiring S]
    [Algebra R S] (s : ι → S) (i : ι) :
    b.coordBaseChange S i (∑ j : ι, s j ⊗ₜ[R] b j) = s i := by
  classical
  rw [map_sum]
  simp [Module.Basis.repr_self, Finsupp.single_apply]

/-- Evaluating `b.coordBaseChange (MvPolynomial ι R) i` on the generic linear combination
`∑ j, X j ⊗ₜ[R] b j` yields the indeterminate `MvPolynomial.X i`. -/
theorem coordBaseChange_sum_X_tmul (b : Module.Basis ι R M) (i : ι) :
    b.coordBaseChange (MvPolynomial ι R) i (∑ j : ι, MvPolynomial.X j ⊗ₜ[R] b j) =
      MvPolynomial.X i :=
  b.coordBaseChange_sum_tmul (MvPolynomial ι R) MvPolynomial.X i

/-- Every element `x : S ⊗[R] M` over a module `M` with a finite basis `b` decomposes as
`∑ i, b.coordBaseChange S i x ⊗ₜ[R] b i`. -/
theorem sum_coordBaseChange_tmul_eq (b : Module.Basis ι R M) {S : Type*} [CommSemiring S]
    [Algebra R S] (x : S ⊗[R] M) :
    ∑ i : ι, b.coordBaseChange S i x ⊗ₜ[R] b i = x := by
  induction x using TensorProduct.inductionOn with
  | tmul s m =>
    simp only [coordBaseChange_tmul, TensorProduct.smul_tmul, ← tmul_sum, b.sum_repr]
  | add x y hx hy =>
    simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib, hx, hy]

/-- Uniqueness of the scalar-extended basis decomposition: `x = ∑ i, s i ⊗ₜ[R] b i` if and only if
`b.coordBaseChange S i x = s i` for every `i : ι`. -/
theorem eq_sum_tmul_iff_coordBaseChange (b : Module.Basis ι R M) {S : Type*} [CommSemiring S]
    [Algebra R S] {x : S ⊗[R] M} {s : ι → S} :
    x = ∑ i : ι, s i ⊗ₜ[R] b i ↔ ∀ i : ι, b.coordBaseChange S i x = s i :=
  ⟨fun hx i ↦ hx ▸ b.coordBaseChange_sum_tmul S s i, fun hs ↦ by
    conv_lhs => rw [← b.sum_coordBaseChange_tmul_eq x]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hs i]⟩

end Fintype

end CoordBaseChange

end Module.Basis

namespace PolynomialLaw

universe u

/-! ### Synthesis of polynomial laws from multi-index coefficient tables -/

section OfCoeff

variable {R : Type u} [CommSemiring R]
  {M : Type*} [AddCommMonoid M] [Module R M]
  {N : Type*} [AddCommMonoid N] [Module R N]
  {ι : Type*} [Fintype ι]

/-- The polynomial law `M →ₚₗ[R] N` synthesized from a finitely supported multi-index coefficient
table `c : (ι →₀ ℕ) →₀ N` relative to a finite `R`-basis `b` of `M`. -/
def ofCoeff (b : Module.Basis ι R M) (c : (ι →₀ ℕ) →₀ N) : M →ₚₗ[R] N where
  toFun' S _ _ x := c.sum fun k n ↦ (∏ i : ι, b.coordBaseChange S i x ^ k i) ⊗ₜ[R] n
  isCompat' φ := by
    ext x
    simp only [Function.comp_apply, map_finsuppSum, LinearMap.rTensor_tmul,
      AlgHom.toLinearMap_apply, map_prod, map_pow, b.coordBaseChange_rTensor]

theorem ofCoeff_def (b : Module.Basis ι R M) (c : (ι →₀ ℕ) →₀ N)
    (S : Type u) [CommSemiring S] [Algebra R S] :
    (ofCoeff b c).toFun' S =
      fun x ↦ c.sum fun k n ↦ (∏ i : ι, b.coordBaseChange S i x ^ k i) ⊗ₜ[R] n :=
  (rfl)

/-- Component of `PolynomialLaw.ofCoeff b c` at a commutative `R`-algebra `S : Type u`. -/
@[grind =]
theorem ofCoeff_toFun' (b : Module.Basis ι R M) (c : (ι →₀ ℕ) →₀ N)
    (S : Type u) [CommSemiring S] [Algebra R S] (x : S ⊗[R] M) :
    (ofCoeff b c).toFun' S x =
      c.sum fun k n ↦ (∏ i : ι, b.coordBaseChange S i x ^ k i) ⊗ₜ[R] n :=
  (rfl)

/-- Component of `PolynomialLaw.ofCoeff b c` at a commutative `R`-algebra `S` in any universe. -/
@[simp, grind =]
theorem ofCoeff_toFun (b : Module.Basis ι R M) (c : (ι →₀ ℕ) →₀ N)
    (S : Type*) [CommSemiring S] [Algebra R S] (x : S ⊗[R] M) :
    (ofCoeff b c).toFun S x =
      c.sum fun k n ↦ (∏ i : ι, b.coordBaseChange S i x ^ k i) ⊗ₜ[R] n := by
  obtain ⟨m, ψ, p, rfl⟩ := exists_lift x
  rw [← isCompat_apply, ← toFun'_eq_toFun, ofCoeff_toFun', map_finsuppSum]
  refine Finsupp.sum_congr fun k _ ↦ ?_
  simp [b.coordBaseChange_rTensor]

/-- Ground map of `PolynomialLaw.ofCoeff b c`, evaluating the monomials in the coordinates
`b.repr m` against the coefficient table `c`. -/
@[simp, grind =]
theorem ground_ofCoeff (b : Module.Basis ι R M) (c : (ι →₀ ℕ) →₀ N) (m : M) :
    (ofCoeff b c).ground m = c.sum fun k n ↦ (∏ i : ι, b.repr m i ^ k i) • n := by
  rw [ground_apply, toFun'_eq_toFun, ofCoeff_toFun, map_finsuppSum]
  refine Finsupp.sum_congr fun k _ ↦ ?_
  simp

@[simp, grind =]
theorem ofCoeff_zero (b : Module.Basis ι R M) :
    ofCoeff b (0 : (ι →₀ ℕ) →₀ N) = 0 := by
  ext S _ _ x
  simp

@[simp, grind =]
theorem ofCoeff_add (b : Module.Basis ι R M) (c₁ c₂ : (ι →₀ ℕ) →₀ N) :
    ofCoeff b (c₁ + c₂) = ofCoeff b c₁ + ofCoeff b c₂ := by
  ext S _ _ x
  simp [Finsupp.sum_add_index' (fun _ ↦ tmul_zero _ _) (fun _ _ _ ↦ tmul_add _ _ _)]

@[simp, grind =]
theorem ofCoeff_smul (b : Module.Basis ι R M) (r : R) (c : (ι →₀ ℕ) →₀ N) :
    ofCoeff b (r • c) = r • ofCoeff b c := by
  ext S _ _ x
  rw [toFun'_eq_toFun, toFun'_eq_toFun, toFun_smul, Pi.smul_apply, ofCoeff_toFun, ofCoeff_toFun,
    Finsupp.sum_smul_index' (fun _ ↦ tmul_zero _ _), Finsupp.smul_sum]
  exact Finsupp.sum_congr fun k _ ↦ TensorProduct.tmul_smul r _ _

/-- Extracting generic coefficients of `ofCoeff b c` with respect to `b` recovers `c`. -/
@[simp, grind =]
theorem coeff_ofCoeff (b : Module.Basis ι R M) (c : (ι →₀ ℕ) →₀ N) :
    coeff R N b (ofCoeff b c) = c := by
  classical
  ext k
  rw [coeff_apply, ofCoeff_toFun]
  simp_rw [b.coordBaseChange_sum_X_tmul]
  rw [map_finsuppSum, map_finsuppSum]
  have hterm (a : ι →₀ ℕ) (n : N) :
      TensorProduct.lid R N ((MvPolynomial.lcoeff R k).rTensor N
        ((∏ i : ι, (MvPolynomial.X i : MvPolynomial ι R) ^ a i) ⊗ₜ[R] n)) =
        if a = k then n else 0 := by
    simp only [LinearMap.rTensor_tmul, MvPolynomial.lcoeff_apply,
      MvPolynomial.coeff_prod_univ_X_pow, TensorProduct.lid_tmul, ← Finsupp.ext_iff]
    split_ifs <;> simp
  simp_rw [hterm]
  rw [Finsupp.sum, Finset.sum_ite_eq', Finsupp.if_mem_support]

/-- Synthesizing a polynomial law from its generic coefficients with respect to a finite basis `b`
recovers the original law. -/
@[simp, grind =]
theorem ofCoeff_coeff (b : Module.Basis ι R M) (f : M →ₚₗ[R] N) :
    ofCoeff b (coeff R N b f) = f := by
  ext S _ _ x
  rw [toFun'_eq_toFun, toFun'_eq_toFun, ofCoeff_toFun]
  conv_rhs => rw [← b.sum_coordBaseChange_tmul_eq x]
  rw [toFun_sum_tmul_eq_coeff_sum]

end OfCoeff

section OfCoeffRing

variable {R : Type u} [CommRing R]
  {M : Type*} [AddCommGroup M] [Module R M]
  {N : Type*} [AddCommGroup N] [Module R N]
  {ι : Type*} [Fintype ι]

@[simp, grind =]
theorem ofCoeff_neg (b : Module.Basis ι R M) (c : (ι →₀ ℕ) →₀ N) :
    ofCoeff b (-c) = -ofCoeff b c := by
  rw [← neg_one_smul R c, ofCoeff_smul, neg_one_smul]

@[simp, grind =]
theorem ofCoeff_sub (b : Module.Basis ι R M) (c₁ c₂ : (ι →₀ ℕ) →₀ N) :
    ofCoeff b (c₁ - c₂) = ofCoeff b c₁ - ofCoeff b c₂ := by
  rw [sub_eq_add_neg, ofCoeff_add, ofCoeff_neg, ← sub_eq_add_neg]

end OfCoeffRing

/-! ### Roby's module and algebra isomorphisms on finite free modules -/

section RobyEquiv

variable {R : Type u} [CommSemiring R]
  {M : Type*} [AddCommMonoid M] [Module R M]
  {N : Type*} [AddCommMonoid N] [Module R N]
  {ι : Type*} [Fintype ι]

/-- Roby's `R`-linear isomorphism between polynomial laws `M →ₚₗ[R] N` on a module `M` with finite
basis `b` and finitely supported multi-index coefficient tables `(ι →₀ ℕ) →₀ N`. -/
def coeffEquiv (b : Module.Basis ι R M) : (M →ₚₗ[R] N) ≃ₗ[R] ((ι →₀ ℕ) →₀ N) where
  __ := coeff R N b
  invFun := ofCoeff b
  left_inv := ofCoeff_coeff b
  right_inv := coeff_ofCoeff b

theorem coeffEquiv_def (b : Module.Basis ι R M) :
    ⇑(coeffEquiv (N := N) b) = coeff R N b :=
  (rfl)

@[simp, grind =]
theorem coeffEquiv_apply (b : Module.Basis ι R M) (f : M →ₚₗ[R] N) :
    coeffEquiv b f = coeff R N b f :=
  (rfl)

@[simp, grind =]
theorem coeffEquiv_symm_apply (b : Module.Basis ι R M) (c : (ι →₀ ℕ) →₀ N) :
    (coeffEquiv b).symm c = ofCoeff b c :=
  (rfl)

/-- Roby's `R`-linear isomorphism `(M →ₚₗ[R] N) ≃ₗ[R] MvPolynomial ι R ⊗[R] N` for a module `M`
with finite basis `b`. -/
def mvPolynomialTensorEquiv (b : Module.Basis ι R M) :
    (M →ₚₗ[R] N) ≃ₗ[R] MvPolynomial ι R ⊗[R] N :=
  let _ : DecidableEq (ι →₀ ℕ) := Classical.decEq (ι →₀ ℕ)
  (coeffEquiv b).trans
    (TensorProduct.equivFinsuppOfBasisLeft (MvPolynomial.basisMonomials ι R)).symm

theorem mvPolynomialTensorEquiv_def (b : Module.Basis ι R M) :
    mvPolynomialTensorEquiv (N := N) b =
      let _ : DecidableEq (ι →₀ ℕ) := Classical.decEq (ι →₀ ℕ)
      (coeffEquiv b).trans
        (TensorProduct.equivFinsuppOfBasisLeft (MvPolynomial.basisMonomials ι R)).symm :=
  (rfl)

/-- Forward evaluation of `mvPolynomialTensorEquiv b`: sends `f : M →ₚₗ[R] N` to its generic
evaluation `f.toFun (MvPolynomial ι R) (∑ i, X i ⊗ₜ[R] b i)`. -/
@[simp, grind =]
theorem mvPolynomialTensorEquiv_apply (b : Module.Basis ι R M) (f : M →ₚₗ[R] N) :
    mvPolynomialTensorEquiv b f =
      f.toFun (MvPolynomial ι R) (∑ i : ι, MvPolynomial.X i ⊗ₜ[R] b i) := by
  classical
  change (let _ : DecidableEq (ι →₀ ℕ) := Classical.decEq (ι →₀ ℕ)
    (TensorProduct.equivFinsuppOfBasisLeft (MvPolynomial.basisMonomials ι R)).symm
      (coeff R N b f)) = _
  rw [Subsingleton.elim (Classical.decEq (ι →₀ ℕ)) inferInstance,
    TensorProduct.equivFinsuppOfBasisLeft_symm_apply, MvPolynomial.coe_basisMonomials,
    ← toFun_sum_X_tmul]

theorem mvPolynomialTensorEquiv_symm_apply (b : Module.Basis ι R M)
    (z : MvPolynomial ι R ⊗[R] N) :
    (mvPolynomialTensorEquiv b).symm z =
      ofCoeff b (let _ : DecidableEq (ι →₀ ℕ) := Classical.decEq (ι →₀ ℕ)
        TensorProduct.equivFinsuppOfBasisLeft (MvPolynomial.basisMonomials ι R) z) :=
  (rfl)

@[simp, grind =]
theorem mvPolynomialTensorEquiv_symm_tmul (b : Module.Basis ι R M)
    (p : MvPolynomial ι R) (n : N) :
    (mvPolynomialTensorEquiv b).symm (p ⊗ₜ[R] n) =
      ofCoeff b (((MvPolynomial.basisMonomials ι R).repr p).mapRange (· • n)
        (_root_.zero_smul R n)) := by
  classical
  rw [mvPolynomialTensorEquiv_symm_apply]
  congr 1
  rw [Subsingleton.elim (Classical.decEq (ι →₀ ℕ)) inferInstance,
    TensorProduct.equivFinsuppOfBasisLeft_apply_tmul]

end RobyEquiv

section RobyAlgEquiv

variable {R : Type u} [CommSemiring R]
  {M : Type*} [AddCommMonoid M] [Module R M]
  {ι : Type*} [Fintype ι]

private theorem rid_toFun_sum_X_tmul_coeff (b : Module.Basis ι R M) (f : M →ₚₗ[R] R)
    (k : ι →₀ ℕ) :
    (Algebra.TensorProduct.rid R (MvPolynomial ι R) (MvPolynomial ι R)
      (f.toFun (MvPolynomial ι R) (∑ i : ι, MvPolynomial.X i ⊗ₜ[R] b i))).coeff k =
      coeff R R b f k := by
  classical
  change MvPolynomial.lcoeff R k
    (Algebra.TensorProduct.rid R (MvPolynomial ι R) (MvPolynomial ι R)
      (f.toFun (MvPolynomial ι R) (∑ i : ι, MvPolynomial.X i ⊗ₜ[R] b i))) = coeff R R b f k
  rw [toFun_sum_X_tmul, map_finsuppSum, map_finsuppSum]
  have hterm (a : ι →₀ ℕ) (r : R) :
      MvPolynomial.lcoeff R k
        (Algebra.TensorProduct.rid R (MvPolynomial ι R) (MvPolynomial ι R)
          (MvPolynomial.monomial a 1 ⊗ₜ[R] r)) =
        if k = a then r else 0 := by
    rw [Algebra.TensorProduct.rid_tmul, ← map_smul, smul_eq_mul, mul_one,
      MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial]
  simp_rw [hterm]
  rw [Finsupp.sum, Finset.sum_ite_eq, Finsupp.if_mem_support]

/-- Roby's `R`-algebra isomorphism `(M →ₚₗ[R] R) ≃ₐ[R] MvPolynomial ι R` for an `R`-module `M`
equipped with a finite `R`-basis `b`. -/
def mvPolynomialAlgEquiv (b : Module.Basis ι R M) : (M →ₚₗ[R] R) ≃ₐ[R] MvPolynomial ι R where
  toFun f :=
    Algebra.TensorProduct.rid R (MvPolynomial ι R) (MvPolynomial ι R)
      (f.toFun (MvPolynomial ι R) (∑ i : ι, MvPolynomial.X i ⊗ₜ[R] b i))
  invFun p := ofCoeff b ((MvPolynomial.basisMonomials ι R).repr p)
  left_inv f := by
    dsimp only
    have hrepr :
        (MvPolynomial.basisMonomials ι R).repr
          (Algebra.TensorProduct.rid R (MvPolynomial ι R) (MvPolynomial ι R)
            (f.toFun (MvPolynomial ι R) (∑ i : ι, MvPolynomial.X i ⊗ₜ[R] b i))) =
          coeff R R b f := by
      ext k
      exact rid_toFun_sum_X_tmul_coeff b f k
    rw [hrepr, ofCoeff_coeff]
  right_inv p := by
    ext k
    rw [rid_toFun_sum_X_tmul_coeff, coeff_ofCoeff]
    rfl
  map_mul' f g := by
    rw [toFun_mul, Pi.mul_apply, map_mul]
  map_add' f g := by
    rw [toFun_add, Pi.add_apply, map_add]
  map_smul' r f := by
    rw [toFun_smul, Pi.smul_apply, ← algebraMap_smul (MvPolynomial ι R), map_smul,
      algebraMap_smul]

theorem mvPolynomialAlgEquiv_def (b : Module.Basis ι R M) :
    ⇑(mvPolynomialAlgEquiv b) =
      fun f ↦ Algebra.TensorProduct.rid R (MvPolynomial ι R) (MvPolynomial ι R)
        (f.toFun (MvPolynomial ι R) (∑ i : ι, MvPolynomial.X i ⊗ₜ[R] b i)) :=
  (rfl)

theorem mvPolynomialAlgEquiv_apply (b : Module.Basis ι R M) (f : M →ₚₗ[R] R) :
    mvPolynomialAlgEquiv b f =
      Algebra.TensorProduct.rid R (MvPolynomial ι R) (MvPolynomial ι R)
        (f.toFun (MvPolynomial ι R) (∑ i : ι, MvPolynomial.X i ⊗ₜ[R] b i)) :=
  (rfl)

@[simp, grind =]
theorem mvPolynomialAlgEquiv_symm_apply (b : Module.Basis ι R M) (p : MvPolynomial ι R) :
    (mvPolynomialAlgEquiv b).symm p = ofCoeff b ((MvPolynomial.basisMonomials ι R).repr p) :=
  (rfl)

/-- The `k`-th monomial coefficient of `mvPolynomialAlgEquiv b f` equals the generic coefficient
`coeff R R b f k`. -/
@[simp, grind =]
theorem coeff_mvPolynomialAlgEquiv (b : Module.Basis ι R M) (f : M →ₚₗ[R] R) (k : ι →₀ ℕ) :
    (mvPolynomialAlgEquiv b f).coeff k = coeff R R b f k :=
  rid_toFun_sum_X_tmul_coeff b f k

/-- Under `mvPolynomialAlgEquiv b`, the linear polynomial law of the `i`-th coordinate functional
`b.coord i` corresponds to the indeterminate `MvPolynomial.X i`. -/
@[simp, grind =]
theorem mvPolynomialAlgEquiv_toPolynomialLaw_coord (b : Module.Basis ι R M) (i : ι) :
    mvPolynomialAlgEquiv b (b.coord i).toPolynomialLaw = MvPolynomial.X i := by
  classical
  rw [mvPolynomialAlgEquiv_apply, LinearMap.toPolynomialLaw_toFun, map_sum, map_sum]
  simp [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]

/-- Under `mvPolynomialAlgEquiv b`, the constant polynomial law `const R M r` corresponds to the
constant polynomial `MvPolynomial.C r`. -/
@[simp, grind =]
theorem mvPolynomialAlgEquiv_const (b : Module.Basis ι R M) (r : R) :
    mvPolynomialAlgEquiv b (const R M r) = MvPolynomial.C r := by
  change mvPolynomialAlgEquiv b (algebraMap R (M →ₚₗ[R] R) r) = MvPolynomial.C r
  rw [(mvPolynomialAlgEquiv b).commutes r, MvPolynomial.algebraMap_eq]

/-- Ground-map evaluation of `f : M →ₚₗ[R] R` at `m : M` coincides with polynomial evaluation of
`mvPolynomialAlgEquiv b f` at the coordinate tuple `b.repr m : ι → R`. -/
theorem ground_eq_eval_mvPolynomialAlgEquiv (b : Module.Basis ι R M) (f : M →ₚₗ[R] R) (m : M) :
    f.ground m = MvPolynomial.eval (b.repr m) (mvPolynomialAlgEquiv b f) := by
  let ε : MvPolynomial ι R →ₐ[R] R := MvPolynomial.aeval (b.repr m)
  have hε : ε.toLinearMap.rTensor M (∑ i : ι, MvPolynomial.X i ⊗ₜ[R] b i) = (1 : R) ⊗ₜ[R] m := by
    rw [map_sum]
    calc
      ∑ i : ι, ε.toLinearMap.rTensor M (MvPolynomial.X i ⊗ₜ[R] b i)
        = ∑ i : ι, (1 : R) ⊗ₜ[R] (b.repr m i • b i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [ε, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      _ = (1 : R) ⊗ₜ[R] m := by rw [← tmul_sum, b.sum_repr]
  have hrid (z : MvPolynomial ι R ⊗[R] R) :
      TensorProduct.lid R R (ε.toLinearMap.rTensor R z) =
        ε (Algebra.TensorProduct.rid R (MvPolynomial ι R) (MvPolynomial ι R) z) := by
    induction z using TensorProduct.inductionOn with
    | tmul p r => simp [mul_comm]
    | add x y hx hy => simp [hx, hy]
  rw [ground_apply, toFun'_eq_toFun, ← hε, ← f.isCompat_apply ε, hrid,
    ← mvPolynomialAlgEquiv_apply, ← MvPolynomial.coe_aeval_eq_eval]
  rfl

/-- `mvPolynomialAlgEquiv b` intertwines `PolynomialLaw.homogeneousComponent d` with
`MvPolynomial.homogeneousComponent d`. -/
theorem mvPolynomialAlgEquiv_homogeneousComponent (b : Module.Basis ι R M) (d : ℕ)
    (f : M →ₚₗ[R] R) :
    mvPolynomialAlgEquiv b (f.homogeneousComponent d) =
      MvPolynomial.homogeneousComponent d (mvPolynomialAlgEquiv b f) := by
  ext k
  rw [coeff_mvPolynomialAlgEquiv, MvPolynomial.coeff_homogeneousComponent,
    coeff_homogeneousComponent, coeff_mvPolynomialAlgEquiv]
  have hdeg : k.degree = ∑ j : ι, k j := by
    rw [Finsupp.degree_apply]
    exact Finsupp.sum_fintype k (fun _ n ↦ n) fun _ ↦ rfl
  rw [hdeg]

/-- Under `mvPolynomialAlgEquiv b`, polynomial homogeneity of degree `d` corresponds to
`PolynomialLaw.IsHomogeneousOfDegree d`. -/
@[simp, grind =]
theorem isHomogeneous_mvPolynomialAlgEquiv_iff (b : Module.Basis ι R M) (f : M →ₚₗ[R] R)
    (d : ℕ) :
    (mvPolynomialAlgEquiv b f).IsHomogeneous d ↔ f.IsHomogeneousOfDegree d := by
  refine ⟨fun hp ↦ ?_, fun hf ↦ ?_⟩
  · rw [isHomogeneousOfDegree_iff_homogeneousComponent_eq]
    apply (mvPolynomialAlgEquiv b).injective
    rw [mvPolynomialAlgEquiv_homogeneousComponent, MvPolynomial.homogeneousComponent_eq_self hp]
  · rw [← hf.homogeneousComponent_self, mvPolynomialAlgEquiv_homogeneousComponent]
    exact MvPolynomial.homogeneousComponent_isHomogeneous d (mvPolynomialAlgEquiv b f)

/-- Roby's degree-`d` homogeneous `R`-linear isomorphism between degree-`d` homogeneous scalar
polynomial laws on `M` and degree-`d` homogeneous multivariate polynomials. -/
def homogeneousMvPolynomialEquiv (b : Module.Basis ι R M) (d : ℕ) :
    homogeneousSubmodule R M R d ≃ₗ[R] MvPolynomial.homogeneousSubmodule ι R d where
  toFun f :=
    ⟨mvPolynomialAlgEquiv b f.val,
      (MvPolynomial.mem_homogeneousSubmodule d _).mpr
        ((isHomogeneous_mvPolynomialAlgEquiv_iff b f.val d).mpr
            (mem_homogeneousSubmodule.mp f.property))⟩
  invFun p :=
    ⟨(mvPolynomialAlgEquiv b).symm p.val,
      mem_homogeneousSubmodule.mpr <| by
        rw [← isHomogeneous_mvPolynomialAlgEquiv_iff b, AlgEquiv.apply_symm_apply]
        exact (MvPolynomial.mem_homogeneousSubmodule d _).mp p.property⟩
  map_add' f g := Subtype.ext (map_add (mvPolynomialAlgEquiv b) f.val g.val)
  map_smul' r f := Subtype.ext ((mvPolynomialAlgEquiv b).toLinearEquiv.map_smul r f.val)
  left_inv f := Subtype.ext ((mvPolynomialAlgEquiv b).symm_apply_apply f.val)
  right_inv p := Subtype.ext ((mvPolynomialAlgEquiv b).apply_symm_apply p.val)

@[simp, grind =]
theorem coe_homogeneousMvPolynomialEquiv_apply (b : Module.Basis ι R M) (d : ℕ)
    (f : homogeneousSubmodule R M R d) :
    (homogeneousMvPolynomialEquiv b d f : MvPolynomial ι R) = mvPolynomialAlgEquiv b f.val :=
  (rfl)

@[simp, grind =]
theorem coe_homogeneousMvPolynomialEquiv_symm_apply (b : Module.Basis ι R M) (d : ℕ)
    (p : MvPolynomial.homogeneousSubmodule ι R d) :
    ((homogeneousMvPolynomialEquiv b d).symm p : M →ₚₗ[R] R) =
      (mvPolynomialAlgEquiv b).symm p.val :=
  (rfl)

end RobyAlgEquiv

/-! ### Faithfulness of the ground map: infinite domains versus finite fields -/

section InfiniteDomainFaithfulness

variable {R : Type u} [CommRing R] [IsDomain R] [Infinite R]
  {M : Type*} [AddCommGroup M] [Module R M]
  {ι : Type*} [Finite ι]

/-- Over an infinite integral domain `R`, two scalar-valued polynomial laws on a finite free
`R`-module `M` are equal whenever their ground maps agree on `M`. -/
theorem ext_ground_of_infinite (b : Module.Basis ι R M) {f g : M →ₚₗ[R] R}
    (h : ∀ m : M, f.ground m = g.ground m) : f = g := by
  let _ : Fintype ι := Fintype.ofFinite ι
  apply (mvPolynomialAlgEquiv b).injective
  rw [MvPolynomial.funext_iff]
  intro v
  let m : M := b.repr.symm (Finsupp.equivFunOnFinite.symm v)
  have hrepr : ⇑(b.repr m) = v := by
    simp [m]
  rw [← hrepr, ← ground_eq_eval_mvPolynomialAlgEquiv b f m,
    ← ground_eq_eval_mvPolynomialAlgEquiv b g m, h m]

/-- Over an infinite integral domain `R`, `PolynomialLaw.ground` is injective on `M →ₚₗ[R] R` for
any `R`-module `M` admitting a finite `R`-basis `b`. -/
theorem ground_injective_of_infinite (b : Module.Basis ι R M) :
    Function.Injective (ground : (M →ₚₗ[R] R) → (M → R)) :=
  fun _ _ h ↦ ext_ground_of_infinite b (congrFun h)

/-- Over an infinite integral domain `R`, the `R`-linear ground map `PolynomialLaw.lground` on
`M →ₚₗ[R] R` is injective whenever `M` admits a finite `R`-basis `b`. -/
theorem lground_injective_of_infinite (b : Module.Basis ι R M) :
    Function.Injective (lground : (M →ₚₗ[R] R) →ₗ[R] (M → R)) :=
  ground_injective_of_infinite b

/-- Over an infinite integral domain `R`, the ground `R`-algebra homomorphism
`PolynomialLaw.groundAlgHom` on `M →ₚₗ[R] R` is injective whenever `M` admits a finite `R`-basis
`b`. -/
theorem groundAlgHom_injective_of_infinite (b : Module.Basis ι R M) :
    Function.Injective (groundAlgHom : (M →ₚₗ[R] R) →ₐ[R] (M → R)) :=
  fun _ _ h ↦ ext_ground_of_infinite b (by simpa only [groundAlgHom_apply] using congrFun h)

end InfiniteDomainFaithfulness

section FiniteFieldCounterexample

variable {K : Type u} [Field K] [Fintype K]

/-- Over a finite field `K` of cardinality `q = Fintype.card K`, the `q`-th power polynomial law
`power K K (Fintype.card K)` and the identity polynomial law `id : K →ₚₗ[K] K` induce identical
ground maps `K → K`. -/
theorem ground_power_card_eq_ground_id :
    (power K K (Fintype.card K)).ground = (id : K →ₚₗ[K] K).ground := by
  ext x
  rw [ground_power, ground_id_apply, FiniteField.pow_card]

/-- Over any finite field `K`, the `|K|`-th power polynomial law `power K K (Fintype.card K)` is
distinct from the identity polynomial law `id : K →ₚₗ[K] K`. -/
theorem power_card_ne_id :
    power K K (Fintype.card K) ≠ (id : K →ₚₗ[K] K) := by
  intro h
  have hq : (id : K →ₚₗ[K] K).IsHomogeneousOfDegree (Fintype.card K) :=
    h ▸ isHomogeneousOfDegree_power (Fintype.card K)
  have hid0 : (id : K →ₚₗ[K] K) = 0 :=
    hq.eq_zero_of_ne isHomogeneousOfDegree_id Fintype.one_lt_card.ne'
  have h10 : (id : K →ₚₗ[K] K).ground (1 : K) = (0 : K →ₚₗ[K] K).ground (1 : K) :=
    congrArg (fun f ↦ f.ground (1 : K)) hid0
  rw [ground_id_apply, ground_zero, Pi.zero_apply] at h10
  exact one_ne_zero h10

end FiniteFieldCounterexample

section FiniteFieldNonInjective

variable {K : Type u} [Field K] [Finite K]

/-- Over any finite field `K`, `PolynomialLaw.lground` fails to be injective on `K →ₚₗ[K] K`. -/
theorem not_injective_lground_of_finiteField :
    ¬ Function.Injective (lground : (K →ₚₗ[K] K) →ₗ[K] (K → K)) := by
  let _ : Fintype K := Fintype.ofFinite K
  exact fun hinj ↦ power_card_ne_id (hinj ground_power_card_eq_ground_id)

/-- Over any finite field `K`, `PolynomialLaw.groundAlgHom` fails to be injective on
`K →ₚₗ[K] K`. -/
theorem not_injective_groundAlgHom_of_finiteField :
    ¬ Function.Injective (groundAlgHom : (K →ₚₗ[K] K) →ₐ[K] (K → K)) := by
  let _ : Fintype K := Fintype.ofFinite K
  exact fun hinj ↦ power_card_ne_id
    (hinj (by rw [groundAlgHom_apply, groundAlgHom_apply, ground_power_card_eq_ground_id]))

end FiniteFieldNonInjective

/-! ### Concrete non-vacuity and dichotomy witnesses -/

section Witnesses

/-- Concrete faithfulness witness: `PolynomialLaw.lground` is injective on polynomial laws
`(Fin 2 → ℤ) →ₚₗ[ℤ] ℤ` over the rank-`2` free `ℤ`-module `Fin 2 → ℤ`. -/
theorem lground_injective_fin_two_int :
    Function.Injective (lground : ((Fin 2 → ℤ) →ₚₗ[ℤ] ℤ) →ₗ[ℤ] ((Fin 2 → ℤ) → ℤ)) :=
  lground_injective_of_infinite (Pi.basisFun ℤ (Fin 2))

/-- Concrete non-injectivity witness: `PolynomialLaw.lground` is not injective on
`ZMod 2 →ₚₗ[ZMod 2] ZMod 2`. -/
theorem not_injective_lground_zmod_two :
    ¬ Function.Injective (lground : (ZMod 2 →ₚₗ[ZMod 2] ZMod 2) →ₗ[ZMod 2] (ZMod 2 → ZMod 2)) :=
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  not_injective_lground_of_finiteField

end Witnesses

end PolynomialLaw
