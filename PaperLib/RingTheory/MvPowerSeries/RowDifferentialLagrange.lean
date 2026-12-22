module

public import PaperLib.RingTheory.MvPowerSeries.AffineLagrangeInversion
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Row-Differential Operators and Normalized Lagrange Determinant Formula

Building on `PaperLib.RingTheory.MvPowerSeries.AffineLagrangeInversion`, this module defines
constant-coefficient differential operators `MvPowerSeries.rowDiffOp` acting row-by-row on the
matrix-entry indeterminates of `MvPolynomial (Fin m × Fin (m + 1)) K`, establishes their
commutativity and multiplicative properties, and proves the normalized `[z^0]` determinant
formula `MvPowerSeries.rowDiffOp_affineLagrange`.

## Main declarations

- `MvPowerSeries.pderiv_toLinearMap_commute`, `MvPowerSeries.pderiv_pow_pairwise`: pairwise
  commutativity of partial derivatives and their powers as `K`-linear endomorphisms.
- `MvPowerSeries.rowDiffOp`, `MvPowerSeries.rowDiffOp_def`, `MvPowerSeries.rowDiffOp_zero`,
  `MvPowerSeries.rowDiffOp_monomial`, `MvPowerSeries.rowDiffOp_add`,
  `MvPowerSeries.rowDiffOp_smul`, `MvPowerSeries.rowDiffOp_one`,
  `MvPowerSeries.rowDiffOp_comm`, `MvPowerSeries.rowDiffOp_mul`,
  `MvPowerSeries.rowDiffOp_pow`: constant-coefficient row-differential operators and their
  algebra homomorphism and commutativity laws.
- `MvPowerSeries.rowDiffOp_affineLagrange`: normalized `[z^0]` determinant formula obtained by
  applying homogeneous row-differential operators `rowDiffOp i (F i)` to the universal
  affine-linear Lagrange inversion identity.

All results are proved under standard Lean axioms.

## Formalization notes

None.

## References

* Lixiang Chen, Edwin R. van Dam, Changjiang Bu, *Spectra of power hypergraphs and signed graphs
  via parity-closed walks*, arXiv:2302.10496 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace MvPowerSeries

open scoped Matrix

private lemma finsupp_sum_apply {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (a : α) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x s hx _ => simp [Finset.sum_insert hx]

/-- Pairwise commutativity of partial derivatives as `K`-linear endomorphisms. -/
theorem pderiv_toLinearMap_commute {σ K : Type*} [CommSemiring K] (v₁ v₂ : σ) :
    Commute (MvPolynomial.pderiv (R := K) v₁).toLinearMap
      (MvPolynomial.pderiv (R := K) v₂).toLinearMap :=
  LinearMap.ext fun p ↦ MvPolynomial.pderiv_comm v₁ v₂ p

/-- Pairwise commutativity of powers of row partial derivatives over any `Finset`. -/
theorem pderiv_pow_pairwise {m : ℕ} {K : Type*} [CommSemiring K]
    (i : Fin m) (α : Fin (m + 1) →₀ ℕ) (s : Finset (Fin (m + 1))) :
    (↑s : Set (Fin (m + 1))).Pairwise
      (Function.onFun Commute fun l : Fin (m + 1) ↦
        (MvPolynomial.pderiv (R := K) (i, l)).toLinearMap ^ (α l)) :=
  fun _ _ _ _ _ ↦ (pderiv_toLinearMap_commute _ _).pow_pow _ _

private lemma commute_noncommProd_left {α M : Type*} [Monoid M]
    (s : Finset α) (f : α → M) (hf : (↑s : Set α).Pairwise (Function.onFun Commute f))
    {x : M} (hx : ∀ a ∈ s, Commute (f a) x) : Commute (s.noncommProd f hf) x := by
  classical
  induction s using Finset.induction with
  | empty => simp [Commute.one_left]
  | insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem s a f hf ha]
    exact (hx a (Finset.mem_insert_self _ _)).mul_left
      (ih _ fun b hb ↦ hx b (Finset.mem_insert_of_mem hb))

private lemma commute_noncommProd_right {α M : Type*} [Monoid M]
    (s : Finset α) (f : α → M) (hf : (↑s : Set α).Pairwise (Function.onFun Commute f))
    {x : M} (hx : ∀ a ∈ s, Commute x (f a)) : Commute x (s.noncommProd f hf) :=
  (commute_noncommProd_left s f hf fun a ha ↦ (hx a ha).symm).symm

/-- Constant-coefficient differential operator associated to `P ∈ K[x₀, …, x_m]` acting on
row `i` of the matrix-entry variables `Fin m × Fin (m + 1)`. -/
noncomputable def rowDiffOp {m : ℕ} {K : Type*} [CommSemiring K]
    (i : Fin m) (P : MvPolynomial (Fin (m + 1)) K) :
    Module.End K (MvPolynomial (Fin m × Fin (m + 1)) K) :=
  ∑ α ∈ P.support, P.coeff α •
    Finset.univ.noncommProd
      (fun l : Fin (m + 1) ↦ (MvPolynomial.pderiv (R := K) (i, l)).toLinearMap ^ (α l))
      (pderiv_pow_pairwise i α Finset.univ)

theorem rowDiffOp_def {m : ℕ} {K : Type*} [CommSemiring K]
    (i : Fin m) (P : MvPolynomial (Fin (m + 1)) K) :
    rowDiffOp i P =
      ∑ α ∈ P.support, P.coeff α •
        Finset.univ.noncommProd
          (fun l : Fin (m + 1) ↦ (MvPolynomial.pderiv (R := K) (i, l)).toLinearMap ^ (α l))
          (pderiv_pow_pairwise i α Finset.univ) := by rfl

@[simp]
theorem rowDiffOp_zero {m : ℕ} {K : Type*} [CommSemiring K] (i : Fin m) :
    rowDiffOp i (0 : MvPolynomial (Fin (m + 1)) K) = 0 := by simp [rowDiffOp]

theorem rowDiffOp_monomial {m : ℕ} {K : Type*} [CommSemiring K]
    (i : Fin m) (α : Fin (m + 1) →₀ ℕ) (c : K) :
    rowDiffOp i (MvPolynomial.monomial α c) =
      c • Finset.univ.noncommProd
        (fun l : Fin (m + 1) ↦ (MvPolynomial.pderiv (R := K) (i, l)).toLinearMap ^ (α l))
        (pderiv_pow_pairwise i α Finset.univ) := by
  classical
  by_cases hc : c = 0
  · subst hc; simp [rowDiffOp]
  · simp [rowDiffOp, MvPolynomial.support_monomial, hc]

@[simp]
theorem rowDiffOp_add {m : ℕ} {K : Type*} [CommSemiring K]
    (i : Fin m) (P Q : MvPolynomial (Fin (m + 1)) K) :
    rowDiffOp i (P + Q) = rowDiffOp i P + rowDiffOp i Q := by
  classical
  let s := P.support ∪ Q.support
  have hsum : ∀ R : MvPolynomial (Fin (m + 1)) K, R.support ⊆ s →
      rowDiffOp i R = ∑ α ∈ s, R.coeff α • Finset.univ.noncommProd
        (fun l : Fin (m + 1) ↦ (MvPolynomial.pderiv (R := K) (i, l)).toLinearMap ^ (α l))
        (pderiv_pow_pairwise i α Finset.univ) := fun R hR ↦
    Finset.sum_subset hR fun α _ hα ↦ by rw [MvPolynomial.notMem_support_iff.mp hα, zero_smul]
  rw [hsum (P + Q) MvPolynomial.support_add, hsum P Finset.subset_union_left,
    hsum Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hadd : (P + Q).coeff α = P.coeff α + Q.coeff α := by simp [AddMonoidAlgebra.coeff_add]
  rw [hadd, add_smul]

@[simp]
theorem rowDiffOp_smul {m : ℕ} {K : Type*} [CommSemiring K]
    (i : Fin m) (c : K) (P : MvPolynomial (Fin (m + 1)) K) :
    rowDiffOp i (c • P) = c • rowDiffOp i P := by
  classical
  rw [rowDiffOp_def, rowDiffOp_def, Finset.smul_sum,
    Finset.sum_subset MvPolynomial.support_smul fun α _ hα ↦ by
      rw [MvPolynomial.notMem_support_iff.mp hα, zero_smul]]
  exact Finset.sum_congr rfl fun α _ ↦ by
    rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, mul_smul]

@[simp]
theorem rowDiffOp_one {m : ℕ} {K : Type*} [CommSemiring K] (i : Fin m) :
    rowDiffOp i (1 : MvPolynomial (Fin (m + 1)) K) = 1 := by
  rw [show (1 : MvPolynomial (Fin (m + 1)) K) = MvPolynomial.monomial 0 1 from rfl,
    rowDiffOp_monomial, one_smul]
  have hone : ∀ s : Finset (Fin (m + 1)), s.noncommProd
      (fun l : Fin (m + 1) ↦ (MvPolynomial.pderiv (R := K) (i, l)).toLinearMap ^
        ((0 : Fin (m + 1) →₀ ℕ) l)) (pderiv_pow_pairwise i 0 s) = 1 := fun s ↦ by
    induction s using Finset.induction with
    | empty => rw [Finset.noncommProd_empty]
    | insert a s ha ih => rw [Finset.noncommProd_insert_of_notMem s a _ _ ha, ih]; simp
  exact hone Finset.univ

/-- Any two row differential operators commute. -/
theorem rowDiffOp_comm {m : ℕ} {K : Type*} [CommSemiring K]
    (i₁ i₂ : Fin m) (P₁ P₂ : MvPolynomial (Fin (m + 1)) K) :
    Commute (rowDiffOp i₁ P₁) (rowDiffOp i₂ P₂) := by
  rw [rowDiffOp_def, rowDiffOp_def]
  refine Commute.sum_left _ _ _ fun α _ ↦ Commute.sum_right _ _ _ fun β _ ↦ ?_
  exact ((commute_noncommProd_left _ _ _ fun _ _ ↦ commute_noncommProd_right _ _ _ fun _ _ ↦
    (pderiv_toLinearMap_commute _ _).pow_pow _ _).smul_left _).smul_right _

/-- `rowDiffOp i` is multiplicative: `rowDiffOp i (P * Q) = (rowDiffOp i P).comp (rowDiffOp i Q)`.
-/
theorem rowDiffOp_mul {m : ℕ} {K : Type*} [CommSemiring K]
    (i : Fin m) (P Q : MvPolynomial (Fin (m + 1)) K) :
    rowDiffOp i (P * Q) = (rowDiffOp i P).comp (rowDiffOp i Q) := by
  change rowDiffOp i (P * Q) = rowDiffOp i P * rowDiffOp i Q
  induction P using MvPolynomial.induction_on' with
  | add P₁ P₂ ih₁ ih₂ => rw [add_mul, rowDiffOp_add, rowDiffOp_add, add_mul, ih₁, ih₂]
  | monomial α c =>
    induction Q using MvPolynomial.induction_on' with
    | add Q₁ Q₂ ih₁ ih₂ => rw [mul_add, rowDiffOp_add, rowDiffOp_add, mul_add, ih₁, ih₂]
    | monomial β d =>
      rw [MvPolynomial.monomial_mul_monomial, rowDiffOp_monomial, rowDiffOp_monomial,
        rowDiffOp_monomial, smul_mul_smul_comm]; congr 1
      have hmul := Finset.noncommProd_mul_distrib (s := Finset.univ)
        (fun l : Fin (m + 1) ↦ (MvPolynomial.pderiv (R := K) (i, l)).toLinearMap ^ (α l))
        (fun l : Fin (m + 1) ↦ (MvPolynomial.pderiv (R := K) (i, l)).toLinearMap ^ (β l))
        (pderiv_pow_pairwise i α Finset.univ) (pderiv_pow_pairwise i β Finset.univ)
        (fun _ _ _ _ _ ↦ (pderiv_toLinearMap_commute _ _).pow_pow _ _)
      rw [← hmul]
      exact Finset.noncommProd_congr rfl (fun l _ ↦ by simp [pow_add]) _

/-- Powers of a row differential operator agree with the operator of the polynomial power:
`(rowDiffOp i P) ^ d = rowDiffOp i (P ^ d)`. -/
theorem rowDiffOp_pow {m : ℕ} {K : Type*} [CommSemiring K]
    (i : Fin m) (P : MvPolynomial (Fin (m + 1)) K) (d : ℕ) :
    (rowDiffOp i P) ^ d = rowDiffOp i (P ^ d) := by
  induction d with
  | zero => simp
  | succ d ih => rw [pow_succ, pow_succ, ih]; exact (rowDiffOp_mul i (P ^ d) P).symm

private lemma single_sum_coeff {m : ℕ} {K R₀ S₀ : Type*} [CommSemiring K]
    [Semiring R₀] [Semiring S₀] [Module K R₀] [Module K S₀]
    (T : R₀ →ₗ[K] S₀) (f : AddMonoidAlgebra R₀ (Fin m → ℤ)) (e : Fin m → ℤ) :
    (f.coeff.sum fun x r ↦ AddMonoidAlgebra.single x (T r)).coeff e = T (f.coeff e) := by
  classical
  rw [Finsupp.sum, AddMonoidAlgebra.coeff_sum, finsupp_sum_apply]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases he : e ∈ f.coeff.support
  · rw [Finset.sum_eq_single e]
    · simp
    · intro x _ hx; simp [hx.symm]
    · intro hn; exact (hn he).elim
  · rw [Finset.sum_eq_zero]
    · rw [Finsupp.notMem_support_iff.mp he, map_zero]
    · intro x hx; simp [show e ≠ x from fun h' ↦ he (h'.symm ▸ hx)]

private noncomputable def mapLaurent {m : ℕ} {K R₀ S₀ : Type*} [CommSemiring K]
    [Semiring R₀] [Semiring S₀] [Module K R₀] [Module K S₀] (T : R₀ →ₗ[K] S₀) :
    AddMonoidAlgebra R₀ (Fin m → ℤ) →ₗ[K] AddMonoidAlgebra S₀ (Fin m → ℤ) where
  toFun f := f.coeff.sum fun e r ↦ AddMonoidAlgebra.single e (T r)
  map_add' f g := by
    apply AddMonoidAlgebra.ext; ext e
    rw [single_sum_coeff, AddMonoidAlgebra.coeff_add, FunLike.coe_add, Pi.add_apply,
      AddMonoidAlgebra.coeff_add, FunLike.coe_add, Pi.add_apply,
      single_sum_coeff, single_sum_coeff, map_add]
  map_smul' c f := by
    apply AddMonoidAlgebra.ext; ext e
    rw [single_sum_coeff, RingHom.id_apply, AddMonoidAlgebra.coeff_smul, FunLike.coe_smul,
      Pi.smul_apply, AddMonoidAlgebra.coeff_smul, FunLike.coe_smul, Pi.smul_apply,
      single_sum_coeff, map_smul]

private lemma coeff_mapLaurent {m : ℕ} {K R₀ S₀ : Type*} [CommSemiring K]
    [Semiring R₀] [Semiring S₀] [Module K R₀] [Module K S₀]
    (T : R₀ →ₗ[K] S₀) (f : AddMonoidAlgebra R₀ (Fin m → ℤ)) (e : Fin m → ℤ) :
    (mapLaurent T f).coeff e = T (f.coeff e) := single_sum_coeff T f e

private lemma mapLaurent_single {m : ℕ} {K R₀ S₀ : Type*} [CommSemiring K]
    [Semiring R₀] [Semiring S₀] [Module K R₀] [Module K S₀]
    (T : R₀ →ₗ[K] S₀) (e : Fin m → ℤ) (r : R₀) :
    mapLaurent T (AddMonoidAlgebra.single e r) = AddMonoidAlgebra.single e (T r) := by
  classical
  apply AddMonoidAlgebra.ext; ext x
  rw [coeff_mapLaurent, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply, Finsupp.single_apply]; split_ifs <;> simp

private lemma mapLaurent_comp {m : ℕ} {K R₀ S₀ U₀ : Type*} [CommSemiring K]
    [Semiring R₀] [Semiring S₀] [Semiring U₀] [Module K R₀] [Module K S₀] [Module K U₀]
    (T₁ : S₀ →ₗ[K] U₀) (T₂ : R₀ →ₗ[K] S₀) (f : AddMonoidAlgebra R₀ (Fin m → ℤ)) :
    mapLaurent (T₁.comp T₂) f = mapLaurent T₁ (mapLaurent T₂ f) := by
  apply AddMonoidAlgebra.ext; ext e; simp [coeff_mapLaurent]

private lemma mapLaurent_one {m : ℕ} {K R₀ : Type*} [CommSemiring K] [Semiring R₀] [Module K R₀]
    (f : AddMonoidAlgebra R₀ (Fin m → ℤ)) : mapLaurent (1 : Module.End K R₀) f = f := by
  apply AddMonoidAlgebra.ext; ext e; simp [coeff_mapLaurent]

private lemma mapLaurent_sum_op {ι : Type*} {m : ℕ} {K R₀ S₀ : Type*} [CommSemiring K]
    [Semiring R₀] [Semiring S₀] [Module K R₀] [Module K S₀]
    (s : Finset ι) (T : ι → R₀ →ₗ[K] S₀) (f : AddMonoidAlgebra R₀ (Fin m → ℤ)) :
    mapLaurent (∑ i ∈ s, T i) f = ∑ i ∈ s, mapLaurent (T i) f := by
  classical
  apply AddMonoidAlgebra.ext; ext e
  rw [coeff_mapLaurent, AddMonoidAlgebra.coeff_sum, finsupp_sum_apply, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ (coeff_mapLaurent (T i) f e).symm

private lemma mapLaurent_smul_op {m : ℕ} {K R₀ S₀ : Type*} [CommSemiring K]
    [Semiring R₀] [Semiring S₀] [Module K R₀] [Module K S₀]
    (c : K) (T : R₀ →ₗ[K] S₀) (f : AddMonoidAlgebra R₀ (Fin m → ℤ)) :
    mapLaurent (c • T) f = c • mapLaurent T f := by
  apply AddMonoidAlgebra.ext; ext e; simp [coeff_mapLaurent, AddMonoidAlgebra.coeff_smul]

private lemma mapLaurent_derivation_mul {m : ℕ} {K R₀ : Type*} [CommSemiring K]
    [CommSemiring R₀] [Algebra K R₀] (D : Derivation K R₀ R₀)
    (f g : AddMonoidAlgebra R₀ (Fin m → ℤ)) :
    mapLaurent D.toLinearMap (f * g) =
      mapLaurent D.toLinearMap f * g + f * mapLaurent D.toLinearMap g := by
  classical
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single f, ← AddMonoidAlgebra.sum_coeff_single g]
  conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single f, ← AddMonoidAlgebra.sum_coeff_single g]
  simp only [Finsupp.sum, Finset.sum_mul, Finset.mul_sum, AddMonoidAlgebra.single_mul_single,
    map_sum, mapLaurent_single, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e₁ _ ↦ Finset.sum_congr rfl fun e₂ _ ↦ ?_
  rw [← AddMonoidAlgebra.single_add]
  change AddMonoidAlgebra.single _ (D (f.coeff e₂ * g.coeff e₁)) =
    AddMonoidAlgebra.single _ (D (f.coeff e₂) * g.coeff e₁ + f.coeff e₂ * D (g.coeff e₁))
  rw [D.leibniz, smul_eq_mul, smul_eq_mul, mul_comm (g.coeff e₁), add_comm (f.coeff e₂ * _)]

private lemma mapLaurent_algHom_mul {m : ℕ} {K R₀ S₀ : Type*} [CommSemiring K]
    [CommSemiring R₀] [CommSemiring S₀] [Algebra K R₀] [Algebra K S₀]
    (φ : R₀ →ₐ[K] S₀) (f g : AddMonoidAlgebra R₀ (Fin m → ℤ)) :
    mapLaurent φ.toLinearMap (f * g) =
      mapLaurent φ.toLinearMap f * mapLaurent φ.toLinearMap g := by
  classical
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single f, ← AddMonoidAlgebra.sum_coeff_single g]
  conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single f, ← AddMonoidAlgebra.sum_coeff_single g]
  simp only [Finsupp.sum, map_sum, mapLaurent_single, Finset.sum_mul, Finset.mul_sum,
    AddMonoidAlgebra.single_mul_single, AlgHom.toLinearMap_apply, map_mul]

private lemma mapLaurent_algHom_one {m : ℕ} {K R₀ S₀ : Type*} [CommSemiring K]
    [CommSemiring R₀] [CommSemiring S₀] [Algebra K R₀] [Algebra K S₀] (φ : R₀ →ₐ[K] S₀) :
    mapLaurent (m := m) φ.toLinearMap 1 = 1 := by
  rw [AddMonoidAlgebra.one_def, mapLaurent_single, AlgHom.toLinearMap_apply, map_one,
    ← AddMonoidAlgebra.one_def]

private lemma mapLaurent_algHom_pow {m : ℕ} {K R₀ S₀ : Type*} [CommSemiring K]
    [CommSemiring R₀] [CommSemiring S₀] [Algebra K R₀] [Algebra K S₀]
    (φ : R₀ →ₐ[K] S₀) (f : AddMonoidAlgebra R₀ (Fin m → ℤ)) (n : ℕ) :
    mapLaurent φ.toLinearMap (f ^ n) = (mapLaurent φ.toLinearMap f) ^ n := by
  induction n with
  | zero => simpa using mapLaurent_algHom_one (m := m) φ
  | succ n ih => rw [pow_succ, pow_succ, mapLaurent_algHom_mul, ih]

private lemma mapLaurent_algHom_prod {ι : Type*} {m : ℕ} {K R₀ S₀ : Type*} [CommSemiring K]
    [CommSemiring R₀] [CommSemiring S₀] [Algebra K R₀] [Algebra K S₀]
    (φ : R₀ →ₐ[K] S₀) (s : Finset ι) (f : ι → AddMonoidAlgebra R₀ (Fin m → ℤ)) :
    mapLaurent φ.toLinearMap (∏ i ∈ s, f i) = ∏ i ∈ s, mapLaurent φ.toLinearMap (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using mapLaurent_algHom_one (m := m) φ
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, mapLaurent_algHom_mul, ih]

private lemma mapLaurent_rowDiffOp_mul_of_pderiv_zero {m : ℕ} {K : Type*} [CommSemiring K]
    (i : Fin m) (P : MvPolynomial (Fin (m + 1)) K)
    {H G : AddMonoidAlgebra (MvPolynomial (Fin m × Fin (m + 1)) K) (Fin m → ℤ)}
    (hH : ∀ l : Fin (m + 1),
      mapLaurent (MvPolynomial.pderiv (R := K) (i, l)).toLinearMap H = 0) :
    mapLaurent (rowDiffOp i P) (H * G) = H * mapLaurent (rowDiffOp i P) G := by
  have hp : ∀ (l : Fin (m + 1)) (r : ℕ) (G : _),
      mapLaurent ((MvPolynomial.pderiv (R := K) (i, l)).toLinearMap ^ r) (H * G) =
        H * mapLaurent ((MvPolynomial.pderiv (R := K) (i, l)).toLinearMap ^ r) G := by
    intro l r; induction r with
    | zero => intro G; simp [mapLaurent_one]
    | succ r ih =>
      intro G; rw [pow_succ']
      change mapLaurent ((MvPolynomial.pderiv (R := K) (i, l)).toLinearMap.comp _) _ = _
      rw [mapLaurent_comp, ih, mapLaurent_derivation_mul, hH l, zero_mul, zero_add,
        ← mapLaurent_comp]; rfl
  have hpr : ∀ (s : Finset (Fin (m + 1))) (α : Fin (m + 1) →₀ ℕ) (G : _),
      mapLaurent (s.noncommProd
        (fun l : Fin (m + 1) ↦ (MvPolynomial.pderiv (R := K) (i, l)).toLinearMap ^ (α l))
        (pderiv_pow_pairwise i α s)) (H * G) =
      H * mapLaurent (s.noncommProd
        (fun l : Fin (m + 1) ↦ (MvPolynomial.pderiv (R := K) (i, l)).toLinearMap ^ (α l))
        (pderiv_pow_pairwise i α s)) G := by
    intro s α; induction s using Finset.induction with
    | empty => intro G; rw [Finset.noncommProd_empty, mapLaurent_one, mapLaurent_one]
    | insert a s ha ih =>
      intro G; rw [Finset.noncommProd_insert_of_notMem s a _ _ ha]
      change mapLaurent
        (((MvPolynomial.pderiv (R := K) (i, a)).toLinearMap ^ α a).comp _) _ = _
      rw [mapLaurent_comp, ih, hp, ← mapLaurent_comp]; rfl
  rw [rowDiffOp_def, mapLaurent_sum_op, mapLaurent_sum_op, Finset.mul_sum]
  exact Finset.sum_congr rfl fun α _ ↦ by
    rw [mapLaurent_smul_op, mapLaurent_smul_op, hpr Finset.univ α G, mul_smul_comm]

private def colExp {m : ℕ} (l : Fin (m + 1)) : Fin m → ℤ :=
  Fin.lastCases 0 (fun j ↦ Pi.single j (1 : ℤ)) l

private noncomputable def phiRow {m : ℕ} {K : Type*} [CommSemiring K] (i : Fin m) :
    AddMonoidAlgebra (MvPolynomial (Fin m × Fin (m + 1)) K) (Fin m → ℤ) :=
  ∑ l : Fin (m + 1), AddMonoidAlgebra.single (colExp l) (MvPolynomial.X (i, l))

private noncomputable def laurentC {m : ℕ} {K : Type*} [CommSemiring K] :
    AddMonoidAlgebra K (Fin m → ℤ) →ₗ[K]
      AddMonoidAlgebra (MvPolynomial (Fin m × Fin (m + 1)) K) (Fin m → ℤ) :=
  mapLaurent (Algebra.ofId K (MvPolynomial (Fin m × Fin (m + 1)) K)).toLinearMap

private lemma mapLaurent_pderiv_laurentC {m : ℕ} {K : Type*} [CommSemiring K]
    (v : Fin m × Fin (m + 1)) (c : AddMonoidAlgebra K (Fin m → ℤ)) :
    mapLaurent (MvPolynomial.pderiv (R := K) v).toLinearMap (laurentC c) = 0 := by
  apply AddMonoidAlgebra.ext; refine Finsupp.ext fun e ↦ ?_
  rw [coeff_mapLaurent, laurentC, coeff_mapLaurent, AddMonoidAlgebra.coeff_zero]
  change (MvPolynomial.pderiv v) (MvPolynomial.C (c.coeff e)) = 0
  exact MvPolynomial.pderiv_C

private lemma mapLaurent_pderiv_phiRow {m : ℕ} {K : Type*} [CommSemiring K]
    (i : Fin m) (l : Fin (m + 1)) :
    mapLaurent (MvPolynomial.pderiv (R := K) (i, l)).toLinearMap (phiRow i) =
      laurentC (AddMonoidAlgebra.single (colExp l) 1) := by
  rw [phiRow, map_sum, Finset.sum_eq_single l]
  · rw [mapLaurent_single, laurentC, mapLaurent_single]
    change AddMonoidAlgebra.single (colExp l)
      (MvPolynomial.pderiv (i, l) (MvPolynomial.X (i, l))) =
      AddMonoidAlgebra.single (colExp l) (MvPolynomial.C 1)
    rw [MvPolynomial.pderiv_X_self, map_one]
  · intro l' _ hne; rw [mapLaurent_single]
    change AddMonoidAlgebra.single (colExp l')
      (MvPolynomial.pderiv (i, l) (MvPolynomial.X (i, l'))) = 0
    rw [MvPolynomial.pderiv_X_of_ne (by simp [hne]), AddMonoidAlgebra.single_zero]
  · intro h; exact (h (Finset.mem_univ l)).elim

private lemma mapLaurent_pderiv_phiRow_pow {m : ℕ} {K : Type*} [CommSemiring K]
    (i : Fin m) (l : Fin (m + 1)) :
    ∀ N : ℕ, mapLaurent (MvPolynomial.pderiv (R := K) (i, l)).toLinearMap (phiRow i ^ N) =
      (N : K) • (laurentC (AddMonoidAlgebra.single (colExp l) 1) * phiRow i ^ (N - 1))
  | 0 => by
    rw [pow_zero, AddMonoidAlgebra.one_def, mapLaurent_single]
    change AddMonoidAlgebra.single 0 (MvPolynomial.pderiv (i, l) 1) = _
    rw [Derivation.map_one_eq_zero, AddMonoidAlgebra.single_zero, Nat.cast_zero, zero_smul]
  | N + 1 => by
    rw [pow_succ, mapLaurent_derivation_mul, mapLaurent_pderiv_phiRow,
      mapLaurent_pderiv_phiRow_pow i l N]
    cases N with
    | zero => simp
    | succ N =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
      rw [add_mul, smul_mul_assoc, mul_assoc, ← pow_succ, mul_comm (phiRow i ^ (N + 1))]

private lemma mapLaurent_pderiv_pow_phiRow_pow {m : ℕ} {K : Type*} [CommSemiring K]
    (i : Fin m) (l : Fin (m + 1)) (r N : ℕ) :
    mapLaurent ((MvPolynomial.pderiv (R := K) (i, l)).toLinearMap ^ r) (phiRow i ^ N) =
      (N.descFactorial r : K) •
        (laurentC (AddMonoidAlgebra.single (colExp l) 1 ^ r) * phiRow i ^ (N - r)) := by
  induction r with
  | zero =>
    rw [pow_zero, pow_zero, mapLaurent_one, Nat.descFactorial_zero, Nat.cast_one, one_smul,
      laurentC, mapLaurent_algHom_one, one_mul, Nat.sub_zero]
  | succ r ih =>
    rw [pow_succ']
    change mapLaurent ((MvPolynomial.pderiv (R := K) (i, l)).toLinearMap.comp _) _ = _
    rw [mapLaurent_comp, ih, map_smul, mapLaurent_derivation_mul, mapLaurent_pderiv_laurentC,
      zero_mul, zero_add, mapLaurent_pderiv_phiRow_pow, mul_smul_comm, smul_smul,
      Nat.descFactorial_succ, Nat.cast_mul, mul_comm (N.descFactorial r : K), ← mul_assoc,
      laurentC, ← mapLaurent_algHom_mul, ← pow_succ, Nat.sub_sub]

private lemma descFactorial_add (N a b : ℕ) :
    N.descFactorial (a + b) = N.descFactorial a * (N - a).descFactorial b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, Nat.descFactorial_succ, Nat.descFactorial_succ, ih, Nat.sub_sub]; ring

private lemma mapLaurent_monomialOp_phiRow_pow {m : ℕ} {K : Type*} [CommSemiring K]
    (i : Fin m) (α : Fin (m + 1) →₀ ℕ) (s : Finset (Fin (m + 1))) (N : ℕ) :
    mapLaurent (s.noncommProd
      (fun l : Fin (m + 1) ↦ (MvPolynomial.pderiv (R := K) (i, l)).toLinearMap ^ (α l))
      (pderiv_pow_pairwise i α s)) (phiRow i ^ N) =
    (N.descFactorial (∑ l ∈ s, α l) : K) •
      (laurentC (∏ l ∈ s, AddMonoidAlgebra.single (colExp l) 1 ^ (α l)) *
        phiRow i ^ (N - ∑ l ∈ s, α l)) := by
  induction s using Finset.induction with
  | empty =>
    rw [Finset.noncommProd_empty, mapLaurent_one, Finset.sum_empty, Finset.prod_empty,
      Nat.descFactorial_zero, Nat.cast_one, one_smul, laurentC, mapLaurent_algHom_one, one_mul,
      Nat.sub_zero]
  | insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem s a _ _ ha]
    change mapLaurent (((MvPolynomial.pderiv (R := K) (i, a)).toLinearMap ^ α a).comp _) _ = _
    rw [mapLaurent_comp, ih, map_smul]
    have hcomm : ∀ (r : ℕ) (c : AddMonoidAlgebra K (Fin m → ℤ)) (H : _),
        mapLaurent ((MvPolynomial.pderiv (R := K) (i, a)).toLinearMap ^ r) (laurentC c * H) =
          laurentC c * mapLaurent ((MvPolynomial.pderiv (R := K) (i, a)).toLinearMap ^ r) H := by
      intro r c H; induction r with
      | zero => simp [mapLaurent_one]
      | succ r ihr =>
        rw [pow_succ']
        change mapLaurent ((MvPolynomial.pderiv (R := K) (i, a)).toLinearMap.comp _) _ = _
        rw [mapLaurent_comp, ihr, mapLaurent_derivation_mul, mapLaurent_pderiv_laurentC,
          zero_mul, zero_add, ← mapLaurent_comp]; rfl
    rw [hcomm, mapLaurent_pderiv_pow_phiRow_pow, mul_smul_comm, smul_smul, ← mul_assoc,
      laurentC, ← mapLaurent_algHom_mul, Finset.sum_insert ha, Finset.prod_insert ha,
      add_comm (α a), descFactorial_add, Nat.cast_mul, mul_comm (N.descFactorial _ : K),
      mul_comm (∏ l ∈ s, _), Nat.sub_sub]

private lemma mapLaurent_rowDiffOp_phiRow_pow {m : ℕ} {K : Type*} [CommSemiring K]
    (i : Fin m) {Q : MvPolynomial (Fin (m + 1)) K} {M : ℕ} (hQ : Q.IsHomogeneous M) (N : ℕ) :
    mapLaurent (rowDiffOp i Q) (phiRow i ^ N) =
      (N.descFactorial M : K) •
        (laurentC (mvPolyToLaurent (MvPolynomial.aeval (Fin.lastCases 1 MvPolynomial.X) Q)) *
          phiRow i ^ (N - M)) := by
  rw [rowDiffOp_def, mapLaurent_sum_op]
  have hterm : ∀ α ∈ Q.support,
      mapLaurent (Q.coeff α • Finset.univ.noncommProd
        (fun l : Fin (m + 1) ↦ (MvPolynomial.pderiv (R := K) (i, l)).toLinearMap ^ (α l))
        (pderiv_pow_pairwise i α Finset.univ)) (phiRow i ^ N) =
      (N.descFactorial M : K) •
        (laurentC (Q.coeff α • ∏ l : Fin (m + 1), AddMonoidAlgebra.single (colExp l) 1 ^ (α l)) *
          phiRow i ^ (N - M)) := fun α hα ↦ by
    rw [mapLaurent_smul_op, mapLaurent_monomialOp_phiRow_pow]
    have hdeg : ∑ l : Fin (m + 1), α l = M := by
      have hw := hQ (MvPolynomial.mem_support_iff.mp hα)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at hw
      simpa using hw
    rw [hdeg, map_smul, smul_mul_assoc, smul_comm]
  rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum, ← Finset.sum_mul, ← map_sum]
  congr 3
  conv_rhs => rw [Q.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [MvPolynomial.aeval_monomial, map_mul, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul, map_finsuppProd,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ by simp)]
  congr 1; refine Finset.prod_congr rfl fun l _ ↦ ?_
  rw [map_pow]; refine Fin.lastCases ?_ (fun j ↦ ?_) l
  · simp [colExp, ← AddMonoidAlgebra.one_def]
  · simp [colExp]

private lemma mapLaurent_pderiv_pow_mul_X {m : ℕ} {K : Type*} [CommSemiring K]
    (i : Fin m) (l l₀ : Fin (m + 1)) (r : ℕ)
    (H : AddMonoidAlgebra (MvPolynomial (Fin m × Fin (m + 1)) K) (Fin m → ℤ)) :
    mapLaurent ((MvPolynomial.pderiv (R := K) (i, l)).toLinearMap ^ r)
      (AddMonoidAlgebra.single (0 : Fin m → ℤ) (MvPolynomial.X (i, l₀)) * H) =
    AddMonoidAlgebra.single (0 : Fin m → ℤ) (MvPolynomial.X (i, l₀)) *
      mapLaurent ((MvPolynomial.pderiv (R := K) (i, l)).toLinearMap ^ r) H +
    if l = l₀ then (r : K) •
      mapLaurent ((MvPolynomial.pderiv (R := K) (i, l)).toLinearMap ^ (r - 1)) H else 0 := by
  induction r with
  | zero => simp [mapLaurent_one]
  | succ r ih =>
    rw [pow_succ']
    change mapLaurent ((MvPolynomial.pderiv (R := K) (i, l)).toLinearMap.comp _) _ = _
    rw [mapLaurent_comp, ih, map_add, mapLaurent_derivation_mul, mapLaurent_single]
    by_cases hl : l = l₀
    · subst hl
      have hX : (MvPolynomial.pderiv (R := K) (i, l)).toLinearMap (MvPolynomial.X (i, l)) = 1 :=
        MvPolynomial.pderiv_X_self (i, l)
      rw [hX, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
        ← AddMonoidAlgebra.one_def, one_mul, map_smul]
      have hstep : ∀ k : ℕ, mapLaurent (MvPolynomial.pderiv (R := K) (i, l)).toLinearMap
          (mapLaurent ((MvPolynomial.pderiv (R := K) (i, l)).toLinearMap ^ k) H) =
          mapLaurent ((MvPolynomial.pderiv (R := K) (i, l)).toLinearMap ^ (k + 1)) H := fun k ↦ by
        rw [← mapLaurent_comp, pow_succ']; rfl
      cases r with
      | zero => rw [hstep 0]; simp [mapLaurent_one, add_comm]
      | succ r =>
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
        rw [hstep r, hstep (r + 1), ← pow_succ']
        abel
    · have hX : (MvPolynomial.pderiv (R := K) (i, l)).toLinearMap (MvPolynomial.X (i, l₀)) = 0 :=
        MvPolynomial.pderiv_X_of_ne (by simp [Ne.symm hl])
      rw [hX, AddMonoidAlgebra.single_zero, zero_mul, zero_add,
        ite_eq_right_iff.mpr fun h ↦ (hl h).elim, ite_eq_right_iff.mpr fun h ↦ (hl h).elim,
        map_zero, add_zero, add_zero, ← mapLaurent_comp]; rfl

private lemma mapLaurent_rowDiffOp_mul_X {m : ℕ} {K : Type*} [CommSemiring K]
    (i : Fin m) (Q : MvPolynomial (Fin (m + 1)) K) (l₀ : Fin (m + 1))
    (H : AddMonoidAlgebra (MvPolynomial (Fin m × Fin (m + 1)) K) (Fin m → ℤ)) :
    mapLaurent (rowDiffOp i Q)
      (AddMonoidAlgebra.single (0 : Fin m → ℤ) (MvPolynomial.X (i, l₀)) * H) =
      AddMonoidAlgebra.single (0 : Fin m → ℤ) (MvPolynomial.X (i, l₀)) *
        mapLaurent (rowDiffOp i Q) H +
      mapLaurent (rowDiffOp i (MvPolynomial.pderiv l₀ Q)) H := by
  classical
  induction Q using MvPolynomial.induction_on' with
  | add Q₁ Q₂ ih₁ ih₂ =>
    rw [rowDiffOp_add, map_add, rowDiffOp_add]
    have hadd : ∀ (T₁ T₂ : Module.End K (MvPolynomial (Fin m × Fin (m + 1)) K))
        (G : AddMonoidAlgebra (MvPolynomial (Fin m × Fin (m + 1)) K) (Fin m → ℤ)),
        mapLaurent (T₁ + T₂) G = mapLaurent T₁ G + mapLaurent T₂ G := fun T₁ T₂ G ↦ by
      apply AddMonoidAlgebra.ext; ext e; simp [coeff_mapLaurent, AddMonoidAlgebra.coeff_add]
    rw [hadd, hadd, hadd, ih₁, ih₂, mul_add]; abel
  | monomial α c =>
    rw [rowDiffOp_monomial, MvPolynomial.pderiv_monomial, rowDiffOp_monomial, mapLaurent_smul_op,
      mapLaurent_smul_op, mapLaurent_smul_op]
    have hsplit : ∀ β : Fin (m + 1) →₀ ℕ,
        Finset.univ.noncommProd
          (fun l : Fin (m + 1) ↦ (MvPolynomial.pderiv (R := K) (i, l)).toLinearMap ^ (β l))
          (pderiv_pow_pairwise i β Finset.univ) =
        ((Finset.univ.erase l₀).noncommProd
          (fun l : Fin (m + 1) ↦ (MvPolynomial.pderiv (R := K) (i, l)).toLinearMap ^ (β l))
          (pderiv_pow_pairwise i β (Finset.univ.erase l₀))) *
        ((MvPolynomial.pderiv (R := K) (i, l₀)).toLinearMap ^ (β l₀)) := fun β ↦ by
      have h1 := Finset.noncommProd_insert_of_notMem (Finset.univ.erase l₀) l₀
        (fun l : Fin (m + 1) ↦ (MvPolynomial.pderiv (R := K) (i, l)).toLinearMap ^ (β l))
        (pderiv_pow_pairwise i β (insert l₀ (Finset.univ.erase l₀)))
        (Finset.notMem_erase l₀ Finset.univ)
      have h2 : insert l₀ (Finset.univ.erase l₀) = Finset.univ :=
        Finset.insert_erase (Finset.mem_univ l₀)
      conv_lhs => rw [← h2]
      rw [h1]
      exact (commute_noncommProd_right _ _ _ fun _ _ ↦
        (pderiv_toLinearMap_commute _ _).pow_pow _ _).eq
    have hcomm_erase : ∀ (s : Finset (Fin (m + 1))), l₀ ∉ s →
        ∀ (G : AddMonoidAlgebra (MvPolynomial (Fin m × Fin (m + 1)) K) (Fin m → ℤ)),
        mapLaurent (s.noncommProd
          (fun l : Fin (m + 1) ↦ (MvPolynomial.pderiv (R := K) (i, l)).toLinearMap ^ (α l))
          (pderiv_pow_pairwise i α s))
          (AddMonoidAlgebra.single (0 : Fin m → ℤ) (MvPolynomial.X (i, l₀)) * G) =
        AddMonoidAlgebra.single (0 : Fin m → ℤ) (MvPolynomial.X (i, l₀)) *
          mapLaurent (s.noncommProd
            (fun l : Fin (m + 1) ↦ (MvPolynomial.pderiv (R := K) (i, l)).toLinearMap ^ (α l))
            (pderiv_pow_pairwise i α s)) G := by
      intro s hs G; induction s using Finset.induction with
      | empty => rw [Finset.noncommProd_empty, mapLaurent_one, mapLaurent_one]
      | insert a s ha ih =>
        have hne : a ≠ l₀ := fun h ↦ hs (h ▸ Finset.mem_insert_self _ _)
        rw [Finset.noncommProd_insert_of_notMem s a _ _ ha]
        change mapLaurent
          (((MvPolynomial.pderiv (R := K) (i, a)).toLinearMap ^ α a).comp _) _ = _
        rw [mapLaurent_comp, ih (fun h ↦ hs (Finset.mem_insert_of_mem h)),
          mapLaurent_pderiv_pow_mul_X, ite_eq_right_iff.mpr fun h ↦ (hne h).elim, add_zero,
          ← mapLaurent_comp]; rfl
    let α' : Fin (m + 1) →₀ ℕ := α - Finsupp.single l₀ 1
    have herase : (Finset.univ.erase l₀).noncommProd
        (fun l : Fin (m + 1) ↦ (MvPolynomial.pderiv (R := K) (i, l)).toLinearMap ^ (α' l))
        (pderiv_pow_pairwise i α' (Finset.univ.erase l₀)) =
      (Finset.univ.erase l₀).noncommProd
        (fun l : Fin (m + 1) ↦ (MvPolynomial.pderiv (R := K) (i, l)).toLinearMap ^ (α l))
        (pderiv_pow_pairwise i α (Finset.univ.erase l₀)) :=
      Finset.noncommProd_congr rfl (fun l hl ↦ by
        rw [show α' l = α l by
          dsimp only [α']
          rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Finset.mem_erase.mp hl).1,
            Nat.sub_zero]]) _
    have hsub_at : α' l₀ = α l₀ - 1 := by simp [α']
    rw [hsplit α, hsplit α', herase, hsub_at]
    change c • mapLaurent (LinearMap.comp _ _) _ =
      AddMonoidAlgebra.single (0 : Fin m → ℤ) (MvPolynomial.X (i, l₀)) *
        (c • mapLaurent (LinearMap.comp _ _) H) +
      (c * (α l₀ : K)) • mapLaurent (LinearMap.comp _ _) H
    rw [mapLaurent_comp, mapLaurent_pderiv_pow_mul_X, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
      map_add, hcomm_erase _ (Finset.notMem_erase l₀ _), map_smul, smul_add, mul_smul_comm,
      smul_smul, mapLaurent_comp, mapLaurent_comp]

private lemma dehomog_pderiv {m : ℕ} {K : Type*} [CommSemiring K]
    (P : MvPolynomial (Fin (m + 1)) K) (j : Fin m) :
    MvPolynomial.aeval (Fin.lastCases (1 : MvPolynomial (Fin m) K) MvPolynomial.X)
        (MvPolynomial.pderiv j.castSucc P) =
      MvPolynomial.pderiv j
        (MvPolynomial.aeval (Fin.lastCases (1 : MvPolynomial (Fin m) K) MvPolynomial.X) P) := by
  induction P using MvPolynomial.induction_on with
  | C _ => simp
  | add _ _ ihp ihq => simp [ihp, ihq]
  | mul_X _ l ih =>
    simp only [Derivation.leibniz, map_add, map_mul, smul_eq_mul, ih]
    refine Fin.lastCases ?_ (fun l' ↦ ?_) l
    · simp
    · by_cases h : l' = j
      · subst h; simp
      · simp [MvPolynomial.pderiv_X_of_ne h,
          MvPolynomial.pderiv_X_of_ne (fun heq ↦ h (Fin.castSucc_inj.mp heq))]

private lemma isHomogeneous_pderiv {σ K : Type*} [CommSemiring K]
    {P : MvPolynomial σ K} {n : ℕ} (hP : P.IsHomogeneous n) (v : σ) :
    (MvPolynomial.pderiv v P).IsHomogeneous (n - 1) := fun d hd ↦ by
  rw [MvPolynomial.coeff_pderiv] at hd
  have hne : P.coeff (d + Finsupp.single v 1) ≠ 0 := fun h0 ↦ hd (by simp [h0])
  have hw := hP hne
  rw [map_add, Finsupp.weight_single, Pi.one_apply, smul_eq_mul, mul_one] at hw; omega

private def DependsOnlyOnVar {m : ℕ} {A : Type*} [Semiring A]
    (i : Fin m) (f : MvPowerSeries (Fin m) A) : Prop :=
  ∀ μ : Fin m →₀ ℕ, (∃ j ≠ i, μ j ≠ 0) → coeff μ f = 0

private lemma coeff_prod_of_dependsOnlyOnVar {m : ℕ} {A : Type*} [CommSemiring A]
    (f : Fin m → MvPowerSeries (Fin m) A) (hf : ∀ i, DependsOnlyOnVar i (f i))
    (s : Finset (Fin m)) (μ : Fin m →₀ ℕ) (hμ : ∀ j, μ j ≠ 0 → j ∈ s) :
    coeff μ (∏ i ∈ s, f i) = ∏ i ∈ s, coeff (Finsupp.single i (μ i)) (f i) := by
  induction s using Finset.induction generalizing μ with
  | empty =>
    have h0 : μ = 0 := Finsupp.ext fun j ↦ by_contra fun hj ↦ Finset.notMem_empty j (hμ j hj)
    subst h0; simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, coeff_mul]
    let μ' : Fin m →₀ ℕ := μ - Finsupp.single a (μ a)
    have hadd : Finsupp.single a (μ a) + μ' = μ := by
      ext j; by_cases hj : j = a
      · subst hj; simp [μ']
      · simp [μ']
    have hμ'_supp : ∀ j, μ' j ≠ 0 → j ∈ s := fun j hj ↦ by
      have hne : j ≠ a := fun h ↦ hj (by simp [μ', h])
      exact (Finset.mem_insert.mp (hμ j (by simpa [μ', hne] using hj))).resolve_left hne
    rw [Finset.sum_eq_single (Finsupp.single a (μ a), μ')]
    · rw [ih μ' hμ'_supp]; congr 1
      exact Finset.prod_congr rfl fun j hj ↦ by
        simp [μ', show j ≠ a from fun h ↦ ha (h ▸ hj)]
    · intro p hp hne; rw [Finset.mem_antidiagonal] at hp
      by_cases h1 : ∃ j ≠ a, p.1 j ≠ 0
      · rw [hf a p.1 h1, zero_mul]
      · push Not at h1
        have hp1 : p.1 = Finsupp.single a (p.1 a) := Finsupp.ext fun j ↦ by
          by_cases hj : j = a
          · subst hj; simp
          · simp [Finsupp.single_eq_of_ne hj, h1 j hj]
        by_cases h2 : p.2 a = 0
        · exfalso; apply hne
          have hpa : p.1 a = μ a := by
            have := congrArg (fun g : Fin m →₀ ℕ ↦ g a) hp; simpa [h2] using this
          have hp1' : p.1 = Finsupp.single a (μ a) := by rw [hp1, hpa]
          have hp2' : p.2 = μ' := by
            ext j; have := congrArg (fun g : Fin m →₀ ℕ ↦ g j) hp; rw [hp1'] at this
            by_cases hj : j = a
            · subst hj; simp [μ', h2]
            · simpa [μ', hj] using this
          exact Prod.ext hp1' hp2'
        · have hzero : ∀ t : Finset (Fin m), a ∉ t → ∀ ν : Fin m →₀ ℕ, ν a ≠ 0 →
              coeff ν (∏ i ∈ t, f i) = 0 := by
            intro t ht; induction t using Finset.induction with
            | empty =>
              intro ν hν
              simp [MvPowerSeries.coeff_one, show ν ≠ 0 from fun h ↦ hν (by simp [h])]
            | insert b t hb iht =>
              intro ν hν; rw [Finset.prod_insert hb, coeff_mul]
              refine Finset.sum_eq_zero fun q hq ↦ ?_; rw [Finset.mem_antidiagonal] at hq
              by_cases hq1 : q.1 a ≠ 0
              · rw [hf b q.1 ⟨a, fun h ↦ ht (h ▸ Finset.mem_insert_self _ _), hq1⟩, zero_mul]
              · push Not at hq1
                have hq2 : q.2 a ≠ 0 := fun h0 ↦ hν (by
                  have := congrArg (fun g : Fin m →₀ ℕ ↦ g a) hq
                  simpa [hq1, h0] using this.symm)
                rw [iht (fun h ↦ ht (Finset.mem_insert_of_mem h)) q.2 hq2, mul_zero]
          rw [hzero s ha p.2 h2, mul_zero]
    · intro hm; exact (hm (Finset.mem_antidiagonal.mpr hadd)).elim

private lemma coeff_ringInverse_one_sub_X_mul_C {m : ℕ} {A : Type*} [CommRing A]
    (i : Fin m) (c : A) (μ : Fin m →₀ ℕ) :
    coeff μ (Ring.inverse (1 - X i * C c : MvPowerSeries (Fin m) A)) =
      if μ = Finsupp.single i (μ i) then c ^ (μ i) else 0 := by
  let Q : MvPowerSeries (Fin m) A :=
    fun ν ↦ if ν = Finsupp.single i (ν i) then c ^ (ν i) else 0
  have hmul : (1 - X i * C c) * Q = 1 := by
    ext ν
    rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_mul, MvPowerSeries.coeff_one]
    by_cases hνi : ν i = 0
    · have hsum0 : ∑ p ∈ Finset.antidiagonal ν, coeff p.1 (X i) * coeff p.2 (C c * Q) = 0 := by
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        rw [Finset.mem_antidiagonal] at hp
        have hp1 : p.1 ≠ Finsupp.single i 1 := fun h ↦ by
          have := congrArg (fun g : Fin m →₀ ℕ ↦ g i) hp
          simp [h, hνi] at this
        rw [X, coeff_monomial, ite_eq_right_iff.mpr fun h ↦ (hp1 h).elim, zero_mul]
      rw [hsum0, sub_zero]
      change (if ν = Finsupp.single i (ν i) then c ^ (ν i) else 0) = if ν = 0 then 1 else 0
      simp [hνi]
    · have hν_ne : ν ≠ 0 := fun h ↦ hνi (by simp [h])
      rw [ite_eq_right_iff.mpr fun h ↦ (hν_ne h).elim]
      let ν' : Fin m →₀ ℕ := ν - Finsupp.single i 1
      have hadd : Finsupp.single i 1 + ν' = ν := by
        ext l; by_cases hl : l = i
        · subst hl; simp only [ν', FunLike.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
            Finsupp.single_eq_same]; omega
        · simp [ν', hl]
      have hsum : ∑ p ∈ Finset.antidiagonal ν, coeff p.1 (X i) * coeff p.2 (C c * Q) =
          c * coeff ν' Q := by
        rw [Finset.sum_eq_single (Finsupp.single i 1, ν')]
        · rw [coeff_X, coeff_C_mul]; simp
        · intro p hp hne; rw [Finset.mem_antidiagonal] at hp
          by_cases hp1 : p.1 = Finsupp.single i 1
          · exfalso; apply hne
            have hp2 : p.2 = ν' := by
              ext l; have := congrArg (fun g : Fin m →₀ ℕ ↦ g l) hp; rw [hp1] at this
              by_cases hl : l = i
              · subst hl
                simp only [ν', FunLike.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
                  Finsupp.single_eq_same] at this ⊢; omega
              · simp only [ν', FunLike.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
                  Finsupp.single_eq_of_ne hl, zero_add, tsub_zero] at this ⊢; exact this
            exact Prod.ext hp1 hp2
          · rw [X, coeff_monomial, ite_eq_right_iff.mpr fun h ↦ (hp1 h).elim, zero_mul]
        · intro hn; exact (hn (Finset.mem_antidiagonal.mpr hadd)).elim
      rw [hsum]
      change (if ν = Finsupp.single i (ν i) then c ^ (ν i) else 0) -
        c * (if ν' = Finsupp.single i (ν' i) then c ^ (ν' i) else 0) = 0
      have hiff : ν = Finsupp.single i (ν i) ↔ ν' = Finsupp.single i (ν' i) := by
        constructor <;> intro h <;> ext l <;> by_cases hl : l = i
        · subst hl; simp
        · have h0 := congrArg (fun g : Fin m →₀ ℕ ↦ g l) h
          simpa [ν', hl] using h0
        · subst hl; simp
        · have h0 := congrArg (fun g : Fin m →₀ ℕ ↦ g l) h
          simpa [ν', hl] using h0
      by_cases h1 : ν = Finsupp.single i (ν i)
      · have h2 : ν' = Finsupp.single i (ν' i) := hiff.mp h1
        rw [ite_eq_left_iff.mpr fun h ↦ (h h1).elim, ite_eq_left_iff.mpr fun h ↦ (h h2).elim]
        have hν'i : ν i = ν' i + 1 := by
          simp only [ν', Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
        rw [hν'i, pow_succ', sub_self]
      · have h2 : ν' ≠ Finsupp.single i (ν' i) := mt hiff.mpr h1
        rw [ite_eq_right_iff.mpr fun h ↦ (h1 h).elim, ite_eq_right_iff.mpr fun h ↦ (h2 h).elim,
          mul_zero, sub_zero]
  have hu : IsUnit (1 - X i * C c : MvPowerSeries (Fin m) A) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, map_sub, map_one, map_mul, constantCoeff_X,
      zero_mul, sub_zero]; exact isUnit_one
  have hQ : Ring.inverse (1 - X i * C c : MvPowerSeries (Fin m) A) = Q := by
    calc Ring.inverse (1 - X i * C c)
        = Ring.inverse (1 - X i * C c) * ((1 - X i * C c) * Q) := by rw [hmul, mul_one]
      _ = Q := Ring.inverse_mul_cancel_left _ _ hu
  rw [hQ]; rfl

private def RowOnly {m : ℕ} {K : Type*} [CommSemiring K] (i : Fin m)
    (H : AddMonoidAlgebra (MvPolynomial (Fin m × Fin (m + 1)) K) (Fin m → ℤ)) : Prop :=
  ∀ i' : Fin m, i' ≠ i → ∀ l : Fin (m + 1),
    mapLaurent (MvPolynomial.pderiv (R := K) (i', l)).toLinearMap H = 0

private lemma rowDiffOp_pairwise {m : ℕ} {K : Type*} [CommSemiring K]
    (P : Fin m → MvPolynomial (Fin (m + 1)) K) (s : Finset (Fin m)) :
    (↑s : Set (Fin m)).Pairwise (Function.onFun Commute fun i ↦ rowDiffOp i (P i)) :=
  fun _ _ _ _ _ ↦ rowDiffOp_comm _ _ _ _

private lemma mapLaurent_prod_rowDiffOp_of_rowOnly {m : ℕ} {K : Type*} [CommSemiring K]
    (P : Fin m → MvPolynomial (Fin (m + 1)) K)
    (H : Fin m → AddMonoidAlgebra (MvPolynomial (Fin m × Fin (m + 1)) K) (Fin m → ℤ))
    (hH : ∀ i, RowOnly i (H i)) (s : Finset (Fin m)) :
    mapLaurent (s.noncommProd (fun i ↦ rowDiffOp i (P i)) (rowDiffOp_pairwise P s))
      (∏ i ∈ s, H i) = ∏ i ∈ s, mapLaurent (rowDiffOp i (P i)) (H i) := by
  have hRow_op : ∀ i, RowOnly i (mapLaurent (rowDiffOp i (P i)) (H i)) := fun i i' hne l ↦ by
    rw [← mapLaurent_comp]
    have hcomm : Commute (MvPolynomial.pderiv (R :=
      K) (i', l)).toLinearMap (rowDiffOp i (P i)) := by
      rw [rowDiffOp_def]
      exact Commute.sum_right _ _ _ fun _ _ ↦
        (commute_noncommProd_right _ _ _ fun _ _ ↦
          (pderiv_toLinearMap_commute _ _).pow_right _).smul_right _
    change mapLaurent ((MvPolynomial.pderiv (R := K) (i', l)).toLinearMap * rowDiffOp i (P i)) _ = 0
    rw [hcomm.eq]
    change mapLaurent ((rowDiffOp i (P i)).comp (MvPolynomial.pderiv (R := K) (i', l)).toLinearMap)
      _ = 0
    rw [mapLaurent_comp, hH i i' hne l, map_zero]
  have hcomm_prod : ∀ (t : Finset (Fin m)) (j : Fin m), j ∉ t → ∀ (G : _),
      mapLaurent (t.noncommProd (fun i ↦ rowDiffOp i (P i)) (rowDiffOp_pairwise P t)) (H j * G) =
      H j * mapLaurent (t.noncommProd (fun i ↦ rowDiffOp i (P i)) (rowDiffOp_pairwise P t)) G := by
    intro t j hj; induction t using Finset.induction with
    | empty => intro G; rw [Finset.noncommProd_empty, mapLaurent_one, mapLaurent_one]
    | insert a t ha iht =>
      intro G; have hne : a ≠ j := fun h ↦ hj (h ▸ Finset.mem_insert_self _ _)
      rw [Finset.noncommProd_insert_of_notMem t a _ _ ha]
      change mapLaurent ((rowDiffOp a (P a)).comp _) _ = _
      rw [mapLaurent_comp, iht (fun h ↦ hj (Finset.mem_insert_of_mem h)),
        mapLaurent_rowDiffOp_mul_of_pderiv_zero a (P a) (hH j a hne), ← mapLaurent_comp]; rfl
  induction s using Finset.induction with
  | empty => rw [Finset.noncommProd_empty, Finset.prod_empty, Finset.prod_empty, mapLaurent_one]
  | insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem s a _ _ ha, Finset.prod_insert ha,
      Finset.prod_insert ha]
    change mapLaurent ((rowDiffOp a (P a)).comp _) _ = _
    rw [mapLaurent_comp, hcomm_prod s a ha, ih, mul_comm (H a),
      mul_comm (mapLaurent (rowDiffOp a (P a)) (H a))]
    refine mapLaurent_rowDiffOp_mul_of_pderiv_zero a (P a) fun l ↦ ?_
    clear ih hcomm_prod
    induction s using Finset.induction with
    | empty =>
      rw [Finset.prod_empty, AddMonoidAlgebra.one_def, mapLaurent_single]
      change AddMonoidAlgebra.single 0 (MvPolynomial.pderiv (a, l) 1) = 0
      rw [Derivation.map_one_eq_zero, AddMonoidAlgebra.single_zero]
    | insert b t hb iht =>
      rw [Finset.prod_insert hb, mapLaurent_derivation_mul,
        hRow_op b a (fun h ↦ ha (h ▸ Finset.mem_insert_self _ _)) l, zero_mul, zero_add,
        iht (fun h ↦ ha (Finset.mem_insert_of_mem h)), mul_zero]

private lemma coeff_powerSeries_ringInverse_one_sub {A : Type*} [CommRing A] (c : A) (n : ℕ) :
    PowerSeries.coeff n (Ring.inverse (1 - PowerSeries.X * PowerSeries.C c : PowerSeries A)) =
      c ^ n := by
  let Q : PowerSeries A := PowerSeries.mk fun k ↦ c ^ k
  have hmul : (1 - PowerSeries.X * PowerSeries.C c) * Q = 1 := by
    ext k; rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_one]
    cases k with
    | zero => simp [Q, PowerSeries.coeff_zero_X_mul]
    | succ k => simp [Q, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, pow_succ']
  have hu : IsUnit (1 - PowerSeries.X * PowerSeries.C c : PowerSeries A) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, map_one, map_mul,
      PowerSeries.constantCoeff_X, zero_mul, sub_zero]; exact isUnit_one
  have hQ : Ring.inverse (1 - PowerSeries.X * PowerSeries.C c : PowerSeries A) = Q := by
    calc Ring.inverse (1 - PowerSeries.X * PowerSeries.C c)
        = Ring.inverse (1 - PowerSeries.X * PowerSeries.C c) *
            ((1 - PowerSeries.X * PowerSeries.C c) * Q) := by rw [hmul, mul_one]
      _ = Q := Ring.inverse_mul_cancel_left _ _ hu
  rw [hQ]; simp [Q]

private lemma single_pow_eq {m : ℕ} {K : Type*} [CommSemiring K] (e : Fin m → ℤ) (t : ℕ) :
    (AddMonoidAlgebra.single e (1 : K)) ^ t = AddMonoidAlgebra.single (t • e) 1 := by
  induction t with
  | zero => simp [AddMonoidAlgebra.one_def]
  | succ t iht => rw [pow_succ, iht, AddMonoidAlgebra.single_mul_single, one_mul, succ_nsmul]

private lemma single_row_eval {K : Type*} [Field K] [CharZero K] {m k : ℕ} (hk : 1 ≤ k)
    (F : MvPolynomial (Fin (m + 1)) K) (hF : F.IsHomogeneous k) (i j : Fin m) (n : ℕ) :
    let R₀ := MvPolynomial (Fin m × Fin (m + 1)) K
    let A₀ := AddMonoidAlgebra R₀ (Fin m → ℤ)
    let A_K := AddMonoidAlgebra K (Fin m → ℤ)
    let G := MvPolynomial.aeval (Fin.lastCases 1 MvPolynomial.X) F
    let Mij : MvPowerSeries (Fin m) A₀ :=
      ((if i = j then 1 else 0) -
        X i * C (AddMonoidAlgebra.single (Pi.single j (1 : ℤ) - Pi.single i (1 : ℤ))
          (MvPolynomial.X (i, j.castSucc)))) *
      Ring.inverse (1 - X i * C (AddMonoidAlgebra.single (-Pi.single i (1 : ℤ)) 1 * phiRow i))
    let Bij : PowerSeries A_K :=
      ((if i = j then (1 : PowerSeries A_K) else 0) -
        PowerSeries.X * PowerSeries.C ((k : K)⁻¹ •
          (AddMonoidAlgebra.single (Pi.single j (1 : ℤ) - k • Pi.single i (1 : ℤ)) 1 *
            mvPolyToLaurent (MvPolynomial.pderiv j G)))) *
      Ring.inverse (1 - PowerSeries.X * PowerSeries.C
        (mvPolyToLaurent G * AddMonoidAlgebra.single (-(k • Pi.single i (1 : ℤ))) 1))
    ((n * k).factorial : K)⁻¹ •
      mapLaurent (MvPolynomial.aeval (R := K) (0 : Fin m × Fin (m + 1) → K)).toLinearMap
        (mapLaurent ((rowDiffOp i F) ^ n) (coeff (Finsupp.single i (n * k)) Mij)) =
      PowerSeries.coeff n Bij := by
  intro R₀ A₀ A_K G Mij Bij
  let ev0 : R₀ →ₐ[K] K := MvPolynomial.aeval (R := K) (0 : Fin m × Fin (m + 1) → K)
  rw [rowDiffOp_pow]
  have hcoeff0 : coeff (0 : Fin m →₀ ℕ) Mij = if i = j then 1 else 0 := by
    simp only [Mij, sub_mul, map_sub]
    rw [show coeff (0 : Fin m →₀ ℕ) ((if i = j then (1 : MvPowerSeries (Fin m) A₀) else 0) *
        Ring.inverse (1 - X i * C (AddMonoidAlgebra.single (-Pi.single i (1 : ℤ)) 1 * phiRow i))) =
        if i = j then 1 else 0 by
          split_ifs
          · rw [one_mul, coeff_ringInverse_one_sub_X_mul_C]; simp
          · simp,
      show coeff (0 : Fin m →₀ ℕ) (X i *
        C (AddMonoidAlgebra.single ((Pi.single j (1 : ℤ) : Fin m → ℤ) - Pi.single i (1 : ℤ))
          (MvPolynomial.X (i, j.castSucc) : R₀)) *
        Ring.inverse ((1 : MvPowerSeries (Fin m) A₀) -
          X i * C (AddMonoidAlgebra.single (-Pi.single i (1 : ℤ)) 1 * phiRow i))) =
        0 by rw [MvPowerSeries.coeff_zero_eq_constantCoeff]; simp, sub_zero]
  cases n with
  | zero =>
    simp only [Nat.zero_mul, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, pow_zero,
      rowDiffOp_one, mapLaurent_one, Finsupp.single_zero, hcoeff0, Bij, sub_mul, map_sub]
    rw [show PowerSeries.coeff 0 ((if i = j then (1 : PowerSeries A_K) else 0) *
        Ring.inverse (1 - PowerSeries.X * PowerSeries.C
          (mvPolyToLaurent G * AddMonoidAlgebra.single (-(k • Pi.single i (1 : ℤ))) 1))) =
        if i = j then 1 else 0 by
          split_ifs
          · rw [one_mul, coeff_powerSeries_ringInverse_one_sub, pow_zero]
          · simp,
      show PowerSeries.coeff 0 (PowerSeries.X * PowerSeries.C ((k : K)⁻¹ •
        (AddMonoidAlgebra.single (Pi.single j (1 : ℤ) - k • Pi.single i (1 : ℤ)) 1 *
          mvPolyToLaurent (MvPolynomial.pderiv j G))) *
        Ring.inverse (1 - PowerSeries.X * PowerSeries.C
          (mvPolyToLaurent G * AddMonoidAlgebra.single (-(k • Pi.single i (1 : ℤ))) 1))) = 0 by
          rw [mul_assoc, PowerSeries.coeff_zero_X_mul], sub_zero]
    split_ifs
    · exact mapLaurent_algHom_one (m := m) ev0
    · simp
  | succ r =>
    have hcoeffS : ∀ t : ℕ, coeff (Finsupp.single i (t + 1)) Mij =
        (if i = j then (1 : A₀) else 0) *
          (AddMonoidAlgebra.single (-Pi.single i (1 : ℤ)) 1 * phiRow i) ^ (t + 1) -
        AddMonoidAlgebra.single (Pi.single j (1 : ℤ) - Pi.single i (1 : ℤ))
          (MvPolynomial.X (i, j.castSucc)) *
          (AddMonoidAlgebra.single (-Pi.single i (1 : ℤ)) 1 * phiRow i) ^ t := fun t ↦ by
      simp only [Mij, sub_mul, map_sub]; congr 1
      · split_ifs
        · rw [one_mul, coeff_ringInverse_one_sub_X_mul_C]; simp
        · simp
      · rw [mul_assoc, coeff_mul, Finset.sum_eq_single (Finsupp.single i 1, Finsupp.single i t)]
        · rw [coeff_X, coeff_C_mul, coeff_ringInverse_one_sub_X_mul_C]; simp
        · intro p hp hne; rw [Finset.mem_antidiagonal] at hp
          by_cases hp1 : p.1 = Finsupp.single i 1
          · exfalso; apply hne
            have hp2 : p.2 = Finsupp.single i t := by
              ext l; have := congrArg (fun g : Fin m →₀ ℕ ↦ g l) hp; rw [hp1] at this
              by_cases hl : l = i
              · subst hl
                simp only [FunLike.coe_add, Pi.add_apply, Finsupp.single_eq_same] at this ⊢; omega
              · simp only [FunLike.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne hl, zero_add]
                  at this ⊢; exact this
            exact Prod.ext hp1 hp2
          · rw [X, coeff_monomial, ite_eq_right_iff.mpr fun h ↦ (hp1 h).elim, zero_mul]
        · intro hn
          exact (hn (Finset.mem_antidiagonal.mpr (by
            rw [← Finsupp.single_add, add_comm 1 t]))).elim
    have hpos : 1 ≤ (r + 1) * k := Nat.mul_pos (Nat.succ_pos r) hk
    have hnk : (r + 1) * k = ((r + 1) * k - 1) + 1 := (Nat.sub_add_cancel hpos).symm
    rw [hnk, hcoeffS, ← hnk, map_sub, map_sub, smul_sub]
    have hRHS_split : PowerSeries.coeff (r + 1) Bij =
        (if i = j then (1 : A_K) else 0) *
          (mvPolyToLaurent G * AddMonoidAlgebra.single (-(k • Pi.single i (1 : ℤ))) 1) ^ (r + 1) -
        ((k : K)⁻¹ • (AddMonoidAlgebra.single (Pi.single j (1 : ℤ) - k • Pi.single i (1 : ℤ)) 1 *
          mvPolyToLaurent (MvPolynomial.pderiv j G))) *
          (mvPolyToLaurent G * AddMonoidAlgebra.single (-(k • Pi.single i (1 : ℤ))) 1) ^ r := by
      simp only [Bij, sub_mul, map_sub]; congr 1
      · split_ifs
        · rw [one_mul, one_mul, coeff_powerSeries_ringInverse_one_sub]
        · simp
      · rw [mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul,
          coeff_powerSeries_ringInverse_one_sub]
    rw [hRHS_split]
    have hconst_comm : ∀ (c : A_K) (H : A₀),
        mapLaurent (rowDiffOp i (F ^ (r + 1))) (laurentC c * H) =
          laurentC c * mapLaurent (rowDiffOp i (F ^ (r + 1))) H := fun c _ ↦
      mapLaurent_rowDiffOp_mul_of_pderiv_zero i _ fun l ↦ mapLaurent_pderiv_laurentC (i, l) c
    have heval_C : ∀ c : A_K,
        mapLaurent ev0.toLinearMap (laurentC c) = c := fun c ↦ by
      apply AddMonoidAlgebra.ext; ext e
      rw [coeff_mapLaurent, laurentC, coeff_mapLaurent]; exact AlgHom.commutes ev0 (c.coeff e)
    have hspR : ∀ (e : Fin m → ℤ) (t : ℕ),
        (AddMonoidAlgebra.single e (1 : R₀)) ^ t =
          laurentC (AddMonoidAlgebra.single (t • e) 1) := by
      intro e t
      rw [show AddMonoidAlgebra.single e (1 : R₀) = laurentC (AddMonoidAlgebra.single e (1 : K)) by
        simp [laurentC, mapLaurent_single], laurentC, ← mapLaurent_algHom_pow, single_pow_eq]
    have hHom : (F ^ (r + 1)).IsHomogeneous ((r + 1) * k) := by
      simpa [Nat.mul_comm] using hF.pow (r + 1)
    have hfac_ne : (((r + 1) * k).factorial : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    congr 1
    · split_ifs
      · rw [one_mul, one_mul, mul_pow, hspR, hconst_comm,
          mapLaurent_rowDiffOp_phiRow_pow i hHom ((r + 1) * k), Nat.descFactorial_self,
          Nat.sub_self, pow_zero, mul_one, mul_smul_comm, laurentC, ← mapLaurent_algHom_mul,
          map_smul, show mapLaurent ev0.toLinearMap
            (mapLaurent (Algebra.ofId K R₀).toLinearMap _) = _ from heval_C _,
          smul_smul, inv_mul_cancel₀ hfac_ne, one_smul, map_pow, map_pow, mul_pow, single_pow_eq,
          smul_neg, mul_comm, smul_neg, smul_smul]
      · simp
    · have hX_split :
          AddMonoidAlgebra.single (Pi.single j (1 : ℤ) - Pi.single i (1 : ℤ))
            (MvPolynomial.X (i, j.castSucc) : R₀) *
          (AddMonoidAlgebra.single (-Pi.single i (1 : ℤ)) 1 * phiRow i) ^ ((r + 1) * k - 1) =
          laurentC (AddMonoidAlgebra.single
            (Pi.single j (1 : ℤ) - ((r + 1) * k) • Pi.single i (1 : ℤ)) 1) *
          (AddMonoidAlgebra.single (0 : Fin m → ℤ) (MvPolynomial.X (i, j.castSucc)) *
            phiRow i ^ ((r + 1) * k - 1)) := by
        rw [mul_pow, hspR,
          show AddMonoidAlgebra.single (Pi.single j (1 : ℤ) - Pi.single i (1 : ℤ))
            (MvPolynomial.X (i, j.castSucc) : R₀) =
          laurentC (AddMonoidAlgebra.single (Pi.single j (1 : ℤ) - Pi.single i (1 : ℤ)) 1) *
            AddMonoidAlgebra.single (0 : Fin m → ℤ) (MvPolynomial.X (i, j.castSucc)) by
            simp [laurentC, mapLaurent_single, AddMonoidAlgebra.single_mul_single],
          mul_mul_mul_comm]
        congr 1
        rw [laurentC, ← mapLaurent_algHom_mul, AddMonoidAlgebra.single_mul_single, one_mul]
        congr 2
        rw [smul_neg, sub_eq_add_neg, add_assoc, ← neg_add, ← succ_nsmul',
          Nat.sub_add_cancel hpos, sub_eq_add_neg]
      rw [hX_split, hconst_comm, mapLaurent_rowDiffOp_mul_X,
        mapLaurent_rowDiffOp_phiRow_pow i hHom ((r + 1) * k - 1),
        Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero, zero_smul, mul_zero,
        zero_add,
        mapLaurent_rowDiffOp_phiRow_pow i (isHomogeneous_pderiv hHom j.castSucc) ((r + 1) * k - 1),
        Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one, mul_smul_comm, laurentC,
        ← mapLaurent_algHom_mul, map_smul,
        show mapLaurent ev0.toLinearMap
          (mapLaurent (Algebra.ofId K R₀).toLinearMap _) = _ from heval_C _,
        smul_smul]
      simp only [MvPolynomial.pderiv_pow, map_mul, map_natCast, map_pow, dehomog_pderiv,
        Nat.add_sub_cancel]
      have hscalar : (((r + 1) * k).factorial : K)⁻¹ * (((r + 1) * k - 1).factorial : K) *
          ((r + 1 : ℕ) : K) = (k : K)⁻¹ := by
        have hfac : (((r + 1) * k).factorial : K) =
            ((r + 1 : ℕ) : K) * (k : K) * (((r + 1) * k - 1).factorial : K) := by
          have h1 : (((r + 1) * k : ℕ) : K) * (((r + 1) * k - 1).factorial : K) =
              (((r + 1) * k).factorial : K) := by
            exact_mod_cast Nat.mul_factorial_pred (by omega : (r + 1) * k ≠ 0)
          rw [← h1, Nat.cast_mul]
        have hk0 : (k : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hr0 : ((r + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
        have hfm0 : (((r + 1) * k - 1).factorial : K) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [hfac]; field_simp
      rw [show ((r + 1 : ℕ) : A_K) = ((r + 1 : ℕ) : K) • (1 : A_K) by simp [Algebra.smul_def],
        smul_mul_assoc, one_mul, smul_mul_assoc, mul_smul_comm, smul_smul,
        hscalar, smul_mul_assoc, mul_pow, single_pow_eq, smul_neg]
      congr 1
      have hexp : AddMonoidAlgebra.single
            ((Pi.single j (1 : ℤ) : Fin m → ℤ) - ((r + 1) * k) • Pi.single i (1 : ℤ)) (1 : K) =
          AddMonoidAlgebra.single
            ((Pi.single j (1 : ℤ) : Fin m → ℤ) - k • Pi.single i (1 : ℤ)) 1 *
          AddMonoidAlgebra.single (-(r • (k • (Pi.single i (1 : ℤ) : Fin m → ℤ)))) 1 := by
        rw [AddMonoidAlgebra.single_mul_single, one_mul]; congr 1
        simp only [smul_smul, sub_eq_add_neg]
        rw [add_assoc, ← neg_add, ← add_smul, show k + r * k = (r + 1) * k by ring]
      rw [hexp]; ring

/-- Normalized `[z^0]` determinant formula obtained by applying homogeneous row-differential
operators `rowDiffOp i (F i)` to the universal affine-linear Lagrange inversion identity. -/
theorem rowDiffOp_affineLagrange {K : Type*} [Field K] [CharZero K]
    {m k : ℕ} (hk : 1 ≤ k)
    (F : Fin m → MvPolynomial (Fin (m + 1)) K) (hF : ∀ i, (F i).IsHomogeneous k)
    (a : Fin m → ℕ) (d : ℕ) :
    let U : Matrix (Fin m) (Fin m)
        (MvPowerSeries (Fin m) (MvPolynomial (Fin m × Fin (m + 1)) K)) :=
      Matrix.of fun i j ↦ X i * C (MvPolynomial.X (i, j.castSucc))
    let v : Fin m → MvPowerSeries (Fin m) (MvPolynomial (Fin m × Fin (m + 1)) K) :=
      fun i ↦ X i * C (MvPolynomial.X (i, Fin.last m))
    let G : Fin m → MvPolynomial (Fin m) K :=
      fun i ↦ MvPolynomial.aeval (Fin.lastCases 1 MvPolynomial.X) (F i)
    (∑ ν ∈ Finset.Nat.antidiagonalTuple m d,
      (∏ i : Fin m, ((ν i * k).factorial : K)⁻¹) •
        MvPolynomial.eval 0
          ((Finset.univ.noncommProd (fun i : Fin m ↦ (rowDiffOp i (F i)) ^ (ν i))
              (fun _ _ _ _ _ ↦ (rowDiffOp_comm _ _ _ _).pow_pow _ _))
            (coeff (Finsupp.equivFunOnFinite.symm fun i ↦ ν i * k)
              (∏ j : Fin m, (((1 - U)⁻¹ *ᵥ v) j) ^ (a j))))) =
      PowerSeries.coeff d
        (powerSeriesLaurentConstCoeff
          (PowerSeries.C (AddMonoidAlgebra.single (fun i ↦ (a i : ℤ)) 1) *
            (Matrix.of fun i j : Fin m ↦
              (if i = j then (1 : PowerSeries (AddMonoidAlgebra K (Fin m → ℤ))) else 0) -
                PowerSeries.X * PowerSeries.C ((k : K)⁻¹ •
                  (AddMonoidAlgebra.single (Pi.single j (1 : ℤ) - k • Pi.single i (1 : ℤ)) 1 *
                    mvPolyToLaurent (MvPolynomial.pderiv j (G i))))).det *
            ∏ i : Fin m, Ring.inverse (1 - PowerSeries.X * PowerSeries.C
              (mvPolyToLaurent (G i) *
                AddMonoidAlgebra.single (-(k • Pi.single i (1 : ℤ))) 1)))) := by
  intro U v G
  let R₀ := MvPolynomial (Fin m × Fin (m + 1)) K
  let A₀ := AddMonoidAlgebra R₀ (Fin m → ℤ)
  let A_K := AddMonoidAlgebra K (Fin m → ℤ)
  have hU0 : ∀ i j, constantCoeff (U i j) = 0 := fun i j ↦ by simp [U]
  have hv0 : ∀ i, constantCoeff (v i) = 0 := fun i ↦ by simp [v]
  have hrr : ∀ i : Fin m,
      rowRatio U v i = X i * C (AddMonoidAlgebra.single (-Pi.single i (1 : ℤ)) 1 * phiRow i) := by
    intro i; rw [rowRatio_def, phiRow, Fin.sum_univ_castSucc]
    simp only [U, v, Matrix.of_apply, map_mul, laurentLift_C, laurentLift_X]
    have hsum : ∑ j : Fin m, X i * C (AddMonoidAlgebra.single (0 : Fin m → ℤ)
            (MvPolynomial.X (i, j.castSucc) : R₀)) *
            C (AddMonoidAlgebra.single (Pi.single j (1 : ℤ)) 1) +
          X i * C (AddMonoidAlgebra.single (0 : Fin m → ℤ)
            (MvPolynomial.X (i, Fin.last m) : R₀)) =
        X i * C (∑ j : Fin m, AddMonoidAlgebra.single (colExp j.castSucc)
            (MvPolynomial.X (i, j.castSucc) : R₀) +
          AddMonoidAlgebra.single (colExp (Fin.last m)) (MvPolynomial.X (i, Fin.last m) : R₀)) := by
      rw [map_add, map_sum, mul_add, Finset.mul_sum]; congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_assoc, ← map_mul, AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
        simp [colExp]
      · simp [colExp]
    rw [hsum]; ring
  let M : Matrix (Fin m) (Fin m) (MvPowerSeries (Fin m) A₀) :=
    Matrix.of fun i j ↦
      ((if i = j then 1 else 0) -
        X i * C (AddMonoidAlgebra.single (Pi.single j (1 : ℤ) - Pi.single i (1 : ℤ))
          (MvPolynomial.X (i, j.castSucc)))) *
      Ring.inverse (1 - X i * C (AddMonoidAlgebra.single (-Pi.single i (1 : ℤ)) 1 * phiRow i))
  have hM_det :
      laurentLift (1 - U).det * ∏ i : Fin m, Ring.inverse (1 - rowRatio U v i) = M.det := by
    rw [RingHom.map_det, ← Matrix.det_transpose, ← Matrix.det_transpose M,
      Matrix.det_apply, Matrix.det_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_; rw [smul_mul_assoc]; congr 1
    have hprod_z : ∏ i : Fin m,
        (C (AddMonoidAlgebra.single (Pi.single (σ i) (1 : ℤ) - Pi.single i (1 : ℤ)) (1 : R₀)) :
          MvPowerSeries (Fin m) A₀) = 1 := by
      have hsingle : ∀ s : Finset (Fin m),
          ∏ i ∈ s, (C (AddMonoidAlgebra.single (Pi.single (σ i) (1 : ℤ) - Pi.single i (1 : ℤ))
            (1 : R₀)) : MvPowerSeries (Fin m) A₀) =
          C (AddMonoidAlgebra.single
            (∑ i ∈ s, (Pi.single (σ i) (1 : ℤ) - Pi.single i (1 : ℤ))) 1) := fun s ↦ by
        induction s using Finset.induction with
        | empty => simp [← AddMonoidAlgebra.one_def]
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, ← map_mul,
            AddMonoidAlgebra.single_mul_single, one_mul]
      rw [hsingle, Finset.sum_sub_distrib,
        Equiv.sum_comp σ (fun i : Fin m ↦ (Pi.single i (1 : ℤ) : Fin m → ℤ)), sub_self,
        ← AddMonoidAlgebra.one_def, map_one]
    have hrow_eq : ∀ i : Fin m,
        C (AddMonoidAlgebra.single (Pi.single (σ i) (1 : ℤ) - Pi.single i (1 : ℤ)) (1 : R₀)) *
          (laurentLift.mapMatrix (1 - U))ᵀ (σ i) i * Ring.inverse (1 - rowRatio U v i) =
        Mᵀ (σ i) i := fun i ↦ by
      simp only [M, Matrix.transpose_apply, Matrix.of_apply, RingHom.mapMatrix_apply,
        Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply, map_sub, hrr i]
      congr 1
      by_cases hi : i = σ i
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hi).elim, ite_eq_left_iff.mpr fun h ↦ (h hi).elim,
          ← hi, sub_self, ← AddMonoidAlgebra.one_def, map_one, one_mul]
        simp only [U, Matrix.of_apply, map_one, map_mul, laurentLift_X, laurentLift_C]
      · rw [ite_eq_right_iff.mpr fun h ↦ (hi h).elim, ite_eq_right_iff.mpr fun h ↦ (hi h).elim,
          map_zero, zero_sub, zero_sub, mul_neg, neg_inj]
        simp only [U, Matrix.of_apply, map_mul, laurentLift_C, laurentLift_X]
        calc _ = X i * (C (AddMonoidAlgebra.single
                (Pi.single (σ i) (1 : ℤ) - Pi.single i (1 : ℤ)) (1 : R₀)) *
              C (AddMonoidAlgebra.single (0 : Fin m → ℤ)
                (MvPolynomial.X (i, (σ i).castSucc)))) := by ring
          _ = _ := by rw [← map_mul, AddMonoidAlgebra.single_mul_single, add_zero, one_mul]
    calc _ = (∏ i : Fin m, C (AddMonoidAlgebra.single
              (Pi.single (σ i) (1 : ℤ) - Pi.single i (1 : ℤ)) (1 : R₀))) *
            (∏ i : Fin m, (laurentLift.mapMatrix (1 - U))ᵀ (σ i) i) *
          ∏ i : Fin m, Ring.inverse (1 - rowRatio U v i) := by rw [hprod_z, one_mul]
      _ = ∏ i : Fin m, (C (AddMonoidAlgebra.single
              (Pi.single (σ i) (1 : ℤ) - Pi.single i (1 : ℤ)) (1 : R₀)) *
            (laurentLift.mapMatrix (1 - U))ᵀ (σ i) i *
            Ring.inverse (1 - rowRatio U v i)) := by
          rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      _ = ∏ i : Fin m, Mᵀ (σ i) i := Finset.prod_congr rfl fun i _ ↦ hrow_eq i
  have hM_var : ∀ i j, DependsOnlyOnVar i (M i j) := fun i j μ ⟨l, hli, hl0⟩ ↦ by
    simp only [M, Matrix.of_apply, sub_mul, map_sub]
    have h1 : coeff μ ((if i = j then (1 : MvPowerSeries (Fin m) A₀) else 0) *
        Ring.inverse (1 - X i * C (AddMonoidAlgebra.single (-Pi.single i (1 : ℤ)) 1 * phiRow i))) =
        0 := by
      split_ifs
      · rw [one_mul, coeff_ringInverse_one_sub_X_mul_C]
        exact ite_eq_right_iff.mpr fun heq ↦
          False.elim (hl0 (by rw [heq, Finsupp.single_eq_of_ne hli]))
      · simp
    have h2 : coeff μ (X i *
        C (AddMonoidAlgebra.single ((Pi.single j (1 : ℤ) : Fin m → ℤ) - Pi.single i (1 : ℤ))
          (MvPolynomial.X (i, j.castSucc) : R₀)) *
        Ring.inverse ((1 : MvPowerSeries (Fin m) A₀) -
          X i * C (AddMonoidAlgebra.single (-Pi.single i (1 : ℤ)) 1 * phiRow i))) = 0 := by
      rw [mul_assoc, coeff_mul]; refine Finset.sum_eq_zero fun p hp ↦ ?_
      rw [Finset.mem_antidiagonal] at hp
      by_cases hp1 : p.1 = Finsupp.single i 1
      · have hp2 : p.2 l ≠ 0 := by
          have h := congrArg (fun g : Fin m →₀ ℕ ↦ g l) hp
          rw [FunLike.coe_add, Pi.add_apply, hp1, Finsupp.single_eq_of_ne hli, zero_add] at h
          rwa [h]
        rw [coeff_C_mul, coeff_ringInverse_one_sub_X_mul_C,
          ite_eq_right_iff.mpr fun heq ↦
            False.elim (hp2 (by rw [heq, Finsupp.single_eq_of_ne hli])),
          mul_zero, mul_zero]
      · rw [X, coeff_monomial, ite_eq_right_iff.mpr fun h ↦ (hp1 h).elim, zero_mul]
    rw [h1, h2, sub_zero]
  have hRow_M : ∀ i j n, RowOnly i (coeff (Finsupp.single i n) (M i j)) := fun i j n i' hne l ↦ by
    have hphi : mapLaurent (MvPolynomial.pderiv (R := K) (i', l)).toLinearMap (phiRow i) = 0 := by
      rw [phiRow, map_sum]; refine Finset.sum_eq_zero fun l' _ ↦ ?_; rw [mapLaurent_single]
      change AddMonoidAlgebra.single _ (MvPolynomial.pderiv (i', l) (MvPolynomial.X (i, l'))) = 0
      rw [MvPolynomial.pderiv_X_of_ne (by simp [hne.symm]), AddMonoidAlgebra.single_zero]
    have hpow0 : ∀ t : ℕ, mapLaurent (MvPolynomial.pderiv (R := K) (i', l)).toLinearMap
        ((AddMonoidAlgebra.single (-Pi.single i (1 : ℤ)) 1 * phiRow i) ^ t) = 0 := fun t ↦ by
      have hbase : mapLaurent (MvPolynomial.pderiv (R := K) (i', l)).toLinearMap
          (AddMonoidAlgebra.single (-Pi.single i (1 : ℤ)) 1 * phiRow i) = 0 := by
        rw [mapLaurent_derivation_mul, mapLaurent_single]
        change AddMonoidAlgebra.single _ (MvPolynomial.pderiv (i', l) 1) * _ + _ * _ = 0
        rw [Derivation.map_one_eq_zero, AddMonoidAlgebra.single_zero, zero_mul, zero_add, hphi,
          mul_zero]
      induction t with
      | zero =>
        rw [pow_zero, AddMonoidAlgebra.one_def, mapLaurent_single]
        change AddMonoidAlgebra.single 0 (MvPolynomial.pderiv (i', l) 1) = 0
        rw [Derivation.map_one_eq_zero, AddMonoidAlgebra.single_zero]
      | succ t iht =>
        rw [pow_succ, mapLaurent_derivation_mul, iht, hbase, zero_mul, mul_zero, add_zero]
    simp only [M, Matrix.of_apply, sub_mul, map_sub]
    rw [show mapLaurent (MvPolynomial.pderiv (R := K) (i', l)).toLinearMap
        (coeff (Finsupp.single i n) ((if i = j then (1 : MvPowerSeries (Fin m) A₀) else 0) *
          Ring.inverse (1 - X i *
            C (AddMonoidAlgebra.single (-Pi.single i (1 : ℤ)) 1 * phiRow i)))) =
        0 by
          split_ifs
          · rw [one_mul, coeff_ringInverse_one_sub_X_mul_C]; simp [hpow0]
          · simp,
      zero_sub, neg_eq_zero]
    rw [mul_assoc, coeff_mul, map_sum]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    by_cases hp1 : p.1 = Finsupp.single i 1
    · rw [hp1, coeff_X, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, one_mul, coeff_C_mul,
        coeff_ringInverse_one_sub_X_mul_C]
      split_ifs
      · rw [mapLaurent_derivation_mul, hpow0, mul_zero, add_zero, mapLaurent_single]
        change AddMonoidAlgebra.single _ (MvPolynomial.pderiv (i', l)
          (MvPolynomial.X (i, j.castSucc))) * _ = 0
        rw [MvPolynomial.pderiv_X_of_ne (by simp [hne.symm]), AddMonoidAlgebra.single_zero,
          zero_mul]
      · simp
    · rw [X, coeff_monomial, ite_eq_right_iff.mpr fun h ↦ (hp1 h).elim, zero_mul, map_zero]
  let B : Matrix (Fin m) (Fin m) (PowerSeries A_K) :=
    Matrix.of fun i j ↦
      ((if i = j then (1 : PowerSeries A_K) else 0) -
        PowerSeries.X * PowerSeries.C ((k : K)⁻¹ •
          (AddMonoidAlgebra.single (Pi.single j (1 : ℤ) - k • Pi.single i (1 : ℤ)) 1 *
            mvPolyToLaurent (MvPolynomial.pderiv j (G i))))) *
      Ring.inverse (1 - PowerSeries.X * PowerSeries.C
        (mvPolyToLaurent (G i) * AddMonoidAlgebra.single (-(k • Pi.single i (1 : ℤ))) 1))
  let ev0 : R₀ →ₐ[K] K := MvPolynomial.aeval (R := K) (0 : Fin m × Fin (m + 1) → K)
  have hLHS_nu : ∀ ν : Fin m → ℕ,
      (∏ i : Fin m, ((ν i * k).factorial : K)⁻¹) •
        MvPolynomial.eval 0
          ((Finset.univ.noncommProd (fun i : Fin m ↦ (rowDiffOp i (F i)) ^ (ν i))
              (fun _ _ _ _ _ ↦ (rowDiffOp_comm _ _ _ _).pow_pow _ _))
            (coeff (Finsupp.equivFunOnFinite.symm fun i ↦ ν i * k)
              (∏ j : Fin m, (((1 - U)⁻¹ *ᵥ v) j) ^ (a j)))) =
      (AddMonoidAlgebra.single (fun i : Fin m ↦ (a i : ℤ)) (1 : K) *
        ∑ σ : Equiv.Perm (Fin m), Equiv.Perm.sign σ •
          ∏ i : Fin m, PowerSeries.coeff (ν i) (B i (σ i))).coeff 0 := fun ν ↦ by
    rw [affineLagrangeInversion U v hU0 hv0 a, mul_assoc, hM_det, coeff_mvSeriesLaurentConstCoeff]
    let μ : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i ↦ ν i * k
    let T := Finset.univ.noncommProd (fun i : Fin m ↦ (rowDiffOp i (F i)) ^ (ν i))
      (fun _ _ _ _ _ ↦ (rowDiffOp_comm _ _ _ _).pow_pow _ _)
    have hcomm0 : MvPolynomial.eval (R := K) 0 (T ((coeff μ (C (AddMonoidAlgebra.single
        (fun i ↦ (a i : ℤ)) (1 : R₀)) * M.det)).coeff 0)) =
      (mapLaurent ev0.toLinearMap
        (mapLaurent T (coeff μ (C (AddMonoidAlgebra.single
          (fun i ↦ (a i : ℤ)) (1 : R₀)) * M.det)))).coeff 0 := by
      rw [coeff_mapLaurent, coeff_mapLaurent]; rfl
    rw [hcomm0]
    have hcoeff_det :
        coeff μ (C (AddMonoidAlgebra.single (fun i ↦ (a i : ℤ)) (1 : R₀)) * M.det) =
        laurentC (AddMonoidAlgebra.single (fun i ↦ (a i : ℤ)) 1) *
          ∑ σ : Equiv.Perm (Fin m), Equiv.Perm.sign σ •
            ∏ i : Fin m, coeff (Finsupp.single i (ν i * k)) (M i (σ i)) := by
      rw [← Matrix.det_transpose M, coeff_C_mul, Matrix.det_apply, map_sum]; congr 1
      · simp [laurentC, mapLaurent_single]
      · refine Finset.sum_congr rfl fun σ _ ↦ ?_; rw [Units.smul_def, Units.smul_def, map_zsmul]
        congr 1; simp only [Matrix.transpose_apply]
        rw [coeff_prod_of_dependsOnlyOnVar (fun i ↦ M i (σ i)) (fun i ↦ hM_var i (σ i))
          Finset.univ μ (fun _ _ ↦ Finset.mem_univ _)]
        exact Finset.prod_congr rfl fun i _ ↦ by simp [μ]
    have hT_eq : T = Finset.univ.noncommProd (fun i : Fin m ↦ rowDiffOp i (F i ^ (ν i)))
        (rowDiffOp_pairwise (fun i ↦ F i ^ (ν i)) Finset.univ) :=
      Finset.noncommProd_congr rfl (fun i _ ↦ rowDiffOp_pow i (F i) (ν i)) _
    have hT_const : ∀ (c : A_K) (H : A₀),
        mapLaurent T (laurentC c * H) = laurentC c * mapLaurent T H := fun c H ↦ by
      rw [hT_eq]
      have hcr : ∀ (s : Finset (Fin m)) (H : A₀),
          mapLaurent (s.noncommProd (fun i ↦ rowDiffOp i (F i ^ (ν i)))
            (rowDiffOp_pairwise (fun i ↦ F i ^ (ν i)) s)) (laurentC c * H) =
          laurentC c * mapLaurent (s.noncommProd (fun i ↦ rowDiffOp i (F i ^ (ν i)))
            (rowDiffOp_pairwise (fun i ↦ F i ^ (ν i)) s)) H := fun s ↦ by
        induction s using Finset.induction with
        | empty => intro H; rw [Finset.noncommProd_empty, mapLaurent_one, mapLaurent_one]
        | insert b s hb ihs =>
          intro H; rw [Finset.noncommProd_insert_of_notMem s b _ _ hb]
          change mapLaurent ((rowDiffOp b (F b ^ (ν b))).comp _) _ = _
          rw [mapLaurent_comp, ihs, mapLaurent_rowDiffOp_mul_of_pderiv_zero b _
            (fun l ↦ mapLaurent_pderiv_laurentC (b, l) c), ← mapLaurent_comp]; rfl
      exact hcr Finset.univ H
    rw [hcoeff_det, hT_const, mapLaurent_algHom_mul ev0,
      show mapLaurent ev0.toLinearMap (laurentC (AddMonoidAlgebra.single (fun i ↦ (a i : ℤ)) 1)) =
        AddMonoidAlgebra.single (fun i ↦ (a i : ℤ)) 1 by
          apply AddMonoidAlgebra.ext; ext e
          rw [coeff_mapLaurent, laurentC, coeff_mapLaurent]; exact AlgHom.commutes ev0 _,
      show (∏ i : Fin m, ((ν i * k).factorial : K)⁻¹) •
        (AddMonoidAlgebra.single (fun i ↦ (a i : ℤ)) (1 : K) * _).coeff 0 =
        (AddMonoidAlgebra.single (fun i ↦ (a i : ℤ)) (1 : K) *
          ((∏ i : Fin m, ((ν i * k).factorial : K)⁻¹) • _)).coeff 0 by
            rw [mul_smul_comm, AddMonoidAlgebra.coeff_smul]; rfl]
    congr 2; rw [map_sum, map_sum, Finset.smul_sum]; congr 1
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, Units.smul_def, map_zsmul, map_zsmul, smul_comm]; congr 1
    rw [hT_eq, mapLaurent_prod_rowDiffOp_of_rowOnly (fun i ↦ F i ^ (ν i))
        (fun i ↦ coeff (Finsupp.single i (ν i * k)) (M i (σ i)))
        (fun i ↦ hRow_M i (σ i) (ν i * k)) Finset.univ,
      mapLaurent_algHom_prod ev0]
    have hps : ∀ (s : Finset (Fin m)) (c : Fin m → K) (f : Fin m → A_K),
        (∏ i ∈ s, c i) • ∏ i ∈ s, f i = ∏ i ∈ s, c i • f i := fun s c f ↦ by
      induction s using Finset.induction with
      | empty => simp
      | insert x s hx ih =>
        rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.prod_insert hx,
          ← smul_mul_smul_comm, ih]
    rw [hps]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [← rowDiffOp_pow]; exact single_row_eval hk (F i) (hF i) i (σ i) (ν i)
  simp_rw [hLHS_nu]; rw [coeff_powerSeriesLaurentConstCoeff]
  have hB_det :
      (Matrix.of fun i j : Fin m ↦
        (if i = j then (1 : PowerSeries A_K) else 0) -
          PowerSeries.X * PowerSeries.C ((k : K)⁻¹ •
            (AddMonoidAlgebra.single (Pi.single j (1 : ℤ) - k • Pi.single i (1 : ℤ)) 1 *
              mvPolyToLaurent (MvPolynomial.pderiv j (G i))))).det *
      ∏ i : Fin m, Ring.inverse (1 - PowerSeries.X * PowerSeries.C
        (mvPolyToLaurent (G i) * AddMonoidAlgebra.single (-(k • Pi.single i (1 : ℤ))) 1)) =
      B.det := by
    rw [← Matrix.det_transpose, ← Matrix.det_transpose B, Matrix.det_apply, Matrix.det_apply,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun σ _ ↦ by
      rw [smul_mul_assoc, ← Finset.prod_mul_distrib]; rfl
  rw [mul_assoc, hB_det, PowerSeries.coeff_C_mul, ← Matrix.det_transpose B, Matrix.det_apply,
    map_sum, Finset.mul_sum, AddMonoidAlgebra.coeff_sum, finsupp_sum_apply]
  have hswap :
      ∑ ν ∈ Finset.Nat.antidiagonalTuple m d,
        (AddMonoidAlgebra.single (fun i : Fin m ↦ (a i : ℤ)) (1 : K) *
          ∑ σ : Equiv.Perm (Fin m), Equiv.Perm.sign σ •
            ∏ i : Fin m, PowerSeries.coeff (ν i) (B i (σ i))).coeff 0 =
      ∑ σ : Equiv.Perm (Fin m),
        (AddMonoidAlgebra.single (fun i : Fin m ↦ (a i : ℤ)) (1 : K) *
          Equiv.Perm.sign σ •
            ∑ ν ∈ Finset.Nat.antidiagonalTuple m d,
              ∏ i : Fin m, PowerSeries.coeff (ν i) (B i (σ i))).coeff 0 := by
    have h1 : ∀ ν : Fin m → ℕ,
        (AddMonoidAlgebra.single (fun i : Fin m ↦ (a i : ℤ)) (1 : K) *
          ∑ σ : Equiv.Perm (Fin m), Equiv.Perm.sign σ •
            ∏ i : Fin m, PowerSeries.coeff (ν i) (B i (σ i))).coeff 0 =
        ∑ σ : Equiv.Perm (Fin m), (AddMonoidAlgebra.single (fun i : Fin m ↦ (a i : ℤ)) (1 : K) *
            Equiv.Perm.sign σ • ∏ i : Fin m, PowerSeries.coeff (ν i) (B i (σ i))).coeff 0 :=
      fun ν ↦ by rw [Finset.mul_sum, AddMonoidAlgebra.coeff_sum, finsupp_sum_apply]
    simp_rw [h1]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Finset.smul_sum, Finset.mul_sum, AddMonoidAlgebra.coeff_sum, finsupp_sum_apply]
  rw [hswap]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Units.smul_def, Units.smul_def, map_zsmul]; congr 4; rw [PowerSeries.coeff_prod]
  refine Finset.sum_bij (fun ν _ ↦ Finsupp.equivFunOnFinite.symm ν) ?_ ?_ ?_ (fun ν _ ↦ ?_)
  · intro ν hν; rw [Finset.Nat.mem_antidiagonalTuple] at hν; rw [Finset.mem_finsuppAntidiag]
    exact ⟨by simpa [Finsupp.sum_fintype] using hν, fun _ _ ↦ Finset.mem_univ _⟩
  · intro _ _ _ _ heq; exact Finsupp.equivFunOnFinite.symm.injective heq
  · intro l hl; rw [Finset.mem_finsuppAntidiag] at hl
    refine ⟨Finsupp.equivFunOnFinite l, ?_, by simp⟩
    rw [Finset.Nat.mem_antidiagonalTuple]; simpa [Finsupp.sum_fintype] using hl.1
  · exact Finset.prod_congr rfl fun i _ ↦ by simp [Matrix.transpose_apply]

end MvPowerSeries
