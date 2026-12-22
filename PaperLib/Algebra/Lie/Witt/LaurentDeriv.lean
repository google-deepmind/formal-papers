module

public import Mathlib.Algebra.Lie.Solvable
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.RingTheory.Derivation.Lie
public import TauCeti.Algebra.Lie.Matrix.Single
public import TauCeti.Algebra.Lie.Quotient

/-!
# Multivariate Witt Derivations on Laurent Polynomial Algebras

Let $A = K[t_1^{\pm 1}, \dots, t_n^{\pm 1}]$ be `AddMonoidAlgebra K (Fin n → ℤ)` over a commutative
ring `K`. This module develops `A`, its derivation Lie algebra $\mathrm{Der}_K(A)$ (the torus Witt
algebra $W_n$), its Cartan subalgebra, and its augmentation filtration at $(1, \dots, 1)$.

## Main declarations

* `AddMonoidAlgebra.evalOneAlgHom`, `AddMonoidAlgebra.augIdealAtOne`,
  `AddMonoidAlgebra.augIdealAtOne_eq_span`, `AddMonoidAlgebra.augIdealAtOne_isMaximal`,
  `AddMonoidAlgebra.laurentOneAlgEquiv`.
* `Derivation.eulerDeriv`, `Derivation.wittDeriv`, `Derivation.wittBasisDeriv`,
  `Derivation.lie_wittDeriv`, `Derivation.lie_wittBasisDeriv`, `Derivation.wittDerivBasis`,
  `Derivation.wittCartan`, `Derivation.instIsLieAbelian_wittCartan`,
  `Derivation.mem_wittCartan_iff`, `Derivation.derivedSeries_witt_eq_top`.
* `Derivation.wittDerivOne`, `Derivation.lie_wittDerivOne`,
  `Derivation.lie_pow_sub_one_mul_single_smul_wittBasisDeriv`,
  `Derivation.lie_sub_one_smul_wittDerivOne`, `Derivation.lie_pow_sub_one_smul_wittDerivOne`.
* `Derivation.augIdealDerivSubalgebra`, `Derivation.augIdealDerivIdeal`,
  `Derivation.lie_augIdealDerivIdeal_le`, `Derivation.augIdealDerivIdeal_two_le_derivedSeries`,
  `Derivation.augIdealDerivToMatrix`, `Derivation.augIdealDerivToMatrix_apply_wittDeriv_sub`,
  `Derivation.augIdealDerivToMatrix_surjective`, `Derivation.mem_ker_augIdealDerivToMatrix_iff`,
  `Derivation.augIdealDerivQuotEquivMatrix`.

## References

* N. Jacobson, *Lie Algebras*, Interscience, 1962.
* S. Eswara Rao, *J. Algebra* **182** (1996), 401--421.
* Y. Billig and V. Futorny, *J. Reine Angew. Math.* **720** (2016), 199--216.
* Priyanshu Chakraborty, S. Eswara Rao, *Partial classification of irreducible modules for
  loop-Witt algebras*, arXiv:2105.03722 (2021) (source licensed under CC0 1.0).
-/

public section

attribute [local instance 100] LieRing.ofAssociativeRing
private abbrev LAlg (K : Type*) (n : ℕ) [CommSemiring K] := AddMonoidAlgebra K (Fin n → ℤ)

private abbrev WDer (K : Type*) (n : ℕ) [CommRing K] :=
  Derivation K (AddMonoidAlgebra K (Fin n → ℤ)) (AddMonoidAlgebra K (Fin n → ℤ))

private abbrev eVec {n : ℕ} (i : Fin n) : Fin n → ℤ := Pi.single i 1

namespace AddMonoidAlgebra
variable {K : Type*} {n : ℕ}
/-- Evaluation at $(1, \dots, 1)$ on `AddMonoidAlgebra K (Fin n → ℤ)`, mapping `single r c` to `c`.
-/
noncomputable def evalOneAlgHom (K : Type*) (n : ℕ) [CommSemiring K] :
    AddMonoidAlgebra K (Fin n → ℤ) →ₐ[K] K := lift K K (Fin n → ℤ) 1

@[simp] theorem evalOneAlgHom_single [CommSemiring K] (r : Fin n → ℤ) (c : K) :
    evalOneAlgHom K n (single r c) = c := by simp [evalOneAlgHom]

/-- Evaluation at $(1, \dots, 1)$ is surjective for every `n`. -/
theorem evalOneAlgHom_surjective (K : Type*) (n : ℕ) [CommSemiring K] :
    Function.Surjective (evalOneAlgHom K n) := fun c ↦ ⟨single 0 c, evalOneAlgHom_single 0 c⟩

/-- The augmentation ideal $\mathfrak{m} = \ker(\mathrm{eval}_1)$ of Laurent polynomials vanishing
at $(1, \dots, 1)$. -/
noncomputable def augIdealAtOne (K : Type*) (n : ℕ) [CommRing K] :
    Ideal (AddMonoidAlgebra K (Fin n → ℤ)) := RingHom.ker (evalOneAlgHom K n).toRingHom

@[simp] theorem mem_augIdealAtOne_iff [CommRing K] {f : AddMonoidAlgebra K (Fin n → ℤ)} :
    f ∈ augIdealAtOne K n ↔ evalOneAlgHom K n f = 0 := Iff.rfl

/-- Every difference $t^r - 1$ belongs to the augmentation ideal at $1$. -/
theorem single_sub_one_mem_augIdealAtOne [CommRing K] (r : Fin n → ℤ) :
    single r (1 : K) - 1 ∈ augIdealAtOne K n := by simp [mem_augIdealAtOne_iff]

private theorem mem_span_single_sub_one_of_mem_augIdealAtOne [CommRing K]
    {f : LAlg K n} (hf : f ∈ augIdealAtOne K n) :
    f ∈ Submodule.span K (Set.range fun r : Fin n → ℤ ↦ single r (1 : K) - 1) := by
  have hdecomp : ∀ g : LAlg K n, g - algebraMap K _ (evalOneAlgHom K n g) ∈
      Submodule.span K (Set.range fun r : Fin n → ℤ ↦ single r (1 : K) - 1) := fun g ↦ by
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy =>
      rw [show x + y - algebraMap K _ (evalOneAlgHom K n (x + y)) =
        (x - algebraMap K _ (evalOneAlgHom K n x)) + (y - algebraMap K _ (evalOneAlgHom K n y)) by
          simp only [map_add]; abel]
      exact Submodule.add_mem _ hx hy
    | single r c =>
      rw [evalOneAlgHom_single, Algebra.algebraMap_eq_smul_one, show single r c - c • (1 : LAlg K n)
        = c • (single r 1 - 1) by rw [smul_sub, smul_single, smul_eq_mul, mul_one]]
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨r, rfl⟩)
  rw [mem_augIdealAtOne_iff] at hf; simpa [hf] using hdecomp f

private theorem single_sub_one_taylor [CommRing K] (r : Fin n → ℤ) :
    single r (1 : K) - 1 ∈ Ideal.span (Set.range fun i : Fin n ↦ single (eVec i) (1 : K) - 1) ∧
    single r (1 : K) - 1 - ∑ j : Fin n, (r j : K) • (single (eVec j) (1 : K) - 1) ∈
      augIdealAtOne K n ^ 2 := by
  let J : Ideal (LAlg K n) := Ideal.span (Set.range fun i : Fin n ↦ single (eVec i) (1 : K) - 1)
  let ψ : (Fin n → ℤ) → LAlg K n := fun s ↦
    single s (1 : K) - 1 - ∑ j : Fin n, (s j : K) • (single (eVec j) (1 : K) - 1)
  have hψ_add : ∀ a b, ψ (a + b) = ψ a + ψ b + (single a 1 - 1) * (single b 1 - 1) := fun a b ↦ by
    simp only [ψ, Pi.add_apply, Int.cast_add, add_smul, Finset.sum_add_distrib, sub_mul, mul_sub,
      single_mul_single, mul_one, one_mul]; abel
  have hprod : ∀ a b, (single a (1 : K) - 1) * (single b 1 - 1) ∈ augIdealAtOne K n ^ 2 :=
    fun a b ↦ by
      rw [sq]; exact Ideal.mul_mem_mul (single_sub_one_mem_augIdealAtOne a)
        (single_sub_one_mem_augIdealAtOne b)
  let H : AddSubgroup (Fin n → ℤ) :=
    { carrier := {s | single s (1 : K) - 1 ∈ J ∧ ψ s ∈ augIdealAtOne K n ^ 2}
      zero_mem' := by
        change single 0 (1 : K) - 1 ∈ J ∧ ψ 0 ∈ augIdealAtOne K n ^ 2; simp [ψ, ← one_def]
      add_mem' := fun {a b} ⟨haJ, ha2⟩ ⟨hbJ, hb2⟩ ↦
        ⟨by rw [show single (a + b) (1 : K) - 1 = single a 1 * (single b 1 - 1) + (single a 1 - 1)
              by rw [mul_sub, single_mul_single, mul_one, mul_one, sub_add_sub_cancel]]
            exact J.add_mem (J.mul_mem_left _ hbJ) haJ,
          by rw [hψ_add]; exact Ideal.add_mem _ (Ideal.add_mem _ ha2 hb2) (hprod a b)⟩
      neg_mem' := fun {a} ⟨haJ, ha2⟩ ↦
        ⟨by rw [show single (-a) (1 : K) - 1 = -(single (-a) 1 * (single a 1 - 1)) by
              rw [mul_sub, single_mul_single, neg_add_cancel, mul_one, mul_one, ← one_def, neg_sub]]
            exact J.neg_mem (J.mul_mem_left _ haJ),
          by rw [eq_neg_of_add_eq_zero_right (a := ψ a + (single a 1 - 1) * (single (-a) 1 - 1))
               (b := ψ (-a)) (by
                 rw [add_right_comm, ← hψ_add]; simp [ψ, add_neg_cancel, ← one_def])]
             exact Submodule.neg_mem _ (Ideal.add_mem _ ha2 (hprod a (-a)))⟩ }
  change r ∈ H
  rw [show r = ∑ i : Fin n, r i • eVec i by ext j; simp [eVec, Finset.sum_apply, Pi.single_apply]]
  refine AddSubgroup.sum_mem H fun i _ ↦ AddSubgroup.zsmul_mem H ⟨Ideal.subset_span ⟨i, rfl⟩, ?_⟩ _
  have h0 : ψ (eVec i) = 0 := by
    dsimp only [ψ]
    rw [Fintype.sum_eq_single i fun j hj ↦ by simp [eVec, Pi.single_eq_of_ne hj]]; simp [eVec]
  rw [h0]; exact Ideal.zero_mem _

/-- The augmentation ideal $\mathfrak{m}$ at $(1, \dots, 1)$ is generated by $\{t_i - 1\}$. -/
theorem augIdealAtOne_eq_span (K : Type*) (n : ℕ) [CommRing K] :
    augIdealAtOne K n =
      Ideal.span (Set.range fun i : Fin n ↦ single (Pi.single i 1 : Fin n → ℤ) (1 : K) - 1) := by
  refine le_antisymm (fun _ hf ↦ (Submodule.span_le (p := (Ideal.span _).restrictScalars K)).mpr
    (by rintro _ ⟨r, rfl⟩; exact (single_sub_one_taylor r).1)
    (mem_span_single_sub_one_of_mem_augIdealAtOne hf)) (Ideal.span_le.mpr ?_)
  rintro _ ⟨i, rfl⟩; exact single_sub_one_mem_augIdealAtOne _

/-- Over a field `K`, the augmentation ideal `augIdealAtOne K n` at $(1, \dots, 1)$ is maximal. -/
theorem augIdealAtOne_isMaximal (K : Type*) (n : ℕ) [Field K] :
    (augIdealAtOne K n).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective (evalOneAlgHom K n).toRingHom (evalOneAlgHom_surjective K n)

/-- Canonical `K`-algebra equivalence `AddMonoidAlgebra K (Fin 1 → ℤ) ≃ₐ[K] LaurentPolynomial K`. -/
noncomputable def laurentOneAlgEquiv (K : Type*) [CommSemiring K] :
    AddMonoidAlgebra K (Fin 1 → ℤ) ≃ₐ[K] LaurentPolynomial K :=
  domCongr K K (AddEquiv.funUnique (Fin 1) ℤ)

@[simp] theorem laurentOneAlgEquiv_single [CommSemiring K] (r : Fin 1 → ℤ) (c : K) :
    laurentOneAlgEquiv K (single r c) = LaurentPolynomial.C c * LaurentPolynomial.T (r 0) := by
  change domCongr K K (AddEquiv.funUnique (Fin 1) ℤ) (single r c) = _
  rw [domCongr_single]; exact LaurentPolynomial.single_eq_C_mul_T c (r 0)

@[simp] theorem laurentOneAlgEquiv_symm_T [CommSemiring K] (m : ℤ) :
    (laurentOneAlgEquiv K).symm (LaurentPolynomial.T m) = single (fun _ ↦ m) (1 : K) :=
  domCongr_single _ m 1

@[simp] theorem laurentOneAlgEquiv_symm_C [CommSemiring K] (c : K) :
    (laurentOneAlgEquiv K).symm (LaurentPolynomial.C c) = single 0 c := domCongr_single _ 0 c

end AddMonoidAlgebra

namespace Derivation

section WittDefs
variable {K : Type*} {n : ℕ} [CommRing K]
private noncomputable def eulerLinearMap (u : Fin n → K) : LAlg K n →ₗ[K] LAlg K n :=
  (Finsupp.lsum K fun s : Fin n → ℤ ↦
    (u ⬝ᵥ fun i ↦ (s i : K)) • AddMonoidAlgebra.lsingle (R := K) s).comp
      (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap

/-- The Euler derivation $\sum_{i=1}^n u_i t_i \frac{\partial}{\partial t_i}$ on `AddMonoidAlgebra K
(Fin n → ℤ)`. -/
noncomputable def eulerDeriv (u : Fin n → K) :
    Derivation K (AddMonoidAlgebra K (Fin n → ℤ)) (AddMonoidAlgebra K (Fin n → ℤ)) :=
  mk' (eulerLinearMap u) fun a b ↦ by
    induction a using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ hx hy => simp only [add_mul, map_add, hx, hy, add_smul, smul_add]; abel
    | single r c₁ =>
      induction b using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add _ _ hx hy => simp only [mul_add, map_add, hx, hy, add_smul, smul_add]; abel
      | single s c₂ =>
        have hcast : (fun i : Fin n ↦ ((r + s) i : K)) =
            (fun i ↦ (r i : K)) + fun i ↦ (s i : K) := by ext i; simp
        simp only [eulerLinearMap, AddMonoidAlgebra.single_mul_single, LinearMap.comp_apply,
          LinearEquiv.coe_toLinearMap, AddMonoidAlgebra.coeffLinearEquiv_apply,
          AddMonoidAlgebra.coeff_single, Finsupp.lsum_single, LinearMap.smul_apply,
          AddMonoidAlgebra.lsingle_apply, hcast, dotProduct_add, smul_eq_mul,
          AddMonoidAlgebra.smul_single]
        ext m; simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single,
          FunLike.coe_add, Pi.add_apply, Finsupp.single_apply, add_comm s r]; split_ifs <;> ring

@[simp] theorem eulerDeriv_apply_single (u : Fin n → K) (s : Fin n → ℤ) (c : K) :
    eulerDeriv u (AddMonoidAlgebra.single s c) =
      (u ⬝ᵥ fun i ↦ (s i : K)) • AddMonoidAlgebra.single s c := by simp [eulerDeriv, eulerLinearMap]

private theorem deriv_ext_single {D₁ D₂ : WDer K n}
    (h : ∀ (s : Fin n → ℤ) (c : K),
      D₁ (AddMonoidAlgebra.single s c) = D₂ (AddMonoidAlgebra.single s c)) : D₁ = D₂ :=
  Derivation.ext fun f ↦ by
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ hx hy => simp [hx, hy]
    | single s c => exact h s c

@[simp] theorem eulerDeriv_zero : eulerDeriv (0 : Fin n → K) = 0 :=
  deriv_ext_single fun _ _ ↦ by simp

@[simp] theorem eulerDeriv_add (u v : Fin n → K) :
    eulerDeriv (u + v) = eulerDeriv u + eulerDeriv v :=
  deriv_ext_single fun _ _ ↦ by simp [add_dotProduct, add_smul]

@[simp] theorem eulerDeriv_smul (a : K) (u : Fin n → K) : eulerDeriv (a • u) = a • eulerDeriv u :=
  deriv_ext_single fun _ _ ↦ by simp [smul_dotProduct, mul_smul]

@[simp] theorem lie_eulerDeriv (u v : Fin n → K) : ⁅eulerDeriv u, eulerDeriv v⁆ = 0 :=
  deriv_ext_single fun _ _ ↦ by
    simp only [commutator_apply, map_smul, eulerDeriv_apply_single, smul_smul, zero_apply]
    rw [mul_comm]; exact sub_self _

/-- The Witt derivation $D(u, r) = t^r \sum_{i=1}^n u_i t_i \frac{\partial}{\partial t_i}$. -/
noncomputable def wittDeriv (u : Fin n → K) (r : Fin n → ℤ) :
    Derivation K (AddMonoidAlgebra K (Fin n → ℤ)) (AddMonoidAlgebra K (Fin n → ℤ)) :=
  AddMonoidAlgebra.single r (1 : K) • eulerDeriv u

theorem wittDeriv_def (u : Fin n → K) (r : Fin n → ℤ) :
    wittDeriv u r = AddMonoidAlgebra.single r (1 : K) • eulerDeriv u := (rfl)

/-- The standard coordinate Witt derivation $D^i(r) = t^r t_i \frac{\partial}{\partial t_i}$. -/
noncomputable def wittBasisDeriv (i : Fin n) (r : Fin n → ℤ) :
    Derivation K (AddMonoidAlgebra K (Fin n → ℤ)) (AddMonoidAlgebra K (Fin n → ℤ)) :=
  wittDeriv (Pi.single i (1 : K)) r

theorem wittBasisDeriv_def (i : Fin n) (r : Fin n → ℤ) :
    wittBasisDeriv (K := K) i r = wittDeriv (Pi.single i (1 : K)) r := (rfl)

@[simp] theorem wittDeriv_apply_single (u : Fin n → K) (r s : Fin n → ℤ) (c : K) :
    wittDeriv u r (AddMonoidAlgebra.single s c) =
      (u ⬝ᵥ fun i ↦ (s i : K)) • AddMonoidAlgebra.single (r + s) c := by
  rw [wittDeriv_def, smul_apply, eulerDeriv_apply_single, smul_eq_mul, mul_smul_comm,
    AddMonoidAlgebra.single_mul_single, one_mul]

@[simp] theorem wittBasisDeriv_apply_single (i : Fin n) (r s : Fin n → ℤ) (c : K) :
    wittBasisDeriv (K := K) i r (AddMonoidAlgebra.single s c) =
      (s i : K) • AddMonoidAlgebra.single (r + s) c := by
  rw [wittBasisDeriv_def, wittDeriv_apply_single, single_dotProduct, one_mul]

@[simp] theorem wittDeriv_zero_left (r : Fin n → ℤ) : wittDeriv (0 : Fin n → K) r = 0 := by
  rw [wittDeriv_def, eulerDeriv_zero, smul_zero]

@[simp] theorem wittDeriv_add_left (u v : Fin n → K) (r : Fin n → ℤ) :
    wittDeriv (u + v) r = wittDeriv u r + wittDeriv v r := by
  rw [wittDeriv_def, eulerDeriv_add, smul_add, ← wittDeriv_def, ← wittDeriv_def]

@[simp] theorem wittDeriv_neg_left (u : Fin n → K) (r : Fin n → ℤ) :
    wittDeriv (-u) r = -wittDeriv u r :=
  eq_neg_of_add_eq_zero_left <| by rw [← wittDeriv_add_left, neg_add_cancel, wittDeriv_zero_left]

theorem wittDeriv_sub_left (u v : Fin n → K) (r : Fin n → ℤ) :
    wittDeriv (u - v) r = wittDeriv u r - wittDeriv v r := by
  rw [sub_eq_add_neg, wittDeriv_add_left, wittDeriv_neg_left, sub_eq_add_neg]

@[simp] theorem wittDeriv_smul_left (a : K) (u : Fin n → K) (r : Fin n → ℤ) :
    wittDeriv (a • u) r = a • wittDeriv u r := by
  rw [wittDeriv_def, eulerDeriv_smul, smul_comm, ← wittDeriv_def]

/-- Decomposition of `wittDeriv u r` in the standard coordinate Witt basis `wittBasisDeriv i r`. -/
theorem wittDeriv_eq_sum (u : Fin n → K) (r : Fin n → ℤ) :
    wittDeriv u r = ∑ i : Fin n, u i • wittBasisDeriv i r := by
  conv_lhs => rw [show u = ∑ i : Fin n, u i • (Pi.single i 1 : Fin n → K) by
    ext j; simp [Finset.sum_apply, Pi.single_apply]]
  have hlin : ∀ s : Finset (Fin n), wittDeriv (∑ i ∈ s, u i • (Pi.single i 1 : Fin n → K)) r =
      ∑ i ∈ s, u i • wittBasisDeriv i r := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons i s _ ih => rw [Finset.sum_cons, Finset.sum_cons, wittDeriv_add_left,
        wittDeriv_smul_left, ← wittBasisDeriv_def, ih]
  exact hlin Finset.univ

@[simp] theorem single_smul_wittDeriv (s : Fin n → ℤ) (c : K) (u : Fin n → K) (r : Fin n → ℤ) :
    AddMonoidAlgebra.single s c • wittDeriv u r = c • wittDeriv u (s + r) := by
  rw [wittDeriv_def, wittDeriv_def, smul_smul, AddMonoidAlgebra.single_mul_single, mul_one,
    show AddMonoidAlgebra.single (s + r) c = c • AddMonoidAlgebra.single (s + r) (1 : K) by
      rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one], smul_assoc]

@[simp] theorem single_smul_wittBasisDeriv (s : Fin n → ℤ) (c : K) (i : Fin n) (r : Fin n → ℤ) :
    AddMonoidAlgebra.single s c • wittBasisDeriv (K := K) i r = c • wittBasisDeriv i (s + r) := by
  rw [wittBasisDeriv_def, single_smul_wittDeriv, ← wittBasisDeriv_def]

private theorem lie_smul_smul {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (f g : A) (D₁ D₂ : Derivation R A A) :
    ⁅f • D₁, g • D₂⁆ = (f * g) • ⁅D₁, D₂⁆ + (f * D₁ g) • D₂ - (g * D₂ f) • D₁ := by
  ext a; simp only [commutator_apply, smul_apply, add_apply, sub_apply, leibniz, smul_eq_mul]; ring

@[simp] theorem lie_wittDeriv (u v : Fin n → K) (r s : Fin n → ℤ) :
    ⁅wittDeriv u r, wittDeriv v s⁆ =
      wittDeriv ((u ⬝ᵥ fun i ↦ (s i : K)) • v - (v ⬝ᵥ fun i ↦ (r i : K)) • u) (r + s) := by
  rw [wittDeriv_def u r, wittDeriv_def v s, lie_smul_smul, lie_eulerDeriv, smul_zero, zero_add,
    eulerDeriv_apply_single, eulerDeriv_apply_single, mul_smul_comm, mul_smul_comm,
    AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, one_mul, add_comm s r,
    smul_assoc, smul_assoc, ← wittDeriv_def, ← wittDeriv_def, ← wittDeriv_smul_left,
    ← wittDeriv_smul_left, ← wittDeriv_sub_left]

@[simp] theorem lie_wittBasisDeriv (i j : Fin n) (r s : Fin n → ℤ) :
    ⁅wittBasisDeriv (K := K) i r, wittBasisDeriv (K := K) j s⁆ =
      (s i : K) • wittBasisDeriv j (r + s) - (r j : K) • wittBasisDeriv i (r + s) := by
  rw [wittBasisDeriv_def, wittBasisDeriv_def, lie_wittDeriv, single_dotProduct, single_dotProduct,
    one_mul, one_mul, wittDeriv_sub_left, wittDeriv_smul_left, wittDeriv_smul_left,
    ← wittBasisDeriv_def, ← wittBasisDeriv_def]

private theorem ext_of_apply_single {D₁ D₂ : WDer K n}
    (h : ∀ i : Fin n, D₁ (AddMonoidAlgebra.single (eVec i) 1) =
      D₂ (AddMonoidAlgebra.single (eVec i) 1)) : D₁ = D₂ := by
  let H : AddSubgroup (Fin n → ℤ) :=
    { carrier := {r | D₁ (AddMonoidAlgebra.single r 1) = D₂ (AddMonoidAlgebra.single r 1)}
      zero_mem' := by
        change D₁ (AddMonoidAlgebra.single 0 1) = D₂ (AddMonoidAlgebra.single 0 1)
        simp [← AddMonoidAlgebra.one_def]
      add_mem' := fun {a b} ha hb ↦ by
        change D₁ (AddMonoidAlgebra.single (a + b) 1) = D₂ (AddMonoidAlgebra.single (a + b) 1)
        rw [show AddMonoidAlgebra.single (a + b) (1 : K) =
          AddMonoidAlgebra.single a 1 * AddMonoidAlgebra.single b 1 by
            rw [AddMonoidAlgebra.single_mul_single, one_mul], leibniz, leibniz, ha, hb]
      neg_mem' := fun {a} ha ↦ by
        change D₁ (AddMonoidAlgebra.single (-a) 1) = D₂ (AddMonoidAlgebra.single (-a) 1)
        have hma : AddMonoidAlgebra.single (-a) (1 : K) * AddMonoidAlgebra.single a 1 = 1 := by
          rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, one_mul,
            ← AddMonoidAlgebra.one_def]
        have h0 : ∀ D : WDer K n, AddMonoidAlgebra.single a 1 * D (AddMonoidAlgebra.single (-a) 1) +
            AddMonoidAlgebra.single (-a) 1 * D (AddMonoidAlgebra.single a 1) = 0 := fun D ↦ by
          simpa only [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one,
            ← AddMonoidAlgebra.one_def, map_one_eq_zero, smul_eq_mul] using
            (D.leibniz (AddMonoidAlgebra.single a 1) (AddMonoidAlgebra.single (-a) 1)).symm
        have hmul : AddMonoidAlgebra.single a 1 * D₁ (AddMonoidAlgebra.single (-a) 1) =
            AddMonoidAlgebra.single a 1 * D₂ (AddMonoidAlgebra.single (-a) 1) :=
          add_right_cancel (b := AddMonoidAlgebra.single (-a) 1 * D₂ (AddMonoidAlgebra.single a 1))
            (by rw [← ha, h0 D₁, ha, h0 D₂])
        rw [← one_mul (D₁ _), ← one_mul (D₂ _), ← hma, mul_assoc, hmul, ← mul_assoc] }
  refine deriv_ext_single fun r c ↦ ?_
  have hr : r ∈ H := by
    rw [show r = ∑ i : Fin n, r i • eVec i by ext j; simp [eVec, Finset.sum_apply, Pi.single_apply]]
    exact AddSubgroup.sum_mem H fun i _ ↦ AddSubgroup.zsmul_mem H (h i) (r i)
  rw [show AddMonoidAlgebra.single r c = c • AddMonoidAlgebra.single r (1 : K) by
    rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one], map_smul, map_smul,
    show D₁ (AddMonoidAlgebra.single r 1) = D₂ (AddMonoidAlgebra.single r 1) from hr]

private theorem sum_smul_wittBasisDeriv_zero_apply_single (f : Fin n → LAlg K n) (j : Fin n) :
    (∑ i : Fin n, f i • wittBasisDeriv i 0) (AddMonoidAlgebra.single (eVec j) 1) =
      AddMonoidAlgebra.single (eVec j) 1 * f j := by
  have hsum : (∑ i : Fin n, f i • wittBasisDeriv i 0) (AddMonoidAlgebra.single (eVec j) 1) =
      ∑ i : Fin n, f i * wittBasisDeriv i 0 (AddMonoidAlgebra.single (eVec j) 1) := by
    change (coeAddMonoidHom _) _ = _; rw [map_sum]; simp [LinearMap.sum_apply, smul_eq_mul]
  rw [hsum, Fintype.sum_eq_single j fun i hij ↦ by
    rw [wittBasisDeriv_apply_single, eVec, Pi.single_eq_of_ne hij, Int.cast_zero, zero_smul,
      mul_zero],
    wittBasisDeriv_apply_single, eVec, Pi.single_eq_same, Int.cast_one, one_smul, zero_add,
    mul_comm]

/-- Canonical decomposition $\delta = \sum_{i=1}^n (t_i^{-1} \delta(t_i)) \cdot D^i(0)$. -/
theorem eq_sum_smul_wittBasisDeriv_zero
    (D : Derivation K (AddMonoidAlgebra K (Fin n → ℤ)) (AddMonoidAlgebra K (Fin n → ℤ))) :
    D = ∑ i : Fin n, (AddMonoidAlgebra.single (-Pi.single i 1 : Fin n → ℤ) (1 : K) *
      D (AddMonoidAlgebra.single (Pi.single i 1 : Fin n → ℤ) 1)) • wittBasisDeriv i 0 :=
  ext_of_apply_single fun j ↦ by
    rw [sum_smul_wittBasisDeriv_zero_apply_single, ← mul_assoc, AddMonoidAlgebra.single_mul_single,
      add_neg_cancel, mul_one, ← AddMonoidAlgebra.one_def, one_mul]

/-- Coordinate-line Witt commutator identity along $t_i = \mathrm{single}(e_i, 1)$ for $k, l \ge 1$.
-/
theorem lie_pow_sub_one_mul_single_smul_wittBasisDeriv
    (i : Fin n) {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (r s : Fin n → ℤ) :
    ⁅((AddMonoidAlgebra.single (Pi.single i 1 : Fin n → ℤ) (1 : K) - 1) ^ k *
        AddMonoidAlgebra.single r 1) • wittBasisDeriv (K := K) i 0,
      ((AddMonoidAlgebra.single (Pi.single i 1 : Fin n → ℤ) (1 : K) - 1) ^ l *
        AddMonoidAlgebra.single s 1) • wittBasisDeriv (K := K) i 0⁆ =
      (((l : ℤ) - k + s i - r i : ℤ) : K) •
        (((AddMonoidAlgebra.single (Pi.single i 1 : Fin n → ℤ) (1 : K) - 1) ^ (k + l) *
          AddMonoidAlgebra.single (r + s) 1) • wittBasisDeriv (K := K) i 0) +
      (((l : ℤ) - k : ℤ) : K) •
        (((AddMonoidAlgebra.single (Pi.single i 1 : Fin n → ℤ) (1 : K) - 1) ^ (k + l - 1) *
          AddMonoidAlgebra.single (r + s) 1) • wittBasisDeriv (K := K) i 0) := by
  let t : LAlg K n := AddMonoidAlgebra.single (eVec i) 1
  let D : WDer K n := wittBasisDeriv i 0
  have hDt : D (t - 1) = (t - 1) + 1 := by simp [t, eVec, D, map_sub]
  have hDterm : ∀ (m : ℕ), 1 ≤ m → ∀ (p : Fin n → ℤ),
      D ((t - 1) ^ m * AddMonoidAlgebra.single p 1) =
        ((m : K) + (p i : K)) • ((t - 1) ^ m * AddMonoidAlgebra.single p 1) +
          (m : K) • ((t - 1) ^ (m - 1) * AddMonoidAlgebra.single p 1) := fun m hm p ↦ by
    have hp : D ((t - 1) ^ m) = (m : K) • (t - 1) ^ m + (m : K) • (t - 1) ^ (m - 1) := by
      rw [leibniz_pow, hDt, ← Nat.cast_smul_eq_nsmul K, smul_eq_mul, mul_add, mul_one,
        ← pow_succ, Nat.sub_add_cancel hm, smul_add]
    rw [leibniz, hp, show D (AddMonoidAlgebra.single p 1) = (p i : K) • AddMonoidAlgebra.single p 1
      by simp [D], smul_eq_mul, smul_eq_mul]; simp only [Algebra.smul_def, map_add]; ring
  change ⁅((t - 1) ^ k * AddMonoidAlgebra.single r 1) • D,
      ((t - 1) ^ l * AddMonoidAlgebra.single s 1) • D⁆ =
    (((l : ℤ) - k + s i - r i : ℤ) : K) •
      (((t - 1) ^ (k + l) * AddMonoidAlgebra.single (r + s) 1) • D) +
    (((l : ℤ) - k : ℤ) : K) • (((t - 1) ^ (k + l - 1) * AddMonoidAlgebra.single (r + s) 1) • D)
  rw [lie_smul_smul, lie_self, smul_zero, zero_add, hDterm l hl s, hDterm k hk r, ← sub_smul,
    ← smul_assoc, ← smul_assoc, ← add_smul]; congr 1
  have hk1 : (t - 1) ^ k = (t - 1) ^ (k - 1) * (t - 1) := by rw [← pow_succ, Nat.sub_add_cancel hk]
  have hl1 : (t - 1) ^ l = (t - 1) ^ (l - 1) * (t - 1) := by rw [← pow_succ, Nat.sub_add_cancel hl]
  have hkl1 : (t - 1) ^ (k + l - 1) = (t - 1) ^ (k - 1) * (t - 1) ^ (l - 1) * (t - 1) := by
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hl, ← pow_add,
      show k - 1 + l = k + l - 1 by omega]
  simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast, Algebra.smul_def, map_sub, map_add,
    pow_add, hkl1, hk1, hl1, show AddMonoidAlgebra.single (r + s) (1 : K) =
      AddMonoidAlgebra.single r 1 * AddMonoidAlgebra.single s 1 by
      rw [AddMonoidAlgebra.single_mul_single, one_mul]]; ring

end WittDefs

section UnivariateWitt
variable {K : Type*} [CommRing K]
/-- The univariate Witt derivation $d_m = t^{m+1}\frac{d}{dt}$ on `AddMonoidAlgebra K (Fin 1 → ℤ)`.
-/
noncomputable def wittDerivOne (m : ℤ) :
    Derivation K (AddMonoidAlgebra K (Fin 1 → ℤ)) (AddMonoidAlgebra K (Fin 1 → ℤ)) :=
  wittBasisDeriv 0 (fun _ ↦ m)

theorem wittDerivOne_def (m : ℤ) : wittDerivOne (K := K) m = wittBasisDeriv 0 (fun _ ↦ m) := (rfl)

@[simp] theorem wittDerivOne_apply_single (m : ℤ) (s : Fin 1 → ℤ) (c : K) :
    wittDerivOne m (AddMonoidAlgebra.single s c) =
      (s 0 : K) • AddMonoidAlgebra.single ((fun _ ↦ m) + s) c := by
  rw [wittDerivOne_def, wittBasisDeriv_apply_single]

@[simp] theorem single_smul_wittDerivOne (s : Fin 1 → ℤ) (c : K) (m : ℤ) :
    AddMonoidAlgebra.single s c • wittDerivOne (K := K) m = c • wittDerivOne (s 0 + m) := by
  rw [wittDerivOne_def, single_smul_wittBasisDeriv,
    show s + (fun _ : Fin 1 ↦ m) = fun _ ↦ s 0 + m by ext j; rw [Fin.eq_zero j, Pi.add_apply],
    ← wittDerivOne_def]

@[simp] theorem lie_wittDerivOne (m l : ℤ) :
    ⁅wittDerivOne (K := K) m, wittDerivOne (K := K) l⁆ =
      ((l - m : ℤ) : K) • wittDerivOne (m + l) := by
  rw [wittDerivOne_def, wittDerivOne_def, lie_wittBasisDeriv,
    show ((fun _ : Fin 1 ↦ m) + fun _ ↦ l) = fun _ ↦ m + l from rfl, ← wittDerivOne_def,
    ← sub_smul, Int.cast_sub]

/-- Univariate augmentation Witt bracket identity for $I(r) = (t^r - 1) d_0$. -/
theorem lie_sub_one_smul_wittDerivOne (r s : ℤ) :
    ⁅(AddMonoidAlgebra.single (fun _ : Fin 1 ↦ r) (1 : K) - 1) • wittDerivOne (K := K) 0,
      (AddMonoidAlgebra.single (fun _ : Fin 1 ↦ s) (1 : K) - 1) • wittDerivOne (K := K) 0⁆ =
      ((s - r : ℤ) : K) •
        ((AddMonoidAlgebra.single (fun _ : Fin 1 ↦ r + s) (1 : K) - 1) •
          wittDerivOne (K := K) 0) +
      (r : K) • ((AddMonoidAlgebra.single (fun _ : Fin 1 ↦ r) (1 : K) - 1) •
        wittDerivOne (K := K) 0) -
      (s : K) • ((AddMonoidAlgebra.single (fun _ : Fin 1 ↦ s) (1 : K) - 1) •
        wittDerivOne (K := K) 0) := by
  have hexp : ∀ m : ℤ,
      (AddMonoidAlgebra.single (fun _ : Fin 1 ↦ m) (1 : K) - 1) • wittDerivOne (K := K) 0 =
        wittDerivOne m - wittDerivOne 0 := fun m ↦ by
    rw [sub_smul, single_smul_wittDerivOne, add_zero, one_smul, one_smul]
  rw [hexp r, hexp s, hexp (r + s)]
  simp only [lie_sub, sub_lie, lie_wittDerivOne, lie_self, add_zero, zero_add, sub_zero,
    Int.cast_sub, Int.cast_zero, zero_smul, sub_smul, smul_sub]; abel

/-- Univariate binomial Witt filtration bracket identity for $[(t - 1)^k d_{m_1}, (t - 1)^l
d_{m_2}]$. -/
theorem lie_pow_sub_one_smul_wittDerivOne {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (m₁ m₂ : ℤ) :
    ⁅(AddMonoidAlgebra.single (fun _ : Fin 1 ↦ (1 : ℤ)) (1 : K) - 1) ^ k •
        wittDerivOne (K := K) m₁,
      (AddMonoidAlgebra.single (fun _ : Fin 1 ↦ (1 : ℤ)) (1 : K) - 1) ^ l •
        wittDerivOne (K := K) m₂⁆ =
      (((l : ℤ) - k + m₂ - m₁ : ℤ) : K) •
        ((AddMonoidAlgebra.single (fun _ : Fin 1 ↦ (1 : ℤ)) (1 : K) - 1) ^ (k + l) •
          wittDerivOne (K := K) (m₁ + m₂)) +
      (((l : ℤ) - k : ℤ) : K) •
        ((AddMonoidAlgebra.single (fun _ : Fin 1 ↦ (1 : ℤ)) (1 : K) - 1) ^ (k + l - 1) •
          wittDerivOne (K := K) (m₁ + m₂)) := by
  have hpi : eVec (0 : Fin 1) = fun _ ↦ 1 := by ext j; rw [Fin.eq_zero j, eVec, Pi.single_eq_same]
  have hmul : ∀ (m : ℕ) (p : ℤ),
      (AddMonoidAlgebra.single (eVec (0 : Fin 1)) (1 : K) - 1) ^ m • wittDerivOne (K := K) p =
        ((AddMonoidAlgebra.single (eVec (0 : Fin 1)) (1 : K) - 1) ^ m *
          AddMonoidAlgebra.single (fun _ ↦ p) 1) • wittBasisDeriv (K := K) 0 0 := fun m p ↦ by
    rw [wittDerivOne_def, mul_smul, single_smul_wittBasisDeriv, add_zero, one_smul]
  rw [← hpi, hmul k m₁, hmul l m₂, hmul (k + l) (m₁ + m₂), hmul (k + l - 1) (m₁ + m₂)]
  exact lie_pow_sub_one_mul_single_smul_wittBasisDeriv 0 hk hl (fun _ ↦ m₁) (fun _ ↦ m₂)

end UnivariateWitt

section BasisAndCartanDefs
private noncomputable def laurentCoeffEquiv (K : Type*) (n : ℕ) [CommRing K] :
    WDer K n ≃ₗ[K] (Fin n → LAlg K n) where
  toFun D i := AddMonoidAlgebra.single (-eVec i) (1 : K) * D (AddMonoidAlgebra.single (eVec i) 1)
  map_add' _ _ := by ext i; simp [mul_add]
  map_smul' _ _ := by ext i; simp
  invFun f := ∑ i : Fin n, f i • wittBasisDeriv i 0
  left_inv D := (eq_sum_smul_wittBasisDeriv_zero D).symm
  right_inv f := funext fun j ↦ by
    dsimp only; rw [sum_smul_wittBasisDeriv_zero_apply_single, ← mul_assoc,
      AddMonoidAlgebra.single_mul_single, neg_add_cancel, mul_one, ← AddMonoidAlgebra.one_def,
      one_mul]

/-- The canonical free `K`-module basis $(i, r) \mapsto D^i(r)$ (`wittBasisDeriv i r`) of
`Derivation K (AddMonoidAlgebra K (Fin n → ℤ)) (AddMonoidAlgebra K (Fin n → ℤ))`. -/
noncomputable def wittDerivBasis (K : Type*) (n : ℕ) [CommRing K] :
    Module.Basis (Fin n × (Fin n → ℤ)) K
      (Derivation K (AddMonoidAlgebra K (Fin n → ℤ)) (AddMonoidAlgebra K (Fin n → ℤ))) :=
  Module.Basis.ofRepr <| (laurentCoeffEquiv K n).trans <|
    (LinearEquiv.piCongrRight fun _ : Fin n ↦ AddMonoidAlgebra.coeffLinearEquiv K).trans <|
      (Finsupp.linearEquivFunOnFinite K ((Fin n → ℤ) →₀ K) (Fin n)).symm.trans
        (Finsupp.curryLinearEquiv K).symm

/-- The Cartan subalgebra $\mathfrak{h} = \mathrm{span}_K \{D^i(0) \mid i \in \mathrm{Fin}\,n\}$. -/
noncomputable def wittCartan (K : Type*) (n : ℕ) [CommRing K] :
    LieSubalgebra K
      (Derivation K (AddMonoidAlgebra K (Fin n → ℤ)) (AddMonoidAlgebra K (Fin n → ℤ))) :=
  LieSubalgebra.lieSpan K _ (Set.range fun i : Fin n ↦ wittBasisDeriv i 0)
end BasisAndCartanDefs

section BasisAndCartanLemmas
variable {K : Type*} {n : ℕ} [CommRing K]
@[simp] private theorem laurentCoeffEquiv_apply (D : WDer K n) (i : Fin n) :
    laurentCoeffEquiv K n D i =
      AddMonoidAlgebra.single (-eVec i) (1 : K) * D (AddMonoidAlgebra.single (eVec i) 1) := (rfl)

@[simp] private theorem laurentCoeffEquiv_symm_apply (f : Fin n → LAlg K n) :
    (laurentCoeffEquiv K n).symm f = ∑ i : Fin n, f i • wittBasisDeriv i 0 := (rfl)

@[simp] theorem wittDerivBasis_repr_apply
    (D : Derivation K (AddMonoidAlgebra K (Fin n → ℤ)) (AddMonoidAlgebra K (Fin n → ℤ)))
    (p : Fin n × (Fin n → ℤ)) :
    (wittDerivBasis K n).repr D p =
      (D (AddMonoidAlgebra.single (Pi.single p.1 1 : Fin n → ℤ) 1)).coeff
        ((Pi.single p.1 1 : Fin n → ℤ) + p.2) := by
  simp [wittDerivBasis, Finsupp.curryLinearEquiv_symm_apply, Finsupp.linearEquivFunOnFinite,
    Finsupp.uncurry_apply]

@[simp] theorem wittDerivBasis_apply (p : Fin n × (Fin n → ℤ)) :
    wittDerivBasis K n p = wittBasisDeriv p.1 p.2 := by
  apply (wittDerivBasis K n).repr.injective; rcases p with ⟨i, r⟩; ext ⟨j, s⟩
  rw [Module.Basis.repr_self, wittDerivBasis_repr_apply]; dsimp only
  rw [wittBasisDeriv_apply_single, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
  by_cases hij : i = j
  · subst hij; rw [Pi.single_eq_same, Int.cast_one, add_comm r]; by_cases hrs : r = s <;> simp [hrs]
  · simp [Ne.symm hij]

@[simp] theorem wittBasisDeriv_zero_mem_wittCartan (i : Fin n) :
    wittBasisDeriv i 0 ∈ wittCartan K n := LieSubalgebra.subset_lieSpan ⟨i, rfl⟩

@[simp] theorem wittDeriv_zero_mem_wittCartan (u : Fin n → K) : wittDeriv u 0 ∈ wittCartan K n := by
  rw [wittDeriv_eq_sum]; exact Submodule.sum_mem (wittCartan K n).toSubmodule fun i _ ↦
    (wittCartan K n).smul_mem (u i) (wittBasisDeriv_zero_mem_wittCartan i)

/-- Membership in `wittCartan K n` is equivalent to being of the form `wittDeriv u 0`. -/
theorem mem_wittCartan_iff
    {D : Derivation K (AddMonoidAlgebra K (Fin n → ℤ)) (AddMonoidAlgebra K (Fin n → ℤ))} :
    D ∈ wittCartan K n ↔ ∃ u : Fin n → K, wittDeriv u 0 = D := by
  refine ⟨fun hD ↦ ?_, fun ⟨u, hu⟩ ↦ hu ▸ wittDeriv_zero_mem_wittCartan u⟩
  let H : LieSubalgebra K (WDer K n) :=
    { toSubmodule := Submodule.span K (Set.range fun i : Fin n ↦ wittBasisDeriv (K := K) i 0)
      lie_mem' := fun {x y} hx hy ↦ by
        induction hx using Submodule.span_induction with
        | mem _ h =>
          rcases h with ⟨i, rfl⟩
          induction hy using Submodule.span_induction with
          | mem _ h' => rcases h' with ⟨j, rfl⟩; rw [lie_wittBasisDeriv]; simp
          | zero => simp
          | add _ _ _ _ ha hb => rw [lie_add]; exact Submodule.add_mem _ ha hb
          | smul c _ _ ha => rw [lie_smul]; exact Submodule.smul_mem _ c ha
        | zero => simp
        | add _ _ _ _ ha hb => rw [add_lie]; exact Submodule.add_mem _ ha hb
        | smul c _ _ ha => rw [smul_lie]; exact Submodule.smul_mem _ c ha }
  have hspan : D ∈ H.toSubmodule :=
    LieSubalgebra.lieSpan_le (K := H) |>.mpr Submodule.subset_span hD
  clear hD; induction hspan using Submodule.span_induction with
  | mem _ h => rcases h with ⟨i, rfl⟩; exact ⟨Pi.single i 1, rfl⟩
  | zero => exact ⟨0, wittDeriv_zero_left 0⟩
  | add _ _ _ _ hu hv =>
    rcases hu with ⟨u, rfl⟩; rcases hv with ⟨v, rfl⟩; exact ⟨u + v, wittDeriv_add_left u v 0⟩
  | smul c _ _ hu => rcases hu with ⟨u, rfl⟩; exact ⟨c • u, wittDeriv_smul_left c u 0⟩

end BasisAndCartanLemmas

section CartanInstancesAndPerfect
/-- The subalgebra `wittCartan K n` is an abelian Lie algebra. -/
theorem instIsLieAbelian_wittCartan (K : Type*) (n : ℕ) [CommRing K] :
    IsLieAbelian (wittCartan K n) :=
  ⟨fun x y ↦ Subtype.ext <| by
    obtain ⟨u, hu⟩ := mem_wittCartan_iff.mp x.property; obtain ⟨v, hv⟩ :=
      mem_wittCartan_iff.mp y.property
    change ⁅(x : WDer K n), (y : WDer K n)⁆ = 0; rw [← hu, ← hv, lie_wittDeriv]; simp⟩

/-- Over a characteristic-zero field `K`, $\mathrm{Der}_K(K[t_1^{\pm 1}, \dots, t_n^{\pm 1}])$ is
perfect for every `n`. -/
theorem derivedSeries_witt_eq_top (K : Type*) (n : ℕ) [Field K] [CharZero K] :
    LieAlgebra.derivedSeries K
      (Derivation K (AddMonoidAlgebra K (Fin n → ℤ)) (AddMonoidAlgebra K (Fin n → ℤ))) 1 = ⊤ := by
  rw [eq_top_iff]; intro D _
  have hbasis : ∀ (i : Fin n) (r : Fin n → ℤ),
      wittBasisDeriv (K := K) i r ∈ LieAlgebra.derivedSeries K (WDer K n) 1 := fun i r ↦ by
    by_cases hr : r = 0
    · subst hr
      have hbr : ⁅wittBasisDeriv (K := K) i (-eVec i), wittBasisDeriv (K := K) i (eVec i)⁆ =
          (2 : K) • wittBasisDeriv i 0 := by
        rw [lie_wittBasisDeriv, neg_add_cancel, eVec, Pi.single_eq_same, Pi.neg_apply,
          Pi.single_eq_same, Int.cast_one, Int.cast_neg, Int.cast_one, ← sub_smul,
          sub_neg_eq_add, one_add_one_eq_two]
      have hmem : (2 : K) • wittBasisDeriv (K := K) i 0 ∈ LieAlgebra.derivedSeries K _ 1 :=
        hbr ▸ LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
      simpa [inv_smul_smul₀ (two_ne_zero : (2 : K) ≠ 0)] using
        (LieAlgebra.derivedSeries K _ 1).smul_mem (2 : K)⁻¹ hmem
    · obtain ⟨j, hj⟩ : ∃ j : Fin n, r j ≠ 0 := Function.ne_iff.mp hr
      have hbr : ⁅wittBasisDeriv (K := K) j 0, wittBasisDeriv (K := K) i r⁆ =
          (r j : K) • wittBasisDeriv i r := by
        rw [lie_wittBasisDeriv, zero_add, Pi.zero_apply, Int.cast_zero, zero_smul, sub_zero]
      have hmem : (r j : K) • wittBasisDeriv (K := K) i r ∈ LieAlgebra.derivedSeries K _ 1 :=
        hbr ▸ LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
      simpa [inv_smul_smul₀ (Int.cast_ne_zero.mpr hj : (r j : K) ≠ 0)] using
        (LieAlgebra.derivedSeries K _ 1).smul_mem (r j : K)⁻¹ hmem
  rw [← (wittDerivBasis K n).linearCombination_repr D, Finsupp.linearCombination_apply, Finsupp.sum]
  refine Submodule.sum_mem _ fun p _ ↦ ?_
  rw [wittDerivBasis_apply]; exact (LieAlgebra.derivedSeries K _ 1).smul_mem _ (hbasis p.1 p.2)
end CartanInstancesAndPerfect

section AugFiltrationHelpers
private theorem map_mem_pow_pred {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (D : Derivation R A A) {I : Ideal A} {k : ℕ} {f : A} (hf : f ∈ I ^ (k + 1)) : D f ∈ I ^ k := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [pow_succ'] at hf
    refine Submodule.mul_induction_on hf (fun x hx y hy ↦ ?_) (fun _ _ hx hy ↦ ?_)
    · rw [leibniz, smul_eq_mul, smul_eq_mul]
      exact Ideal.add_mem _ (by rw [pow_succ']; exact Ideal.mul_mem_mul hx (ih hy))
        (Ideal.mul_mem_right _ _ hy)
    · rw [map_add]; exact Ideal.add_mem _ hx hy
variable {K : Type*} {n : ℕ} [CommRing K]
private theorem laurentCoeffEquiv_lie_raw (δ η : WDer K n) (p : Fin n) :
    laurentCoeffEquiv K n ⁅δ, η⁆ p =
      δ (laurentCoeffEquiv K n η p) - η (laurentCoeffEquiv K n δ p) := by
  let tp : LAlg K n := AddMonoidAlgebra.single (eVec p) 1
  let tinv : LAlg K n := AddMonoidAlgebra.single (-eVec p) 1
  have hmul : ∀ g : LAlg K n, tp * (tinv * g) = g := fun g ↦ by
    rw [← mul_assoc, AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one,
      ← AddMonoidAlgebra.one_def, one_mul]
  have hinv_tp : tinv * tp = 1 := by
    rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, mul_one, ← AddMonoidAlgebra.one_def]
  change tinv * (δ (η tp) - η (δ tp)) = δ (tinv * η tp) - η (tinv * δ tp)
  conv_lhs => rw [← hmul (η tp), ← hmul (δ tp)]
  rw [δ.leibniz tp (tinv * η tp), η.leibniz tp (tinv * δ tp)]; simp only [smul_eq_mul]
  calc tinv * (tp * δ (tinv * η tp) + tinv * η tp * δ tp -
        (tp * η (tinv * δ tp) + tinv * δ tp * η tp))
      = tinv * tp * (δ (tinv * η tp) - η (tinv * δ tp)) := by ring
    _ = δ (tinv * η tp) - η (tinv * δ tp) := by rw [hinv_tp, one_mul]

private theorem laurentCoeffEquiv_lie (δ η : WDer K n) (p : Fin n) :
    laurentCoeffEquiv K n ⁅δ, η⁆ p =
      ∑ q : Fin n, (laurentCoeffEquiv K n δ q * wittBasisDeriv q 0 (laurentCoeffEquiv K n η p) -
        laurentCoeffEquiv K n η q * wittBasisDeriv q 0 (laurentCoeffEquiv K n δ p)) := by
  have happ : ∀ (D : WDer K n) (g : LAlg K n),
      D g = ∑ q : Fin n, laurentCoeffEquiv K n D q * wittBasisDeriv q 0 g := fun D g ↦ by
    conv_lhs => rw [eq_sum_smul_wittBasisDeriv_zero D]
    change (coeAddMonoidHom _) _ = _; rw [map_sum]; simp [LinearMap.sum_apply, smul_eq_mul]
  rw [laurentCoeffEquiv_lie_raw, happ, happ, ← Finset.sum_sub_distrib]

private theorem laurentCoeff_lie_mem_pow {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) {δ η : WDer K n}
    (hδ : ∀ i : Fin n, laurentCoeffEquiv K n δ i ∈ AddMonoidAlgebra.augIdealAtOne K n ^ k)
    (hη : ∀ i : Fin n, laurentCoeffEquiv K n η i ∈ AddMonoidAlgebra.augIdealAtOne K n ^ l)
    (p : Fin n) :
    laurentCoeffEquiv K n ⁅δ, η⁆ p ∈ AddMonoidAlgebra.augIdealAtOne K n ^ (k + l - 1) := by
  rw [laurentCoeffEquiv_lie]; refine Submodule.sum_mem _ fun q _ ↦ Ideal.sub_mem _ ?_ ?_
  · rw [← show k + (l - 1) = k + l - 1 by omega, pow_add]
    exact Ideal.mul_mem_mul (hδ q) (map_mem_pow_pred _ (Nat.sub_add_cancel hl ▸ hη p))
  · rw [← show l + (k - 1) = k + l - 1 by omega, pow_add]
    exact Ideal.mul_mem_mul (hη q) (map_mem_pow_pred _ (Nat.sub_add_cancel hk ▸ hδ p))

private theorem wittBasisDeriv_offDiag_comm {a i : Fin n} (hai : a ≠ i) (g : LAlg K n) :
    ⁅((AddMonoidAlgebra.single (eVec a) (1 : K) - 1) *
        AddMonoidAlgebra.single (-eVec a) 1) • wittBasisDeriv (K := K) a 0,
      ((AddMonoidAlgebra.single (eVec a) (1 : K) - 1) * g) • wittBasisDeriv (K := K) i 0⁆ -
    ⁅((AddMonoidAlgebra.single (eVec a) (1 : K) - 1) ^ 2 *
        AddMonoidAlgebra.single (-eVec a) 1) • wittBasisDeriv (K := K) a 0,
      g • wittBasisDeriv (K := K) i 0⁆ =
      ((AddMonoidAlgebra.single (eVec a) (1 : K) - 1) * g) • wittBasisDeriv (K := K) i 0 := by
  set ta : LAlg K n := AddMonoidAlgebra.single (eVec a) 1
  set tainv : LAlg K n := AddMonoidAlgebra.single (-eVec a) 1
  have hDi_ta : wittBasisDeriv (K := K) i 0 ta = 0 := by
    simp [ta, eVec, Pi.single_eq_of_ne hai.symm]
  have hDi_inv : wittBasisDeriv (K := K) i 0 tainv = 0 := by
    simp [tainv, eVec, Pi.single_eq_of_ne hai.symm]
  have hDi_f₁ : wittBasisDeriv (K := K) i 0 ((ta - 1) ^ 2 * tainv) = 0 := by
    simp [sq, leibniz, map_sub, hDi_ta, hDi_inv]
  have hDi_f₂ : wittBasisDeriv (K := K) i 0 ((ta - 1) * tainv) = 0 := by
    simp [leibniz, map_sub, hDi_ta, hDi_inv]
  have hDa_ta : wittBasisDeriv (K := K) a 0 (ta - 1) = ta := by simp [ta, eVec, map_sub]
  have htt : tainv * ta = 1 := by
    simp [ta, tainv, AddMonoidAlgebra.single_mul_single, ← AddMonoidAlgebra.one_def]
  rw [lie_smul_smul, lie_smul_smul, lie_wittBasisDeriv]
  simp only [zero_add, Pi.zero_apply, Int.cast_zero, zero_smul, sub_zero, smul_zero, hDi_f₁,
    hDi_f₂, mul_zero, leibniz, hDa_ta, smul_eq_mul, ← sub_smul]; congr 1
  calc (ta - 1) * tainv * ((ta - 1) * wittBasisDeriv a 0 g + g * ta) -
        (ta - 1) ^ 2 * tainv * wittBasisDeriv a 0 g
      = (ta - 1) * (tainv * ta) * g := by ring
    _ = (ta - 1) * g := by rw [htt, mul_one]

private theorem wittBasisDeriv_diag_sq_comm (i : Fin n) (s : Fin n → ℤ) :
    ⁅((AddMonoidAlgebra.single (eVec i) (1 : K) - 1) ^ 2 *
        AddMonoidAlgebra.single (-eVec i) 1) • wittBasisDeriv (K := K) i 0,
      ((AddMonoidAlgebra.single (eVec i) (1 : K) - 1) ^ 1 *
        AddMonoidAlgebra.single s 1) • wittBasisDeriv (K := K) i 0⁆ -
    ⁅((AddMonoidAlgebra.single (eVec i) (1 : K) - 1) ^ 1 *
        AddMonoidAlgebra.single (-eVec i) 1) • wittBasisDeriv (K := K) i 0,
      ((AddMonoidAlgebra.single (eVec i) (1 : K) - 1) ^ 2 *
        AddMonoidAlgebra.single s 1) • wittBasisDeriv (K := K) i 0⁆ =
      (-2 : K) • (((AddMonoidAlgebra.single (eVec i) (1 : K) - 1) ^ 2 *
        AddMonoidAlgebra.single s 1) • wittBasisDeriv (K := K) i 0) := by
  rw [lie_pow_sub_one_mul_single_smul_wittBasisDeriv i (by omega) le_rfl,
    lie_pow_sub_one_mul_single_smul_wittBasisDeriv i le_rfl (by omega),
    Pi.neg_apply, eVec, Pi.single_eq_same]
  simp only [← smul_assoc, ← add_smul, ← sub_smul]; congr 1
  set ti : LAlg K n := AddMonoidAlgebra.single (Pi.single i 1 : Fin n → ℤ) 1
  have hti_mul : AddMonoidAlgebra.single s (1 : K) =
      ti * AddMonoidAlgebra.single ((-Pi.single i 1 : Fin n → ℤ) + s) 1 := by
    simp [ti, AddMonoidAlgebra.single_mul_single]
  rw [hti_mul]; simp only [Algebra.smul_def, map_neg, map_ofNat]; push_cast; ring

private theorem sub_sum_evalOne_wittBasisDeriv_mem_sq
    {f : LAlg K n} (hf : f ∈ AddMonoidAlgebra.augIdealAtOne K n) :
    f - ∑ j : Fin n, AddMonoidAlgebra.evalOneAlgHom K n (wittBasisDeriv j 0 f) •
        (AddMonoidAlgebra.single (eVec j) (1 : K) - 1) ∈
      AddMonoidAlgebra.augIdealAtOne K n ^ 2 := by
  let φ : LAlg K n →ₗ[K] LAlg K n := LinearMap.id - ∑ j : Fin n,
    ((AddMonoidAlgebra.evalOneAlgHom K n).toLinearMap.comp
      (wittBasisDeriv j 0).toLinearMap).smulRight (AddMonoidAlgebra.single (eVec j) (1 : K) - 1)
  have hφ : ∀ g, φ g = g - ∑ j : Fin n, AddMonoidAlgebra.evalOneAlgHom K n (wittBasisDeriv j 0 g) •
      (AddMonoidAlgebra.single (eVec j) (1 : K) - 1) := fun g ↦ by simp [φ, LinearMap.sum_apply]
  rw [← hφ f]
  have hspan := AddMonoidAlgebra.mem_span_single_sub_one_of_mem_augIdealAtOne hf; clear hf
  induction hspan using Submodule.span_induction with
  | mem _ h =>
    rcases h with ⟨r, rfl⟩; rw [hφ]
    convert (AddMonoidAlgebra.single_sub_one_taylor (K := K) r).2 using 3 with j; simp [map_sub]
  | zero => simp
  | add _ _ _ _ hx hy => rw [_root_.map_add]; exact Ideal.add_mem _ hx hy
  | smul c _ _ hx => rw [_root_.map_smul, Algebra.smul_def]; exact Ideal.mul_mem_left _ _ hx

private theorem sum_matrix_single_apply (g : Fin n → Fin n → K) (j₀ i₀ : Fin n) :
    (∑ i : Fin n, ∑ j : Fin n, g i j • Matrix.single j i (1 : K)) j₀ i₀ = g i₀ j₀ := by
  have happ : ∀ (s : Finset (Fin n)) (F : Fin n → Matrix (Fin n) (Fin n) K),
      (∑ a ∈ s, F a) j₀ i₀ = ∑ a ∈ s, F a j₀ i₀ := fun s F ↦ by
    induction s using Finset.cons_induction <;> simp [*]
  rw [happ Finset.univ]
  simp_rw [happ Finset.univ, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_boole]
  rw [Fintype.sum_eq_single i₀ fun i hi ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hi],
    Fintype.sum_eq_single j₀ fun j hj ↦ by simp [hj]]; simp
end AugFiltrationHelpers

section AugFiltrationDefs
/-- The Lie subalgebra $\mathfrak{m}^k \mathrm{Der}_K(A)$ ($k \ge 1$) of derivations with
coefficients in `(augIdealAtOne K n) ^ k`. -/
noncomputable def augIdealDerivSubalgebra (K : Type*) (n : ℕ) [CommRing K] (k : ℕ) (hk : 1 ≤ k) :
    LieSubalgebra K
      (Derivation K (AddMonoidAlgebra K (Fin n → ℤ)) (AddMonoidAlgebra K (Fin n → ℤ))) where
  carrier := {δ | ∀ i : Fin n,
    AddMonoidAlgebra.single (-eVec i) (1 : K) * δ (AddMonoidAlgebra.single (eVec i) 1) ∈
      AddMonoidAlgebra.augIdealAtOne K n ^ k}
  add_mem' hδ hη i := by rw [add_apply, mul_add]; exact Ideal.add_mem _ (hδ i) (hη i)
  zero_mem' i := by rw [zero_apply, mul_zero]; exact Ideal.zero_mem _
  smul_mem' c _ hδ i := by
    rw [smul_apply, mul_smul_comm, Algebra.smul_def]; exact Ideal.mul_mem_left _ _ (hδ i)
  lie_mem' {δ η} hδ hη i :=
    Ideal.pow_le_pow_right (by omega : k ≤ k + k - 1) (laurentCoeff_lie_mem_pow hk hk hδ hη i)

/-- The Lie ideal $\mathfrak{m}^k \mathrm{Der}_K(A)$ inside $\mathfrak{m}\,\mathrm{Der}_K(A)$. -/
noncomputable def augIdealDerivIdeal (K : Type*) (n : ℕ) [CommRing K] (k : ℕ) (hk : 1 ≤ k) :
    LieIdeal K (augIdealDerivSubalgebra K n 1 le_rfl) where
  carrier := {x | (x : WDer K n) ∈ augIdealDerivSubalgebra K n k hk}
  add_mem' hx hy := (augIdealDerivSubalgebra K n k hk).add_mem hx hy
  zero_mem' := (augIdealDerivSubalgebra K n k hk).zero_mem
  smul_mem' c _ hx := (augIdealDerivSubalgebra K n k hk).smul_mem c hx
  lie_mem {x _} hy := fun i ↦ Ideal.pow_le_pow_right (by omega : k ≤ 1 + k - 1)
    (laurentCoeff_lie_mem_pow le_rfl hk x.property hy i)
end AugFiltrationDefs

section AugFiltrationLemmas
variable {K : Type*} {n : ℕ} [CommRing K]
@[simp] theorem mem_augIdealDerivSubalgebra_iff {k : ℕ} {hk : 1 ≤ k}
    {δ : Derivation K (AddMonoidAlgebra K (Fin n → ℤ)) (AddMonoidAlgebra K (Fin n → ℤ))} :
    δ ∈ augIdealDerivSubalgebra K n k hk ↔
      ∀ i : Fin n, AddMonoidAlgebra.single (-Pi.single i 1 : Fin n → ℤ) (1 : K) *
        δ (AddMonoidAlgebra.single (Pi.single i 1 : Fin n → ℤ) 1) ∈
          AddMonoidAlgebra.augIdealAtOne K n ^ k := Iff.rfl

/-- Scaling `wittBasisDeriv i 0` by $f \in \mathfrak{m}^k$ lies in `augIdealDerivSubalgebra K n k
hk`. -/
theorem smul_wittBasisDeriv_mem_augIdealDerivSubalgebra {k : ℕ} (hk : 1 ≤ k)
    {f : AddMonoidAlgebra K (Fin n → ℤ)} (hf : f ∈ AddMonoidAlgebra.augIdealAtOne K n ^ k)
    (i : Fin n) : f • wittBasisDeriv i 0 ∈ augIdealDerivSubalgebra K n k hk := by
  rw [mem_augIdealDerivSubalgebra_iff]; intro j
  have heq : f • wittBasisDeriv i 0 = (laurentCoeffEquiv K n).symm (Pi.single i f) := by
    rw [laurentCoeffEquiv_symm_apply,
      Fintype.sum_eq_single i fun b hb ↦ by simp [Pi.single_eq_of_ne hb]]; simp
  change laurentCoeffEquiv K n (f • wittBasisDeriv i 0) j ∈ _
  rw [heq, LinearEquiv.apply_symm_apply]
  by_cases hij : j = i
  · subst hij; simpa using hf
  · simp [Pi.single_eq_of_ne hij]

/-- Every `wittDeriv u r - wittDeriv u 0` belongs to $\mathfrak{m}\,\mathrm{Der}_K(A)$. -/
theorem wittDeriv_sub_mem_augIdealDerivSubalgebra (u : Fin n → K) (r : Fin n → ℤ) :
    wittDeriv u r - wittDeriv u 0 ∈ augIdealDerivSubalgebra K n 1 le_rfl := by
  rw [wittDeriv_eq_sum u r, wittDeriv_eq_sum u 0, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem (augIdealDerivSubalgebra K n 1 le_rfl).toSubmodule fun i _ ↦ ?_
  rw [show u i • wittBasisDeriv (K := K) i r - u i • wittBasisDeriv i 0 =
      u i • ((AddMonoidAlgebra.single r (1 : K) - 1) • wittBasisDeriv i 0) by
    rw [sub_smul, single_smul_wittBasisDeriv, add_zero, one_smul, one_smul, smul_sub]]
  exact (augIdealDerivSubalgebra K n 1 le_rfl).smul_mem (u i)
    (smul_wittBasisDeriv_mem_augIdealDerivSubalgebra le_rfl
      (by rw [pow_one]; exact AddMonoidAlgebra.single_sub_one_mem_augIdealAtOne r) i)

/-- Filtration bracket law: `⁅𝔪^k Der A, 𝔪^l Der A⁆ ⊆ 𝔪^(k + l - 1) Der A`. -/
theorem lie_mem_augIdealDerivSubalgebra {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    {δ η : Derivation K (AddMonoidAlgebra K (Fin n → ℤ)) (AddMonoidAlgebra K (Fin n → ℤ))}
    (hδ : δ ∈ augIdealDerivSubalgebra K n k hk) (hη : η ∈ augIdealDerivSubalgebra K n l hl) :
    ⁅δ, η⁆ ∈ augIdealDerivSubalgebra K n (k + l - 1) (by omega) := by
  rw [mem_augIdealDerivSubalgebra_iff] at hδ hη ⊢
  exact fun i ↦ laurentCoeff_lie_mem_pow hk hl hδ hη i

@[simp] theorem mem_augIdealDerivIdeal_iff {k : ℕ} {hk : 1 ≤ k}
    {x : augIdealDerivSubalgebra K n 1 le_rfl} :
    x ∈ augIdealDerivIdeal K n k hk ↔
      (x : Derivation K (AddMonoidAlgebra K (Fin n → ℤ)) (AddMonoidAlgebra K (Fin n → ℤ))) ∈
        augIdealDerivSubalgebra K n k hk := Iff.rfl
end AugFiltrationLemmas

section AugFiltrationMain
/-- The `K`-submodule underlying `augIdealDerivSubalgebra K n k hk` equals the `K`-linear span of
`{f • wittBasisDeriv i 0 | f ∈ augIdealAtOne K n ^ k, i : Fin n}`. -/
theorem toSubmodule_augIdealDerivSubalgebra (K : Type*) (n : ℕ) [CommRing K]
    (k : ℕ) (hk : 1 ≤ k) :
    (augIdealDerivSubalgebra K n k hk).toSubmodule =
      Submodule.span K {δ | ∃ f ∈ AddMonoidAlgebra.augIdealAtOne K n ^ k,
        ∃ i : Fin n, f • wittBasisDeriv i 0 = δ} := by
  refine le_antisymm (fun δ hδ ↦ ?_) (Submodule.span_le.mpr ?_)
  · rw [LieSubalgebra.mem_toSubmodule, mem_augIdealDerivSubalgebra_iff] at hδ
    rw [eq_sum_smul_wittBasisDeriv_zero δ]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.subset_span ⟨_, hδ i, i, rfl⟩
  · rintro _ ⟨f, hf, i, rfl⟩; exact smul_wittBasisDeriv_mem_augIdealDerivSubalgebra hk hf i

/-- Ideal bracket containment: `⁅augIdealDerivIdeal K n k hk, augIdealDerivIdeal K n l hl⁆ ≤
augIdealDerivIdeal K n (k + l - 1) _`. -/
theorem lie_augIdealDerivIdeal_le (K : Type*) (n : ℕ) [CommRing K]
    (k l : ℕ) (hk : 1 ≤ k) (hl : 1 ≤ l) :
    ⁅augIdealDerivIdeal K n k hk, augIdealDerivIdeal K n l hl⁆ ≤
      augIdealDerivIdeal K n (k + l - 1) (by omega) := by
  rw [LieSubmodule.lie_le_iff]; exact fun _ hx _ hy ↦ lie_mem_augIdealDerivSubalgebra hk hl hx hy

/-- Over a characteristic-zero field `K`, $\mathfrak{m}^2 \mathrm{Der}_K(A) \subseteq
[\mathfrak{m}\,\mathrm{Der}_K(A), \mathfrak{m}\,\mathrm{Der}_K(A)]$ for all `n`. -/
theorem augIdealDerivIdeal_two_le_derivedSeries (K : Type*) (n : ℕ) [Field K] [CharZero K] :
    augIdealDerivIdeal K n 2 (by omega) ≤
      LieAlgebra.derivedSeries K (augIdealDerivSubalgebra K n 1 le_rfl) 1 := by
  let D' : Submodule K (WDer K n) :=
    (LieAlgebra.derivedSeries K (augIdealDerivSubalgebra K n 1 le_rfl) 1).toSubmodule.map
      (augIdealDerivSubalgebra K n 1 le_rfl).incl.toLinearMap
  let smulBasis (i : Fin n) : LAlg K n →ₗ[K] WDer K n :=
    { toFun := fun f ↦ f • wittBasisDeriv i 0
      map_add' := fun a b ↦ add_smul a b _
      map_smul' := fun c a ↦ smul_assoc c a _ }
  let S (i : Fin n) : Submodule K (LAlg K n) := D'.comap (smulBasis i)
  have hlie_mem : ∀ {f g : LAlg K n} {i j : Fin n},
      f ∈ AddMonoidAlgebra.augIdealAtOne K n → g ∈ AddMonoidAlgebra.augIdealAtOne K n →
      ⁅f • wittBasisDeriv (K := K) i 0, g • wittBasisDeriv (K := K) j 0⁆ ∈ D' :=
    fun {f g i j} hf hg ↦
      ⟨⁅(⟨f • wittBasisDeriv i 0,
            smul_wittBasisDeriv_mem_augIdealDerivSubalgebra le_rfl (by rwa [pow_one]) i⟩ :
            augIdealDerivSubalgebra K n 1 le_rfl),
          ⟨g • wittBasisDeriv j 0,
            smul_wittBasisDeriv_mem_augIdealDerivSubalgebra le_rfl (by rwa [pow_one]) j⟩⁆,
        LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _), rfl⟩
  have hpow : ∀ (j : Fin n) (k : ℕ), 1 ≤ k → ∀ (b : LAlg K n),
      (AddMonoidAlgebra.single (eVec j) (1 : K) - 1) ^ k * b ∈
        AddMonoidAlgebra.augIdealAtOne K n := fun j k hk b ↦
    Ideal.mul_mem_right _ _ (Ideal.pow_le_self (by omega)
      (Ideal.pow_mem_pow (AddMonoidAlgebra.single_sub_one_mem_augIdealAtOne _) k))
  have hoff : ∀ {a i : Fin n}, a ≠ i → ∀ {g : LAlg K n}, g ∈ AddMonoidAlgebra.augIdealAtOne K n →
      (AddMonoidAlgebra.single (eVec a) (1 : K) - 1) * g ∈ S i := fun {a i} hai {g} hg ↦ by
    change ((AddMonoidAlgebra.single (eVec a) (1 : K) - 1) * g) • wittBasisDeriv i 0 ∈ D'
    rw [← wittBasisDeriv_offDiag_comm hai g]
    exact D'.sub_mem
      (hlie_mem (Ideal.mul_mem_right _ _ (AddMonoidAlgebra.single_sub_one_mem_augIdealAtOne _))
        (Ideal.mul_mem_left _ _ hg))
      (hlie_mem (hpow _ 2 (by omega) _) hg)
  have hdiag : ∀ (i : Fin n) (g : LAlg K n),
      (AddMonoidAlgebra.single (eVec i) (1 : K) - 1) ^ 2 * g ∈ S i := fun i g ↦ by
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ hp hq => simpa only [mul_add] using (S i).add_mem hp hq
    | single s c₀ =>
      rw [show (AddMonoidAlgebra.single (eVec i) (1 : K) - 1) ^ 2 * AddMonoidAlgebra.single s c₀ =
          c₀ • ((AddMonoidAlgebra.single (eVec i) (1 : K) - 1) ^ 2 * AddMonoidAlgebra.single s 1) by
        rw [show AddMonoidAlgebra.single s c₀ = c₀ • AddMonoidAlgebra.single s (1 : K) by
          rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one], mul_smul_comm]]
      refine (S i).smul_mem c₀ ?_
      change ((AddMonoidAlgebra.single (eVec i) (1 : K) - 1) ^ 2 * AddMonoidAlgebra.single s 1) •
        wittBasisDeriv i 0 ∈ D'
      have h2 : (-2 : K) • (((AddMonoidAlgebra.single (eVec i) (1 : K) - 1) ^ 2 *
          AddMonoidAlgebra.single s 1) • wittBasisDeriv (K := K) i 0) ∈ D' := by
        rw [← wittBasisDeriv_diag_sq_comm (K := K) i s]
        exact D'.sub_mem
          (hlie_mem (hpow i 2 (by omega) _) (hpow i 1 le_rfl _))
          (hlie_mem (hpow i 1 le_rfl _) (hpow i 2 (by omega) _))
      simpa [inv_smul_smul₀ (neg_ne_zero.mpr (two_ne_zero : (2 : K) ≠ 0))] using
        D'.smul_mem (-2 : K)⁻¹ h2
  have hmemS : ∀ (i : Fin n) {f : LAlg K n},
      f ∈ AddMonoidAlgebra.augIdealAtOne K n ^ 2 → f ∈ S i := fun i {f} hf ↦ by
    rw [sq] at hf
    refine Submodule.mul_induction_on hf (fun x hx y hy ↦ ?_) (fun _ _ hx hy ↦ (S i).add_mem hx hy)
    rw [AddMonoidAlgebra.augIdealAtOne_eq_span, Ideal.mem_span_range_iff_exists_fun] at hx
    obtain ⟨c, rfl⟩ := hx; rw [Finset.sum_mul]
    refine Submodule.sum_mem (S i) fun a _ ↦ ?_
    rw [show c a * (AddMonoidAlgebra.single (eVec a) (1 : K) - 1) * y =
      (AddMonoidAlgebra.single (eVec a) (1 : K) - 1) * (c a * y) by ring]
    have hcay : c a * y ∈ AddMonoidAlgebra.augIdealAtOne K n := Ideal.mul_mem_left _ _ hy
    by_cases hai : a = i
    · subst hai
      rw [AddMonoidAlgebra.augIdealAtOne_eq_span, Ideal.mem_span_range_iff_exists_fun] at hcay
      obtain ⟨d, hd⟩ := hcay; rw [← hd, Finset.mul_sum]
      refine Submodule.sum_mem (S a) fun b _ ↦ ?_
      by_cases hba : b = a
      · subst hba
        rw [show (AddMonoidAlgebra.single (eVec b) (1 : K) - 1) *
            (d b * (AddMonoidAlgebra.single (eVec b) (1 : K) - 1)) =
          (AddMonoidAlgebra.single (eVec b) (1 : K) - 1) ^ 2 * d b by ring]
        exact hdiag b (d b)
      · rw [show (AddMonoidAlgebra.single (eVec a) (1 : K) - 1) *
            (d b * (AddMonoidAlgebra.single (eVec b) (1 : K) - 1)) =
          (AddMonoidAlgebra.single (eVec b) (1 : K) - 1) *
            (d b * (AddMonoidAlgebra.single (eVec a) (1 : K) - 1)) by ring]
        exact hoff hba (Ideal.mul_mem_left _ (d b)
          (AddMonoidAlgebra.single_sub_one_mem_augIdealAtOne _))
    · exact hoff hai hcay
  intro x hx; rw [mem_augIdealDerivIdeal_iff, mem_augIdealDerivSubalgebra_iff] at hx
  have hxD' : x.val ∈ D' := by
    rw [eq_sum_smul_wittBasisDeriv_zero x.val]; exact D'.sum_mem fun i _ ↦ hmemS i (hx i)
  rcases hxD' with ⟨y, hy, hyx⟩; exact Subtype.ext hyx ▸ hy

/-- Lie algebra homomorphism $\mathfrak{m}\,\mathrm{Der}_K(A) \to \mathfrak{gl}_n(K)$ sending
$\delta = \sum_i f_i \cdot D^i(0)$ to $(\mathrm{eval}_1(D^j(0)(f_i)))_{j, i}$. -/
noncomputable def augIdealDerivToMatrix (K : Type*) (n : ℕ) [CommRing K] :
    augIdealDerivSubalgebra K n 1 le_rfl →ₗ⁅K⁆ Matrix (Fin n) (Fin n) K where
  toFun x := Matrix.of fun j i ↦
    AddMonoidAlgebra.evalOneAlgHom K n (wittBasisDeriv j 0 (laurentCoeffEquiv K n x.val i))
  map_add' x y := by
    ext j i; change AddMonoidAlgebra.evalOneAlgHom K n
      (wittBasisDeriv j 0 (laurentCoeffEquiv K n (x.val + y.val) i)) = _
    rw [_root_.map_add, Pi.add_apply, _root_.map_add, _root_.map_add]; rfl
  map_smul' c x := by
    ext j i; change AddMonoidAlgebra.evalOneAlgHom K n
      (wittBasisDeriv j 0 (laurentCoeffEquiv K n (c • x.val) i)) =
      c * AddMonoidAlgebra.evalOneAlgHom K n (wittBasisDeriv j 0 (laurentCoeffEquiv K n x.val i))
    rw [_root_.map_smul, Pi.smul_apply, Derivation.map_smul, _root_.map_smul, smul_eq_mul]
  map_lie' {x y} := by
    ext j i
    have hx0 : ∀ q : Fin n,
        AddMonoidAlgebra.evalOneAlgHom K n (laurentCoeffEquiv K n x.val q) = 0 := fun q ↦
      AddMonoidAlgebra.mem_augIdealAtOne_iff.mp
        (by simpa [pow_one] using (mem_augIdealDerivSubalgebra_iff.mp x.property) q)
    have hy0 : ∀ q : Fin n,
        AddMonoidAlgebra.evalOneAlgHom K n (laurentCoeffEquiv K n y.val q) = 0 := fun q ↦
      AddMonoidAlgebra.mem_augIdealAtOne_iff.mp
        (by simpa [pow_one] using (mem_augIdealDerivSubalgebra_iff.mp y.property) q)
    simp only [LieSubalgebra.coe_bracket, laurentCoeffEquiv_lie, map_sum, map_sub, leibniz,
      smul_eq_mul, map_add, map_mul, hx0, hy0, zero_mul, zero_add, Matrix.of_apply, Ring.lie_def,
      Matrix.sub_apply, Matrix.mul_apply]
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun q _ ↦ by ring

@[simp] theorem augIdealDerivToMatrix_apply {K : Type*} {n : ℕ} [CommRing K]
    (x : augIdealDerivSubalgebra K n 1 le_rfl) (j i : Fin n) :
    augIdealDerivToMatrix K n x j i =
      AddMonoidAlgebra.evalOneAlgHom K n (wittBasisDeriv j 0
        (AddMonoidAlgebra.single (-Pi.single i 1 : Fin n → ℤ) (1 : K) *
          (x : Derivation K (AddMonoidAlgebra K (Fin n → ℤ)) (AddMonoidAlgebra K (Fin n → ℤ)))
            (AddMonoidAlgebra.single (Pi.single i 1 : Fin n → ℤ) 1))) := (rfl)

/-- Explicit matrix image of `wittDeriv u r - wittDeriv u 0` under `augIdealDerivToMatrix`. -/
theorem augIdealDerivToMatrix_apply_wittDeriv_sub {K : Type*} {n : ℕ} [CommRing K]
    (u : Fin n → K) (r : Fin n → ℤ) :
    augIdealDerivToMatrix K n
        ⟨wittDeriv u r - wittDeriv u 0, wittDeriv_sub_mem_augIdealDerivSubalgebra u r⟩ =
      ∑ i : Fin n, ∑ j : Fin n, (u i * (r j : K)) • Matrix.single j i (1 : K) := by
  ext j i
  have hcast : (fun k : Fin n ↦ ((eVec i k : K))) = (Pi.single i 1 : Fin n → K) := by
    ext k; by_cases hki : k = i <;> simp [eVec, hki]
  have hcoeff : AddMonoidAlgebra.single (-eVec i) (1 : K) *
      (wittDeriv u r - wittDeriv u 0) (AddMonoidAlgebra.single (eVec i) 1) =
      u i • (AddMonoidAlgebra.single r (1 : K) - 1) := by
    rw [sub_apply, wittDeriv_apply_single, wittDeriv_apply_single, hcast, dotProduct_single,
      mul_one, zero_add, ← smul_sub, mul_smul_comm, mul_sub, AddMonoidAlgebra.single_mul_single,
      AddMonoidAlgebra.single_mul_single, one_mul, add_comm r (eVec i), ← add_assoc,
      neg_add_cancel, zero_add, ← AddMonoidAlgebra.one_def]
  rw [augIdealDerivToMatrix_apply, sum_matrix_single_apply]
  change AddMonoidAlgebra.evalOneAlgHom K n (wittBasisDeriv j 0
      (AddMonoidAlgebra.single (-eVec i) (1 : K) *
        (wittDeriv u r - wittDeriv u 0) (AddMonoidAlgebra.single (eVec i) 1))) = _
  rw [hcoeff, Derivation.map_smul, map_sub, wittBasisDeriv_apply_single, zero_add, map_one_eq_zero,
    sub_zero, _root_.map_smul, _root_.map_smul, AddMonoidAlgebra.evalOneAlgHom_single, smul_eq_mul,
    smul_eq_mul, mul_one]

/-- `augIdealDerivToMatrix K n` is surjective onto `Matrix (Fin n) (Fin n) K`. -/
theorem augIdealDerivToMatrix_surjective (K : Type*) (n : ℕ) [CommRing K] :
    Function.Surjective (augIdealDerivToMatrix K n) := fun M ↦ by
  have hunit : ∀ i j : Fin n, augIdealDerivToMatrix K n
      ⟨wittDeriv (Pi.single i 1 : Fin n → K) (eVec j) - wittDeriv (Pi.single i 1 : Fin n → K) 0,
        wittDeriv_sub_mem_augIdealDerivSubalgebra _ _⟩ = Matrix.single j i (1 : K) := fun i j ↦ by
    rw [augIdealDerivToMatrix_apply_wittDeriv_sub,
      Fintype.sum_eq_single i fun i' hi' ↦ by simp [Pi.single_eq_of_ne hi'],
      Fintype.sum_eq_single j fun j' hj' ↦ by simp [eVec, Pi.single_eq_of_ne hj']]; simp [eVec]
  refine ⟨∑ i : Fin n, ∑ j : Fin n, M j i •
    ⟨wittDeriv (Pi.single i 1 : Fin n → K) (eVec j) - wittDeriv (Pi.single i 1 : Fin n → K) 0,
      wittDeriv_sub_mem_augIdealDerivSubalgebra _ _⟩, ?_⟩
  simp_rw [map_sum, _root_.map_smul, hunit]; ext j₀ i₀; exact sum_matrix_single_apply _ j₀ i₀

/-- The kernel of `augIdealDerivToMatrix K n` consists precisely of derivations in $\mathfrak{m}^2
\mathrm{Der}_K(A)$. -/
theorem mem_ker_augIdealDerivToMatrix_iff {K : Type*} {n : ℕ} [CommRing K]
    {x : augIdealDerivSubalgebra K n 1 le_rfl} :
    x ∈ (augIdealDerivToMatrix K n).ker ↔
      (x : Derivation K (AddMonoidAlgebra K (Fin n → ℤ)) (AddMonoidAlgebra K (Fin n → ℤ))) ∈
        augIdealDerivSubalgebra K n 2 (by omega) := by
  rw [LieHom.mem_ker, ← Matrix.ext_iff, mem_augIdealDerivSubalgebra_iff]
  refine ⟨fun h i ↦ ?_, fun hx j i ↦ ?_⟩
  · have hmem := sub_sum_evalOne_wittBasisDeriv_mem_sq
      (by simpa only [pow_one, laurentCoeffEquiv_apply] using
        (mem_augIdealDerivSubalgebra_iff.mp x.property) i)
    have hsum : ∑ j : Fin n, AddMonoidAlgebra.evalOneAlgHom K n
        (wittBasisDeriv j 0 (AddMonoidAlgebra.single (-eVec i) (1 : K) *
          x.val (AddMonoidAlgebra.single (eVec i) 1))) •
        (AddMonoidAlgebra.single (eVec j) (1 : K) - 1) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        rw [show AddMonoidAlgebra.evalOneAlgHom K n
          (wittBasisDeriv j 0 (AddMonoidAlgebra.single (-eVec i) (1 : K) *
            x.val (AddMonoidAlgebra.single (eVec i) 1))) = 0 from h j i, zero_smul]
    rwa [hsum, sub_zero] at hmem
  · rw [augIdealDerivToMatrix_apply]
    exact AddMonoidAlgebra.mem_augIdealAtOne_iff.mp
      (by simpa only [pow_one] using map_mem_pow_pred (wittBasisDeriv j 0) (hx i))

@[simp] theorem ker_augIdealDerivToMatrix (K : Type*) (n : ℕ) [CommRing K] :
    (augIdealDerivToMatrix K n).ker = augIdealDerivIdeal K n 2 (by omega) := by
  ext x; exact mem_ker_augIdealDerivToMatrix_iff

/-- Canonical Lie algebra isomorphism $\mathfrak{m}\,\mathrm{Der}_K(A) /
\mathfrak{m}^2\,\mathrm{Der}_K(A) \simeq \mathfrak{gl}_n(K)$. -/
noncomputable def augIdealDerivQuotEquivMatrix (K : Type*) (n : ℕ) [CommRing K] :
    (augIdealDerivSubalgebra K n 1 le_rfl ⧸ augIdealDerivIdeal K n 2 (by omega)) ≃ₗ⁅K⁆
      Matrix (Fin n) (Fin n) K :=
  LieEquiv.ofBijective
    ((augIdealDerivIdeal K n 2 (by omega)).liftQ (augIdealDerivToMatrix K n)
      (ker_augIdealDerivToMatrix K n).symm.le)
    ⟨((augIdealDerivIdeal K n 2 (by omega)).liftQ_injective_iff (augIdealDerivToMatrix K n)
        (ker_augIdealDerivToMatrix K n).symm.le).mpr (ker_augIdealDerivToMatrix K n).le,
      ((augIdealDerivIdeal K n 2 (by omega)).liftQ_surjective_iff (augIdealDerivToMatrix K n)
        (ker_augIdealDerivToMatrix K n).symm.le).mpr (augIdealDerivToMatrix_surjective K n)⟩

@[simp] theorem augIdealDerivQuotEquivMatrix_apply_mk {K : Type*} {n : ℕ} [CommRing K]
    (x : augIdealDerivSubalgebra K n 1 le_rfl) :
    augIdealDerivQuotEquivMatrix K n (LieSubmodule.Quotient.mk x) =
      augIdealDerivToMatrix K n x := by
  dsimp only [augIdealDerivQuotEquivMatrix]
  exact (augIdealDerivIdeal K n 2 (by omega)).liftQ_apply (augIdealDerivToMatrix K n) _ x
end AugFiltrationMain

end Derivation
