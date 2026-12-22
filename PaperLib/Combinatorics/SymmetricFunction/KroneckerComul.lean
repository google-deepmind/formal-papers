module

public import PaperLib.Combinatorics.SymmetricFunction.BiAlphabet
public import PaperLib.RepresentationTheory.SymmetricGroup.Kronecker

import PaperLib.Combinatorics.SymmetricFunction.DualCauchy
import PaperLib.RepresentationTheory.SymmetricGroup.ThreeIrreducibles
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Cauchy

/-!
# Multiset Evaluation and the Kronecker Comultiplication on Symmetric Functions

Over a commutative ring `R`, this module develops multiset evaluation and the internal (Kronecker)
coalgebra structure on `TauCeti.SymmetricFunction R`:

1. **Multiset evaluation** (`TauCeti.SymmetricFunction.evalMultiset`): for a commutative
   `R`-algebra `S` and `m : Multiset S`, the `R`-algebra map `Λ_R →ₐ[R] S` sending `e_{r+1}` to
   `m.esymm (r + 1)`. Reducing multisets via `List.ofFn` relates `evalMultiset` to `specialization`,
   proves that `m₁ + m₂` intertwines `Coalgebra.comul`, and evaluates classical symmetric families.
2. **Kronecker comultiplication `Δ*` and counit `ε*`**
   (`TauCeti.SymmetricFunction.kroneckerComul`, `TauCeti.SymmetricFunction.kroneckerCounit`):
   `kroneckerComul R` sends `e_{r+1}` to `∑_{λ ⊢ r+1} s_λ ⊗ s_{λ'}` and `kroneckerCounit R`
   specializes to one variable at `1`. Split specialization to `Fin d ⊕ Fin e` evaluates on product
   alphabets `(X_i Y_j)`, yielding multiset-product evaluation, cocommutative bialgebra laws,
   `Δ*(p_μ) = p_μ ⊗ p_μ`, `Δ*(h_n) = ∑_{λ ⊢ n} s_λ ⊗ s_λ`, and
   `Δ*(s_λ) = ∑_{μ, ν ⊢ n} g_{μ, ν, λ} (s_μ ⊗ s_ν)` over every commutative ring `R`, together with
   bidegree `(n, n)` concentration in `biSchurCoeff` and `e_2` / `s_{(2, 1)}` benchmarks.

## Main declarations

- `TauCeti.SymmetricFunction.evalMultiset`, `TauCeti.SymmetricFunction.evalMultiset_of_stableEsymm`,
  `TauCeti.SymmetricFunction.evalMultiset_map_univ_eq_aeval_specialization`,
  `TauCeti.SymmetricFunction.evalMultiset_ofFn_eq_aeval_specialization`,
  `TauCeti.SymmetricFunction.evalMultiset_zero`, `TauCeti.SymmetricFunction.evalMultiset_add`,
  `TauCeti.SymmetricFunction.evalMultiset_of_stablePsum`,
  `TauCeti.SymmetricFunction.evalMultiset_of_stablePsumPart`,
  `TauCeti.SymmetricFunction.evalMultiset_of_stableHsymm`,
  `TauCeti.SymmetricFunction.evalMultiset_of_stableSchur`
- `TauCeti.SymmetricFunction.kroneckerComul`, `TauCeti.SymmetricFunction.kroneckerCounit`,
  `TauCeti.SymmetricFunction.splitSpecialization_kroneckerComul`,
  `TauCeti.SymmetricFunction.evalMultiset_product_eq_kroneckerComul`,
  `TauCeti.SymmetricFunction.kroneckerComul_coassoc`,
  `TauCeti.SymmetricFunction.kroneckerComul_cocomm`,
  `TauCeti.SymmetricFunction.rTensor_kroneckerCounit_kroneckerComul`,
  `TauCeti.SymmetricFunction.lTensor_kroneckerCounit_kroneckerComul`
- `TauCeti.SymmetricFunction.kroneckerComul_of_stablePsum`,
  `TauCeti.SymmetricFunction.kroneckerComul_of_stablePsumPart`,
  `TauCeti.SymmetricFunction.kroneckerCounit_of_stablePsum`,
  `TauCeti.SymmetricFunction.kroneckerCounit_of_stablePsumPart`,
  `TauCeti.SymmetricFunction.kroneckerComul_of_stableHsymm`,
  `TauCeti.SymmetricFunction.kroneckerComul_of_stableSchur`,
  `TauCeti.SymmetricFunction.biSchurCoeff_kroneckerComul_of`,
  `TauCeti.SymmetricFunction.isBiSchurPositive_kroneckerComul_of_stableSchur`,
  `TauCeti.SymmetricFunction.kroneckerComul_of_stableEsymm_two`,
  `TauCeti.SymmetricFunction.kroneckerComul_of_stableSchur_singletonSecondRow_one`

## References

* Christopher Ryba, *Kronecker Comultiplication of Stable Characters and Restriction From
  $S_{mn}$ to $S_m \times S_n$*, arXiv:2112.01456 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace TauCeti.SymmetricFunction
open DirectSum Finset MvPolynomial TensorProduct

/-! ### 1. Multiset evaluation of symmetric functions -/

private lemma exists_ofFn_eq_multiset {α : Type*} (m : Multiset α) :
    ∃ (d : ℕ) (z : Fin d → α), (List.ofFn z : Multiset α) = m :=
  Quot.inductionOn m fun l ↦ ⟨l.length, l.get, congrArg Multiset.ofList (List.ofFn_get l)⟩

section EvalMultiset
variable {R S : Type*} [CommRing R] [CommSemiring S] [Algebra R S]

/-- **Multiset evaluation** of symmetric functions: for `m : Multiset S` in a commutative
`R`-algebra `S`, the `R`-algebra map `Λ_R →ₐ[R] S` sending `e_{r+1}` to `m.esymm (r + 1)`. -/
noncomputable def evalMultiset (m : Multiset S) : SymmetricFunction R →ₐ[R] S :=
  (MvPolynomial.aeval fun r : ℕ ↦ m.esymm (r + 1)).comp (esymmAlgEquiv R).symm.toAlgHom

/-- Definitional expansion of `TauCeti.SymmetricFunction.evalMultiset`. -/
theorem evalMultiset_def (m : Multiset S) :
    (evalMultiset m : SymmetricFunction R →ₐ[R] S) =
      (MvPolynomial.aeval fun r : ℕ ↦ m.esymm (r + 1)).comp (esymmAlgEquiv R).symm.toAlgHom := (rfl)

/-- `evalMultiset m` sends `e_n` to `m.esymm n` for every `n : ℕ`. -/
@[simp, grind =] theorem evalMultiset_of_stableEsymm (m : Multiset S) (n : ℕ) :
    evalMultiset m (DirectSum.of _ n (stableEsymm R n)) = m.esymm n := by
  cases n with
  | zero => rw [stableEsymm_zero, of_stableSymmetricOne, map_one, Multiset.esymm_zero]
  | succ r =>
    rw [evalMultiset_def, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      esymmAlgEquiv_symm_of_stableEsymm, aeval_X]

/-- Evaluating `x` on `Finset.univ.val.map z` agrees with `MvPolynomial.aeval z` composed with
`specialization R d`. -/
theorem evalMultiset_map_univ_eq_aeval_specialization {d : ℕ} (z : Fin d → S)
    (x : SymmetricFunction R) :
    evalMultiset (Finset.univ.val.map z) x = MvPolynomial.aeval z (specialization R d x) :=
  DFunLike.congr_fun (algHom_ext (f := evalMultiset (Finset.univ.val.map z))
    (g := (MvPolynomial.aeval z).comp (specialization R d)) fun r ↦ by
      rw [evalMultiset_of_stableEsymm, AlgHom.comp_apply, specialization_of,
        coe_stableSymmetricProj_stableEsymm, aeval_esymm_eq_multiset_esymm]) x

/-- Evaluating `x` on `(List.ofFn z : Multiset S)` agrees with `MvPolynomial.aeval z` composed
with `specialization R d`. -/
@[simp, grind =] theorem evalMultiset_ofFn_eq_aeval_specialization {d : ℕ} (z : Fin d → S)
    (x : SymmetricFunction R) :
    evalMultiset (List.ofFn z : Multiset S) x = MvPolynomial.aeval z (specialization R d x) := by
  rw [← Fin.univ_val_map, evalMultiset_map_univ_eq_aeval_specialization]

/-- Evaluating `x` at `0 : Multiset S` recovers `algebraMap R S (Coalgebra.counit x)`. -/
@[simp, grind =] theorem evalMultiset_zero (x : SymmetricFunction R) :
    evalMultiset (0 : Multiset S) x = algebraMap R S (Coalgebra.counit x) :=
  DFunLike.congr_fun (algHom_ext (f := evalMultiset (0 : Multiset S))
    (g := (Algebra.ofId R S).comp (Bialgebra.counitAlgHom R (SymmetricFunction R))) fun r ↦ by
      rw [evalMultiset_of_stableEsymm,
        Multiset.esymm_of_card_lt (by simp : (0 : Multiset S).card < r + 1),
        AlgHom.comp_apply, Bialgebra.counitAlgHom_apply, counit_of_ne_zero R (Nat.succ_ne_zero r),
        map_zero]) x

private theorem aeval_sum_elim_splitSpecialization {d e : ℕ} (z₁ : Fin d → S) (z₂ : Fin e → S)
    (w : SymmetricFunction R ⊗[R] SymmetricFunction R) :
    MvPolynomial.aeval (Sum.elim z₁ z₂) (splitSpecialization R d e w) =
      Algebra.TensorProduct.productMap (evalMultiset (List.ofFn z₁ : Multiset S))
        (evalMultiset (List.ofFn z₂ : Multiset S)) w := by
  induction w using TensorProduct.inductionOn with
  | tmul a b =>
    simp only [splitSpecialization_tmul, map_mul, aeval_rename,
      Sum.elim_comp_inl, Sum.elim_comp_inr, Algebra.TensorProduct.productMap_apply_tmul,
      evalMultiset_ofFn_eq_aeval_specialization]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- **Alphabet-union formula for `evalMultiset`**: evaluating at `m₁ + m₂` factors through
`Coalgebra.comul`. -/
theorem evalMultiset_add (m₁ m₂ : Multiset S) (x : SymmetricFunction R) :
    evalMultiset (m₁ + m₂) x =
      Algebra.TensorProduct.productMap (evalMultiset m₁) (evalMultiset m₂) (Coalgebra.comul x) := by
  obtain ⟨d, z₁, rfl⟩ := exists_ofFn_eq_multiset m₁
  obtain ⟨e, z₂, rfl⟩ := exists_ofFn_eq_multiset m₂
  rw [← aeval_sum_elim_splitSpecialization, splitSpecialization_comul, aeval_rename]
  have hsum : (List.ofFn z₁ : Multiset S) + (List.ofFn z₂ : Multiset S) =
      Finset.univ.val.map (Sum.elim z₁ z₂ ∘ finSumFinEquiv.symm) := by
    rw [← Fin.univ_val_map, ← Fin.univ_val_map, ← Multiset.map_map,
      Multiset.map_univ_val_equiv finSumFinEquiv.symm, ← univ_disjSum_univ, Finset.val_disjSum,
      Multiset.map_disjSum]; rfl
  rw [hsum, evalMultiset_map_univ_eq_aeval_specialization]

/-- **Multiset evaluation of `p_n`**: for `n ≠ 0`, `evalMultiset m` sends `p_n` to
`∑_{s ∈ m} s^n`. -/
@[simp, grind =] theorem evalMultiset_of_stablePsum {n : ℕ} (hn : n ≠ 0) (m : Multiset S) :
    evalMultiset m (DirectSum.of _ n (stablePsum R hn)) = (m.map (· ^ n)).sum := by
  obtain ⟨d, z, rfl⟩ := exists_ofFn_eq_multiset m
  rw [evalMultiset_ofFn_eq_aeval_specialization, specialization_of,
    coe_stableSymmetricProj_stablePsum, psum, map_sum, ← Fin.univ_val_map, Multiset.map_map]
  simp only [map_pow, aeval_X, Finset.sum_eq_multiset_sum, Function.comp_def]

/-- **Multiset evaluation of `p_μ`**: for `μ ⊢ n`, `evalMultiset m` sends `p_μ` to
`∏_{r ∈ μ} (∑_{s ∈ m} s^r)`. -/
@[simp, grind =] theorem evalMultiset_of_stablePsumPart {n : ℕ} (μ : n.Partition) (m : Multiset S) :
    evalMultiset m (DirectSum.of _ n (stablePsumPart R μ)) =
      (μ.parts.map fun r ↦ (m.map (· ^ r)).sum).prod := by
  rw [of_stablePsumPart, map_multiset_prod, Multiset.map_pmap]
  refine congrArg Multiset.prod ((Multiset.pmap_congr μ.parts fun r _ hr _ ↦
    evalMultiset_of_stablePsum (Nat.pos_iff_ne_zero.mp hr) m).trans
    (Multiset.pmap_eq_map (fun r : ℕ ↦ 0 < r) (fun r ↦ (m.map (· ^ r)).sum) μ.parts
      fun _ hr ↦ μ.parts_pos hr))

/-- Evaluating `h_n` on `Finset.univ.val.map z` agrees with `aeval z (hsymm (Fin d) R n)`. -/
theorem evalMultiset_of_stableHsymm {d : ℕ} (z : Fin d → S) (n : ℕ) :
    evalMultiset (Finset.univ.val.map z) (DirectSum.of _ n (stableHsymm R n)) =
      MvPolynomial.aeval z (MvPolynomial.hsymm (Fin d) R n) := by
  rw [evalMultiset_map_univ_eq_aeval_specialization, specialization_of,
    coe_stableSymmetricProj_stableHsymm]

/-- Evaluating `h_n` on `(List.ofFn z : Multiset S)` agrees with `aeval z (hsymm (Fin d) R n)`. -/
@[grind =] theorem evalMultiset_ofFn_of_stableHsymm {d : ℕ} (z : Fin d → S) (n : ℕ) :
    evalMultiset (List.ofFn z : Multiset S) (DirectSum.of _ n (stableHsymm R n)) =
      MvPolynomial.aeval z (MvPolynomial.hsymm (Fin d) R n) := by
  rw [← Fin.univ_val_map, evalMultiset_of_stableHsymm]

/-- Evaluating `s_μ` on `Finset.univ.val.map z` agrees with `aeval z (schurPoly (Fin d) R μ)`. -/
theorem evalMultiset_of_stableSchur {d n : ℕ} (z : Fin d → S) (μ : n.Partition) :
    evalMultiset (Finset.univ.val.map z) (DirectSum.of _ n (stableSchur R μ)) =
      MvPolynomial.aeval z (schurPoly (Fin d) R μ) := by
  rw [evalMultiset_map_univ_eq_aeval_specialization, specialization_of,
    coe_stableSymmetricProj_stableSchur]

/-- Evaluating `s_μ` on `(List.ofFn z : Multiset S)` agrees with
`aeval z (schurPoly (Fin d) R μ)`. -/
@[grind =] theorem evalMultiset_ofFn_of_stableSchur {d n : ℕ} (z : Fin d → S)
    (μ : n.Partition) :
    evalMultiset (List.ofFn z : Multiset S) (DirectSum.of _ n (stableSchur R μ)) =
      MvPolynomial.aeval z (schurPoly (Fin d) R μ) := by
  rw [← Fin.univ_val_map, evalMultiset_of_stableSchur]

end EvalMultiset

/-! ### 2. The Kronecker comultiplication `Δ*` and counit `ε*` -/

section KroneckerDefs
variable (R : Type*) [CommRing R]

/-- **The Kronecker comultiplication** $\Delta^* : \Lambda_R \to \Lambda_R \otimes_R \Lambda_R$,
sending $e_{r+1}$ to $\sum_{\lambda \vdash r+1} s_\lambda \otimes s_{\lambda'}$. -/
noncomputable def kroneckerComul :
    SymmetricFunction R →ₐ[R] SymmetricFunction R ⊗[R] SymmetricFunction R :=
  (MvPolynomial.aeval fun r : ℕ ↦ ∑ lam : (r + 1).Partition,
    (DirectSum.of _ (r + 1) (stableSchur R lam) : SymmetricFunction R) ⊗ₜ[R]
      DirectSum.of _ (r + 1) (stableSchur R lam.conjugate)).comp (esymmAlgEquiv R).symm.toAlgHom

/-- Definitional expansion of `TauCeti.SymmetricFunction.kroneckerComul`. -/
theorem kroneckerComul_def :
    kroneckerComul R = (MvPolynomial.aeval fun r : ℕ ↦ ∑ lam : (r + 1).Partition,
      (DirectSum.of _ (r + 1) (stableSchur R lam) : SymmetricFunction R) ⊗ₜ[R]
        DirectSum.of _ (r + 1) (stableSchur R lam.conjugate)).comp
      (esymmAlgEquiv R).symm.toAlgHom := (rfl)

/-- **The Kronecker counit** $\varepsilon^* : \Lambda_R \to R$, specializing to a single variable
set equal to $1$. -/
noncomputable def kroneckerCounit : SymmetricFunction R →ₐ[R] R :=
  (MvPolynomial.aeval (fun _ : Fin 1 ↦ (1 : R))).comp (specialization R 1)

/-- Definitional expansion of `TauCeti.SymmetricFunction.kroneckerCounit`. -/
theorem kroneckerCounit_def :
    kroneckerCounit R = (MvPolynomial.aeval (fun _ : Fin 1 ↦ (1 : R))).comp (specialization R 1) :=
  (rfl)

variable {R}

private theorem of_stableSchur_zero (μ : (0 : ℕ).Partition) :
    (DirectSum.of _ 0 (stableSchur R μ) : SymmetricFunction R) = 1 :=
  Subsingleton.elim μ (Nat.Partition.ones 0) ▸ ext_specialization fun d ↦ by
    rw [specialization_of, coe_stableSymmetricProj_stableSchur, schurPoly_ones, esymm_zero, map_one]

/-- **Kronecker coproduct of `e_n`**: $\Delta^*(e_n) = \sum_{\lambda \vdash n} s_\lambda \otimes
s_{\lambda'}$ for all $n \in \mathbb{N}$. -/
@[simp, grind =] theorem kroneckerComul_of_stableEsymm (n : ℕ) :
    kroneckerComul R (DirectSum.of _ n (stableEsymm R n)) =
      ∑ lam : n.Partition, (DirectSum.of _ n (stableSchur R lam) : SymmetricFunction R) ⊗ₜ[R]
        DirectSum.of _ n (stableSchur R lam.conjugate) := by
  cases n with
  | zero =>
    rw [stableEsymm_zero, of_stableSymmetricOne, map_one, Fintype.sum_unique,
      of_stableSchur_zero, of_stableSchur_zero, Algebra.TensorProduct.one_def]
  | succ r =>
    rw [kroneckerComul_def, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      esymmAlgEquiv_symm_of_stableEsymm, aeval_X]

/-- **Kronecker counit of `e_n`**: $\varepsilon^*(e_n) = 1$ for $n \le 1$ and $0$ for $n \ge 2$. -/
@[simp, grind =] theorem kroneckerCounit_of_stableEsymm (n : ℕ) :
    kroneckerCounit R (DirectSum.of _ n (stableEsymm R n)) = if n ≤ 1 then 1 else 0 := by
  rw [kroneckerCounit_def, AlgHom.comp_apply, specialization_of,
    coe_stableSymmetricProj_stableEsymm]
  rcases n with _ | _ | k
  · simp
  · simp [esymm_one]
  · rw [aeval_esymm_eq_multiset_esymm,
      Multiset.esymm_of_card_lt (by simp : ((Finset.univ : Finset (Fin 1)).val.map _).card < k + 2)]
    simp

/-- `kroneckerCounit R` agrees with `evalMultiset ({1} : Multiset R)`. -/
theorem kroneckerCounit_eq_evalMultiset_singleton (x : SymmetricFunction R) :
    kroneckerCounit R x = evalMultiset ({(1 : R)} : Multiset R) x := by
  have h1 : (Finset.univ.val.map (fun _ : Fin 1 ↦ (1 : R))) = ({(1 : R)} : Multiset R) := by
    rw [Fin.univ_val_map, List.ofFn_succ, List.ofFn_zero]; rfl
  rw [← h1, evalMultiset_map_univ_eq_aeval_specialization, kroneckerCounit_def, AlgHom.comp_apply]

end KroneckerDefs

/-! ### 3. Product-alphabet specialization and cocommutative bialgebra laws -/

private lemma multiset_map_product_map {α β γ δ : Type*} (f : α → γ) (g : β → δ)
    (m₁ : Multiset α) (m₂ : Multiset β) :
    (m₁.map f).product (m₂.map g) = (m₁.product m₂).map (Prod.map f g) := by
  change (m₁.map f) ×ˢ (m₂.map g) = (m₁ ×ˢ m₂).map (Prod.map f g)
  induction m₁ using Multiset.induction_on with
  | empty => rfl
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.cons_product, Multiset.cons_product, ih, Multiset.map_add,
      Multiset.map_map, Multiset.map_map]; rfl

private lemma multiset_product_map_mul {S : Type*} [Mul S] {d e : ℕ}
    (z₁ : Fin d → S) (z₂ : Fin e → S) :
    (((List.ofFn z₁ : Multiset S).product (List.ofFn z₂ : Multiset S)).map fun p ↦ p.1 * p.2) =
      Finset.univ.val.map
        (fun i : Fin (d * e) ↦ z₁ (finProdFinEquiv.symm i).1 * z₂ (finProdFinEquiv.symm i).2) := by
  rw [← Fin.univ_val_map, ← Fin.univ_val_map, multiset_map_product_map,
    show (Finset.univ : Finset (Fin d)).val.product (Finset.univ : Finset (Fin e)).val =
      ((Finset.univ : Finset (Fin d)) ×ˢ (Finset.univ : Finset (Fin e))).val from rfl,
    Finset.univ_product_univ, ← Multiset.map_univ_val_equiv finProdFinEquiv.symm,
    Multiset.map_map, Multiset.map_map]; rfl

section ProductAlphabetAndLaws
variable {R : Type*} [CommRing R]

/-- **Product-alphabet specialization of `kroneckerComul`**: specializing the two tensor factors of
$\Delta^*(x)$ to `Fin d` and `Fin e` evaluates $x$ on $X_{\mathrm{inl}(i)} X_{\mathrm{inr}(j)}$
indexed by `Fin (d * e)` via `finProdFinEquiv.symm`. -/
theorem splitSpecialization_kroneckerComul (d e : ℕ) (x : SymmetricFunction R) :
    splitSpecialization R d e (kroneckerComul R x) =
      MvPolynomial.aeval (fun i : Fin (d * e) ↦
        (MvPolynomial.X (Sum.inl (finProdFinEquiv.symm i).1) : MvPolynomial (Fin d ⊕ Fin e) R) *
          MvPolynomial.X (Sum.inr (finProdFinEquiv.symm i).2)) (specialization R (d * e) x) := by
  let ψ : Fin (d * e) → MvPolynomial (Fin d ⊕ Fin e) R := fun i ↦
    MvPolynomial.X (Sum.inl (finProdFinEquiv.symm i).1) *
      MvPolynomial.X (Sum.inr (finProdFinEquiv.symm i).2)
  exact DFunLike.congr_fun (algHom_ext (f := (splitSpecialization R d e).comp (kroneckerComul R))
    (g := (MvPolynomial.aeval ψ).comp (specialization R (d * e))) fun r ↦ by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, kroneckerComul_of_stableEsymm, map_sum]
      simp only [splitSpecialization_tmul, specialization_of, coe_stableSymmetricProj_stableSchur,
        coe_stableSymmetricProj_stableEsymm]
      rw [sum_rename_inl_schurPoly_mul_rename_inr_schurPoly_conjugate,
        ← rename_esymm (Fin d × Fin e) R (r + 1) finProdFinEquiv, aeval_rename]
      exact congrArg (fun f ↦ aeval f (esymm (Fin d × Fin e) R (r + 1)))
        (funext fun p ↦ by dsimp only [ψ, Function.comp_def]; rw [Equiv.symm_apply_apply])) x

/-- **Multiset product formula for `evalMultiset`**: evaluating `x` on the multiset of pairwise
products `{a * b | a ∈ m₁, b ∈ m₂}` factors through `kroneckerComul R x`. -/
theorem evalMultiset_product_eq_kroneckerComul {S : Type*} [CommSemiring S] [Algebra R S]
    (m₁ m₂ : Multiset S) (x : SymmetricFunction R) :
    evalMultiset ((m₁.product m₂).map fun p ↦ p.1 * p.2) x =
      Algebra.TensorProduct.productMap (evalMultiset m₁) (evalMultiset m₂)
        (kroneckerComul R x) := by
  obtain ⟨d, z₁, rfl⟩ := exists_ofFn_eq_multiset m₁
  obtain ⟨e, z₂, rfl⟩ := exists_ofFn_eq_multiset m₂
  rw [← aeval_sum_elim_splitSpecialization, splitSpecialization_kroneckerComul,
    multiset_product_map_mul, evalMultiset_map_univ_eq_aeval_specialization, comp_aeval_apply]
  exact congrArg (fun f ↦ aeval f (specialization R (d * e) x))
    (funext fun _ ↦ by simp only [map_mul, aeval_X, Sum.elim_inl, Sum.elim_inr])

/-- **Cocommutativity of `kroneckerComul`**: swapping the two tensor factors fixes $\Delta^*(x)$. -/
@[simp, grind =] theorem kroneckerComul_cocomm (x : SymmetricFunction R) :
    Algebra.TensorProduct.comm R (SymmetricFunction R) (SymmetricFunction R) (kroneckerComul R x) =
      kroneckerComul R x := by
  let lhsHom := (Algebra.TensorProduct.comm R (SymmetricFunction R)
    (SymmetricFunction R)).toAlgHom.comp (kroneckerComul R)
  exact DFunLike.congr_fun (algHom_ext (f := lhsHom) (g := kroneckerComul R) fun r ↦ by
    simp only [lhsHom, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, kroneckerComul_of_stableEsymm,
      map_sum, Algebra.TensorProduct.comm_tmul]
    have hinv : Function.Involutive (Nat.Partition.conjugate (n := r + 1)) :=
      Nat.Partition.conjugate_conjugate
    exact Fintype.sum_equiv (hinv.toPerm _) _ _ fun _ ↦ by
      rw [Function.Involutive.coe_toPerm, Nat.Partition.conjugate_conjugate]) x

/-- **Left counit law for `(kroneckerComul R, kroneckerCounit R)`**: applying `kroneckerCounit R`
on the left tensor factor of $\Delta^*(x)$ yields $1 \otimes x$. -/
@[simp, grind =] theorem rTensor_kroneckerCounit_kroneckerComul (x : SymmetricFunction R) :
    (kroneckerCounit R).toLinearMap.rTensor (SymmetricFunction R) (kroneckerComul R x) =
      1 ⊗ₜ[R] x := by
  let lhsHom : SymmetricFunction R →ₐ[R] SymmetricFunction R :=
    (Algebra.TensorProduct.lid R (SymmetricFunction R)).toAlgHom.comp
      ((Algebra.TensorProduct.map (kroneckerCounit R) (AlgHom.id R _)).comp (kroneckerComul R))
  have hspec (d : ℕ) (w : BiSym R) : specialization R d
      (Algebra.TensorProduct.lid R (SymmetricFunction R)
        (Algebra.TensorProduct.map (kroneckerCounit R) (AlgHom.id R _) w)) =
      MvPolynomial.aeval (Sum.elim (fun _ : Fin 1 ↦ (1 : MvPolynomial (Fin d) R)) MvPolynomial.X)
        (splitSpecialization R 1 d w) := by
    induction w using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Algebra.TensorProduct.lid_tmul,
        Algebra.smul_def, AlgHom.commutes, map_mul, splitSpecialization_tmul, aeval_rename,
        Sum.elim_comp_inl, Sum.elim_comp_inr, aeval_X_left_apply, kroneckerCounit_def,
        AlgHom.comp_apply]
      have hC : (MvPolynomial.C : R →+* MvPolynomial (Fin d) R).comp
          (MvPolynomial.aeval (R := R) (fun _ : Fin 1 ↦ (1 : R))).toRingHom =
          (MvPolynomial.aeval (R := R)
            (fun _ : Fin 1 ↦ (1 : MvPolynomial (Fin d) R))).toRingHom :=
        MvPolynomial.ringHom_ext (fun _ ↦ by simp) (fun _ ↦ by simp)
      exact congrArg (· * specialization R d b) (DFunLike.congr_fun hC (specialization R 1 a))
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, map_add, hx, hy]
  have hMap : lhsHom = AlgHom.id R (SymmetricFunction R) :=
    algHom_ext (f := lhsHom) (g := AlgHom.id R _) fun r ↦ ext_specialization fun d ↦ by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgHom.id_apply, hspec,
        splitSpecialization_kroneckerComul, comp_aeval_apply, specialization_of, specialization_of,
        coe_stableSymmetricProj_stableEsymm, coe_stableSymmetricProj_stableEsymm]
      let e : Fin (1 * d) ≃ Fin d := finProdFinEquiv.symm.trans (Equiv.uniqueProd (Fin d) (Fin 1))
      rw [← rename_esymm (Fin d) R (r + 1) e.symm, aeval_rename]
      refine (congrArg (fun f ↦ aeval f (esymm (Fin d) R (r + 1))) ?_).trans
        (MvPolynomial.aeval_X_left_apply _)
      funext j; dsimp only [e, Function.comp_def]
      rw [map_mul, aeval_X, aeval_X, Sum.elim_inl, Sum.elim_inr, one_mul]; simp [Equiv.uniqueProd]
  have hrT : (Algebra.TensorProduct.map (kroneckerCounit R) (AlgHom.id R _)).toLinearMap =
      (kroneckerCounit R).toLinearMap.rTensor (SymmetricFunction R) :=
    TensorProduct.ext' fun _ _ ↦ rfl
  refine (Algebra.TensorProduct.lid R (SymmetricFunction R)).injective ?_
  have hx := DFunLike.congr_fun hMap x; dsimp only [lhsHom] at hx
  rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgHom.id_apply,
    ← AlgHom.toLinearMap_apply (Algebra.TensorProduct.map _ _), hrT] at hx
  exact hx.trans (by simp)

/-- **Right counit law for `(kroneckerComul R, kroneckerCounit R)`**: applying `kroneckerCounit R`
on the right tensor factor of $\Delta^*(x)$ yields $x \otimes 1$. -/
@[simp, grind =] theorem lTensor_kroneckerCounit_kroneckerComul (x : SymmetricFunction R) :
    (kroneckerCounit R).toLinearMap.lTensor (SymmetricFunction R) (kroneckerComul R x) =
      x ⊗ₜ[R] 1 := by
  have hcomm : (TensorProduct.comm R R (SymmetricFunction R)).toLinearMap ∘ₗ
      (kroneckerCounit R).toLinearMap.rTensor (SymmetricFunction R) ∘ₗ
      (Algebra.TensorProduct.comm R (SymmetricFunction R) (SymmetricFunction R)).toLinearMap =
      (kroneckerCounit R).toLinearMap.lTensor (SymmetricFunction R) :=
    TensorProduct.ext' fun _ _ ↦ rfl
  rw [← LinearMap.congr_fun hcomm (kroneckerComul R x), LinearMap.comp_apply, LinearMap.comp_apply,
    AlgEquiv.toLinearMap_apply, kroneckerComul_cocomm, rTensor_kroneckerCounit_kroneckerComul,
    LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul]

private theorem splitSpecialization₃_assoc_map_left (c d : ℕ) (w : BiSym R) :
    splitSpecialization₃ R c d d (Algebra.TensorProduct.assoc R R R _ _ _
        (Algebra.TensorProduct.map (kroneckerComul R) (AlgHom.id R _) w)) =
      MvPolynomial.aeval (Sum.elim (fun k : Fin (c * d) ↦
          (MvPolynomial.X (Sum.inl (finProdFinEquiv.symm k).1) :
            MvPolynomial (Fin c ⊕ (Fin d ⊕ Fin d)) R) *
            MvPolynomial.X (Sum.inr (Sum.inl (finProdFinEquiv.symm k).2)))
        (fun j : Fin d ↦ MvPolynomial.X (Sum.inr (Sum.inr j))))
        (splitSpecialization R (c * d) d w) := by
  let φL : MvPolynomial (Fin (c * d) ⊕ Fin d) R →ₐ[R] MvPolynomial (Fin c ⊕ (Fin d ⊕ Fin d)) R :=
    MvPolynomial.aeval (Sum.elim (fun k : Fin (c * d) ↦
        MvPolynomial.X (Sum.inl (finProdFinEquiv.symm k).1) *
          MvPolynomial.X (Sum.inr (Sum.inl (finProdFinEquiv.symm k).2)))
      (fun j : Fin d ↦ MvPolynomial.X (Sum.inr (Sum.inr j))))
  have hF : (splitSpecialization₃ R c d d).toLinearMap ∘ₗ
      (Algebra.TensorProduct.assoc R R R _ _ _).toLinearMap ∘ₗ
      (Algebra.TensorProduct.map (kroneckerComul R) (AlgHom.id R _)).toLinearMap =
      φL.toLinearMap ∘ₗ (splitSpecialization R (c * d) d).toLinearMap :=
    TensorProduct.ext' fun a b ↦ by
      have hassoc : Algebra.TensorProduct.assoc R R R _ _ _ (kroneckerComul R a ⊗ₜ[R] b) =
          TensorProduct.assoc R _ _ _ (kroneckerComul R a ⊗ₜ[R] b) := rfl
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgEquiv.toLinearMap_apply,
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply, hassoc, splitSpecialization₃_assoc_tmul,
        splitSpecialization_kroneckerComul, splitSpecialization_tmul, map_mul]
      congr 1
      · rw [rename_eq_aeval, comp_aeval_apply, aeval_rename]
        exact congrArg (fun f ↦ aeval f (specialization R (c * d) a))
          (funext fun _ ↦ by
            dsimp only [φL, Function.comp_def]; rw [map_mul, aeval_X, aeval_X]; rfl)
      · rw [aeval_rename, rename_eq_aeval]
        exact congrArg (fun f ↦ aeval f (specialization R d b)) (funext fun _ ↦ rfl)
  exact LinearMap.congr_fun hF w

private theorem splitSpecialization₃_map_right (c d : ℕ) (w : BiSym R) :
    splitSpecialization₃ R c d d
        (Algebra.TensorProduct.map (AlgHom.id R _) (kroneckerComul R) w) =
      MvPolynomial.aeval (Sum.elim
        (fun i : Fin c ↦ (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin c ⊕ (Fin d ⊕ Fin d)) R))
        (fun k : Fin (d * d) ↦ MvPolynomial.X (Sum.inr (Sum.inl (finProdFinEquiv.symm k).1)) *
          MvPolynomial.X (Sum.inr (Sum.inr (finProdFinEquiv.symm k).2))))
        (splitSpecialization R c (d * d) w) := by
  let φR : MvPolynomial (Fin c ⊕ Fin (d * d)) R →ₐ[R] MvPolynomial (Fin c ⊕ (Fin d ⊕ Fin d)) R :=
    MvPolynomial.aeval (Sum.elim (fun i : Fin c ↦ MvPolynomial.X (Sum.inl i))
      (fun k : Fin (d * d) ↦ MvPolynomial.X (Sum.inr (Sum.inl (finProdFinEquiv.symm k).1)) *
        MvPolynomial.X (Sum.inr (Sum.inr (finProdFinEquiv.symm k).2))))
  have hF : (splitSpecialization₃ R c d d).toLinearMap ∘ₗ
      (Algebra.TensorProduct.map (AlgHom.id R _) (kroneckerComul R)).toLinearMap =
      φR.toLinearMap ∘ₗ (splitSpecialization R c (d * d)).toLinearMap :=
    TensorProduct.ext' fun a b ↦ by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply, splitSpecialization₃_tmul, splitSpecialization_kroneckerComul,
        splitSpecialization_tmul, map_mul]
      congr 1
      · rw [aeval_rename, rename_eq_aeval]
        exact congrArg (fun f ↦ aeval f (specialization R c a)) (funext fun _ ↦ rfl)
      · rw [rename_eq_aeval, comp_aeval_apply, aeval_rename]
        exact congrArg (fun f ↦ aeval f (specialization R (d * d) b))
          (funext fun _ ↦ by
            dsimp only [φR, Function.comp_def]; rw [map_mul, aeval_X, aeval_X]; rfl)
  exact LinearMap.congr_fun hF w

/-- **Coassociativity of `kroneckerComul`**:
$(\mathrm{id} \otimes \Delta^*)(\Delta^*(x)) =
\mathrm{assoc}((\Delta^* \otimes \mathrm{id})(\Delta^*(x)))$. -/
theorem kroneckerComul_coassoc (x : SymmetricFunction R) :
    Algebra.TensorProduct.assoc R R R (SymmetricFunction R) (SymmetricFunction R)
        (SymmetricFunction R)
        (Algebra.TensorProduct.map (kroneckerComul R) (AlgHom.id R _) (kroneckerComul R x)) =
      Algebra.TensorProduct.map (AlgHom.id R _) (kroneckerComul R) (kroneckerComul R x) := by
  let A := SymmetricFunction R
  let lhsHom : A →ₐ[R] A ⊗[R] (A ⊗[R] A) := (Algebra.TensorProduct.assoc R R R A A A).toAlgHom.comp
    ((Algebra.TensorProduct.map (kroneckerComul R) (AlgHom.id R A)).comp (kroneckerComul R))
  let rhsHom : A →ₐ[R] A ⊗[R] (A ⊗[R] A) :=
    (Algebra.TensorProduct.map (AlgHom.id R A) (kroneckerComul R)).comp (kroneckerComul R)
  exact DFunLike.congr_fun (algHom_ext (f := lhsHom) (g := rhsHom) fun r ↦
    ext_splitSpecialization₃ R fun d ↦ by
      dsimp only [lhsHom, rhsHom, A]
      rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
        splitSpecialization₃_assoc_map_left, splitSpecialization₃_map_right,
        splitSpecialization_kroneckerComul, splitSpecialization_kroneckerComul, comp_aeval_apply,
        comp_aeval_apply, specialization_of, specialization_of,
        coe_stableSymmetricProj_stableEsymm, coe_stableSymmetricProj_stableEsymm]
      let eL : (Fin d × Fin d) × Fin d ≃ Fin ((d * d) * d) :=
        (Equiv.prodCongr finProdFinEquiv (Equiv.refl (Fin d))).trans finProdFinEquiv
      let eR : Fin d × (Fin d × Fin d) ≃ Fin (d * (d * d)) :=
        (Equiv.prodCongr (Equiv.refl (Fin d)) finProdFinEquiv).trans finProdFinEquiv
      rw [← rename_esymm ((Fin d × Fin d) × Fin d) R (r + 1) eL,
        ← rename_esymm (Fin d × (Fin d × Fin d)) R (r + 1) eR,
        ← rename_esymm ((Fin d × Fin d) × Fin d) R (r + 1)
          (Equiv.prodAssoc (Fin d) (Fin d) (Fin d)), aeval_rename, aeval_rename, aeval_rename]
      refine congrArg (fun f ↦ aeval f (esymm ((Fin d × Fin d) × Fin d) R (r + 1)))
        (funext fun ⟨⟨_, _⟩, _⟩ ↦ ?_)
      dsimp only [eL, eR, Function.comp_def, Equiv.trans_apply]
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      simp only [Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, Equiv.prodAssoc_apply,
        Equiv.symm_apply_apply, map_mul, aeval_X, Sum.elim_inl, Sum.elim_inr, mul_assoc]) x

end ProductAlphabetAndLaws

/-! ### 4. Action on power sums, complete homogeneous functions, and Schur functions -/

section ClassicalFamilies
variable {R : Type*} [CommRing R]

/-- **Kronecker coproduct of `p_n`**: for $n \ne 0$, $\Delta^*(p_n) = p_n \otimes p_n$. -/
@[simp, grind =] theorem kroneckerComul_of_stablePsum {n : ℕ} (hn : n ≠ 0) :
    kroneckerComul R (DirectSum.of _ n (stablePsum R hn)) =
      (DirectSum.of _ n (stablePsum R hn) : SymmetricFunction R) ⊗ₜ[R]
        DirectSum.of _ n (stablePsum R hn) :=
  ext_splitSpecialization R fun d ↦ by
    rw [splitSpecialization_kroneckerComul, splitSpecialization_tmul, specialization_of,
      specialization_of]
    simp only [coe_stableSymmetricProj_stablePsum, psum, map_sum, map_pow, rename_X, aeval_X]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Equiv.symm_apply_apply, mul_pow]

private lemma multiset_prod_map_tmul {α : Type*} (s : Multiset α) (f g : α → SymmetricFunction R) :
    (s.map fun a ↦ f a ⊗ₜ[R] g a).prod = (s.map f).prod ⊗ₜ[R] (s.map g).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [Algebra.TensorProduct.one_def]
  | cons a t ih => simp [ih, Algebra.TensorProduct.tmul_mul_tmul]

/-- **Kronecker coproduct of `p_μ`**: $\Delta^*(p_\mu) = p_\mu \otimes p_\mu$ for $\mu \vdash n$. -/
@[simp, grind =] theorem kroneckerComul_of_stablePsumPart {n : ℕ} (μ : n.Partition) :
    kroneckerComul R (DirectSum.of _ n (stablePsumPart R μ)) =
      (DirectSum.of _ n (stablePsumPart R μ) : SymmetricFunction R) ⊗ₜ[R]
        DirectSum.of _ n (stablePsumPart R μ) := by
  let g (x : {k : ℕ // k ∈ μ.parts}) : SymmetricFunction R :=
    DirectSum.of _ x.val (stablePsum R (Nat.pos_iff_ne_zero.mp (μ.parts_pos x.property)))
  have hpmap : (Multiset.pmap (fun k hk ↦ DirectSum.of _ k (stablePsum R (Nat.pos_iff_ne_zero.mp
      hk))) μ.parts (fun _ hk ↦ μ.parts_pos hk)).prod = (μ.parts.attach.map g).prod :=
    congrArg Multiset.prod (Multiset.pmap_eq_map_attach _ _ _)
  rw [of_stablePsumPart, hpmap, map_multiset_prod, Multiset.map_map,
    show μ.parts.attach.map (kroneckerComul R ∘ g) = μ.parts.attach.map (fun x ↦ g x ⊗ₜ[R] g x) from
      Multiset.map_congr rfl fun x _ ↦
        kroneckerComul_of_stablePsum (Nat.pos_iff_ne_zero.mp (μ.parts_pos x.property)),
    multiset_prod_map_tmul]

/-- **Kronecker counit of `p_n`**: for $n \ne 0$, $\varepsilon^*(p_n) = 1$. -/
@[simp, grind =] theorem kroneckerCounit_of_stablePsum {n : ℕ} (hn : n ≠ 0) :
    kroneckerCounit R (DirectSum.of _ n (stablePsum R hn)) = 1 := by
  rw [kroneckerCounit_def, AlgHom.comp_apply, specialization_of,
    coe_stableSymmetricProj_stablePsum, psum, map_sum, Fintype.sum_unique]; simp

/-- **Kronecker counit of `p_μ`**: $\varepsilon^*(p_\mu) = 1$ for every $\mu \vdash n$. -/
@[simp, grind =] theorem kroneckerCounit_of_stablePsumPart {n : ℕ} (μ : n.Partition) :
    kroneckerCounit R (DirectSum.of _ n (stablePsumPart R μ)) = 1 := by
  rw [of_stablePsumPart, Multiset.pmap_eq_map_attach, map_multiset_prod, Multiset.map_map]
  exact Multiset.prod_eq_one fun x hx ↦ by
    obtain ⟨y, -, rfl⟩ := Multiset.mem_map.mp hx
    exact kroneckerCounit_of_stablePsum (Nat.pos_iff_ne_zero.mp (μ.parts_pos y.property))

/-- **Kronecker counit of `h_n`**: $\varepsilon^*(h_n) = 1$ for all $n \in \mathbb{N}$. -/
@[simp, grind =] theorem kroneckerCounit_of_stableHsymm (n : ℕ) :
    kroneckerCounit R (DirectSum.of _ n (stableHsymm R n)) = 1 := by
  rw [kroneckerCounit_def, AlgHom.comp_apply, specialization_of,
    coe_stableSymmetricProj_stableHsymm, aeval_eq_eval, eval_hsymm]
  let : Unique (Sym (Fin 1) n) := ⟨⟨Sym.replicate n 0⟩, fun s ↦
    Sym.ext (Multiset.eq_replicate.mpr ⟨s.property, fun x _ ↦ Subsingleton.elim x 0⟩)⟩
  rw [Fintype.sum_unique]
  exact Multiset.prod_eq_one fun x hx ↦ by obtain ⟨_, -, rfl⟩ := Multiset.mem_map.mp hx; rfl

/-- **Kronecker coproduct of `h_n`**: $\Delta^*(h_n) = \sum_{\lambda \vdash n} s_\lambda \otimes
s_\lambda$ via the ordinary Cauchy identity. -/
@[simp, grind =] theorem kroneckerComul_of_stableHsymm (n : ℕ) :
    kroneckerComul R (DirectSum.of _ n (stableHsymm R n)) =
      ∑ lam : n.Partition, (DirectSum.of _ n (stableSchur R lam) : SymmetricFunction R) ⊗ₜ[R]
        DirectSum.of _ n (stableSchur R lam) :=
  ext_splitSpecialization R fun d ↦ by
    rw [splitSpecialization_kroneckerComul, specialization_of, coe_stableSymmetricProj_stableHsymm,
      map_sum]
    simp only [splitSpecialization_tmul, specialization_of, coe_stableSymmetricProj_stableSchur,
      rename_eq_aeval]
    rw [sum_aeval_schurPoly_mul_aeval_schurPoly (σ := Fin d) (τ := Fin d) (R := R)
        (MvPolynomial.X ∘ Sum.inl) (MvPolynomial.X ∘ Sum.inr) n,
      ← rename_hsymm (Fin d × Fin d) R n finProdFinEquiv, aeval_rename]
    exact congrArg (fun f ↦ aeval f (MvPolynomial.hsymm (Fin d × Fin d) R n))
      (funext fun p ↦ by dsimp only [Function.comp_def]; rw [Equiv.symm_apply_apply])

/-- Intertwining of `kroneckerComul` with `omega` on the right tensor factor:
$\Delta^*(\omega(x)) = (\mathrm{id} \otimes \omega)(\Delta^*(x))$. -/
theorem kroneckerComul_omega_eq_map_right (x : SymmetricFunction R) :
    kroneckerComul R (omega R x) =
      Algebra.TensorProduct.map (AlgHom.id R _) (omega R).toAlgHom (kroneckerComul R x) := by
  let lhsHom := (kroneckerComul R).comp (omega R).toAlgHom
  let rhsHom := (Algebra.TensorProduct.map (AlgHom.id R _) (omega R).toAlgHom).comp
    (kroneckerComul R)
  exact DFunLike.congr_fun (algHom_ext (f := lhsHom) (g := rhsHom) fun r ↦ by
    simp only [lhsHom, rhsHom, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, omega_of_stableEsymm,
      kroneckerComul_of_stableHsymm, kroneckerComul_of_stableEsymm, map_sum,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply, omega_of_stableSchur,
      Nat.Partition.conjugate_conjugate]) x

/-- Intertwining of `kroneckerComul` with `omega` on the left tensor factor:
$\Delta^*(\omega(x)) = (\omega \otimes \mathrm{id})(\Delta^*(x))$. -/
theorem kroneckerComul_omega_eq_map_left (x : SymmetricFunction R) :
    kroneckerComul R (omega R x) =
      Algebra.TensorProduct.map (omega R).toAlgHom (AlgHom.id R _) (kroneckerComul R x) := by
  let lhsHom := (kroneckerComul R).comp (omega R).toAlgHom
  let rhsHom := (Algebra.TensorProduct.map (omega R).toAlgHom (AlgHom.id R _)).comp
    (kroneckerComul R)
  exact DFunLike.congr_fun (algHom_ext (f := lhsHom) (g := rhsHom) fun r ↦ by
    simp only [lhsHom, rhsHom, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, omega_of_stableEsymm,
      kroneckerComul_of_stableHsymm, kroneckerComul_of_stableEsymm, map_sum,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply, omega_of_stableSchur]
    have hinv : Function.Involutive (Nat.Partition.conjugate (n := r + 1)) :=
      Nat.Partition.conjugate_conjugate
    exact (Fintype.sum_equiv (hinv.toPerm _) _ _ fun _ ↦ by
      rw [Function.Involutive.coe_toPerm]).symm) x

/-- Simultaneous action of `omega` on both tensor factors fixes `kroneckerComul R x`. -/
@[simp, grind =] theorem map_omega_omega_kroneckerComul (x : SymmetricFunction R) :
    Algebra.TensorProduct.map (omega R).toAlgHom (omega R).toAlgHom (kroneckerComul R x) =
      kroneckerComul R x := by
  have hcomp : Algebra.TensorProduct.map (omega R).toAlgHom (omega R).toAlgHom =
      (Algebra.TensorProduct.map (omega R).toAlgHom (AlgHom.id R _)).comp
        (Algebra.TensorProduct.map (AlgHom.id R _) (omega R).toAlgHom) :=
    AlgHom.toLinearMap_injective (TensorProduct.ext' fun _ _ ↦ rfl)
  rw [hcomp, AlgHom.comp_apply, ← kroneckerComul_omega_eq_map_right,
    ← kroneckerComul_omega_eq_map_left, omega_omega]

private theorem biSchurCoeff_sum_sum_biSchur {n : ℕ} (c : n.Partition → n.Partition → R)
    (mu nu : n.Partition) :
    biSchurCoeff R mu nu (∑ α : n.Partition, ∑ β : n.Partition, c α β • biSchur R α β) =
      c mu nu := by
  simp_rw [map_sum, map_smul, biSchurCoeff_biSchur, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hin (α : n.Partition) : (∑ β : n.Partition,
      if (⟨n, α⟩ : Σ k : ℕ, k.Partition) = ⟨n, mu⟩ ∧ (⟨n, β⟩ : Σ k : ℕ, k.Partition) = ⟨n, nu⟩
      then c α β else 0) = if α = mu then c mu nu else 0 := by
    simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]
    by_cases hα : α = mu
    · subst hα; simp
    · simp [hα]
  simp_rw [hin]; simp

private theorem kroneckerComul_of_stableSchur_int {n : ℕ} (lam : n.Partition) :
    kroneckerComul ℤ (DirectSum.of _ n (stableSchur ℤ lam)) =
      ∑ mu : n.Partition, ∑ nu : n.Partition,
        (spechtKroneckerCoeff mu nu lam : ℤ) • biSchur ℤ mu nu := by
  let cycPart (π : Equiv.Perm (Fin n)) : n.Partition :=
    (partitionEquivConjClasses n).symm (ConjClasses.mk π)
  have hchar (mu : n.Partition) (π : Equiv.Perm (Fin n)) :
      spechtCharValue mu (cycPart π) = spechtChar mu π :=
    spechtCharValue_eq_spechtChar mu (cycPart π)
      ((partitionEquivConjClasses n).apply_symm_apply (ConjClasses.mk π)).symm
  have hinv : n.factorial • stableSchur ℤ lam =
      ∑ π : Equiv.Perm (Fin n), spechtChar lam π • stablePsumPart ℤ (cycPart π) :=
    stableSymmetricSubmodule_ext fun d ↦ Subtype.ext <| by
      let sub := (symmetricHomogeneousSubmodule (Fin d) ℤ n).subtype
      change sub (stableSymmetricProj ℤ n d (n.factorial • stableSchur ℤ lam)) = sub
        (stableSymmetricProj ℤ n d (∑ π, spechtChar lam π • stablePsumPart ℤ (cycPart π)))
      rw [map_nsmul, map_nsmul, Submodule.subtype_apply, coe_stableSymmetricProj_stableSchur,
        map_sum, map_sum, ← sum_spechtChar_smul_psumPart (σ := Fin d) ℤ lam]
      refine Finset.sum_congr rfl fun π _ ↦ ?_
      rw [map_zsmul, map_zsmul, Submodule.subtype_apply,
        coe_stableSymmetricProj_stablePsumPart]
      exact congrArg (spechtChar lam π • ·)
        (by rw [psumPart, psumPart, parts_partitionEquivConjClasses_symm_mk])
  let ofN := DirectSum.lof ℤ ℕ (fun k ↦ stableSymmetricSubmodule ℤ k) n
  refine ext_biSchurCoeff fun {a b} α β ↦ ?_
  refine mul_left_cancel₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero : (n.factorial : ℤ) ≠ 0) ?_
  have hL : (n.factorial : ℤ) *
      biSchurCoeff ℤ α β (kroneckerComul ℤ (DirectSum.of _ n (stableSchur ℤ lam))) =
      ∑ π : Equiv.Perm (Fin n), spechtChar lam π * biSchurCoeff ℤ α β
        ((DirectSum.of _ n (stablePsumPart ℤ (cycPart π)) : SymmetricFunction ℤ) ⊗ₜ[ℤ]
          DirectSum.of _ n (stablePsumPart ℤ (cycPart π))) := by
    change (n.factorial : ℤ) * biSchurCoeff ℤ α β (kroneckerComul ℤ (ofN (stableSchur ℤ lam))) = _
    rw [← nsmul_eq_mul, ← map_nsmul, ← map_nsmul, ← map_nsmul, hinv, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [map_zsmul, map_zsmul, map_zsmul, zsmul_eq_mul]
    exact congrArg (spechtChar lam π * biSchurCoeff ℤ α β ·)
      (kroneckerComul_of_stablePsumPart (cycPart π))
  rw [hL]
  by_cases hab : a = n ∧ b = n
  · rcases hab with ⟨ha, hb⟩; subst a; subst b
    rw [biSchurCoeff_sum_sum_biSchur, factorial_mul_spechtKroneckerCoeff_eq_sum_spechtChar]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [biSchurCoeff_tmul, DirectSum.of_eq_same, stableSchurBasis_repr_stablePsumPart,
      stableSchurBasis_repr_stablePsumPart, hchar, hchar, Int.cast_id, Int.cast_id]; ring
  · have hL0 : (∑ π : Equiv.Perm (Fin n), spechtChar lam π * biSchurCoeff ℤ α β
          ((DirectSum.of _ n (stablePsumPart ℤ (cycPart π)) : SymmetricFunction ℤ) ⊗ₜ[ℤ]
            DirectSum.of _ n (stablePsumPart ℤ (cycPart π)))) = 0 :=
      Finset.sum_eq_zero fun π _ ↦ by
        rw [biSchurCoeff_tmul]
        by_cases ha : a = n
        · rw [DirectSum.of_eq_of_ne _ _ _ (fun hb ↦ hab ⟨ha, hb⟩), map_zero, _root_.zero_apply,
            mul_zero, mul_zero]
        · rw [DirectSum.of_eq_of_ne _ _ _ ha, map_zero, _root_.zero_apply, zero_mul, mul_zero]
    rw [hL0, map_sum, Finset.sum_eq_zero fun _ _ ↦ by
      rw [map_sum]; exact Finset.sum_eq_zero fun _ _ ↦ by
        rw [map_smul, biSchurCoeff_biSchur, ite_eq_right_iff.mpr fun ⟨h₁, h₂⟩ ↦
          (hab ⟨(congrArg Sigma.fst h₁).symm, (congrArg Sigma.fst h₂).symm⟩).elim, smul_zero],
      mul_zero]

/-- **Kronecker coproduct of a Schur function**: for every commutative ring $R$ and partition
$\lambda \vdash n$,
$\Delta^*(s_\lambda) = \sum_{\mu \vdash n} \sum_{\nu \vdash n} g_{\mu, \nu, \lambda}
(s_\mu \otimes s_\nu)$. -/
theorem kroneckerComul_of_stableSchur {n : ℕ} (lam : n.Partition) :
    kroneckerComul R (DirectSum.of _ n (stableSchur R lam)) =
      ∑ mu : n.Partition, ∑ nu : n.Partition, (spechtKroneckerCoeff mu nu lam : R) •
        ((DirectSum.of _ n (stableSchur R mu) : SymmetricFunction R) ⊗ₜ[R]
          DirectSum.of _ n (stableSchur R nu)) :=
  ext_splitSpecialization R fun d ↦ by
    have hZ := congrArg (MvPolynomial.map (Int.castRingHom R))
      (congrArg (splitSpecialization ℤ d d) (kroneckerComul_of_stableSchur_int lam))
    have hLHS : MvPolynomial.map (Int.castRingHom R)
        (splitSpecialization ℤ d d (kroneckerComul ℤ (DirectSum.of _ n (stableSchur ℤ lam)))) =
        splitSpecialization R d d (kroneckerComul R (DirectSum.of _ n (stableSchur R lam))) := by
      rw [splitSpecialization_kroneckerComul, splitSpecialization_kroneckerComul,
        specialization_of, specialization_of, coe_stableSymmetricProj_stableSchur,
        coe_stableSymmetricProj_stableSchur]
      have hcomm : (MvPolynomial.map (Int.castRingHom R)).comp
          (MvPolynomial.aeval (R := ℤ) (fun i : Fin (d * d) ↦
            (MvPolynomial.X (Sum.inl (finProdFinEquiv.symm i).1) : MvPolynomial (Fin d ⊕ Fin d) ℤ) *
              MvPolynomial.X (Sum.inr (finProdFinEquiv.symm i).2))).toRingHom =
          (MvPolynomial.aeval (R := R) (fun i : Fin (d * d) ↦
            (MvPolynomial.X (Sum.inl (finProdFinEquiv.symm i).1) : MvPolynomial (Fin d ⊕ Fin d) R) *
              MvPolynomial.X (Sum.inr (finProdFinEquiv.symm i).2))).toRingHom.comp
            (MvPolynomial.map (Int.castRingHom R)) :=
        MvPolynomial.ringHom_ext (fun _ ↦ by simp) (fun _ ↦ by simp)
      have hc := DFunLike.congr_fun hcomm (schurPoly (Fin (d * d)) ℤ lam)
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hc
      exact hc.trans (by rw [map_schurPoly lam (Int.castRingHom R)])
    have hRHS : MvPolynomial.map (Int.castRingHom R) (splitSpecialization ℤ d d
          (∑ mu : n.Partition, ∑ nu : n.Partition,
            (spechtKroneckerCoeff mu nu lam : ℤ) • biSchur ℤ mu nu)) =
        splitSpecialization R d d (∑ mu : n.Partition, ∑ nu : n.Partition,
          (spechtKroneckerCoeff mu nu lam : R) •
            ((DirectSum.of _ n (stableSchur R mu) : SymmetricFunction R) ⊗ₜ[R]
              DirectSum.of _ n (stableSchur R nu))) := by
      rw [map_sum, map_sum, map_sum]; refine Finset.sum_congr rfl fun mu _ ↦ ?_
      rw [map_sum, map_sum, map_sum]; refine Finset.sum_congr rfl fun nu _ ↦ ?_
      rw [biSchur_def, Nat.cast_smul_eq_nsmul ℤ, Nat.cast_smul_eq_nsmul R, map_nsmul, map_nsmul,
        map_nsmul, splitSpecialization_tmul, splitSpecialization_tmul, specialization_of,
        specialization_of, specialization_of, specialization_of,
        coe_stableSymmetricProj_stableSchur, coe_stableSymmetricProj_stableSchur,
        coe_stableSymmetricProj_stableSchur, coe_stableSymmetricProj_stableSchur, map_mul,
        map_rename, map_rename, map_schurPoly mu (Int.castRingHom R),
        map_schurPoly nu (Int.castRingHom R)]
    exact hLHS.symm.trans (hZ.trans hRHS)

/-- Bi-Schur `(μ, ν)`-coordinate of $\Delta^*(s_\lambda)$ in common degree $n$ equals
`spechtKroneckerCoeff μ ν λ`. -/
@[simp, grind =] theorem biSchurCoeff_kroneckerComul_of_stableSchur_same {n : ℕ}
    (mu nu lam : n.Partition) :
    biSchurCoeff R mu nu (kroneckerComul R (DirectSum.of _ n (stableSchur R lam))) =
      (spechtKroneckerCoeff mu nu lam : R) := by
  rw [kroneckerComul_of_stableSchur]
  simp_rw [← biSchur_def]
  exact biSchurCoeff_sum_sum_biSchur _ _ _

/-- **Bi-Schur coordinate formula and bidegree `(n, n)` concentration** for `kroneckerComul` on a
homogeneous symmetric function $f \in \Lambda_R^n$: `biSchurCoeff R mu nu (Δ*(f))` vanishes unless
both `mu` and `nu` are partitions of `n`. -/
theorem biSchurCoeff_kroneckerComul_of {a b n : ℕ} (mu : a.Partition) (nu : b.Partition)
    (f : stableSymmetricSubmodule R n) :
    biSchurCoeff R mu nu (kroneckerComul R (DirectSum.of _ n f)) =
      if h : a = n ∧ b = n then ∑ lam : n.Partition, (stableSchurBasis R n).repr f lam *
        (spechtKroneckerCoeff (h.1 ▸ mu) (h.2 ▸ nu) lam : R) else 0 := by
  let ofN := DirectSum.lof R ℕ (fun k ↦ stableSymmetricSubmodule R k) n
  have hf : DirectSum.of (fun k ↦ stableSymmetricSubmodule R k) n f = ∑ lam : n.Partition,
      (stableSchurBasis R n).repr f lam • DirectSum.of _ n (stableSchur R lam) := by
    change ofN f = ∑ lam : n.Partition, (stableSchurBasis R n).repr f lam • ofN (stableSchur R lam)
    conv_lhs => rw [← (stableSchurBasis R n).sum_repr f]
    rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [stableSchurBasis_apply, map_smul]
  rw [hf, map_sum, map_sum]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [map_smul, map_smul, biSchurCoeff_kroneckerComul_of_stableSchur_same, smul_eq_mul]
  · refine Finset.sum_eq_zero fun _ _ ↦ ?_
    rw [map_smul, map_smul, kroneckerComul_of_stableSchur, map_sum]
    simp_rw [map_sum, map_smul, ← biSchur_def, biSchurCoeff_biSchur]
    have hzero (α β : n.Partition) : (if (⟨n, α⟩ : Σ k : ℕ, k.Partition) = ⟨a, mu⟩ ∧
        (⟨n, β⟩ : Σ k : ℕ, k.Partition) = ⟨b, nu⟩ then (1 : R) else 0) = 0 :=
      ite_eq_right_iff.mpr fun ⟨h₁, h₂⟩ ↦
        (h ⟨(congrArg Sigma.fst h₁).symm, (congrArg Sigma.fst h₂).symm⟩).elim
    simp_rw [hzero, smul_zero, Finset.sum_const_zero, smul_zero]

/-- Off-diagonal bidegree vanishing: if $a \ne n$ or $b \ne n$, then
`biSchurCoeff R mu nu (kroneckerComul R (DirectSum.of _ n f)) = 0`. -/
theorem biSchurCoeff_kroneckerComul_of_eq_zero {a b n : ℕ} (mu : a.Partition) (nu : b.Partition)
    (f : stableSymmetricSubmodule R n) (h : ¬ (a = n ∧ b = n)) :
    biSchurCoeff R mu nu (kroneckerComul R (DirectSum.of _ n f)) = 0 := by
  rw [biSchurCoeff_kroneckerComul_of, dite_eq_right h]

end ClassicalFamilies

section PositivityAndBenchmarks

/-- **Kronecker bi-Schur positivity**: over an ordered commutative ring $R$, $\Delta^*(s_\lambda)$
is bi-Schur positive for every partition $\lambda \vdash n$. -/
theorem isBiSchurPositive_kroneckerComul_of_stableSchur {R : Type*} [CommRing R] [PartialOrder R]
    [IsOrderedRing R] {n : ℕ} (lam : n.Partition) :
    IsBiSchurPositive (kroneckerComul R (DirectSum.of _ n (stableSchur R lam))) := by
  rw [kroneckerComul_of_stableSchur]
  refine IsBiSchurPositive.sum _ fun _ _ ↦ IsBiSchurPositive.sum _ fun _ _ ↦ ?_
  rw [← biSchur_def]; exact (isBiSchurPositive_biSchur _ _).smul_of_nonneg (Nat.cast_nonneg _)

section Benchmarks
variable (R : Type*) [CommRing R]

private lemma partition_two_eq_indiscrete_or_ones (μ : (2 : ℕ).Partition) :
    μ = _root_.Nat.Partition.indiscrete 2 ∨ μ = Nat.Partition.ones 2 := by
  by_cases h2 : 2 ∈ μ.parts
  · left; refine Nat.Partition.ext ?_
    rw [_root_.Nat.Partition.indiscrete_parts (by decide)]
    have hs := congrArg Multiset.sum (Multiset.cons_erase h2)
    rw [Multiset.sum_cons, μ.parts_sum] at hs
    have h0 : μ.parts.erase 2 = 0 := Multiset.eq_zero_of_forall_notMem fun x hx ↦ by
      have := μ.parts_pos (Multiset.erase_subset 2 _ hx)
      have := Multiset.le_sum_of_mem hx; omega
    simpa [h0] using (Multiset.cons_erase h2).symm
  · right; refine Nat.Partition.ext ?_
    rw [Nat.Partition.ones_parts]
    have hrep : μ.parts = Multiset.replicate μ.parts.card 1 :=
      Multiset.eq_replicate.mpr ⟨rfl, fun x hx ↦ by
        have hpos := μ.parts_pos hx; have hle := Multiset.le_sum_of_mem hx
        rw [μ.parts_sum] at hle; have hne2 : x ≠ 2 := fun h ↦ h2 (h ▸ hx); omega⟩
    have hsum := congrArg Multiset.sum hrep
    rw [μ.parts_sum, Multiset.sum_replicate, smul_eq_mul, mul_one] at hsum
    rwa [← hsum] at hrep

private lemma conjugate_indiscrete_eq_ones (n : ℕ) :
    (_root_.Nat.Partition.indiscrete n).conjugate = Nat.Partition.ones n := by
  have hh : (DirectSum.of _ n (stableSchur ℤ (_root_.Nat.Partition.indiscrete n)) :
      SymmetricFunction ℤ) = DirectSum.of _ n (stableHsymm ℤ n) :=
    ext_specialization fun _ ↦ by simp
  have he : (DirectSum.of _ n (stableEsymm ℤ n) : SymmetricFunction ℤ) =
      DirectSum.of _ n (stableSchur ℤ (Nat.Partition.ones n)) :=
    ext_specialization fun _ ↦ by simp
  have hω := congrArg (omega ℤ) hh
  rw [omega_of_stableSchur, omega_of_stableHsymm, he] at hω
  refine (stableSchurBasis ℤ n).injective ?_
  rw [stableSchurBasis_apply, stableSchurBasis_apply]
  simpa only [DirectSum.of_eq_same] using congrArg (fun x : SymmetricFunction ℤ ↦ x n) hω

/-- **Concrete degree-`2` evaluation**: $\Delta^*(e_2) = s_{(2)} \otimes s_{(1, 1)} +
s_{(1, 1)} \otimes s_{(2)}$. -/
theorem kroneckerComul_of_stableEsymm_two :
    kroneckerComul R (DirectSum.of _ 2 (stableEsymm R 2)) =
      (DirectSum.of _ 2 (stableSchur R (_root_.Nat.Partition.indiscrete 2)) :
          SymmetricFunction R) ⊗ₜ[R] DirectSum.of _ 2 (stableSchur R (Nat.Partition.ones 2)) +
      (DirectSum.of _ 2 (stableSchur R (Nat.Partition.ones 2)) : SymmetricFunction R) ⊗ₜ[R]
        DirectSum.of _ 2 (stableSchur R (_root_.Nat.Partition.indiscrete 2)) := by
  have hne : _root_.Nat.Partition.indiscrete 2 ≠ Nat.Partition.ones 2 := fun h ↦ by
    simpa [Nat.Partition.ones_parts] using congrArg (fun μ : (2 : ℕ).Partition ↦ μ.parts.card) h
  have huniv : (Finset.univ : Finset (Nat.Partition 2)) =
      {_root_.Nat.Partition.indiscrete 2, Nat.Partition.ones 2} :=
    (Finset.eq_univ_iff_forall.mpr fun μ ↦ by
      rcases partition_two_eq_indiscrete_or_ones μ with rfl | rfl <;> simp).symm
  have hc1 := conjugate_indiscrete_eq_ones 2
  have hc2 : (Nat.Partition.ones 2).conjugate = _root_.Nat.Partition.indiscrete 2 := by
    rw [← hc1, Nat.Partition.conjugate_conjugate]
  rw [kroneckerComul_of_stableEsymm, show ∑ lam : (2 : ℕ).Partition, _ =
      ∑ lam ∈ (Finset.univ : Finset (Nat.Partition 2)), _ from rfl, huniv,
    Finset.sum_pair hne, hc1, hc2]

private lemma conjugate_singletonSecondRow_one :
    (Nat.Partition.singletonSecondRow 1).conjugate = Nat.Partition.singletonSecondRow 1 := by
  have hc3 := conjugate_indiscrete_eq_ones 3
  have hc111 : (Nat.Partition.ones 3).conjugate = _root_.Nat.Partition.indiscrete 3 := by
    rw [← hc3, Nat.Partition.conjugate_conjugate]
  have hne := partition_three_pairwise_ne
  rcases _root_.Nat.Partition.eq_three_cases (Nat.Partition.singletonSecondRow 1).conjugate with
    h | h | h
  · exfalso; have hc := congrArg Nat.Partition.conjugate h
    rw [Nat.Partition.conjugate_conjugate, hc3] at hc; exact hne.2.2 hc
  · exact h
  · exfalso; have hc := congrArg Nat.Partition.conjugate h
    rw [Nat.Partition.conjugate_conjugate, hc111] at hc; exact hne.1 hc.symm

/-- **Concrete $\mathfrak{S}_3$ Schur Kronecker coproduct**:
$\Delta^*(s_{(2, 1)}) = s_{(3)} \otimes s_{(2, 1)} + s_{(2, 1)} \otimes s_{(3)} +
s_{(2, 1)} \otimes s_{(2, 1)} + s_{(2, 1)} \otimes s_{(1, 1, 1)} +
s_{(1, 1, 1)} \otimes s_{(2, 1)}$. -/
theorem kroneckerComul_of_stableSchur_singletonSecondRow_one :
    kroneckerComul R (DirectSum.of _ 3 (stableSchur R (Nat.Partition.singletonSecondRow 1))) =
      biSchur R (_root_.Nat.Partition.indiscrete 3) (Nat.Partition.singletonSecondRow 1) +
        biSchur R (Nat.Partition.singletonSecondRow 1) (_root_.Nat.Partition.indiscrete 3) +
        biSchur R (Nat.Partition.singletonSecondRow 1) (Nat.Partition.singletonSecondRow 1) +
        biSchur R (Nat.Partition.singletonSecondRow 1) (Nat.Partition.ones 3) +
        biSchur R (Nat.Partition.ones 3) (Nat.Partition.singletonSecondRow 1) := by
  have hne := partition_three_pairwise_ne
  have huniv : (Finset.univ : Finset (_root_.Nat.Partition 3)) = {_root_.Nat.Partition.indiscrete 3,
      Nat.Partition.singletonSecondRow 1, Nat.Partition.ones 3} :=
    (Finset.eq_univ_iff_forall.mpr fun μ ↦ by
      rcases _root_.Nat.Partition.eq_three_cases μ with rfl | rfl | rfl <;> simp).symm
  have hg21_3 : spechtKroneckerCoeff (Nat.Partition.singletonSecondRow 1)
      (_root_.Nat.Partition.indiscrete 3) (Nat.Partition.singletonSecondRow 1) = 1 := by
    rw [spechtKroneckerCoeff_comm_left, spechtKroneckerCoeff_indiscrete_left]; simp
  have hg21_111 : spechtKroneckerCoeff (Nat.Partition.singletonSecondRow 1)
      (Nat.Partition.ones 3) (Nat.Partition.singletonSecondRow 1) = 1 := by
    rw [spechtKroneckerCoeff_comm_left, spechtKroneckerCoeff_ones_left,
      conjugate_singletonSecondRow_one]; simp
  have hg111_3 : spechtKroneckerCoeff (Nat.Partition.ones 3) (_root_.Nat.Partition.indiscrete 3)
      (Nat.Partition.singletonSecondRow 1) = 0 := by
    rw [spechtKroneckerCoeff_ones_left, conjugate_indiscrete_eq_ones]
    exact ite_eq_right_iff.mpr fun h ↦ (hne.2.2 h.symm).elim
  have hg111_21 : spechtKroneckerCoeff (Nat.Partition.ones 3)
      (Nat.Partition.singletonSecondRow 1) (Nat.Partition.singletonSecondRow 1) = 1 := by
    rw [spechtKroneckerCoeff_ones_left, conjugate_singletonSecondRow_one]; simp
  have hg111_111 : spechtKroneckerCoeff (Nat.Partition.ones 3) (Nat.Partition.ones 3)
      (Nat.Partition.singletonSecondRow 1) = 0 := by
    rw [spechtKroneckerCoeff_ones_left, ← conjugate_indiscrete_eq_ones,
      Nat.Partition.conjugate_conjugate]; exact ite_eq_right_iff.mpr fun h ↦ (hne.1 h).elim
  rw [kroneckerComul_of_stableSchur]; simp_rw [← biSchur_def]
  change ∑ mu ∈ (Finset.univ : Finset (_root_.Nat.Partition 3)),
      ∑ nu ∈ (Finset.univ : Finset (_root_.Nat.Partition 3)),
        (spechtKroneckerCoeff mu nu (Nat.Partition.singletonSecondRow 1) : R) •
          biSchur R mu nu = _
  rw [huniv]
  simp only [Finset.mem_insert, Finset.mem_singleton, hne.1, hne.2.1, hne.2.2, or_self,
    not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
  simp only [spechtKroneckerCoeff_indiscrete_left, hne.1, hne.2.2.symm, ↓reduceIte, hg21_3,
    spechtKroneckerCoeff_singletonSecondRow_one_self, hg21_111, hg111_3, hg111_21, hg111_111,
    Nat.cast_zero, Nat.cast_one, zero_smul, one_smul, zero_add, add_zero]
  ac_rfl

end Benchmarks
end PositivityAndBenchmarks

end TauCeti.SymmetricFunction
