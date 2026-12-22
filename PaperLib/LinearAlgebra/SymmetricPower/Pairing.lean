module

public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import Mathlib.LinearAlgebra.TensorPower.Pairing
public import TauCeti.LinearAlgebra.SymmetricPower.Coordinates

import PaperLib.LinearAlgebra.SymmetricPower.Basic
import TauCeti.GroupTheory.Perm.FiberSubgroup

/-!
# Canonical Dual Pairing, Matrix Permanents, Multiplicity Factorials, and Perfect Pairing

This module develops the canonical bilinear pairing between the symmetric tensor power
$\mathrm{Sym}_R(\iota, M^*)$ of the linear dual $M^* = \mathrm{Hom}_R(M, R)$ of an $R$-module $M$
and $\mathrm{Sym}_R(\iota, M)$ over a commutative semiring $R$, its evaluation on pure symmetric
tensors via the matrix permanent, the combinatorics of multiplicity factorials and permutation
stabilizers on unordered $n$-tuples, diagonal evaluation in a module basis, characteristic-zero
injectivity, factorial-invertible duality, and sharp modular and integral counterexamples:

1. **Canonical dual pairing and permanent evaluation**: for any finite index type $\iota$,
   `SymmetricPower.multilinearMapToDual` precomposes factorwise tensor-power evaluation with the
   symmetrization homomorphism `SymmetricPower.toTensorPower`, evaluating on pure symmetric tensors
   via `Matrix.permanent`. Because permuting rows leaves the permanent invariant, this multilinear
   map descends through `SymmetricPower.lift` to `SymmetricPower.pairingDual`, which is symmetric
   under double-dual evaluation (`SymmetricPower.pairingDual_map_eval`) and contravariantly adjoint
   to `SymmetricPower.map` (`SymmetricPower.pairingDual_map_right`,
   `SymmetricPower.pairingDual_comp_map_dualMap`).
2. **Multiplicity factorials and stabilizer orders**: for any unordered $n$-tuple
   $s \in \mathrm{Sym}^n(\kappa)$, `Sym.multiplicityFactorial` defines
   $\mu!(s) = \prod_{a \in \mathrm{supp}(s)} (\mathrm{mult}_s(a))! > 0$, identifies it with the
   cardinality of the stabilizer of any ordered representative $f : \mathrm{Fin}\,n \to \kappa$ in
   $\mathfrak{S}_n$ (`Sym.natCard_stabilizer_ofFn`, `Sym.card_filter_stabilizer_ofFn`), and deduces
   $\mu!(s) \mid n!$ via Lagrange's theorem (`Sym.multiplicityFactorial_dvd_factorial`).
3. **Diagonal basis pairing, cancellative injectivity, perfect pairing, and sharpness**: for any
   basis $b$ of $M$ (with index set $\kappa$ possibly infinite), pairing pure symmetric tensors of
   coordinate functionals against the induced monomial basis `b.symmetricPower n` diagonalizes with
   diagonal entries $\mu!(s)$ (`Module.Basis.pairingDual_tprodOfSym_coord_symmetricPower`) and
   extracts coordinates up to $\mu!(s)$ (`Module.Basis.pairingDual_tprodOfSym_coord_eq_mul_repr`).
   On finite free modules, `SymmetricPower.pairingDual` is injective over every
   characteristic-zero semiring with cancellative nonzero multiplication
   (`SymmetricPower.pairingDual_injective_of_free`) and upgrades when $(n! : R)$ is a unit to the
   linear equivalence `SymmetricPower.dualEquiv` and perfect pairing
   `SymmetricPower.isPerfPair_pairingDual`. Both hypotheses are shown sharp at $n = 2$ on rank-$1$
   free modules over $\mathbb{Z}/2\mathbb{Z}$ and $\mathbb{Z}$.

## Main declarations

- `SymmetricPower.multilinearMapToDual`, `SymmetricPower.multilinearMapToDual_def`,
  `SymmetricPower.multilinearMapToDual_apply_tprod`,
  `SymmetricPower.multilinearMapToDual_apply_tprod_eq_sum`,
  `SymmetricPower.multilinearMapToDual_domDomCongr`
- `SymmetricPower.pairingDual`, `SymmetricPower.pairingDual_def`,
  `SymmetricPower.pairingDual_tprod`, `SymmetricPower.pairingDual_tprod_tprod`,
  `SymmetricPower.pairingDual_tprod_tprod_eq_sum`, `SymmetricPower.pairingDual_mk_apply`,
  `SymmetricPower.pairingDual_apply_eq_tensorPower_pairingDual`,
  `SymmetricPower.pairingDual_apply_mk_eq_tensorPower_pairingDual`,
  `SymmetricPower.tensorPower_pairingDual_toTensorPower`,
  `SymmetricPower.pairingDual_comp_map_eval`, `SymmetricPower.pairingDual_map_eval`,
  `SymmetricPower.pairingDual_comp_map_dualMap`, `SymmetricPower.pairingDual_map_right`
- `Sym.multiplicityFactorial`, `Sym.multiplicityFactorial_def`,
  `Sym.multiplicityFactorial_zero`, `Sym.multiplicityFactorial_pos`,
  `Sym.multiplicityFactorial_ne_zero`, `Sym.multiplicityFactorial_ofFn_const`,
  `Sym.multiplicityFactorial_eq_one_of_nodup`, `Sym.multiplicityFactorial_eq_one_iff`,
  `Sym.multiplicityFactorial_ofFn_of_injective`, `Sym.multiplicityFactorial_map_of_injective`,
  `Sym.natCard_stabilizer_ofFn`, `Sym.card_filter_stabilizer_ofFn`,
  `Sym.multiplicityFactorial_dvd_factorial`,
  `Sym.isUnit_multiplicityFactorial_of_isUnit_factorial`
- `Module.Basis.pairingDual_tprodOfSym_coord_tprodOfSym`,
  `Module.Basis.pairingDual_tprodOfSym_coord_symmetricPower`,
  `Module.Basis.pairingDual_dualBasis_symmetricPower`,
  `Module.Basis.pairingDual_tprodOfSym_coord`,
  `Module.Basis.pairingDual_tprodOfSym_coord_eq_mul_repr`,
  `Module.Basis.pairingDual_dualBasis_symmetricPower_eq_mul_repr`,
  `Module.Basis.pairingDual_apply_symmetricPower_eq_repr_mul`
- `SymmetricPower.pairingDual_injective_of_free`,
  `SymmetricPower.pairingDual_bijective_of_isUnit_factorial`,
  `SymmetricPower.dualEquiv`, `SymmetricPower.dualEquiv_def`,
  `SymmetricPower.dualEquiv_apply`, `SymmetricPower.dualEquiv_toLinearMap`,
  `SymmetricPower.dualEquiv_symm_coord`, `SymmetricPower.isPerfPair_pairingDual`
- `SymmetricPower.nontrivial_symPow_dual_zmod_two_fin_two`,
  `SymmetricPower.pairingDual_zmod_two_fin_two_eq_zero`,
  `SymmetricPower.not_injective_pairingDual_zmod_two_fin_two`,
  `SymmetricPower.injective_pairingDual_int_fin_two`,
  `SymmetricPower.not_surjective_pairingDual_int_fin_two`
-/

public section

open scoped TensorProduct

universe u v w

/-! ### 1. Canonical Dual Pairing and Permanent Evaluation Formula -/

namespace SymmetricPower

section PairingGeneral

variable (R ι : Type u) (M : Type v) [CommSemiring R] [AddCommMonoid M] [Module R M] [Fintype ι]

/-- Factorwise multilinear map $(M^*)^\iota \to (\bigotimes_{i \in \iota} M)^*$ sending a family of
linear functionals $\varphi$ to the linear functional evaluating $\bigotimes_i v_i \mapsto
\prod_i \varphi_i(v_i)$. -/
private noncomputable def piTensorMultilinearMapToDual :
    (ι → Module.Dual R M) →ₘₗ[R] Module.Dual R (⨂[R] (_ : ι), M) where
  toFun φ := PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra R ι R).compLinearMap φ)
  map_update_add' φ i ψ₁ ψ₂ := by
    classical
    refine PiTensorProduct.ext (MultilinearMap.ext fun v ↦ ?_)
    have hupd : ∀ (ψ : Module.Dual R M) (j : ι),
        Function.update φ i ψ j (v j) =
          Function.update (fun k ↦ φ k (v k)) i (ψ (v i)) j := fun ψ j ↦ by
      rcases eq_or_ne j i with rfl | hji <;> simp [*]
    simp [hupd]
  map_update_smul' φ i c ψ := by
    classical
    refine PiTensorProduct.ext (MultilinearMap.ext fun v ↦ ?_)
    have hupd : ∀ (ψ' : Module.Dual R M) (j : ι),
        Function.update φ i ψ' j (v j) =
          Function.update (fun k ↦ φ k (v k)) i (ψ' (v i)) j := fun ψ' j ↦ by
      rcases eq_or_ne j i with rfl | hji <;> simp [*]
    simp [hupd, Finset.prod_update_of_mem, mul_assoc]

/-- The canonical $R$-multilinear map $(M^*)^\iota \to (\mathrm{Sym}_R(\iota, M))^*$ obtained by
precomposing factorwise tensor-power evaluation with the symmetrization homomorphism
`SymmetricPower.toTensorPower`. -/
noncomputable def multilinearMapToDual :
    (ι → Module.Dual R M) →ₘₗ[R] Module.Dual R (Sym[R] ι M) :=
  let _ := Classical.decEq ι
  (toTensorPower R ι M).dualMap.compMultilinearMap (piTensorMultilinearMapToDual R ι M)

variable {R ι M}

/-- For a finite index type $\iota$ with decidable equality, `SymmetricPower.multilinearMapToDual`
sends $\varphi : \iota \to M^*$ to the factorwise tensor-power functional precomposed with
`SymmetricPower.toTensorPower`. -/
theorem multilinearMapToDual_def [inst : DecidableEq ι] (φ : ι → Module.Dual R M) :
    multilinearMapToDual R ι M φ =
      (PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra R ι R).compLinearMap φ)).comp
        (toTensorPower R ι M) := by
  obtain rfl : inst = Classical.decEq ι := Subsingleton.elim _ _
  rfl

/-- Evaluating `SymmetricPower.multilinearMapToDual` on a pure symmetric tensor sums the products
$\prod_{i \in \iota} \varphi_i(v_{\sigma(i)})$ over all permutations
$\sigma \in \mathfrak{S}_\iota$. -/
theorem multilinearMapToDual_apply_tprod_eq_sum [DecidableEq ι]
    (φ : ι → Module.Dual R M) (v : ι → M) :
    multilinearMapToDual R ι M φ (⨂ₛ[R] j, v j) =
      ∑ σ : Equiv.Perm ι, ∏ i, φ i (v (σ i)) := by
  rw [multilinearMapToDual_def]
  simp [toTensorPower_tprod, map_sum]

/-- Evaluating `SymmetricPower.multilinearMapToDual` at $\varphi$ on a pure symmetric tensor
$\bigotimes_{s, j \in \iota} v_j$ yields the permanent
$\mathrm{perm}(\varphi_i(v_j))_{i, j \in \iota}$. -/
@[simp, grind =]
theorem multilinearMapToDual_apply_tprod [DecidableEq ι]
    (φ : ι → Module.Dual R M) (v : ι → M) :
    multilinearMapToDual R ι M φ (⨂ₛ[R] j, v j) =
      (Matrix.of fun i j ↦ φ i (v j)).permanent := by
  rw [multilinearMapToDual_apply_tprod_eq_sum, ← Matrix.permanent_transpose]
  rfl

/-- Permuting the dual-functional arguments of `SymmetricPower.multilinearMapToDual` leaves it
invariant, because permuting the rows of a matrix preserves its permanent. -/
@[simp]
theorem multilinearMapToDual_domDomCongr (σ : Equiv.Perm ι) :
    (multilinearMapToDual R ι M).domDomCongr σ = multilinearMapToDual R ι M := by
  classical
  refine MultilinearMap.ext fun φ ↦ SymmetricPower.ext fun v ↦ ?_
  simp only [MultilinearMap.domDomCongr_apply, multilinearMapToDual_apply_tprod]
  exact Matrix.permanent_permute_cols σ (Matrix.of fun i j ↦ φ i (v j))

variable (R ι M)

/-- The canonical $R$-linear pairing $\mathrm{Sym}_R(\iota, M^*) \to (\mathrm{Sym}_R(\iota, M))^*$
obtained by descending `SymmetricPower.multilinearMapToDual` along pure symmetric tensors. -/
noncomputable def pairingDual :
    Sym[R] ι (Module.Dual R M) →ₗ[R] Module.Dual R (Sym[R] ι M) :=
  lift (multilinearMapToDual R ι M) multilinearMapToDual_domDomCongr

variable {R ι M}

/-- Definitional characterization of `SymmetricPower.pairingDual` as the symmetric lift of
`SymmetricPower.multilinearMapToDual`. -/
theorem pairingDual_def :
    pairingDual R ι M = lift (multilinearMapToDual R ι M) multilinearMapToDual_domDomCongr := by
  rfl

/-- On a pure symmetric tensor of linear functionals, `SymmetricPower.pairingDual` recovers
`SymmetricPower.multilinearMapToDual`. -/
@[grind =]
theorem pairingDual_tprod (φ : ι → Module.Dual R M) :
    pairingDual R ι M (⨂ₛ[R] i, φ i) = multilinearMapToDual R ι M φ := by
  rw [pairingDual_def, lift_tprod]

/-- Pairing a pure symmetric tensor of linear functionals $\bigotimes_{s, i \in \iota} \varphi_i$
against a pure symmetric tensor of vectors $\bigotimes_{s, j \in \iota} v_j$ evaluates to the
matrix permanent $\mathrm{perm}(\varphi_i(v_j))_{i, j \in \iota}$. -/
@[simp, grind =]
theorem pairingDual_tprod_tprod [DecidableEq ι]
    (φ : ι → Module.Dual R M) (v : ι → M) :
    pairingDual R ι M (⨂ₛ[R] i, φ i) (⨂ₛ[R] j, v j) =
      (Matrix.of fun i j ↦ φ i (v j)).permanent := by
  rw [pairingDual_tprod, multilinearMapToDual_apply_tprod]

/-- Sum-over-permutations expansion of `SymmetricPower.pairingDual` on pure symmetric tensors:
$\Pi_{\iota, M}(\bigotimes_{s, i} \varphi_i)(\bigotimes_{s, j} v_j) =
\sum_{\sigma \in \mathfrak{S}_\iota} \prod_{i \in \iota} \varphi_i(v_{\sigma(i)})$. -/
theorem pairingDual_tprod_tprod_eq_sum [DecidableEq ι]
    (φ : ι → Module.Dual R M) (v : ι → M) :
    pairingDual R ι M (⨂ₛ[R] i, φ i) (⨂ₛ[R] j, v j) =
      ∑ σ : Equiv.Perm ι, ∏ i, φ i (v (σ i)) := by
  rw [pairingDual_tprod, multilinearMapToDual_apply_tprod_eq_sum]

/-- Evaluating `SymmetricPower.pairingDual` on the quotient class of a tensor $\Phi \in
\bigotimes_{i \in \iota} M^*$ agrees with `PiTensorProduct.lift` of
`SymmetricPower.multilinearMapToDual`. -/
theorem pairingDual_mk_apply (Φ : ⨂[R] (_ : ι), Module.Dual R M) (x : Sym[R] ι M) :
    pairingDual R ι M (mk R ι (Module.Dual R M) Φ) x =
      PiTensorProduct.lift (multilinearMapToDual R ι M) Φ x := by
  rw [pairingDual_def, lift_mk]

/-- Under double-dual evaluation $\mathrm{ev}_M : M \to M^{**}$, precomposing
`SymmetricPower.pairingDual` on $M^*$ with `SymmetricPower.map (Module.Dual.eval R M)` equals the
flipped dual pairing on $M$, with no sign factors. -/
theorem pairingDual_comp_map_eval :
    (pairingDual R ι (Module.Dual R M)).comp (map (Module.Dual.eval R M)) =
      (pairingDual R ι M).flip := by
  classical
  refine SymmetricPower.ext fun v ↦ SymmetricPower.ext fun φ ↦ ?_
  simp only [LinearMap.comp_apply, map_tprod, pairingDual_tprod_tprod, Module.Dual.eval_apply,
    LinearMap.flip_apply]
  rw [← Matrix.permanent_transpose (Matrix.of fun j i ↦ φ j (v i))]
  rfl

/-- Symmetry of `SymmetricPower.pairingDual` under double-dual evaluation:
$\Pi_{\iota, M^*}(\mathrm{Sym}_R(\iota, \mathrm{ev}_M)(x))(\Phi) = \Pi_{\iota, M}(\Phi)(x)$
for all $x \in \mathrm{Sym}_R(\iota, M)$ and $\Phi \in \mathrm{Sym}_R(\iota, M^*)$. -/
@[simp]
theorem pairingDual_map_eval (x : Sym[R] ι M) (Φ : SymmetricPower R ι (Module.Dual R M)) :
    pairingDual R ι (Module.Dual R M) (map (Module.Dual.eval R M) x) Φ =
      pairingDual R ι M Φ x :=
  LinearMap.congr_fun₂ pairingDual_comp_map_eval x Φ

/-- Naturality (contravariant adjointness) of `SymmetricPower.pairingDual` as an equality of
bundled linear maps for any $R$-linear map $g : M \to N$. -/
theorem pairingDual_comp_map_dualMap {N : Type w} [AddCommMonoid N] [Module R N]
    (g : M →ₗ[R] N) :
    (pairingDual R ι M).comp (map (ι := ι) g.dualMap) =
      (map (ι := ι) g).dualMap.comp (pairingDual R ι N) := by
  classical
  refine SymmetricPower.ext fun ψ ↦ SymmetricPower.ext fun v ↦ ?_
  simp

/-- Contravariant adjointness of `SymmetricPower.pairingDual` with respect to `SymmetricPower.map`:
$\Pi_{\iota, N}(\Psi)(\mathrm{Sym}_R(\iota, g)(x)) =
\Pi_{\iota, M}(\mathrm{Sym}_R(\iota, g^*)(\Psi))(x)$ for every $R$-linear map $g : M \to N$. -/
theorem pairingDual_map_right {N : Type w} [AddCommMonoid N] [Module R N]
    (g : M →ₗ[R] N) (Ψ : SymmetricPower R ι (Module.Dual R N)) (x : Sym[R] ι M) :
    pairingDual R ι N Ψ (map g x) = pairingDual R ι M (map g.dualMap Ψ) x :=
  LinearMap.congr_fun₂ (pairingDual_comp_map_dualMap g).symm Ψ x

end PairingGeneral

section PairingFin

variable {R : Type} {M : Type v} [CommSemiring R] [AddCommMonoid M] [Module R M] {n : ℕ}

/-- On $\iota = \mathrm{Fin}\,n$, pairing the quotient image of $\Phi \in (M^*)^{\otimes n}$
against $x \in \mathrm{Sym}_R^n(M)$ agrees with `TensorPower.pairingDual` evaluated on
`SymmetricPower.toTensorPower` of $x$. -/
theorem pairingDual_apply_eq_tensorPower_pairingDual
    (Φ : ⨂[R]^n (Module.Dual R M)) (x : Sym[R]^n M) :
    pairingDual R (Fin n) M (mk R (Fin n) (Module.Dual R M) Φ) x =
      TensorPower.pairingDual R M n Φ (toTensorPower R (Fin n) M x) := by
  have hmap :
      (pairingDual R (Fin n) M).comp (mk R (Fin n) (Module.Dual R M)) =
        (toTensorPower R (Fin n) M).dualMap.comp (TensorPower.pairingDual R M n) := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun φ ↦ SymmetricPower.ext fun v ↦ ?_)
    simp only [LinearMap.comp_apply, LinearMap.compMultilinearMap_apply, LinearMap.dualMap_apply,
      mk_tprod, pairingDual_tprod_tprod_eq_sum, toTensorPower_tprod, map_sum,
      TensorPower.pairingDual_tprod_tprod]
  exact LinearMap.congr_fun₂ hmap Φ x

/-- Dual form of `SymmetricPower.pairingDual_apply_eq_tensorPower_pairingDual`: pairing
$\Psi \in \mathrm{Sym}_R^n(M^*)$ against the quotient image of $y \in M^{\otimes n}$ agrees with
`TensorPower.pairingDual` applied to `SymmetricPower.toTensorPower` of $\Psi$ and $y$. -/
theorem pairingDual_apply_mk_eq_tensorPower_pairingDual
    (Ψ : SymmetricPower R (Fin n) (Module.Dual R M)) (y : ⨂[R]^n M) :
    pairingDual R (Fin n) M Ψ (mk R (Fin n) M y) =
      TensorPower.pairingDual R M n (toTensorPower R (Fin n) (Module.Dual R M) Ψ) y := by
  have hmap :
      (mk R (Fin n) M).dualMap.comp (pairingDual R (Fin n) M) =
        (TensorPower.pairingDual R M n).comp (toTensorPower R (Fin n) (Module.Dual R M)) := by
    refine SymmetricPower.ext fun φ ↦ PiTensorProduct.ext (MultilinearMap.ext fun v ↦ ?_)
    simp only [LinearMap.comp_apply, LinearMap.compMultilinearMap_apply, LinearMap.dualMap_apply,
      mk_tprod, pairingDual_tprod_tprod, toTensorPower_tprod, map_sum, LinearMap.sum_apply,
      TensorPower.pairingDual_tprod_tprod]
    rfl
  exact LinearMap.congr_fun₂ hmap Ψ y

/-- Pairing the symmetrizations of $\Psi \in \mathrm{Sym}_R^n(M^*)$ and $x \in \mathrm{Sym}_R^n(M)$
inside the tensor power scales their symmetric pairing by $n!$. -/
theorem tensorPower_pairingDual_toTensorPower
    (Ψ : SymmetricPower R (Fin n) (Module.Dual R M)) (x : Sym[R]^n M) :
    TensorPower.pairingDual R M n
        (toTensorPower R (Fin n) (Module.Dual R M) Ψ) (toTensorPower R (Fin n) M x) =
      n.factorial • pairingDual R (Fin n) M Ψ x := by
  rw [← pairingDual_apply_mk_eq_tensorPower_pairingDual]
  have hcomp := LinearMap.congr_fun (mk_comp_toTensorPower (R := R) (ι := Fin n) (M := M)) x
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at hcomp
  rw [hcomp, Fintype.card_fin, map_nsmul]

end PairingFin

end SymmetricPower

/-! ### 2. Multiplicity Factorial and Permutation Stabilizer Count -/

namespace Sym

section MultiplicityFactorial

variable {κ : Type*} {n : ℕ}

/-- The multiplicity factorial $\mu!(s) := \prod_{a \in \mathrm{supp}(s)} (\mathrm{mult}_s(a))!$
of an unordered $n$-tuple $s \in \mathrm{Sym}^n(\kappa)$. -/
noncomputable def multiplicityFactorial (s : Sym κ n) : ℕ := by
  classical
  exact ∏ a ∈ (s : Multiset κ).toFinset, ((s : Multiset κ).count a).factorial

/-- Explicit product formula for `Sym.multiplicityFactorial` given `[DecidableEq κ]`. -/
theorem multiplicityFactorial_def [DecidableEq κ] (s : Sym κ n) :
    s.multiplicityFactorial =
      ∏ a ∈ (s : Multiset κ).toFinset, ((s : Multiset κ).count a).factorial := by
  dsimp only [multiplicityFactorial]
  convert rfl

/-- The multiplicity factorial of the unique empty unordered tuple ($n = 0$) is $1$. -/
@[simp]
theorem multiplicityFactorial_zero (s : Sym κ 0) : s.multiplicityFactorial = 1 := by
  classical
  rw [multiplicityFactorial_def, Sym.eq_nil_of_card_zero s]
  simp

/-- The multiplicity factorial of an unordered $n$-tuple is nonzero. -/
theorem multiplicityFactorial_ne_zero (s : Sym κ n) : s.multiplicityFactorial ≠ 0 := by
  classical
  rw [multiplicityFactorial_def]
  exact Finset.prod_ne_zero_iff.mpr fun a _ ↦ Nat.factorial_ne_zero _

/-- Every unordered $n$-tuple has strictly positive multiplicity factorial. -/
theorem multiplicityFactorial_pos (s : Sym κ n) : 0 < s.multiplicityFactorial :=
  Nat.pos_of_ne_zero s.multiplicityFactorial_ne_zero

/-- On a constant $n$-tuple $(k, \dots, k)$, the multiplicity factorial equals $n!$. -/
@[simp]
theorem multiplicityFactorial_ofFn_const (k : κ) :
    (Sym.ofFn fun _ : Fin n ↦ k).multiplicityFactorial = n.factorial := by
  classical
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [multiplicityFactorial_def]
    have hcoe : ((Sym.ofFn fun _ : Fin n ↦ k : Sym κ n) : Multiset κ) =
        Multiset.replicate n k := by
      rw [Sym.coe_ofFn, List.ofFn_const, Multiset.coe_replicate]
    rw [hcoe, Multiset.toFinset_replicate, ite_eq_right hn]
    simp

/-- An unordered $n$-tuple with pairwise distinct entries (`Nodup`) has multiplicity factorial
$1$. -/
theorem multiplicityFactorial_eq_one_of_nodup {s : Sym κ n} (hs : (s : Multiset κ).Nodup) :
    s.multiplicityFactorial = 1 := by
  classical
  rw [multiplicityFactorial_def]
  refine Finset.prod_eq_one fun a ha ↦ ?_
  rw [Multiset.mem_toFinset] at ha
  rw [Multiset.count_eq_one_of_mem hs ha, Nat.factorial_one]

/-- The multiplicity factorial of $s \in \mathrm{Sym}^n(\kappa)$ equals $1$ if and only if the
underlying multiset of $s$ has no duplicate entries. -/
theorem multiplicityFactorial_eq_one_iff {s : Sym κ n} :
    s.multiplicityFactorial = 1 ↔ (s : Multiset κ).Nodup := by
  classical
  refine ⟨fun h ↦ Multiset.nodup_iff_count_le_one.mpr fun a ↦ ?_,
    multiplicityFactorial_eq_one_of_nodup⟩
  by_cases ha : a ∈ (s : Multiset κ).toFinset
  · rw [multiplicityFactorial_def, Finset.prod_eq_one_iff] at h
    exact Nat.factorial_eq_one.mp (h a ha)
  · rw [Multiset.mem_toFinset, ← Multiset.count_pos] at ha
    omega

/-- The unordered $n$-tuple of an injective map $f : \mathrm{Fin}\,n \to \kappa$ has multiplicity
factorial $1$. -/
theorem multiplicityFactorial_ofFn_of_injective {f : Fin n → κ} (hf : Function.Injective f) :
    (Sym.ofFn f).multiplicityFactorial = 1 := by
  apply multiplicityFactorial_eq_one_of_nodup
  rw [Sym.coe_ofFn]
  exact Multiset.coe_nodup.mpr (List.nodup_ofFn.mpr hf)

/-- Mapping an unordered $n$-tuple along an injective function preserves its multiplicity
factorial. -/
theorem multiplicityFactorial_map_of_injective {κ' : Type*} {g : κ → κ'}
    (hg : Function.Injective g) (s : Sym κ n) :
    (s.map g).multiplicityFactorial = s.multiplicityFactorial := by
  classical
  rw [multiplicityFactorial_def, multiplicityFactorial_def, Sym.coe_map, Multiset.toFinset_map,
    Finset.prod_image fun a _ b _ hab ↦ hg hab]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [Multiset.count_map_eq_count' g (s : Multiset κ) hg]

/-- The cardinality of the stabilizer $\{\sigma \in \mathfrak{S}_n \mid f \circ \sigma = f\}$ of an
ordered tuple $f : \mathrm{Fin}\,n \to \kappa$ equals the multiplicity factorial of its underlying
unordered tuple `Sym.ofFn f`. -/
theorem natCard_stabilizer_ofFn (f : Fin n → κ) :
    Nat.card {σ : Equiv.Perm (Fin n) // f ∘ σ = f} = (Sym.ofFn f).multiplicityFactorial := by
  classical
  let S := (Sym.ofFn f : Multiset κ).toFinset
  let g : Fin n → ↥S := fun i ↦ ⟨f i, by
    rw [Multiset.mem_toFinset, Sym.mem_coe, Sym.mem_ofFn]; exact ⟨i, rfl⟩⟩
  have heq : {σ : Equiv.Perm (Fin n) // f ∘ σ = f} ≃ TauCeti.fiberSubgroup g :=
    Equiv.subtypeEquivRight fun σ ↦ by
      simp only [TauCeti.mem_fiberSubgroup, funext_iff, Function.comp_apply, g, Subtype.ext_iff]
  rw [Nat.card_congr heq, TauCeti.natCard_fiberSubgroup, multiplicityFactorial_def,
    ← Finset.prod_coe_sort S (fun a ↦ ((Sym.ofFn f : Multiset κ).count a).factorial)]
  refine Fintype.prod_congr _ _ fun a ↦ ?_
  rw [Sym.count_coe_ofFn]
  congr 2
  ext i
  simp [g, Subtype.ext_iff]

/-- Finset-filter form of `Sym.natCard_stabilizer_ofFn`: the number of permutations
$\sigma \in \mathfrak{S}_n$ satisfying $f \circ \sigma = f$ equals
`(Sym.ofFn f).multiplicityFactorial`. -/
theorem card_filter_stabilizer_ofFn [DecidableEq κ] (f : Fin n → κ) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ f ∘ σ = f).card =
      (Sym.ofFn f).multiplicityFactorial := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, natCard_stabilizer_ofFn]

/-- For every unordered $n$-tuple $s \in \mathrm{Sym}^n(\kappa)$, its multiplicity factorial divides
$n!$ (equivalently, the multinomial coefficient $n! / \mu!(s)$ is an integer). -/
theorem multiplicityFactorial_dvd_factorial (s : Sym κ n) :
    s.multiplicityFactorial ∣ n.factorial := by
  obtain ⟨f, rfl⟩ := Sym.ofFn_surjective s
  have hdvd := Subgroup.card_subgroup_dvd_card (TauCeti.fiberSubgroup f)
  have hsub : Nat.card ↥(TauCeti.fiberSubgroup f) = (Sym.ofFn f).multiplicityFactorial := by
    rw [← natCard_stabilizer_ofFn f]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun σ ↦ by
      rw [TauCeti.mem_fiberSubgroup, funext_iff]; rfl)
  have hperm : Nat.card (Equiv.Perm (Fin n)) = n.factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  rwa [hsub, hperm] at hdvd

/-- Whenever $(n! : R)$ is a unit in a commutative semiring $R$, the cast
$(\mu!(s) : R)$ of every multiplicity factorial is also a unit in $R$. -/
theorem isUnit_multiplicityFactorial_of_isUnit_factorial {R : Type*} [CommSemiring R]
    (hn : IsUnit (n.factorial : R)) (s : Sym κ n) :
    IsUnit (s.multiplicityFactorial : R) :=
  isUnit_of_dvd_unit (Nat.cast_dvd_cast s.multiplicityFactorial_dvd_factorial) hn

end MultiplicityFactorial

end Sym

/-! ### 3. Diagonal Basis Pairing, Cancellative Injectivity, Perfect Pairing, and Sharpness -/

section BasisPairing

variable {R : Type} {M : Type v} {κ : Type w}
variable [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- Product of Kronecker-delta evaluations of a basis $b$ and its coordinate functionals $b^k$
along ordered tuples $p, q : \mathrm{Fin}\,n \to \kappa$ and a permutation
$\sigma \in \mathfrak{S}_n$. -/
private theorem prod_coord_basis_apply_eq_ite [DecidableEq κ] (b : Module.Basis κ R M)
    {n : ℕ} (p q : Fin n → κ) (σ : Equiv.Perm (Fin n)) :
    (∏ i : Fin n, b.coord (p i) (b (q (σ i)))) = if q ∘ σ = p then (1 : R) else 0 := by
  by_cases h : q ∘ σ = p
  · rw [ite_eq_left h]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    have hi : q (σ i) = p i := congrFun h i
    simp [Module.Basis.coord_apply, hi]
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ : ∃ i, q (σ i) ≠ p i := Function.ne_iff.mp h
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
      ite_eq_right hi.symm]

/-- Diagonal pairing formula on `SymmetricPower.tprodOfSym` basis representatives (the `simp`-normal
form of `Module.Basis.pairingDual_tprodOfSym_coord_symmetricPower`). -/
@[simp, grind =]
theorem _root_.Module.Basis.pairingDual_tprodOfSym_coord_tprodOfSym [DecidableEq κ]
    (b : Module.Basis κ R M) (n : ℕ) (s t : Sym κ n) :
    SymmetricPower.pairingDual R (Fin n) M
        (SymmetricPower.tprodOfSym R b.coord s) (SymmetricPower.tprodOfSym R b t) =
      if s = t then (s.multiplicityFactorial : R) else 0 := by
  obtain ⟨p, rfl⟩ := Sym.ofFn_surjective s
  obtain ⟨q, rfl⟩ := Sym.ofFn_surjective t
  rw [SymmetricPower.tprodOfSym_ofFn, SymmetricPower.tprodOfSym_ofFn,
    SymmetricPower.pairingDual_tprod_tprod_eq_sum]
  simp_rw [prod_coord_basis_apply_eq_ite, Finset.sum_boole]
  by_cases hst : Sym.ofFn p = Sym.ofFn q
  · rw [ite_eq_left hst]
    obtain ⟨τ, hτ⟩ := Sym.ofFn_eq_ofFn_iff.mp hst.symm
    have hcard :
        (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ q ∘ σ = p).card =
          (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ p ∘ σ = p).card := by
      refine Finset.card_bij (fun σ _ ↦ τ⁻¹ * σ) ?_ ?_ ?_
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        funext i
        simpa [← hτ] using congrFun hσ i
      · intro σ₁ _ σ₂ _ h12
        exact mul_left_cancel h12
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        refine ⟨τ * σ, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        funext i
        calc
          q (τ (σ i)) = p (σ i) := congrFun hτ (σ i)
          _ = p i := congrFun hσ i
    rw [hcard, Sym.card_filter_stabilizer_ofFn]
  · rw [ite_eq_right hst]
    have hempty : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ q ∘ σ = p) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro σ _ hqσ
      exact hst (by rw [← hqσ, Sym.ofFn_comp_perm])
    simp [hempty]

/-- Diagonal basis pairing formula: for any $R$-basis $b = (b_k)_{k \in \kappa}$ of $M$ (with
$\kappa$ possibly infinite), pairing the pure symmetric tensor $b^s \in \mathrm{Sym}_R^n(M^*)$ of
coordinate functionals against the induced monomial basis element $b_t \in \mathrm{Sym}_R^n(M)$
evaluates to $\mu!(s) \cdot 1_R$ if $s = t$ and $0$ otherwise. -/
@[grind =]
theorem _root_.Module.Basis.pairingDual_tprodOfSym_coord_symmetricPower [DecidableEq κ]
    (b : Module.Basis κ R M) (n : ℕ) (s t : Sym κ n) :
    SymmetricPower.pairingDual R (Fin n) M
        (SymmetricPower.tprodOfSym R b.coord s) (b.symmetricPower n t) =
      if s = t then (s.multiplicityFactorial : R) else 0 := by
  simp

/-- Finite-basis specialization of `Module.Basis.pairingDual_tprodOfSym_coord_symmetricPower`:
when $\kappa$ is finite, pairing the dual symmetric-power basis `b.dualBasis.symmetricPower n`
against `b.symmetricPower n` diagonalizes with diagonal entries $\mu!(s) \cdot 1_R$. -/
@[grind =]
theorem _root_.Module.Basis.pairingDual_dualBasis_symmetricPower [Finite κ] [DecidableEq κ]
    (b : Module.Basis κ R M) (n : ℕ) (s t : Sym κ n) :
    SymmetricPower.pairingDual R (Fin n) M
        (b.dualBasis.symmetricPower n s) (b.symmetricPower n t) =
      if s = t then (s.multiplicityFactorial : R) else 0 := by
  simp

/-- As a linear functional on $\mathrm{Sym}_R^n(M)$, the image under `SymmetricPower.pairingDual`
of $b^s = \mathrm{tprodOfSym}\,b.\mathrm{coord}\,s$ equals $\mu!(s)$ times the $s$-coordinate
functional `(b.symmetricPower n).coord s`. -/
theorem _root_.Module.Basis.pairingDual_tprodOfSym_coord
    (b : Module.Basis κ R M) (n : ℕ) (s : Sym κ n) :
    SymmetricPower.pairingDual R (Fin n) M (SymmetricPower.tprodOfSym R b.coord s) =
      (s.multiplicityFactorial : R) • (b.symmetricPower n).coord s := by
  classical
  refine (b.symmetricPower n).ext fun t ↦ ?_
  rw [b.pairingDual_tprodOfSym_coord_symmetricPower, LinearMap.smul_apply,
    Module.Basis.coord_apply, Module.Basis.repr_self, smul_eq_mul, Finsupp.single_apply]
  by_cases hst : s = t
  · subst hst
    simp
  · rw [ite_eq_right hst, ite_eq_right hst, mul_zero]

/-- Coordinate extraction via `SymmetricPower.pairingDual`: for any basis $b$ of $M$ (with $\kappa$
possibly infinite), every $s \in \mathrm{Sym}^n(\kappa)$, and every $x \in \mathrm{Sym}_R^n(M)$,
$\Pi_{[n], M}(b^s)(x) = \mu!(s) \cdot c_s(x)$. -/
theorem _root_.Module.Basis.pairingDual_tprodOfSym_coord_eq_mul_repr
    (b : Module.Basis κ R M) (n : ℕ) (s : Sym κ n) (x : Sym[R]^n M) :
    SymmetricPower.pairingDual R (Fin n) M (SymmetricPower.tprodOfSym R b.coord s) x =
      (s.multiplicityFactorial : R) * (b.symmetricPower n).repr x s := by
  rw [b.pairingDual_tprodOfSym_coord, LinearMap.smul_apply, Module.Basis.coord_apply, smul_eq_mul]

/-- Finite-basis coordinate extraction on `Sym[R]^n M` via `b.dualBasis.symmetricPower n s`. -/
theorem _root_.Module.Basis.pairingDual_dualBasis_symmetricPower_eq_mul_repr
    [Finite κ] [DecidableEq κ] (b : Module.Basis κ R M) (n : ℕ) (s : Sym κ n) (x : Sym[R]^n M) :
    SymmetricPower.pairingDual R (Fin n) M (b.dualBasis.symmetricPower n s) x =
      (s.multiplicityFactorial : R) * (b.symmetricPower n).repr x s := by
  rw [Module.Basis.symmetricPower_apply, Module.Basis.coe_dualBasis,
    b.pairingDual_tprodOfSym_coord_eq_mul_repr]

/-- Dual coordinate extraction on `Sym[R]^n (Module.Dual R M)` when $\kappa$ is finite: evaluating
$\Pi_{[n], M}(\Phi)$ on the basis vector `b.symmetricPower n s` recovers $\mu!(s)$ times the
$s$-coordinate of $\Phi$ in `b.dualBasis.symmetricPower n`. -/
theorem _root_.Module.Basis.pairingDual_apply_symmetricPower_eq_repr_mul
    [Finite κ] [DecidableEq κ] (b : Module.Basis κ R M) (n : ℕ)
    (Φ : SymmetricPower R (Fin n) (Module.Dual R M)) (s : Sym κ n) :
    SymmetricPower.pairingDual R (Fin n) M Φ (b.symmetricPower n s) =
      (b.dualBasis.symmetricPower n).repr Φ s * (s.multiplicityFactorial : R) := by
  have hfin : Finite (Sym κ n) := inferInstance
  cases nonempty_fintype (Sym κ n)
  let bDual := b.dualBasis.symmetricPower n
  conv_lhs => rw [← bDual.sum_repr Φ]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, bDual]
  simp_rw [b.pairingDual_dualBasis_symmetricPower]
  simp

end BasisPairing

namespace SymmetricPower

section FiniteFreeInjective

variable {R : Type} {M : Type v}
variable [CommSemiring R] [IsCancelMulZero R] [CharZero R]
variable [AddCommMonoid M] [Module R M] [Module.Free R M] [Module.Finite R M]

/-- Over a characteristic-zero commutative semiring with cancellative multiplication by nonzero
elements (covering both $\mathbb{N}$ and every characteristic-zero integral domain), the canonical
dual pairing $\mathrm{Sym}_R^n(M^*) \to (\mathrm{Sym}_R^n(M))^*$ is injective on every finite free
$R$-module $M$. -/
theorem pairingDual_injective_of_free (n : ℕ) :
    Function.Injective (pairingDual R (Fin n) M) := by
  classical
  let b := Module.Free.chooseBasis R M
  intro Φ Ψ hΦΨ
  refine (b.dualBasis.symmetricPower n).ext_elem fun s ↦ ?_
  have heval : pairingDual R (Fin n) M Φ (b.symmetricPower n s) =
      pairingDual R (Fin n) M Ψ (b.symmetricPower n s) :=
    DFunLike.congr_fun hΦΨ (b.symmetricPower n s)
  rw [b.pairingDual_apply_symmetricPower_eq_repr_mul,
    b.pairingDual_apply_symmetricPower_eq_repr_mul] at heval
  have hne : (s.multiplicityFactorial : R) ≠ 0 :=
    Nat.cast_ne_zero.mpr s.multiplicityFactorial_ne_zero
  exact mul_right_cancel₀ hne heval

end FiniteFreeInjective

section FiniteFreePerfPair

variable {R : Type} {M : Type v}
variable [CommSemiring R] [AddCommMonoid M] [Module R M] [Module.Free R M] [Module.Finite R M]
variable {n : ℕ}

/-- When $(n! : R)$ is a unit in $R$ and $M$ is a finite free $R$-module, the canonical dual
pairing $\mathrm{Sym}_R^n(M^*) \to (\mathrm{Sym}_R^n(M))^*$ is bijective. -/
theorem pairingDual_bijective_of_isUnit_factorial (hn : IsUnit (n.factorial : R)) :
    Function.Bijective (pairingDual R (Fin n) M) := by
  classical
  let b := Module.Free.chooseBasis R M
  let bDualSym := b.dualBasis.symmetricPower n
  let bSymDual := (b.symmetricPower n).dualBasis
  let inv : Module.Dual R (Sym[R]^n M) →ₗ[R] Sym[R]^n (Module.Dual R M) :=
    bSymDual.constr R fun s ↦ Ring.inverse (s.multiplicityFactorial : R) • bDualSym s
  have hleft : inv.comp (pairingDual R (Fin n) M) = LinearMap.id := by
    refine bDualSym.ext fun s ↦ ?_
    have hpd : pairingDual R (Fin n) M (bDualSym s) =
        (s.multiplicityFactorial : R) • bSymDual s := by
      simp [bDualSym, bSymDual, b.pairingDual_tprodOfSym_coord]
    have hmul : (s.multiplicityFactorial : R) * Ring.inverse (s.multiplicityFactorial : R) = 1 :=
      Ring.mul_inverse_cancel _ (Sym.isUnit_multiplicityFactorial_of_isUnit_factorial hn s)
    rw [LinearMap.comp_apply, hpd, _root_.map_smul]
    dsimp only [inv]
    rw [Module.Basis.constr_basis, smul_smul, hmul, one_smul, LinearMap.id_apply]
  have hright : (pairingDual R (Fin n) M).comp inv = LinearMap.id := by
    refine bSymDual.ext fun s ↦ ?_
    have hpd : pairingDual R (Fin n) M (bDualSym s) =
        (s.multiplicityFactorial : R) • bSymDual s := by
      simp [bDualSym, bSymDual, b.pairingDual_tprodOfSym_coord]
    have hmul : Ring.inverse (s.multiplicityFactorial : R) * (s.multiplicityFactorial : R) = 1 := by
      rw [mul_comm]
      exact Ring.mul_inverse_cancel _ (Sym.isUnit_multiplicityFactorial_of_isUnit_factorial hn s)
    rw [LinearMap.comp_apply]
    dsimp only [inv]
    rw [Module.Basis.constr_basis, _root_.map_smul, hpd, smul_smul, hmul, one_smul,
      LinearMap.id_apply]
  exact ⟨LinearMap.injective_of_comp_eq_id _ _ hleft,
    LinearMap.surjective_of_comp_eq_id _ _ hright⟩

/-- When $(n! : R)$ is a unit in $R$ and $M$ is a finite free $R$-module, `SymmetricPower.dualEquiv`
is the canonical $R$-linear isomorphism $\mathrm{Sym}_R^n(M^*) \simeq_R (\mathrm{Sym}_R^n(M))^*$
induced by `SymmetricPower.pairingDual`. -/
noncomputable def dualEquiv (hn : IsUnit (n.factorial : R)) :
    Sym[R]^n (Module.Dual R M) ≃ₗ[R] Module.Dual R (Sym[R]^n M) :=
  LinearEquiv.ofBijective (pairingDual R (Fin n) M) (pairingDual_bijective_of_isUnit_factorial hn)

/-- Definitional unfolding of `SymmetricPower.dualEquiv` via `LinearEquiv.ofBijective`. -/
theorem dualEquiv_def (hn : IsUnit (n.factorial : R)) :
    dualEquiv (R := R) (M := M) hn =
      LinearEquiv.ofBijective (pairingDual R (Fin n) M)
        (pairingDual_bijective_of_isUnit_factorial hn) := by
  rfl

/-- Applying `SymmetricPower.dualEquiv` agrees with `SymmetricPower.pairingDual`. -/
@[simp, grind =]
theorem dualEquiv_apply (hn : IsUnit (n.factorial : R))
    (Φ : SymmetricPower R (Fin n) (Module.Dual R M)) :
    dualEquiv hn Φ = pairingDual R (Fin n) M Φ := by
  rfl

/-- The underlying linear map of `SymmetricPower.dualEquiv` is `SymmetricPower.pairingDual`. -/
@[simp, grind =]
theorem dualEquiv_toLinearMap (hn : IsUnit (n.factorial : R)) :
    (dualEquiv (R := R) (M := M) hn).toLinearMap = pairingDual R (Fin n) M := by
  rfl

/-- Inverse formula for `SymmetricPower.dualEquiv` on any basis $b$ of $M$: the inverse sends the
dual coordinate functional `(b.symmetricPower n).coord s` to
$(\mu!(s) \cdot 1_R)^{-1} \cdot b^s$. -/
@[simp, grind =]
theorem dualEquiv_symm_coord {κ : Type w} (hn : IsUnit (n.factorial : R))
    (b : Module.Basis κ R M) (s : Sym κ n) :
    (dualEquiv hn).symm ((b.symmetricPower n).coord s) =
      Ring.inverse (s.multiplicityFactorial : R) • tprodOfSym R b.coord s := by
  apply (dualEquiv hn).injective
  rw [LinearEquiv.apply_symm_apply, dualEquiv_apply, _root_.map_smul,
    b.pairingDual_tprodOfSym_coord, smul_smul, mul_comm,
    Ring.mul_inverse_cancel _ (Sym.isUnit_multiplicityFactorial_of_isUnit_factorial hn s),
    one_smul]

/-- When $(n! : R)$ is a unit in $R$ and $M$ is a finite free $R$-module,
`SymmetricPower.pairingDual` defines a perfect $R$-bilinear pairing between
$\mathrm{Sym}_R^n(M^*)$ and $\mathrm{Sym}_R^n(M)$. -/
theorem isPerfPair_pairingDual (hn : IsUnit (n.factorial : R)) :
    (pairingDual R (Fin n) M).IsPerfPair := by
  classical
  let bSym := (Module.Free.chooseBasis R M).symmetricPower n
  have hrefl : Module.IsReflexive R (Sym[R]^n M) :=
    ⟨⟨bSym.eval_injective, LinearMap.range_eq_top.mp bSym.eval_range⟩⟩
  exact LinearMap.IsPerfPair.of_bijective (pairingDual R (Fin n) M)
    (pairingDual_bijective_of_isUnit_factorial hn)

end FiniteFreePerfPair

/-! ### 4. Prime-Characteristic and Integral Sharpness Witnesses -/

section Sharpness

/-- The symmetric square $\mathrm{Sym}_{\mathbb{Z}/2\mathbb{Z}}^2((\mathbb{Z}/2\mathbb{Z})^*)$ is a
nontrivial (rank-$1$ free) $\mathbb{Z}/2\mathbb{Z}$-module. -/
theorem nontrivial_symPow_dual_zmod_two_fin_two :
    Nontrivial (SymmetricPower (ZMod 2) (Fin 2) (Module.Dual (ZMod 2) (ZMod 2))) := by
  let b := Module.Basis.singleton Unit (ZMod 2)
  let bDual := b.dualBasis.symmetricPower 2
  let s₀ : Sym Unit 2 := Sym.ofFn fun _ : Fin 2 ↦ ()
  refine ⟨⟨bDual s₀, 0, fun h ↦ ?_⟩⟩
  have h1 : (bDual.repr (bDual s₀)) s₀ = 1 := by
    rw [Module.Basis.repr_self, Finsupp.single_eq_same]
  rw [h, _root_.map_zero, zero_apply] at h1
  exact zero_ne_one h1

/-- Prime-characteristic obstruction: over $R = \mathbb{Z}/2\mathbb{Z}$ with
$M = \mathbb{Z}/2\mathbb{Z}$ and $n = 2$, the canonical dual pairing
`SymmetricPower.pairingDual (ZMod 2) (Fin 2) (ZMod 2)` vanishes identically. -/
theorem pairingDual_zmod_two_fin_two_eq_zero :
    pairingDual (ZMod 2) (Fin 2) (ZMod 2) = 0 := by
  let b := Module.Basis.singleton Unit (ZMod 2)
  refine (b.dualBasis.symmetricPower 2).ext fun s ↦ (b.symmetricPower 2).ext fun t ↦ ?_
  have hst : s = t := Subsingleton.elim s t
  subst hst
  have hs : s = Sym.ofFn (fun _ : Fin 2 ↦ ()) := Subsingleton.elim _ _
  rw [b.pairingDual_dualBasis_symmetricPower, ite_eq_left rfl, hs,
    Sym.multiplicityFactorial_ofFn_const, LinearMap.zero_apply, LinearMap.zero_apply]
  decide

/-- Over $R = \mathbb{Z}/2\mathbb{Z}$ with $M = \mathbb{Z}/2\mathbb{Z}$ and $n = 2$,
`SymmetricPower.pairingDual` fails to be injective on the rank-$1$ free module
$\mathrm{Sym}_{\mathbb{Z}/2\mathbb{Z}}^2((\mathbb{Z}/2\mathbb{Z})^*)$. -/
theorem not_injective_pairingDual_zmod_two_fin_two :
    ¬ Function.Injective (pairingDual (ZMod 2) (Fin 2) (ZMod 2)) := by
  intro hinj
  obtain ⟨Φ, Ψ, hne⟩ := nontrivial_symPow_dual_zmod_two_fin_two
  apply hne
  apply hinj
  simp [pairingDual_zmod_two_fin_two_eq_zero]

/-- Over $R = \mathbb{Z}$ with $M = \mathbb{Z}$ and $n = 2$, `SymmetricPower.pairingDual` is
injective even though $2! = 2$ is not a unit in $\mathbb{Z}$. -/
theorem injective_pairingDual_int_fin_two :
    Function.Injective (pairingDual ℤ (Fin 2) ℤ) :=
  pairingDual_injective_of_free 2

/-- Integral surjectivity obstruction: over $R = \mathbb{Z}$ with $M = \mathbb{Z}$ and $n = 2$,
`SymmetricPower.pairingDual` fails to be surjective because every functional in its image takes an
even value on $1 \odot 1 \in \mathrm{Sym}_{\mathbb{Z}}^2(\mathbb{Z})$, whereas the dual basis
coordinate functional takes value $1$. -/
theorem not_surjective_pairingDual_int_fin_two :
    ¬ Function.Surjective (pairingDual ℤ (Fin 2) ℤ) := by
  intro hsurj
  let b := Module.Basis.singleton Unit ℤ
  let s₀ : Sym Unit 2 := Sym.ofFn fun _ : Fin 2 ↦ ()
  obtain ⟨Φ, hΦ⟩ := hsurj ((b.symmetricPower 2).coord s₀)
  have heval := DFunLike.congr_fun hΦ (b.symmetricPower 2 s₀)
  rw [b.pairingDual_apply_symmetricPower_eq_repr_mul, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_eq_same] at heval
  have hs₀ : s₀.multiplicityFactorial = 2 := by
    simp [s₀]
  rw [hs₀] at heval
  norm_num at heval
  omega

end Sharpness

end SymmetricPower
