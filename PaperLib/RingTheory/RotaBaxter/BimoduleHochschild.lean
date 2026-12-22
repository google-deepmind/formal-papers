module

public import PaperLib.RingTheory.RotaBaxter.Basic
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import TauCeti.RingTheory.HochschildCohomology.Coboundary

import TauCeti.Algebra.BigOperators.AlternatingSum
import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Non-Unital Hochschild Cochain Complex with Bimodule Coefficients

Let $R$ be a commutative semiring, $A$ a (not necessarily unital) associative $R$-algebra, and $M$
an $R$-module equipped with a bundled associative $A$-bimodule structure
`B : RotaBaxter.Bimodule R A M`. A degree-$n$ Hochschild cochain of $A$ with coefficients in $B$ is
an $R$-multilinear map $\psi : A^n \to M$ (`MultilinearMap R (fun _ : Fin n ↦ A) M`).

This module constructs the Hochschild coface maps
$\partial_i : C^n(A, M) \to_R C^{n+1}(A, M)$ ($0 \le i \le n + 1$), proves their compatibility with
`TauCeti.hochschildBimoduleCofaceFun` and the cosimplicial identities
$\partial_{j+1} \circ \partial_i = \partial_i \circ \partial_j$ for $i \le j$, defines the
alternating-sum Hochschild coboundary $\delta^n = \sum_{i=0}^{n+1} (-1)^i \partial_i$ over an
additive abelian group $M$, establishes $\delta^{n+1} \circ \delta^n = 0$ and explicit low-degree
evaluation formulas in degrees $0$, $1$, and $2$, and assembles cocycles, coboundaries, the
categorical cochain complex `CochainComplex (ModuleCat R) ℕ`, and its cohomology modules over a
commutative ring $R$. Finally, over a unital $R$-algebra $A$ and two-sided Mathlib module $M$, the
construction on `RotaBaxter.Bimodule.ofModule R A M` is proved equal to
`TauCeti.hochschildBimoduleCoface` and `TauCeti.hochschildBimoduleCoboundary`, accompanied by
nontriviality witnesses over arbitrary nontrivial commutative rings.

## Main declarations

- `RotaBaxter.Bimodule.hochschildCoface`: the $i$-th Hochschild coface map
  $C^n(A, M) \to_R C^{n+1}(A, M)$ of a non-unital associative bimodule `B`, together with
  `RotaBaxter.Bimodule.coe_hochschildCoface` and
  `RotaBaxter.Bimodule.hochschildCoface_hochschildCoface`.
- `RotaBaxter.Bimodule.hochschildCoboundary`: the Hochschild coboundary
  $\delta^n : C^n(A, M) \to_R C^{n+1}(A, M)$, explicit decomposition
  `RotaBaxter.Bimodule.hochschildCoboundary_apply_eq_add_sum_add`, low-degree formulas
  `RotaBaxter.Bimodule.hochschildCoboundary_zero_apply`,
  `RotaBaxter.Bimodule.hochschildCoboundary_one_apply`, and
  `RotaBaxter.Bimodule.hochschildCoboundary_two_apply`, and square-zero laws
  `RotaBaxter.Bimodule.hochschildCoboundary_hochschildCoboundary` and
  `RotaBaxter.Bimodule.hochschildCoboundary_comp_hochschildCoboundary`.
- `RotaBaxter.Bimodule.hochschildCocycles`, `RotaBaxter.Bimodule.hochschildCoboundaries`,
  `RotaBaxter.Bimodule.hochschildCochainComplex`,
  `RotaBaxter.Bimodule.hochschildCochainComplexXIso`,
  `RotaBaxter.Bimodule.hochschildCohomology`, `RotaBaxter.Bimodule.hochschildCohomologyMk`,
  `RotaBaxter.Bimodule.hochschildCohomologyDesc`: cocycle and coboundary submodules, categorical
  Hochschild cochain complex in `CochainComplex (ModuleCat R) ℕ`, cohomology modules, cohomology
  class map, and universal descent out of cohomology.
- `RotaBaxter.Bimodule.ofModule_hochschildCoface`,
  `RotaBaxter.Bimodule.ofModule_hochschildCoboundary`,
  `RotaBaxter.Bimodule.adjoint_hochschildCoboundary_one_id_ne_zero`,
  `RotaBaxter.Bimodule.adjoint_int_hochschildCoboundary_one_id_ne_zero`,
  `RotaBaxter.Bimodule.adjoint_hochschildCohomologyMk_zero_one_ne_zero`: exact agreement with
  `TauCeti`'s unital bimodule Hochschild complex via `RotaBaxter.Bimodule.ofModule` and
  nontriviality witnesses.

## References

* Hassan Alhussein, *A New Approach to Defining Cochain Complexes for Tri-dendriform algebra*,
  arXiv:2512.19322 (2025) (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory

namespace RotaBaxter.Bimodule

/-! ### 1. Non-unital Hochschild cofaces and the cosimplicial identity -/

section Coface

variable {R A M : Type*} [CommSemiring R] [NonUnitalSemiring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A] [AddCommMonoid M] [Module R M]

/-- Left coface $(\partial_0 \psi)(a_0, \ldots, a_n) = a_0 \cdot_M \psi(a_1, \ldots, a_n)$. -/
private def leftCoface (B : Bimodule R A M) {n : ℕ} :
    MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M →ₗ[R]
      MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M :=
  (TauCeti.multilinearCurryFirstEquiv (RingHom.id R)
    (fun _ : Fin (n + 1) ↦ A) M).symm.toLinearMap ∘ₗ
    LinearMap.compMultilinearMapₗ R B.lsmul.flip

/-- Right coface $(\partial_{n+1} \psi)(a_0, \ldots, a_n) = \psi(a_0, \ldots, a_{n-1}) \cdot_M a_n$.
-/
private def rightCoface (B : Bimodule R A M) {n : ℕ} :
    MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M →ₗ[R]
      MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M :=
  (multilinearCurryRightEquiv (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M).symm.toLinearMap ∘ₗ
    LinearMap.compMultilinearMapₗ R B.rsmul

/-- Inner cofaces contracting adjacent arguments via the multiplication of $A$. -/
private def innerCoface : ∀ {n : ℕ}, Fin n →
    MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M →ₗ[R]
      MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M
  | 0, j => j.elim0
  | _ + 1, j => TauCeti.hochschildCoface R A M j.castSucc

/-- The $i$-th Hochschild coface map $C^n(A, M) \to_R C^{n+1}(A, M)$ associated to an associative
bimodule `B : RotaBaxter.Bimodule R A M` over a possibly non-unital associative $R$-algebra $A$:
`i = 0` acts on the left via `B.lsmul`, `i = Fin.last (n + 1)` acts on the right via `B.rsmul`, and
interior indices `j.castSucc.succ` contract adjacent entries via multiplication in $A$. -/
def hochschildCoface (B : Bimodule R A M) {n : ℕ} (i : Fin (n + 2)) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M →ₗ[R]
      MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M :=
  Fin.cases (leftCoface B) (Fin.lastCases (rightCoface B) innerCoface) i

/-- The zeroth Hochschild coface acts on the left by `B.lsmul (a 0)`. -/
@[simp, grind =]
theorem hochschildCoface_zero_apply (B : Bimodule R A M) {n : ℕ}
    (ψ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M) (a : Fin (n + 1) → A) :
    B.hochschildCoface 0 ψ a = B.lsmul (a 0) (ψ (Fin.tail a)) := by
  simp [hochschildCoface, leftCoface]

/-- The last Hochschild coface acts on the right by `B.rsmul _ (a (Fin.last n))`. -/
@[simp, grind =]
theorem hochschildCoface_last_apply (B : Bimodule R A M) {n : ℕ}
    (ψ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M) (a : Fin (n + 1) → A) :
    B.hochschildCoface (Fin.last (n + 1)) ψ a = B.rsmul (ψ (Fin.init a)) (a (Fin.last n)) := by
  rw [hochschildCoface, ← Fin.succ_last, Fin.cases_succ, Fin.lastCases_last]
  simp [rightCoface, multilinearCurryRightEquiv]

/-- The interior Hochschild cofaces contract adjacent arguments via the multiplication of $A$. -/
@[simp, grind =]
theorem hochschildCoface_castSucc_succ_apply (B : Bimodule R A M) {n : ℕ} (j : Fin n)
    (ψ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M) (a : Fin (n + 1) → A) :
    B.hochschildCoface j.castSucc.succ ψ a = ψ (Fin.contractNth j.castSucc (· * ·) a) := by
  cases n with
  | zero => exact j.elim0
  | succ n => simp [hochschildCoface, innerCoface]

/-- Evaluation of an interior Hochschild coface at `j.succ.castSucc`. -/
theorem hochschildCoface_succ_castSucc_apply (B : Bimodule R A M) {n : ℕ} (j : Fin n)
    (ψ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M) (a : Fin (n + 1) → A) :
    B.hochschildCoface j.succ.castSucc ψ a = ψ (Fin.contractNth j.castSucc (· * ·) a) := by
  rw [← Fin.succ_castSucc, hochschildCoface_castSucc_succ_apply]

/-- On underlying functions, `RotaBaxter.Bimodule.hochschildCoface` agrees with
`TauCeti.hochschildBimoduleCofaceFun` for `(fun a m ↦ B.lsmul a m)` and
`(fun a m ↦ B.rsmul m a)`. -/
theorem coe_hochschildCoface (B : Bimodule R A M) {n : ℕ} (i : Fin (n + 2))
    (ψ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M) :
    ⇑(B.hochschildCoface i ψ) =
      TauCeti.hochschildBimoduleCofaceFun (fun a m ↦ B.lsmul a m) (fun a m ↦ B.rsmul m a) ψ i := by
  funext a
  induction i using Fin.cases with
  | zero => simp
  | succ i =>
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, hochschildCoface_last_apply, TauCeti.hochschildBimoduleCofaceFun_last]
    | cast j =>
      rw [hochschildCoface_castSucc_succ_apply, TauCeti.hochschildBimoduleCofaceFun_castSucc_succ]

/-- Pointwise evaluation of `RotaBaxter.Bimodule.hochschildCoface` via
`TauCeti.hochschildBimoduleCofaceFun`. -/
theorem hochschildCoface_apply (B : Bimodule R A M) {n : ℕ} (i : Fin (n + 2))
    (ψ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M) (a : Fin (n + 1) → A) :
    B.hochschildCoface i ψ a =
      TauCeti.hochschildBimoduleCofaceFun
        (fun a m ↦ B.lsmul a m) (fun a m ↦ B.rsmul m a) ψ i a :=
  congrFun (B.coe_hochschildCoface i ψ) a

/-- Cosimplicial identity $\partial_{j+1}(\partial_i \psi) = \partial_i(\partial_j \psi)$ for
$i \le j$ on Hochschild cochains of a possibly non-unital associative bimodule. -/
theorem hochschildCoface_hochschildCoface (B : Bimodule R A M) {n : ℕ} {i j : Fin (n + 2)}
    (hij : i ≤ j) (ψ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M) :
    B.hochschildCoface j.succ (B.hochschildCoface i ψ) =
      B.hochschildCoface i.castSucc (B.hochschildCoface j ψ) :=
  MultilinearMap.coe_injective <| by
    simp only [coe_hochschildCoface]
    exact TauCeti.hochschildBimoduleCofaceFun_hochschildBimoduleCofaceFun ψ
      B.lsmul_mul (fun a b m ↦ (B.rsmul_mul m a b).symm)
      (fun a b m ↦ (B.rsmul_lsmul a m b).symm) hij

/-- Linear-map composition form of the cosimplicial identity
$\partial_{j+1} \circ \partial_i = \partial_i \circ \partial_j$ for $i \le j$. -/
theorem hochschildCoface_comp_hochschildCoface (B : Bimodule R A M) {n : ℕ} {i j : Fin (n + 2)}
    (hij : i ≤ j) :
    B.hochschildCoface j.succ ∘ₗ B.hochschildCoface i =
      B.hochschildCoface i.castSucc ∘ₗ B.hochschildCoface j :=
  LinearMap.ext (B.hochschildCoface_hochschildCoface hij)

end Coface

/-! ### 2. The Hochschild coboundary, low-degree evaluations, and $\delta^2 = 0$ -/

section Coboundary

variable {R A M : Type*} [CommSemiring R] [NonUnitalSemiring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A] [AddCommGroup M] [Module R M]

/-- The degree-$n$ Hochschild coboundary $\delta^n : C^n(A, M) \to_R C^{n+1}(A, M)$ with
coefficients in an associative bimodule `B : RotaBaxter.Bimodule R A M`, defined as the alternating
sum $\sum_{i=0}^{n+1} (-1)^i \partial_i$ of the cofaces. -/
def hochschildCoboundary (B : Bimodule R A M) (n : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M →ₗ[R]
      MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • B.hochschildCoface i

/-- Definitional unfolding of `RotaBaxter.Bimodule.hochschildCoboundary`. -/
theorem hochschildCoboundary_def (B : Bimodule R A M) (n : ℕ) :
    B.hochschildCoboundary n = ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • B.hochschildCoface i := by
  rfl

/-- Pointwise evaluation of `RotaBaxter.Bimodule.hochschildCoboundary` as the alternating sum of
cofaces. -/
@[simp, grind =]
theorem hochschildCoboundary_apply (B : Bimodule R A M) {n : ℕ}
    (ψ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M) (a : Fin (n + 1) → A) :
    B.hochschildCoboundary n ψ a =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • B.hochschildCoface i ψ a := by
  simp [hochschildCoboundary]

/-- Explicit expansion of the Hochschild coboundary into left action, alternating inner
contractions, and signed right action:
$(\delta^n \psi)(a_0, \ldots, a_n) = a_0 \cdot_M \psi(a_1, \ldots, a_n)
+ \sum_{j=0}^{n-1} (-1)^{j+1} \psi(a_0, \ldots, a_j a_{j+1}, \ldots, a_n)
+ (-1)^{n+1} \psi(a_0, \ldots, a_{n-1}) \cdot_M a_n$. -/
theorem hochschildCoboundary_apply_eq_add_sum_add (B : Bimodule R A M) {n : ℕ}
    (ψ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M) (a : Fin (n + 1) → A) :
    B.hochschildCoboundary n ψ a =
      B.lsmul (a 0) (ψ (Fin.tail a)) +
        ∑ j : Fin n, (-1 : ℤ) ^ ((j : ℕ) + 1) • ψ (Fin.contractNth j.castSucc (· * ·) a) +
          (-1 : ℤ) ^ (n + 1) • B.rsmul (ψ (Fin.init a)) (a (Fin.last n)) := by
  rw [hochschildCoboundary_apply, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp [add_assoc]

/-- In degree $0$, $(\delta^0 \psi)(a_0) = a_0 \cdot_M \psi(0) - \psi(0) \cdot_M a_0$. -/
theorem hochschildCoboundary_zero_apply (B : Bimodule R A M)
    (ψ : MultilinearMap (RingHom.id R) (fun _ : Fin 0 ↦ A) M) (a : Fin 1 → A) :
    B.hochschildCoboundary 0 ψ a = B.lsmul (a 0) (ψ 0) - B.rsmul (ψ 0) (a 0) := by
  rw [B.hochschildCoboundary_apply_eq_add_sum_add]
  have htail : Fin.tail a = 0 := Subsingleton.elim _ _
  have hinit : Fin.init a = 0 := Subsingleton.elim _ _
  rw [htail, hinit]
  simp [sub_eq_add_neg]

/-- Evaluation of $\delta^0$ on `MultilinearMap.constOfIsEmpty`. -/
theorem hochschildCoboundary_constOfIsEmpty (B : Bimodule R A M) (m : M) (a : Fin 1 → A) :
    B.hochschildCoboundary 0 (MultilinearMap.constOfIsEmpty (RingHom.id R) _ m) a =
      B.lsmul (a 0) m - B.rsmul m (a 0) := by
  rw [B.hochschildCoboundary_zero_apply]
  rfl

/-- In degree $1$,
$(\delta^1 \psi)(a_0, a_1) = a_0 \cdot_M \psi(a_1) - \psi(a_0 a_1) + \psi(a_0) \cdot_M a_1$. -/
theorem hochschildCoboundary_one_apply (B : Bimodule R A M)
    (ψ : MultilinearMap (RingHom.id R) (fun _ : Fin 1 ↦ A) M) (a : Fin 2 → A) :
    B.hochschildCoboundary 1 ψ a =
      B.lsmul (a 0) (ψ (fun _ ↦ a 1)) - ψ (fun _ ↦ a 0 * a 1) +
        B.rsmul (ψ (fun _ ↦ a 0)) (a 1) := by
  rw [B.hochschildCoboundary_apply_eq_add_sum_add, Fin.sum_univ_one]
  have htail : Fin.tail a = fun _ ↦ a 1 := funext fun k ↦ by
    rw [Subsingleton.elim k 0]; rfl
  have hcont : Fin.contractNth (0 : Fin 1).castSucc (· * ·) a = fun _ ↦ a 0 * a 1 :=
    funext fun k ↦ by rw [Subsingleton.elim k 0]; rfl
  have hinit : Fin.init a = fun _ ↦ a 0 := funext fun k ↦ by
    rw [Subsingleton.elim k 0]; rfl
  have hlast : Fin.last 1 = (1 : Fin 2) := rfl
  rw [htail, hcont, hinit, hlast]
  simp only [Fin.val_zero, zero_add, pow_one, neg_one_zsmul, Nat.reduceAdd,
    (show (-1 : ℤ) ^ 2 = 1 by decide), one_zsmul, sub_eq_add_neg]

/-- Evaluation of $\delta^1$ on a unary linear map wrapped via `MultilinearMap.ofSubsingleton`. -/
theorem hochschildCoboundary_ofSubsingleton (B : Bimodule R A M) (f : A →ₗ[R] M)
    (a : Fin 2 → A) :
    B.hochschildCoboundary 1 (MultilinearMap.ofSubsingleton (RingHom.id R) A M 0 f) a =
      B.lsmul (a 0) (f (a 1)) - f (a 0 * a 1) + B.rsmul (f (a 0)) (a 1) := by
  rw [B.hochschildCoboundary_one_apply]
  rfl

/-- In degree $2$,
$(\delta^2 \psi)(a_0, a_1, a_2) = a_0 \cdot_M \psi(a_1, a_2) - \psi(a_0 a_1, a_2)
+ \psi(a_0, a_1 a_2) - \psi(a_0, a_1) \cdot_M a_2$. -/
theorem hochschildCoboundary_two_apply (B : Bimodule R A M)
    (ψ : MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ A) M) (a : Fin 3 → A) :
    B.hochschildCoboundary 2 ψ a =
      B.lsmul (a 0) (ψ ![a 1, a 2]) - ψ ![a 0 * a 1, a 2] + ψ ![a 0, a 1 * a 2] -
        B.rsmul (ψ ![a 0, a 1]) (a 2) := by
  rw [B.hochschildCoboundary_apply_eq_add_sum_add, Fin.sum_univ_two]
  have htail : Fin.tail a = ![a 1, a 2] := funext fun k ↦ by
    cases k using Fin.cases with
    | zero => rfl
    | succ k => rw [Subsingleton.elim k 0]; rfl
  have hcont0 : Fin.contractNth (0 : Fin 2).castSucc (· * ·) a = ![a 0 * a 1, a 2] :=
    funext fun k ↦ by
      cases k using Fin.cases with
      | zero => rfl
      | succ k => rw [Subsingleton.elim k 0]; rfl
  have hcont1 : Fin.contractNth (1 : Fin 2).castSucc (· * ·) a = ![a 0, a 1 * a 2] :=
    funext fun k ↦ by
      cases k using Fin.cases with
      | zero => rfl
      | succ k => rw [Subsingleton.elim k 0]; rfl
  have hinit : Fin.init a = ![a 0, a 1] := funext fun k ↦ by
    cases k using Fin.cases with
    | zero => rfl
    | succ k => rw [Subsingleton.elim k 0]; rfl
  have hlast : Fin.last 2 = (2 : Fin 3) := rfl
  rw [htail, hcont0, hcont1, hinit, hlast]
  simp only [Fin.val_zero, zero_add, pow_one, neg_one_zsmul, Fin.val_one, Nat.reduceAdd,
    (show (-1 : ℤ) ^ 2 = 1 by decide), one_zsmul, (show (-1 : ℤ) ^ 3 = -1 by decide)]
  abel

/-- The Hochschild coboundary of an associative bimodule squares to zero on every cochain:
$\delta^{n+1}(\delta^n \psi) = 0$. -/
@[simp]
theorem hochschildCoboundary_hochschildCoboundary (B : Bimodule R A M) {n : ℕ}
    (ψ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M) :
    B.hochschildCoboundary (n + 1) (B.hochschildCoboundary n ψ) = 0 := by
  ext a
  have h : B.hochschildCoboundary n ψ =
      ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) • B.hochschildCoface j ψ := by
    simp [hochschildCoboundary]
  rw [hochschildCoboundary_apply, zero_apply, h]
  simp only [map_sum, map_zsmul, FunLike.coe_sum, Finset.sum_apply, smul_apply]
  exact TauCeti.sum_neg_one_pow_smul_sum_neg_one_pow_smul_eq_zero
    (fun i j ↦ B.hochschildCoface i (B.hochschildCoface j ψ) a)
    fun i j hij ↦ by simp only [B.hochschildCoface_hochschildCoface hij]

/-- The composite $\delta^{n+1} \circ_R \delta^n$ of consecutive Hochschild coboundary maps is
zero. -/
@[simp]
theorem hochschildCoboundary_comp_hochschildCoboundary (B : Bimodule R A M) {n : ℕ} :
    B.hochschildCoboundary (n + 1) ∘ₗ B.hochschildCoboundary n = 0 :=
  LinearMap.ext B.hochschildCoboundary_hochschildCoboundary

end Coboundary

/-! ### 3. Cocycles, coboundaries, cochain complex, and cohomology -/

section Cocycles

variable {R A M : Type*} [CommSemiring R] [NonUnitalSemiring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A] [AddCommGroup M] [Module R M]

/-- The submodule $Z^n(A, M) = \ker \delta^n$ of degree-$n$ Hochschild cocycles with coefficients in
`B : RotaBaxter.Bimodule R A M`. -/
def hochschildCocycles (B : Bimodule R A M) (n : ℕ) :
    Submodule R (MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M) :=
  LinearMap.ker (B.hochschildCoboundary n)

/-- Definitional unfolding of `RotaBaxter.Bimodule.hochschildCocycles`. -/
theorem hochschildCocycles_def (B : Bimodule R A M) (n : ℕ) :
    B.hochschildCocycles n = LinearMap.ker (B.hochschildCoboundary n) := by
  rfl

/-- Membership in `RotaBaxter.Bimodule.hochschildCocycles` means vanishing under
`RotaBaxter.Bimodule.hochschildCoboundary`. -/
@[simp, grind =]
theorem mem_hochschildCocycles_iff (B : Bimodule R A M) {n : ℕ}
    {ψ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M} :
    ψ ∈ B.hochschildCocycles n ↔ B.hochschildCoboundary n ψ = 0 :=
  LinearMap.mem_ker

/-- A degree-$0$ cochain is a cocycle if and only if $\psi(0)$ is central for the bimodule action:
$x \cdot_M \psi(0) = \psi(0) \cdot_M x$ for all $x \in A$. -/
theorem mem_hochschildCocycles_zero_iff (B : Bimodule R A M)
    {ψ : MultilinearMap (RingHom.id R) (fun _ : Fin 0 ↦ A) M} :
    ψ ∈ B.hochschildCocycles 0 ↔ ∀ x : A, B.lsmul x (ψ 0) = B.rsmul (ψ 0) x := by
  rw [mem_hochschildCocycles_iff]
  refine ⟨fun h x ↦ ?_, fun h ↦ ?_⟩
  · have hx := DFunLike.congr_fun h (fun _ ↦ x)
    rwa [B.hochschildCoboundary_zero_apply, zero_apply, sub_eq_zero] at hx
  · ext a
    rw [B.hochschildCoboundary_zero_apply, h (a 0), sub_self, zero_apply]

/-- A degree-$1$ cochain wrapped from $f : A \to_R M$ is a cocycle if and only if $f$ satisfies the
bimodule derivation law $f(x y) = x \cdot_M f(y) + f(x) \cdot_M y$ for all $x, y \in A$. -/
theorem ofSubsingleton_mem_hochschildCocycles_one_iff (B : Bimodule R A M) (f : A →ₗ[R] M) :
    MultilinearMap.ofSubsingleton (RingHom.id R) A M 0 f ∈ B.hochschildCocycles 1 ↔
      ∀ x y : A, f (x * y) = B.lsmul x (f y) + B.rsmul (f x) y := by
  rw [mem_hochschildCocycles_iff]
  refine ⟨fun h x y ↦ ?_, fun h ↦ ?_⟩
  · have hxy := DFunLike.congr_fun h ![x, y]
    rw [B.hochschildCoboundary_ofSubsingleton, zero_apply] at hxy
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hxy
    rw [sub_add_eq_add_sub, sub_eq_zero] at hxy
    exact hxy.symm
  · ext a
    rw [B.hochschildCoboundary_ofSubsingleton, h (a 0) (a 1), zero_apply]
    abel

/-- The submodule $B^n(A, M)$ of degree-$n$ Hochschild coboundaries with coefficients in
`B : RotaBaxter.Bimodule R A M`: $\bot$ in degree $0$, and $\mathrm{im}\,\delta^n$ in degree
$n + 1$. -/
def hochschildCoboundaries (B : Bimodule R A M) :
    (n : ℕ) → Submodule R (MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M)
  | 0 => ⊥
  | n + 1 => LinearMap.range (B.hochschildCoboundary n)

/-- In degree $0$, the submodule of Hochschild coboundaries is $\bot$. -/
@[simp, grind =]
theorem hochschildCoboundaries_zero (B : Bimodule R A M) :
    B.hochschildCoboundaries 0 = ⊥ := by
  rfl

/-- In degree $n + 1$, the submodule of Hochschild coboundaries is the range of $\delta^n$. -/
theorem hochschildCoboundaries_succ (B : Bimodule R A M) (n : ℕ) :
    B.hochschildCoboundaries (n + 1) = LinearMap.range (B.hochschildCoboundary n) := by
  rfl

/-- An $(n + 1)$-cochain belongs to `RotaBaxter.Bimodule.hochschildCoboundaries` if and only if it
lies in the image of `RotaBaxter.Bimodule.hochschildCoboundary`. -/
theorem mem_hochschildCoboundaries_succ_iff (B : Bimodule R A M) {n : ℕ}
    {φ : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M} :
    φ ∈ B.hochschildCoboundaries (n + 1) ↔ ∃ ψ, B.hochschildCoboundary n ψ = φ :=
  LinearMap.mem_range

/-- Every Hochschild coboundary is a Hochschild cocycle: $B^n(A, M) \le Z^n(A, M)$. -/
theorem hochschildCoboundaries_le_hochschildCocycles (B : Bimodule R A M) (n : ℕ) :
    B.hochschildCoboundaries n ≤ B.hochschildCocycles n := by
  cases n with
  | zero => simp
  | succ n => exact LinearMap.range_le_ker_iff.2 B.hochschildCoboundary_comp_hochschildCoboundary

end Cocycles

section ComplexAndCohomology

variable {R A M : Type*} [CommRing R] [NonUnitalSemiring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A] [AddCommGroup M] [Module R M]

/-- The categorical Hochschild cochain complex $C^\bullet(A, M)$ in `CochainComplex (ModuleCat R) ℕ`
associated to a possibly non-unital associative bimodule `B : RotaBaxter.Bimodule R A M`, with
degree-$n$ object `ModuleCat.of R (MultilinearMap R (fun _ : Fin n ↦ A) M)` and differential
`ModuleCat.ofHom (B.hochschildCoboundary n)`. -/
noncomputable def hochschildCochainComplex (B : Bimodule R A M) : CochainComplex (ModuleCat R) ℕ :=
  CochainComplex.of (fun n ↦ ModuleCat.of R (MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M))
    (fun n ↦ ModuleCat.ofHom (B.hochschildCoboundary n))
    fun _ ↦ ModuleCat.hom_ext B.hochschildCoboundary_comp_hochschildCoboundary

/-- Canonical identification of the degree-$n$ term of
`RotaBaxter.Bimodule.hochschildCochainComplex` with
`ModuleCat.of R (MultilinearMap R (fun _ : Fin n ↦ A) M)`. -/
noncomputable def hochschildCochainComplexXIso (B : Bimodule R A M) (n : ℕ) :
    B.hochschildCochainComplex.X n ≅
      ModuleCat.of R (MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M) :=
  Iso.refl _

/-- Under `RotaBaxter.Bimodule.hochschildCochainComplexXIso`, the differential
$d^n : C^n \to C^{n+1}$ of `RotaBaxter.Bimodule.hochschildCochainComplex` is
`ModuleCat.ofHom (B.hochschildCoboundary n)`. -/
@[reassoc, elementwise]
theorem hochschildCochainComplex_d (B : Bimodule R A M) (n : ℕ) :
    B.hochschildCochainComplex.d n (n + 1) ≫ (B.hochschildCochainComplexXIso (n + 1)).hom =
      (B.hochschildCochainComplexXIso n).hom ≫ ModuleCat.ofHom (B.hochschildCoboundary n) := by
  simp [hochschildCochainComplex, hochschildCochainComplexXIso]

/-- The degree-$n$ Hochschild cohomology module $HH^n(A, M)$ of a possibly non-unital associative
$R$-algebra $A$ with coefficients in `B : RotaBaxter.Bimodule R A M`, defined as the $n$-th
cohomology of `B.hochschildCochainComplex`. -/
noncomputable abbrev hochschildCohomology (B : Bimodule R A M) (n : ℕ) : ModuleCat R :=
  B.hochschildCochainComplex.homology n

private theorem mem_hochschildCocycles_iff_complex (B : Bimodule R A M) (n : ℕ)
    (φ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M) :
    φ ∈ B.hochschildCocycles n ↔
      B.hochschildCochainComplex.d n (n + 1) ((B.hochschildCochainComplexXIso n).inv φ) = 0 := by
  rw [B.mem_hochschildCocycles_iff, B.hochschildCochainComplex.moduleCat_d_inv_eq_zero_iff
    B.hochschildCoboundary B.hochschildCochainComplex_d]

private theorem mem_hochschildCoboundaries_iff_complex (B : Bimodule R A M) (n : ℕ)
    (φ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M) :
    φ ∈ B.hochschildCoboundaries n ↔
      ∃ y : B.hochschildCochainComplex.X ((ComplexShape.up ℕ).prev n),
        B.hochschildCochainComplex.d ((ComplexShape.up ℕ).prev n) n y =
          (B.hochschildCochainComplexXIso n).inv φ :=
  B.hochschildCochainComplex.moduleCat_mem_iff_exists_d_eq_inv
    B.hochschildCoboundaries B.hochschildCoboundary B.hochschildCochainComplex_d
    B.hochschildCoboundaries_zero B.hochschildCoboundaries_succ n φ

/-- The $R$-linear cohomology class map $Z^n(A, M) \to_R HH^n(A, M)$ sending a degree-$n$ Hochschild
cocycle to its cohomology class in `B.hochschildCohomology n`. -/
noncomputable def hochschildCohomologyMk (B : Bimodule R A M) (n : ℕ) :
    B.hochschildCocycles n →ₗ[R] B.hochschildCohomology n :=
  B.hochschildCochainComplex.moduleCatCohomologyClassOfIso
    (fun n ↦ MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M) B.hochschildCocycles
    B.hochschildCochainComplexXIso B.mem_hochschildCocycles_iff_complex n

/-- Compatibility of `RotaBaxter.Bimodule.hochschildCohomologyMk` with the categorical projection
`HomologicalComplex.homologyπ`. -/
theorem hochschildCohomologyMk_eq_homologyπ (B : Bimodule R A M) {n : ℕ}
    (φ : B.hochschildCocycles n) (z : B.hochschildCochainComplex.cycles n)
    (hz : (B.hochschildCochainComplexXIso n).hom (B.hochschildCochainComplex.iCycles n z) = φ) :
    B.hochschildCohomologyMk n φ = B.hochschildCochainComplex.homologyπ n z :=
  B.hochschildCochainComplex.moduleCatCohomologyClassOfIso_eq_homologyπ
    (fun n ↦ MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M) B.hochschildCocycles
    B.hochschildCochainComplexXIso B.mem_hochschildCocycles_iff_complex φ z hz

/-- Every Hochschild cohomology class is represented by a Hochschild cocycle. -/
theorem hochschildCohomologyMk_surjective (B : Bimodule R A M) (n : ℕ) :
    Function.Surjective (B.hochschildCohomologyMk n) :=
  B.hochschildCochainComplex.moduleCatCohomologyClassOfIso_surjective
    (fun n ↦ MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M) B.hochschildCocycles
    B.hochschildCochainComplexXIso B.mem_hochschildCocycles_iff_complex n

/-- A Hochschild cocycle represents the zero cohomology class if and only if it is a Hochschild
coboundary. -/
@[simp]
theorem hochschildCohomologyMk_eq_zero_iff (B : Bimodule R A M) {n : ℕ}
    (φ : B.hochschildCocycles n) :
    B.hochschildCohomologyMk n φ = 0 ↔
      (φ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M) ∈ B.hochschildCoboundaries n :=
  B.hochschildCochainComplex.moduleCatCohomologyClassOfIso_eq_zero_iff
    (fun n ↦ MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M) B.hochschildCocycles
    B.hochschildCoboundaries B.hochschildCochainComplexXIso
    B.mem_hochschildCocycles_iff_complex B.mem_hochschildCoboundaries_iff_complex n φ

/-- Two Hochschild cocycles represent the same cohomology class if and only if their difference is a
Hochschild coboundary. -/
theorem hochschildCohomologyMk_eq_iff (B : Bimodule R A M) {n : ℕ}
    (φ ψ : B.hochschildCocycles n) :
    B.hochschildCohomologyMk n φ = B.hochschildCohomologyMk n ψ ↔
      (φ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M) - ψ ∈ B.hochschildCoboundaries n :=
  B.hochschildCochainComplex.moduleCatCohomologyClassOfIso_eq_iff
    (fun n ↦ MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M) B.hochschildCocycles
    B.hochschildCoboundaries B.hochschildCochainComplexXIso
    B.mem_hochschildCocycles_iff_complex B.mem_hochschildCoboundaries_iff_complex n φ ψ

/-- Two $R$-linear maps out of `B.hochschildCohomology n` agree as soon as they agree on cocycle
classes. -/
theorem hochschildCohomology_linearMap_ext (B : Bimodule R A M) {N : Type*}
    [AddCommGroup N] [Module R N] {n : ℕ} {f g : B.hochschildCohomology n →ₗ[R] N}
    (h : f ∘ₗ B.hochschildCohomologyMk n = g ∘ₗ B.hochschildCohomologyMk n) : f = g :=
  LinearMap.ext fun z ↦ by
    obtain ⟨φ, rfl⟩ := B.hochschildCohomologyMk_surjective n z
    exact LinearMap.congr_fun h φ

/-- Universal descent of an $R$-linear map on `B.hochschildCocycles n` vanishing on
`B.hochschildCoboundaries n` to `B.hochschildCohomology n`. -/
noncomputable def hochschildCohomologyDesc (B : Bimodule R A M) {N : Type*}
    [AddCommGroup N] [Module R N] (n : ℕ) (f : B.hochschildCocycles n →ₗ[R] N)
    (hf : ∀ φ : B.hochschildCocycles n,
      (φ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M) ∈
        B.hochschildCoboundaries n → f φ = 0) :
    B.hochschildCohomology n →ₗ[R] N :=
  (B.hochschildCohomologyMk n).liftOfSurjective (B.hochschildCohomologyMk_surjective n)
    ⟨f, fun φ hφ ↦
      LinearMap.mem_ker.2 (hf φ ((B.hochschildCohomologyMk_eq_zero_iff φ).1
        (LinearMap.mem_ker.1 hφ)))⟩

/-- Evaluating `RotaBaxter.Bimodule.hochschildCohomologyDesc` on a cocycle class recovers `f φ`. -/
@[simp]
theorem hochschildCohomologyDesc_hochschildCohomologyMk (B : Bimodule R A M) {N : Type*}
    [AddCommGroup N] [Module R N] (n : ℕ) (f : B.hochschildCocycles n →ₗ[R] N)
    (hf : ∀ φ : B.hochschildCocycles n,
      (φ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M) ∈
        B.hochschildCoboundaries n → f φ = 0)
    (φ : B.hochschildCocycles n) :
    B.hochschildCohomologyDesc n f hf (B.hochschildCohomologyMk n φ) = f φ :=
  LinearMap.equivOfSurjective_apply _ _

/-- Composing `RotaBaxter.Bimodule.hochschildCohomologyDesc` with
`RotaBaxter.Bimodule.hochschildCohomologyMk` recovers `f`. -/
@[simp]
theorem hochschildCohomologyDesc_comp_hochschildCohomologyMk (B : Bimodule R A M) {N : Type*}
    [AddCommGroup N] [Module R N] (n : ℕ) (f : B.hochschildCocycles n →ₗ[R] N)
    (hf : ∀ φ : B.hochschildCocycles n,
      (φ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M) ∈
        B.hochschildCoboundaries n → f φ = 0) :
    B.hochschildCohomologyDesc n f hf ∘ₗ B.hochschildCohomologyMk n = f :=
  LinearMap.ext (B.hochschildCohomologyDesc_hochschildCohomologyMk n f hf)

end ComplexAndCohomology

/-! ### 4. Compatibility with unital Mathlib/`TauCeti` bimodules and nontriviality witnesses -/

section UnitalCompatibility

variable {R A M : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]
  [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]

variable (R A M) in
/-- Over a unital $R$-algebra $A$ and two-sided Mathlib module $M$, the cofaces of
`RotaBaxter.Bimodule.ofModule R A M` coincide with `TauCeti.hochschildBimoduleCoface R A M`. -/
@[simp, grind =]
theorem ofModule_hochschildCoface {n : ℕ} (i : Fin (n + 2)) :
    (ofModule R A M).hochschildCoface i = TauCeti.hochschildBimoduleCoface R A M i := by
  ext ψ a
  induction i using Fin.cases with
  | zero => simp
  | succ i =>
    induction i using Fin.lastCases with
    | last => simp [Fin.succ_last]
    | cast j => simp

variable (R A M) in
/-- Over a unital $R$-algebra $A$ and two-sided Mathlib module $M$, the Hochschild coboundary of
`RotaBaxter.Bimodule.ofModule R A M` coincides with `TauCeti.hochschildBimoduleCoboundary R A M`. -/
@[simp, grind =]
theorem ofModule_hochschildCoboundary (n : ℕ) :
    (ofModule R A M).hochschildCoboundary n = TauCeti.hochschildBimoduleCoboundary R A M n := by
  ext ψ a
  simp

end UnitalCompatibility

section Benchmarks

/-- Over any commutative ring $R$, evaluating $\delta^1(\mathrm{id}_R)$ on $(1, 1)$ in the regular
bimodule `RotaBaxter.Bimodule.adjoint R R` yields $1 \cdot 1 - 1 \cdot 1 + 1 \cdot 1 = 1$. -/
theorem adjoint_hochschildCoboundary_one_id_apply_ones (R : Type*) [CommRing R] :
    (adjoint R R).hochschildCoboundary 1
      (MultilinearMap.ofSubsingleton (RingHom.id R) R R 0 LinearMap.id) (fun _ ↦ 1) = 1 := by
  rw [(adjoint R R).hochschildCoboundary_ofSubsingleton]
  simp

/-- Over any nontrivial commutative ring $R$, the Hochschild coboundary in degree $1$ on
`RotaBaxter.Bimodule.adjoint R R` does not vanish on $\mathrm{id}_R$, witnessing that
$\delta^1 \ne 0$ and $\mathrm{id}_R \notin Z^1(R, R)$. -/
theorem adjoint_hochschildCoboundary_one_id_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    (adjoint R R).hochschildCoboundary 1
      (MultilinearMap.ofSubsingleton (RingHom.id R) R R 0 LinearMap.id) ≠ 0 := by
  intro h
  have h1 := DFunLike.congr_fun h (fun _ ↦ (1 : R))
  rw [adjoint_hochschildCoboundary_one_id_apply_ones, zero_apply] at h1
  exact one_ne_zero h1

/-- Concrete specialization on $\mathbb{Z}$: $\delta^1(\mathrm{id}_{\mathbb{Z}}) \ne 0$ on
`RotaBaxter.Bimodule.adjoint ℤ ℤ`. -/
theorem adjoint_int_hochschildCoboundary_one_id_ne_zero :
    (adjoint ℤ ℤ).hochschildCoboundary 1
      (MultilinearMap.ofSubsingleton (RingHom.id ℤ) ℤ ℤ 0 LinearMap.id) ≠ 0 :=
  adjoint_hochschildCoboundary_one_id_ne_zero ℤ

/-- Over any commutative ring $R$, the constant $0$-cochain with value $1 \in R$ is a degree-$0$
Hochschild cocycle of `RotaBaxter.Bimodule.adjoint R R`. -/
theorem constOfIsEmpty_one_mem_adjoint_hochschildCocycles_zero (R : Type*) [CommRing R] :
    MultilinearMap.constOfIsEmpty (RingHom.id R) (fun _ : Fin 0 ↦ R) (1 : R) ∈
      (adjoint R R).hochschildCocycles 0 := by
  rw [(adjoint R R).mem_hochschildCocycles_zero_iff]
  intro x
  simp [mul_comm]

/-- Over any nontrivial commutative ring $R$, the degree-$0$ Hochschild cohomology class of the
unit cocycle in `HH^0(R, R)` is nonzero, witnessing nontriviality of
`RotaBaxter.Bimodule.hochschildCohomology`. -/
theorem adjoint_hochschildCohomologyMk_zero_one_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    (adjoint R R).hochschildCohomologyMk 0
      ⟨MultilinearMap.constOfIsEmpty (RingHom.id R) (fun _ : Fin 0 ↦ R) (1 : R),
        constOfIsEmpty_one_mem_adjoint_hochschildCocycles_zero R⟩ ≠ 0 := by
  intro h
  rw [(adjoint R R).hochschildCohomologyMk_eq_zero_iff, (adjoint R R).hochschildCoboundaries_zero,
    Submodule.mem_bot] at h
  have h1 := DFunLike.congr_fun h 0
  simp only [MultilinearMap.constOfIsEmpty_apply, zero_apply] at h1
  exact one_ne_zero h1

end Benchmarks

end RotaBaxter.Bimodule
