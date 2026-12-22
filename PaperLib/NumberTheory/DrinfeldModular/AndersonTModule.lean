module

public import PaperLib.Algebra.OreExtension.Division
public import Mathlib.Data.Matrix.Basic
public import Mathlib.RingTheory.Nilpotent.Basic
public import TauCeti.Algebra.OreExtension.SkewPolynomial
public import TauCeti.FieldTheory.Finite.Frobenius

import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Data.Matrix.Mul

/-!
# Anderson $t$-Modules and Drinfeld Modules in Skew Polynomials

Over a finite field $F$ of cardinality $q = \lvert F \rvert$ and an $F$-algebra $K$ with
distinguished element $\theta \in K$, the twisted polynomial ring $K\{\tau\}$ with
$\tau x = x^q \tau$ is realized canonically by the Ore extension
`TauCeti.OreExtension (FiniteField.frobeniusAlgHom F K) 0` (`FrobeniusSkewPoly F K`).
Following [Anderson 1986], [Papanikolas–Ramachandran 2003], and [Brownawell–Papanikolas 2020],
this module establishes:

1. **Skew polynomial operations and constant-term differential (`FrobeniusSkewPoly`)**:
   the $F$-algebra homomorphism `diffConstAlgHom` ($\partial : K\{\tau\} \to K$ extracting the
   $\tau^0$-coefficient), degree arithmetic over fields (`natDegree_mul_of_ne_zero`), additive-group
   operator evaluation `evalLinearHom` on any $K$-algebra, and functorial base change along
   $F$-algebra maps (`baseChangeAlgHom`).
2. **Anderson $t$-modules (`TModule`)**: $d$-dimensional $t$-modules specified by
   $\Phi_t \in \mathrm{Mat}_d(K\{\tau\})$ with $\partial \Phi_t - \theta I_d$ nilpotent,
   the induced $F[X]$-action `eval` and `pointAction`, `NoNilpotence`, morphisms (`TModule.Hom`),
   isomorphisms (`TModule.Equiv`), short exact sequences (`TModule.IsShortExact`), and functorial
   base change (`TModule.baseChange`).
3. **Drinfeld, Carlitz, trivial, and triangular $t$-modules**: Drinfeld modules (`DrinfeldModule`),
   the Carlitz module (`carlitzTModule`), the trivial $t$-module $\mathbb{G}_{a,K}^s$
   (`trivialTModule`), and $2$-dimensional triangular $t$-modules (`triangularTModule`).

## Main declarations

* `DrinfeldModular.FrobeniusSkewPoly`, `DrinfeldModular.diffConstAlgHom`,
  `DrinfeldModular.evalLinearHom`, `DrinfeldModular.baseChangeAlgHom`.
* `DrinfeldModular.TModule`, `DrinfeldModular.TModule.eval`, `DrinfeldModular.TModule.NoNilpotence`,
  `DrinfeldModular.TModule.deg`, `DrinfeldModular.TModule.Hom`, `DrinfeldModular.TModule.Equiv`,
  `DrinfeldModular.TModule.IsShortExact`, `DrinfeldModular.TModule.baseChange`.
* `DrinfeldModular.DrinfeldModule`, `DrinfeldModular.carlitzTModule`,
  `DrinfeldModular.trivialTModule`, `DrinfeldModular.triangularTModule`.

## References

* Dawid E. Kędzierski., Piotr Krasoń, *Duality for t- modules: The Difficult Cases*,
  arXiv:2606.14399 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Matrix TauCeti.OreExtension

namespace DrinfeldModular

universe u v w

/-! ### 1. Skew Polynomial Ring `K{τ}` via Frobenius Ore Extensions -/

section SkewTau

variable (F : Type u) (K : Type v) [Field F] [Fintype F] [CommRing K] [Algebra F K]

/-- The skew-polynomial ring $K\{\tau\}$ over an $F$-algebra $K$ with $q = \lvert F \rvert$,
where $\tau x = x^q \tau$, realized as the Ore extension with zero derivation and twist
`FiniteField.frobeniusAlgHom F K`. -/
abbrev FrobeniusSkewPoly : Type v :=
  TauCeti.OreExtension (FiniteField.frobeniusAlgHom F K) 0

/-- The $q^k$-th Frobenius endomorphism $x \mapsto x^{q^k}$ on $K$, where $q = \lvert F \rvert$. -/
def frobPow (k : ℕ) : K →ₐ[F] K :=
  (FiniteField.frobeniusAlgHom F K) ^ k

theorem frobPow_def (k : ℕ) : frobPow F K k = (FiniteField.frobeniusAlgHom F K) ^ k := by rfl

@[simp, grind =]
theorem frobPow_zero (x : K) : frobPow F K 0 x = x := by
  simp [frobPow]

@[simp, grind =]
theorem frobPow_one (x : K) : frobPow F K 1 x = x ^ Nat.card F := by
  simp [frobPow, FiniteField.frobeniusAlgHom_apply, Nat.card_eq_fintype_card]

theorem frobPow_apply (k : ℕ) (x : K) : frobPow F K k x = x ^ Nat.card F ^ k := by
  rw [frobPow_def, TauCeti.FiniteField.frobeniusAlgHom_pow_apply]

theorem frobPow_eq_iterate (k : ℕ) (x : K) :
    frobPow F K k x = (FiniteField.frobeniusAlgHom F K : K → K)^[k] x := by
  rw [frobPow_def, AlgHom.coe_pow]

theorem frobPow_add (m n : ℕ) (x : K) :
    frobPow F K (m + n) x = frobPow F K m (frobPow F K n x) := by
  simp [frobPow, pow_add, AlgHom.mul_apply]

/-- The constant-term differential map $\partial : K\{\tau\} \to K$ sending $\sum a_i \tau^i$
to $a_0$, as an $F$-algebra homomorphism. -/
def diffConstAlgHom : FrobeniusSkewPoly F K →ₐ[F] K :=
  TauCeti.OreExtension.liftAlgHom (AlgHom.id F K) (0 : K) fun a ↦ by simp

theorem diffConstAlgHom_def :
    diffConstAlgHom F K = TauCeti.OreExtension.liftAlgHom (AlgHom.id F K) 0
      (fun a ↦ by simp) := by rfl

@[simp, grind =]
theorem diffConstAlgHom_C (a : K) :
    diffConstAlgHom F K (C a) = a :=
  TauCeti.OreExtension.liftAlgHom_C _ _ _ a

@[simp, grind =]
theorem diffConstAlgHom_X :
    diffConstAlgHom F K X = 0 :=
  TauCeti.OreExtension.liftAlgHom_X _ _ _

@[simp, grind =]
theorem diffConstAlgHom_monomial (n : ℕ) (a : K) :
    diffConstAlgHom F K (monomial n a) = if n = 0 then a else 0 := by
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, diffConstAlgHom_C, diffConstAlgHom_X]
  cases n <;> simp

theorem diffConstAlgHom_eq_coeff_zero (p : FrobeniusSkewPoly F K) :
    diffConstAlgHom F K p = p.coeff 0 := by
  induction p using TauCeti.OreExtension.induction_on with
  | zero => simp
  | add n a p _ _ ih =>
    rw [map_add, coeff_add, diffConstAlgHom_monomial, coeff_monomial, ih]

/-- The $q$-Frobenius skew commutation $\tau \cdot C(a) = C(a^q) \cdot \tau$. -/
theorem tau_mul_C (a : K) :
    (X : FrobeniusSkewPoly F K) * C a = C (frobPow F K 1 a) * X := by
  rw [frobPow_one]
  simpa [FiniteField.frobeniusAlgHom_apply, Nat.card_eq_fintype_card] using
    TauCeti.OreExtension.X_mul_C_zero (σ := FiniteField.frobeniusAlgHom F K) a

/-- Iterated skew commutation $\tau^k \cdot C(a) = C(a^{q^k}) \cdot \tau^k$. -/
theorem tau_pow_mul_C (k : ℕ) (a : K) :
    (X : FrobeniusSkewPoly F K) ^ k * C a = C (frobPow F K k a) * X ^ k := by
  rw [frobPow_eq_iterate]
  exact TauCeti.OreExtension.X_pow_mul_C_zero (σ := FiniteField.frobeniusAlgHom F K) k a

/-- Degree-zero characterization in `FrobeniusSkewPoly`: $\deg_\tau(p) = 0$ implies $p = C(p_0)$. -/
theorem eq_C_of_natDegree_eq_zero {p : FrobeniusSkewPoly F K} (hp : p.natDegree = 0) :
    p = C (p.coeff 0) :=
  TauCeti.OreExtension.eq_C_coeff_zero_of_natDegree_eq_zero hp

/-- Evaluation of $K\{\tau\}$ as $F$-linear endomorphisms of any $K$-algebra $L$ via
$\tau \mapsto (x \mapsto x^q)$ and $C(a) \mapsto (x \mapsto \iota(a) x)$. -/
def evalLinearHom (L : Type w) [CommRing L] [Algebra F L] [Algebra K L] [IsScalarTower F K L] :
    FrobeniusSkewPoly F K →ₐ[F] Module.End F L :=
  TauCeti.OreExtension.liftAlgHom
    ((Algebra.lmul F L).comp (Algebra.algHom F K L))
    (FiniteField.frobeniusAlgHom F L).toLinearMap
    fun a ↦ by
      ext x
      simp [mul_apply_eq_comp, FiniteField.frobeniusAlgHom_apply, mul_pow]

@[simp, grind =]
theorem evalLinearHom_C (L : Type w) [CommRing L] [Algebra F L] [Algebra K L]
    [IsScalarTower F K L] (a : K) (x : L) :
    evalLinearHom F K L (C a) x = algebraMap K L a * x := by
  simp [evalLinearHom]
  rfl

@[simp, grind =]
theorem evalLinearHom_X (L : Type w) [CommRing L] [Algebra F L] [Algebra K L]
    [IsScalarTower F K L] (x : L) :
    evalLinearHom F K L X x = x ^ Nat.card F := by
  simp [evalLinearHom, FiniteField.frobeniusAlgHom_apply, Nat.card_eq_fintype_card]

/-- Functorial base change $K\{\tau\} \to_F L\{\tau\}$ induced by an $F$-algebra homomorphism
$f : K \to_F L$. -/
def baseChangeAlgHom {L : Type w} [CommRing L] [Algebra F L] (f : K →ₐ[F] L) :
    FrobeniusSkewPoly F K →ₐ[F] FrobeniusSkewPoly F L :=
  TauCeti.OreExtension.mapAlgHom f
    (fun a ↦ by simp [FiniteField.frobeniusAlgHom_apply])
    (fun _ ↦ by simp)

@[simp, grind =]
theorem baseChangeAlgHom_C {L : Type w} [CommRing L] [Algebra F L] (f : K →ₐ[F] L) (a : K) :
    baseChangeAlgHom F K f (C a) = C (f a) := by
  rw [baseChangeAlgHom]
  exact TauCeti.OreExtension.mapAlgHom_C f _ _ a

@[simp, grind =]
theorem baseChangeAlgHom_X {L : Type w} [CommRing L] [Algebra F L] (f : K →ₐ[F] L) :
    baseChangeAlgHom F K f X = X := by
  rw [baseChangeAlgHom]
  exact TauCeti.OreExtension.mapAlgHom_X f _ _

@[simp, grind =]
theorem coeff_baseChangeAlgHom {L : Type w} [CommRing L] [Algebra F L] (f : K →ₐ[F] L)
    (p : FrobeniusSkewPoly F K) (n : ℕ) :
    (baseChangeAlgHom F K f p).coeff n = f (p.coeff n) := by
  rw [baseChangeAlgHom]
  exact TauCeti.OreExtension.coeff_mapAlgHom f _ _ p n

theorem diffConstAlgHom_baseChange {L : Type w} [CommRing L] [Algebra F L] (f : K →ₐ[F] L)
    (p : FrobeniusSkewPoly F K) :
    diffConstAlgHom F L (baseChangeAlgHom F K f p) = f (diffConstAlgHom F K p) := by
  rw [diffConstAlgHom_eq_coeff_zero, diffConstAlgHom_eq_coeff_zero, coeff_baseChangeAlgHom]

end SkewTau

section SkewTauField

variable {F : Type u} {K : Type v} [Field F] [Fintype F] [Field K] [Algebra F K]

theorem frobeniusAlgHom_injective :
    Function.Injective (FiniteField.frobeniusAlgHom F K : K → K) :=
  (FiniteField.frobeniusAlgHom F K).toRingHom.injective

/-- When $K$ is a field, `FrobeniusSkewPoly F K` has no zero divisors. -/
theorem noZeroDivisors_frobeniusSkewPoly : NoZeroDivisors (FrobeniusSkewPoly F K) :=
  TauCeti.OreExtension.noZeroDivisors (frobeniusAlgHom_injective (F := F) (K := K))

/-- Product nonvanishing in `FrobeniusSkewPoly F K` over a field $K$. -/
theorem skew_mul_ne_zero {p q : FrobeniusSkewPoly F K} (hp : p ≠ 0) (hq : q ≠ 0) :
    p * q ≠ 0 :=
  TauCeti.OreExtension.mul_ne_zero_of_injective
    (frobeniusAlgHom_injective (F := F) (K := K)) hp hq

/-- Additivity of $\tau$-degree for nonzero products in `FrobeniusSkewPoly F K` over a field $K$. -/
theorem natDegree_mul_of_ne_zero {p q : FrobeniusSkewPoly F K} (hp : p ≠ 0) (hq : q ≠ 0) :
    (p * q).natDegree = p.natDegree + q.natDegree := by
  refine (TauCeti.OreExtension.natDegree_mul_le p q).antisymm ?_
  refine TauCeti.OreExtension.le_natDegree_of_ne_zero ?_
  rw [TauCeti.OreExtension.coeff_mul_degree_add_degree]
  have h1 : p.leadingCoeff ≠ 0 := TauCeti.OreExtension.leadingCoeff_eq_zero.not.mpr hp
  have h2 : q.leadingCoeff ≠ 0 := TauCeti.OreExtension.leadingCoeff_eq_zero.not.mpr hq
  have h3 : ((FiniteField.frobeniusAlgHom F K : K → K)^[p.natDegree] q.leadingCoeff) ≠ 0 := by
    rw [← frobPow_eq_iterate, frobPow_apply]
    exact pow_ne_zero _ h2
  exact mul_ne_zero h1 h3

/-- Leading coefficient of a product in `FrobeniusSkewPoly F K`. -/
theorem leadingCoeff_mul_of_ne_zero {p q : FrobeniusSkewPoly F K} (hp : p ≠ 0) (hq : q ≠ 0) :
    (p * q).leadingCoeff = p.leadingCoeff * frobPow F K p.natDegree q.leadingCoeff := by
  rw [TauCeti.OreExtension.leadingCoeff_def, natDegree_mul_of_ne_zero hp hq,
    TauCeti.OreExtension.coeff_mul_degree_add_degree, frobPow_eq_iterate]

/-- Left multiplication by a nonzero skew polynomial preserves $\tau$-degree inequalities. -/
theorem natDegree_baseChangeAlgHom {L : Type w} [Field L] [Algebra F L] (f : K →ₐ[F] L)
    (p : FrobeniusSkewPoly F K) :
    (baseChangeAlgHom F K f p).natDegree = p.natDegree := by
  by_cases hp : p = 0
  · simp [hp]
  · refine le_antisymm ?_ ?_
    · refine TauCeti.OreExtension.natDegree_le_iff.mpr fun j hj ↦ ?_
      rw [coeff_baseChangeAlgHom,
        TauCeti.OreExtension.coeff_eq_zero_of_natDegree_lt hj, map_zero]
    · refine TauCeti.OreExtension.le_natDegree_of_ne_zero ?_
      rw [coeff_baseChangeAlgHom, ← TauCeti.OreExtension.leadingCoeff_def]
      exact (map_ne_zero_iff f.toRingHom f.toRingHom.injective).mpr
        (TauCeti.OreExtension.leadingCoeff_eq_zero.not.mpr hp)

end SkewTauField

/-! ### 2. Anderson $t$-Modules, Morphisms, and Exact Sequences -/

section TModuleDefs

variable (F : Type u) (K : Type v) [Field F] [Fintype F] [CommRing K] [Algebra F K]

/-- An Anderson $t$-module $\Phi$ of dimension $d$ over $K$ (equipped with $\iota(t) = \theta$),
specified by $\Phi_t \in \mathrm{Mat}_d(K\{\tau\})$ such that $\partial\Phi_t - \theta I_d$ is
nilpotent. -/
structure TModule (θ : K) (d : ℕ) where
  /-- The skew-polynomial matrix $\Phi_t = \Phi(t) \in \mathrm{Mat}_d(K\{\tau\})$. -/
  atT : Matrix (Fin d) (Fin d) (FrobeniusSkewPoly F K)
  /-- Nilpotence condition on $\partial \Phi_t - \theta I_d$. -/
  nilpotent_sub :
    IsNilpotent (atT.map (diffConstAlgHom F K) - θ • (1 : Matrix (Fin d) (Fin d) K))

attribute [ext] TModule

namespace TModule

variable {F K} {θ : K} {d e : ℕ}

/-- The $F$-algebra homomorphism $\Phi : F[X] \to \mathrm{Mat}_d(K\{\tau\})$ sending $X$ to
$\Phi_t$. -/
def eval (Φ : TModule F K θ d) :
    Polynomial F →ₐ[F] Matrix (Fin d) (Fin d) (FrobeniusSkewPoly F K) :=
  Polynomial.aeval Φ.atT

theorem eval_def (Φ : TModule F K θ d) : Φ.eval = Polynomial.aeval Φ.atT := by rfl

@[simp, grind =]
theorem eval_X (Φ : TModule F K θ d) : Φ.eval Polynomial.X = Φ.atT :=
  Polynomial.aeval_X Φ.atT

@[simp, grind =]
theorem eval_C (Φ : TModule F K θ d) (c : F) :
    Φ.eval (Polynomial.C c) = c • (1 : Matrix (Fin d) (Fin d) (FrobeniusSkewPoly F K)) := by
  rw [eval_def, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]

/-- A $t$-module $\Phi$ has *no nilpotence* when $\partial \Phi_t = \theta I_d$. -/
def NoNilpotence (Φ : TModule F K θ d) : Prop :=
  Φ.atT.map (diffConstAlgHom F K) = θ • (1 : Matrix (Fin d) (Fin d) K)

theorem noNilpotence_iff (Φ : TModule F K θ d) :
    Φ.NoNilpotence ↔ Φ.atT.map (diffConstAlgHom F K) = θ • (1 : Matrix (Fin d) (Fin d) K) :=
  Iff.rfl

/-- Construct a $t$-module with no nilpotence directly from $\partial \Phi_t = \theta I_d$. -/
def mkOfNoNilpotence (atT : Matrix (Fin d) (Fin d) (FrobeniusSkewPoly F K))
    (h : atT.map (diffConstAlgHom F K) = θ • (1 : Matrix (Fin d) (Fin d) K)) :
    TModule F K θ d where
  atT := atT
  nilpotent_sub := by
    rw [h, sub_self]
    exact IsNilpotent.zero

theorem noNilpotence_mkOfNoNilpotence (atT : Matrix (Fin d) (Fin d) (FrobeniusSkewPoly F K))
    (h : atT.map (diffConstAlgHom F K) = θ • (1 : Matrix (Fin d) (Fin d) K)) :
    (mkOfNoNilpotence atT h).NoNilpotence := h

@[simp, grind =]
theorem atT_mkOfNoNilpotence (atT : Matrix (Fin d) (Fin d) (FrobeniusSkewPoly F K))
    (h : atT.map (diffConstAlgHom F K) = θ • (1 : Matrix (Fin d) (Fin d) K)) :
    (mkOfNoNilpotence atT h).atT = atT := by rfl

/-- The $\tau$-degree $\deg_\tau \Phi$ of a $t$-module $\Phi$, defined as the maximum $\tau$-degree
of the entries of $\Phi_t$. -/
def deg (Φ : TModule F K θ d) : ℕ :=
  Finset.univ.sup fun ij : Fin d × Fin d ↦ (Φ.atT ij.1 ij.2).natDegree

theorem deg_def (Φ : TModule F K θ d) :
    Φ.deg = Finset.univ.sup fun ij : Fin d × Fin d ↦ (Φ.atT ij.1 ij.2).natDegree := by rfl

theorem entry_natDegree_le_deg (Φ : TModule F K θ d) (i j : Fin d) :
    (Φ.atT i j).natDegree ≤ Φ.deg :=
  Finset.le_sup (f := fun ij : Fin d × Fin d ↦ (Φ.atT ij.1 ij.2).natDegree) (Finset.mem_univ (i, j))

/-- The $F$-linear action of a skew-polynomial matrix $M \in \mathrm{Mat}_{e \times d}(K\{\tau\})$
on $L$-valued column vectors $(L^d \to_F L^e)$ for any $K$-algebra $L$. -/
def matrixApply (L : Type w) [CommRing L] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
    {m n : ℕ} (M : Matrix (Fin m) (Fin n) (FrobeniusSkewPoly F K)) :
    (Fin n → L) →ₗ[F] (Fin m → L) where
  toFun v i := ∑ j : Fin n, evalLinearHom F K L (M i j) (v j)
  map_add' u v := by
    ext i
    simp [map_add, Finset.sum_add_distrib]
  map_smul' c v := by
    ext i
    simp [Finset.smul_sum, map_smul]

@[simp, grind =]
theorem matrixApply_apply (L : Type w) [CommRing L] [Algebra F L] [Algebra K L]
    [IsScalarTower F K L] {m n : ℕ} (M : Matrix (Fin m) (Fin n) (FrobeniusSkewPoly F K))
    (v : Fin n → L) (i : Fin m) :
    matrixApply L M v i = ∑ j : Fin n, evalLinearHom F K L (M i j) (v j) := by rfl

theorem matrixApply_one (L : Type w) [CommRing L] [Algebra F L] [Algebra K L]
    [IsScalarTower F K L] {n : ℕ} (v : Fin n → L) :
    matrixApply L (1 : Matrix (Fin n) (Fin n) (FrobeniusSkewPoly F K)) v = v := by
  ext i
  have h : ∀ j : Fin n,
      evalLinearHom F K L ((1 : Matrix (Fin n) (Fin n) (FrobeniusSkewPoly F K)) i j) (v j) =
        if i = j then v i else 0 := by
    intro j
    rw [Matrix.one_apply]
    split_ifs with hij <;> simp [hij]
  simp [matrixApply_apply, h]

theorem matrixApply_mul (L : Type w) [CommRing L] [Algebra F L] [Algebra K L]
    [IsScalarTower F K L] {m n p : ℕ}
    (M : Matrix (Fin m) (Fin n) (FrobeniusSkewPoly F K))
    (N : Matrix (Fin n) (Fin p) (FrobeniusSkewPoly F K)) (v : Fin p → L) :
    matrixApply L (M * N) v = matrixApply L M (matrixApply L N v) := by
  ext i
  simp only [matrixApply_apply, Matrix.mul_apply, map_sum, LinearMap.sum_apply, map_mul,
    mul_apply_eq_comp]
  rw [Finset.sum_comm]

theorem matrixApply_add (L : Type w) [CommRing L] [Algebra F L] [Algebra K L]
    [IsScalarTower F K L] {m n : ℕ} (M N : Matrix (Fin m) (Fin n) (FrobeniusSkewPoly F K)) :
    matrixApply L (M + N) = matrixApply L M + matrixApply L N := by
  refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
  simp [matrixApply_apply, map_add, Finset.sum_add_distrib]

/-- The $F[X]$-module representation $\Phi : F[X] \to_{\mathrm{Alg}_F} \mathrm{End}_F(L^d)$
attached to a $t$-module $\Phi$ over any $K$-algebra $L$. -/
def pointAction (Φ : TModule F K θ d) (L : Type w) [CommRing L] [Algebra F L] [Algebra K L]
    [IsScalarTower F K L] : Polynomial F →ₐ[F] Module.End F (Fin d → L) where
  toFun a := matrixApply L (Φ.eval a)
  map_one' := LinearMap.ext fun v ↦ by simp [map_one, matrixApply_one]
  map_mul' a b := LinearMap.ext fun v ↦ by simp [map_mul, matrixApply_mul, mul_apply_eq_comp]
  map_zero' := LinearMap.ext fun v ↦ funext fun i ↦ by simp [map_zero, matrixApply_apply]
  map_add' a b := LinearMap.ext fun v ↦ by simp [map_add, matrixApply_add]
  commutes' c := LinearMap.ext fun v ↦ funext fun i ↦ by
    rw [Polynomial.algebraMap_eq]
    simp only [eval_C, Module.algebraMap_end_apply, Pi.smul_apply, matrixApply_apply]
    have hsmul : ∀ j : Fin d,
        evalLinearHom F K L
          ((c • (1 : Matrix (Fin d) (Fin d) (FrobeniusSkewPoly F K))) i j) (v j) =
          if i = j then c • v i else 0 := by
      intro j
      rw [Matrix.smul_apply, Matrix.one_apply]
      split_ifs with hij
      · subst hij
        rw [map_smul, map_one, LinearMap.smul_apply, one_apply_eq_self]
      · simp
    simp_rw [hsmul]
    simp

@[simp, grind =]
theorem pointAction_apply (Φ : TModule F K θ d) (L : Type w) [CommRing L] [Algebra F L]
    [Algebra K L] [IsScalarTower F K L] (a : Polynomial F) (v : Fin d → L) :
    Φ.pointAction L a v = matrixApply L (Φ.eval a) v := by rfl

theorem pointAction_X (Φ : TModule F K θ d) (L : Type w) [CommRing L] [Algebra F L]
    [Algebra K L] [IsScalarTower F K L] (v : Fin d → L) :
    Φ.pointAction L Polynomial.X v = matrixApply L Φ.atT v := by
  simp

/-- A morphism $M : \Phi \to \Psi$ of $t$-modules over $K$ is a matrix
$M \in \mathrm{Mat}_{e \times d}(K\{\tau\})$ satisfying $M \Phi_t = \Psi_t M$. -/
structure Hom (Φ : TModule F K θ d) (Ψ : TModule F K θ e) where
  /-- Underlying matrix in $\mathrm{Mat}_{e \times d}(K\{\tau\})$. -/
  mat : Matrix (Fin e) (Fin d) (FrobeniusSkewPoly F K)
  /-- Intertwining condition $M \Phi_t = \Psi_t M$. -/
  comm : mat * Φ.atT = Ψ.atT * mat

attribute [ext] Hom

namespace Hom

/-- Identity morphism on a $t$-module $\Phi$. -/
def id (Φ : TModule F K θ d) : Hom Φ Φ where
  mat := 1
  comm := by simp

@[simp, grind =]
theorem id_mat (Φ : TModule F K θ d) : (id Φ).mat = 1 := by rfl

/-- Composition of $t$-module morphisms. -/
def comp {d₁ d₂ d₃ : ℕ} {Φ₁ : TModule F K θ d₁} {Φ₂ : TModule F K θ d₂}
    {Φ₃ : TModule F K θ d₃} (g : Hom Φ₂ Φ₃) (f : Hom Φ₁ Φ₂) : Hom Φ₁ Φ₃ where
  mat := g.mat * f.mat
  comm := by
    rw [Matrix.mul_assoc, f.comm, ← Matrix.mul_assoc, g.comm, Matrix.mul_assoc]

@[simp, grind =]
theorem comp_mat {d₁ d₂ d₃ : ℕ} {Φ₁ : TModule F K θ d₁} {Φ₂ : TModule F K θ d₂}
    {Φ₃ : TModule F K θ d₃} (g : Hom Φ₂ Φ₃) (f : Hom Φ₁ Φ₂) :
    (g.comp f).mat = g.mat * f.mat := by rfl

theorem eval_comm {Φ : TModule F K θ d} {Ψ : TModule F K θ e} (f : Hom Φ Ψ)
    (a : Polynomial F) : f.mat * Φ.eval a = Ψ.eval a * f.mat := by
  induction a using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, Matrix.mul_add, Matrix.add_mul, hp, hq]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, eval_C, eval_X]
    have hpow : f.mat * Φ.atT ^ n = Ψ.atT ^ n * f.mat := by
      induction n with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, f.comm, ← Matrix.mul_assoc,
          ← pow_succ]
    calc
      f.mat * ((c • (1 : Matrix (Fin d) (Fin d) (FrobeniusSkewPoly F K))) * Φ.atT ^ n)
          = c • (f.mat * Φ.atT ^ n) := by
        rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]
      _ = c • (Ψ.atT ^ n * f.mat) := by rw [hpow]
      _ = ((c • (1 : Matrix (Fin e) (Fin e) (FrobeniusSkewPoly F K))) * Ψ.atT ^ n) * f.mat := by
        rw [Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul]

/-- Induced $F$-linear map $L^d \to_F L^e$ on $L$-points for any $K$-algebra $L$. -/
def apply {Φ : TModule F K θ d} {Ψ : TModule F K θ e} (f : Hom Φ Ψ)
    (L : Type w) [CommRing L] [Algebra F L] [Algebra K L] [IsScalarTower F K L] :
    (Fin d → L) →ₗ[F] (Fin e → L) :=
  matrixApply L f.mat

@[simp, grind =]
theorem apply_apply {Φ : TModule F K θ d} {Ψ : TModule F K θ e} (f : Hom Φ Ψ)
    (L : Type w) [CommRing L] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
    (v : Fin d → L) :
    f.apply L v = matrixApply L f.mat v := by rfl

theorem apply_comp {d₁ d₂ d₃ : ℕ} {Φ₁ : TModule F K θ d₁} {Φ₂ : TModule F K θ d₂}
    {Φ₃ : TModule F K θ d₃} (g : Hom Φ₂ Φ₃) (f : Hom Φ₁ Φ₂)
    (L : Type w) [CommRing L] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
    (v : Fin d₁ → L) :
    (g.comp f).apply L v = g.apply L (f.apply L v) :=
  matrixApply_mul L g.mat f.mat v

theorem apply_pointAction {Φ : TModule F K θ d} {Ψ : TModule F K θ e} (f : Hom Φ Ψ)
    (L : Type w) [CommRing L] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
    (a : Polynomial F) (v : Fin d → L) :
    f.apply L (Φ.pointAction L a v) = Ψ.pointAction L a (f.apply L v) := by
  change matrixApply L f.mat (matrixApply L (Φ.eval a) v) =
    matrixApply L (Ψ.eval a) (matrixApply L f.mat v)
  rw [← matrixApply_mul, f.eval_comm a, matrixApply_mul]

end Hom

/-- An isomorphism $\Phi \cong \Psi$ of $t$-modules over $K$. -/
structure Equiv (Φ : TModule F K θ d) (Ψ : TModule F K θ e) where
  /-- Forward $t$-module morphism. -/
  toHom : Hom Φ Ψ
  /-- Inverse $t$-module morphism. -/
  invHom : Hom Ψ Φ
  /-- Left inverse matrix identity. -/
  left_inv : invHom.mat * toHom.mat = 1
  /-- Right inverse matrix identity. -/
  right_inv : toHom.mat * invHom.mat = 1

namespace Equiv

/-- Reflexivity of $t$-module isomorphism. -/
def refl (Φ : TModule F K θ d) : Equiv Φ Φ where
  toHom := Hom.id Φ
  invHom := Hom.id Φ
  left_inv := by simp [Hom.id]
  right_inv := by simp [Hom.id]

/-- Symmetry of $t$-module isomorphism. -/
def symm {Φ : TModule F K θ d} {Ψ : TModule F K θ e} (e' : Equiv Φ Ψ) : Equiv Ψ Φ where
  toHom := e'.invHom
  invHom := e'.toHom
  left_inv := e'.right_inv
  right_inv := e'.left_inv

/-- Transitivity of $t$-module isomorphism. -/
def trans {d₁ d₂ d₃ : ℕ} {Φ₁ : TModule F K θ d₁} {Φ₂ : TModule F K θ d₂}
    {Φ₃ : TModule F K θ d₃} (e₁ : Equiv Φ₁ Φ₂) (e₂ : Equiv Φ₂ Φ₃) : Equiv Φ₁ Φ₃ where
  toHom := e₂.toHom.comp e₁.toHom
  invHom := e₁.invHom.comp e₂.invHom
  left_inv := by
    simp only [Hom.comp]
    calc
      (e₁.invHom.mat * e₂.invHom.mat) * (e₂.toHom.mat * e₁.toHom.mat)
          = e₁.invHom.mat * (e₂.invHom.mat * e₂.toHom.mat) * e₁.toHom.mat := by
        simp [Matrix.mul_assoc]
      _ = 1 := by rw [e₂.left_inv, Matrix.mul_one, e₁.left_inv]
  right_inv := by
    simp only [Hom.comp]
    calc
      (e₂.toHom.mat * e₁.toHom.mat) * (e₁.invHom.mat * e₂.invHom.mat)
          = e₂.toHom.mat * (e₁.toHom.mat * e₁.invHom.mat) * e₂.invHom.mat := by
        simp [Matrix.mul_assoc]
      _ = 1 := by rw [e₁.right_inv, Matrix.mul_one, e₂.right_inv]

/-- Build an isomorphism $\Phi \cong \Psi$ from an invertible matrix $M$ satisfying
$M \Phi_t M^{-1} = \Psi_t$. -/
def ofConj {Φ Ψ : TModule F K θ d} (M N : Matrix (Fin d) (Fin d) (FrobeniusSkewPoly F K))
    (hMN : M * N = 1) (hNM : N * M = 1) (hconj : M * Φ.atT * N = Ψ.atT) :
    Equiv Φ Ψ where
  toHom :=
    { mat := M
      comm := by
        calc
          M * Φ.atT = (M * Φ.atT) * (N * M) := by rw [hNM, Matrix.mul_one]
          _ = (M * Φ.atT * N) * M := by simp [Matrix.mul_assoc]
          _ = Ψ.atT * M := by rw [hconj] }
  invHom :=
    { mat := N
      comm := by
        calc
          N * Ψ.atT = N * (M * Φ.atT * N) := by rw [hconj]
          _ = (N * M) * Φ.atT * N := by simp [Matrix.mul_assoc]
          _ = Φ.atT * N := by rw [hNM, Matrix.one_mul] }
  left_inv := hNM
  right_inv := hMN

@[simp, grind =]
theorem ofConj_toHom_mat {Φ Ψ : TModule F K θ d}
    (M N : Matrix (Fin d) (Fin d) (FrobeniusSkewPoly F K))
    (hMN : M * N = 1) (hNM : N * M = 1) (hconj : M * Φ.atT * N = Ψ.atT) :
    (ofConj M N hMN hNM hconj).toHom.mat = M := by rfl

@[simp, grind =]
theorem ofConj_invHom_mat {Φ Ψ : TModule F K θ d}
    (M N : Matrix (Fin d) (Fin d) (FrobeniusSkewPoly F K))
    (hMN : M * N = 1) (hNM : N * M = 1) (hconj : M * Φ.atT * N = Ψ.atT) :
    (ofConj M N hMN hNM hconj).invHom.mat = N := by rfl

end Equiv

/-- Short exactness of a pair of $t$-module morphisms $0 \to \Phi_1 \xrightarrow{\iota} \Phi
\xrightarrow{\pi} \Phi_2 \to 0$: $\pi \circ \iota = 0$, and on $L$-points over every commutative
$K$-algebra $L$, $\iota_L$ is injective, $\pi_L$ is surjective, and
$\mathrm{im}(\iota_L) = \ker(\pi_L)$. -/
def IsShortExact {d₁ d d₂ : ℕ} {Φ₁ : TModule F K θ d₁} {Φ : TModule F K θ d}
    {Φ₂ : TModule F K θ d₂} (ι : Hom Φ₁ Φ) (π : Hom Φ Φ₂) : Prop :=
  π.mat * ι.mat = 0 ∧
    ∀ (L : Type v) [CommRing L] [Algebra F L] [Algebra K L] [IsScalarTower F K L],
      Function.Injective (ι.apply L) ∧
      Function.Surjective (π.apply L) ∧
      Set.range (ι.apply L) = LinearMap.ker (π.apply L)

theorem isShortExact_iff {d₁ d d₂ : ℕ} {Φ₁ : TModule F K θ d₁} {Φ : TModule F K θ d}
    {Φ₂ : TModule F K θ d₂} (ι : Hom Φ₁ Φ) (π : Hom Φ Φ₂) :
    IsShortExact ι π ↔
      π.mat * ι.mat = 0 ∧
        ∀ (L : Type v) [CommRing L] [Algebra F L] [Algebra K L] [IsScalarTower F K L],
          Function.Injective (ι.apply L) ∧
          Function.Surjective (π.apply L) ∧
          Set.range (ι.apply L) = LinearMap.ker (π.apply L) :=
  Iff.rfl

/-- Split exactness of $t$-module morphisms over $K\{\tau\}$ implies `IsShortExact`. -/
theorem isShortExact_of_split {d₁ d d₂ : ℕ} {Φ₁ : TModule F K θ d₁} {Φ : TModule F K θ d}
    {Φ₂ : TModule F K θ d₂} (ι : Hom Φ₁ Φ) (π : Hom Φ Φ₂)
    (q : Matrix (Fin d₁) (Fin d) (FrobeniusSkewPoly F K))
    (s : Matrix (Fin d) (Fin d₂) (FrobeniusSkewPoly F K))
    (hcomp : π.mat * ι.mat = 0) (hqι : q * ι.mat = 1) (hπs : π.mat * s = 1)
    (hsplit : ι.mat * q + s * π.mat = 1) :
    IsShortExact ι π := by
  refine ⟨hcomp, fun L _ _ _ _ ↦ ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    have hx := congrArg (matrixApply L q) hxy
    simpa [Hom.apply, ← matrixApply_mul, hqι, matrixApply_one] using hx
  · intro y
    refine ⟨matrixApply L s y, ?_⟩
    change matrixApply L π.mat (matrixApply L s y) = y
    rw [← matrixApply_mul, hπs, matrixApply_one]
  · ext v
    simp only [Set.mem_range, SetLike.mem_coe, LinearMap.mem_ker]
    constructor
    · rintro ⟨x, rfl⟩
      change matrixApply L π.mat (matrixApply L ι.mat x) = 0
      rw [← matrixApply_mul, hcomp]
      ext i
      simp
    · intro hv
      refine ⟨matrixApply L q v, ?_⟩
      change matrixApply L ι.mat (matrixApply L q v) = v
      have h1 : (matrixApply L (ι.mat * q + s * π.mat)) v = v := by
        rw [hsplit, matrixApply_one]
      rw [matrixApply_add, LinearMap.add_apply, matrixApply_mul, matrixApply_mul] at h1
      have hv0 : matrixApply L π.mat v = 0 := hv
      rw [hv0, map_zero, add_zero] at h1
      exact h1

/-- Functorial base change of a $t$-module $\Phi$ along an $F$-algebra homomorphism
$f : K \to_F L$. -/
def baseChange {L : Type w} [CommRing L] [Algebra F L] (f : K →ₐ[F] L)
    (Φ : TModule F K θ d) : TModule F L (f θ) d where
  atT := Φ.atT.map (baseChangeAlgHom F K f)
  nilpotent_sub := by
    have hmap :
        (Φ.atT.map (baseChangeAlgHom F K f)).map (diffConstAlgHom F L) -
          f θ • (1 : Matrix (Fin d) (Fin d) L) =
          (Φ.atT.map (diffConstAlgHom F K) - θ • (1 : Matrix (Fin d) (Fin d) K)).map f := by
      ext i j
      simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, diffConstAlgHom_baseChange]
      split_ifs <;> simp
    rw [hmap]
    exact Φ.nilpotent_sub.map f.toRingHom.mapMatrix

@[simp, grind =]
theorem baseChange_atT {L : Type w} [CommRing L] [Algebra F L] (f : K →ₐ[F] L)
    (Φ : TModule F K θ d) :
    (Φ.baseChange f).atT = Φ.atT.map (baseChangeAlgHom F K f) := by rfl

theorem baseChange_noNilpotence {L : Type w} [CommRing L] [Algebra F L] (f : K →ₐ[F] L)
    {Φ : TModule F K θ d} (hΦ : Φ.NoNilpotence) :
    (Φ.baseChange f).NoNilpotence := by
  ext i j
  have hij := congrArg (fun M : Matrix (Fin d) (Fin d) K ↦ M i j) hΦ
  simp only [baseChange, Matrix.map_apply, diffConstAlgHom_baseChange,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hij ⊢
  rw [hij]
  split_ifs <;> simp

/-- Base change of a $t$-module isomorphism along an $F$-algebra homomorphism $f : K \to_F L$. -/
def Equiv.baseChange {L : Type w} [CommRing L] [Algebra F L] (f : K →ₐ[F] L)
    {Φ : TModule F K θ d} {Ψ : TModule F K θ e} (e' : Equiv Φ Ψ) :
    Equiv (Φ.baseChange f) (Ψ.baseChange f) where
  toHom :=
    { mat := e'.toHom.mat.map (baseChangeAlgHom F K f)
      comm := by
        have h := congrArg (fun M ↦ M.map (baseChangeAlgHom F K f)) e'.toHom.comm
        simpa [TModule.baseChange,
          RingHom.mapMatrix_apply, map_mul] using h }
  invHom :=
    { mat := e'.invHom.mat.map (baseChangeAlgHom F K f)
      comm := by
        have h := congrArg (fun M ↦ M.map (baseChangeAlgHom F K f)) e'.invHom.comm
        simpa [TModule.baseChange,
          RingHom.mapMatrix_apply, map_mul] using h }
  left_inv := by
    have h := congrArg (fun M ↦ M.map (baseChangeAlgHom F K f)) e'.left_inv
    simpa [RingHom.mapMatrix_apply, map_mul, map_one] using h
  right_inv := by
    have h := congrArg (fun M ↦ M.map (baseChangeAlgHom F K f)) e'.right_inv
    simpa [RingHom.mapMatrix_apply, map_mul, map_one] using h

@[simp, grind =]
theorem Equiv.baseChange_toHom_mat {L : Type w} [CommRing L] [Algebra F L] (f : K →ₐ[F] L)
    {Φ : TModule F K θ d} {Ψ : TModule F K θ e} (e' : Equiv Φ Ψ) :
    (e'.baseChange f).toHom.mat = e'.toHom.mat.map (baseChangeAlgHom F K f) := by rfl

@[simp, grind =]
theorem Equiv.baseChange_invHom_mat {L : Type w} [CommRing L] [Algebra F L] (f : K →ₐ[F] L)
    {Φ : TModule F K θ d} {Ψ : TModule F K θ e} (e' : Equiv Φ Ψ) :
    (e'.baseChange f).invHom.mat = e'.invHom.mat.map (baseChangeAlgHom F K f) := by rfl

end TModule

end TModuleDefs

/-! ### 3. Drinfeld Modules, the Carlitz Module, Trivial $t$-Modules, and Triangular $t$-Modules -/

section SpecialTModules

variable (F : Type u) (K : Type v) [Field F] [Fintype F] [CommRing K] [Algebra F K]

/-- A Drinfeld $F[t]$-module over $K$ in skew-polynomial form: $\psi_t \in K\{\tau\}$ with
$\partial\psi_t = \theta$ and positive rank $r = \deg_\tau \psi_t \ge 1$. -/
structure DrinfeldModule (θ : K) where
  /-- The skew polynomial $\psi_t \in K\{\tau\}$. -/
  atT : FrobeniusSkewPoly F K
  /-- Non-nilpotence: constant term equals $\theta$. -/
  diffConst_eq : diffConstAlgHom F K atT = θ
  /-- Positive $\tau$-degree (rank $\ge 1$). -/
  pos_rank : 0 < atT.natDegree

namespace DrinfeldModule

variable {F K} {θ : K}

/-- The rank $\mathrm{rk}(\psi) = \deg_\tau(\psi_t)$ of a Drinfeld module. -/
def rank (ψ : DrinfeldModule F K θ) : ℕ := ψ.atT.natDegree

theorem rank_def (ψ : DrinfeldModule F K θ) : ψ.rank = ψ.atT.natDegree := by rfl

theorem rank_pos (ψ : DrinfeldModule F K θ) : 0 < ψ.rank := ψ.pos_rank

theorem atT_ne_zero (ψ : DrinfeldModule F K θ) : ψ.atT ≠ 0 := by
  intro h0
  have h := ψ.pos_rank
  simp [h0] at h

/-- A Drinfeld module is *monic* if $\psi_t$ has leading coefficient $1$. -/
def IsMonic (ψ : DrinfeldModule F K θ) : Prop := ψ.atT.Monic

theorem isMonic_iff (ψ : DrinfeldModule F K θ) : ψ.IsMonic ↔ ψ.atT.leadingCoeff = 1 :=
  Iff.rfl

/-- Leading coefficient of $\psi_t$. -/
def leadCoeff (ψ : DrinfeldModule F K θ) : K := ψ.atT.leadingCoeff

theorem leadCoeff_def (ψ : DrinfeldModule F K θ) : ψ.leadCoeff = ψ.atT.leadingCoeff := by rfl

/-- Embed a Drinfeld module as a $1$-dimensional $t$-module with no nilpotence. -/
def toTModule (ψ : DrinfeldModule F K θ) : TModule F K θ 1 :=
  TModule.mkOfNoNilpotence (Matrix.of fun _ _ ↦ ψ.atT) (by
    ext i j
    fin_cases i; fin_cases j
    simp [ψ.diffConst_eq])

@[simp, grind =]
theorem toTModule_atT (ψ : DrinfeldModule F K θ) :
    ψ.toTModule.atT = Matrix.of fun _ _ ↦ ψ.atT := by rfl

theorem toTModule_noNilpotence (ψ : DrinfeldModule F K θ) : ψ.toTModule.NoNilpotence :=
  TModule.noNilpotence_mkOfNoNilpotence _ _

/-- Base change of a Drinfeld module along an $F$-algebra homomorphism $f : K \to_F L$
(when $f$ is injective, e.g. a field extension, preserving the rank). -/
def baseChange {L : Type w} [Field L] [Algebra F L] (f : K →ₐ[F] L)
    (ψ : DrinfeldModule F K θ) (hpos : 0 < (baseChangeAlgHom F K f ψ.atT).natDegree) :
    DrinfeldModule F L (f θ) where
  atT := baseChangeAlgHom F K f ψ.atT
  diffConst_eq := by rw [diffConstAlgHom_baseChange, ψ.diffConst_eq]
  pos_rank := hpos

@[simp, grind =]
theorem baseChange_atT {L : Type w} [Field L] [Algebra F L] (f : K →ₐ[F] L)
    (ψ : DrinfeldModule F K θ) (hpos : 0 < (baseChangeAlgHom F K f ψ.atT).natDegree) :
    (ψ.baseChange f hpos).atT = baseChangeAlgHom F K f ψ.atT := by rfl

end DrinfeldModule

/-- The Carlitz module $C_t = \theta + \tau$ over $K$. -/
def carlitzTModule (θ : K) [Nontrivial K] : DrinfeldModule F K θ where
  atT := C θ + X
  diffConst_eq := by simp
  pos_rank := by
    have hdeg : (C θ + (X : FrobeniusSkewPoly F K)).natDegree = 1 := by
      refine le_antisymm ?_ ?_
      · exact (TauCeti.OreExtension.natDegree_add_le _ _).trans
          (max_le (by simp) (by simp))
      · refine TauCeti.OreExtension.le_natDegree_of_ne_zero ?_
        simp
    omega

@[simp, grind =]
theorem carlitzTModule_atT (θ : K) [Nontrivial K] :
    (carlitzTModule F K θ).atT = C θ + X := by rfl

theorem carlitzTModule_rank (θ : K) [Nontrivial K] :
    (carlitzTModule F K θ).rank = 1 := by
  refine le_antisymm ?_ (carlitzTModule F K θ).pos_rank
  rw [DrinfeldModule.rank_def, carlitzTModule_atT]
  exact (TauCeti.OreExtension.natDegree_add_le _ _).trans (max_le (by simp) (by simp))

/-- The trivial $s$-dimensional $t$-module $\mathbb{G}_{a,K}^s$ on which $t$ acts as
$\theta I_s$. -/
def trivialTModule (θ : K) (s : ℕ) : TModule F K θ s :=
  TModule.mkOfNoNilpotence
    ((C θ : FrobeniusSkewPoly F K) • (1 : Matrix (Fin s) (Fin s) (FrobeniusSkewPoly F K))) (by
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp)

@[simp, grind =]
theorem trivialTModule_atT (θ : K) (s : ℕ) :
    (trivialTModule F K θ s).atT =
      (C θ : FrobeniusSkewPoly F K) • (1 : Matrix (Fin s) (Fin s) (FrobeniusSkewPoly F K)) := by
  rfl

/-- The $2$-dimensional lower-triangular $t$-module $\Upsilon(\psi_1, \psi_2, \delta)$ determined by
two Drinfeld modules $\psi_1, \psi_2$ and a biderivation element $\delta \in K\{\tau\}$,
representing an extension $0 \to \psi_1 \to \Upsilon \to \psi_2 \to 0$. -/
def triangularTModule {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (δ : FrobeniusSkewPoly F K) : TModule F K θ 2 where
  atT := !![ψ₂.atT, 0; δ, ψ₁.atT]
  nilpotent_sub := by
    let N : Matrix (Fin 2) (Fin 2) K := !![0, 0; diffConstAlgHom F K δ, 0]
    have hsub :
        (!![ψ₂.atT, 0; δ, ψ₁.atT]).map (diffConstAlgHom F K) - θ • 1 = N := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [N, ψ₁.diffConst_eq, ψ₂.diffConst_eq]
    rw [hsub]
    refine ⟨2, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [N, sq, Matrix.mul_apply]

@[simp, grind =]
theorem triangularTModule_atT {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (δ : FrobeniusSkewPoly F K) :
    (triangularTModule F K ψ₁ ψ₂ δ).atT = !![ψ₂.atT, 0; δ, ψ₁.atT] := by rfl

theorem triangularTModule_noNilpotence_iff {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (δ : FrobeniusSkewPoly F K) :
    (triangularTModule F K ψ₁ ψ₂ δ).NoNilpotence ↔ diffConstAlgHom F K δ = 0 := by
  constructor
  · intro h
    have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) K ↦ M 1 0) h
    simpa [triangularTModule] using h10
  · intro hδ
    ext i j
    fin_cases i <;> fin_cases j <;> simp [triangularTModule, ψ₁.diffConst_eq, ψ₂.diffConst_eq, hδ]

/-- The canonical short exact sequence $0 \to \psi_1 \to \Upsilon(\psi_1, \psi_2, \delta) \to \psi_2
\to 0$ of $t$-modules. -/
theorem triangularTModule_isShortExact {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (δ : FrobeniusSkewPoly F K) :
    let Υ := triangularTModule F K ψ₁ ψ₂ δ
    let ι : TModule.Hom ψ₁.toTModule Υ :=
      { mat := !![0; 1]
        comm := by
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [Υ, DrinfeldModule.toTModule, TModule.mkOfNoNilpotence,
              Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two] }
    let π : TModule.Hom Υ ψ₂.toTModule :=
      { mat := !![1, 0]
        comm := by
          ext i j
          fin_cases i; fin_cases j <;>
            simp [Υ, DrinfeldModule.toTModule, TModule.mkOfNoNilpotence,
              Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two] }
    TModule.IsShortExact ι π := by
  intro Υ ι π
  refine TModule.isShortExact_of_split ι π !![0, 1] !![1; 0] ?_ ?_ ?_ ?_
  · ext i j
    fin_cases i; fin_cases j
    simp [ι, π, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i; fin_cases j
    simp [ι, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i; fin_cases j
    simp [π, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ι, π, Matrix.of_apply]

end SpecialTModules

end DrinfeldModular

end
