module

public import PaperLib.LinearAlgebra.LinearSet.Evasive
public import PaperLib.LinearAlgebra.LinearSet.Scattered
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import PaperLib.FieldTheory.Finite.SubfieldLattice
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.FieldTheory.Finite.Frobenius
import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# Maximum Scattered Linear Sets in Even-Degree Projective Planes

This module constructs maximum scattered $F$-linear sets of rank $3 t$ in the projective plane
$\mathbb{P}_E(E^3)$ for every finite field extension $E / F$ of even degree $m = 2 t$, via a
Frobenius-semilinear graph over the degree-$t$ intermediate field $K \le E$ controlled by the
Frobenius-norm matrix $N(M) = M M^{(1)} \cdots M^{(t - 1)} \in \mathrm{GL}_3(K)$. When $m \ge 4$,
restricting to an $(m + 2)$-dimensional $F$-subspace yields a $1$-scattered subspace of dimension
$m + 2$ in $E^3$.

## Main definitions

* `PaperLib.Projectivization.frobeniusNormMatrix`: the Frobenius-norm matrix
  $N(M) = M M^{(1)} \cdots M^{(t - 1)} \in M_3(K)$ defined via recursive Frobenius partial products.
* `PaperLib.Projectivization.evenDegreeScatteredSubmodule`: the $F$-submodule
  $U_{\xi, M} = \{v + \xi (M v^{(1)}) \mid v \in K^3\} \le E^3$ associated to an intermediate field
  $K \le E$, $\xi \in E$, and $M \in M_3(K)$.

## Main results

* `PaperLib.Projectivization.frobeniusNormMatrix_one` and
  `PaperLib.Projectivization.frobeniusNormMatrix_zero`: basic identities $N(I_3) = I_3$ and
  $N(0) = 0$.
* `PaperLib.Projectivization.mem_evenDegreeScatteredSubmodule_iff` and
  `PaperLib.Projectivization.finrank_evenDegreeScatteredSubmodule`: membership characterization
  and dimension formula $\dim_F U_{\xi, M} = 3 [K : F]$ for $\xi \notin K$.
* `PaperLib.Projectivization.isScatteredLinearSet_evenDegreeScatteredSubmodule`: scatteredness of
  $U_{\xi, M}$ when $[E : K] = 2$, $\xi \notin K$, $M \in \mathrm{GL}_3(K)$, and
  $c_0 I_3 + c_1 N(M) + c_2 N(M)^2 \in \mathrm{GL}_3(K)$ for all $c_0, c_1, c_2 \in F$ with
  $c_0 \ne 0$ and $c_2 \ne 0$.
* `PaperLib.Projectivization.exists_frobeniusNormMatrix_no_quadratic_factor`: existence of a matrix
  $M \in \mathrm{GL}_3(K)$ satisfying the quadratic non-degeneracy hypothesis for every finite
  field extension $K / F$.
* `PaperLib.Projectivization.exists_isScatteredLinearSet_three_mul_half_of_even`: existence of a
  scattered $F$-subspace $U \le E^3$ of dimension $3 (m / 2)$ for every finite extension $E / F$ of
  even degree $m$.
* `PaperLib.Projectivization.exists_isHScattered_one_finrank_add_two_of_even`: existence of a
  $1$-scattered $F$-subspace $U \le E^3$ of dimension $m + 2$ for every finite extension $E / F$ of
  even degree $m \ge 4$.

## References

* D. Bartoli, M. Giulietti, G. Marino, and O. Polverino, *Maximum scattered linear sets and
  complete caps in Galois spaces*, Combinatorica 38 (2018), no. 2, 255–278, Theorem 1.2 ($r = 3$).
* Yang Xu, Haibin Kan, Guangyue Han, *$r$-Minimal Codes with Respect to Rank Metric*,
  arXiv:2408.15592 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Projectivization

open Polynomial
open scoped LinearAlgebra.Projectivization

/-! ### 1. Frobenius Helpers and Core Definitions -/

private noncomputable def frobPowAlgHom (F K : Type*) [Field F] [Field K] [Algebra F K] [Finite K]
    (k : ℕ) : K →ₐ[F] K :=
  let _ : Finite F := Finite.of_injective _ (algebraMap F K).injective
  let _ : Fintype F := Fintype.ofFinite F
  (FiniteField.frobeniusAlgHom F K) ^ k

private lemma frobPowAlgHom_apply {F K : Type*} [Field F] [Field K] [Algebra F K] [Finite K]
    (k : ℕ) (x : K) :
    frobPowAlgHom F K k x = x ^ (Nat.card F ^ k) := by
  let _ : Finite F := Finite.of_injective _ (algebraMap F K).injective
  let _ : Fintype F := Fintype.ofFinite F
  simpa [frobPowAlgHom] using TauCeti.FiniteField.frobeniusAlgHom_pow_apply (K := F) (A := K) k x

private lemma pow_natCard_pow_finrank {F K : Type*} [Field F] [Field K] [Algebra F K] [Finite K]
    (x : K) :
    x ^ (Nat.card F ^ Module.finrank F K) = x := by
  let _ : Finite F := Finite.of_injective _ (algebraMap F K).injective
  let _ : Fintype K := Fintype.ofFinite K
  rw [← Module.natCard_eq_pow_finrank (K := F) (V := K), Nat.card_eq_fintype_card]
  exact FiniteField.pow_card x

private lemma pow_natCard_pow_add_finrank {F K : Type*} [Field F] [Field K] [Algebra F K]
    [Finite K] (k : ℕ) (x : K) :
    x ^ (Nat.card F ^ (Module.finrank F K + k)) = x ^ (Nat.card F ^ k) := by
  rw [pow_add, pow_mul, pow_natCard_pow_finrank]

private lemma pow_natCard_pow_mul_add {F K : Type*} [Field F] [Field K] [Algebra F K] [Finite K]
    (d r : ℕ) (x : K) :
    x ^ (Nat.card F ^ (Module.finrank F K * d + r)) = x ^ (Nat.card F ^ r) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show Module.finrank F K * (d + 1) + r =
      Module.finrank F K + (Module.finrank F K * d + r) by ring,
      pow_natCard_pow_add_finrank, ih]

private lemma pow_natCard_pow_mod {F K : Type*} [Field F] [Field K] [Algebra F K] [Finite K]
    (a : ℕ) (x : K) :
    x ^ (Nat.card F ^ a) = x ^ (Nat.card F ^ (a % Module.finrank F K)) := by
  conv_lhs => rw [← Nat.div_add_mod a (Module.finrank F K)]
  exact pow_natCard_pow_mul_add (a / Module.finrank F K) (a % Module.finrank F K) x

private lemma add_pow_natCard_pow {F K : Type*} [Field F] [Field K] [Algebra F K] [Finite K]
    (k : ℕ) (x y : K) :
    (x + y) ^ (Nat.card F ^ k) = x ^ (Nat.card F ^ k) + y ^ (Nat.card F ^ k) := by
  simpa only [frobPowAlgHom_apply] using map_add (frobPowAlgHom F K k) x y

private lemma algebraMap_pow_natCard_pow {F K : Type*} [Field F] [Field K] [Algebra F K]
    [Finite K] (k : ℕ) (c : F) :
    (algebraMap F K c) ^ (Nat.card F ^ k) = algebraMap F K c := by
  simpa only [frobPowAlgHom_apply] using AlgHom.commutes (frobPowAlgHom F K k) c

private noncomputable def frobMatPow (F K : Type*) [Field K]
    (k : ℕ) (M : Matrix (Fin 3) (Fin 3) K) : Matrix (Fin 3) (Fin 3) K :=
  M.map fun x ↦ x ^ (Nat.card F ^ k)

private lemma frobMatPow_mul {F K : Type*} [Field F] [Field K] [Algebra F K] [Finite K]
    (k : ℕ) (A B : Matrix (Fin 3) (Fin 3) K) :
    frobMatPow F K k (A * B) = frobMatPow F K k A * frobMatPow F K k B := by
  have heq : ∀ X : Matrix (Fin 3) (Fin 3) K, frobMatPow F K k X = X.map (frobPowAlgHom F K k) :=
    fun X ↦ by ext i j; simp [frobMatPow, frobPowAlgHom_apply]
  rw [heq, heq, heq]
  exact ((frobPowAlgHom F K k).toRingHom.mapMatrix).map_mul A B

private lemma frobMatPow_frobMatPow {F K : Type*} [Field K]
    (j k : ℕ) (M : Matrix (Fin 3) (Fin 3) K) :
    frobMatPow F K j (frobMatPow F K k M) = frobMatPow F K (k + j) M := by
  ext i l
  simp [frobMatPow, ← pow_mul, ← pow_add]

private lemma frobMatPow_add_finrank {F K : Type*} [Field F] [Field K] [Algebra F K] [Finite K]
    (k : ℕ) (M : Matrix (Fin 3) (Fin 3) K) :
    frobMatPow F K (Module.finrank F K + k) M = frobMatPow F K k M := by
  ext i j
  exact pow_natCard_pow_add_finrank k (M i j)

private lemma frobMatPow_mulVec {F K : Type*} [Field F] [Field K] [Algebra F K] [Finite K]
    (k : ℕ) (A : Matrix (Fin 3) (Fin 3) K) (v : Fin 3 → K) :
    (frobMatPow F K k A).mulVec (fun j ↦ (v j) ^ (Nat.card F ^ k)) =
      fun i ↦ ((A.mulVec v) i) ^ (Nat.card F ^ k) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, frobMatPow, Matrix.map_apply]
  have h := map_sum (frobPowAlgHom F K k) (fun j : Fin 3 ↦ A i j * v j) Finset.univ
  simp only [frobPowAlgHom_apply, mul_pow] at h
  exact h.symm

private noncomputable def frobeniusPartialProd (F K : Type*) [Field F] [Field K] [Algebra F K]
    [Finite K] (M : Matrix (Fin 3) (Fin 3) K) : ℕ → Matrix (Fin 3) (Fin 3) K
  | 0 => 1
  | k + 1 => frobeniusPartialProd F K M k * frobMatPow F K k M

/-- The Frobenius-norm matrix $N(M) = M M^{(1)} \cdots M^{(t - 1)} \in M_3(K)$ of a $3 \times 3$
matrix $M$ over a finite field extension $K / F$ of degree $t = [K : F]$, defined by evaluating
the recursive Frobenius partial products $P_0(M) = I_3$, $P_{k + 1}(M) = P_k(M) M^{(k)}$ at
$k = [K : F]$. -/
noncomputable def frobeniusNormMatrix (F K : Type*) [Field F] [Field K] [Algebra F K] [Finite K]
    (M : Matrix (Fin 3) (Fin 3) K) : Matrix (Fin 3) (Fin 3) K :=
  frobeniusPartialProd F K M (Module.finrank F K)

/-- The Frobenius-norm matrix of the $3 \times 3$ identity matrix is the identity matrix. -/
@[simp]
theorem frobeniusNormMatrix_one (F K : Type*) [Field F] [Field K] [Algebra F K] [Finite K] :
    frobeniusNormMatrix F K 1 = 1 := by
  have h1 : ∀ k, frobMatPow F K k (1 : Matrix (Fin 3) (Fin 3) K) = 1 := fun k ↦ by
    have : Finite F := Finite.of_injective _ (algebraMap F K).injective
    have hq0 : Nat.card F ^ k ≠ 0 := pow_ne_zero k (by have := Finite.one_lt_card (α := F); omega)
    ext i j; by_cases hij : i = j <;> simp [frobMatPow, Matrix.one_apply, hij, zero_pow hq0]
  have hp : ∀ k, frobeniusPartialProd F K 1 k = 1 := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [frobeniusPartialProd, ih, h1, mul_one]
  exact hp (Module.finrank F K)

/-- The Frobenius-norm matrix of the $3 \times 3$ zero matrix is the zero matrix. -/
@[simp]
theorem frobeniusNormMatrix_zero (F K : Type*) [Field F] [Field K] [Algebra F K] [Finite K] :
    frobeniusNormMatrix F K 0 = 0 := by
  have : Finite F := Finite.of_injective _ (algebraMap F K).injective
  have ht : 0 < Module.finrank F K := Module.finrank_pos
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
  have hq0 : Nat.card F ^ k ≠ 0 := pow_ne_zero k (by have := Finite.one_lt_card (α := F); omega)
  have h0 : frobMatPow F K k (0 : Matrix (Fin 3) (Fin 3) K) = 0 := by
    ext i j; simp [frobMatPow, zero_pow hq0]
  rw [frobeniusNormMatrix, hk, frobeniusPartialProd, h0, mul_zero]

private lemma frobeniusPartialProd_add_finrank {F K : Type*} [Field F] [Field K] [Algebra F K]
    [Finite K] (M : Matrix (Fin 3) (Fin 3) K) (k : ℕ) :
    frobeniusPartialProd F K M (Module.finrank F K + k) =
      frobeniusNormMatrix F K M * frobeniusPartialProd F K M k := by
  induction k with
  | zero => simp [frobeniusPartialProd, frobeniusNormMatrix]
  | succ k ih =>
    rw [Nat.add_succ, frobeniusPartialProd, frobeniusPartialProd, ih, frobMatPow_add_finrank,
      Matrix.mul_assoc]

private noncomputable def evenDegreeScatteredMap {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Finite E] (K : IntermediateField F E) (ξ : E) (M : Matrix (Fin 3) (Fin 3) K) :
    (Fin 3 → K) →ₗ[F] (Fin 3 → E) where
  toFun v i := (v i : E) + ξ * ((M.mulVec fun j ↦ (v j) ^ Nat.card F) i : E)
  map_add' v w := by
    funext i
    have hpow : (fun j : Fin 3 ↦ (v j + w j) ^ Nat.card F) =
        (fun j ↦ (v j) ^ Nat.card F) + (fun j ↦ (w j) ^ Nat.card F) := by
      funext j
      simpa using add_pow_natCard_pow (F := F) (K := K) 1 (v j) (w j)
    simp only [Pi.add_apply, IntermediateField.coe_add, hpow, Matrix.mulVec_add, mul_add]
    ring
  map_smul' c v := by
    funext i
    have hpow : (fun j : Fin 3 ↦ (c • v j) ^ Nat.card F) =
        algebraMap F K c • fun j ↦ (v j) ^ Nat.card F := by
      funext j
      simp only [Pi.smul_apply, Algebra.smul_def, mul_pow]
      rw [show (algebraMap F K c) ^ Nat.card F = algebraMap F K c by
        simpa using algebraMap_pow_natCard_pow (F := F) (K := K) 1 c]
      rfl
    simp only [Pi.smul_apply, RingHom.id_apply, hpow, Matrix.mulVec_smul, smul_eq_mul]
    rw [Algebra.smul_def, Algebra.smul_def, IntermediateField.coe_mul, IntermediateField.coe_mul]
    change (algebraMap F E c * (v i : E)) +
        ξ * (algebraMap F E c * ((M.mulVec fun j ↦ (v j) ^ Nat.card F) i : E)) =
      algebraMap F E c * ((v i : E) + ξ * ((M.mulVec fun j ↦ (v j) ^ Nat.card F) i : E))
    ring

/-- The $F$-submodule $U_{\xi, M} \le E^3$ defined as the image of the $F$-linear semilinear-graph
map $v \mapsto v + \xi (M v^{(1)})$ from $K^3$ to $E^3$, where $K \le E$ is an intermediate field,
$\xi \in E$, and $M \in M_3(K)$. -/
noncomputable def evenDegreeScatteredSubmodule {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Finite E] (K : IntermediateField F E) (ξ : E) (M : Matrix (Fin 3) (Fin 3) K) :
    Submodule F (Fin 3 → E) :=
  LinearMap.range (evenDegreeScatteredMap K ξ M)

/-- A vector $u \in E^3$ lies in $U_{\xi, M}$ if and only if it has the form
$u_i = v_i + \xi (M v^{(1)})_i$ for some $v \in K^3$. -/
theorem mem_evenDegreeScatteredSubmodule_iff {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Finite E] (K : IntermediateField F E) (ξ : E) (M : Matrix (Fin 3) (Fin 3) K)
    {u : Fin 3 → E} :
    u ∈ evenDegreeScatteredSubmodule K ξ M ↔
      ∃ v : Fin 3 → K, ∀ i, u i = (v i : E) + ξ * ((M.mulVec fun j ↦ (v j) ^ Nat.card F) i : E) :=
  ⟨fun ⟨v, hv⟩ ↦ ⟨v, fun i ↦ (congrFun hv i).symm⟩, fun ⟨v, hv⟩ ↦ ⟨v, funext fun i ↦ (hv i).symm⟩⟩

/-! ### 2. Determinant Polynomial of the Cyclic-Banded Frobenius Matrix -/

private def cyclicPerm (t : ℕ) [NeZero t] : Equiv.Perm (Fin t) :=
  Equiv.addRight (1 : Fin t)

private def cyclicShiftMat (R : Type*) [Semiring R] (t : ℕ) [NeZero t] :
    Matrix (Fin t) (Fin t) R :=
  (1 : Matrix (Fin t) (Fin t) R).submatrix (cyclicPerm t) id

private lemma cyclicShiftMat_apply {R : Type*} [Semiring R] (t : ℕ) [NeZero t] (i j : Fin t) :
    cyclicShiftMat R t i j = if i + 1 = j then 1 else 0 := by
  simp [cyclicShiftMat, cyclicPerm, Matrix.one_apply]

private lemma det_cyclicShiftMat_sq {R : Type*} [CommRing R] (t : ℕ) [NeZero t] :
    (cyclicShiftMat R t).det ^ 2 = 1 := by
  rw [cyclicShiftMat, Matrix.det_permute, Matrix.det_one, mul_one]
  norm_cast
  rcases Int.units_eq_one_or (Equiv.Perm.sign (cyclicPerm t)) with h | h <;> simp [h]

private lemma isUnit_det_cyclicShiftMat {R : Type*} [CommRing R] (t : ℕ) [NeZero t] :
    IsUnit (cyclicShiftMat R t).det :=
  isUnit_iff_exists_inv.mpr ⟨(cyclicShiftMat R t).det, by
    rw [← sq]; exact det_cyclicShiftMat_sq (R := R) t⟩

private noncomputable def shiftMatX (R : Type*) [Semiring R] (t : ℕ) [NeZero t] :
    Matrix (Fin t) (Fin t) R[X] :=
  fun i j ↦ if i + 1 = j then (if i.val + 1 < t then 1 else X) else 0

private noncomputable def frobDiagMat (F K : Type*) [Field F] [Field K] [Algebra F K]
    (a : K) : Matrix (Fin (Module.finrank F K)) (Fin (Module.finrank F K)) K :=
  Matrix.diagonal fun i ↦ a ^ (Nat.card F ^ i.val)

private noncomputable def frobDiagPoly (F K : Type*) [Field F] [Field K] [Algebra F K]
    (a : K) : Matrix (Fin (Module.finrank F K)) (Fin (Module.finrank F K)) K[X] :=
  Matrix.diagonal fun i ↦ C (a ^ (Nat.card F ^ i.val))

private noncomputable def bandedPolyMat (F K : Type*) [Field F] [Field K] [Algebra F K]
    [NeZero (Module.finrank F K)] (a₀ a₁ a₂ : K) :
    Matrix (Fin (Module.finrank F K)) (Fin (Module.finrank F K)) K[X] :=
  frobDiagPoly F K a₀ +
    frobDiagPoly F K a₁ * shiftMatX K (Module.finrank F K) +
    frobDiagPoly F K a₂ * shiftMatX K (Module.finrank F K) ^ 2

private lemma val_add_one_eq {t : ℕ} [NeZero t] (i : Fin t) :
    (i + 1 : Fin t).val = if i.val + 1 < t then i.val + 1 else 0 := by
  have hi : i.val < t := i.isLt
  have hval : (i + 1 : Fin t).val = (i.val + 1) % t := by simp [Fin.val_add]
  rw [hval]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [show i.val + 1 = t by omega, Nat.mod_self]

private lemma shiftMatX_map_expand_mul_diag {K : Type*} [CommRing K] (t : ℕ) [NeZero t] :
    let φ : K[X] →+* K[X] := Polynomial.eval₂RingHom C (X ^ t)
    let W : Matrix (Fin t) (Fin t) K[X] := Matrix.diagonal fun i ↦ X ^ i.val
    (shiftMatX K t).map φ * W = W * ((X : K[X]) • cyclicShiftMat K[X] t) := by
  intro φ W
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.mul_apply, Matrix.map_apply, shiftMatX, W, Matrix.diagonal_apply,
    Matrix.smul_apply, cyclicShiftMat_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j, Finset.sum_eq_single i]
  · simp only [↓reduceIte]
    split_ifs with h1 h2
    · rw [map_one, one_mul, mul_one]
      have hj : j.val = i.val + 1 := by
        rw [← h1, val_add_one_eq, ite_eq_left_iff.mpr fun h ↦ (h h2).elim]
      rw [hj, pow_succ]
    · have hφX : φ X = X ^ t := Polynomial.eval₂_X _ _
      rw [hφX, mul_one]
      have hj : j.val = 0 := by rw [← h1, val_add_one_eq, ite_eq_right_iff.mpr fun h ↦ (h2 h).elim]
      rw [hj, pow_zero, mul_one, ← pow_succ, show i.val + 1 = t by omega]
    · simp
  · intro k _ hki; simp [Ne.symm hki]
  · intro hi; exact (hi (Finset.mem_univ i)).elim
  · intro k _ hkj; simp [hkj]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

private lemma coeff_prod_of_coeff_eq_zero_gt_two {ι K : Type*} [CommRing K] (s : Finset ι)
    (p : ι → K[X]) (hp : ∀ i ∈ s, ∀ d, 2 < d → (p i).coeff d = 0) :
    (∀ d, 2 * s.card < d → (∏ i ∈ s, p i).coeff d = 0) ∧
      (∏ i ∈ s, p i).coeff (2 * s.card) = ∏ i ∈ s, (p i).coeff 2 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun d hd ↦ ?_, by simp⟩
    simp only [Finset.card_empty, mul_zero] at hd
    rw [Finset.prod_empty, Polynomial.coeff_one, ite_eq_right_iff.mpr (by omega)]
  | insert a s ha ih =>
    obtain ⟨ih1, ih2⟩ := ih fun i hi ↦ hp i (Finset.mem_insert_of_mem hi)
    have hpa : ∀ d, 2 < d → (p a).coeff d = 0 := hp a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    constructor
    · intro d hd
      rw [Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hsum : x.1 + x.2 = d := Finset.mem_antidiagonal.mp hx
      by_cases h1 : 2 < x.1
      · rw [hpa x.1 h1, zero_mul]
      · rw [ih1 x.2 (by omega), mul_zero]
    · rw [Polynomial.coeff_mul, Finset.sum_eq_single (2, 2 * s.card)]
      · rw [ih2]
      · intro x hx hne
        have hsum : x.1 + x.2 = 2 * (s.card + 1) := Finset.mem_antidiagonal.mp hx
        by_cases h1 : 2 < x.1
        · rw [hpa x.1 h1, zero_mul]
        · by_cases h2 : 2 * s.card < x.2
          · rw [ih1 x.2 h2, mul_zero]
          · exact (hne (by ext <;> dsimp <;> omega)).elim
      · intro hnot
        exact (hnot (Finset.mem_antidiagonal.mpr (by ring))).elim

private lemma coeff_comp_X_pow_mul {K : Type*} [CommRing K] {t : ℕ} (ht : 0 < t)
    (f : K[X]) (k : ℕ) :
    (f.comp (X ^ t)).coeff (k * t) = f.coeff k := by
  simpa [Polynomial.expand_eq_comp_X_pow, mul_comm] using
    Polynomial.coeff_expand_mul (R := K) ht f k

private lemma frobDiagPoly_eq_map_C {F K : Type*} [Field F] [Field K] [Algebra F K]
    (a : K) :
    frobDiagPoly F K a = (frobDiagMat F K a).map C := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [frobDiagPoly, frobDiagMat, Matrix.map_apply, Matrix.diagonal_apply]
  split_ifs <;> simp

private lemma cyclicShiftMat_poly_eq_map_C {K : Type*} [CommRing K] (t : ℕ) [NeZero t] :
    cyclicShiftMat K[X] t = (cyclicShiftMat K t).map C := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [cyclicShiftMat_apply, Matrix.map_apply]
  split_ifs <;> simp

private lemma frobDiagPoly_map_frob_mul_cyclic {F K : Type*} [Field F] [Field K] [Algebra F K]
    [Finite K] [NeZero (Module.finrank F K)] (a : K) :
    let Φq : K[X] →+* K[X] := Polynomial.mapRingHom (frobPowAlgHom F K 1).toRingHom
    (frobDiagPoly F K a).map Φq * cyclicShiftMat K[X] (Module.finrank F K) =
      cyclicShiftMat K[X] (Module.finrank F K) * frobDiagPoly F K a := by
  intro Φq
  set t := Module.finrank F K
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.mul_apply, Matrix.map_apply, frobDiagPoly, Matrix.diagonal_apply,
    cyclicShiftMat_apply]
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
  · simp only [↓reduceIte]
    split_ifs with h1
    · simp only [mul_one, one_mul, Φq, Polynomial.coe_mapRingHom, Polynomial.map_C]
      congr 1
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, frobPowAlgHom_apply, pow_one,
        ← pow_mul, ← pow_succ]
      by_cases hi : i.val + 1 < t
      · rw [show j.val = i.val + 1 by
          rw [← h1, val_add_one_eq, ite_eq_left_iff.mpr fun h ↦ (h hi).elim]]
      · have hj : j.val = 0 := by
          rw [← h1, val_add_one_eq, ite_eq_right_iff.mpr fun h ↦ (hi h).elim]
        rw [hj, show i.val + 1 = t by omega, pow_zero, pow_one]
        exact pow_natCard_pow_finrank a
    · simp
  · intro k _ hkj; simp [hkj]
  · intro hj; exact (hj (Finset.mem_univ j)).elim
  · intro k _ hki; simp [Ne.symm hki]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

private lemma matrix_map_add {R S n : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (A B : Matrix n n R) :
    (A + B).map f = A.map f + B.map f := by
  refine Matrix.ext fun i j ↦ ?_
  simp [map_add]

private lemma matrix_map_mul {R S n : Type*} [Semiring R] [Semiring S] [Fintype n]
    (f : R →+* S) (A B : Matrix n n R) :
    (A * B).map f = A.map f * B.map f := by
  refine Matrix.ext fun i j ↦ ?_
  simp [Matrix.mul_apply, map_sum, map_mul]

private lemma det_matrix_map {R S n : Type*} [CommRing R] [CommRing S] [Fintype n] [DecidableEq n]
    (f : R →+* S) (A : Matrix n n R) :
    (A.map f).det = f A.det :=
  (RingHom.map_det f A).symm

private lemma det_bandedPolyMat_quadratic {F K : Type*} [Field F] [Field K] [Algebra F K]
    [Finite K] [NeZero (Module.finrank F K)] {a₀ a₁ a₂ : K} (ha₀ : a₀ ≠ 0) (ha₂ : a₂ ≠ 0) :
    ∃ c₀ c₁ c₂ : F, c₀ ≠ 0 ∧ c₂ ≠ 0 ∧
      (bandedPolyMat F K a₀ a₁ a₂).det =
        C (algebraMap F K c₀) + C (algebraMap F K c₁) * X + C (algebraMap F K c₂) * X ^ 2 := by
  let _ : Finite F := Finite.of_injective _ (algebraMap F K).injective
  set t := Module.finrank F K
  have ht : 0 < t := NeZero.pos t
  set B := bandedPolyMat F K a₀ a₁ a₂
  set f : K[X] := B.det
  let φ : K[X] →+* K[X] := Polynomial.eval₂RingHom C (X ^ t)
  let W : Matrix (Fin t) (Fin t) K[X] := Matrix.diagonal fun i ↦ X ^ i.val
  let Cmat : Matrix (Fin t) (Fin t) K[X] := cyclicShiftMat K[X] t
  let D₀ := frobDiagPoly F K a₀
  let D₁ := frobDiagPoly F K a₁
  let D₂ := frobDiagPoly F K a₂
  let A : Matrix (Fin t) (Fin t) K[X] :=
    D₀ + D₁ * ((X : K[X]) • Cmat) + D₂ * ((X : K[X]) ^ 2 • Cmat ^ 2)
  have hS : (shiftMatX K t).map φ * W = W * ((X : K[X]) • Cmat) :=
    shiftMatX_map_expand_mul_diag t
  have hS2 : ((shiftMatX K t) ^ 2).map φ * W = W * ((X : K[X]) ^ 2 • Cmat ^ 2) := by
    have hmap : ((shiftMatX K t) ^ 2).map φ = (shiftMatX K t).map φ * (shiftMatX K t).map φ := by
      rw [sq]; exact matrix_map_mul φ _ _
    rw [hmap, Matrix.mul_assoc, hS, ← Matrix.mul_assoc, hS, Matrix.mul_assoc]
    congr 1; simp [sq, smul_smul]
  have hDmap : ∀ a : K, (frobDiagPoly F K a).map φ = frobDiagPoly F K a := fun a ↦ by
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.map_apply, frobDiagPoly, Matrix.diagonal_apply]
    split_ifs
    · exact Polynomial.eval₂_C _ _
    · exact map_zero φ
  have hDcomm : ∀ a : K, frobDiagPoly F K a * W = W * frobDiagPoly F K a := fun a ↦ by
    rw [frobDiagPoly, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; funext i; exact mul_comm _ _
  have hBW : B.map φ * W = W * A := by
    have hBmap : B.map φ =
        D₀ + D₁ * (shiftMatX K t).map φ + D₂ * ((shiftMatX K t) ^ 2).map φ := by
      change (D₀ + D₁ * shiftMatX K t + D₂ * shiftMatX K t ^ 2).map φ = _
      rw [matrix_map_add, matrix_map_add, matrix_map_mul, matrix_map_mul, hDmap, hDmap, hDmap]
    rw [hBmap, Matrix.add_mul, Matrix.add_mul, hDcomm, Matrix.mul_assoc, hS, ← Matrix.mul_assoc,
      hDcomm, Matrix.mul_assoc, Matrix.mul_assoc, hS2, ← Matrix.mul_assoc D₂, hDcomm,
      Matrix.mul_assoc, Matrix.mul_add, Matrix.mul_add]
  have hWdet : W.det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero i.val Polynomial.X_ne_zero
  have hf_comp : f.comp (X ^ t) = A.det := by
    have hdet := congrArg Matrix.det hBW
    rw [Matrix.det_mul, Matrix.det_mul, mul_comm W.det A.det, det_matrix_map] at hdet
    exact mul_right_cancel₀ hWdet hdet
  have hf0 : f.coeff 0 ≠ 0 := by
    have hev0 : (f.comp (X ^ t)).eval 0 = f.coeff 0 := by
      rw [Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X, zero_pow (Nat.ne_of_gt ht),
        Polynomial.coeff_zero_eq_eval_zero]
    rw [← hev0, hf_comp]
    let ev0 : K[X] →+* K := Polynomial.evalRingHom 0
    change ev0 A.det ≠ 0
    rw [← det_matrix_map ev0 A]
    have hA0 : A.map ev0 = frobDiagMat F K a₀ := by
      refine Matrix.ext fun i j ↦ ?_
      simp only [Matrix.map_apply, A, D₀, D₁, D₂, frobDiagPoly, frobDiagMat, ev0,
        Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul,
        map_pow, Polynomial.coe_evalRingHom]
      split_ifs <;> simp
    rw [hA0, frobDiagMat, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ ha₀
  let C₀K : Matrix (Fin t) (Fin t) K := cyclicShiftMat K t
  have hAentry : ∀ i j : Fin t,
      A i j = C (frobDiagMat F K a₀ i j) +
        C ((frobDiagMat F K a₁ * C₀K) i j) * X +
        C ((frobDiagMat F K a₂ * C₀K ^ 2) i j) * X ^ 2 := by
    have h1 : D₁ * ((X : K[X]) • Cmat) = (X : K[X]) • ((frobDiagMat F K a₁ * C₀K).map C) := by
      dsimp only [D₁, Cmat]
      rw [Matrix.mul_smul, frobDiagPoly_eq_map_C, cyclicShiftMat_poly_eq_map_C,
        ← matrix_map_mul (Polynomial.C : K →+* K[X])]
    have h2 : D₂ * ((X : K[X]) ^ 2 • Cmat ^ 2) =
        (X : K[X]) ^ 2 • ((frobDiagMat F K a₂ * C₀K ^ 2).map C) := by
      dsimp only [D₂, Cmat, C₀K]
      rw [Matrix.mul_smul, frobDiagPoly_eq_map_C, cyclicShiftMat_poly_eq_map_C, sq, sq, sq,
        ← matrix_map_mul (Polynomial.C : K →+* K[X]),
        ← matrix_map_mul (Polynomial.C : K →+* K[X])]
    intro i j
    have hA' : A = (frobDiagMat F K a₀).map C +
        (X : K[X]) • ((frobDiagMat F K a₁ * C₀K).map C) +
        (X : K[X]) ^ 2 • ((frobDiagMat F K a₂ * C₀K ^ 2).map C) := by
      dsimp only [A, D₀]
      rw [frobDiagPoly_eq_map_C, h1, h2]
    rw [hA']
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    ring
  have hAdeg : ∀ i j : Fin t, ∀ d, 2 < d → (A i j).coeff d = 0 := by
    intro i j d hd
    rw [hAentry i j]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C_mul_X_pow]
    split_ifs <;> first | omega | ring
  have hAcoeff2 : ∀ i j : Fin t, (A i j).coeff 2 = (frobDiagMat F K a₂ * C₀K ^ 2) i j := by
    intro i j; rw [hAentry i j]; simp
  have hf_gt : ∀ k, 2 < k → f.coeff k = 0 := by
    intro k hk
    rw [← coeff_comp_X_pow_mul ht f k, hf_comp, Matrix.det_apply]
    have hsum := map_sum (Polynomial.lcoeff K (k * t))
      (fun σ : Equiv.Perm (Fin t) ↦ Equiv.Perm.sign σ • ∏ i : Fin t, A (σ i) i) Finset.univ
    change (Polynomial.lcoeff K (k * t)) _ = 0
    rw [hsum]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    change (Equiv.Perm.sign σ • ∏ i : Fin t, A (σ i) i).coeff (k * t) = 0
    have hprod := (coeff_prod_of_coeff_eq_zero_gt_two Finset.univ
      (fun i : Fin t ↦ A (σ i) i) (fun i _ ↦ hAdeg (σ i) i)).1 (k * t)
      (by simpa using Nat.mul_lt_mul_of_pos_right hk ht)
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs, hprod]
  have hf2 : f.coeff 2 ≠ 0 := by
    rw [← coeff_comp_X_pow_mul ht f 2, hf_comp, Matrix.det_apply]
    have hsum := map_sum (Polynomial.lcoeff K (2 * t))
      (fun σ : Equiv.Perm (Fin t) ↦ Equiv.Perm.sign σ • ∏ i : Fin t, A (σ i) i) Finset.univ
    have heq : (∑ σ : Equiv.Perm (Fin t),
        Equiv.Perm.sign σ • ∏ i : Fin t, A (σ i) i).coeff (2 * t) =
        (frobDiagMat F K a₂ * C₀K ^ 2).det := by
      change (Polynomial.lcoeff K (2 * t)) _ = _
      rw [hsum, Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      change (Equiv.Perm.sign σ • ∏ i : Fin t, A (σ i) i).coeff (2 * t) = _
      have hprod : (∏ i : Fin t, A (σ i) i).coeff (2 * t) =
          ∏ i : Fin t, (frobDiagMat F K a₂ * C₀K ^ 2) (σ i) i := by
        simpa [hAcoeff2] using (coeff_prod_of_coeff_eq_zero_gt_two Finset.univ
          (fun i : Fin t ↦ A (σ i) i) (fun i _ ↦ hAdeg (σ i) i)).2
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> (simp [hs, hprod]; rfl)
    rw [heq, Matrix.det_mul, Matrix.det_pow, det_cyclicShiftMat_sq (R := K) t, mul_one,
      frobDiagMat, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ ha₂
  let φq : K →+* K := (frobPowAlgHom F K 1).toRingHom
  let Φq : K[X] →+* K[X] := Polynomial.mapRingHom φq
  have hCmat_map : Cmat.map Φq = Cmat := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.map_apply, Cmat, cyclicShiftMat_apply]
    split_ifs <;> simp
  have hA_conj : A.map Φq * Cmat = Cmat * A := by
    have hX1 : ((X : K[X]) • Cmat).map Φq = (X : K[X]) • Cmat := by
      refine Matrix.ext fun i j ↦ ?_
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Cmat, cyclicShiftMat_apply,
        Φq, Polynomial.coe_mapRingHom]
      split_ifs <;> simp
    have hX2 : ((X : K[X]) ^ 2 • Cmat ^ 2).map Φq = (X : K[X]) ^ 2 • Cmat ^ 2 := by
      have hC2 : (Cmat ^ 2).map Φq = Cmat ^ 2 := by
        rw [sq, matrix_map_mul, hCmat_map]
      refine Matrix.ext fun i j ↦ ?_
      have hij : ((Cmat ^ 2) i j).map φq = (Cmat ^ 2) i j := congrFun (congrFun hC2 i) j
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Φq, Polynomial.coe_mapRingHom]
      rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, hij]
    have hAmap : A.map Φq =
        D₀.map Φq + (D₁.map Φq) * ((X : K[X]) • Cmat) +
          (D₂.map Φq) * ((X : K[X]) ^ 2 • Cmat ^ 2) := by
      change (D₀ + D₁ * ((X : K[X]) • Cmat) + D₂ * ((X : K[X]) ^ 2 • Cmat ^ 2)).map Φq = _
      rw [matrix_map_add, matrix_map_add, matrix_map_mul, matrix_map_mul, hX1, hX2]
    rw [hAmap, Matrix.add_mul, Matrix.add_mul, frobDiagPoly_map_frob_mul_cyclic, Matrix.mul_add,
      Matrix.mul_add]
    congr 1
    · congr 1
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul]
      congr 1
      rw [frobDiagPoly_map_frob_mul_cyclic, Matrix.mul_assoc]
    · rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul]
      congr 1
      rw [Matrix.mul_assoc (D₂.map Φq), ← pow_succ, pow_succ',
        ← Matrix.mul_assoc (D₂.map Φq), frobDiagPoly_map_frob_mul_cyclic, Matrix.mul_assoc]
  have hΦAdet : Φq A.det = A.det := by
    have hdet := congrArg Matrix.det hA_conj
    rw [Matrix.det_mul, Matrix.det_mul, det_matrix_map, mul_comm Cmat.det A.det] at hdet
    exact (isUnit_det_cyclicShiftMat (R := K[X]) t).mul_right_cancel hdet
  have hmemF : ∀ k : ℕ, ∃ c : F, algebraMap F K c = f.coeff k := by
    intro k
    have hcoeff : (Φq (f.comp (X ^ t))).coeff (k * t) = (f.comp (X ^ t)).coeff (k * t) := by
      rw [hf_comp, hΦAdet]
    rw [show (Φq (f.comp (X ^ t))).coeff (k * t) = φq ((f.comp (X ^ t)).coeff (k * t)) from
      Polynomial.coeff_map φq (k * t), coeff_comp_X_pow_mul ht f k] at hcoeff
    have hpow : (f.coeff k) ^ Nat.card F = f.coeff k := by
      simpa [φq, frobPowAlgHom_apply] using hcoeff
    exact (TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap (f.coeff k)).mp hpow
  obtain ⟨c₀, hc₀eq⟩ := hmemF 0
  obtain ⟨c₁, hc₁eq⟩ := hmemF 1
  obtain ⟨c₂, hc₂eq⟩ := hmemF 2
  refine ⟨c₀, c₁, c₂, fun h0 ↦ hf0 (by rw [← hc₀eq, h0, map_zero]),
    fun h2 ↦ hf2 (by rw [← hc₂eq, h2, map_zero]), ?_⟩
  ext n
  simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
    Polynomial.coeff_C_mul_X_pow]
  match n with
  | 0 => simp [hc₀eq]
  | 1 => simp [hc₁eq]
  | 2 => simp [hc₂eq]
  | n + 3 => rw [hf_gt (n + 3) (by omega)]; simp

/-! ### 3. Polynomial-Matrix Action and Scatteredness of $U_{\xi, M}$ -/

private noncomputable def polyMatAct {K : Type*} [CommRing K] {t : ℕ}
    (N : Matrix (Fin 3) (Fin 3) K) (Q : Matrix (Fin t) (Fin t) K[X])
    (Y : Fin t → (Fin 3 → K)) : Fin t → (Fin 3 → K) :=
  fun i ↦ ∑ j : Fin t, (Polynomial.aeval N (Q i j)).mulVec (Y j)

private lemma polyMatAct_zero {K : Type*} [CommRing K] {t : ℕ} (N : Matrix (Fin 3) (Fin 3) K)
    (Q : Matrix (Fin t) (Fin t) K[X]) : polyMatAct N Q 0 = 0 := by
  funext i r; simp [polyMatAct]

private lemma polyMatAct_add {K : Type*} [CommRing K] {t : ℕ} (N : Matrix (Fin 3) (Fin 3) K)
    (Q₁ Q₂ : Matrix (Fin t) (Fin t) K[X]) (Y : Fin t → (Fin 3 → K)) :
    polyMatAct N (Q₁ + Q₂) Y = polyMatAct N Q₁ Y + polyMatAct N Q₂ Y := by
  funext i r; simp [polyMatAct, Matrix.add_mulVec, Finset.sum_add_distrib]

private lemma polyMatAct_mul {K : Type*} [CommRing K] {t : ℕ} (N : Matrix (Fin 3) (Fin 3) K)
    (Q₁ Q₂ : Matrix (Fin t) (Fin t) K[X]) (Y : Fin t → (Fin 3 → K)) :
    polyMatAct N (Q₁ * Q₂) Y = polyMatAct N Q₁ (polyMatAct N Q₂ Y) := by
  funext i r
  simp only [polyMatAct, Matrix.mul_apply, map_sum, map_mul, Matrix.sum_mulVec,
    Matrix.mulVec_mulVec, Matrix.mulVec_sum, Finset.sum_apply]
  rw [Finset.sum_comm]

private lemma polyMatAct_smul_one {K : Type*} [CommRing K] {t : ℕ} (N : Matrix (Fin 3) (Fin 3) K)
    (p : K[X]) (Y : Fin t → (Fin 3 → K)) (i : Fin t) :
    polyMatAct N (p • (1 : Matrix (Fin t) (Fin t) K[X])) Y i =
      (Polynomial.aeval N p).mulVec (Y i) := by
  simp only [polyMatAct, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Ne.symm hji]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

private lemma polyMatAct_diagonal {K : Type*} [CommRing K] {t : ℕ} (N : Matrix (Fin 3) (Fin 3) K)
    (d : Fin t → K) (Y : Fin t → (Fin 3 → K)) (i : Fin t) :
    polyMatAct N (Matrix.diagonal fun j ↦ C (d j)) Y i = d i • Y i := by
  simp only [polyMatAct, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single i]
  · simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec]
  · intro j _ hji; simp [Ne.symm hji]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

private lemma mulVec_eq_zero_of_isUnit_det {K : Type*} [Field K] {n : Type*} [Fintype n]
    [DecidableEq n] {A : Matrix n n K} (hA : IsUnit A.det) {v : n → K} (hv : A.mulVec v = 0) :
    v = 0 := by
  have h := congrArg (A⁻¹.mulVec) hv
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA, Matrix.one_mulVec,
    Matrix.mulVec_zero] at h
  exact h

private lemma linearIndependent_one_xi {F E : Type*} [Field F] [Field E] [Algebra F E]
    (K : IntermediateField F E) {ξ : E} (hξ : ξ ∉ K) :
    LinearIndependent K (![(1 : E), ξ] : Fin 2 → E) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
  have hg1 : g 1 = 0 := by
    by_contra h1
    have h1E : (g 1 : E) ≠ 0 := by exact_mod_cast h1
    have hg' : (g 0 : E) + (g 1 : E) * ξ = 0 := by simpa [Algebra.smul_def] using hg
    have hξeq : ξ = ((-g 0 / g 1 : K) : E) := by
      rw [IntermediateField.coe_div, IntermediateField.coe_neg]
      exact (eq_div_iff h1E).mpr (by rw [mul_comm]; exact eq_neg_of_add_eq_zero_right hg')
    exact hξ (hξeq ▸ (-g 0 / g 1).property)
  have hg0 : g 0 = 0 := by
    have : (g 0 : E) = 0 := by simpa [hg1, Algebra.smul_def] using hg
    exact_mod_cast this
  intro i; fin_cases i
  · exact hg0
  · exact hg1

private lemma eq_of_add_xi_mul_eq {F E : Type*} [Field F] [Field E] [Algebra F E]
    (K : IntermediateField F E) {ξ : E} (hξ : ξ ∉ K) {a₁ b₁ a₂ b₂ : K}
    (h : (a₁ : E) + ξ * (b₁ : E) = (a₂ : E) + ξ * (b₂ : E)) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hli := (Fintype.linearIndependent_iff.mp (linearIndependent_one_xi K hξ))
    ![a₁ - a₂, b₁ - b₂]
  have hsum : ∑ i : Fin 2, (![a₁ - a₂, b₁ - b₂] i) • (![(1 : E), ξ] i) = 0 := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.smul_def,
      mul_one, map_sub]
    change (a₁ : E) - (a₂ : E) + ((b₁ : E) - (b₂ : E)) * ξ = 0
    linear_combination h
  have h0 := hli hsum 0
  have h1 := hli hsum 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_eq_zero] at h0 h1
  exact ⟨h0, h1⟩

private lemma exists_decomp_one_xi {F E : Type*} [Field F] [Field E] [Algebra F E]
    (K : IntermediateField F E) (hEK : Module.finrank K E = 2) {ξ : E} (hξ : ξ ∉ K) (x : E) :
    ∃ u d : K, x = (u : E) + ξ * (d : E) := by
  have _ : FiniteDimensional K E := Module.finite_of_finrank_pos (by omega)
  have hli := linearIndependent_one_xi K hξ
  let b := basisOfLinearIndependentOfCardEqFinrank hli (by rw [Fintype.card_fin, hEK])
  have hcoe := coe_basisOfLinearIndependentOfCardEqFinrank hli (by rw [Fintype.card_fin, hEK])
  have hb0 : b 0 = 1 := congrFun hcoe 0
  have hb1 : b 1 = ξ := congrFun hcoe 1
  refine ⟨b.repr x 0, b.repr x 1, ?_⟩
  have hsum := (b.sum_repr x).symm
  simpa [Fin.sum_univ_two, hb0, hb1, Algebra.smul_def, mul_comm] using hsum

/-- For any $\xi \in E \setminus K$ and $M \in M_3(K)$, the semilinear-graph $F$-subspace
$U_{\xi, M} \le E^3$ has $F$-dimension $3 [K : F]$. -/
theorem finrank_evenDegreeScatteredSubmodule {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Finite E] (K : IntermediateField F E) {ξ : E} (hξ : ξ ∉ K) (M : Matrix (Fin 3) (Fin 3) K) :
    Module.finrank F (evenDegreeScatteredSubmodule K ξ M) = 3 * Module.finrank F K := by
  have hinj : Function.Injective (evenDegreeScatteredMap K ξ M) := by
    intro v w hvw
    funext i
    have hi := congrFun hvw i
    simp only [evenDegreeScatteredMap, LinearMap.coe_mk, AddHom.coe_mk] at hi
    exact (eq_of_add_xi_mul_eq K hξ hi).1
  rw [evenDegreeScatteredSubmodule, LinearMap.finrank_range_of_inj hinj, Module.finrank_pi_fintype,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

private lemma eq_zero_of_smul_evenDegreeScatteredMap {F E : Type*} [Field F] [Field E]
    [Algebra F E] [Finite E] (K : IntermediateField F E) (hEK : Module.finrank K E = 2)
    {ξ : E} (hξ : ξ ∉ K) {M : Matrix (Fin 3) (Fin 3) K} (hM : IsUnit M.det)
    (hN : ∀ c₀ c₁ c₂ : F, c₀ ≠ 0 → c₂ ≠ 0 →
      IsUnit (algebraMap F K c₀ • (1 : Matrix (Fin 3) (Fin 3) K) +
        algebraMap F K c₁ • frobeniusNormMatrix F K M +
        algebraMap F K c₂ • frobeniusNormMatrix F K M ^ 2).det)
    {lam : E} (hlam : lam ∉ Set.range (algebraMap F E)) {v w : Fin 3 → K}
    (hvw : lam • evenDegreeScatteredMap K ξ M v = evenDegreeScatteredMap K ξ M w) :
    v = 0 := by
  let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  let _ : Finite K := Subtype.finite
  set q := Nat.card F
  have hq0 : q ≠ 0 := by have := Finite.one_lt_card (α := F); omega
  set t := Module.finrank F K
  have ht : 0 < t := Module.finrank_pos
  have : NeZero t := ⟨Nat.ne_of_gt ht⟩
  by_cases hlamK : lam ∈ K
  · let c : K := ⟨lam, hlamK⟩
    have hcF : c ∉ Set.range (algebraMap F K) := fun ⟨a, ha⟩ ↦
      hlam ⟨a, by simpa [c] using congrArg Subtype.val ha⟩
    have hcq : c ^ q ≠ c := TauCeti.FiniteField.pow_natCard_ne hcF
    have hcomp : ∀ i : Fin 3,
        c * v i = w i ∧
          c * (M.mulVec fun j ↦ (v j) ^ q) i = (M.mulVec fun j ↦ (w j) ^ q) i := by
      intro i
      have hi := congrFun hvw i
      simp only [Pi.smul_apply, smul_eq_mul, evenDegreeScatteredMap, LinearMap.coe_mk,
        AddHom.coe_mk] at hi
      have hi' : ((c * v i : K) : E) +
          ξ * ((c * (M.mulVec fun j ↦ (v j) ^ q) i : K) : E) =
          (w i : E) + ξ * ((M.mulVec fun j ↦ (w j) ^ q) i : E) := by
        simp only [IntermediateField.coe_mul]
        change lam * (v i : E) + ξ * (lam * ((M.mulVec fun j ↦ (v j) ^ q) i : E)) = _
        linear_combination hi
      exact eq_of_add_xi_mul_eq K hξ hi'
    have hw_eq : (fun j ↦ (w j) ^ q) = c ^ q • (fun j ↦ (v j) ^ q) := by
      funext j; rw [← (hcomp j).1, mul_pow]; rfl
    have hMv : (c ^ q - c) • M.mulVec (fun j ↦ (v j) ^ q) = 0 := by
      funext i
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_mul]
      have h1 : (M.mulVec fun j ↦ (w j) ^ q) i = c ^ q * (M.mulVec fun j ↦ (v j) ^ q) i := by
        rw [hw_eq, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      rw [← h1, ← (hcomp i).2, sub_self]
    have hMv0 : M.mulVec (fun j ↦ (v j) ^ q) = 0 :=
      (smul_eq_zero.mp hMv).resolve_left (sub_ne_zero.mpr hcq)
    have hvpow0 : (fun j ↦ (v j) ^ q) = 0 := mulVec_eq_zero_of_isUnit_det hM hMv0
    funext j
    exact eq_zero_of_pow_eq_zero (congrFun hvpow0 j)
  · obtain ⟨r, s, hξ2⟩ := exists_decomp_one_xi K hEK hξ (ξ ^ 2)
    have hr0 : r ≠ 0 := by
      intro hr
      have hξ0 : ξ ≠ 0 := fun h0 ↦ hξ (h0 ▸ K.zero_mem)
      have hfac : ξ * (ξ - (s : E)) = 0 := by
        rw [hr, IntermediateField.coe_zero, zero_add] at hξ2; linear_combination hξ2
      exact hξ ((sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hξ0)) ▸ s.property)
    obtain ⟨u, d, hlam_eq⟩ := exists_decomp_one_xi K hEK hξ lam
    have hd0 : d ≠ 0 := fun hd ↦ by
      rw [hd, IntermediateField.coe_zero, mul_zero, add_zero] at hlam_eq
      exact hlamK (hlam_eq ▸ u.property)
    set v1 : Fin 3 → K := fun j ↦ (v j) ^ q
    set v2 : Fin 3 → K := fun j ↦ (v j) ^ (q ^ 2)
    set w1 : Fin 3 → K := fun j ↦ (w j) ^ q
    have hcomp : ∀ i : Fin 3,
        u * v i + d * r * (M.mulVec v1) i = w i ∧
          d * v i + (u + d * s) * (M.mulVec v1) i = (M.mulVec w1) i := by
      intro i
      have hi := congrFun hvw i
      simp only [Pi.smul_apply, smul_eq_mul, evenDegreeScatteredMap, LinearMap.coe_mk,
        AddHom.coe_mk] at hi
      have hi' : ((u * v i + d * r * (M.mulVec v1) i : K) : E) +
          ξ * ((d * v i + (u + d * s) * (M.mulVec v1) i : K) : E) =
          (w i : E) + ξ * ((M.mulVec w1) i : E) := by
        simp only [IntermediateField.coe_add, IntermediateField.coe_mul]
        rw [hlam_eq] at hi
        linear_combination hi - (d : E) * ((M.mulVec v1) i : E) * hξ2
      exact eq_of_add_xi_mul_eq K hξ hi'
    have hw1_eq : w1 = u ^ q • v1 + (d ^ q * r ^ q) • (frobMatPow F K 1 M).mulVec v2 := by
      funext i
      have hpow : (w i) ^ q = u ^ q * (v i) ^ q + (d ^ q * r ^ q) * ((M.mulVec v1) i) ^ q := by
        rw [← (hcomp i).1]
        simpa only [pow_one, mul_pow] using
          add_pow_natCard_pow (F := F) (K := K) 1 (u * v i) (d * r * (M.mulVec v1) i)
      have hMv1 : ((M.mulVec v1) i) ^ q = ((frobMatPow F K 1 M).mulVec v2) i := by
        have hm := congrFun (frobMatPow_mulVec (F := F) (K := K) 1 M v1) i
        simp only [pow_one] at hm
        rw [← hm]
        congr 1; funext j; change (v j ^ q) ^ q = v j ^ (q ^ 2); rw [← pow_mul, sq]
      simpa [w1, v1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hMv1] using hpow
    have hMw1 : M.mulVec w1 =
        u ^ q • M.mulVec v1 + (d ^ q * r ^ q) • (M * frobMatPow F K 1 M).mulVec v2 := by
      rw [hw1_eq, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
    set a₀ : K := -d
    set a₁ : K := u ^ q - u - d * s
    set a₂ : K := d ^ q * r ^ q
    have ha₀ : a₀ ≠ 0 := neg_ne_zero.mpr hd0
    have ha₂ : a₂ ≠ 0 := mul_ne_zero (pow_ne_zero q hd0) (pow_ne_zero q hr0)
    have hrec0 : a₀ • v + a₁ • M.mulVec v1 + a₂ • (M * frobMatPow F K 1 M).mulVec v2 = 0 := by
      funext i
      have h1 := congrFun hMw1 i
      have h2 := (hcomp i).2
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 ⊢
      have hsub : u ^ q * (M.mulVec v1) i + a₂ * ((M * frobMatPow F K 1 M).mulVec v2) i =
          d * v i + (u + d * s) * (M.mulVec v1) i := by rw [← h1, h2]
      linear_combination hsub
    let y : ℕ → (Fin 3 → K) := fun k ↦
      (frobeniusPartialProd F K M k).mulVec fun j ↦ (v j) ^ (q ^ k)
    have hy0 : y 0 = v := by simp [y, frobeniusPartialProd]
    have hy_shift : ∀ k : ℕ, y (t + k) = (frobeniusNormMatrix F K M).mulVec (y k) := by
      intro k
      simp only [y]
      rw [frobeniusPartialProd_add_finrank, ← Matrix.mulVec_mulVec]
      congr 2; funext j; exact pow_natCard_pow_add_finrank (F := F) (K := K) k (v j)
    have hrec : ∀ k : ℕ,
        (a₀ ^ (q ^ k)) • y k + (a₁ ^ (q ^ k)) • y (k + 1) + (a₂ ^ (q ^ k)) • y (k + 2) = 0 := by
      intro k
      have hstep :
          (a₀ ^ (q ^ k)) • (fun j ↦ (v j) ^ (q ^ k)) +
            (a₁ ^ (q ^ k)) • (frobMatPow F K k M).mulVec (fun j ↦ (v j) ^ (q ^ (k + 1))) +
            (a₂ ^ (q ^ k)) • (frobMatPow F K k M * frobMatPow F K (k + 1) M).mulVec
              (fun j ↦ (v j) ^ (q ^ (k + 2))) = 0 := by
        funext j
        have hj := congrArg (fun z : K ↦ z ^ (q ^ k)) (congrFun hrec0 j)
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          zero_pow (pow_ne_zero k hq0)] at hj
        rw [add_pow_natCard_pow, add_pow_natCard_pow, mul_pow, mul_pow, mul_pow] at hj
        have h1 : ((M.mulVec v1) j) ^ (q ^ k) =
            ((frobMatPow F K k M).mulVec fun l ↦ (v l) ^ (q ^ (k + 1))) j := by
          have hm := congrFun (frobMatPow_mulVec (F := F) (K := K) k M v1) j
          rw [← hm]; congr 1; funext l
          change (v l ^ q) ^ (q ^ k) = v l ^ (q ^ (k + 1))
          rw [← pow_mul, ← pow_succ']
        have h2 : (((M * frobMatPow F K 1 M).mulVec v2) j) ^ (q ^ k) =
            ((frobMatPow F K k M * frobMatPow F K (k + 1) M).mulVec
              fun l ↦ (v l) ^ (q ^ (k + 2))) j := by
          have hm := congrFun (frobMatPow_mulVec (F := F) (K := K) k (M * frobMatPow F K 1 M) v2) j
          rw [← hm, frobMatPow_mul, frobMatPow_frobMatPow, Nat.add_comm 1 k]
          congr 1; funext l
          change (v l ^ (q ^ 2)) ^ (q ^ k) = v l ^ (q ^ (k + 2))
          rw [← pow_mul, ← pow_add, Nat.add_comm 2 k]
        change a₀ ^ (q ^ k) * (v j) ^ (q ^ k) + a₁ ^ (q ^ k) * ((M.mulVec v1) j) ^ (q ^ k) +
          a₂ ^ (q ^ k) * (((M * frobMatPow F K 1 M).mulVec v2) j) ^ (q ^ k) = 0 at hj
        rw [h1, h2] at hj
        exact hj
      have hmul := congrArg (frobeniusPartialProd F K M k).mulVec hstep
      rw [Matrix.mulVec_zero, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul,
        Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at hmul
      have hP1 : frobeniusPartialProd F K M k * frobMatPow F K k M =
          frobeniusPartialProd F K M (k + 1) := rfl
      have hP2 : frobeniusPartialProd F K M k * (frobMatPow F K k M * frobMatPow F K (k + 1) M) =
          frobeniusPartialProd F K M (k + 2) := by rw [← Matrix.mul_assoc]; rfl
      rw [hP1, hP2] at hmul
      exact hmul
    set N := frobeniusNormMatrix F K M
    let Y : Fin t → (Fin 3 → K) := fun i ↦ y i.val
    have hshift_act : ∀ (Z : Fin t → (Fin 3 → K)) (z : ℕ → (Fin 3 → K)),
        (∀ i : Fin t, Z i = z i.val) → (∀ k : ℕ, z (t + k) = N.mulVec (z k)) →
        ∀ i : Fin t, polyMatAct N (shiftMatX K t) Z i = z (i.val + 1) := by
      intro Z z hZ hz i
      simp only [polyMatAct, shiftMatX]
      rw [Finset.sum_eq_single (i + 1)]
      · simp only [↓reduceIte]
        split_ifs with hi
        · simp only [map_one, Matrix.one_mulVec, hZ]
          rw [val_add_one_eq, ite_eq_left_iff.mpr fun h ↦ (h hi).elim]
        · simp only [Polynomial.aeval_X, hZ]
          rw [val_add_one_eq, ite_eq_right_iff.mpr fun h ↦ (hi h).elim, show i.val + 1 = t by omega]
          simpa using (hz 0).symm
      · intro j _ hji; simp [Ne.symm hji]
      · intro hi; exact (hi (Finset.mem_univ (i + 1))).elim
    have hS1 : ∀ i : Fin t, polyMatAct N (shiftMatX K t) Y i = y (i.val + 1) :=
      hshift_act Y y (fun _ ↦ rfl) hy_shift
    have hS2 : ∀ i : Fin t, polyMatAct N (shiftMatX K t ^ 2) Y i = y (i.val + 2) := fun i ↦ by
      rw [sq, polyMatAct_mul]
      exact hshift_act (polyMatAct N (shiftMatX K t) Y) (fun k ↦ y (k + 1)) hS1
        (fun k ↦ by rw [Nat.add_assoc]; exact hy_shift (k + 1)) i
    set B := bandedPolyMat F K a₀ a₁ a₂
    have hBY : polyMatAct N B Y = 0 := by
      funext i r
      simp only [B, bandedPolyMat, polyMatAct_add, polyMatAct_mul, frobDiagPoly,
        Pi.add_apply, Pi.zero_apply]
      rw [polyMatAct_diagonal, polyMatAct_diagonal, polyMatAct_diagonal, hS1, hS2]
      exact congrFun (hrec i.val) r
    have hdetY : polyMatAct N (B.det • (1 : Matrix (Fin t) (Fin t) K[X])) Y = 0 := by
      rw [← Matrix.adjugate_mul B, polyMatAct_mul, hBY, polyMatAct_zero]
    have hdetv : (Polynomial.aeval N B.det).mulVec v = 0 := by
      have h0 := congrFun hdetY ⟨0, ht⟩
      rw [polyMatAct_smul_one] at h0
      simpa [Y, hy0] using h0
    obtain ⟨c₀, c₁, c₂, hc₀, hc₂, hBdet⟩ := det_bandedPolyMat_quadratic (F := F) (K := K) ha₀ ha₂
    rw [hBdet] at hdetv
    have haeval : Polynomial.aeval N
        (C (algebraMap F K c₀) + C (algebraMap F K c₁) * X + C (algebraMap F K c₂) * X ^ 2) =
        algebraMap F K c₀ • (1 : Matrix (Fin 3) (Fin 3) K) +
          algebraMap F K c₁ • N + algebraMap F K c₂ • N ^ 2 := by
      simp [Algebra.algebraMap_eq_smul_one]
    rw [haeval] at hdetv
    exact mulVec_eq_zero_of_isUnit_det (hN c₀ c₁ c₂ hc₀ hc₂) hdetv

/-- If $E / F$ is a finite field extension, $K \le E$ is an intermediate field with $[E : K] = 2$,
$\xi \in E \setminus K$, $M \in \mathrm{GL}_3(K)$, and $c_0 I_3 + c_1 N(M) + c_2 N(M)^2$ is
invertible for all $c_0, c_1, c_2 \in F$ with $c_0 \ne 0$ and $c_2 \ne 0$, then
`evenDegreeScatteredSubmodule K ξ M` defines a scattered $F$-linear set in
$\mathbb{P}_E(E^3)$. -/
theorem isScatteredLinearSet_evenDegreeScatteredSubmodule {F E : Type*} [Field F] [Field E]
    [Algebra F E] [Finite E] (K : IntermediateField F E) (hEK : Module.finrank K E = 2)
    {ξ : E} (hξ : ξ ∉ K) {M : Matrix (Fin 3) (Fin 3) K} (hM : IsUnit M.det)
    (hN : ∀ c₀ c₁ c₂ : F, c₀ ≠ 0 → c₂ ≠ 0 →
      IsUnit (algebraMap F K c₀ • (1 : Matrix (Fin 3) (Fin 3) K) +
        algebraMap F K c₁ • frobeniusNormMatrix F K M +
        algebraMap F K c₂ • frobeniusNormMatrix F K M ^ 2).det) :
    _root_.Projectivization.IsScatteredLinearSet E (evenDegreeScatteredSubmodule K ξ M) := by
  let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  intro P
  rw [_root_.Projectivization.linearSetWeight_def]
  set S : Submodule F (Fin 3 → E) :=
    (P.submodule.restrictScalars F) ⊓ evenDegreeScatteredSubmodule K ξ M
  by_cases hS : S = ⊥
  · rw [hS, finrank_bot]; exact Nat.zero_le 1
  · obtain ⟨x, hxS, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS
    have hPeq : P.submodule = E ∙ x := by
      have hle : E ∙ x ≤ P.submodule := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxS.1)
      have hfin : Module.finrank E (E ∙ x) = Module.finrank E P.submodule := by
        rw [finrank_span_singleton hx0, P.finrank_submodule]
      exact (Submodule.eq_of_le_of_finrank_eq hle hfin).symm
    have hSle : S ≤ F ∙ x := by
      intro y hyS
      obtain ⟨lam, rfl⟩ := Submodule.mem_span_singleton.mp (hPeq ▸ hyS.1)
      obtain ⟨v, hv⟩ := hxS.2
      obtain ⟨w, hw⟩ := hyS.2
      have hv0 : v ≠ 0 := fun h ↦ hx0 (by rw [← hv, h, map_zero])
      have hlamF : lam ∈ Set.range (algebraMap F E) := by
        by_contra hnot
        exact hv0 (eq_zero_of_smul_evenDegreeScatteredMap K hEK hξ hM hN hnot
          (v := v) (w := w) (by rw [hv, hw]))
      obtain ⟨a, rfl⟩ := hlamF
      exact Submodule.mem_span_singleton.mpr ⟨a, by rw [algebraMap_smul]⟩
    exact (Submodule.finrank_mono hSle).trans_eq (finrank_span_singleton hx0)

/-! ### 4. Existence of a Matrix $M \in \mathrm{GL}_3(K)$ with Cubic-Norm Property -/

private lemma quadratic_ne_zero_of_finrank_three {F L : Type*} [Field F] [Field L] [Algebra F L]
    [Finite L] {K₃ : IntermediateField F L} (hK₃ : Module.finrank F K₃ = 3)
    {α : L} (hαK₃ : α ∈ K₃) (hαF : α ∉ Set.range (algebraMap F L))
    {c₀ c₁ c₂ : F} (hc₂ : c₂ ≠ 0) :
    algebraMap F L c₀ + algebraMap F L c₁ * α + algebraMap F L c₂ * α ^ 2 ≠ 0 := by
  let _ : Finite F := Finite.of_injective _ (algebraMap F L).injective
  intro hzero
  let p : F[X] := C c₀ + C c₁ * X + C c₂ * X ^ 2
  have hp_eval : Polynomial.aeval α p = 0 := by simpa [p] using hzero
  have hp_deg : p.natDegree = 2 := by
    have h1 : (C c₀ + C c₁ * X : F[X]).natDegree < (C c₂ * X ^ 2 : F[X]).natDegree := by
      have h2 : (C c₂ * X ^ 2 : F[X]).natDegree = 2 := Polynomial.natDegree_C_mul_X_pow 2 c₂ hc₂
      have h01 : (C c₀ + C c₁ * X : F[X]).natDegree ≤ 1 :=
        (Polynomial.natDegree_add_le _ _).trans
          (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
      omega
    rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt h1,
      Polynomial.natDegree_C_mul_X_pow 2 c₂ hc₂]
  have hp0 : p ≠ 0 := fun h ↦ by rw [h, Polynomial.natDegree_zero] at hp_deg; omega
  have hmin_le : (minpoly F α).natDegree ≤ 2 :=
    hp_deg ▸ Polynomial.natDegree_le_of_dvd (minpoly.dvd F α hp_eval) hp0
  have hdim_adjoin : Module.finrank F (IntermediateField.adjoin F ({α} : Set L)) =
      (minpoly F α).natDegree :=
    IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral α)
  have hdvd : Module.finrank F (IntermediateField.adjoin F ({α} : Set L)) ∣ 3 :=
    hK₃ ▸ (IntermediateField.le_iff_finrank_dvd _ _).mp
      (IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hαK₃))
  have hne1 : Module.finrank F (IntermediateField.adjoin F ({α} : Set L)) ≠ 1 := fun h1 ↦ by
    have hbot : IntermediateField.adjoin F ({α} : Set L) = ⊥ :=
      (IntermediateField.eq_iff_finrank_eq _ ⊥).mpr (by rw [h1, IntermediateField.finrank_bot])
    have hmem : α ∈ (⊥ : IntermediateField F L) :=
      hbot ▸ IntermediateField.mem_adjoin_simple_self F α
    exact hαF hmem
  rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h1 | h3
  · exact hne1 h1
  · omega

private lemma exists_mem_notMem_range_of_finrank_gt_one {F L : Type*} [Field F] [Field L]
    [Algebra F L] {K' : IntermediateField F L} (hK' : 1 < Module.finrank F K') :
    ∃ α : K', (α : L) ∉ Set.range (algebraMap F L) := by
  by_contra h
  push Not at h
  have hbot : K' = ⊥ := le_bot_iff.mp fun x hx ↦ h ⟨x, hx⟩
  rw [hbot, IntermediateField.finrank_bot] at hK'
  omega

private lemma exists_frobeniusNormMatrix_of_three_dvd (F K : Type*) [Field F] [Field K]
    [Algebra F K] [Finite K] (h3 : 3 ∣ Module.finrank F K) :
    ∃ M : Matrix (Fin 3) (Fin 3) K, IsUnit M.det ∧
      ∀ c₀ c₁ c₂ : F, c₀ ≠ 0 → c₂ ≠ 0 →
        IsUnit (algebraMap F K c₀ • (1 : Matrix (Fin 3) (Fin 3) K) +
          algebraMap F K c₁ • frobeniusNormMatrix F K M +
          algebraMap F K c₂ • frobeniusNormMatrix F K M ^ 2).det := by
  let _ : Finite F := Finite.of_injective _ (algebraMap F K).injective
  obtain ⟨k, hk⟩ := h3
  set q := Nat.card F
  have hq0 : ∀ m : ℕ, (0 : K) ^ (Nat.card F ^ m) = 0 := fun m ↦
    zero_pow (pow_ne_zero m (by have := Finite.one_lt_card (α := F); omega))
  let K₃ : IntermediateField F K := IntermediateField.frobeniusPow F K 3
  have hK₃ : Module.finrank F K₃ = 3 :=
    IntermediateField.finrank_frobeniusPow_of_dvd (K := F) (L := K) ⟨k, hk⟩
  have hK₃_card : Nat.card K₃ = q ^ 3 :=
    IntermediateField.natCard_frobeniusPow_of_dvd (K := F) (L := K) ⟨k, hk⟩
  have hK_K₃ : Module.finrank K₃ K = k := by
    have hmul := Module.finrank_mul_finrank F K₃ K
    rw [hK₃, hk] at hmul; omega
  obtain ⟨α, hαF⟩ := exists_mem_notMem_range_of_finrank_gt_one (K' := K₃) (by omega)
  have hα0 : α ≠ 0 := fun h0 ↦ hαF ⟨0, by simp [h0]⟩
  obtain ⟨b, hb⟩ := FiniteField.norm_surjective (K := K₃) (K' := K) α
  have hb0 : b ≠ 0 := fun h0 ↦ hα0 (by rw [← hb, h0, Algebra.norm_zero])
  have hprod_b : ∏ j ∈ Finset.range k, b ^ (q ^ (3 * j)) = (α : K) := by
    have hnorm := FiniteField.algebraMap_norm_eq_prod_pow (K := K₃) (L := K) (x := b)
    rw [hb, hK_K₃, hK₃_card] at hnorm
    simpa [← pow_mul] using hnorm.symm
  let M : Matrix (Fin 3) (Fin 3) K := Matrix.of ![![0, 0, b], ![1, 0, 0], ![0, 1, 0]]
  have hMdet : IsUnit M.det := by
    rw [show M.det = b by simp [M, Matrix.det_fin_three]]
    exact Ne.isUnit hb0
  have htriple : ∀ r : ℕ,
      frobMatPow F K r M * frobMatPow F K (r + 1) M * frobMatPow F K (r + 2) M =
        Matrix.diagonal ![b ^ (q ^ r), b ^ (q ^ (r + 1)), b ^ (q ^ (r + 2))] := by
    intro r
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, frobMatPow, Matrix.mul_apply, Fin.sum_univ_three, hq0, q]
  have hpartial : ∀ m : ℕ,
      frobeniusPartialProd F K M (3 * m) =
        Matrix.diagonal
          ![∏ j ∈ Finset.range m, b ^ (q ^ (3 * j)),
            ∏ j ∈ Finset.range m, b ^ (q ^ (3 * j + 1)),
            ∏ j ∈ Finset.range m, b ^ (q ^ (3 * j + 2))] := by
    intro m
    induction m with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [frobeniusPartialProd]
    | succ m ih =>
      rw [show 3 * (m + 1) = 3 * m + 3 by ring, frobeniusPartialProd, frobeniusPartialProd,
        frobeniusPartialProd, ih, Matrix.mul_assoc, Matrix.mul_assoc,
        ← Matrix.mul_assoc (frobMatPow F K (3 * m) M), htriple (3 * m),
        Matrix.diagonal_mul_diagonal]
      congr 1; ext i; fin_cases i <;> simp [Finset.prod_range_succ]
  have hNM : frobeniusNormMatrix F K M =
      Matrix.diagonal ![(α : K), (α : K) ^ q, (α : K) ^ (q ^ 2)] := by
    rw [frobeniusNormMatrix, hk, hpartial k]
    congr 1; ext i
    fin_cases i
    · simpa using hprod_b
    · have h1 : ∏ j ∈ Finset.range k, b ^ (q ^ (3 * j + 1)) =
          (∏ j ∈ Finset.range k, b ^ (q ^ (3 * j))) ^ q := by
        rw [← Finset.prod_pow]
        exact Finset.prod_congr rfl fun j _ ↦ by rw [← pow_mul, ← pow_succ]
      simp [h1, hprod_b]
    · have h2 : ∏ j ∈ Finset.range k, b ^ (q ^ (3 * j + 2)) =
          (∏ j ∈ Finset.range k, b ^ (q ^ (3 * j))) ^ (q ^ 2) := by
        rw [← Finset.prod_pow]
        exact Finset.prod_congr rfl fun j _ ↦ by rw [← pow_mul, ← pow_add]
      simp [h2, hprod_b]
  refine ⟨M, hMdet, fun c₀ c₁ c₂ _ hc₂ ↦ ?_⟩
  have hdiag :
      algebraMap F K c₀ • (1 : Matrix (Fin 3) (Fin 3) K) +
        algebraMap F K c₁ • frobeniusNormMatrix F K M +
        algebraMap F K c₂ • frobeniusNormMatrix F K M ^ 2 =
      Matrix.diagonal
        ![algebraMap F K c₀ + algebraMap F K c₁ * (α : K) + algebraMap F K c₂ * (α : K) ^ 2,
          algebraMap F K c₀ + algebraMap F K c₁ * (α : K) ^ q +
            algebraMap F K c₂ * ((α : K) ^ q) ^ 2,
          algebraMap F K c₀ + algebraMap F K c₁ * (α : K) ^ (q ^ 2) +
            algebraMap F K c₂ * ((α : K) ^ (q ^ 2)) ^ 2] := by
    rw [hNM, Matrix.diagonal_pow]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply,
      smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp
  rw [hdiag, Matrix.det_diagonal]
  have hbase : algebraMap F K c₀ + algebraMap F K c₁ * (α : K) +
      algebraMap F K c₂ * (α : K) ^ 2 ≠ 0 :=
    quadratic_ne_zero_of_finrank_three hK₃ α.property hαF hc₂
  have hconj : ∀ s : ℕ,
      algebraMap F K c₀ + algebraMap F K c₁ * (α : K) ^ (q ^ s) +
        algebraMap F K c₂ * ((α : K) ^ (q ^ s)) ^ 2 ≠ 0 := fun s ↦ by
    have heq : algebraMap F K c₀ + algebraMap F K c₁ * (α : K) ^ (q ^ s) +
        algebraMap F K c₂ * ((α : K) ^ (q ^ s)) ^ 2 =
        (algebraMap F K c₀ + algebraMap F K c₁ * (α : K) +
          algebraMap F K c₂ * (α : K) ^ 2) ^ (q ^ s) := by
      rw [add_pow_natCard_pow, add_pow_natCard_pow, mul_pow, mul_pow,
        algebraMap_pow_natCard_pow, algebraMap_pow_natCard_pow, algebraMap_pow_natCard_pow,
        ← pow_mul, ← pow_mul, mul_comm (q ^ s) 2]
    rw [heq]; exact pow_ne_zero _ hbase
  refine Ne.isUnit (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_)
  fin_cases i
  · exact hbase
  · simpa using hconj 1
  · exact hconj 2

private lemma exists_cubic_extension_hom (K : Type*) [Field K] [Finite K] :
    ∃ (L : Type) (_ : Field L) (_ : Finite L) (_ : K →+* L),
      Nat.card L = Nat.card K ^ 3 := by
  let _ : Fintype K := Fintype.ofFinite K
  set p := ringChar K
  obtain ⟨n, hp, hcard⟩ := FiniteField.card K p
  have : Fact p.Prime := ⟨hp⟩
  have h3n : 3 * (n : ℕ) ≠ 0 := mul_ne_zero (by norm_num) n.ne_zero
  let L := GaloisField p (3 * (n : ℕ))
  let K' : IntermediateField (ZMod p) L := IntermediateField.frobeniusPow (ZMod p) L (n : ℕ)
  have hLfin : Module.finrank (ZMod p) L = 3 * (n : ℕ) := GaloisField.finrank p h3n
  have hK'card : Nat.card K' = p ^ (n : ℕ) := by
    rw [IntermediateField.natCard_frobeniusPow_of_dvd (K := ZMod p) (L := L)
      (by rw [hLfin]; exact ⟨3, by ring⟩), Nat.card_zmod]
  let _ : Fintype K' := Fintype.ofFinite K'
  have hfeq : Fintype.card K = Fintype.card K' := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hK'card]
    simpa [Nat.card_eq_fintype_card] using hcard
  let e : K ≃+* K' := FiniteField.ringEquivOfCardEq hfeq
  refine ⟨L, inferInstance, inferInstance, K'.val.toRingHom.comp e.toRingHom, ?_⟩
  rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := L), hLfin, Nat.card_zmod,
    Nat.card_eq_fintype_card, hcard, ← pow_mul, mul_comm]

private lemma exists_frobeniusNormMatrix_of_coprime_aux (F K : Type*) [Field F] [Field K]
    [Algebra F K] [Finite K] (L : Type) [Field L] [Finite L] [Algebra K L] [Algebra F L]
    [IsScalarTower F K L] (hKL : Module.finrank K L = 3)
    (hcop : Nat.Coprime 3 (Module.finrank F K)) :
    ∃ M : Matrix (Fin 3) (Fin 3) K, IsUnit M.det ∧
      ∀ c₀ c₁ c₂ : F, c₀ ≠ 0 → c₂ ≠ 0 →
        IsUnit (algebraMap F K c₀ • (1 : Matrix (Fin 3) (Fin 3) K) +
          algebraMap F K c₁ • frobeniusNormMatrix F K M +
          algebraMap F K c₂ • frobeniusNormMatrix F K M ^ 2).det := by
  let _ : Finite F := Finite.of_injective _ (algebraMap F K).injective
  set q := Nat.card F
  set t := Module.finrank F K
  have ht : 0 < t := Module.finrank_pos
  have hFL : Module.finrank F L = 3 * t := by
    rw [← Module.finrank_mul_finrank F K L, hKL, mul_comm]
  let K₃ : IntermediateField F L := IntermediateField.frobeniusPow F L 3
  have hK₃ : Module.finrank F K₃ = 3 :=
    IntermediateField.finrank_frobeniusPow_of_dvd (K := F) (L := L) ⟨t, hFL⟩
  have hK₃_card : Nat.card K₃ = q ^ 3 :=
    IntermediateField.natCard_frobeniusPow_of_dvd (K := F) (L := L) ⟨t, hFL⟩
  have hL_K₃ : Module.finrank K₃ L = t := by
    have hmul := Module.finrank_mul_finrank F K₃ L; rw [hK₃, hFL] at hmul; omega
  obtain ⟨α, hαF⟩ := exists_mem_notMem_range_of_finrank_gt_one (K' := K₃) (by omega)
  have hα0 : α ≠ 0 := fun h0 ↦ hαF ⟨0, by simp [h0]⟩
  have hli_F : LinearIndependent F (![(1 : K₃), α, α ^ 2] : Fin 3 → K₃) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hgL : algebraMap F L (g 0) + algebraMap F L (g 1) * (α : L) +
        algebraMap F L (g 2) * (α : L) ^ 2 = 0 := by
      have hval := congrArg (fun x : K₃ ↦ (x : L)) hg
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, IntermediateField.coe_add, IntermediateField.coe_zero,
        Algebra.smul_def, mul_one] at hval
      simpa using hval
    have hg2 : g 2 = 0 := by
      by_contra h2; exact quadratic_ne_zero_of_finrank_three hK₃ α.property hαF h2 hgL
    have hg1 : g 1 = 0 := by
      by_contra h1
      rw [hg2, map_zero, zero_mul, add_zero] at hgL
      have h1L : algebraMap F L (g 1) ≠ 0 := by simpa using (algebraMap F L).injective.ne h1
      have hα_eq : (α : L) = algebraMap F L (-g 0 / g 1) := by
        rw [map_div₀, map_neg]; exact (eq_div_iff h1L).mpr (by linear_combination hgL)
      exact hαF ⟨-g 0 / g 1, hα_eq.symm⟩
    have hg0 : g 0 = 0 := by
      rw [hg1, hg2, map_zero, zero_mul, zero_mul, add_zero, add_zero] at hgL
      exact (algebraMap F L).injective (by simpa using hgL)
    intro i; fin_cases i
    · exact hg0
    · exact hg1
    · exact hg2
  let Ksub : IntermediateField F L := (IsScalarTower.toAlgHom F K L).fieldRange
  let eK : K ≃ₐ[F] Ksub := AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom F K L)
  have hdisj : Ksub.LinearDisjoint K₃ := by
    rw [IntermediateField.linearDisjoint_iff_coprime,
      ← LinearEquiv.finrank_eq eK.toLinearEquiv, hK₃]
    exact hcop.symm
  have hli_Ksub := hdisj.linearIndependent_right hli_F
  have hli_K : LinearIndependent K (![(1 : L), (α : L), (α : L) ^ 2] : Fin 3 → L) := by
    rw [Fintype.linearIndependent_iff] at hli_Ksub ⊢
    intro g hg
    have heK : ∀ x : K, (eK x : L) = algebraMap K L x := fun _ ↦ rfl
    have hg' : ∑ i : Fin 3, eK (g i) • (K₃.val ∘ (![(1 : K₃), α, α ^ 2] : Fin 3 → K₃)) i = 0 := by
      rw [← hg]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      fin_cases i <;> simp [Algebra.smul_def, heK]
    intro i; exact eK.injective (by simpa using hli_Ksub (eK ∘ g) hg' i)
  let b : Module.Basis (Fin 3) K L :=
    basisOfLinearIndependentOfCardEqFinrank hli_K (by rw [Fintype.card_fin, hKL])
  have hb_apply : ∀ i : Fin 3, b i = (α : L) ^ i.val := fun i ↦ by
    have hcoe : b i = (![(1 : L), (α : L), (α : L) ^ 2] : Fin 3 → L) i :=
      congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli_K
        (by rw [Fintype.card_fin, hKL])) i
    rw [hcoe]
    fin_cases i <;> simp
  obtain ⟨e, he_mod⟩ : ∃ e : ℕ, 3 * e ≡ 1 [MOD t] := by
    set m : ℤ := Nat.gcdA 3 t % (t : ℤ)
    have htZ : (0 : ℤ) < (t : ℤ) := Int.natCast_pos.mpr ht
    have hm_coe : (m.toNat : ℤ) = m := Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt htZ))
    have hbez : (3 : ℤ) * Nat.gcdA 3 t + (t : ℤ) * Nat.gcdB 3 t = 1 := by
      have h := Nat.gcd_eq_gcd_ab 3 t; rw [hcop.gcd_eq_one] at h; exact h.symm
    refine ⟨m.toNat, ?_⟩
    rw [Nat.ModEq, ← Int.natCast_inj, Int.natCast_emod, Int.natCast_emod,
      Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, hm_coe,
      show ((3 : ℤ) * m) % (t : ℤ) = ((3 : ℤ) * Nat.gcdA 3 t) % (t : ℤ) by
        simp [m, Int.mul_emod],
      show (3 : ℤ) * Nat.gcdA 3 t = 1 + (t : ℤ) * (-Nat.gcdB 3 t) by linarith,
      Int.add_mul_emod_self_left]
  obtain ⟨β, hβ⟩ := FiniteField.norm_surjective (K := K₃) (K' := L) α
  have hβ0 : β ≠ 0 := fun h0 ↦ hα0 (by rw [← hβ, h0, Algebra.norm_zero])
  have hprod_norm : ∏ j ∈ Finset.range t, β ^ (q ^ (3 * j)) = (α : L) := by
    have hnorm := FiniteField.algebraMap_norm_eq_prod_pow (K := K₃) (L := L) (x := β)
    rw [hβ, hL_K₃, hK₃_card] at hnorm; simpa [← pow_mul] using hnorm.symm
  have hpow_3t : ∀ (z : L) (m : ℕ), z ^ (q ^ (3 * m)) = z ^ (q ^ (3 * (m % t))) := fun z m ↦ by
    have h3m : 3 * m = Module.finrank F L * (m / t) + 3 * (m % t) := by
      rw [hFL]; have hdiv := Nat.div_add_mod m t; linarith
    rw [h3m]; exact pow_natCard_pow_mul_add (F := F) (K := L) (m / t) (3 * (m % t)) z
  have hprod_sigma : ∏ i ∈ Finset.range t, β ^ (q ^ (3 * (e * i))) = (α : L) := by
    rw [← hprod_norm]
    refine Finset.prod_bij (fun i _ ↦ (e * i) % t)
      (fun i _ ↦ Finset.mem_range.mpr (Nat.mod_lt _ ht)) ?_ ?_ (fun i _ ↦ hpow_3t β (e * i))
    · intro i₁ hi₁ i₂ hi₂ heq
      have hmul : ∀ i < t, (3 * (e * i)) % t = i := fun i hi ↦ by
        have h : 3 * (e * i) ≡ 1 * i [MOD t] := by rw [← mul_assoc]; exact he_mod.mul_right i
        rwa [Nat.ModEq, one_mul, Nat.mod_eq_of_lt hi] at h
      rw [← hmul i₁ (Finset.mem_range.mp hi₁), ← hmul i₂ (Finset.mem_range.mp hi₂),
        Nat.mul_mod, heq, ← Nat.mul_mod]
    · intro j hj
      refine ⟨(3 * j) % t, Finset.mem_range.mpr (Nat.mod_lt _ ht), ?_⟩
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      have h : e * (3 * j) ≡ 1 * j [MOD t] := by
        rw [show e * (3 * j) = (3 * e) * j by ring]; exact he_mod.mul_right j
      rwa [Nat.ModEq, one_mul, Nat.mod_eq_of_lt (Finset.mem_range.mp hj)] at h
  let μ : L →ₐ[K] Matrix (Fin 3) (Fin 3) K :=
    (LinearMap.toMatrixAlgEquiv b).toAlgHom.comp (Algebra.lmul K L)
  have hμ_spec : ∀ (γ : L) (j : Fin 3),
      γ * b j = ∑ i : Fin 3, algebraMap K L (μ γ i j) * b i := by
    intro γ j
    have h := LinearMap.toMatrix_mulVec_repr b b (Algebra.lmul K L γ) (b j)
    change Algebra.lmul K L γ (b j) = _
    rw [← b.sum_repr (Algebra.lmul K L γ (b j))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hrepr : b.repr (Algebra.lmul K L γ (b j)) i = μ γ i j := by
      have hj := congrFun h i
      simp only [Matrix.mulVec, dotProduct, Module.Basis.repr_self, Finsupp.single_apply] at hj
      rw [Finset.sum_eq_single j] at hj
      · simp only [↓reduceIte, mul_one] at hj
        exact hj.symm
      · intro r _ hrj; simp [hrj]
      · intro hj'; exact (hj' (Finset.mem_univ j)).elim
    rw [hrepr, Algebra.smul_def]
  have hα_fix : ∀ k : ℕ, (α : L) ^ (q ^ (3 * (e * k))) = (α : L) := fun k ↦ by
    have hα3 : (α : L) ^ (q ^ 3) = (α : L) :=
      (IntermediateField.mem_frobeniusPow (K := F) (L := L)).mp α.property
    induction (e * k) with
    | zero => simp
    | succ m ih => rw [mul_add, mul_one, pow_add, pow_mul, ih, hα3]
  have hK_pow : ∀ (x : K) (k : ℕ),
      (algebraMap K L x) ^ (q ^ (3 * (e * k))) = algebraMap K L (x ^ (q ^ k)) := fun x k ↦ by
    rw [← map_pow]
    congr 1
    have hmod : 3 * (e * k) ≡ k [MOD t] := by rw [← mul_assoc]; simpa using he_mod.mul_right k
    rw [pow_natCard_pow_mod (F := F) (K := K) (3 * (e * k)) x,
      pow_natCard_pow_mod (F := F) (K := K) k x, hmod]
  have hμ_frob : ∀ (γ : L) (k : ℕ),
      frobMatPow F K k (μ γ) = μ (γ ^ (q ^ (3 * (e * k)))) := by
    intro γ k
    have hcol : ∀ j : Fin 3,
        γ ^ (q ^ (3 * (e * k))) * b j =
          ∑ i : Fin 3, algebraMap K L ((μ γ i j) ^ (q ^ k)) * b i := fun j ↦ by
      have h0 := congrArg (frobPowAlgHom F L (3 * (e * k))) (hμ_spec γ j)
      simp only [map_mul, map_sum, frobPowAlgHom_apply] at h0
      have hbfix : ∀ i : Fin 3, (b i) ^ (q ^ (3 * (e * k))) = b i := fun i ↦ by
        rw [hb_apply, ← pow_mul, mul_comm i.val, pow_mul, hα_fix k]
      rw [hbfix j] at h0
      rw [h0]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hbfix i, hK_pow]
    ext i j
    have heq := (hcol j).symm.trans (hμ_spec (γ ^ (q ^ (3 * (e * k)))) j)
    have hsub : ∑ l : Fin 3,
        ((μ γ l j) ^ (q ^ k) - μ (γ ^ (q ^ (3 * (e * k)))) l j) • b l = 0 := by
      simp only [Algebra.smul_def, map_sub, sub_mul, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr heq
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp b.linearIndependent _ hsub i)
  have hpartial_μ : ∀ n : ℕ,
      frobeniusPartialProd F K (μ β) n =
        μ (∏ i ∈ Finset.range n, β ^ (q ^ (3 * (e * i)))) := fun n ↦ by
    induction n with
    | zero => simp [frobeniusPartialProd]
    | succ n ih => rw [frobeniusPartialProd, ih, hμ_frob β n, Finset.prod_range_succ, map_mul]
  have hNM : frobeniusNormMatrix F K (μ β) = μ (α : L) := by
    rw [frobeniusNormMatrix, hpartial_μ t, hprod_sigma]
  have hisUnit_μ : ∀ z : L, z ≠ 0 → IsUnit (μ z).det := fun z hz ↦
    isUnit_iff_exists_inv.mpr ⟨(μ z⁻¹).det, by
      rw [← Matrix.det_mul, ← map_mul, mul_inv_cancel₀ hz, map_one, Matrix.det_one]⟩
  refine ⟨μ β, hisUnit_μ β hβ0, fun c₀ c₁ c₂ _ hc₂ ↦ ?_⟩
  have hpoly :
      algebraMap F K c₀ • (1 : Matrix (Fin 3) (Fin 3) K) +
        algebraMap F K c₁ • frobeniusNormMatrix F K (μ β) +
        algebraMap F K c₂ • frobeniusNormMatrix F K (μ β) ^ 2 =
      μ (algebraMap F L c₀ + algebraMap F L c₁ * (α : L) + algebraMap F L c₂ * (α : L) ^ 2) := by
    rw [hNM, map_add, map_add, map_mul, map_mul, map_pow]
    have hF : ∀ c : F, μ (algebraMap F L c) = algebraMap F K c • (1 : Matrix (Fin 3) (Fin 3) K) :=
      fun c ↦ by rw [IsScalarTower.algebraMap_apply F K L, AlgHom.commutes,
        Algebra.algebraMap_eq_smul_one]
    rw [hF c₀, hF c₁, hF c₂]; simp
  rw [hpoly]
  exact hisUnit_μ _ (quadratic_ne_zero_of_finrank_three hK₃ α.property hαF hc₂)

/-- For every finite field extension $K / F$, there exists an invertible $3 \times 3$ matrix
$M \in \mathrm{GL}_3(K)$ such that $c_0 I_3 + c_1 N(M) + c_2 N(M)^2 \in \mathrm{GL}_3(K)$ for all
$c_0, c_1, c_2 \in F$ with $c_0 \ne 0$ and $c_2 \ne 0$. -/
theorem exists_frobeniusNormMatrix_no_quadratic_factor (F K : Type*) [Field F] [Field K]
    [Algebra F K] [Finite K] :
    ∃ M : Matrix (Fin 3) (Fin 3) K, IsUnit M.det ∧
      ∀ c₀ c₁ c₂ : F, c₀ ≠ 0 → c₂ ≠ 0 →
        IsUnit (algebraMap F K c₀ • (1 : Matrix (Fin 3) (Fin 3) K) +
          algebraMap F K c₁ • frobeniusNormMatrix F K M +
          algebraMap F K c₂ • frobeniusNormMatrix F K M ^ 2).det := by
  by_cases h3 : 3 ∣ Module.finrank F K
  · exact exists_frobeniusNormMatrix_of_three_dvd F K h3
  · have hcop : Nat.Coprime 3 (Module.finrank F K) :=
      Nat.prime_three.coprime_iff_not_dvd.mpr h3
    obtain ⟨L, _, _, ι, hLcard⟩ := exists_cubic_extension_hom K
    let _ : Algebra K L := ι.toAlgebra
    let _ : Algebra F L := (ι.comp (algebraMap F K)).toAlgebra
    have : IsScalarTower F K L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have hKL : Module.finrank K L = 3 := by
      have hcard := Module.natCard_eq_pow_finrank (K := K) (V := L)
      rw [hLcard] at hcard
      exact (Nat.pow_right_injective (Finite.one_lt_card (α := K)) hcard).symm
    exact exists_frobeniusNormMatrix_of_coprime_aux F K L hKL hcop

/-! ### 5. Existence of Maximum and $(m + 2)$-Dimensional Scattered Planes in Even Degree -/

/-- For every finite field extension $E / F$ of even degree $m = [E : F]$, there exists a scattered
$F$-subspace $U \le E^3$ of dimension $3 (m / 2)$ (achieving the Blokhuis–Lavrauw bound in
$\mathbb{P}_E(E^3)$). -/
theorem exists_isScatteredLinearSet_three_mul_half_of_even (F E : Type*) [Field F] [Field E]
    [Algebra F E] [Finite E] (hm : Even (Module.finrank F E)) :
    ∃ U : Submodule F (Fin 3 → E),
      _root_.Projectivization.IsScatteredLinearSet E U ∧
        Module.finrank F U = 3 * (Module.finrank F E / 2) := by
  let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  obtain ⟨t, ht_eq⟩ := hm
  have hm_eq : Module.finrank F E = 2 * t := by omega
  have ht_pos : 0 < t := by have : 0 < Module.finrank F E := Module.finrank_pos; omega
  let K : IntermediateField F E := IntermediateField.frobeniusPow F E t
  have hFK : Module.finrank F K = t :=
    IntermediateField.finrank_frobeniusPow_of_dvd (K := F) (L := E) ⟨2, by omega⟩
  have hEK : Module.finrank K E = 2 := by
    have hmul := Module.finrank_mul_finrank F K E
    rw [hFK, hm_eq] at hmul
    exact Nat.eq_of_mul_eq_mul_left ht_pos (by linarith)
  have hKtop : K ≠ ⊤ := fun htop ↦ by
    have h1 : Module.finrank (⊤ : IntermediateField F E) E = 1 := by
      have hmul := Module.finrank_mul_finrank F (⊤ : IntermediateField F E) E
      rw [IntermediateField.finrank_top'] at hmul
      exact Nat.eq_of_mul_eq_mul_left (Module.finrank_pos (R := F) (M := E)) (by linarith)
    rw [htop] at hEK; omega
  obtain ⟨ξ, hξ⟩ : ∃ ξ : E, ξ ∉ K := by
    by_contra h; push Not at h; exact hKtop (top_unique fun x _ ↦ h x)
  obtain ⟨M, hM, hN⟩ := exists_frobeniusNormMatrix_no_quadratic_factor F K
  refine ⟨evenDegreeScatteredSubmodule K ξ M,
    isScatteredLinearSet_evenDegreeScatteredSubmodule K hEK hξ hM hN, ?_⟩
  rw [finrank_evenDegreeScatteredSubmodule K hξ M, hFK, hm_eq, Nat.mul_div_right _ (by omega)]

/-- For every finite field extension $E / F$ of even degree $m = [E : F] \ge 4$, there exists a
$1$-scattered $F$-subspace $U \le E^3$ of dimension $m + 2$. -/
theorem exists_isHScattered_one_finrank_add_two_of_even (F E : Type*) [Field F] [Field E]
    [Algebra F E] [Finite E] (hm4 : 4 ≤ Module.finrank F E) (hm : Even (Module.finrank F E)) :
    ∃ U : Submodule F (Fin 3 → E),
      _root_.Projectivization.IsHScattered E 1 U ∧
        Module.finrank F U = Module.finrank F E + 2 := by
  let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  obtain ⟨U₀, hU₀_scat, hU₀_dim⟩ := exists_isScatteredLinearSet_three_mul_half_of_even F E hm
  have hle_dim : Module.finrank F E + 2 ≤ Module.finrank F U₀ := by
    rw [hU₀_dim]; obtain ⟨t, ht⟩ := hm; omega
  obtain ⟨U, hUU₀, hU_dim⟩ := Submodule.exists_le_and_finrank_eq U₀ hle_dim
  have hU_scat : _root_.Projectivization.IsScatteredLinearSet E U := hU₀_scat.mono hUU₀
  refine ⟨U, (_root_.Projectivization.isHScattered_one_iff_isScatteredLinearSet).mpr ⟨?_, hU_scat⟩,
    hU_dim⟩
  set W : Submodule E (Fin 3 → E) := Submodule.span E (U : Set (Fin 3 → E))
  have hW_le3 : Module.finrank E W ≤ 3 :=
    (Submodule.finrank_le W).trans_eq (Module.finrank_fin_fun E)
  by_contra hW_ne
  have hW_le2 : Module.finrank E W ≤ 2 := by
    have hlt : Module.finrank E W < 3 :=
      lt_of_le_of_ne hW_le3 fun h3 ↦ hW_ne
        (Submodule.eq_top_of_finrank_eq (by rw [h3, Module.finrank_fin_fun]))
    omega
  let U' : Submodule F (W.restrictScalars F) := U.comap (W.restrictScalars F).subtype
  have hU'_map : U'.map (W.restrictScalars F).subtype = U :=
    Submodule.map_comap_eq_self (by
      rw [Submodule.range_subtype]
      intro x hx; exact Submodule.subset_span hx)
  have hU'_dim : Module.finrank F U' = Module.finrank F E + 2 := by
    rw [← Submodule.finrank_map_subtype_eq (W.restrictScalars F) U', hU'_map, hU_dim]
  have hU'_scat : _root_.Projectivization.IsScatteredLinearSet E (U' : Submodule F W) := by
    intro P
    induction P using _root_.Projectivization.ind with | h w hw =>
    have hw0 : (w : Fin 3 → E) ≠ 0 := fun h ↦ hw (Subtype.ext h)
    rw [_root_.Projectivization.linearSetWeight_mk]
    have hQ := hU_scat (_root_.Projectivization.mk E (w : Fin 3 → E) hw0)
    rw [_root_.Projectivization.linearSetWeight_mk] at hQ
    let f : ↥(((E ∙ w).restrictScalars F) ⊓ (U' : Submodule F W)) →ₗ[F]
        ↥(((E ∙ (w : Fin 3 → E)).restrictScalars F) ⊓ U) :=
      { toFun := fun ⟨x, hxP, hxU'⟩ ↦
          ⟨(x : Fin 3 → E), by
            obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hxP
            exact Submodule.mem_span_singleton.mpr ⟨c, congrArg Subtype.val hc⟩, hxU'⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hf_inj : Function.Injective f := fun ⟨x₁, _⟩ ⟨x₂, _⟩ h ↦
      Subtype.ext (Subtype.ext (congrArg
        (fun z : ↥(((E ∙ (w : Fin 3 → E)).restrictScalars F) ⊓ U) ↦ (z : Fin 3 → E)) h))
    exact (LinearMap.finrank_le_finrank_of_injective hf_inj).trans hQ
  have hBL := hU'_scat.two_mul_finrank_le (by omega : 2 ≤ Module.finrank F E)
  rw [hU'_dim] at hBL
  change 2 * (Module.finrank F E + 2) ≤ Module.finrank F E * Module.finrank E W at hBL
  have h2 : Module.finrank F E * Module.finrank E W ≤ Module.finrank F E * 2 :=
    Nat.mul_le_mul_left _ hW_le2
  omega

end PaperLib.Projectivization

end

/-! ### 6. Concrete Instantiation Witness -/

section ConcreteWitness

private example :
    ∃ U : Submodule (ZMod 2) (Fin 3 → GaloisField 2 4),
      _root_.Projectivization.IsHScattered (GaloisField 2 4) 1 U ∧
        Module.finrank (ZMod 2) U = 6 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfin : Module.finrank (ZMod 2) (GaloisField 2 4) = 4 :=
    GaloisField.finrank 2 (by norm_num)
  obtain ⟨U, hU, hdim⟩ :=
    PaperLib.Projectivization.exists_isHScattered_one_finrank_add_two_of_even
      (ZMod 2) (GaloisField 2 4) (by rw [hfin]) (by rw [hfin]; exact ⟨2, rfl⟩)
  exact ⟨U, hU, by rw [hdim, hfin]⟩

end ConcreteWitness
