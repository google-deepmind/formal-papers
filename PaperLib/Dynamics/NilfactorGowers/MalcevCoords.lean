module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Polynomial.Eval.SMul

/-!
# Coordinate Baker–Campbell–Hausdorff Calculus and Malcev Coordinates

Pure-algebraic coordinate model for nilpotent Lie groups with strictly upper-triangular
structure constants $c_{i,j}^r$ ($c_{i,j}^r = 0$ for $r \le \max(i, j)$):

* `QuotientGroup.integratePoly`, `QuotientGroup.adCoord`, `QuotientGroup.adPoly`,
  `QuotientGroup.iterAdPoly`, `QuotientGroup.bchPolyAux`, `QuotientGroup.bchPoly`,
  `QuotientGroup.bchCoord`: exact polynomial ODE solver for the global Baker–Campbell–Hausdorff
  law over any commutative $\mathbb{R}$-algebra $A$, with uniqueness (`bchPoly_unique`),
  functoriality under bracket-preserving linear maps (`bchCoord_linear_map`), and rescaling
  (`bchCoord_smul_scale`).
* `QuotientGroup.malcevToExp`, `QuotientGroup.expToMalcev`, `QuotientGroup.malcevMul`,
  `QuotientGroup.malcevInv`: polynomial conversion between second-kind and first-kind Malcev
  coordinates and second-kind group laws with exact strictly lower-triangular remainders.
-/

@[expose] public section

namespace QuotientGroup

/-! ### Section 1: Polynomial Antiderivative and Generalized BCH Calculus -/

/-- Formal polynomial antiderivative with constant term $0$ over any commutative
$\mathbb{R}$-algebra $A$. -/
noncomputable def integratePoly {A : Type*} [CommRing A] [Algebra ℝ A]
    (p : Polynomial A) : Polynomial A :=
  p.sum fun k a ↦
    Polynomial.C (algebraMap ℝ A ((k + 1 : ℝ)⁻¹) * a) * Polynomial.X ^ (k + 1)

lemma integratePoly_def {A : Type*} [CommRing A] [Algebra ℝ A] (p : Polynomial A) :
    integratePoly p = p.sum fun k a ↦
      Polynomial.C (algebraMap ℝ A ((k + 1 : ℝ)⁻¹) * a) * Polynomial.X ^ (k + 1) := rfl

@[simp] theorem integratePoly_zero {A : Type*} [CommRing A] [Algebra ℝ A] :
    integratePoly (0 : Polynomial A) = 0 := by
  simp [integratePoly_def]

private lemma eval_map_algHom {A B : Type*} [CommRing A] [Algebra ℝ A]
    [CommRing B] [Algebra ℝ B] (φ : A →ₐ[ℝ] B) (p : Polynomial A) (a : A) :
    (p.map φ.toRingHom).eval (φ a) = φ (p.eval a) := by
  rw [Polynomial.eval_map]
  have h := (Polynomial.hom_eval₂ p (RingHom.id A) φ.toRingHom a).symm
  have hcomp : φ.toRingHom.comp (RingHom.id A) = φ.toRingHom := RingHom.comp_id _
  rw [hcomp] at h
  exact h

private lemma eval_finset_sum {ι A : Type*} [CommRing A] (s : Finset ι)
    (f : ι → Polynomial A) (a : A) :
    (∑ i ∈ s, f i).eval a = ∑ i ∈ s, (f i).eval a :=
  map_sum (Polynomial.evalRingHom a) f s

@[simp] theorem coeff_integratePoly_zero {A : Type*} [CommRing A] [Algebra ℝ A]
    (p : Polynomial A) : (integratePoly p).coeff 0 = 0 := by
  rw [integratePoly_def, Polynomial.sum_def, ← Polynomial.lcoeff_apply, map_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  simp

@[simp] theorem coeff_integratePoly_succ {A : Type*} [CommRing A] [Algebra ℝ A]
    (p : Polynomial A) (k : ℕ) :
    (integratePoly p).coeff (k + 1) = algebraMap ℝ A ((k + 1 : ℝ)⁻¹) * p.coeff k := by
  rw [integratePoly_def, Polynomial.sum_def, ← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow, Nat.succ_inj]
  by_cases hk : k ∈ p.support
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [hjk.symm]
    · intro h; exact absurd hk h
  · have hp0 : p.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
    rw [hp0, mul_zero]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjk : k ≠ j := fun h ↦ hk (h ▸ hj)
    simp [hjk]

@[simp] theorem integratePoly_eval_zero {A : Type*} [CommRing A] [Algebra ℝ A]
    (p : Polynomial A) : (integratePoly p).eval 0 = 0 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_integratePoly_zero]

@[simp] theorem derivative_integratePoly {A : Type*} [CommRing A] [Algebra ℝ A]
    (p : Polynomial A) : (integratePoly p).derivative = p := by
  ext k
  rw [Polynomial.coeff_derivative, coeff_integratePoly_succ]
  have hnat : ((k : A) + 1) = algebraMap ℝ A ((k : ℝ) + 1) := by simp
  rw [hnat, mul_right_comm, ← map_mul, inv_mul_cancel₀ (by positivity), map_one, one_mul]

/-- Uniqueness of solutions to the polynomial initial-value problem $p(0) = q(0)$,
$p' = q'$ over a commutative $\mathbb{R}$-algebra. -/
theorem poly_eq_of_eval_zero_eq_of_derivative_eq {A : Type*} [CommRing A] [Algebra ℝ A]
    {p q : Polynomial A} (h0 : p.eval 0 = q.eval 0) (hd : p.derivative = q.derivative) :
    p = q := by
  ext k
  cases k with
  | zero => simpa only [← Polynomial.coeff_zero_eq_eval_zero] using h0
  | succ k =>
    have hc : p.coeff (k + 1) * ((k : A) + 1) = q.coeff (k + 1) * ((k : A) + 1) := by
      simpa only [Polynomial.coeff_derivative] using congrArg (fun r ↦ r.coeff k) hd
    have hnat : ((k : A) + 1) = algebraMap ℝ A ((k : ℝ) + 1) := by simp
    have hmul := congrArg (fun x ↦ x * algebraMap ℝ A (((k : ℝ) + 1)⁻¹)) hc
    have hinv : ((k : ℝ) + 1) * ((k : ℝ) + 1)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
    rw [hnat, mul_assoc, mul_assoc, ← map_mul, hinv, map_one, mul_one, mul_one] at hmul
    exact hmul

theorem integratePoly_add {A : Type*} [CommRing A] [Algebra ℝ A] (p q : Polynomial A) :
    integratePoly (p + q) = integratePoly p + integratePoly q :=
  poly_eq_of_eval_zero_eq_of_derivative_eq (by simp) (by simp)

theorem integratePoly_sub {A : Type*} [CommRing A] [Algebra ℝ A] (p q : Polynomial A) :
    integratePoly (p - q) = integratePoly p - integratePoly q :=
  poly_eq_of_eval_zero_eq_of_derivative_eq (by simp) (by simp)

theorem integratePoly_C_mul {A : Type*} [CommRing A] [Algebra ℝ A]
    (a : A) (p : Polynomial A) :
    integratePoly (Polynomial.C a * p) = Polynomial.C a * integratePoly p :=
  poly_eq_of_eval_zero_eq_of_derivative_eq (by simp) (by simp)

@[simp] theorem integratePoly_C {A : Type*} [CommRing A] [Algebra ℝ A] (a : A) :
    integratePoly (Polynomial.C a) = Polynomial.C a * Polynomial.X :=
  poly_eq_of_eval_zero_eq_of_derivative_eq (by simp) (by simp)

theorem map_integratePoly {A B : Type*} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    (φ : A →ₐ[ℝ] B) (p : Polynomial A) :
    (integratePoly p).map φ.toRingHom = integratePoly (p.map φ.toRingHom) := by
  ext k
  cases k with
  | zero => simp
  | succ k =>
    rw [Polynomial.coeff_map, coeff_integratePoly_succ, coeff_integratePoly_succ,
      Polynomial.coeff_map, map_mul]
    exact congrArg (· * φ (p.coeff k)) (φ.commutes _)

theorem natDegree_integratePoly_le {A : Type*} [CommRing A] [Algebra ℝ A] (p : Polynomial A) :
    (integratePoly p).natDegree ≤ p.natDegree + 1 := by
  rw [Polynomial.natDegree_le_iff_degree_le, Polynomial.degree_le_iff_coeff_zero]
  intro k hk
  have hk' : p.natDegree + 1 < k := by exact_mod_cast hk
  cases k with
  | zero => exact coeff_integratePoly_zero p
  | succ k =>
    rw [coeff_integratePoly_succ, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]

/-- Coordinate Lie bracket $[u, v]_r = \sum_{i,j} c_{i,j}^r u_i v_j$ over an
$\mathbb{R}$-algebra $A$. -/
def adCoord {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    (c : Fin d → Fin d → Fin d → ℝ) (u v : Fin d → A) : Fin d → A :=
  fun r ↦ ∑ i : Fin d, ∑ j : Fin d, algebraMap ℝ A (c i j r) * u i * v j

lemma adCoord_def {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    (c : Fin d → Fin d → Fin d → ℝ) (u v : Fin d → A) (r : Fin d) :
    adCoord c u v r = ∑ i : Fin d, ∑ j : Fin d, algebraMap ℝ A (c i j r) * u i * v j := rfl

@[simp] theorem adCoord_zero_left {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    (c : Fin d → Fin d → Fin d → ℝ) (v : Fin d → A) : adCoord c 0 v = 0 := by
  ext r; simp [adCoord_def]

@[simp] theorem adCoord_zero_right {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    (c : Fin d → Fin d → Fin d → ℝ) (u : Fin d → A) : adCoord c u 0 = 0 := by
  ext r; simp [adCoord_def]

/-- Polynomial-valued coordinate Lie bracket on `Fin d → Polynomial A`. -/
noncomputable def adPoly {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    (c : Fin d → Fin d → Fin d → ℝ) (U V : Fin d → Polynomial A) : Fin d → Polynomial A :=
  fun r ↦ ∑ i : Fin d, ∑ j : Fin d, Polynomial.C (algebraMap ℝ A (c i j r)) * U i * V j

lemma adPoly_def {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    (c : Fin d → Fin d → Fin d → ℝ) (U V : Fin d → Polynomial A) (r : Fin d) :
    adPoly c U V r =
      ∑ i : Fin d, ∑ j : Fin d, Polynomial.C (algebraMap ℝ A (c i j r)) * U i * V j := rfl

@[simp] theorem adPoly_zero_left {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    (c : Fin d → Fin d → Fin d → ℝ) (V : Fin d → Polynomial A) : adPoly c 0 V = 0 := by
  ext r; simp [adPoly_def]

@[simp] theorem adPoly_zero_right {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    (c : Fin d → Fin d → Fin d → ℝ) (U : Fin d → Polynomial A) : adPoly c U 0 = 0 := by
  ext r; simp [adPoly_def]

/-- Iterated polynomial adjoint operator $\mathrm{ad}(U)^k(V)$. -/
noncomputable def iterAdPoly {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    (c : Fin d → Fin d → Fin d → ℝ) (U : Fin d → Polynomial A) :
    ℕ → (Fin d → Polynomial A) → (Fin d → Polynomial A)
  | 0, V => V
  | k + 1, V => adPoly c U (iterAdPoly c U k V)

@[simp] theorem iterAdPoly_zero {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    (c : Fin d → Fin d → Fin d → ℝ) (U V : Fin d → Polynomial A) :
    iterAdPoly c U 0 V = V := rfl

@[simp] theorem iterAdPoly_succ {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    (c : Fin d → Fin d → Fin d → ℝ) (U : Fin d → Polynomial A) (k : ℕ)
    (V : Fin d → Polynomial A) :
    iterAdPoly c U (k + 1) V = adPoly c U (iterAdPoly c U k V) := rfl

@[simp] theorem iterAdPoly_zero_right {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    (c : Fin d → Fin d → Fin d → ℝ) (U : Fin d → Polynomial A) (k : ℕ) :
    iterAdPoly c U k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterAdPoly_succ, ih, adPoly_zero_right]

theorem eval_adPoly {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    (c : Fin d → Fin d → Fin d → ℝ) (U V : Fin d → Polynomial A) (t : A) (r : Fin d) :
    (adPoly c U V r).eval t =
      adCoord c (fun i ↦ (U i).eval t) (fun j ↦ (V j).eval t) r := by
  simp only [adPoly_def, adCoord_def, eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C]

theorem eval_iterAdPoly {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    (c : Fin d → Fin d → Fin d → ℝ) (U V : Fin d → Polynomial A) (k : ℕ) (t : A) (r : Fin d) :
    (iterAdPoly c U k V r).eval t =
      (adCoord c (fun i ↦ (U i).eval t))^[k] (fun j ↦ (V j).eval t) r := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    rw [iterAdPoly_succ, eval_adPoly, Function.iterate_succ_apply']
    have hfn : (fun j ↦ (iterAdPoly c U k V j).eval t) =
        (adCoord c (fun i ↦ (U i).eval t))^[k] (fun j ↦ (V j).eval t) := funext ih
    rw [hfn]

theorem map_adPoly {d : ℕ} {A B : Type*} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    (φ : A →ₐ[ℝ] B) (c : Fin d → Fin d → Fin d → ℝ) (U V : Fin d → Polynomial A) (r : Fin d) :
    (adPoly c U V r).map φ.toRingHom =
      adPoly c (fun i ↦ (U i).map φ.toRingHom) (fun j ↦ (V j).map φ.toRingHom) r := by
  simp only [adPoly_def, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show φ.toRingHom (algebraMap ℝ A (c i j r)) = algebraMap ℝ B (c i j r) from φ.commutes _]

theorem map_iterAdPoly {d : ℕ} {A B : Type*} [CommRing A] [Algebra ℝ A]
    [CommRing B] [Algebra ℝ B] (φ : A →ₐ[ℝ] B) (c : Fin d → Fin d → Fin d → ℝ)
    (U V : Fin d → Polynomial A) (k : ℕ) (r : Fin d) :
    (iterAdPoly c U k V r).map φ.toRingHom =
      iterAdPoly c (fun i ↦ (U i).map φ.toRingHom) k (fun j ↦ (V j).map φ.toRingHom) r := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    rw [iterAdPoly_succ, iterAdPoly_succ, map_adPoly]
    have hfn : (fun j ↦ (iterAdPoly c U k V j).map φ.toRingHom) =
        iterAdPoly c (fun i ↦ (U i).map φ.toRingHom) k (fun j ↦ (V j).map φ.toRingHom) :=
      funext ih
    rw [hfn]

theorem adPoly_congr_lt {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    {c : Fin d → Fin d → Fin d → ℝ} (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0)
    {U₁ U₂ V₁ V₂ : Fin d → Polynomial A} {r : Fin d}
    (hU : ∀ i : Fin d, i.val < r.val → U₁ i = U₂ i) (hV : ∀ j : Fin d, j.val < r.val →
      V₁ j = V₂ j) :
    adPoly c U₁ V₁ r = adPoly c U₂ V₂ r := by
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : r ≤ max i j
  · simp [hstrict i j r hij]
  · have hlt : max i j < r := not_le.mp hij
    rw [hU i (lt_of_le_of_lt (le_max_left i j) hlt),
      hV j (lt_of_le_of_lt (le_max_right i j) hlt)]

theorem iterAdPoly_congr_lt {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    {c : Fin d → Fin d → Fin d → ℝ} (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0)
    {U₁ U₂ V₁ V₂ : Fin d → Polynomial A} :
    ∀ {k : ℕ}, 1 ≤ k → ∀ {r : Fin d},
      (∀ i : Fin d, i.val < r.val → U₁ i = U₂ i) →
      (∀ j : Fin d, j.val < r.val → V₁ j = V₂ j) →
      iterAdPoly c U₁ k V₁ r = iterAdPoly c U₂ k V₂ r
  | 0, hk, _, _, _ => by omega
  | 1, _, r, hU, hV => adPoly_congr_lt hstrict hU hV
  | k + 2, _, r, hU, hV => by
    rw [iterAdPoly_succ, iterAdPoly_succ]
    refine adPoly_congr_lt hstrict hU fun j hj ↦ ?_
    exact iterAdPoly_congr_lt hstrict (by omega : 1 ≤ k + 1)
      (fun i hi ↦ hU i (lt_trans hi hj)) (fun i hi ↦ hV i (lt_trans hi hj))

theorem iterAdPoly_eq_zero_of_lt {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    {c : Fin d → Fin d → Fin d → ℝ} (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0)
    (U : Fin d → Polynomial A) :
    ∀ (k m : ℕ) (V : Fin d → Polynomial A),
      (∀ i : Fin d, i.val < m → V i = 0) →
      ∀ r : Fin d, r.val < m + k → iterAdPoly c U k V r = 0
  | 0, m, V, hV, r, hr => hV r (by omega)
  | k + 1, m, V, hV, r, hr => by
    rw [iterAdPoly_succ, adPoly_def]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hij : r ≤ max i j
    · simp [hstrict i j r hij]
    · have hj : j.val < r.val := lt_of_le_of_lt (le_max_right i j) (not_le.mp hij)
      rw [iterAdPoly_eq_zero_of_lt hstrict U k m V hV j (by omega), mul_zero]

theorem iterAdPoly_eq_zero_of_ge_dim {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    {c : Fin d → Fin d → Fin d → ℝ} (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0)
    (U V : Fin d → Polynomial A) {k : ℕ} (hk : d ≤ k) :
    iterAdPoly c U k V = 0 :=
  funext fun r ↦ iterAdPoly_eq_zero_of_lt hstrict U k 0 V (fun i hi ↦ by omega) r (by omega)

theorem iterAdCoord_eq_zero_of_ge_dim {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    {c : Fin d → Fin d → Fin d → ℝ} (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0)
    (u v : Fin d → A) {k : ℕ} (hk : d ≤ k) :
    (adCoord c u)^[k] v = 0 := by
  ext r
  have h := eval_iterAdPoly c (fun i ↦ Polynomial.C (u i)) (fun j ↦ Polynomial.C (v j)) k 0 r
  rw [iterAdPoly_eq_zero_of_ge_dim hstrict _ _ hk] at h
  simpa using h.symm

theorem adPoly_smul_self_eq_zero {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    {c : Fin d → Fin d → Fin d → ℝ} (hskew : ∀ i j r : Fin d, c i j r = -c j i r)
    (p q : Polynomial A) (v : Fin d → A) :
    adPoly c (fun i ↦ p * Polynomial.C (v i)) (fun j ↦ q * Polynomial.C (v j)) = 0 := by
  refine funext fun r ↦ ?_
  rw [adPoly_def, Pi.zero_apply]
  set S : Polynomial A := ∑ i : Fin d, ∑ j : Fin d,
    Polynomial.C (algebraMap ℝ A (c i j r)) * (p * Polynomial.C (v i)) *
      (q * Polynomial.C (v j))
  have hswap : S = -S := by
    dsimp only [S]
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hskew i j r, map_neg, map_neg]; ring
  have h2 : Polynomial.C (algebraMap ℝ A (2 : ℝ)) * S = 0 := by
    have h2' : Polynomial.C (algebraMap ℝ A (2 : ℝ)) = (1 : Polynomial A) + 1 := by
      have : (2 : ℝ) = 1 + 1 := by norm_num
      rw [this, map_add, map_one, map_add, map_one]
    rw [h2', add_mul, one_mul]
    conv_lhs => rhs; rw [hswap]
    exact add_neg_cancel S
  have hinv := congrArg (fun x ↦ Polynomial.C (algebraMap ℝ A ((2 : ℝ)⁻¹)) * x) h2
  simp only [mul_zero, ← mul_assoc, ← map_mul] at hinv
  have h1 : (2 : ℝ)⁻¹ * (2 : ℝ) = 1 := by norm_num
  rw [h1, map_one, map_one, one_mul] at hinv
  exact hinv

/-- Structural-recursion auxiliary polynomial for the BCH ODE $Z(0) = x$,
$\frac{1 - e^{-\mathrm{ad}(Z)}}{\mathrm{ad}(Z)}(Z') = y$. -/
noncomputable def bchPolyAux {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    (c : Fin d → Fin d → Fin d → ℝ) (x y : Fin d → A) :
    ℕ → (Fin d → Polynomial A)
  | 0 => 0
  | m + 1 =>
    let prev := bchPolyAux c x y m
    let prev' := fun j ↦ (prev j).derivative
    fun r ↦ if r.val < m then prev r
      else if r.val = m then
        Polynomial.C (x r) + integratePoly (Polynomial.C (y r) -
          ∑ k ∈ Finset.Ico 1 d,
            Polynomial.C (algebraMap ℝ A ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ))) *
              iterAdPoly c prev k prev' r)
      else 0

@[simp] theorem bchPolyAux_zero {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    (c : Fin d → Fin d → Fin d → ℝ) (x y : Fin d → A) :
    bchPolyAux c x y 0 = 0 := rfl

theorem bchPolyAux_succ {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    (c : Fin d → Fin d → Fin d → ℝ) (x y : Fin d → A) (m : ℕ) (r : Fin d) :
    bchPolyAux c x y (m + 1) r =
      if r.val < m then bchPolyAux c x y m r
      else if r.val = m then
        Polynomial.C (x r) + integratePoly (Polynomial.C (y r) -
          ∑ k ∈ Finset.Ico 1 d,
            Polynomial.C (algebraMap ℝ A ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ))) *
              iterAdPoly c (bchPolyAux c x y m) k
                (fun j ↦ (bchPolyAux c x y m j).derivative) r)
      else 0 := rfl

/-- Exact BCH curve $t \mapsto Z(t)$ solving $\exp(Z(t)) = \exp(x)\exp(t y)$ in coordinates. -/
noncomputable def bchPoly {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    (c : Fin d → Fin d → Fin d → ℝ) (x y : Fin d → A) : Fin d → Polynomial A :=
  bchPolyAux c x y d

/-- Coordinate Baker–Campbell–Hausdorff multiplication $x *_{\mathrm{BCH}} y = Z(1)$. -/
noncomputable def bchCoord {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    (c : Fin d → Fin d → Fin d → ℝ) (x y : Fin d → A) : Fin d → A :=
  fun r ↦ (bchPoly c x y r).eval 1

lemma bchPoly_def {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    (c : Fin d → Fin d → Fin d → ℝ) (x y : Fin d → A) :
    bchPoly c x y = bchPolyAux c x y d := rfl

lemma bchCoord_def {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    (c : Fin d → Fin d → Fin d → ℝ) (x y : Fin d → A) (r : Fin d) :
    bchCoord c x y r = (bchPoly c x y r).eval 1 := rfl

theorem bchPolyAux_eq_of_lt {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    (c : Fin d → Fin d → Fin d → ℝ) (x y : Fin d → A) :
    ∀ {m n : ℕ} {r : Fin d}, r.val < m → m ≤ n →
      bchPolyAux c x y n r = bchPolyAux c x y m r
  | m, n, r, hrm, hmn => by
    induction n with
    | zero => omega
    | succ n ih =>
      rcases eq_or_lt_of_le hmn with rfl | hlt
      · rfl
      · have hmle : m ≤ n := Nat.lt_succ_iff.mp hlt
        simp only [bchPolyAux, lt_of_lt_of_le hrm hmle, ↓reduceIte]
        exact ih hmle

theorem bchPoly_eq_bchPolyAux {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    (c : Fin d → Fin d → Fin d → ℝ) (x y : Fin d → A) (r : Fin d) :
    bchPoly c x y r = bchPolyAux c x y (r.val + 1) r :=
  bchPolyAux_eq_of_lt c x y (Nat.lt_succ_self r.val) r.isLt

@[simp] theorem bchPoly_eval_zero {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    (c : Fin d → Fin d → Fin d → ℝ) (x y : Fin d → A) (r : Fin d) :
    (bchPoly c x y r).eval 0 = x r := by
  rw [bchPoly_eq_bchPolyAux, bchPolyAux]
  simp

theorem bchPoly_derivative {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    {c : Fin d → Fin d → Fin d → ℝ} (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0)
    (x y : Fin d → A) (r : Fin d) :
    (bchPoly c x y r).derivative = Polynomial.C (y r) -
      ∑ k ∈ Finset.Ico 1 d,
        Polynomial.C (algebraMap ℝ A ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ))) *
          iterAdPoly c (bchPoly c x y) k (fun j ↦ (bchPoly c x y j).derivative) r := by
  rw [bchPoly_eq_bchPolyAux c x y r]
  simp only [bchPolyAux, lt_self_iff_false, ↓reduceIte, Polynomial.derivative_add,
    Polynomial.derivative_C, zero_add, derivative_integratePoly]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  congr 1
  refine iterAdPoly_congr_lt hstrict (Finset.mem_Ico.mp hk).1
    (fun i hi ↦ (bchPolyAux_eq_of_lt c x y hi r.isLt.le).symm)
    (fun j hj ↦ congrArg Polynomial.derivative (bchPolyAux_eq_of_lt c x y hj r.isLt.le).symm)

/-- Differential equation satisfied by `bchPoly c x y`:
$\sum_{k=0}^{d-1} \frac{(-1)^k}{(k+1)!} \mathrm{ad}(Z)^k(Z') = y$. -/
theorem bchPoly_ode {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    {c : Fin d → Fin d → Fin d → ℝ} (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0)
    (x y : Fin d → A) (r : Fin d) :
    ∑ k ∈ Finset.range d,
        Polynomial.C (algebraMap ℝ A ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ))) *
          iterAdPoly c (bchPoly c x y) k (fun j ↦ (bchPoly c x y j).derivative) r =
      Polynomial.C (y r) := by
  have hd : 1 ≤ d := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 r))
  have hsplit : Finset.range d = insert 0 (Finset.Ico 1 d) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  simp only [pow_zero, zero_add, Nat.factorial_one, Nat.cast_one, div_one, map_one, one_mul,
    iterAdPoly_zero]
  rw [bchPoly_derivative hstrict x y r]
  ring

/-- Uniqueness of polynomial solutions to the BCH differential equation. -/
theorem bchPoly_unique {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    {c : Fin d → Fin d → Fin d → ℝ} (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0)
    {x y : Fin d → A} {W : Fin d → Polynomial A}
    (h0 : ∀ r : Fin d, (W r).eval 0 = x r)
    (hode : ∀ r : Fin d,
      ∑ k ∈ Finset.range d,
          Polynomial.C (algebraMap ℝ A ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ))) *
            iterAdPoly c W k (fun j ↦ (W j).derivative) r = Polynomial.C (y r)) :
    W = bchPoly c x y := by
  have hstep : ∀ n : ℕ, ∀ r : Fin d, r.val < n → W r = bchPoly c x y r := by
    intro n
    induction n with
    | zero => intro r hr; omega
    | succ n ih =>
      intro r hr
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hr) with hlt | heq
      · exact ih r hlt
      · refine poly_eq_of_eval_zero_eq_of_derivative_eq (by rw [h0, bchPoly_eval_zero]) ?_
        have h1 := hode r
        have h2 := bchPoly_ode hstrict x y r
        have hsplit : Finset.range d = insert 0 (Finset.Ico 1 d) := by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
          have : 0 < d := lt_of_le_of_lt (Nat.zero_le _) r.isLt
          omega
        rw [hsplit, Finset.sum_insert (by simp)] at h1 h2
        simp only [pow_zero, zero_add, Nat.factorial_one, Nat.cast_one, div_one, map_one,
          one_mul, iterAdPoly_zero] at h1 h2
        have htail : (∑ k ∈ Finset.Ico 1 d,
            Polynomial.C (algebraMap ℝ A ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ))) *
              iterAdPoly c W k (fun j ↦ (W j).derivative) r) =
            ∑ k ∈ Finset.Ico 1 d,
              Polynomial.C (algebraMap ℝ A ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ))) *
                iterAdPoly c (bchPoly c x y) k (fun j ↦ (bchPoly c x y j).derivative) r := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          congr 1
          refine iterAdPoly_congr_lt hstrict (Finset.mem_Ico.mp hk).1
            (fun i hi ↦ ih i (by omega))
            (fun j hj ↦ congrArg Polynomial.derivative (ih j (by omega)))
        rw [htail] at h1
        exact add_right_cancel (h1.trans h2.symm)
  exact funext fun r ↦ hstep d r r.isLt

theorem map_bchPoly {d : ℕ} {A B : Type*} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    (φ : A →ₐ[ℝ] B) {c : Fin d → Fin d → Fin d → ℝ}
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0) (x y : Fin d → A) :
    (fun r ↦ (bchPoly c x y r).map φ.toRingHom) = bchPoly c (φ ∘ x) (φ ∘ y) := by
  refine bchPoly_unique hstrict (fun r ↦ ?_) (fun r ↦ ?_)
  · have h0 := eval_map_algHom φ (bchPoly c x y r) 0
    rw [map_zero, bchPoly_eval_zero] at h0
    exact h0
  · have hode := congrArg (Polynomial.map φ.toRingHom) (bchPoly_ode hstrict x y r)
    rw [Polynomial.map_sum, Polynomial.map_C] at hode
    refine Eq.trans ?_ hode
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.map_mul, Polynomial.map_C,
      show φ.toRingHom (algebraMap ℝ A _) = algebraMap ℝ B _ from φ.commutes _, map_iterAdPoly]
    congr 1
    have hd : (fun j ↦ ((bchPoly c x y j).derivative).map φ.toRingHom) =
        fun j ↦ ((bchPoly c x y j).map φ.toRingHom).derivative := funext fun j ↦
      (Polynomial.derivative_map (bchPoly c x y j) φ.toRingHom).symm
    rw [hd]

theorem map_bchCoord {d : ℕ} {A B : Type*} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    (φ : A →ₐ[ℝ] B) {c : Fin d → Fin d → Fin d → ℝ}
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0) (x y : Fin d → A) (r : Fin d) :
    φ (bchCoord c x y r) = bchCoord c (φ ∘ x) (φ ∘ y) r := by
  rw [bchCoord_def, bchCoord_def]
  have h := congrFun (map_bchPoly φ hstrict x y) r
  have h1 := eval_map_algHom φ (bchPoly c x y r) 1
  rw [map_one, h] at h1
  exact h1.symm

/-- Time rescaling of `bchPoly`: $Z_{x, y}(s t) = Z_{x, s y}(t)$. -/
theorem bchPoly_comp_C_mul_X {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    {c : Fin d → Fin d → Fin d → ℝ} (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0)
    (x y : Fin d → A) (s : A) :
    (fun r ↦ (bchPoly c x y r).comp (Polynomial.C s * Polynomial.X)) =
      bchPoly c x (fun r ↦ s * y r) := by
  set q : Polynomial A := Polynomial.C s * Polynomial.X
  have hq_der : q.derivative = Polynomial.C s := by simp [q]
  have hder (p : Polynomial A) : (p.comp q).derivative = Polynomial.C s * p.derivative.comp q := by
    rw [Polynomial.derivative_comp, hq_der, mul_comm]
  have had (U V : Fin d → Polynomial A) (r : Fin d) :
      adPoly c (fun i ↦ (U i).comp q) (fun j ↦ Polynomial.C s * (V j).comp q) r =
        Polynomial.C s * (adPoly c U V r).comp q := by
    rw [adPoly_def, adPoly_def, Polynomial.sum_comp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.sum_comp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Polynomial.mul_comp, Polynomial.C_comp]; ring
  have hiter (U V : Fin d → Polynomial A) (k : ℕ) (r : Fin d) :
      iterAdPoly c (fun i ↦ (U i).comp q) k (fun j ↦ Polynomial.C s * (V j).comp q) r =
        Polynomial.C s * (iterAdPoly c U k V r).comp q := by
    induction k generalizing r with
    | zero => rfl
    | succ k ih =>
      rw [iterAdPoly_succ, iterAdPoly_succ]
      have hfn : iterAdPoly c (fun i ↦ (U i).comp q) k (fun j ↦ Polynomial.C s * (V j).comp q) =
          fun j ↦ Polynomial.C s * (iterAdPoly c U k V j).comp q := funext ih
      rw [hfn, had]
  refine bchPoly_unique hstrict (fun r ↦ ?_) (fun r ↦ ?_)
  · rw [Polynomial.eval_comp]
    have hq0 : q.eval 0 = 0 := by
      simp only [q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_zero]
    rw [hq0, bchPoly_eval_zero]
  · simp_rw [hder, hiter]
    have hode := congrArg (fun p ↦ Polynomial.C s * p.comp q) (bchPoly_ode hstrict x y r)
    rw [Polynomial.sum_comp, Finset.mul_sum, Polynomial.C_comp, ← Polynomial.C_mul] at hode
    refine Eq.trans ?_ hode
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Polynomial.mul_comp, Polynomial.C_comp]; ring

theorem bchPoly_eval {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    {c : Fin d → Fin d → Fin d → ℝ} (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0)
    (x y : Fin d → A) (s : A) (r : Fin d) :
    (bchPoly c x y r).eval s = bchCoord c x (fun i ↦ s * y i) r := by
  have h := congrArg (fun p ↦ p.eval 1) (congrFun (bchPoly_comp_C_mul_X hstrict x y s) r)
  simpa [Polynomial.eval_comp, bchCoord_def] using h

@[simp] theorem bchCoord_zero_right {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    {c : Fin d → Fin d → Fin d → ℝ} (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0)
    (x : Fin d → A) : bchCoord c x 0 = x := by
  have hpoly : (fun r ↦ Polynomial.C (x r)) = bchPoly c x 0 :=
    bchPoly_unique hstrict (fun r ↦ by simp) (fun r ↦ by
      have : (fun j : Fin d ↦ (Polynomial.C (x j)).derivative) = 0 := funext fun _ ↦ by simp
      rw [this]; simp)
  ext r; rw [bchCoord_def, ← hpoly]; simp

/-- One-parameter subgroup law: $(a v) *_{\mathrm{BCH}} (b v) = (a + b) v$. -/
theorem bchCoord_smul_add {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    {c : Fin d → Fin d → Fin d → ℝ}
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0)
    (hskew : ∀ i j r : Fin d, c i j r = -c j i r)
    (a b : A) (v : Fin d → A) :
    bchCoord c (fun r ↦ a * v r) (fun r ↦ b * v r) = fun r ↦ (a + b) * v r := by
  let W : Fin d → Polynomial A := fun r ↦ (Polynomial.C a + Polynomial.C b * Polynomial.X) *
    Polynomial.C (v r)
  have hW' : (fun j ↦ (W j).derivative) = fun j ↦ Polynomial.C b * Polynomial.C (v j) :=
    funext fun j ↦ by simp [W, Polynomial.derivative_mul]
  have hW_poly : W = bchPoly c (fun r ↦ a * v r) (fun r ↦ b * v r) := by
    refine bchPoly_unique hstrict (fun r ↦ by simp [W]) (fun r ↦ ?_)
    have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le _) r.isLt
    have hsplit : Finset.range d = insert 0 (Finset.Ico 1 d) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have htail : ∑ k ∈ Finset.Ico 1 d,
        Polynomial.C (algebraMap ℝ A ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ))) *
          iterAdPoly c W k (fun j ↦ (W j).derivative) r = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk0 : k ≠ 0 := by have := (Finset.mem_Ico.mp hk).1; omega
      rcases Nat.exists_eq_succ_of_ne_zero hk0 with ⟨k', rfl⟩
      have h1 : ∀ m : ℕ, iterAdPoly c W (m + 1) (fun j ↦ (W j).derivative) = 0 := fun m ↦ by
        induction m with
        | zero =>
          rw [iterAdPoly_succ, iterAdPoly_zero, hW']
          exact adPoly_smul_self_eq_zero hskew (Polynomial.C a + Polynomial.C b * Polynomial.X)
            (Polynomial.C b) v
        | succ m ih => rw [iterAdPoly_succ, ih, adPoly_zero_right]
      rw [h1 k', Pi.zero_apply, mul_zero]
    rw [htail, add_zero, hW']
    simp [Polynomial.C_mul]
  ext r; rw [bchCoord_def, ← hW_poly]; simp [W, add_mul]

theorem bchCoord_zero_left {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    {c : Fin d → Fin d → Fin d → ℝ}
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0)
    (hskew : ∀ i j r : Fin d, c i j r = -c j i r) (y : Fin d → A) :
    bchCoord c 0 y = y := by
  have h := bchCoord_smul_add hstrict hskew (0 : A) 1 y
  have h0 : (fun r ↦ (0 : A) * y r) = (0 : Fin d → A) := funext fun _ ↦ zero_mul _
  have h1 : (fun r ↦ (1 : A) * y r) = y := funext fun _ ↦ one_mul _
  have h01 : (fun r ↦ ((0 : A) + 1) * y r) = y := funext fun _ ↦ by rw [zero_add, one_mul]
  rwa [h0, h1, h01] at h

theorem bchCoord_neg_right {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    {c : Fin d → Fin d → Fin d → ℝ}
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0)
    (hskew : ∀ i j r : Fin d, c i j r = -c j i r) (x : Fin d → A) :
    bchCoord c x (-x) = 0 := by
  have h := bchCoord_smul_add hstrict hskew (1 : A) (-1) x
  have h1 : (fun r ↦ (1 : A) * x r) = x := funext fun _ ↦ one_mul _
  have hm1 : (fun r ↦ (-1 : A) * x r) = -x := funext fun _ ↦ neg_one_mul _
  have h0 : (fun r ↦ ((1 : A) + -1) * x r) = (0 : Fin d → A) :=
    funext fun _ ↦ by rw [add_neg_cancel, zero_mul]; rfl
  rwa [h1, hm1, h0] at h

theorem bchCoord_neg_left {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    {c : Fin d → Fin d → Fin d → ℝ}
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0)
    (hskew : ∀ i j r : Fin d, c i j r = -c j i r) (x : Fin d → A) :
    bchCoord c (-x) x = 0 := by
  have h := bchCoord_smul_add hstrict hskew (-1 : A) 1 x
  have h1 : (fun r ↦ (1 : A) * x r) = x := funext fun _ ↦ one_mul _
  have hm1 : (fun r ↦ (-1 : A) * x r) = -x := funext fun _ ↦ neg_one_mul _
  have h0 : (fun r ↦ ((-1 : A) + 1) * x r) = (0 : Fin d → A) :=
    funext fun _ ↦ by rw [neg_add_cancel, zero_mul]; rfl
  rwa [h1, hm1, h0] at h

private lemma sum_quad_swap {α β γ δ M : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [AddCommMonoid M] (f : α → β → γ → δ → M) :
    (∑ a : α, ∑ b : β, ∑ i : γ, ∑ j : δ, f a b i j) =
      ∑ i : γ, ∑ j : δ, ∑ a : α, ∑ b : β, f a b i j := by
  calc (∑ a, ∑ b, ∑ i, ∑ j, f a b i j)
    _ = ∑ a, ∑ i, ∑ b, ∑ j, f a b i j := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ i, ∑ a, ∑ b, ∑ j, f a b i j := Finset.sum_comm
    _ = ∑ i, ∑ a, ∑ j, ∑ b, f a b i j :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ a, ∑ b, f a b i j := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma sum_triple_swap {α β γ M : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [AddCommMonoid M] (f : α → β → γ → M) :
    (∑ i : α, ∑ j : β, ∑ r : γ, f i j r) = ∑ r : γ, ∑ i : α, ∑ j : β, f i j r := by
  calc (∑ i, ∑ j, ∑ r, f i j r)
    _ = ∑ i, ∑ r, ∑ j, f i j r := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ r, ∑ i, ∑ j, f i j r := Finset.sum_comm

private lemma adPoly_linear_map {d₁ d₂ : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    {c₁ : Fin d₁ → Fin d₁ → Fin d₁ → ℝ} {c₂ : Fin d₂ → Fin d₂ → Fin d₂ → ℝ}
    (M : Fin d₂ → Fin d₁ → ℝ)
    (hM : ∀ i j : Fin d₁, ∀ r₂ : Fin d₂,
      ∑ r₁ : Fin d₁, M r₂ r₁ * c₁ i j r₁ =
        ∑ a : Fin d₂, ∑ b : Fin d₂, c₂ a b r₂ * M a i * M b j)
    (U V : Fin d₁ → Polynomial A) (a : Fin d₂) :
    adPoly c₂ (fun a₁ ↦ ∑ i : Fin d₁, Polynomial.C (algebraMap ℝ A (M a₁ i)) * U i)
      (fun a₂ ↦ ∑ j : Fin d₁, Polynomial.C (algebraMap ℝ A (M a₂ j)) * V j) a =
      ∑ r₁ : Fin d₁, Polynomial.C (algebraMap ℝ A (M a r₁)) * adPoly c₁ U V r₁ := by
  let kC (r : ℝ) : Polynomial A := Polynomial.C (algebraMap ℝ A r)
  have h1 : adPoly c₂ (fun a₁ ↦ ∑ i, kC (M a₁ i) * U i) (fun a₂ ↦ ∑ j, kC (M a₂ j) * V j) a =
      ∑ a₁ : Fin d₂, ∑ a₂ : Fin d₂, ∑ i : Fin d₁, ∑ j : Fin d₁,
        kC (c₂ a₁ a₂ a) * (kC (M a₁ i) * U i) * (kC (M a₂ j) * V j) := by
    rw [adPoly_def]
    refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun a₂ _ ↦ ?_
    change (kC (c₂ a₁ a₂ a) * ∑ i, kC (M a₁ i) * U i) * (∑ j, kC (M a₂ j) * V j) = _
    rw [Finset.mul_sum (a := kC (c₂ a₁ a₂ a)), Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum ..
  have h2 : (∑ r₁ : Fin d₁, kC (M a r₁) * adPoly c₁ U V r₁) =
      ∑ r₁ : Fin d₁, ∑ i : Fin d₁, ∑ j : Fin d₁,
        kC (M a r₁) * (kC (c₁ i j r₁) * U i * V j) := by
    refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
    rw [adPoly_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum ..
  rw [h1, h2]
  conv_lhs => rw [sum_quad_swap]
  conv_rhs => rw [← sum_triple_swap]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hL : (∑ a₁ : Fin d₂, ∑ a₂ : Fin d₂,
        kC (c₂ a₁ a₂ a) * (kC (M a₁ i) * U i) * (kC (M a₂ j) * V j)) =
      kC (∑ a₁ : Fin d₂, ∑ a₂ : Fin d₂, c₂ a₁ a₂ a * M a₁ i * M a₂ j) * (U i * V j) := by
    simp only [kC, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun a₂ _ ↦ ?_
    simp only [map_mul]; ring
  have hR : (∑ r₁ : Fin d₁, kC (M a r₁) * (kC (c₁ i j r₁) * U i * V j)) =
      kC (∑ r₁ : Fin d₁, M a r₁ * c₁ i j r₁) * (U i * V j) := by
    simp only [kC, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
    simp only [map_mul]; ring
  rw [hL, hR, hM i j a]

/-- **Functoriality of `bchCoord`**: any matrix $M \in \mathbb{R}^{d_2 \times d_1}$ preserving
the coordinate Lie bracket commutes with `bchCoord`. -/
theorem bchCoord_linear_map {d₁ d₂ : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    {c₁ : Fin d₁ → Fin d₁ → Fin d₁ → ℝ} {c₂ : Fin d₂ → Fin d₂ → Fin d₂ → ℝ}
    (hstrict₁ : ∀ i j r : Fin d₁, r ≤ max i j → c₁ i j r = 0)
    (hstrict₂ : ∀ i j r : Fin d₂, r ≤ max i j → c₂ i j r = 0)
    (M : Fin d₂ → Fin d₁ → ℝ)
    (hM : ∀ i j : Fin d₁, ∀ r₂ : Fin d₂,
      ∑ r₁ : Fin d₁, M r₂ r₁ * c₁ i j r₁ =
        ∑ a : Fin d₂, ∑ b : Fin d₂, c₂ a b r₂ * M a i * M b j)
    (x y : Fin d₁ → A) (r₂ : Fin d₂) :
    ∑ r₁ : Fin d₁, algebraMap ℝ A (M r₂ r₁) * bchCoord c₁ x y r₁ =
      bchCoord c₂ (fun a ↦ ∑ i : Fin d₁, algebraMap ℝ A (M a i) * x i)
        (fun a ↦ ∑ i : Fin d₁, algebraMap ℝ A (M a i) * y i) r₂ := by
  let Lpoly : (Fin d₁ → Polynomial A) → (Fin d₂ → Polynomial A) :=
    fun U a ↦ ∑ i : Fin d₁, Polynomial.C (algebraMap ℝ A (M a i)) * U i
  have hL_ad (U V : Fin d₁ → Polynomial A) (a : Fin d₂) :
      adPoly c₂ (Lpoly U) (Lpoly V) a = Lpoly (adPoly c₁ U V) a :=
    adPoly_linear_map M hM U V a
  have hL_iter (U V : Fin d₁ → Polynomial A) (k : ℕ) :
      iterAdPoly c₂ (Lpoly U) k (Lpoly V) = Lpoly (iterAdPoly c₁ U k V) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      refine funext fun a ↦ ?_
      rw [iterAdPoly_succ, iterAdPoly_succ, ih, hL_ad]
  have hL_der (U : Fin d₁ → Polynomial A) :
      (fun a ↦ (Lpoly U a).derivative) = Lpoly (fun i ↦ (U i).derivative) :=
    funext fun a ↦ by simp only [Lpoly, Polynomial.derivative_sum, Polynomial.derivative_C_mul]
  have hpoly : Lpoly (bchPoly c₁ x y) =
      bchPoly c₂ (fun a ↦ ∑ i : Fin d₁, algebraMap ℝ A (M a i) * x i)
        (fun a ↦ ∑ i : Fin d₁, algebraMap ℝ A (M a i) * y i) := by
    refine bchPoly_unique hstrict₂ (fun a ↦ ?_) (fun a ↦ ?_)
    · simp only [Lpoly, eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
        bchPoly_eval_zero]
    · simp_rw [hL_der, hL_iter]
      set D : ℕ := max d₁ d₂
      have hsum2 : (∑ k ∈ Finset.range d₂,
          Polynomial.C (algebraMap ℝ A ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ))) *
            Lpoly (iterAdPoly c₁ (bchPoly c₁ x y) k (fun j ↦ (bchPoly c₁ x y j).derivative)) a) =
          ∑ k ∈ Finset.range D,
            Polynomial.C (algebraMap ℝ A ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ))) *
              Lpoly (iterAdPoly c₁ (bchPoly c₁ x y) k
                (fun j ↦ (bchPoly c₁ x y j).derivative)) a :=
        Finset.sum_subset (Finset.range_mono (le_max_right d₁ d₂)) fun k _ hk ↦ by
          rw [← hL_iter, iterAdPoly_eq_zero_of_ge_dim hstrict₂ _ _ (not_lt.mp (by simpa using hk))]
          simp
      rw [hsum2]
      have hcomm : (∑ k ∈ Finset.range D,
          Polynomial.C (algebraMap ℝ A ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ))) *
            Lpoly (iterAdPoly c₁ (bchPoly c₁ x y) k (fun j ↦ (bchPoly c₁ x y j).derivative)) a) =
          ∑ r₁ : Fin d₁, Polynomial.C (algebraMap ℝ A (M a r₁)) *
            ∑ k ∈ Finset.range D,
              Polynomial.C (algebraMap ℝ A ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ))) *
                iterAdPoly c₁ (bchPoly c₁ x y) k (fun j ↦ (bchPoly c₁ x y j).derivative) r₁ := by
        simp only [Lpoly, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hcomm]
      have hsum1 (r₁ : Fin d₁) : (∑ k ∈ Finset.range D,
          Polynomial.C (algebraMap ℝ A ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ))) *
            iterAdPoly c₁ (bchPoly c₁ x y) k (fun j ↦ (bchPoly c₁ x y j).derivative) r₁) =
          Polynomial.C (y r₁) := by
        rw [← bchPoly_ode hstrict₁ x y r₁]
        exact (Finset.sum_subset (Finset.range_mono (le_max_left d₁ d₂)) fun k _ hk ↦ by
          rw [iterAdPoly_eq_zero_of_ge_dim hstrict₁ _ _ (not_lt.mp (by simpa using hk))]
          simp).symm
      simp_rw [hsum1, ← Polynomial.C_mul, ← map_sum]
  have hev := congrArg (fun p ↦ p.eval 1) (congrFun hpoly r₂)
  simpa only [Lpoly, bchCoord_def, eval_finset_sum, Polynomial.eval_mul,
    Polynomial.eval_C] using hev

/-- Homogeneity / scaling identity for `bchCoord`:
$(\lambda x) *_{c} (\lambda y) = \lambda (x *_{\lambda c} y)$. -/
theorem bchCoord_smul_scale {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    {c : Fin d → Fin d → Fin d → ℝ}
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0)
    (lam : ℝ) (x y : Fin d → A) (r : Fin d) :
    bchCoord c (fun i ↦ algebraMap ℝ A lam * x i) (fun i ↦ algebraMap ℝ A lam * y i) r =
      algebraMap ℝ A lam * bchCoord (fun i j k ↦ lam * c i j k) x y r := by
  let c' : Fin d → Fin d → Fin d → ℝ := fun i j k ↦ lam * c i j k
  have hstrict' : ∀ i j r : Fin d, r ≤ max i j → c' i j r = 0 := fun i j r h ↦ by
    simp [c', hstrict i j r h]
  let cl : Polynomial A := Polynomial.C (algebraMap ℝ A lam)
  let W : Fin d → Polynomial A := fun i ↦ cl * bchPoly c' x y i
  have hW' : (fun j ↦ (W j).derivative) = fun j ↦ cl * (bchPoly c' x y j).derivative :=
    funext fun j ↦ by simp [W, cl]
  have had (U V : Fin d → Polynomial A) (a : Fin d) :
      adPoly c (fun i ↦ cl * U i) (fun j ↦ cl * V j) a = cl * adPoly c' U V a := by
    simp only [adPoly_def, c', cl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [map_mul]; ring
  have hiter (U V : Fin d → Polynomial A) (k : ℕ) :
      iterAdPoly c (fun i ↦ cl * U i) k (fun j ↦ cl * V j) =
        fun a ↦ cl * iterAdPoly c' U k V a := by
    induction k with
    | zero => rfl
    | succ k ih =>
      refine funext fun a ↦ ?_
      rw [iterAdPoly_succ, iterAdPoly_succ, ih, had]
  have hpoly : W = bchPoly c (fun i ↦ algebraMap ℝ A lam * x i)
      (fun i ↦ algebraMap ℝ A lam * y i) := by
    refine bchPoly_unique hstrict (fun a ↦ ?_) (fun a ↦ ?_)
    · simp [W, cl, bchPoly_eval_zero]
    · rw [hW']
      dsimp only [W]
      simp_rw [hiter]
      have hode := congrArg (fun p ↦ cl * p) (bchPoly_ode hstrict' x y a)
      rw [Finset.mul_sum] at hode
      refine Eq.trans ?_ (hode.trans (by simp [cl, Polynomial.C_mul]))
      refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hev := congrArg (fun p ↦ p.eval 1) (congrFun hpoly r)
  simpa [W, cl, bchCoord_def] using hev.symm

/-- Truncation of a vector to indices strictly below $r$. -/
def truncFin {d : ℕ} {A : Type*} [Zero A] (r : Fin d) (x : Fin d → A) : Fin d → A :=
  fun i ↦ if i.val < r.val then x i else 0

@[simp] theorem truncFin_apply_of_lt {d : ℕ} {A : Type*} [Zero A] {r i : Fin d}
    (h : i.val < r.val) (x : Fin d → A) : truncFin r x i = x i := by simp [truncFin, h]

@[simp] theorem truncFin_apply_of_le {d : ℕ} {A : Type*} [Zero A] {r i : Fin d}
    (h : r.val ≤ i.val) (x : Fin d → A) : truncFin r x i = 0 := by
  simp [truncFin, not_lt.mpr h]

@[simp] theorem truncFin_zero {d : ℕ} {A : Type*} [Zero A] (r : Fin d) :
    truncFin r (0 : Fin d → A) = 0 := by ext i; simp [truncFin]

@[simp] theorem truncFin_idem {d : ℕ} {A : Type*} [Zero A] (r : Fin d) (x : Fin d → A) :
    truncFin r (truncFin r x) = truncFin r x := by
  ext i; by_cases h : i.val < r.val <;> simp [truncFin, h]

theorem bchPolyAux_congr_lt {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    {c : Fin d → Fin d → Fin d → ℝ}
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0)
    {x₁ x₂ y₁ y₂ : Fin d → A} :
    ∀ {m : ℕ}, (∀ i : Fin d, i.val < m → x₁ i = x₂ i ∧ y₁ i = y₂ i) →
      bchPolyAux c x₁ y₁ m = bchPolyAux c x₂ y₂ m
  | 0, _ => rfl
  | m + 1, hxy => by
    have hprev := bchPolyAux_congr_lt hstrict (m := m) fun i hi ↦ hxy i (Nat.lt_succ_of_lt hi)
    refine funext fun r ↦ ?_
    simp only [bchPolyAux]
    split_ifs with hlt heq
    · exact congrFun hprev r
    · have hxy_r := hxy r (by omega)
      rw [hxy_r.1, hxy_r.2, hprev]
    · rfl

theorem bchCoord_congr_le {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    {c : Fin d → Fin d → Fin d → ℝ}
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0)
    {x₁ x₂ y₁ y₂ : Fin d → A} {r : Fin d}
    (hxy : ∀ i : Fin d, i.val ≤ r.val → x₁ i = x₂ i ∧ y₁ i = y₂ i) :
    bchCoord c x₁ y₁ r = bchCoord c x₂ y₂ r := by
  rw [bchCoord_def, bchCoord_def, bchPoly_eq_bchPolyAux, bchPoly_eq_bchPolyAux]
  rw [bchPolyAux_congr_lt hstrict (m := r.val + 1) fun i hi ↦ hxy i (Nat.lt_succ_iff.mp hi)]

/-- Strictly lower-triangular remainder formula for `bchCoord`:
$(x *_{\mathrm{BCH}} y)_r = x_r + y_r +
(\mathrm{trunc}_r(x) *_{\mathrm{BCH}} \mathrm{trunc}_r(y))_r$. -/
theorem bchCoord_eq_add_rem {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    {c : Fin d → Fin d → Fin d → ℝ}
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0)
    (x y : Fin d → A) (r : Fin d) :
    bchCoord c x y r = x r + y r + bchCoord c (truncFin r x) (truncFin r y) r := by
  have hprev : bchPolyAux c x y r.val = bchPolyAux c (truncFin r x) (truncFin r y) r.val :=
    bchPolyAux_congr_lt hstrict fun i hi ↦ ⟨(truncFin_apply_of_lt hi x).symm,
      (truncFin_apply_of_lt hi y).symm⟩
  rw [bchCoord_def, bchCoord_def, bchPoly_eq_bchPolyAux, bchPoly_eq_bchPolyAux]
  simp only [bchPolyAux, lt_self_iff_false, ↓reduceIte, truncFin_apply_of_le le_rfl,
    map_zero, zero_add, zero_sub, hprev]
  rw [integratePoly_sub, integratePoly_C]
  have hneg : integratePoly (-∑ k ∈ Finset.Ico 1 d,
      Polynomial.C (algebraMap ℝ A ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ))) *
        iterAdPoly c (bchPolyAux c (truncFin r x) (truncFin r y) r.val) k
          (fun j ↦ (bchPolyAux c (truncFin r x) (truncFin r y) r.val j).derivative) r) =
      -integratePoly (∑ k ∈ Finset.Ico 1 d,
        Polynomial.C (algebraMap ℝ A ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ))) *
          iterAdPoly c (bchPolyAux c (truncFin r x) (truncFin r y) r.val) k
            (fun j ↦ (bchPolyAux c (truncFin r x) (truncFin r y) r.val j).derivative) r) := by
    have := integratePoly_sub (0 : Polynomial A) (∑ k ∈ Finset.Ico 1 d,
      Polynomial.C (algebraMap ℝ A ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ))) *
        iterAdPoly c (bchPolyAux c (truncFin r x) (truncFin r y) r.val) k
          (fun j ↦ (bchPolyAux c (truncFin r x) (truncFin r y) r.val j).derivative) r)
    simpa using this
  rw [hneg]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_neg, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, mul_one]
  ring

theorem bchPolyAux_eq_C_of_y_zero {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    {c : Fin d → Fin d → Fin d → ℝ}
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0)
    {x y : Fin d → A} :
    ∀ {m : ℕ}, (∀ i : Fin d, i.val < m → y i = 0) →
      ∀ r : Fin d, r.val < m → bchPolyAux c x y m r = Polynomial.C (x r)
  | 0, _, r, hr => by omega
  | m + 1, hy, r, hr => by
    have hprev := bchPolyAux_eq_C_of_y_zero hstrict (x := x) (m := m)
      (fun i hi ↦ hy i (Nat.lt_succ_of_lt hi))
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hr) with hlt | heq
    · simp only [bchPolyAux, hlt, ↓reduceIte]
      exact hprev r hlt
    · simp only [bchPolyAux, lt_irrefl, heq, ↓reduceIte, hy r hr, map_zero, zero_sub]
      have hzero : ∑ k ∈ Finset.Ico 1 d,
          Polynomial.C (algebraMap ℝ A ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ))) *
            iterAdPoly c (bchPolyAux c x y m) k
              (fun j ↦ (bchPolyAux c x y m j).derivative) r = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hit : iterAdPoly c (bchPolyAux c x y m) k
            (fun j ↦ (bchPolyAux c x y m j).derivative) r = 0 := by
          rw [iterAdPoly_congr_lt hstrict (Finset.mem_Ico.mp hk).1
            (U₂ := bchPolyAux c x y m) (V₂ := 0) (fun _ _ ↦ rfl)
            (fun j hj ↦ by rw [hprev j (by omega), Polynomial.derivative_C]; rfl)]
          simp
        simp [hit]
      simp [hzero]

theorem bchCoord_eq_left_of_y_zero_lt {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    {c : Fin d → Fin d → Fin d → ℝ}
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0)
    {x y : Fin d → A} {m : ℕ} (hy : ∀ i : Fin d, i.val < m → y i = 0)
    {r : Fin d} (hr : r.val < m) : bchCoord c x y r = x r := by
  rw [bchCoord_def, bchPoly_eq_bchPolyAux, bchPolyAux_eq_C_of_y_zero hstrict
    (fun i hi ↦ hy i (lt_of_lt_of_le hi hr)) r (Nat.lt_succ_self r.val)]
  simp

theorem bchCoord_eq_add_of_y_zero_lt {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    {c : Fin d → Fin d → Fin d → ℝ}
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0)
    {x y : Fin d → A} {r : Fin d} (hy : ∀ i : Fin d, i.val < r.val → y i = 0) :
    bchCoord c x y r = x r + y r := by
  have hprev := bchPolyAux_eq_C_of_y_zero hstrict (x := x) hy
  rw [bchCoord_def, bchPoly_eq_bchPolyAux]
  simp only [bchPolyAux, lt_self_iff_false, ↓reduceIte]
  have hzero : ∑ k ∈ Finset.Ico 1 d,
      Polynomial.C (algebraMap ℝ A ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ))) *
        iterAdPoly c (bchPolyAux c x y r.val) k
          (fun j ↦ (bchPolyAux c x y r.val j).derivative) r = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hit : iterAdPoly c (bchPolyAux c x y r.val) k
        (fun j ↦ (bchPolyAux c x y r.val j).derivative) r = 0 := by
      rw [iterAdPoly_congr_lt hstrict (Finset.mem_Ico.mp hk).1
        (U₂ := bchPolyAux c x y r.val) (V₂ := 0) (fun _ _ ↦ rfl)
        (fun j hj ↦ by rw [hprev j hj, Polynomial.derivative_C]; rfl)]
      simp
    simp [hit]
  rw [hzero, sub_zero, integratePoly_C]
  simp

/-! ### Section 2: Second-Kind Malcev Coordinates and Group Laws -/

/-- Auxiliary left-product fold $\exp(t_0 X_0) \cdots \exp(t_{m-1} X_{m-1})$ in first-kind
coordinates. -/
noncomputable def malcevToExpAux {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    (c : Fin d → Fin d → Fin d → ℝ) (t : Fin d → A) : ℕ → (Fin d → A)
  | 0 => 0
  | m + 1 =>
    if h : m < d then
      bchCoord c (malcevToExpAux c t m) (Pi.single (M := fun _ : Fin d ↦ A) ⟨m, h⟩ (t ⟨m, h⟩))
    else malcevToExpAux c t m

@[simp] theorem malcevToExpAux_zero {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    (c : Fin d → Fin d → Fin d → ℝ) (t : Fin d → A) :
    malcevToExpAux c t 0 = 0 := rfl

theorem malcevToExpAux_succ {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    (c : Fin d → Fin d → Fin d → ℝ) (t : Fin d → A) (m : ℕ) :
    malcevToExpAux c t (m + 1) =
      if h : m < d then
        bchCoord c (malcevToExpAux c t m)
          (Pi.single (M := fun _ : Fin d ↦ A) ⟨m, h⟩ (t ⟨m, h⟩))
      else malcevToExpAux c t m := rfl

/-- Conversion from second-kind Malcev coordinates $(t_0, \dots, t_{d-1})$ to first-kind
exponential coordinates $x$ satisfying $\exp(\sum x_r X_r) = \prod_r \exp(t_r X_r)$. -/
noncomputable def malcevToExp {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    (c : Fin d → Fin d → Fin d → ℝ) (t : Fin d → A) : Fin d → A :=
  malcevToExpAux c t d

lemma malcevToExp_def {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    (c : Fin d → Fin d → Fin d → ℝ) (t : Fin d → A) :
    malcevToExp c t = malcevToExpAux c t d := rfl

theorem malcevToExpAux_congr_lt {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    (c : Fin d → Fin d → Fin d → ℝ) {t₁ t₂ : Fin d → A} :
    ∀ {m : ℕ}, (∀ i : Fin d, i.val < m → t₁ i = t₂ i) →
      malcevToExpAux c t₁ m = malcevToExpAux c t₂ m
  | 0, _ => rfl
  | m + 1, ht => by
    have hprev := malcevToExpAux_congr_lt c (m := m) fun i hi ↦ ht i (Nat.lt_succ_of_lt hi)
    simp only [malcevToExpAux, hprev]
    split_ifs with hm
    · rw [ht ⟨m, hm⟩ (Nat.lt_succ_self m)]
    · rfl

theorem malcevToExpAux_eq_of_lt {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    {c : Fin d → Fin d → Fin d → ℝ}
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0)
    (t : Fin d → A) :
    ∀ {m n : ℕ} {r : Fin d}, r.val < m → m ≤ n →
      malcevToExpAux c t n r = malcevToExpAux c t m r
  | m, n, r, hrm, hmn => by
    induction n with
    | zero => omega
    | succ n ih =>
      rcases eq_or_lt_of_le hmn with rfl | hlt
      · rfl
      · have hmle : m ≤ n := Nat.lt_succ_iff.mp hlt
        simp only [malcevToExpAux]
        split_ifs with hn
        · rw [bchCoord_eq_left_of_y_zero_lt hstrict (m := n)
            (fun i hi ↦ Pi.single_eq_of_ne (Fin.ne_of_lt hi) _) (lt_of_lt_of_le hrm hmle)]
          exact ih hmle
        · exact ih hmle

theorem malcevToExp_eq_add_aux {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    {c : Fin d → Fin d → Fin d → ℝ}
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0)
    (t : Fin d → A) (r : Fin d) :
    malcevToExp c t r = malcevToExpAux c t r.val r + t r := by
  rw [malcevToExp_def, malcevToExpAux_eq_of_lt hstrict t (Nat.lt_succ_self r.val) r.isLt]
  simp only [malcevToExpAux, r.isLt, ↓reduceDIte]
  have hr : (⟨r.val, r.isLt⟩ : Fin d) = r := rfl
  rw [bchCoord_eq_add_of_y_zero_lt hstrict
    (fun i hi ↦ Pi.single_eq_of_ne (Fin.ne_of_lt hi) _), hr, Pi.single_eq_same]

theorem malcevToExp_eq_add_rem {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    {c : Fin d → Fin d → Fin d → ℝ}
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0)
    (t : Fin d → A) (r : Fin d) :
    malcevToExp c t r = t r + malcevToExp c (truncFin r t) r := by
  rw [malcevToExp_eq_add_aux hstrict t r, malcevToExp_eq_add_aux hstrict (truncFin r t) r,
    truncFin_apply_of_le le_rfl, add_zero, add_comm]
  congr 1
  exact congrFun (malcevToExpAux_congr_lt c fun i hi ↦ (truncFin_apply_of_lt hi t).symm) r

theorem malcevToExp_congr_le {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    {c : Fin d → Fin d → Fin d → ℝ}
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0)
    {t₁ t₂ : Fin d → A} {r : Fin d} (ht : ∀ i : Fin d, i.val ≤ r.val → t₁ i = t₂ i) :
    malcevToExp c t₁ r = malcevToExp c t₂ r := by
  rw [malcevToExp_eq_add_aux hstrict t₁ r, malcevToExp_eq_add_aux hstrict t₂ r, ht r le_rfl]
  congr 1
  exact congrFun (malcevToExpAux_congr_lt c fun i hi ↦ ht i hi.le) r

@[simp] theorem malcevToExp_zero {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    {c : Fin d → Fin d → Fin d → ℝ}
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0) :
    malcevToExp c (0 : Fin d → A) = 0 := by
  have haux : ∀ m : ℕ, malcevToExpAux c (0 : Fin d → A) m = 0 := by
    intro m; induction m with
    | zero => rfl
    | succ m ih =>
      simp only [malcevToExpAux, ih, Pi.zero_apply, Pi.single_zero]
      split_ifs
      · exact bchCoord_zero_right hstrict 0
      · rfl
  exact haux d

theorem malcevToExp_single {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    {c : Fin d → Fin d → Fin d → ℝ}
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0)
    (hskew : ∀ i j r : Fin d, c i j r = -c j i r)
    (r₀ : Fin d) (a : A) :
    malcevToExp c (Pi.single (M := fun _ : Fin d ↦ A) r₀ a) =
      Pi.single (M := fun _ : Fin d ↦ A) r₀ a := by
  have haux : ∀ m : ℕ, malcevToExpAux c (Pi.single (M := fun _ : Fin d ↦ A) r₀ a) m =
      if r₀.val < m then Pi.single (M := fun _ : Fin d ↦ A) r₀ a else 0 := by
    intro m; induction m with
    | zero => simp [malcevToExpAux]
    | succ m ih =>
      simp only [malcevToExpAux, ih]
      split_ifs with hm hlt1 hlt2
      · have hne : (⟨m, hm⟩ : Fin d) ≠ r₀ := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        rw [Pi.single_eq_of_ne hne, Pi.single_zero, bchCoord_zero_right hstrict]
      · omega
      · have heq : (⟨m, hm⟩ : Fin d) = r₀ := Fin.ext (by dsimp; omega)
        subst heq
        rw [Pi.single_eq_same, bchCoord_zero_left hstrict hskew]
      · have hne : (⟨m, hm⟩ : Fin d) ≠ r₀ := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        rw [Pi.single_eq_of_ne hne, Pi.single_zero, bchCoord_zero_right hstrict]
      · rfl
      · omega
      · omega
      · rfl
  simpa [malcevToExp_def, r₀.isLt] using haux d

/-- Auxiliary recursion computing inverse second-kind Malcev coordinates from first-kind
coordinates. -/
noncomputable def expToMalcevAux {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    (c : Fin d → Fin d → Fin d → ℝ) (x : Fin d → A) : ℕ → (Fin d → A)
  | 0 => 0
  | m + 1 =>
    let prev := expToMalcevAux c x m
    fun r ↦ if r.val < m then prev r
      else if r.val = m then x r - malcevToExpAux c prev m r
      else 0

@[simp] theorem expToMalcevAux_zero {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    (c : Fin d → Fin d → Fin d → ℝ) (x : Fin d → A) :
    expToMalcevAux c x 0 = 0 := rfl

theorem expToMalcevAux_succ {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    (c : Fin d → Fin d → Fin d → ℝ) (x : Fin d → A) (m : ℕ) (r : Fin d) :
    expToMalcevAux c x (m + 1) r =
      if r.val < m then expToMalcevAux c x m r
      else if r.val = m then x r - malcevToExpAux c (expToMalcevAux c x m) m r
      else 0 := rfl

/-- Exact polynomial inverse of `malcevToExp c`, mapping first-kind exponential coordinates
to second-kind Malcev coordinates. -/
noncomputable def expToMalcev {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    (c : Fin d → Fin d → Fin d → ℝ) (x : Fin d → A) : Fin d → A :=
  expToMalcevAux c x d

lemma expToMalcev_def {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    (c : Fin d → Fin d → Fin d → ℝ) (x : Fin d → A) :
    expToMalcev c x = expToMalcevAux c x d := rfl

theorem expToMalcevAux_eq_of_lt {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    (c : Fin d → Fin d → Fin d → ℝ) (x : Fin d → A) :
    ∀ {m n : ℕ} {r : Fin d}, r.val < m → m ≤ n →
      expToMalcevAux c x n r = expToMalcevAux c x m r
  | m, n, r, hrm, hmn => by
    induction n with
    | zero => omega
    | succ n ih =>
      rcases eq_or_lt_of_le hmn with rfl | hlt
      · rfl
      · have hmle : m ≤ n := Nat.lt_succ_iff.mp hlt
        simp only [expToMalcevAux, lt_of_lt_of_le hrm hmle, ↓reduceIte]
        exact ih hmle

theorem expToMalcevAux_congr_lt {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    (c : Fin d → Fin d → Fin d → ℝ) {x₁ x₂ : Fin d → A} :
    ∀ {m : ℕ}, (∀ i : Fin d, i.val < m → x₁ i = x₂ i) →
      expToMalcevAux c x₁ m = expToMalcevAux c x₂ m
  | 0, _ => rfl
  | m + 1, hx => by
    have hprev := expToMalcevAux_congr_lt c (m := m) fun i hi ↦ hx i (Nat.lt_succ_of_lt hi)
    ext r
    simp only [expToMalcevAux]
    split_ifs with hlt heq
    · exact congrFun hprev r
    · rw [hx r (by omega), hprev]
    · rfl

theorem expToMalcev_eq_sub_aux {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    (c : Fin d → Fin d → Fin d → ℝ) (x : Fin d → A) (r : Fin d) :
    expToMalcev c x r = x r - malcevToExpAux c (expToMalcevAux c x r.val) r.val r := by
  rw [expToMalcev_def, expToMalcevAux_eq_of_lt c x (Nat.lt_succ_self r.val) r.isLt]
  simp [expToMalcevAux]

theorem expToMalcev_eq_add_rem {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    (c : Fin d → Fin d → Fin d → ℝ) (x : Fin d → A) (r : Fin d) :
    expToMalcev c x r = x r + expToMalcev c (truncFin r x) r := by
  have hprev : expToMalcevAux c x r.val = expToMalcevAux c (truncFin r x) r.val :=
    expToMalcevAux_congr_lt c fun i hi ↦ (truncFin_apply_of_lt hi x).symm
  rw [expToMalcev_eq_sub_aux, expToMalcev_eq_sub_aux, truncFin_apply_of_le le_rfl, hprev]
  ring

theorem expToMalcev_congr_le {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    (c : Fin d → Fin d → Fin d → ℝ) {x₁ x₂ : Fin d → A} {r : Fin d}
    (hx : ∀ i : Fin d, i.val ≤ r.val → x₁ i = x₂ i) :
    expToMalcev c x₁ r = expToMalcev c x₂ r := by
  rw [expToMalcev_eq_sub_aux, expToMalcev_eq_sub_aux, hx r le_rfl,
    expToMalcevAux_congr_lt c fun i hi ↦ hx i hi.le]

@[simp] theorem malcevToExp_expToMalcev {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    {c : Fin d → Fin d → Fin d → ℝ}
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0) (x : Fin d → A) :
    malcevToExp c (expToMalcev c x) = x := by
  ext r
  rw [malcevToExp_eq_add_aux hstrict, expToMalcev_eq_sub_aux]
  have hcongr : malcevToExpAux c (expToMalcev c x) r.val =
      malcevToExpAux c (expToMalcevAux c x r.val) r.val :=
    malcevToExpAux_congr_lt c fun i hi ↦ expToMalcevAux_eq_of_lt c x hi r.isLt.le
  rw [hcongr]; ring

@[simp] theorem expToMalcev_malcevToExp {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    {c : Fin d → Fin d → Fin d → ℝ}
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0) (t : Fin d → A) :
    expToMalcev c (malcevToExp c t) = t := by
  have hstep : ∀ n : ℕ, ∀ r : Fin d, r.val < n → expToMalcev c (malcevToExp c t) r = t r := by
    intro n; induction n with
    | zero => intro r hr; omega
    | succ n ih =>
      intro r hr
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hr) with hlt | heq
      · exact ih r hlt
      · rw [expToMalcev_eq_sub_aux, malcevToExp_eq_add_aux hstrict]
        have hcongr : malcevToExpAux c (expToMalcevAux c (malcevToExp c t) r.val) r.val =
            malcevToExpAux c t r.val :=
          malcevToExpAux_congr_lt c fun i hi ↦ by
            rw [← expToMalcevAux_eq_of_lt c (malcevToExp c t) hi r.isLt.le]
            exact ih i (by omega)
        rw [hcongr]; ring
  exact funext fun r ↦ hstep d r r.isLt

@[simp] theorem expToMalcev_zero {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    {c : Fin d → Fin d → Fin d → ℝ}
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0) :
    expToMalcev c (0 : Fin d → A) = 0 := by
  simpa [malcevToExp_zero hstrict] using expToMalcev_malcevToExp hstrict (0 : Fin d → A)

theorem expToMalcev_single {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    {c : Fin d → Fin d → Fin d → ℝ}
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0)
    (hskew : ∀ i j r : Fin d, c i j r = -c j i r) (r₀ : Fin d) (a : A) :
    expToMalcev c (Pi.single (M := fun _ : Fin d ↦ A) r₀ a) =
      Pi.single (M := fun _ : Fin d ↦ A) r₀ a := by
  simpa [malcevToExp_single hstrict hskew r₀ a] using
    expToMalcev_malcevToExp hstrict (Pi.single (M := fun _ : Fin d ↦ A) r₀ a)

theorem map_malcevToExp {d : ℕ} {A B : Type*} [CommRing A] [Algebra ℝ A]
    [CommRing B] [Algebra ℝ B] (φ : A →ₐ[ℝ] B) {c : Fin d → Fin d → Fin d → ℝ}
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0) (t : Fin d → A) (r : Fin d) :
    φ (malcevToExp c t r) = malcevToExp c (φ ∘ t) r := by
  have haux : ∀ m : ℕ, (φ ∘ malcevToExpAux c t m) = malcevToExpAux c (φ ∘ t) m := by
    intro m; induction m with
    | zero => ext i; simp [malcevToExpAux]
    | succ m ih =>
      ext i
      simp only [Function.comp_apply, malcevToExpAux]
      split_ifs with hm
      · rw [map_bchCoord φ hstrict, ih]
        congr 1; ext j
        by_cases hj : j = ⟨m, hm⟩
        · subst hj; simp
        · simp [Pi.single_eq_of_ne hj]
      · exact congrFun ih i
  exact congrFun (haux d) r

theorem map_expToMalcev {d : ℕ} {A B : Type*} [CommRing A] [Algebra ℝ A]
    [CommRing B] [Algebra ℝ B] (φ : A →ₐ[ℝ] B) {c : Fin d → Fin d → Fin d → ℝ}
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0) (x : Fin d → A) (r : Fin d) :
    φ (expToMalcev c x r) = expToMalcev c (φ ∘ x) r := by
  have h : malcevToExp c (φ ∘ expToMalcev c x) = φ ∘ x := by
    ext i
    rw [← map_malcevToExp φ hstrict, malcevToExp_expToMalcev hstrict]
    rfl
  have := congrArg (expToMalcev c) h
  rw [expToMalcev_malcevToExp hstrict] at this
  exact congrFun this r

/-- Second-kind Malcev coordinate group multiplication. -/
noncomputable def malcevMul {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    (c : Fin d → Fin d → Fin d → ℝ) (t u : Fin d → A) : Fin d → A :=
  expToMalcev c (bchCoord c (malcevToExp c t) (malcevToExp c u))

/-- Second-kind Malcev coordinate group inverse. -/
noncomputable def malcevInv {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    (c : Fin d → Fin d → Fin d → ℝ) (t : Fin d → A) : Fin d → A :=
  expToMalcev c (-malcevToExp c t)

lemma malcevMul_def {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    (c : Fin d → Fin d → Fin d → ℝ) (t u : Fin d → A) :
    malcevMul c t u = expToMalcev c (bchCoord c (malcevToExp c t) (malcevToExp c u)) := rfl

lemma malcevInv_def {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    (c : Fin d → Fin d → Fin d → ℝ) (t : Fin d → A) :
    malcevInv c t = expToMalcev c (-malcevToExp c t) := rfl

@[simp] theorem malcevMul_zero_right {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    {c : Fin d → Fin d → Fin d → ℝ}
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0) (t : Fin d → A) :
    malcevMul c t 0 = t := by
  rw [malcevMul_def, malcevToExp_zero hstrict, bchCoord_zero_right hstrict,
    expToMalcev_malcevToExp hstrict]

theorem malcevMul_zero_left {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    {c : Fin d → Fin d → Fin d → ℝ}
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0)
    (hskew : ∀ i j r : Fin d, c i j r = -c j i r) (u : Fin d → A) :
    malcevMul c 0 u = u := by
  rw [malcevMul_def, malcevToExp_zero hstrict, bchCoord_zero_left hstrict hskew,
    expToMalcev_malcevToExp hstrict]

theorem malcevMul_inv_right {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    {c : Fin d → Fin d → Fin d → ℝ}
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0)
    (hskew : ∀ i j r : Fin d, c i j r = -c j i r) (t : Fin d → A) :
    malcevMul c t (malcevInv c t) = 0 := by
  rw [malcevMul_def, malcevInv_def, malcevToExp_expToMalcev hstrict,
    bchCoord_neg_right hstrict hskew, expToMalcev_zero hstrict]

theorem malcevMul_inv_left {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    {c : Fin d → Fin d → Fin d → ℝ}
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0)
    (hskew : ∀ i j r : Fin d, c i j r = -c j i r) (t : Fin d → A) :
    malcevMul c (malcevInv c t) t = 0 := by
  rw [malcevMul_def, malcevInv_def, malcevToExp_expToMalcev hstrict,
    bchCoord_neg_left hstrict hskew, expToMalcev_zero hstrict]

theorem malcevMul_assoc {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    {c : Fin d → Fin d → Fin d → ℝ}
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0)
    (hassoc : ∀ x y z : Fin d → A,
      bchCoord c (bchCoord c x y) z = bchCoord c x (bchCoord c y z))
    (t u v : Fin d → A) :
    malcevMul c (malcevMul c t u) v = malcevMul c t (malcevMul c u v) := by
  simp only [malcevMul_def, malcevToExp_expToMalcev hstrict, hassoc]

theorem malcevMul_congr_le {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    {c : Fin d → Fin d → Fin d → ℝ}
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0)
    {t₁ t₂ u₁ u₂ : Fin d → A} {r : Fin d}
    (ht : ∀ i : Fin d, i.val ≤ r.val → t₁ i = t₂ i)
    (hu : ∀ i : Fin d, i.val ≤ r.val → u₁ i = u₂ i) :
    malcevMul c t₁ u₁ r = malcevMul c t₂ u₂ r := by
  rw [malcevMul_def, malcevMul_def]
  refine expToMalcev_congr_le c fun i hi ↦ ?_
  refine bchCoord_congr_le hstrict fun j hj ↦ ?_
  exact ⟨malcevToExp_congr_le hstrict fun k hk ↦ ht k (hk.trans (hj.trans hi)),
    malcevToExp_congr_le hstrict fun k hk ↦ hu k (hk.trans (hj.trans hi))⟩

/-- Strictly lower-triangular remainder formula for `malcevMul`:
$(t \cdot u)_r = t_r + u_r + (\mathrm{trunc}_r(t) \cdot \mathrm{trunc}_r(u))_r$. -/
theorem malcevMul_eq_add_rem {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    {c : Fin d → Fin d → Fin d → ℝ}
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0)
    (t u : Fin d → A) (r : Fin d) :
    malcevMul c t u r = t r + u r + malcevMul c (truncFin r t) (truncFin r u) r := by
  have heL := expToMalcev_eq_add_rem c (bchCoord c (malcevToExp c t) (malcevToExp c u)) r
  have heR := expToMalcev_eq_add_rem c
    (bchCoord c (malcevToExp c (truncFin r t)) (malcevToExp c (truncFin r u))) r
  have htr_z : truncFin r (bchCoord c (malcevToExp c t) (malcevToExp c u)) =
      truncFin r (bchCoord c (malcevToExp c (truncFin r t)) (malcevToExp c (truncFin r u))) := by
    ext i
    by_cases hi : i.val < r.val
    · rw [truncFin_apply_of_lt hi, truncFin_apply_of_lt hi]
      refine bchCoord_congr_le hstrict fun j hj ↦ ?_
      exact ⟨malcevToExp_congr_le hstrict fun k hk ↦
          (truncFin_apply_of_lt (lt_of_le_of_lt (hk.trans hj) hi) t).symm,
        malcevToExp_congr_le hstrict fun k hk ↦
          (truncFin_apply_of_lt (lt_of_le_of_lt (hk.trans hj) hi) u).symm⟩
    · rw [truncFin_apply_of_le (not_lt.mp hi), truncFin_apply_of_le (not_lt.mp hi)]
  have htr_t : truncFin r (malcevToExp c t) = truncFin r (malcevToExp c (truncFin r t)) := by
    ext i
    by_cases hi : i.val < r.val
    · rw [truncFin_apply_of_lt hi, truncFin_apply_of_lt hi]
      exact malcevToExp_congr_le hstrict fun k hk ↦
        (truncFin_apply_of_lt (lt_of_le_of_lt hk hi) t).symm
    · rw [truncFin_apply_of_le (not_lt.mp hi), truncFin_apply_of_le (not_lt.mp hi)]
  have htr_u : truncFin r (malcevToExp c u) = truncFin r (malcevToExp c (truncFin r u)) := by
    ext i
    by_cases hi : i.val < r.val
    · rw [truncFin_apply_of_lt hi, truncFin_apply_of_lt hi]
      exact malcevToExp_congr_le hstrict fun k hk ↦
        (truncFin_apply_of_lt (lt_of_le_of_lt hk hi) u).symm
    · rw [truncFin_apply_of_le (not_lt.mp hi), truncFin_apply_of_le (not_lt.mp hi)]
  have hbL := bchCoord_eq_add_rem hstrict (malcevToExp c t) (malcevToExp c u) r
  have hbR := bchCoord_eq_add_rem hstrict (malcevToExp c (truncFin r t))
    (malcevToExp c (truncFin r u)) r
  rw [malcevMul_def, malcevMul_def, heL, heR, htr_z, hbL, hbR, htr_t, htr_u,
    malcevToExp_eq_add_rem hstrict t r, malcevToExp_eq_add_rem hstrict u r]
  ring

theorem malcevInv_eq_neg_rem {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    {c : Fin d → Fin d → Fin d → ℝ}
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0)
    (t : Fin d → A) (r : Fin d) :
    malcevInv c t r = -t r + malcevInv c (truncFin r t) r := by
  have heL := expToMalcev_eq_add_rem c (-malcevToExp c t) r
  have heR := expToMalcev_eq_add_rem c (-malcevToExp c (truncFin r t)) r
  have htr : truncFin r (-malcevToExp c t) = truncFin r (-malcevToExp c (truncFin r t)) := by
    ext i
    by_cases hi : i.val < r.val
    · rw [truncFin_apply_of_lt hi, truncFin_apply_of_lt hi, Pi.neg_apply, Pi.neg_apply]
      congr 1
      exact malcevToExp_congr_le hstrict fun k hk ↦
        (truncFin_apply_of_lt (lt_of_le_of_lt hk hi) t).symm
    · rw [truncFin_apply_of_le (not_lt.mp hi), truncFin_apply_of_le (not_lt.mp hi)]
  rw [malcevInv_def, malcevInv_def, heL, heR, htr, Pi.neg_apply, Pi.neg_apply,
    malcevToExp_eq_add_rem hstrict t r]
  ring

theorem map_malcevMul {d : ℕ} {A B : Type*} [CommRing A] [Algebra ℝ A]
    [CommRing B] [Algebra ℝ B] (φ : A →ₐ[ℝ] B) {c : Fin d → Fin d → Fin d → ℝ}
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0) (t u : Fin d → A) (r : Fin d) :
    φ (malcevMul c t u r) = malcevMul c (φ ∘ t) (φ ∘ u) r := by
  rw [malcevMul_def, malcevMul_def, map_expToMalcev φ hstrict]
  have h1 : (φ ∘ bchCoord c (malcevToExp c t) (malcevToExp c u)) =
      bchCoord c (malcevToExp c (φ ∘ t)) (malcevToExp c (φ ∘ u)) := by
    ext i
    rw [Function.comp_apply, map_bchCoord φ hstrict]
    congr 1 <;> exact funext fun j ↦ map_malcevToExp φ hstrict _ j
  rw [h1]

theorem map_malcevInv {d : ℕ} {A B : Type*} [CommRing A] [Algebra ℝ A]
    [CommRing B] [Algebra ℝ B] (φ : A →ₐ[ℝ] B) {c : Fin d → Fin d → Fin d → ℝ}
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0) (t : Fin d → A) (r : Fin d) :
    φ (malcevInv c t r) = malcevInv c (φ ∘ t) r := by
  rw [malcevInv_def, malcevInv_def, map_expToMalcev φ hstrict]
  have h1 : (φ ∘ (-malcevToExp c t)) = -malcevToExp c (φ ∘ t) := by
    ext i; simp [map_malcevToExp φ hstrict]
  rw [h1]

theorem malcevToExp_smul_scale {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    {c : Fin d → Fin d → Fin d → ℝ}
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0)
    (lam : ℝ) (t : Fin d → A) (r : Fin d) :
    malcevToExp c (fun i ↦ algebraMap ℝ A lam * t i) r =
      algebraMap ℝ A lam * malcevToExp (fun i j k ↦ lam * c i j k) t r := by
  have haux : ∀ m : ℕ, malcevToExpAux c (fun i ↦ algebraMap ℝ A lam * t i) m =
      fun i ↦ algebraMap ℝ A lam * malcevToExpAux (fun a b k ↦ lam * c a b k) t m i := by
    intro m; induction m with
    | zero => ext i; simp [malcevToExpAux]
    | succ m ih =>
      ext i
      simp only [malcevToExpAux]
      split_ifs with hm
      · rw [ih]
        have hsing : Pi.single (M := fun _ : Fin d ↦ A) ⟨m, hm⟩ (algebraMap ℝ A lam * t ⟨m, hm⟩) =
            fun j ↦ algebraMap ℝ A lam *
              Pi.single (M := fun _ : Fin d ↦ A) ⟨m, hm⟩ (t ⟨m, hm⟩) j := by
          ext j
          by_cases hj : j = ⟨m, hm⟩
          · subst hj; simp
          · simp [Pi.single_eq_of_ne hj]
        rw [hsing, bchCoord_smul_scale hstrict]
      · exact congrFun ih i
  exact congrFun (haux d) r

theorem expToMalcev_smul_scale {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    {c : Fin d → Fin d → Fin d → ℝ}
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0)
    (lam : ℝ) (x : Fin d → A) (r : Fin d) :
    expToMalcev c (fun i ↦ algebraMap ℝ A lam * x i) r =
      algebraMap ℝ A lam * expToMalcev (fun i j k ↦ lam * c i j k) x r := by
  have hstrict' : ∀ i j r : Fin d, r ≤ max i j → lam * c i j r = 0 := fun i j r h ↦ by
    simp [hstrict i j r h]
  have h : malcevToExp c (fun i ↦ algebraMap ℝ A lam *
      expToMalcev (fun a b k ↦ lam * c a b k) x i) =
      fun i ↦ algebraMap ℝ A lam * x i := by
    ext i
    rw [malcevToExp_smul_scale hstrict, malcevToExp_expToMalcev hstrict']
  have := congrArg (expToMalcev c) h
  rw [expToMalcev_malcevToExp hstrict] at this
  exact (congrFun this r).symm

end QuotientGroup
