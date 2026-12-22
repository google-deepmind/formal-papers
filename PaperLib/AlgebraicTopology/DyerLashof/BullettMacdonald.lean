module

public import PaperLib.AlgebraicTopology.DyerLashof.Defs

import Mathlib.Data.Nat.Choose.Lucas

/-!
# Bullett–Macdonald Symmetry, Multivariate Steenrod Adem Relations, and Serre Triangularity
Bullett–Macdonald polynomial symmetry over $\mathbb{Z}/2\mathbb{Z}$, numerical and multivariate
polynomial Steenrod Adem relations, and Serre's dyadic-monomial triangularity and linear
independence for Cartan–Serre $2$-admissible chains of Steenrod squares.

## Main declarations
- `bullettMacdonaldPoly`, `bullettMacdonaldPoly_swap`, `choose_two_pow_sub_one_sub_zmod_two`,
  `choose_two_pow_add_zmod_two`: Bullett–Macdonald polynomial $F_{m, N}(s, t)$, swap symmetry, and
  mod-$2$ Lucas congruences.
- `mvTotalSteenrodSq`, `mvSteenrodSq`, `mvSteenrodWord`, `mvSteenrodSq_adem`,
  `mvSteenrodSq_comp_adem`, `mvSteenrodWord_adem`, `choose_mul_choose_eq_sum_ademCoeff`,
  `mvSteenrodSq_sub_eq_sum_kudoArakiCoeff`: multivariate Steenrod squares, Adem relations,
  numerical Adem identity, and dyadic-shift Kudo–Araki bridge.
- `AdmissibleChainWord`, `serreAlpha`, `serreBlockOffset`, `serreBlock`, `serreExponent`,
  `mvFundamentalProd`, `coeff_serreExponent_mvSteenrodWord_self`,
  `reverse_lex_of_coeff_serreExponent_ne_zero`, `linearIndependent_mvSteenrodWord_fin`,
  `linearIndependent_mvSteenrodWord`: Serre block invariants, triangularity, and linear
  independence (in `namespace AlgebraicTopology`).
-/

@[expose] public section
namespace AlgebraicTopology
section MultivariateSteenrod
/-- Total Steenrod $(\mathbb{Z}/2\mathbb{Z})$-algebra map sending $X_i \mapsto X_i + X_i^2 t$. -/
noncomputable def mvTotalSteenrodSq {σ : Type*} :
    MvPolynomial σ (ZMod 2) →ₐ[ZMod 2] Polynomial (MvPolynomial σ (ZMod 2)) :=
  MvPolynomial.aeval fun i ↦
    Polynomial.C (MvPolynomial.X i) + Polynomial.C (MvPolynomial.X i ^ 2) * Polynomial.X

/-- Definitional equation for `mvTotalSteenrodSq`. -/
lemma mvTotalSteenrodSq_def {σ : Type*} : mvTotalSteenrodSq (σ := σ) = MvPolynomial.aeval fun i ↦
    Polynomial.C (MvPolynomial.X i) + Polynomial.C (MvPolynomial.X i ^ 2) * Polynomial.X := rfl

/-- Total Steenrod square on a polynomial variable: $\mathrm{Sq}_{\mathrm{tot}}(X_i) =
X_i + X_i^2 t$. -/
@[simp, grind =] theorem mvTotalSteenrodSq_X {σ : Type*} (i : σ) :
    mvTotalSteenrodSq (MvPolynomial.X i : MvPolynomial σ (ZMod 2)) =
      Polynomial.C (MvPolynomial.X i) + Polynomial.C (MvPolynomial.X i ^ 2) * Polynomial.X :=
  MvPolynomial.aeval_X _ i

/-- Total Steenrod square fixes scalar polynomials:
$\mathrm{Sq}_{\mathrm{tot}}(C(c)) = C(C(c))$. -/
@[grind =] theorem mvTotalSteenrodSq_C {σ : Type*} (c : ZMod 2) :
    mvTotalSteenrodSq (MvPolynomial.C c : MvPolynomial σ (ZMod 2)) =
      Polynomial.C (MvPolynomial.C c) := by
  rw [mvTotalSteenrodSq_def, MvPolynomial.aeval_C]
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) c with rfl | rfl <;> simp

/-- The $a$-th Steenrod square $\mathrm{Sq}^a$ extracting $[t^a]\,\mathrm{Sq}_{\mathrm{tot}}$. -/
noncomputable def mvSteenrodSq {σ : Type*} (a : ℕ) :
    Module.End (ZMod 2) (MvPolynomial σ (ZMod 2)) :=
  ((Polynomial.lcoeff (MvPolynomial σ (ZMod 2)) a).restrictScalars (ZMod 2)).comp
    mvTotalSteenrodSq.toLinearMap

/-- Definitional equation for `mvSteenrodSq`. -/
lemma mvSteenrodSq_def {σ : Type*} (a : ℕ) : mvSteenrodSq (σ := σ) a =
    ((Polynomial.lcoeff (MvPolynomial σ (ZMod 2)) a).restrictScalars (ZMod 2)).comp
      mvTotalSteenrodSq.toLinearMap := rfl

/-- Evaluation of `mvSteenrodSq a` as the degree-$a$ coefficient of `mvTotalSteenrodSq P`. -/
theorem mvSteenrodSq_apply {σ : Type*} (a : ℕ) (P : MvPolynomial σ (ZMod 2)) :
    mvSteenrodSq a P = (mvTotalSteenrodSq P).coeff a := rfl

/-- The zeroth Steenrod square acts as the identity on multivariate polynomials. -/
@[simp, grind =] theorem mvSteenrodSq_zero_apply {σ : Type*} (P : MvPolynomial σ (ZMod 2)) :
    mvSteenrodSq 0 P = P := by
  have hhom : Polynomial.constantCoeff.comp (mvTotalSteenrodSq (σ := σ)).toRingHom =
      RingHom.id (MvPolynomial σ (ZMod 2)) := MvPolynomial.ringHom_ext
    (fun c ↦ by rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) c with rfl | rfl <;> simp)
    (fun i ↦ by simp)
  exact RingHom.congr_fun hhom P

/-- As a linear endomorphism, $\mathrm{Sq}^0 = 1$. -/
theorem mvSteenrodSq_zero_eq_one {σ : Type*} : mvSteenrodSq (σ := σ) 0 = 1 :=
  LinearMap.ext mvSteenrodSq_zero_apply

/-- Action of $\mathrm{Sq}^a$ on the unit polynomial $1$. -/
@[simp, grind =] theorem mvSteenrodSq_one {σ : Type*} (a : ℕ) :
    mvSteenrodSq a (1 : MvPolynomial σ (ZMod 2)) = if a = 0 then 1 else 0 := by
  rw [mvSteenrodSq_apply, map_one, Polynomial.coeff_one]

/-- Action of $\mathrm{Sq}^a$ on a constant polynomial `MvPolynomial.C c`. -/
@[simp, grind =] theorem mvSteenrodSq_C {σ : Type*} (a : ℕ) (c : ZMod 2) :
    mvSteenrodSq a (MvPolynomial.C c : MvPolynomial σ (ZMod 2)) =
      if a = 0 then MvPolynomial.C c else 0 := by
  rw [mvSteenrodSq_apply, mvTotalSteenrodSq_C, Polynomial.coeff_C]

/-- Action of $\mathrm{Sq}^a$ on a single variable $X_i$. -/
@[simp, grind =] theorem mvSteenrodSq_X {σ : Type*} (a : ℕ) (i : σ) :
    mvSteenrodSq a (MvPolynomial.X i : MvPolynomial σ (ZMod 2)) =
      if a = 0 then MvPolynomial.X i else if a = 1 then MvPolynomial.X i ^ 2 else 0 := by
  rw [mvSteenrodSq_apply, mvTotalSteenrodSq_X, Polynomial.coeff_add, Polynomial.coeff_C,
    Polynomial.coeff_C_mul_X]; rcases a with _ | _ | a <;> simp

/-- Action of $\mathrm{Sq}^a$ on a variable power $X_i^m$:
$\mathrm{Sq}^a(X_i^m) = \binom{m}{a} X_i^{m + a}$. -/
@[simp low, grind =] theorem mvSteenrodSq_X_pow {σ : Type*} (a : ℕ) (i : σ) (m : ℕ) :
    mvSteenrodSq a (MvPolynomial.X i ^ m : MvPolynomial σ (ZMod 2)) =
      (m.choose a : ZMod 2) • MvPolynomial.X i ^ (m + a) := by
  let x : MvPolynomial σ (ZMod 2) := MvPolynomial.X i
  have hpow : (Polynomial.C x + Polynomial.C (x ^ 2) * Polynomial.X) ^ m =
      ∑ q ∈ Finset.range (m + 1), Polynomial.C ((m.choose q : ZMod 2) • x ^ (m + q)) *
        Polynomial.X ^ q := by
    rw [add_comm, add_pow]; refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hqm : q ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    rw [mul_pow, ← map_pow Polynomial.C, ← map_pow Polynomial.C, ← pow_mul,
      ← map_natCast Polynomial.C, mul_assoc (Polynomial.C _), mul_comm (Polynomial.X ^ q),
      ← mul_assoc, ← map_mul Polynomial.C, ← pow_add, (by omega : 2 * q + (m - q) = m + q),
      mul_comm _ (Polynomial.C _), ← mul_assoc, ← map_mul Polynomial.C, Algebra.smul_def,
      map_natCast]
  rw [mvSteenrodSq_apply, map_pow, mvTotalSteenrodSq_X, hpow, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with ham
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_smul]

/-- Action of $\mathrm{Sq}^a$ on a $2$-power $X_i^{2^d}$. -/
@[simp high, grind =] theorem mvSteenrodSq_X_two_pow {σ : Type*} (a : ℕ) (i : σ) (d : ℕ) :
    mvSteenrodSq a (MvPolynomial.X i ^ (2 ^ d) : MvPolynomial σ (ZMod 2)) =
      if a = 0 then MvPolynomial.X i ^ (2 ^ d)
      else if a = 2 ^ d then MvPolynomial.X i ^ (2 ^ (d + 1)) else 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [mvSteenrodSq_apply, map_pow, mvTotalSteenrodSq_X, add_pow_char_pow _ _ 2 d, mul_pow,
    ← map_pow Polynomial.C, ← map_pow Polynomial.C, ← pow_mul,
    (by ring : 2 * 2 ^ d = 2 ^ (d + 1)), Polynomial.coeff_add, Polynomial.coeff_C,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  have hpos : 0 < 2 ^ d := Nat.two_pow_pos d
  by_cases ha0 : a = 0
  · subst ha0
    rw [ite_eq_left rfl, ite_eq_right (Nat.ne_of_gt hpos).symm, mul_zero, add_zero, ite_eq_left rfl]
  · rw [ite_eq_right ha0, zero_add]; split_ifs <;> simp

/-- Cartan formula $\mathrm{Sq}^a(P Q) = \sum_{i=0}^a \mathrm{Sq}^i(P)\,\mathrm{Sq}^{a-i}(Q)$. -/
theorem mvSteenrodSq_mul {σ : Type*} (a : ℕ) (P Q : MvPolynomial σ (ZMod 2)) :
    mvSteenrodSq a (P * Q) =
      ∑ i ∈ Finset.range (a + 1), mvSteenrodSq i P * mvSteenrodSq (a - i) Q := by
  rw [mvSteenrodSq_apply, map_mul, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]; rfl

/-- Iterated Steenrod word endomorphism $\mathrm{Sq}^A$ on $(\mathbb{Z}/2\mathbb{Z})[X_i]$. -/
noncomputable def mvSteenrodWord {σ : Type*} :
    List ℕ → Module.End (ZMod 2) (MvPolynomial σ (ZMod 2))
  | [] => 1 | a :: A' => mvSteenrodSq a ∘ₗ mvSteenrodWord A'

/-- Definitional equation for `mvSteenrodWord`. -/
lemma mvSteenrodWord_def {σ : Type*} (A : List ℕ) : mvSteenrodWord (σ := σ) A =
    match A with | [] => 1 | a :: A' => mvSteenrodSq a ∘ₗ mvSteenrodWord A' := by cases A <;> rfl

/-- The empty word acts as the identity endomorphism. -/
@[simp, grind =] theorem mvSteenrodWord_nil {σ : Type*} : mvSteenrodWord (σ := σ) [] = 1 := rfl

/-- Cons recursion for `mvSteenrodWord` as linear-map composition. -/
@[simp, grind =] theorem mvSteenrodWord_cons {σ : Type*} (a : ℕ) (A' : List ℕ) :
    mvSteenrodWord (σ := σ) (a :: A') = mvSteenrodSq a ∘ₗ mvSteenrodWord A' := rfl

/-- Word concatenation corresponds to composition of `mvSteenrodWord` endomorphisms. -/
@[simp, grind =] theorem mvSteenrodWord_append {σ : Type*} (A B : List ℕ) :
    mvSteenrodWord (σ := σ) (A ++ B) = mvSteenrodWord A ∘ₗ mvSteenrodWord B := by
  induction A with
  | nil => exact LinearMap.ext fun _ ↦ rfl
  | cons a A' ih => rw [List.cons_append, mvSteenrodWord_cons, mvSteenrodWord_cons, ih]; rfl

/-- Applying the empty Steenrod word fixes every polynomial $P$. -/
theorem mvSteenrodWord_nil_apply {σ : Type*} (P : MvPolynomial σ (ZMod 2)) :
    mvSteenrodWord [] P = P := rfl

/-- Pointwise cons evaluation of `mvSteenrodWord`. -/
theorem mvSteenrodWord_cons_apply {σ : Type*} (a : ℕ) (A' : List ℕ) (P : MvPolynomial σ (ZMod 2)) :
    mvSteenrodWord (a :: A') P = mvSteenrodSq a (mvSteenrodWord A' P) := rfl

/-- Pointwise concatenation evaluation of `mvSteenrodWord`. -/
theorem mvSteenrodWord_append_apply {σ : Type*} (A B : List ℕ) (P : MvPolynomial σ (ZMod 2)) :
    mvSteenrodWord (A ++ B) P = mvSteenrodWord A (mvSteenrodWord B P) := by
  rw [mvSteenrodWord_append, LinearMap.comp_apply]

private lemma mvSteenrodSq_algHom_of_X {σ τ : Type*}
    (φ : MvPolynomial σ (ZMod 2) →ₐ[ZMod 2] MvPolynomial τ (ZMod 2))
    (hX : ∀ i : σ, mvTotalSteenrodSq (φ (MvPolynomial.X i)) =
      Polynomial.C (φ (MvPolynomial.X i)) + Polynomial.C (φ (MvPolynomial.X i) ^ 2) * Polynomial.X)
    (a : ℕ) (P : MvPolynomial σ (ZMod 2)) : mvSteenrodSq a (φ P) = φ (mvSteenrodSq a P) := by
  have hP := AlgHom.congr_fun (MvPolynomial.algHom_ext fun i ↦ by simp [AlgHom.comp_apply, hX i] :
    mvTotalSteenrodSq.comp φ = (Polynomial.mapAlgHom φ).comp mvTotalSteenrodSq) P
  simp only [AlgHom.comp_apply] at hP; rw [mvSteenrodSq_apply, hP]
  change (Polynomial.map φ.toRingHom (mvTotalSteenrodSq P)).coeff a = φ (mvSteenrodSq a P)
  rw [Polynomial.coeff_map, ← mvSteenrodSq_apply]; rfl

/-- Naturality of `mvSteenrodSq` under variable renaming `MvPolynomial.rename f`. -/
@[simp, grind =] theorem mvSteenrodSq_rename {σ τ : Type*} (f : σ → τ) (a : ℕ)
    (P : MvPolynomial σ (ZMod 2)) :
    mvSteenrodSq a (MvPolynomial.rename f P) = MvPolynomial.rename f (mvSteenrodSq a P) :=
  mvSteenrodSq_algHom_of_X (MvPolynomial.rename f) (fun i ↦ by simp) a P

/-- Naturality of `mvSteenrodWord` under variable renaming `MvPolynomial.rename f`. -/
@[simp, grind =] theorem mvSteenrodWord_rename {σ τ : Type*} (f : σ → τ) (A : List ℕ)
    (P : MvPolynomial σ (ZMod 2)) :
    mvSteenrodWord A (MvPolynomial.rename f P) = MvPolynomial.rename f (mvSteenrodWord A P) := by
  induction A with
  | nil => rfl
  | cons a A' ih =>
    rw [mvSteenrodWord_cons_apply, mvSteenrodWord_cons_apply, ih, mvSteenrodSq_rename]

/-- Evaluating variables to variables or $0$ commutes with `mvSteenrodSq`. -/
theorem mvSteenrodSq_aeval_of_eq_X_or_zero {σ τ : Type*} (g : σ → MvPolynomial τ (ZMod 2))
    (hg : ∀ i : σ, (∃ j : τ, g i = MvPolynomial.X j) ∨ g i = 0) (a : ℕ)
    (P : MvPolynomial σ (ZMod 2)) :
    mvSteenrodSq a (MvPolynomial.aeval g P) = MvPolynomial.aeval g (mvSteenrodSq a P) := by
  refine mvSteenrodSq_algHom_of_X (MvPolynomial.aeval g) (fun i ↦ ?_) a P
  rw [MvPolynomial.aeval_X]; rcases hg i with ⟨j, hj⟩ | hz
  · rw [hj, mvTotalSteenrodSq_X]
  · rw [hz, map_zero, zero_pow (by decide), map_zero, zero_mul, add_zero]

/-- Evaluating variables to variables or $0$ commutes with `mvSteenrodWord`. -/
theorem mvSteenrodWord_aeval_of_eq_X_or_zero {σ τ : Type*} (g : σ → MvPolynomial τ (ZMod 2))
    (hg : ∀ i : σ, (∃ j : τ, g i = MvPolynomial.X j) ∨ g i = 0) (A : List ℕ)
    (P : MvPolynomial σ (ZMod 2)) :
    mvSteenrodWord A (MvPolynomial.aeval g P) = MvPolynomial.aeval g (mvSteenrodWord A P) := by
  induction A with
  | nil => rfl
  | cons a A' ih =>
    rw [mvSteenrodWord_cons_apply, mvSteenrodWord_cons_apply, ih,
      mvSteenrodSq_aeval_of_eq_X_or_zero g hg a]

/-- Bullett–Macdonald polynomial $F_{m, N}(s, t) \in (\mathbb{Z}/2\mathbb{Z})[s, t]$. -/
noncomputable def bullettMacdonaldPoly (m N : ℕ) : MvPolynomial (Fin 2) (ZMod 2) :=
  ∑ q ∈ Finset.range (N + 1), ((m.choose q : ZMod 2) * ((m + q).choose (N - q) : ZMod 2)) •
    (MvPolynomial.X 1 ^ (2 * q) * MvPolynomial.X 0 ^ (N - q) *
      (MvPolynomial.X 0 + MvPolynomial.X 1) ^ (N - q))

/-- Definitional equation for `bullettMacdonaldPoly`. -/
lemma bullettMacdonaldPoly_def (m N : ℕ) : bullettMacdonaldPoly m N = ∑ q ∈ Finset.range (N + 1),
    ((m.choose q : ZMod 2) * ((m + q).choose (N - q) : ZMod 2)) •
      (MvPolynomial.X 1 ^ (2 * q) * MvPolynomial.X 0 ^ (N - q) *
        (MvPolynomial.X 0 + MvPolynomial.X 1) ^ (N - q)) := rfl

/-- At $N = 0$, the Bullett–Macdonald polynomial $F_{m, 0}$ equals $1$. -/
@[simp, grind =] theorem bullettMacdonaldPoly_zero_right (m : ℕ) :
    bullettMacdonaldPoly m 0 = 1 := by simp [bullettMacdonaldPoly_def]

private noncomputable def mvSteenrodTwist {σ R : Type*} [CommSemiring R] (u : R) :
    MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  MvPolynomial.aeval fun i ↦ MvPolynomial.X i + MvPolynomial.C u * MvPolynomial.X i ^ 2

private lemma mvSteenrodTwist_comp_eq {σ R : Type*} [CommSemiring R] [CharP R 2]
    {u v u' v' : R} (hadd : u + v = u' + v') (hmul : u * v ^ 2 = u' * v' ^ 2) :
    (mvSteenrodTwist (σ := σ) v).comp (mvSteenrodTwist u) =
      (mvSteenrodTwist v').comp (mvSteenrodTwist u') := by
  refine MvPolynomial.algHom_ext fun i ↦ ?_
  have expand : ∀ a b : R,
      mvSteenrodTwist b (mvSteenrodTwist a (MvPolynomial.X i : MvPolynomial σ R)) =
        MvPolynomial.X i + MvPolynomial.C (a + b) * MvPolynomial.X i ^ 2 +
          MvPolynomial.C (a * b ^ 2) * MvPolynomial.X i ^ 4 := fun a b ↦ by
    simp only [mvSteenrodTwist, MvPolynomial.aeval_X, map_add, map_mul, map_pow,
      MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, CharTwo.add_sq]; ring
  simp only [AlgHom.comp_apply, expand, hadd, hmul]

private lemma mvSteenrodTwist_map_C {σ : Type*}
    (u : MvPolynomial (Fin 2) (ZMod 2)) (P : MvPolynomial σ (ZMod 2)) (M : ℕ) :
    mvSteenrodTwist u (MvPolynomial.map MvPolynomial.C P) =
      ∑ q ∈ Finset.range (M + 1) ∪ (mvTotalSteenrodSq P).support,
        MvPolynomial.C (u ^ q) * MvPolynomial.map MvPolynomial.C (mvSteenrodSq q P) := by
  have hhom : ((mvSteenrodTwist (σ := σ) u).toRingHom).comp (MvPolynomial.map MvPolynomial.C) =
      (Polynomial.eval₂RingHom (MvPolynomial.map MvPolynomial.C) (MvPolynomial.C u)).comp
        mvTotalSteenrodSq.toRingHom := MvPolynomial.ringHom_ext
    (fun c ↦ by rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) c with rfl | rfl <;> simp)
    (fun i ↦ by
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.map_X,
        mvSteenrodTwist, MvPolynomial.aeval_X, mvTotalSteenrodSq_X, map_add, map_mul, map_pow,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X]; ring)
  have hP := RingHom.congr_fun hhom P
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum, Polynomial.sum_def] at hP
  rw [hP, Finset.sum_congr rfl fun q _ ↦ by
    rw [← map_pow MvPolynomial.C, mul_comm, ← mvSteenrodSq_apply]]
  exact Finset.sum_subset Finset.subset_union_right fun q _ hnot ↦ by
    rw [show mvSteenrodSq q P = 0 from Polynomial.notMem_support_iff.mp hnot, map_zero, mul_zero]

private lemma sum_steenrodTwist_eq_range {σ M : Type*} [AddCommMonoid M] [Module (ZMod 2) M]
    (π : MvPolynomial (Fin 2) (ZMod 2) →ₗ[ZMod 2] M) (P : MvPolynomial σ (ZMod 2)) (ν : σ →₀ ℕ)
    (N : ℕ) {u v u' v' : MvPolynomial (Fin 2) (ZMod 2)} (hadd : u + v = u' + v')
    (hmul : u * v ^ 2 = u' * v' ^ 2) (hz : ∀ q r, q + r ≠ N →
      (mvSteenrodSq r (mvSteenrodSq q P)).coeff ν • π (u ^ q * v ^ r) = 0 ∧
      (mvSteenrodSq r (mvSteenrodSq q P)).coeff ν • π (u' ^ q * v' ^ r) = 0) :
    ∑ q ∈ Finset.range (N + 1),
        (mvSteenrodSq (N - q) (mvSteenrodSq q P)).coeff ν • π (u ^ q * v ^ (N - q)) =
      ∑ q ∈ Finset.range (N + 1),
        (mvSteenrodSq (N - q) (mvSteenrodSq q P)).coeff ν • π (u' ^ q * v' ^ (N - q)) := by
  have heval : ∀ (a b : MvPolynomial (Fin 2) (ZMod 2)),
      (∀ q r, q + r ≠ N → (mvSteenrodSq r (mvSteenrodSq q P)).coeff ν • π (a ^ q * b ^ r) = 0) →
      π ((mvSteenrodTwist b (mvSteenrodTwist a (MvPolynomial.map MvPolynomial.C P))).coeff ν) =
        ∑ q ∈ Finset.range (N + 1),
          (mvSteenrodSq (N - q) (mvSteenrodSq q P)).coeff ν • π (a ^ q * b ^ (N - q)) :=
    fun a b hzab ↦ by
      have hterm : ∀ q r, π ((MvPolynomial.C (a ^ q) * (MvPolynomial.C (b ^ r) *
          MvPolynomial.map MvPolynomial.C (mvSteenrodSq r (mvSteenrodSq q P)))).coeff ν) =
          (mvSteenrodSq r (mvSteenrodSq q P)).coeff ν • π (a ^ q * b ^ r) := fun q r ↦ by
        rw [← mul_assoc, ← map_mul MvPolynomial.C, MvPolynomial.coeff_C_mul,
          MvPolynomial.coeff_map, mul_comm, MvPolynomial.C_mul', map_smul]
      rw [mvSteenrodTwist_map_C a P N, map_sum, MvPolynomial.coeff_sum, map_sum,
        ← Finset.sum_subset Finset.subset_union_left]
      · refine Finset.sum_congr rfl fun q hq ↦ ?_; rw [Finset.mem_range] at hq
        rw [map_mul, mvSteenrodTwist, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
          ← mvSteenrodTwist, mvSteenrodTwist_map_C b _ (N - q), Finset.mul_sum,
          MvPolynomial.coeff_sum, map_sum, Finset.sum_eq_single (N - q)
            (fun r _ hr ↦ (hterm q r).trans (hzab q r (by omega)))
            (fun h ↦ (h (Finset.subset_union_left (Finset.mem_range.mpr (by omega)))).elim),
          hterm]
      · intro q _ hnot; rw [Finset.mem_range] at hnot
        rw [map_mul, mvSteenrodTwist, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
          ← mvSteenrodTwist, mvSteenrodTwist_map_C b _ 0, Finset.mul_sum, MvPolynomial.coeff_sum,
          map_sum]
        exact Finset.sum_eq_zero fun r _ ↦ (hterm q r).trans (hzab q r (by omega))
  have hcomp := AlgHom.congr_fun (mvSteenrodTwist_comp_eq (σ := σ) hadd hmul)
    (MvPolynomial.map MvPolynomial.C P)
  simpa only [AlgHom.comp_apply, heval u v (fun q r h ↦ (hz q r h).1),
    heval u' v' (fun q r h ↦ (hz q r h).2)] using congrArg (fun Z ↦ π (Z.coeff ν)) hcomp

/-- Swap symmetry of the Bullett–Macdonald polynomial: $F_{m, N}(t, s) = F_{m, N}(s, t)$. -/
theorem bullettMacdonaldPoly_swap (m N : ℕ) :
    MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (bullettMacdonaldPoly m N) =
      bullettMacdonaldPoly m N := by
  let P₀ : MvPolynomial Unit (ZMod 2) := MvPolynomial.X () ^ m
  let ν₀ : Unit →₀ ℕ := Finsupp.single () (m + N)
  let s₀ : MvPolynomial (Fin 2) (ZMod 2) := MvPolynomial.X 0
  let t₀ : MvPolynomial (Fin 2) (ZMod 2) := MvPolynomial.X 1
  have hcoeff : ∀ q r : ℕ, (mvSteenrodSq r (mvSteenrodSq q P₀)).coeff ν₀ =
      if q + r = N then (m.choose q : ZMod 2) * ((m + q).choose r : ZMod 2) else 0 := fun q r ↦ by
    rw [mvSteenrodSq_X_pow, map_smul, mvSteenrodSq_X_pow, smul_smul,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.smul_monomial, smul_eq_mul, mul_one,
      MvPolynomial.coeff_monomial]
    by_cases hqr : q + r = N
    · rw [ite_eq_left hqr, ite_eq_left (by dsimp only [ν₀]; congr 1; omega)]
    · rw [ite_eq_right hqr, ite_eq_right fun h ↦ hqr (by
        have hv := DFunLike.congr_fun h (); simp only [ν₀, Finsupp.single_eq_same] at hv; omega)]
  have hId := sum_steenrodTwist_eq_range LinearMap.id P₀ ν₀ N
    (u := t₀ ^ 2) (v := s₀ * (s₀ + t₀)) (u' := s₀ ^ 2) (v' := t₀ * (s₀ + t₀)) (by ring) (by ring)
    (fun q r hne ↦ by rw [hcoeff, ite_eq_right hne, zero_smul, zero_smul]; exact ⟨rfl, rfl⟩)
  have hform : ∀ (a b : MvPolynomial (Fin 2) (ZMod 2)),
      (∑ q ∈ Finset.range (N + 1), (mvSteenrodSq (N - q) (mvSteenrodSq q P₀)).coeff ν₀ •
        ((a ^ 2) ^ q * (b * (s₀ + t₀)) ^ (N - q))) =
        ∑ q ∈ Finset.range (N + 1), ((m.choose q : ZMod 2) * ((m + q).choose (N - q) : ZMod 2)) •
          (a ^ (2 * q) * b ^ (N - q) * (s₀ + t₀) ^ (N - q)) := fun a b ↦
    Finset.sum_congr rfl fun q hq ↦ by
      rw [Finset.mem_range] at hq
      rw [hcoeff, ite_eq_left (by omega), ← pow_mul, mul_pow, ← mul_assoc]
  have hswap : MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (bullettMacdonaldPoly m N) =
      ∑ q ∈ Finset.range (N + 1), ((m.choose q : ZMod 2) * ((m + q).choose (N - q) : ZMod 2)) •
        (s₀ ^ (2 * q) * t₀ ^ (N - q) * (s₀ + t₀) ^ (N - q)) := by
    rw [bullettMacdonaldPoly_def, map_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [AlgHom.map_smul_of_tower]; congr 1
    simp only [s₀, t₀, map_mul, map_pow, map_add, MvPolynomial.rename_X, Equiv.swap_apply_left,
      Equiv.swap_apply_right]; rw [add_comm (MvPolynomial.X 1)]
  rw [hswap, ← hform s₀ t₀, bullettMacdonaldPoly_def, ← hform t₀ s₀]; exact hId.symm

/-- Mod-$2$ Lucas vanishing $\binom{2^T - 1 - k}{k} \equiv 0 \pmod 2$ ($1 \le k < 2^T$). -/
theorem choose_two_pow_sub_one_sub_zmod_two {T k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < 2 ^ T) :
    ((2 ^ T - 1 - k).choose k : ZMod 2) = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction T generalizing k with
  | zero => omega
  | succ T ih =>
    have hmod := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (n := 2 ^ (T + 1) - 1 - k) (k := k) (p := 2)
    rw [(ZMod.natCast_eq_natCast_iff _ _ 2).mpr hmod, Nat.cast_mul]
    have hpow : 2 ^ (T + 1) = 2 * 2 ^ T := by ring
    rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1'
    · rw [(by omega : (2 ^ (T + 1) - 1 - k) / 2 = 2 ^ T - 1 - k / 2),
        ih (by omega) (by omega), mul_zero]
    · rw [(by omega : (2 ^ (T + 1) - 1 - k) % 2 = 0), hk1', Nat.choose_zero_succ,
        Nat.cast_zero, zero_mul]

/-- Mod-$2$ dyadic periodicity $\binom{2^T + u}{v} \equiv \binom{u}{v} \pmod 2$ ($v < 2^T$). -/
theorem choose_two_pow_add_zmod_two {T u v : ℕ} (hv : v < 2 ^ T) :
    ((2 ^ T + u).choose v : ZMod 2) = (u.choose v : ZMod 2) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hc := congrArg (fun p : Polynomial (ZMod 2) ↦ p.coeff v)
    (by rw [pow_add, add_pow_char_pow 1 Polynomial.X 2 T, one_pow, add_mul, one_mul] :
      ((1 : Polynomial (ZMod 2)) + Polynomial.X) ^ (2 ^ T + u) =
        (1 + Polynomial.X) ^ u + Polynomial.X ^ (2 ^ T) * (1 + Polynomial.X) ^ u)
  rwa [Polynomial.coeff_one_add_X_pow, Polynomial.coeff_add, Polynomial.coeff_one_add_X_pow,
    Polynomial.coeff_X_pow_mul', ite_eq_right (by omega), add_zero] at hc

private lemma coeff_X_pow_mul_add_pow (e₀ e₁ A B E : ℕ) :
    ((MvPolynomial.X 0 ^ A * MvPolynomial.X 1 ^ B *
      (MvPolynomial.X 0 + MvPolynomial.X 1) ^ E : MvPolynomial (Fin 2) (ZMod 2))).coeff
        (Finsupp.single (0 : Fin 2) e₀ + Finsupp.single (1 : Fin 2) e₁) =
      ∑ j ∈ Finset.range (E + 1),
        if A + j = e₀ ∧ B + (E - j) = e₁ then (E.choose j : ZMod 2) else 0 := by
  have hadd : (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2) :
      MvPolynomial (Fin 2) (ZMod 2)) ^ E = ∑ j ∈ Finset.range (E + 1),
        (E.choose j : ZMod 2) • (MvPolynomial.X 0 ^ j * MvPolynomial.X 1 ^ (E - j)) := by
    rw [add_pow]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Algebra.smul_def, map_natCast, mul_comm]
  rw [hadd, Finset.mul_sum, MvPolynomial.coeff_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpow : MvPolynomial.X (0 : Fin 2) ^ A * MvPolynomial.X 1 ^ B *
      (MvPolynomial.X 0 ^ j * MvPolynomial.X 1 ^ (E - j)) =
      (MvPolynomial.X 0 ^ (A + j) * MvPolynomial.X 1 ^ (B + (E - j)) :
        MvPolynomial (Fin 2) (ZMod 2)) := by rw [pow_add, pow_add]; ring
  rw [mul_smul_comm, hpow, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one,
    MvPolynomial.coeff_monomial]
  exact if_congr (by rw [eq_comm, Finsupp.ext_iff, Fin.forall_fin_two]; simp) rfl rfl

/-- **Multivariate Steenrod Adem relation**: for $0 < a < 2 b$ and any polynomial
$P \in (\mathbb{Z}/2\mathbb{Z})[X_i]_{i \in \sigma}$, $\mathrm{Sq}^a(\mathrm{Sq}^b(P)) =
\sum_{c=0}^{\lfloor a/2 \rfloor} c_{\mathrm{Adem}}(a, b, c)\,
\mathrm{Sq}^{a+b-c}(\mathrm{Sq}^c(P))$. -/
theorem mvSteenrodSq_adem {σ : Type*} {a b : ℕ} (ha : 0 < a) (hab : a < 2 * b)
    (P : MvPolynomial σ (ZMod 2)) :
    mvSteenrodSq a (mvSteenrodSq b P) =
      ∑ c ∈ Finset.range (a / 2 + 1),
        ademCoeff a b c • mvSteenrodSq (a + b - c) (mvSteenrodSq c P) := by
  let T : ℕ := 2 * (a + b) + 1
  have hT : 2 * (a + b) < 2 ^ T := lt_of_lt_of_le (Nat.lt_two_pow_self)
    (Nat.pow_le_pow_right (by decide) (by omega))
  ext ν
  let μ : Fin 2 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 (2 ^ T + 2 * b - 1)
  let π : MvPolynomial (Fin 2) (ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    (MvPolynomial.lcoeff (ZMod 2) μ).comp
      (LinearMap.mulRight (ZMod 2) ((MvPolynomial.X 0 + MvPolynomial.X 1) ^ (2 ^ T - a - 1)))
  have hp1 : ∀ q r, π ((MvPolynomial.X 1 ^ 2) ^ q *
      (MvPolynomial.X 0 * (MvPolynomial.X 0 + MvPolynomial.X 1)) ^ r) =
      if q = b ∧ r = a then 1 else 0 := fun q r ↦ by
    simp only [π, μ, LinearMap.comp_apply, LinearMap.mulRight_apply, MvPolynomial.lcoeff_apply]
    rw [← pow_mul, mul_pow, mul_assoc, mul_assoc (MvPolynomial.X 0 ^ r), ← pow_add,
      (by omega : r + (2 ^ T - a - 1) = r + 2 ^ T - a - 1), ← mul_assoc,
      mul_comm (MvPolynomial.X (1 : Fin 2) ^ (2 * q)), coeff_X_pow_mul_add_pow]
    by_cases hqr : q = b ∧ r = a
    · obtain ⟨rfl, rfl⟩ := hqr; rw [ite_eq_left ⟨rfl, rfl⟩, Finset.sum_eq_single 0
        (fun j _ hj0 ↦ ite_eq_right fun _ ↦ hj0 (by omega))
        (fun h ↦ (h (Finset.mem_range.mpr (Nat.zero_lt_succ _))).elim),
        ite_eq_left ⟨by omega, by omega⟩, Nat.choose_zero_right, Nat.cast_one]
    · rw [ite_eq_right hqr]; refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_range] at hj; split_ifs with hcond
      · rw [(by omega : r + 2 ^ T - a - 1 = 2 ^ T - 1 - j)]
        exact choose_two_pow_sub_one_sub_zmod_two (by omega) (by omega)
      · rfl
  have hp2 : ∀ q r, π ((MvPolynomial.X 0 ^ 2) ^ q *
      (MvPolynomial.X 1 * (MvPolynomial.X 0 + MvPolynomial.X 1)) ^ r) =
      if 2 * q ≤ a ∧ q + r = a + b then ademCoeff a b q else 0 := fun q r ↦ by
    simp only [π, μ, LinearMap.comp_apply, LinearMap.mulRight_apply, MvPolynomial.lcoeff_apply]
    rw [← pow_mul, mul_pow, mul_assoc, mul_assoc (MvPolynomial.X 1 ^ r), ← pow_add,
      (by omega : r + (2 ^ T - a - 1) = r + 2 ^ T - a - 1), ← mul_assoc, coeff_X_pow_mul_add_pow]
    by_cases hqr : 2 * q ≤ a ∧ q + r = a + b
    · rw [ite_eq_left hqr, Finset.sum_eq_single (a - 2 * q)
        (fun j _ hj ↦ ite_eq_right fun _ ↦ hj (by omega))
        (fun h ↦ (h (Finset.mem_range.mpr (by omega))).elim), ite_eq_left ⟨by omega, by omega⟩,
        (by omega : r + 2 ^ T - a - 1 = 2 ^ T + (b - 1 - q)),
        choose_two_pow_add_zmod_two (by omega), ademCoeff_def]
    · rw [ite_eq_right hqr]; refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_range] at hj; exact ite_eq_right fun hcond ↦ hqr ⟨by omega, by omega⟩
  have hId := sum_steenrodTwist_eq_range π P ν (a + b)
    (u := MvPolynomial.X 1 ^ 2) (v := MvPolynomial.X 0 * (MvPolynomial.X 0 + MvPolynomial.X 1))
    (u' := MvPolynomial.X 0 ^ 2) (v' := MvPolynomial.X 1 * (MvPolynomial.X 0 + MvPolynomial.X 1))
    (by ring) (by ring) (fun q r hne ↦ by
      rw [hp1, hp2, ite_eq_right (by omega), ite_eq_right (by omega), smul_zero]; exact ⟨rfl, rfl⟩)
  simp only [hp1, hp2, smul_eq_mul] at hId
  rw [Finset.sum_eq_single b (fun q _ hqb ↦ by rw [ite_eq_right (fun h ↦ hqb h.1), mul_zero])
    (fun h ↦ (h (Finset.mem_range.mpr (by omega))).elim),
    ite_eq_left ⟨rfl, by omega⟩, mul_one, Nat.add_sub_cancel] at hId
  rw [hId, MvPolynomial.coeff_sum, ← Finset.sum_subset
    (Finset.range_mono (Nat.succ_le_succ (by omega : a / 2 ≤ a + b)))]
  · refine Finset.sum_congr rfl fun c hc ↦ ?_
    rw [Finset.mem_range] at hc
    rw [ite_eq_left ⟨by omega, by omega⟩, AddMonoidAlgebra.coeff_smul, smul_apply,
      smul_eq_mul, mul_comm]
  · intro c _ hc_not
    rw [ite_eq_right (fun h ↦ hc_not (Finset.mem_range.mpr (by omega))), mul_zero]

/-- Operator-level Adem relation on `mvSteenrodSq` for $0 < a < 2 b$. -/
theorem mvSteenrodSq_comp_adem {σ : Type*} {a b : ℕ} (ha : 0 < a) (hab : a < 2 * b) :
    mvSteenrodSq (σ := σ) a ∘ₗ mvSteenrodSq b =
      ∑ c ∈ Finset.range (a / 2 + 1),
        ademCoeff a b c • (mvSteenrodSq (a + b - c) ∘ₗ mvSteenrodSq c) :=
  LinearMap.ext fun P ↦ by simp [mvSteenrodSq_adem ha hab P]

/-- Word-level Adem relation inside `mvSteenrodWord` for $0 < a < 2 b$. -/
theorem mvSteenrodWord_adem {σ : Type*} {a b : ℕ} (ha : 0 < a) (hab : a < 2 * b) (A B : List ℕ) :
    mvSteenrodWord (σ := σ) (A ++ [a, b] ++ B) =
      ∑ c ∈ Finset.range (a / 2 + 1),
        ademCoeff a b c • mvSteenrodWord (A ++ [a + b - c, c] ++ B) := by
  refine LinearMap.ext fun P ↦ ?_
  simp only [List.append_assoc, mvSteenrodWord_append_apply, mvSteenrodWord_cons_apply,
    LinearMap.sum_apply, LinearMap.smul_apply]
  rw [mvSteenrodSq_adem ha hab, map_sum]; exact Finset.sum_congr rfl fun c _ ↦ map_smul _ _ _

/-- **Numerical mod-$2$ Adem binomial identity**: for all $m \in \mathbb{N}$ and $0 < a < 2 b$,
$\binom{m}{b} \binom{m + b}{a} \equiv \sum_{c=0}^{\lfloor a/2 \rfloor} c_{\mathrm{Adem}}(a, b, c)
\binom{m}{c} \binom{m + c}{a + b - c} \pmod 2$. -/
theorem choose_mul_choose_eq_sum_ademCoeff (m : ℕ) {a b : ℕ} (ha : 0 < a) (hab : a < 2 * b) :
    (m.choose b : ZMod 2) * ((m + b).choose a : ZMod 2) =
      ∑ c ∈ Finset.range (a / 2 + 1),
        ademCoeff a b c * ((m.choose c : ZMod 2) * ((m + c).choose (a + b - c) : ZMod 2)) := by
  have hadem := mvSteenrodSq_adem (σ := Unit) ha hab (MvPolynomial.X () ^ m)
  simp only [mvSteenrodSq_X_pow, map_smul, smul_smul] at hadem
  have hc := congrArg (fun Q : MvPolynomial Unit (ZMod 2) ↦
    Q.coeff (Finsupp.single () (m + b + a))) hadem
  simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.smul_monomial, smul_eq_mul, mul_one,
    MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, ↓reduceIte] at hc
  rw [hc]; refine Finset.sum_congr rfl fun c hc_mem ↦ ?_
  rw [Finset.mem_range] at hc_mem; rw [ite_eq_left (by congr 1; omega)]

/-- Dyadic-shift bridge between multivariate Steenrod Adem relations and Kudo–Araki–May
coefficients: for $2 s < r$ and $r + s < M$,
$\mathrm{Sq}^{2 M - r}(\mathrm{Sq}^{M - s}(P)) = \sum_{j=0}^{r+s} c_{\mathrm{KA}}(r, s, j)\,
\mathrm{Sq}^{2 M - (r + s - j)}(\mathrm{Sq}^{M - j}(P))$. -/
theorem mvSteenrodSq_sub_eq_sum_kudoArakiCoeff {σ : Type*} {r s M : ℕ}
    (hrs : 2 * s < r) (hM : r + s < M) (P : MvPolynomial σ (ZMod 2)) :
    mvSteenrodSq (2 * M - r) (mvSteenrodSq (M - s) P) =
      ∑ j ∈ Finset.range (r + s + 1),
        kudoArakiCoeff r s j • mvSteenrodSq (2 * M - (r + s - j)) (mvSteenrodSq (M - j) P) := by
  rw [mvSteenrodSq_adem (by omega) (by omega) P]
  let S₁ := (Finset.range ((2 * M - r) / 2 + 1)).filter fun c ↦ ademCoeff (2 * M - r) (M - s) c ≠ 0
  have hsub : ∀ (s₀ : Finset ℕ) (g : ℕ → ZMod 2) (F : ℕ → MvPolynomial σ (ZMod 2)),
      (∑ x ∈ s₀, g x • F x) = ∑ x ∈ s₀.filter (fun x ↦ g x ≠ 0), g x • F x := fun s₀ g F ↦
    (Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnot ↦ by
      rw [Finset.mem_filter, not_and, not_not] at hnot; rw [hnot hx, zero_smul]).symm
  have hc_prop : ∀ c ∈ S₁, M - c ≤ r + s ∧ c ≤ M ∧
      kudoArakiCoeff r s (M - c) = ademCoeff (2 * M - r) (M - s) c := fun c hc ↦ by
    obtain ⟨hc_lt, hc_ne⟩ := Finset.mem_filter.mp hc; rw [Finset.mem_range] at hc_lt
    have hge : 2 * M - r - 2 * c ≤ M - s - 1 - c := by
      by_contra hlt; exact hc_ne (ademCoeff_of_lt (by omega))
    have hshift := kudoArakiCoeff_eq_ademCoeff_shift hrs hM
      (by omega : M - c ≤ r + s) (by omega : r ≤ 2 * (M - c))
    rw [(by omega : M - (M - c) = c)] at hshift; exact ⟨by omega, by omega, hshift⟩
  rw [hsub (Finset.range _) (ademCoeff (2 * M - r) (M - s)),
    hsub (Finset.range _) (kudoArakiCoeff r s)]
  refine Finset.sum_bij' (fun c _ ↦ M - c) (fun j _ ↦ M - j)
    (fun c hc ↦ by
      obtain ⟨hle, _, hshift⟩ := hc_prop c hc
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        hshift ▸ (Finset.mem_filter.mp hc).2⟩)
    (fun j hj ↦ by
      obtain ⟨hj_lt, hj_ne⟩ := Finset.mem_filter.mp hj; rw [Finset.mem_range] at hj_lt
      have hrj := le_two_mul_of_kudoArakiCoeff_ne_zero hj_ne
      have hshift := kudoArakiCoeff_eq_ademCoeff_shift hrs hM (by omega) hrj
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hshift ▸ hj_ne⟩)
    (fun c hc ↦ by have := (hc_prop c hc).2.1; omega)
    (fun j hj ↦ by have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1; omega)
    fun c hc ↦ by
      obtain ⟨_, hcm, hshift⟩ := hc_prop c hc
      rw [hshift, (by omega : M - (M - c) = c),
        (by omega : 2 * M - r + (M - s) - c = 2 * M - (r + s - (M - c)))]
end MultivariateSteenrod
section SerreTriangularity
/-- Length-$k$ sequences $A \in \mathrm{List}(\mathbb{N})$ satisfying $2 a_{r+1} \le a_r$. -/
def AdmissibleChainWord (k : ℕ) : Type :=
  {A : List ℕ // A.length = k ∧ A.IsChain (IsAdmissibleStep 2)}

/-- `AdmissibleChainWord k` has decidable equality. -/
instance instDecidableEqAdmissibleChainWord (k : ℕ) : DecidableEq (AdmissibleChainWord k) :=
  inferInstanceAs (DecidableEq {A : List ℕ // A.length = k ∧ A.IsChain (IsAdmissibleStep 2)})

/-- For $1 \le k$, `AdmissibleChainWord k` is nontrivial. -/
theorem nontrivial_admissibleChainWord {k : ℕ} (hk : 1 ≤ k) :
    Nontrivial (AdmissibleChainWord k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hz : ∀ j, (List.replicate (j + 1) 0).IsChain (IsAdmissibleStep 2) := fun j ↦ by
    induction j with | zero => exact .singleton 0 | succ j ih =>
      exact List.isChain_cons_cons.mpr ⟨by simp, ih⟩
  have hd : ∀ j, (doublingPrefix 1 (j + 1)).IsChain (IsAdmissibleStep 2) := fun j ↦ by
    induction j with | zero => exact .singleton _ | succ j ih =>
      rw [doublingPrefix_succ, doublingPrefix_succ]
      exact List.isChain_cons_cons.mpr ⟨by rw [isAdmissibleStep_iff, pow_succ']; omega, ih⟩
  refine ⟨⟨List.replicate (m + 1) 0, List.length_replicate, hz m⟩,
    ⟨doublingPrefix 1 (m + 1), length_doublingPrefix 1 (m + 1), hd m⟩, fun h ↦ ?_⟩
  have hhead := congrArg (fun w : AdmissibleChainWord (m + 1) ↦ w.val.head?) h
  simp only [List.replicate_succ, doublingPrefix_succ, List.head?_cons, Option.some.injEq,
    mul_one] at hhead
  exact absurd hhead.symm (Nat.ne_of_gt (Nat.two_pow_pos m))

/-- Typeclass witness: for nonzero $k$, `AdmissibleChainWord k` is nontrivial. -/
instance instNontrivialAdmissibleChainWord {k : ℕ} [NeZero k] :
    Nontrivial (AdmissibleChainWord k) :=
  nontrivial_admissibleChainWord (Nat.one_le_iff_ne_zero.mpr (NeZero.ne k))

/-- Serre block size $\alpha_r(A) = a_{r+1} - 2 a_{r+2}$ (`A.getD r 0 - 2 * A.getD (r + 1) 0`). -/
def serreAlpha (A : List ℕ) (r : ℕ) : ℕ := A.getD r 0 - 2 * A.getD (r + 1) 0

/-- Definitional equation for `serreAlpha`. -/
lemma serreAlpha_def (A : List ℕ) (r : ℕ) :
    serreAlpha A r = A.getD r 0 - 2 * A.getD (r + 1) 0 := rfl

private lemma getD_eq_zero_of_le {A : List ℕ} {r : ℕ} (hr : A.length ≤ r) : A.getD r 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hr, Option.getD_none]

private lemma getD_eq_getElem {A : List ℕ} {r : ℕ} (hr : r < A.length) : A.getD r 0 = A[r] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some]

/-- The sum of Serre block sizes $\sum_{r < |A|} \alpha_r(A)$ is at most $\deg(A)$. -/
theorem sum_serreAlpha_le_multiIndexDegree (A : List ℕ) :
    ∑ r ∈ Finset.range A.length, serreAlpha A r ≤ multiIndexDegree A := by
  have hsum : ∑ r ∈ Finset.range A.length, A.getD r 0 = multiIndexDegree A := by
    induction A with
    | nil => simp
    | cons a L ih =>
      rw [List.length_cons, Finset.sum_range_succ', multiIndexDegree_cons, ← ih]
      simp [List.getD_eq_getElem?_getD, add_comm]
  rw [← hsum]; exact Finset.sum_le_sum fun r _ ↦ Nat.sub_le _ _

/-- **Serre's dyadic telescoping identity**: when `A.IsChain (IsAdmissibleStep 2)`, for every
$m \in \mathbb{N}$, $\sum_{r = m}^{|A| - 1} \alpha_r(A)\, 2^{r - m} = A_m$. -/
theorem sum_Ico_serreAlpha_mul_two_pow {A : List ℕ}
    (hA : A.IsChain (IsAdmissibleStep 2)) (m : ℕ) :
    ∑ r ∈ Finset.Ico m A.length, serreAlpha A r * 2 ^ (r - m) = A.getD m 0 := by
  have hstep : ∀ k, serreAlpha A k + 2 * A.getD (k + 1) 0 = A.getD k 0 := fun k ↦ by
    have hle : 2 * A.getD (k + 1) 0 ≤ A.getD k 0 := by
      by_cases hk : k + 1 < A.length
      · rw [getD_eq_getElem hk, getD_eq_getElem (by omega)]
        exact (isAdmissibleStep_iff 2 _ _).mp (List.isChain_iff_getElem.mp hA k hk)
      · rw [getD_eq_zero_of_le (by omega)]; omega
    rw [serreAlpha_def]; omega
  have aux : ∀ d k, k + d = A.length →
      ∑ r ∈ Finset.Ico k A.length, serreAlpha A r * 2 ^ (r - k) = A.getD k 0 := by
    intro d; induction d with
    | zero =>
      intro k hk; rw [(by omega : k = A.length), Finset.Ico_self, Finset.sum_empty,
        getD_eq_zero_of_le le_rfl]
    | succ d ih =>
      intro k hk
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : k < A.length), Nat.sub_self, pow_zero, mul_one]
      have hfactor : (∑ r ∈ Finset.Ico (k + 1) A.length, serreAlpha A r * 2 ^ (r - k)) =
          2 * ∑ r ∈ Finset.Ico (k + 1) A.length, serreAlpha A r * 2 ^ (r - (k + 1)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [Finset.mem_Ico] at hr; rw [(by omega : r - k = (r - (k + 1)) + 1), pow_succ]; ring
      rw [hfactor, ih (k + 1) (by omega), hstep k]
  rcases le_or_gt m A.length with hm | hm
  · exact aux (A.length - m) m (by omega)
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, getD_eq_zero_of_le (by omega)]

/-- Cumulative Serre block offset $\sum_{j < r} \alpha_j(A)$. -/
def serreBlockOffset (A : List ℕ) (r : ℕ) : ℕ := ∑ j ∈ Finset.range r, serreAlpha A j

/-- Definitional equation for `serreBlockOffset`. -/
lemma serreBlockOffset_def (A : List ℕ) (r : ℕ) :
    serreBlockOffset A r = ∑ j ∈ Finset.range r, serreAlpha A j := rfl

/-- At block index $0$, the cumulative Serre block offset is $0$. -/
@[simp, grind =] theorem serreBlockOffset_zero (A : List ℕ) : serreBlockOffset A 0 = 0 := by
  simp [serreBlockOffset_def]

/-- Successor recursion for `serreBlockOffset`. -/
@[simp, grind =] theorem serreBlockOffset_succ (A : List ℕ) (r : ℕ) :
    serreBlockOffset A (r + 1) = serreBlockOffset A r + serreAlpha A r := by
  rw [serreBlockOffset_def, Finset.sum_range_succ, ← serreBlockOffset_def]

/-- Monotonicity of `serreBlockOffset` in the block index $r$. -/
theorem serreBlockOffset_mono {A : List ℕ} {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    serreBlockOffset A r₁ ≤ serreBlockOffset A r₂ :=
  Finset.sum_le_sum_of_subset (Finset.range_mono hr)

/-- The $r$-th Serre variable block $V_r \subseteq \mathrm{Fin}\;n$. -/
def serreBlock (n : ℕ) (A : List ℕ) (r : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦
    serreBlockOffset A r ≤ i.val ∧ i.val < serreBlockOffset A (r + 1)

/-- Definitional equation for `serreBlock`. -/
lemma serreBlock_def (n : ℕ) (A : List ℕ) (r : ℕ) : serreBlock n A r =
    Finset.univ.filter fun i : Fin n ↦
      serreBlockOffset A r ≤ i.val ∧ i.val < serreBlockOffset A (r + 1) := rfl

/-- Membership characterization of the $r$-th Serre variable block `serreBlock n A r`. -/
@[simp, grind =] theorem mem_serreBlock_iff {n : ℕ} {A : List ℕ} {r : ℕ} {i : Fin n} :
    i ∈ serreBlock n A r ↔ serreBlockOffset A r ≤ i.val ∧ i.val < serreBlockOffset A (r + 1) := by
  simp [serreBlock_def]

/-- Distinct Serre blocks $V_{r_1}$ and $V_{r_2}$ ($r_1 \ne r_2$) are disjoint. -/
theorem disjoint_serreBlock {n : ℕ} {A : List ℕ} {r₁ r₂ : ℕ} (hne : r₁ ≠ r₂) :
    Disjoint (serreBlock n A r₁) (serreBlock n A r₂) := by
  rw [Finset.disjoint_left]; intro i hi₁ hi₂; rw [mem_serreBlock_iff] at hi₁ hi₂
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · have := serreBlockOffset_mono (A := A) (by omega : r₁ + 1 ≤ r₂); omega
  · exact hne rfl
  · have := serreBlockOffset_mono (A := A) (by omega : r₂ + 1 ≤ r₁); omega

/-- When $\deg(A) \le n$, each block $V_r$ ($r < |A|$) has cardinality $|V_r| = \alpha_r(A)$. -/
theorem card_serreBlock {n : ℕ} {A : List ℕ} (hn : multiIndexDegree A ≤ n) {r : ℕ}
    (hr : r < A.length) : (serreBlock n A r).card = serreAlpha A r := by
  have htop : serreBlockOffset A (r + 1) ≤ n :=
    le_trans (serreBlockOffset_mono (by omega : r + 1 ≤ A.length))
      (le_trans (sum_serreAlpha_le_multiIndexDegree A) hn)
  have hsub := serreBlockOffset_succ A r; rw [← Finset.card_range (serreAlpha A r)]
  refine Finset.card_bij (fun (i : Fin n) _ ↦ i.val - serreBlockOffset A r)
    (fun i hi ↦ by rw [mem_serreBlock_iff] at hi; rw [Finset.mem_range]; omega)
    (fun i₁ hi₁ i₂ hi₂ _ ↦ by rw [mem_serreBlock_iff] at hi₁ hi₂; exact Fin.ext (by omega))
    fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  exact ⟨⟨serreBlockOffset A r + j, by omega⟩, by rw [mem_serreBlock_iff]; dsimp only; omega,
    by dsimp only; omega⟩

/-- Serre's dyadic monomial exponent $\mu_A \in \mathrm{Fin}\;n \to_0 \mathbb{N}$ assigning
exponent $2^{r+1}$ to $V_r$ ($0 \le r < |A|$) and exponent $1$ to remaining variables. -/
noncomputable def serreExponent (n : ℕ) (A : List ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i ↦
    2 ^ ((Finset.range A.length).sup fun r ↦
      if i.val < serreBlockOffset A (r + 1) ∧ serreBlockOffset A r ≤ i.val then r + 1 else 0)

/-- Definitional equation for `serreExponent`. -/
lemma serreExponent_def (n : ℕ) (A : List ℕ) :
    serreExponent n A = Finsupp.equivFunOnFinite.symm fun i ↦
      2 ^ ((Finset.range A.length).sup fun r ↦
        if i.val < serreBlockOffset A (r + 1) ∧
            serreBlockOffset A r ≤ i.val then r + 1 else 0) := rfl

/-- Coordinate evaluation formula for `serreExponent n A` at `i : Fin n`. -/
@[simp, grind =] theorem serreExponent_apply (n : ℕ) (A : List ℕ) (i : Fin n) :
    serreExponent n A i =
      2 ^ ((Finset.range A.length).sup fun r ↦
        if i.val < serreBlockOffset A (r + 1) ∧
            serreBlockOffset A r ≤ i.val then r + 1 else 0) := rfl

private def serreLevel (A : List ℕ) (m : ℕ) : ℕ :=
  (Finset.range A.length).sup fun r ↦
    if m < serreBlockOffset A (r + 1) ∧ serreBlockOffset A r ≤ m then r + 1 else 0

private lemma serreLevel_of_interval {A : List ℕ} {r m : ℕ} (hr : r < A.length)
    (hlo : serreBlockOffset A r ≤ m) (hhi : m < serreBlockOffset A (r + 1)) :
    serreLevel A m = r + 1 := by
  refine le_antisymm (Finset.sup_le fun r' _ ↦ ?_) ?_
  · split_ifs with h'; swap; · exact Nat.zero_le _
    rcases lt_trichotomy r' r with hlt | rfl | hgt
    · omega
    · exact le_rfl
    · have := serreBlockOffset_mono (A := A) (by omega : r + 1 ≤ r'); omega
  · have hle := Finset.le_sup
      (f := fun r ↦ if m < serreBlockOffset A (r + 1) ∧ serreBlockOffset A r ≤ m then r + 1 else 0)
      (Finset.mem_range.mpr hr)
    rwa [ite_eq_left ⟨hhi, hlo⟩] at hle

/-- Every variable in $V_r$ ($r < |A|$) receives exponent $2^{r+1}$ in `serreExponent n A`. -/
theorem serreExponent_apply_of_mem_serreBlock {n : ℕ} {A : List ℕ} {r : ℕ} (hr : r < A.length)
    {i : Fin n} (hi : i ∈ serreBlock n A r) : serreExponent n A i = 2 ^ (r + 1) := by
  rw [mem_serreBlock_iff] at hi; rw [serreExponent_apply]
  exact congrArg (2 ^ ·) (serreLevel_of_interval hr hi.1 hi.2)

/-- Every variable with $i \ge \mathrm{serreBlockOffset}\;A\;|A|$ receives exponent $1$. -/
theorem serreExponent_apply_of_ge {n : ℕ} {A : List ℕ} {i : Fin n}
    (hi : serreBlockOffset A A.length ≤ i.val) : serreExponent n A i = 1 := by
  rw [serreExponent_apply, Nat.eq_zero_of_le_zero (Finset.sup_le fun r hr ↦ ?_), pow_zero]
  have hrlt := Finset.mem_range.mp hr
  have := serreBlockOffset_mono (A := A) (by omega : r + 1 ≤ A.length)
  exact le_of_eq (ite_eq_right (by omega))

/-- Fundamental degree-$n$ product $u_n = \prod_{i : \mathrm{Fin}\;n} X_i$. -/
noncomputable def mvFundamentalProd (n : ℕ) : MvPolynomial (Fin n) (ZMod 2) :=
  ∏ i : Fin n, MvPolynomial.X i

/-- Definitional equation for `mvFundamentalProd`. -/
lemma mvFundamentalProd_def (n : ℕ) : mvFundamentalProd n = ∏ i : Fin n, MvPolynomial.X i := rfl

private noncomputable def dyadicExp {n : ℕ} (d : Fin n → ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i ↦ 2 ^ d i

private lemma prod_X_pow_eq_monomial {n : ℕ} (f : Fin n → ℕ) :
    (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) ^ f i) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm f) 1 := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
  symm; refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
  rw [Finsupp.mem_support_iff, not_not] at hi; rw [hi, pow_zero]

private lemma mvFundamentalProd_eq_monomial (n : ℕ) :
    mvFundamentalProd n = MvPolynomial.monomial (dyadicExp (0 : Fin n → ℕ)) 1 := by
  rw [mvFundamentalProd_def, dyadicExp, ← prod_X_pow_eq_monomial]; simp

private lemma mvSteenrodSq_monomial_dyadicExp {n : ℕ} (b : ℕ) (d : Fin n → ℕ) :
    mvSteenrodSq b (MvPolynomial.monomial (dyadicExp d) 1) =
      ∑ S : Finset (Fin n), if ∑ i ∈ S, 2 ^ d i = b then
        MvPolynomial.monomial (dyadicExp fun i ↦ d i + if i ∈ S then 1 else 0) 1 else 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfac : ∀ i : Fin n,
      mvTotalSteenrodSq (MvPolynomial.X i ^ (2 ^ d i) : MvPolynomial (Fin n) (ZMod 2)) =
        Polynomial.C (MvPolynomial.X i ^ (2 ^ (d i + 1))) * Polynomial.X ^ (2 ^ d i) +
          Polynomial.C (MvPolynomial.X i ^ (2 ^ d i)) := fun i ↦ by
    rw [map_pow, mvTotalSteenrodSq_X, add_pow_char_pow _ _ 2 (d i), mul_pow,
      ← map_pow Polynomial.C, ← map_pow Polynomial.C, ← pow_mul,
      (by ring : 2 * 2 ^ d i = 2 ^ (d i + 1)), add_comm]
  rw [dyadicExp, ← prod_X_pow_eq_monomial, mvSteenrodSq_apply, map_prod]
  simp_rw [hfac]; rw [Finset.prod_add, Finset.powerset_univ, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Finset.prod_mul_distrib, ← map_prod Polynomial.C, Finset.prod_pow_eq_pow_sum,
    ← map_prod Polynomial.C, mul_right_comm, ← map_mul Polynomial.C, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow]
  have hcomb : (∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) ^ (2 ^ (d i + 1))) *
      (∏ i ∈ Finset.univ \ S, MvPolynomial.X i ^ (2 ^ d i)) =
      MvPolynomial.monomial (dyadicExp fun i ↦ d i + if i ∈ S then 1 else 0) 1 := by
    rw [dyadicExp, ← prod_X_pow_eq_monomial, mul_comm,
      ← Finset.prod_sdiff (f := fun i : Fin n ↦ (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) ^
        (2 ^ (d i + if i ∈ S then 1 else 0))) (Finset.subset_univ S)]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i hi ↦ ?_)
      (Finset.prod_congr rfl fun i hi ↦ by rw [ite_eq_left hi])
    rw [Finset.mem_sdiff] at hi; rw [ite_eq_right hi.2, add_zero]
  rw [hcomb]; by_cases heq : ∑ i ∈ S, 2 ^ d i = b
  · subst heq; simp
  · rw [ite_eq_right (Ne.symm heq), ite_eq_right heq, mul_zero]

private noncomputable def revWord {n : ℕ} :
    List ℕ → Module.End (ZMod 2) (MvPolynomial (Fin n) (ZMod 2))
  | [] => 1 | b :: R => revWord R ∘ₗ mvSteenrodSq b

private lemma mvSteenrodWord_eq_revWord_reverse {n : ℕ} (B : List ℕ) :
    mvSteenrodWord (σ := Fin n) B = revWord B.reverse := by
  have happ : ∀ R₁ R₂ : List ℕ, revWord (n := n) (R₁ ++ R₂) = revWord R₂ ∘ₗ revWord R₁ := by
    intro R₁ R₂; induction R₁ with | nil => exact LinearMap.ext fun _ ↦ rfl | cons x R₁ ihR =>
      rw [List.cons_append, revWord, revWord, ihR]; rfl
  induction B with | nil => rfl | cons a B' ih =>
    rw [List.reverse_cons, happ, mvSteenrodWord_cons, ih]; rfl

private lemma coeff_revWord_eq_zero_of_lt {n : ℕ} :
    ∀ (R : List ℕ) (d lvl : Fin n → ℕ), (∃ i, d i + R.length < lvl i) →
      (revWord R (MvPolynomial.monomial (dyadicExp d) 1)).coeff (dyadicExp lvl) = 0
  | [], d, lvl, ⟨i, hi⟩ => by
    rw [revWord, one_apply_eq_self, MvPolynomial.coeff_monomial, ite_eq_right]
    intro heq
    have hpow : 2 ^ d i = 2 ^ lvl i := DFunLike.congr_fun heq.symm i
    have := Nat.pow_right_injective (by decide : 2 ≤ 2) hpow
    rw [List.length_nil] at hi; omega
  | b :: R, d, lvl, ⟨i, hi⟩ => by
    rw [revWord, LinearMap.comp_apply, mvSteenrodSq_monomial_dyadicExp, map_sum,
      MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun S _ ↦ ?_; split_ifs
    · refine coeff_revWord_eq_zero_of_lt R _ lvl ⟨i, ?_⟩
      rw [List.length_cons] at hi; split_ifs <;> omega
    · simp

private lemma coeff_revWord_cons_step {n : ℕ} (b : ℕ) (R : List ℕ) (d lvl : Fin n → ℕ) :
    let S₀ := Finset.univ.filter fun i : Fin n ↦ lvl i = d i + R.length + 1
    ((revWord (b :: R) (MvPolynomial.monomial (dyadicExp d) 1)).coeff (dyadicExp lvl) ≠ 0 →
      ∑ i ∈ S₀, 2 ^ d i ≤ b) ∧
    (b = ∑ i ∈ S₀, 2 ^ d i →
      (revWord (b :: R) (MvPolynomial.monomial (dyadicExp d) 1)).coeff (dyadicExp lvl) =
        (revWord R (MvPolynomial.monomial
          (dyadicExp fun i ↦ d i + if i ∈ S₀ then 1 else 0) 1)).coeff (dyadicExp lvl)) := by
  intro S₀
  let f : Finset (Fin n) → ZMod 2 := fun S ↦
    (revWord R (MvPolynomial.monomial
      (dyadicExp fun i ↦ d i + if i ∈ S then 1 else 0) 1)).coeff (dyadicExp lvl)
  have hvanish : ∀ S : Finset (Fin n), ¬ S₀ ⊆ S → (if ∑ i ∈ S, 2 ^ d i = b then f S else 0) = 0 :=
    fun S hnot ↦ by
      obtain ⟨i, hi₀, hiS⟩ := Finset.not_subset.mp hnot; rw [Finset.mem_filter] at hi₀
      split_ifs
      · exact coeff_revWord_eq_zero_of_lt R _ lvl ⟨i, by simp [hiS, hi₀.2]⟩
      · rfl
  have hexp : (revWord (b :: R) (MvPolynomial.monomial (dyadicExp d) 1)).coeff (dyadicExp lvl) =
      ∑ S : Finset (Fin n), if ∑ i ∈ S, 2 ^ d i = b then f S else 0 := by
    rw [revWord, LinearMap.comp_apply, mvSteenrodSq_monomial_dyadicExp, map_sum,
      MvPolynomial.coeff_sum]
    exact Finset.sum_congr rfl fun S _ ↦ by split_ifs <;> simp [f]
  refine ⟨fun hne ↦ ?_, fun hb ↦ ?_⟩
  · by_contra hlt; apply hne; rw [hexp]; refine Finset.sum_eq_zero fun S _ ↦ ?_
    by_cases hsub : S₀ ⊆ S
    · exact ite_eq_right (by have := Finset.sum_le_sum_of_subset (f := fun i ↦ 2 ^ d i) hsub; omega)
    · exact hvanish S hsub
  · rw [hexp, Finset.sum_eq_single S₀ (fun S _ hneS ↦ ?_) (fun h ↦ (h (Finset.mem_univ S₀)).elim),
      ite_eq_left hb.symm]
    by_cases hsub : S₀ ⊆ S
    · refine ite_eq_right fun hsum ↦ hneS (Finset.Subset.antisymm ?_ hsub)
      rw [← Finset.sdiff_eq_empty_iff_subset, Finset.eq_empty_iff_forall_notMem]; intro i hi
      have hdiff := Finset.sum_sdiff hsub (f := fun j ↦ 2 ^ d j)
      have hpos : 0 < 2 ^ d i := Nat.two_pow_pos _
      have hle := Finset.single_le_sum (f := fun j : Fin n ↦ 2 ^ d j) (fun _ _ ↦ Nat.zero_le _) hi
      omega
    · exact hvanish S hsub

private lemma canon_step_sum {n : ℕ} {A : List ℕ} (hA : A.IsChain (IsAdmissibleStep 2))
    (hn : multiIndexDegree A ≤ n) (m : ℕ) :
    let d : Fin n → ℕ := fun i ↦ serreLevel A i.val - (m + 1)
    (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ serreLevel A i.val = d i + m + 1), 2 ^ d i) =
      A.getD m 0 := by
  intro d
  have hbij : Finset.univ.filter (fun i : Fin n ↦ serreLevel A i.val = d i + m + 1) =
      (Finset.Ico m A.length).biUnion (serreBlock n A) := by
    ext i; simp only [d, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_Ico]
    refine ⟨fun heq ↦ ?_, fun ⟨r, ⟨hrlo, hrhi⟩, hi⟩ ↦ ?_⟩
    · by_contra hnone; push Not at hnone
      have hz : serreLevel A i.val ≤ m := Finset.sup_le fun r hr ↦ by
        rw [Finset.mem_range] at hr; split_ifs with h
        · by_cases hrm : m ≤ r
          · exact (hnone r ⟨hrm, hr⟩ (mem_serreBlock_iff.mpr ⟨h.2, h.1⟩)).elim
          · omega
        · omega
      omega
    · rw [mem_serreBlock_iff] at hi; rw [serreLevel_of_interval hrhi hi.1 hi.2]; omega
  rw [hbij, Finset.sum_biUnion (fun r₁ _ r₂ _ hne ↦ disjoint_serreBlock hne)]
  have hblock : ∀ r ∈ Finset.Ico m A.length, (∑ i ∈ serreBlock n A r, 2 ^ d i) =
      serreAlpha A r * 2 ^ (r - m) := fun r hr ↦ by
    rw [Finset.mem_Ico] at hr
    have hc : ∀ i ∈ serreBlock n A r, 2 ^ d i = 2 ^ (r - m) := fun i hi ↦ by
      rw [mem_serreBlock_iff] at hi; simp only [d]
      rw [serreLevel_of_interval hr.2 hi.1 hi.2]; congr 1; omega
    rw [Finset.sum_congr rfl hc, Finset.sum_const, card_serreBlock hn hr.2, smul_eq_mul]
  rw [Finset.sum_congr rfl hblock, sum_Ico_serreAlpha_mul_two_pow hA]

private lemma revWord_serre_self_and_lex {n : ℕ} {A : List ℕ}
    (hA : A.IsChain (IsAdmissibleStep 2)) (hn : multiIndexDegree A ≤ n) :
    ∀ (R₁ R₂ : List ℕ), R₁.length = R₂.length → R₂.length ≤ A.length →
      (∀ s < R₁.length, R₁.getD s 0 = A.getD (R₁.length - 1 - s) 0) →
      let d : Fin n → ℕ := fun i ↦ serreLevel A i.val - R₂.length
      let lvl : Fin n → ℕ := fun i ↦ serreLevel A i.val
      ((revWord R₁ (MvPolynomial.monomial (dyadicExp d) 1)).coeff (dyadicExp lvl) = 1) ∧
      ((revWord R₂ (MvPolynomial.monomial (dyadicExp d) 1)).coeff (dyadicExp lvl) ≠ 0 →
        R₂ = R₁ ∨ List.Lex (· < ·) R₁ R₂)
  | [], [], _, _, _ =>
    ⟨by rw [revWord, one_apply_eq_self, MvPolynomial.coeff_monomial, ite_eq_left (by simp)],
      fun _ ↦ Or.inl rfl⟩
  | [], _ :: _, hlen, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _ => by simp at hlen
  | a :: R₁, b :: R₂, hlen, hle, hget => by
    intro d lvl
    have hlen' : R₁.length = R₂.length := Nat.succ.inj hlen
    have hm : R₂.length < A.length := by rw [List.length_cons] at hle; omega
    have ha : a = A.getD R₂.length 0 := by
      simpa [List.getD_eq_getElem?_getD, hlen'] using hget 0 (by simp)
    have hsumA : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ lvl i = d i + R₂.length + 1),
        2 ^ d i = A.getD R₂.length 0 := canon_step_sum hA hn R₂.length
    have hd_next : (fun i : Fin n ↦ d i +
        if i ∈ Finset.univ.filter (fun j : Fin n ↦ lvl j = d j + R₂.length + 1) then 1 else 0) =
        fun i ↦ serreLevel A i.val - R₂.length := by
      ext i; simp only [d, lvl, List.length_cons, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs <;> omega
    have htail : ∀ s < R₁.length, R₁.getD s 0 = A.getD (R₁.length - 1 - s) 0 := fun s hs ↦ by
      have h1 := hget (s + 1) (by simp [hs])
      rw [List.length_cons, Nat.add_sub_cancel,
        (by omega : R₁.length - (s + 1) = R₁.length - 1 - s)] at h1
      simpa [List.getD_eq_getElem?_getD] using h1
    obtain ⟨hself', hlex'⟩ := revWord_serre_self_and_lex hA hn R₁ R₂ hlen' (le_of_lt hm) htail
    have hstep₁ := (coeff_revWord_cons_step a R₁ d lvl).2 (by simp only [hlen']; rw [ha, hsumA])
    simp only [hlen'] at hstep₁; rw [hd_next] at hstep₁
    refine ⟨hstep₁.trans hself', fun hne ↦ ?_⟩
    have hstep₂ := coeff_revWord_cons_step b R₂ d lvl; dsimp only at hstep₂
    have hab : a ≤ b := by have := hstep₂.1 hne; omega
    rcases lt_or_eq_of_le hab with hlt | rfl
    · exact Or.inr (List.Lex.rel hlt)
    · rw [hstep₂.2 (ha.trans hsumA.symm), hd_next] at hne
      exact (hlex' hne).imp (congrArg (a :: ·)) List.Lex.cons

private lemma serreLevel_le_length (A : List ℕ) (m : ℕ) : serreLevel A m ≤ A.length :=
  Finset.sup_le fun r hr ↦ by rw [Finset.mem_range] at hr; split_ifs <;> omega

private lemma getD_reverse_eq (A : List ℕ) :
    ∀ s < A.reverse.length, A.reverse.getD s 0 = A.getD (A.reverse.length - 1 - s) 0 :=
  fun s hs ↦ by
    rw [getD_eq_getElem hs, List.getElem_reverse, List.length_reverse,
      getD_eq_getElem (by rw [List.length_reverse] at hs; omega)]

/-- **Serre diagonal coefficient identity**: for any chain $A$ satisfying
`A.IsChain (IsAdmissibleStep 2)` and $\deg(A) \le n$, `serreExponent n A` appears in
$\mathrm{Sq}^A(u_n)$ with coefficient $1 \in \mathbb{Z}/2\mathbb{Z}$. -/
theorem coeff_serreExponent_mvSteenrodWord_self {n : ℕ} {A : List ℕ}
    (hA : A.IsChain (IsAdmissibleStep 2)) (hn : multiIndexDegree A ≤ n) :
    (mvSteenrodWord A (mvFundamentalProd n)).coeff (serreExponent n A) = 1 := by
  have hd0 : (fun i : Fin n ↦ serreLevel A i.val - A.reverse.length) = 0 := by
    ext i; have := serreLevel_le_length A i.val
    rw [Pi.zero_apply, List.length_reverse]; omega
  have hmain := (revWord_serre_self_and_lex hA hn A.reverse A.reverse rfl (by simp)
    (getD_reverse_eq A)).1
  rw [hd0] at hmain
  rw [mvSteenrodWord_eq_revWord_reverse, mvFundamentalProd_eq_monomial]; exact hmain

/-- **Serre reverse-lexicographic triangularity**: if `A.IsChain (IsAdmissibleStep 2)`,
$\deg(A) \le n$, $|B| = |A|$, and `serreExponent n A` occurs with nonzero coefficient in
$\mathrm{Sq}^B(u_n)$, then $B = A$ or $A^{\mathrm{rev}} <_{\mathrm{lex}} B^{\mathrm{rev}}$. -/
theorem reverse_lex_of_coeff_serreExponent_ne_zero {n : ℕ} {A B : List ℕ}
    (hA : A.IsChain (IsAdmissibleStep 2)) (hn : multiIndexDegree A ≤ n)
    (hlen : B.length = A.length)
    (hne : (mvSteenrodWord B (mvFundamentalProd n)).coeff (serreExponent n A) ≠ 0) :
    B = A ∨ List.Lex (· < ·) A.reverse B.reverse := by
  have hd0 : (fun i : Fin n ↦ serreLevel A i.val - B.reverse.length) = 0 := by
    ext i; have := serreLevel_le_length A i.val
    rw [Pi.zero_apply, List.length_reverse, hlen]; omega
  rw [mvSteenrodWord_eq_revWord_reverse, mvFundamentalProd_eq_monomial] at hne
  have hmain := (revWord_serre_self_and_lex hA hn A.reverse B.reverse
    (by simp [hlen]) (by simp [hlen]) (getD_reverse_eq A)).2
  rw [hd0] at hmain; exact (hmain hne).imp (fun h ↦ List.reverse_injective h) id

/-- Bounded-$n$ linear independence: on $(\mathbb{Z}/2\mathbb{Z})[X_0, \dots, X_{n-1}]$, the
iterated Steenrod operations $\{\mathrm{Sq}^A \mid A \in \mathcal{A}_{\mathrm{adm}}(k),\;
\deg(A) \le n\}$ are $\mathbb{Z}/2\mathbb{Z}$-linearly independent. -/
theorem linearIndependent_mvSteenrodWord_fin (k n : ℕ) :
    LinearIndependent (ZMod 2)
      (fun A : {A : AdmissibleChainWord k // multiIndexDegree A.val ≤ n} ↦
        mvSteenrodWord (σ := Fin n) A.val.val) := by
  classical
  rw [linearIndependent_iff']; intro s g hsum x hx; by_contra hgx
  let s' := s.filter fun y ↦ g y ≠ 0
  let img := s'.image fun y ↦ y.val.val.reverse
  obtain ⟨A, hA_mem, hA_eq⟩ := Finset.mem_image.mp (Finset.max'_mem img
    ⟨x.val.val.reverse, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx, hgx⟩)⟩)
  have hsum' : ∑ y ∈ s', g y • mvSteenrodWord (σ := Fin n) y.val.val = 0 := by
    rw [Finset.sum_subset (Finset.filter_subset _ s), hsum]
    intro y hy hnot; rw [Finset.mem_filter, not_and, not_not] at hnot; rw [hnot hy, zero_smul]
  have heval := congrArg (fun φ : Module.End (ZMod 2) (MvPolynomial (Fin n) (ZMod 2)) ↦
    (φ (mvFundamentalProd n)).coeff (serreExponent n A.val.val)) hsum'
  have h0 : (0 : MvPolynomial (Fin n) (ZMod 2)).coeff (serreExponent n A.val.val) = 0 := rfl
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply,
    MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_smul, smul_apply, h0,
    smul_eq_mul] at heval
  rw [Finset.sum_eq_single A (fun B hB_mem hBA ↦ ?_) (fun h ↦ (h hA_mem).elim),
    coeff_serreExponent_mvSteenrodWord_self A.val.property.2 A.property, mul_one] at heval
  · exact (Finset.mem_filter.mp hA_mem).2 heval
  · by_cases hc : (mvSteenrodWord B.val.val (mvFundamentalProd n)).coeff
      (serreExponent n A.val.val) = 0
    · rw [hc, mul_zero]
    · rcases reverse_lex_of_coeff_serreExponent_ne_zero A.val.property.2 A.property
          (B.val.property.1.trans A.val.property.1.symm) hc with heq | hlex
      · exact (hBA (Subtype.ext (Subtype.ext heq))).elim
      · exact (not_lt_of_ge (hA_eq ▸ Finset.le_max' img _ (Finset.mem_image_of_mem _ hB_mem))
          hlex).elim

/-- Unbounded linear independence: on $(\mathbb{Z}/2\mathbb{Z})[X_0, X_1, \dots]$, the full family
$\{\mathrm{Sq}^A \mid A \in \mathcal{A}_{\mathrm{adm}}(k)\}$ is
$\mathbb{Z}/2\mathbb{Z}$-linearly independent. -/
theorem linearIndependent_mvSteenrodWord (k : ℕ) :
    LinearIndependent (ZMod 2)
      (fun A : AdmissibleChainWord k ↦ mvSteenrodWord (σ := ℕ) A.val) := by
  classical
  rw [linearIndependent_iff']; intro s g hsum A₀ hA₀
  let n : ℕ := s.sup fun A ↦ multiIndexDegree A.val
  let fproj : ℕ → MvPolynomial (Fin n) (ZMod 2) :=
    fun m ↦ if hm : m < n then MvPolynomial.X ⟨m, hm⟩ else 0
  have hπ_gen : ∀ m : ℕ, (∃ j : Fin n, fproj m = MvPolynomial.X j) ∨ fproj m = 0 := fun m ↦
    if hm : m < n then Or.inl ⟨⟨m, hm⟩, dite_eq_left hm⟩ else Or.inr (dite_eq_right hm)
  let π : MvPolynomial ℕ (ZMod 2) →ₐ[ZMod 2] MvPolynomial (Fin n) (ZMod 2) :=
    MvPolynomial.aeval fproj
  let ι : MvPolynomial (Fin n) (ZMod 2) →ₐ[ZMod 2] MvPolynomial ℕ (ZMod 2) :=
    MvPolynomial.rename Fin.val
  have hinter : ∀ (L : List ℕ) (P : MvPolynomial (Fin n) (ZMod 2)),
      π (mvSteenrodWord (σ := ℕ) L (ι P)) = mvSteenrodWord (σ := Fin n) L P := fun L P ↦ by
    have hcomp : π.comp ι = AlgHom.id (ZMod 2) (MvPolynomial (Fin n) (ZMod 2)) :=
      MvPolynomial.algHom_ext fun i ↦ by simp [π, fproj, ι, i.isLt]
    exact (mvSteenrodWord_aeval_of_eq_X_or_zero fproj hπ_gen L (ι P)).symm.trans
      (congrArg (mvSteenrodWord L) (AlgHom.congr_fun hcomp P))
  let emb : {x // x ∈ s} ↪ {A : AdmissibleChainWord k // multiIndexDegree A.val ≤ n} :=
    ⟨fun x ↦ ⟨x.val, Finset.le_sup (f :=
        fun A : AdmissibleChainWord k ↦ multiIndexDegree A.val) x.property⟩,
      fun x₁ x₂ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)⟩
  have hsum_fin : ∑ x : {x // x ∈ s}, g x.val • mvSteenrodWord (σ :=
      Fin n) (emb x).val.val = 0 := by
    refine LinearMap.ext fun P ↦ ?_
    have heval := congrArg (fun φ : Module.End (ZMod 2) (MvPolynomial ℕ (ZMod 2)) ↦
      π (φ (ι P))) hsum
    rw [LinearMap.zero_apply, map_zero, LinearMap.sum_apply, map_sum, ← Finset.sum_attach s]
      at heval
    rw [LinearMap.zero_apply, LinearMap.sum_apply, Finset.univ_eq_attach, ← heval]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [LinearMap.smul_apply, LinearMap.smul_apply, AlgHom.map_smul_of_tower, hinter]; rfl
  have hli := (linearIndependent_mvSteenrodWord_fin k n).comp emb emb.injective
  exact linearIndependent_iff'.mp hli Finset.univ (fun x ↦ g x.val) hsum_fin ⟨A₀, hA₀⟩
    (Finset.mem_univ _)
end SerreTriangularity
end AlgebraicTopology
