module

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.ArtinSchreierEuler
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic

import PaperLib.NumberTheory.ExponentialSum.MonicLSeries
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Residue
import TauCeti.RingTheory.Polynomial.Resultant.AdjoinRoot

/-!
# Rational-Function Monic $L$-Series and Brahmagupta–Fibonacci Norm Modulo $X^2 + 1$

This module develops two general finite-field polynomial-ring tools used for mixed
multiplicative-additive rational character sums over an arbitrary finite field $F$:

1. **Brahmagupta–Fibonacci norm modulo $X^2 + 1$**: for $h \in R[X]$, writing
   $h \bmod (X^2 + 1) = r_0 + r_1 X$, we define `ExponentialSum.evalXSqAddOneNorm` as
   $r_0^2 + r_1^2$. It equals the $R$-algebra norm of $h$ in $R[X]/(X^2 + 1)$, hence is
   completely multiplicative (the Brahmagupta–Fibonacci identity), agrees via Sylvester resultant
   symmetry with the residue-field norm of $X^2 + 1$ at every finite place $P_q$ of $F(X)$,
   vanishes at a monic irreducible $q$ iff $q \mid X^2 + 1$, and collapses to $h(1)^2$ in
   characteristic $2$.
2. **Monic polynomial enumeration and twisted Euler products over $F$**: we generalize
   `monicPolys`, `monicIrredsLe`, `twistedEulerFactor`, `monicLSeries`, `monicTraceSum`, and the
   formal Euler product identity `monicLSeries_eq_seqZeta` from $\mathbb{Z}/p\mathbb{Z}$ to an
   arbitrary finite field $F$.

## Main declarations

- `ExponentialSum.evalXSqAddOneNorm`, `ExponentialSum.evalXSqAddOneNorm_eq_norm_adjoinRoot`,
  `ExponentialSum.evalXSqAddOneNorm_mul`, `ExponentialSum.evalXSqAddOneNorm_X_sub_C`,
  `ExponentialSum.evalXSqAddOneNorm_eq_eval_one_sq_of_char_two`,
  `ExponentialSum.norm_adjoinRoot_X_sq_add_one`,
  `ExponentialSum.evalXSqAddOneNorm_eq_zero_iff_dvd`,
  `ExponentialSum.norm_residue_X_sq_add_one_adicOfIrreducible`
- `ExponentialSum.monicPolys`, `ExponentialSum.monicIrredsLe`,
  `ExponentialSum.twistedEulerFactor`, `ExponentialSum.monicLSeries`,
  `ExponentialSum.monicTraceSum`, `ExponentialSum.monicLSeries_eq_seqZeta`
-/

@[expose] public section

open Polynomial Finset TauCeti
open scoped BigOperators PowerSeries

namespace ExponentialSum

/-! ### 1. Brahmagupta–Fibonacci norm modulo `X ^ 2 + 1` -/

section XSqAddOneNorm

/-- `(X ^ 2 + 1 : R[X])` is monic over any commutative ring. -/
theorem monic_X_sq_add_one {R : Type*} [CommRing R] : (X ^ 2 + 1 : R[X]).Monic := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · exact (monic_X_pow 2).add_of_left (by rw [degree_one, degree_X_pow]; decide)

/-- `(X ^ 2 + 1 : R[X]).natDegree = 2` over any nontrivial commutative ring. -/
theorem natDegree_X_sq_add_one {R : Type*} [CommRing R] [Nontrivial R] :
    (X ^ 2 + 1 : R[X]).natDegree = 2 := by
  have hm := monic_X_sq_add_one (R := R)
  have h1 : (1 : R[X]).natDegree < (X ^ 2 : R[X]).natDegree := by simp
  have := hm.ne_zero
  rw [natDegree_add_eq_left_of_natDegree_lt h1, natDegree_X_pow]

/-- `(X ^ 2 + 1 : R[X]).degree = 2` over any nontrivial commutative ring. -/
theorem degree_X_sq_add_one {R : Type*} [CommRing R] [Nontrivial R] :
    (X ^ 2 + 1 : R[X]).degree = 2 := by
  have hm := monic_X_sq_add_one (R := R)
  have hnd := natDegree_X_sq_add_one (R := R)
  rw [degree_eq_natDegree hm.ne_zero, hnd]; rfl

/-- Remainder decomposition modulo `X ^ 2 + 1`: every `h %ₘ (X ^ 2 + 1)` is linear. -/
theorem modByMonic_X_sq_add_one_eq {R : Type*} [CommRing R] (h : R[X]) :
    h %ₘ (X ^ 2 + 1 : R[X]) =
      C ((h %ₘ (X ^ 2 + 1 : R[X])).coeff 0) + C ((h %ₘ (X ^ 2 + 1 : R[X])).coeff 1) * X := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · set r := h %ₘ (X ^ 2 + 1 : R[X])
    have hr : r.degree < 2 := by
      rw [← degree_X_sq_add_one (R := R)]; exact degree_modByMonic_lt h monic_X_sq_add_one
    ext (_ | _ | k)
    · simp
    · simp
    · simp only [coeff_add, coeff_C, coeff_C_mul_X, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceIte, zero_add]
      rw [ite_eq_right (by omega : k + 1 + 1 ≠ 1)]
      exact coeff_eq_zero_of_degree_lt (hr.trans_le (by exact_mod_cast (by omega : 2 ≤ k + 1 + 1)))

/-- The Brahmagupta–Fibonacci norm modulo $X^2 + 1$: writing $h \bmod (X^2 + 1) = r_0 + r_1 X$,
this returns $r_0^2 + r_1^2 \in R$. -/
noncomputable def evalXSqAddOneNorm {R : Type*} [CommRing R] (h : R[X]) : R :=
  ((h %ₘ (X ^ 2 + 1 : R[X])).coeff 0) ^ 2 + ((h %ₘ (X ^ 2 + 1 : R[X])).coeff 1) ^ 2

lemma evalXSqAddOneNorm_def {R : Type*} [CommRing R] (h : R[X]) :
    evalXSqAddOneNorm h =
      ((h %ₘ (X ^ 2 + 1 : R[X])).coeff 0) ^ 2 + ((h %ₘ (X ^ 2 + 1 : R[X])).coeff 1) ^ 2 := rfl

@[simp, grind =]
theorem evalXSqAddOneNorm_zero {R : Type*} [CommRing R] : evalXSqAddOneNorm (0 : R[X]) = 0 := by
  simp [evalXSqAddOneNorm_def]

@[simp, grind =]
theorem evalXSqAddOneNorm_C {R : Type*} [CommRing R] (c : R) :
    evalXSqAddOneNorm (C c : R[X]) = c ^ 2 := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · have hlt : (C c : R[X]).degree < (X ^ 2 + 1 : R[X]).degree := by
      rw [degree_X_sq_add_one]; exact degree_C_le.trans_lt (by decide)
    simp [evalXSqAddOneNorm_def, (modByMonic_eq_self_iff monic_X_sq_add_one).mpr hlt]

@[simp, grind =]
theorem evalXSqAddOneNorm_one {R : Type*} [CommRing R] : evalXSqAddOneNorm (1 : R[X]) = 1 := by
  simpa using evalXSqAddOneNorm_C (1 : R)

@[simp, grind =]
theorem evalXSqAddOneNorm_X_sub_C {R : Type*} [CommRing R] (x : R) :
    evalXSqAddOneNorm (X - C x : R[X]) = x ^ 2 + 1 := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · have hlt : (X - C x : R[X]).degree < (X ^ 2 + 1 : R[X]).degree := by
      rw [degree_X_sq_add_one, degree_X_sub_C]; decide
    rw [evalXSqAddOneNorm_def, (modByMonic_eq_self_iff monic_X_sq_add_one).mpr hlt]; simp

@[simp, grind =]
theorem evalXSqAddOneNorm_modByMonic {R : Type*} [CommRing R] (h : R[X]) :
    evalXSqAddOneNorm (h %ₘ (X ^ 2 + 1 : R[X])) = evalXSqAddOneNorm h := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · rw [evalXSqAddOneNorm_def, evalXSqAddOneNorm_def,
      (modByMonic_eq_self_iff monic_X_sq_add_one).mpr (degree_modByMonic_lt h monic_X_sq_add_one)]

/-- `evalXSqAddOneNorm h` equals the $R$-algebra norm of `AdjoinRoot.mk (X ^ 2 + 1) h` in
`AdjoinRoot (X ^ 2 + 1)`. -/
theorem evalXSqAddOneNorm_eq_norm_adjoinRoot {R : Type*} [CommRing R] (h : R[X]) :
    Algebra.norm R (AdjoinRoot.mk (X ^ 2 + 1 : R[X]) h) = evalXSqAddOneNorm h := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · set m : R[X] := X ^ 2 + 1; have hm : m.Monic := monic_X_sq_add_one
    set r₀ := (h %ₘ m).coeff 0; set r₁ := (h %ₘ m).coeff 1
    have hmk : AdjoinRoot.mk m h = AdjoinRoot.mk m (C r₀ + C r₁ * X) := by
      rw [← modByMonic_X_sq_add_one_eq h]
      calc AdjoinRoot.mk m h = AdjoinRoot.mk m (h %ₘ m + m * (h /ₘ m)) := by
            rw [modByMonic_add_div]
        _ = AdjoinRoot.mk m (h %ₘ m) := by
            rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero]
    rw [hmk, evalXSqAddOneNorm_def]
    let pb := AdjoinRoot.powerBasis' hm
    have hdim : pb.dim = 2 := by simp [pb, AdjoinRoot.powerBasis'_dim, m]
    let b : Module.Basis (Fin 2) R (AdjoinRoot m) := pb.basis.reindex (finCongr hdim)
    rw [Algebra.norm_apply, ← LinearMap.det_toMatrix b]
    have hb0 : b 0 = 1 := by simp [b, pb]
    have hb1 : b 1 = AdjoinRoot.root m := by simp [b, pb, AdjoinRoot.powerBasis'_gen]
    have hroot_sq : AdjoinRoot.root m * AdjoinRoot.root m = -1 := by
      have h0 : eval₂ (AdjoinRoot.of m) (AdjoinRoot.root m) (X ^ 2 + 1) = 0 :=
        AdjoinRoot.eval₂_root m
      rw [eval₂_add, eval₂_pow, eval₂_X, eval₂_one, sq] at h0
      exact eq_neg_of_add_eq_zero_left h0
    set x := AdjoinRoot.mk m (C r₀ + C r₁ * X)
    have hx : x = algebraMap R (AdjoinRoot m) r₀ + algebraMap R (AdjoinRoot m) r₁ *
        AdjoinRoot.root m := by simp [x, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
    have hcol0 : Algebra.lmul R (AdjoinRoot m) x (b 0) = r₀ • b 0 + r₁ • b 1 := by
      change x * b 0 = _
      rw [hb0, hb1, mul_one, hx, Algebra.smul_def, Algebra.smul_def, mul_one]
    have hcol1 : Algebra.lmul R (AdjoinRoot m) x (b 1) = (-r₁) • b 0 + r₀ • b 1 := by
      change x * b 1 = _
      rw [hb0, hb1, hx, add_mul, mul_assoc, hroot_sq, Algebra.smul_def, Algebra.smul_def,
        map_neg, mul_one]; ring
    have hmat : LinearMap.toMatrix b b (Algebra.lmul R (AdjoinRoot m) x) =
        Matrix.of fun i j : Fin 2 ↦
          if i = 0 then (if j = 0 then r₀ else -r₁) else (if j = 0 then r₁ else r₀) := by
      ext i j; rw [LinearMap.toMatrix_apply]
      fin_cases j
      · change b.repr (Algebra.lmul R (AdjoinRoot m) x (b 0)) i = _
        rw [hcol0, map_add, map_smul, map_smul, b.repr_self, b.repr_self]
        fin_cases i <;> simp
      · change b.repr (Algebra.lmul R (AdjoinRoot m) x (b 1)) i = _
        rw [hcol1, map_add, map_smul, map_smul, b.repr_self, b.repr_self]
        fin_cases i <;> simp
    rw [hmat, Matrix.det_fin_two]
    change r₀ * r₀ - (-r₁) * r₁ = r₀ ^ 2 + r₁ ^ 2; ring

/-- Complete multiplicativity of `evalXSqAddOneNorm` (the Brahmagupta–Fibonacci identity). -/
theorem evalXSqAddOneNorm_mul {R : Type*} [CommRing R] (h₁ h₂ : R[X]) :
    evalXSqAddOneNorm (h₁ * h₂) = evalXSqAddOneNorm h₁ * evalXSqAddOneNorm h₂ := by
  rw [← evalXSqAddOneNorm_eq_norm_adjoinRoot, ← evalXSqAddOneNorm_eq_norm_adjoinRoot,
    ← evalXSqAddOneNorm_eq_norm_adjoinRoot, map_mul, map_mul]

/-- In characteristic $2$, `evalXSqAddOneNorm h` collapses to `(h.eval 1) ^ 2`. -/
theorem evalXSqAddOneNorm_eq_eval_one_sq_of_char_two {R : Type*} [CommRing R] [CharP R 2]
    (h : R[X]) : evalXSqAddOneNorm h = (h.eval 1) ^ 2 := by
  have h20 : (2 : R) = 0 := CharP.cast_eq_zero R 2
  have h11 : (1 : R) + 1 = 0 := by linear_combination h20
  have hmod : h.eval 1 = (h %ₘ (X ^ 2 + 1 : R[X])).eval 1 := by
    have hev := congrArg (eval 1) (modByMonic_add_div h (X ^ 2 + 1 : R[X]))
    simp only [eval_add, eval_mul, eval_pow, eval_X, one_pow, eval_one, h11, zero_mul,
      add_zero] at hev
    exact hev.symm
  rw [hmod, evalXSqAddOneNorm_def]
  conv_rhs => rw [modByMonic_X_sq_add_one_eq h]
  simp only [eval_add, eval_C, eval_mul, eval_X, mul_one]
  linear_combination -((h %ₘ (X ^ 2 + 1 : R[X])).coeff 0 * (h %ₘ (X ^ 2 + 1 : R[X])).coeff 1) * h20

/-- Resultant symmetry identity: for any monic polynomial $q \in F[X]$, the $F$-algebra norm of
$X^2 + 1$ in `AdjoinRoot q` equals `evalXSqAddOneNorm q`. -/
theorem norm_adjoinRoot_X_sq_add_one {F : Type*} [Field F] {q : F[X]} (hqm : q.Monic) :
    Algebra.norm F (AdjoinRoot.mk q (X ^ 2 + 1 : F[X])) = evalXSqAddOneNorm q := by
  have h1 : q.resultant (X ^ 2 + 1 : F[X]) = (X ^ 2 + 1 : F[X]).resultant q := by
    rw [Polynomial.resultant_comm, natDegree_X_sq_add_one, mul_comm q.natDegree 2, pow_mul,
      neg_one_sq, one_pow, one_mul]
  rw [AdjoinRoot.norm_mk_eq_resultant hqm, h1,
    ← AdjoinRoot.norm_mk_eq_resultant monic_X_sq_add_one, evalXSqAddOneNorm_eq_norm_adjoinRoot]

/-- For a monic irreducible $q \in F[X]$, `evalXSqAddOneNorm q = 0 ↔ q ∣ X ^ 2 + 1`. -/
theorem evalXSqAddOneNorm_eq_zero_iff_dvd {F : Type*} [Field F] {q : F[X]}
    (hqm : q.Monic) (hqi : Irreducible q) :
    evalXSqAddOneNorm q = 0 ↔ q ∣ (X ^ 2 + 1 : F[X]) := by
  have _ : Fact (Irreducible q) := ⟨hqi⟩
  have _ : Module.Finite F (AdjoinRoot q) := (AdjoinRoot.powerBasis hqi.ne_zero).finite
  rw [← norm_adjoinRoot_X_sq_add_one hqm, Algebra.norm_eq_zero_iff, AdjoinRoot.mk_eq_zero]

/-- At the finite place $P_q$ of a monic irreducible $q \in F[X]$, the residue-field norm of
$X^2 + 1$ over $F$ equals `evalXSqAddOneNorm q`. -/
theorem norm_residue_X_sq_add_one_adicOfIrreducible {F : Type*} [Field F] {q : F[X]}
    (hqm : q.Monic) (hqi : Irreducible q)
    (hmem : algebraMap F[X] (RatFunc F) (X ^ 2 + 1 : F[X]) ∈
      (Place.adicOfIrreducible hqi).integers) :
    Algebra.norm F (IsLocalRing.residue (Place.adicOfIrreducible hqi).integers ⟨_, hmem⟩) =
      evalXSqAddOneNorm q := by
  revert hmem; rw [Place.adicOfIrreducible_def hqi]; intro hmem
  set P := Place.ofPrime F (RatFunc F) (IsDedekindDomain.HeightOneSpectrum.ofIrreducible hqi)
  rw [show IsLocalRing.residue P.integers ⟨_, hmem⟩ =
      algebraMap F[X] P.ResidueField (X ^ 2 + 1 : F[X]) by
      rw [Place.algebraMap_residueField]; congr 1,
    ← Place.quotientAlgEquivResidueFieldOfPrime_mk, Algebra.norm_eq_of_algEquiv,
    ← Ideal.quotientEquivAlgOfEq_mk F
      (IsDedekindDomain.HeightOneSpectrum.ofIrreducible_asIdeal hqi).symm,
    Algebra.norm_eq_of_algEquiv]
  exact norm_adjoinRoot_X_sq_add_one hqm

end XSqAddOneNorm

/-! ### 2. Monic polynomial enumeration and formal Euler product over a finite field `F` -/

section MonicHelpers

variable {F : Type*} [Field F]

/-- Monic polynomial $X^n + \sum_{i < n} c_i X^i$ built from its lower coefficients. -/
noncomputable def mkMonic (n : ℕ) (c : Fin n → F) : F[X] :=
  X ^ n + ∑ i : Fin n, C (c i) * X ^ (i : ℕ)

theorem coeff_mkMonic {n : ℕ} (c : Fin n → F) (k : ℕ) :
    (mkMonic n c).coeff k = if h : k < n then c ⟨k, h⟩ else if k = n then 1 else 0 := by
  simp only [mkMonic, coeff_add, coeff_X_pow, finsetSum_coeff, coeff_C_mul_X_pow]
  rcases lt_trichotomy k n with hlt | rfl | hgt
  · simp only [hlt, ↓reduceDIte, hlt.ne, ↓reduceIte, zero_add]
    rw [sum_eq_single ⟨k, hlt⟩ (fun i _ hi ↦ by simp [show k ≠ i.val from fun h ↦
      hi (Fin.ext h.symm)]) (fun h ↦ absurd (mem_univ _) h)]; simp
  · simp only [lt_irrefl, ↓reduceDIte, ↓reduceIte]
    rw [sum_eq_zero fun i _ ↦ by simp [i.isLt.ne'], add_zero]
  · simp only [not_lt.mpr hgt.le, ↓reduceDIte, hgt.ne', ↓reduceIte, zero_add]
    exact sum_eq_zero fun i _ ↦ by simp [show k ≠ i.val by omega]

@[simp, grind =]
theorem mkMonic_natDegree {n : ℕ} (c : Fin n → F) : (mkMonic n c).natDegree = n :=
  le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    rw [coeff_mkMonic]; simp [not_lt.mpr hk.le, hk.ne'])
    (le_natDegree_of_ne_zero (by rw [coeff_mkMonic]; simp))

theorem mkMonic_monic {n : ℕ} (c : Fin n → F) : (mkMonic n c).Monic := by
  rw [Polynomial.Monic, leadingCoeff, mkMonic_natDegree, coeff_mkMonic]; simp

theorem mkMonic_injective (n : ℕ) : Function.Injective (mkMonic (F := F) n) :=
  fun _ _ h ↦ funext fun ⟨k, hk⟩ ↦ by
    simpa only [coeff_mkMonic, hk, ↓reduceDIte] using congrArg (fun g : F[X] ↦ g.coeff k) h

theorem mkMonic_coeff_eq_self {g : F[X]} {n : ℕ} (hm : g.Monic) (hd : g.natDegree = n) :
    mkMonic n (fun i : Fin n ↦ g.coeff i.val) = g := by
  ext k; rw [coeff_mkMonic]; split_ifs with hlt heq
  · rfl
  · rw [heq, ← hd, hm.coeff_natDegree]
  · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

private lemma mul_divByMonic_of_dvd {a b : F[X]} (hb : b.Monic) (hdvd : b ∣ a) :
    b * (a /ₘ b) = a := by
  have h := modByMonic_add_div a b; rwa [(modByMonic_eq_zero_iff_dvd hb).mpr hdvd, zero_add] at h

end MonicHelpers

section MonicEnumeration

variable {F : Type*} [Field F] [Fintype F]

variable (F) in
/-- The finite set of all monic polynomials in $F[X]$ of degree $n$. -/
noncomputable def monicPolys (n : ℕ) : Finset F[X] :=
  let _ := Classical.decEq F
  univ.image fun c : Fin n → F ↦ X ^ n + ∑ i : Fin n, C (c i) * X ^ (i : ℕ)

variable (F) in
lemma monicPolys_def (n : ℕ) :
    monicPolys F n =
      let _ := Classical.decEq F
      univ.image fun c : Fin n → F ↦ X ^ n + ∑ i : Fin n, C (c i) * X ^ (i : ℕ) := rfl

theorem monicPolys_eq_image_mkMonic [DecidableEq F] (n : ℕ) :
    monicPolys F n = univ.image (mkMonic (F := F) n) := by
  classical ext g; simp [monicPolys_def, mkMonic]

@[simp, grind =]
theorem mem_monicPolys {n : ℕ} {g : F[X]} : g ∈ monicPolys F n ↔ g.Monic ∧ g.natDegree = n := by
  classical
  rw [monicPolys_eq_image_mkMonic, mem_image]
  exact ⟨fun ⟨c, _, hc⟩ ↦ hc ▸ ⟨mkMonic_monic c, mkMonic_natDegree c⟩,
    fun ⟨hm, hd⟩ ↦ ⟨fun i ↦ g.coeff i, mem_univ _, mkMonic_coeff_eq_self hm hd⟩⟩

@[simp, grind =]
theorem card_monicPolys (n : ℕ) : (monicPolys F n).card = (Fintype.card F) ^ n := by
  classical
  rw [monicPolys_eq_image_mkMonic, card_image_of_injective _ (mkMonic_injective n), card_univ,
    Fintype.card_fun, Fintype.card_fin]

@[simp, grind =]
theorem monicPolys_zero : monicPolys F 0 = {1} := by
  ext g; rw [mem_monicPolys, mem_singleton]
  exact ⟨fun ⟨hm, hd⟩ ↦ eq_one_of_monic_natDegree_zero hm hd,
    fun h ↦ h ▸ ⟨monic_one, natDegree_one⟩⟩

/-- Degree-one monic polynomials in $F[X]$ are precisely $X - C(x)$ for $x \in F$. -/
theorem monicPolys_one [DecidableEq F] : monicPolys F 1 = univ.image (fun x : F ↦ X - C x) := by
  ext g; rw [mem_monicPolys, mem_image]
  refine ⟨fun ⟨hm, hd⟩ ↦ ⟨-g.coeff 0, mem_univ _, ?_⟩,
    fun ⟨x, _, hx⟩ ↦ hx ▸ ⟨monic_X_sub_C x, natDegree_X_sub_C x⟩⟩
  rw [← mkMonic_coeff_eq_self hm hd]; ext (_ | _ | k) <;> simp [mkMonic]

variable (F) in
/-- The finite set of monic irreducible polynomials in $F[X]$ of degree at most $n$. -/
noncomputable def monicIrredsLe (n : ℕ) : Finset F[X] :=
  let _ := Classical.decEq F
  let _ := Classical.propDecidable
  (Icc 1 n).biUnion fun k ↦ (monicPolys F k).filter Irreducible

variable (F) in
lemma monicIrredsLe_def (n : ℕ) :
    monicIrredsLe F n =
      let _ := Classical.decEq F
      let _ := Classical.propDecidable
      (Icc 1 n).biUnion fun k ↦ (monicPolys F k).filter Irreducible := rfl

@[simp, grind =]
theorem mem_monicIrredsLe {n : ℕ} {q : F[X]} :
    q ∈ monicIrredsLe F n ↔ q.Monic ∧ Irreducible q ∧ q.natDegree ≤ n := by
  classical
  rw [monicIrredsLe_def]; simp only [mem_biUnion, mem_Icc, mem_filter, mem_monicPolys]
  exact ⟨fun ⟨_, ⟨_, hkn⟩, ⟨hm, hdeg⟩, hirr⟩ ↦ ⟨hm, hirr, hdeg ▸ hkn⟩, fun ⟨hm, hirr, hle⟩ ↦
    ⟨q.natDegree, ⟨natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hirr), hle⟩,
      ⟨hm, rfl⟩, hirr⟩⟩

@[simp, grind =]
theorem monicIrredsLe_zero : monicIrredsLe F 0 = ∅ := by
  ext q; simp only [mem_monicIrredsLe, notMem_empty, iff_false, not_and]
  intro _ hirr hle
  exact absurd (natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hirr)) (by omega)

end MonicEnumeration

section MonicEulerProduct

/-- Formal twisted Euler factor $\sum_{m \ge 0} \zeta^m X^{d m} = (1 - \zeta X^d)^{-1}$ in
$\mathbb{C}\llbracket X \rrbracket$. -/
noncomputable def twistedEulerFactor (d : ℕ) (ζ : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun k ↦ if d ∣ k then ζ ^ (k / d) else 0

lemma twistedEulerFactor_def (d : ℕ) (ζ : ℂ) :
    twistedEulerFactor d ζ = PowerSeries.mk fun k ↦ if d ∣ k then ζ ^ (k / d) else 0 := rfl

@[simp, grind =]
theorem coeff_twistedEulerFactor (d : ℕ) (ζ : ℂ) (k : ℕ) :
    PowerSeries.coeff k (twistedEulerFactor d ζ) = if d ∣ k then ζ ^ (k / d) else 0 :=
  PowerSeries.coeff_mk k _

/-- Multiplicative inverse identity `twistedEulerFactor d ζ * (1 - C ζ * X ^ d) = 1` for `d > 0`. -/
theorem twistedEulerFactor_mul_one_sub {d : ℕ} (hd : 0 < d) (ζ : ℂ) :
    twistedEulerFactor d ζ * (1 - PowerSeries.C ζ * PowerSeries.X ^ d) = 1 := by
  ext k
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_one,
    show twistedEulerFactor d ζ * (PowerSeries.C ζ * PowerSeries.X ^ d) =
      PowerSeries.X ^ d * (PowerSeries.C ζ * twistedEulerFactor d ζ) by ring,
    PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_C_mul, coeff_twistedEulerFactor]
  by_cases hdk : d ∣ k
  · rcases eq_or_ne k 0 with rfl | hk0
    · simp [not_le.mpr hd]
    · have hle : d ≤ k := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hdk
      have hdsub : d ∣ k - d := Nat.dvd_sub_self_right.mpr (Or.inl hdk)
      simp only [hdk, ↓reduceIte, hle, hk0, coeff_twistedEulerFactor, hdsub]
      have hdiv : (k - d) / d + 1 = k / d := by
        obtain ⟨m, rfl⟩ := hdk
        have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hk0)
        rw [show d * m - d = d * (m - 1) by rw [Nat.mul_sub, mul_one],
          Nat.mul_div_cancel_left _ hd, Nat.mul_div_cancel_left _ hd]; omega
      rw [← pow_succ', hdiv, sub_self]
  · rcases eq_or_ne k 0 with rfl | hk0
    · exact absurd (dvd_zero d) hdk
    · simp only [hdk, ↓reduceIte, hk0, coeff_twistedEulerFactor]
      by_cases hle : d ≤ k
      · have hlt : d < k := lt_of_le_of_ne hle (fun h ↦ hdk (h ▸ dvd_rfl))
        have hnd : ¬ d ∣ k - d := fun hdsub ↦ hdk <|
          ((Nat.dvd_sub_self_right (m := k) (n := d)).mp hdsub).resolve_right (not_le.mpr hlt)
        simp [hle, hnd]
      · simp [hle]

/-- Logarithmic-derivative (`PowerSeries.seqZeta`) form of `twistedEulerFactor`. -/
theorem twistedEulerFactor_eq_seqZeta {d : ℕ} (hd : 0 < d) (ζ : ℂ) :
    twistedEulerFactor d ζ =
      PowerSeries.seqZeta (fun n ↦ if d ∣ n then (d : ℂ) * ζ ^ (n / d) else 0) := by
  obtain ⟨α, hα⟩ : ∃ α : ℂ, α ^ d = ζ := IsAlgClosed.exists_pow_nat_eq ζ hd
  have htw : twistedEulerFactor d ζ = PowerSeries.rescale α (PowerSeries.eulerFactor ℂ d) := by
    ext k; rw [coeff_twistedEulerFactor, PowerSeries.coeff_rescale, PowerSeries.coeff_eulerFactor]
    split_ifs with h <;> [rw [mul_one, ← hα, ← pow_mul, Nat.mul_div_cancel' h]; simp]
  rw [htw, ← show PowerSeries.map (Rat.castHom ℂ) (PowerSeries.eulerFactor ℚ d) =
      PowerSeries.eulerFactor ℂ d by ext k; simp [PowerSeries.coeff_eulerFactor],
    PowerSeries.eulerFactor_eq_seqZeta hd, ZMod.map_ratCast_seqZeta, PowerSeries.rescale_seqZeta]
  exact PowerSeries.seqZeta_congr fun n _ ↦ by
    split_ifs with h <;> [simp [← hα, ← pow_mul, Nat.mul_div_cancel' h, mul_comm]; simp]

variable {F : Type*} [Field F] [Fintype F]

private noncomputable def monicOn (T : Finset F[X]) (n : ℕ) : Finset F[X] := by
  classical exact (monicPolys F n).filter fun g ↦ ∀ q, q.Monic → Irreducible q → q ∣ g → q ∈ T

private lemma mem_monicOn {T : Finset F[X]} {n : ℕ} {g : F[X]} :
    g ∈ monicOn T n ↔ g.Monic ∧ g.natDegree = n ∧
      ∀ q : F[X], q.Monic → Irreducible q → q ∣ g → q ∈ T := by
  classical simp only [monicOn, mem_filter, mem_monicPolys, and_assoc]

private lemma coeff_prod_twistedEulerFactor_monic {w : F[X] → ℂ} (h1 : w 1 = 1)
    (hmul : ∀ g₁ g₂ : F[X], g₁.Monic → g₂.Monic → w (g₁ * g₂) = w g₁ * w g₂)
    (T : Finset F[X]) (hT : ∀ q ∈ T, q.Monic ∧ Irreducible q) :
    ∀ n : ℕ, PowerSeries.coeff n (∏ q ∈ T, twistedEulerFactor q.natDegree (w q)) =
      ∑ g ∈ monicOn T n, w g := by
  classical
  have hpow : ∀ {q : F[X]}, q.Monic → ∀ m : ℕ, w (q ^ m) = (w q) ^ m := fun hq m ↦ by
    induction m with
    | zero => rw [pow_zero, pow_zero, h1]
    | succ m ih => rw [pow_succ, pow_succ, hmul _ _ (hq.pow m) hq, ih]
  induction T using Finset.induction with
  | empty =>
    intro n; rw [prod_empty, PowerSeries.coeff_one]
    rcases eq_or_ne n 0 with rfl | hn0
    · have hs : monicOn (∅ : Finset F[X]) 0 = {1} := by
        ext g; rw [mem_monicOn, mem_singleton]
        exact ⟨fun ⟨hm, hd, _⟩ ↦ eq_one_of_monic_natDegree_zero hm hd, fun h ↦ h ▸
          ⟨monic_one, natDegree_one, fun _ _ hq hd ↦ absurd (isUnit_of_dvd_one hd) hq.not_isUnit⟩⟩
      simp [hs, h1]
    · have hs : monicOn (∅ : Finset F[X]) n = ∅ := by
        ext g; simp only [mem_monicOn, notMem_empty, iff_false, not_and]; intro hm hd hfa
        have hnu : ¬ IsUnit g := by
          rw [isUnit_iff_degree_eq_zero, degree_eq_natDegree hm.ne_zero, hd]; exact_mod_cast hn0
        obtain ⟨q₀, hqi, hqd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hm.ne_zero
        have hlc : q₀.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hqi.ne_zero
        have hu : IsUnit (C q₀.leadingCoeff⁻¹ : F[X]) :=
          isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hlc))
        exact hfa (C q₀.leadingCoeff⁻¹ * q₀)
          (by rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hlc])
          ((associated_unit_mul_left q₀ _ hu).symm.irreducible hqi)
          ((associated_unit_mul_left q₀ _ hu).dvd_iff_dvd_left.mpr hqd)
      simp [hn0, hs]
  | insert q₀ T hq₀ ih =>
    intro n; have ⟨hq₀_m, hq₀_irr⟩ := hT q₀ (mem_insert_self _ _)
    have hq₀_pos : 0 < q₀.natDegree :=
      natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hq₀_irr)
    rw [prod_insert hq₀, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k l ↦
        PowerSeries.coeff k (twistedEulerFactor q₀.natDegree (w q₀)) *
        PowerSeries.coeff l (∏ q ∈ T, twistedEulerFactor q.natDegree (w q)))]
    simp_rw [coeff_twistedEulerFactor, ih fun q hq ↦ hT q (mem_insert_of_mem hq)]
    rw [show (∑ k ∈ range (n + 1),
        (if q₀.natDegree ∣ k then (w q₀) ^ (k / q₀.natDegree) else 0) *
          ∑ g ∈ monicOn T (n - k), w g) =
        ∑ k ∈ (range (n + 1)).filter (q₀.natDegree ∣ ·),
          ∑ g ∈ monicOn T (n - k), (w q₀) ^ (k / q₀.natDegree) * w g by
      rw [sum_filter]; exact sum_congr rfl fun _ _ ↦ by split_ifs <;> simp [mul_sum], sum_sigma']
    refine sum_nbij' (fun ⟨k, g'⟩ ↦ q₀ ^ (k / q₀.natDegree) * g')
      (fun g ↦ ⟨multiplicity q₀ g * q₀.natDegree, g /ₘ q₀ ^ multiplicity q₀ g⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨k, g'⟩ h; simp only [mem_sigma, mem_filter, mem_range, mem_monicOn] at h ⊢
      obtain ⟨⟨_, hk_dvd⟩, hg'm, hg'd, hg'f⟩ := h
      refine ⟨(hq₀_m.pow _).mul hg'm, by
        rw [(hq₀_m.pow _).natDegree_mul hg'm, natDegree_pow, hg'd, Nat.div_mul_cancel hk_dvd]
        omega, fun q hqm hqi hqd ↦ ?_⟩
      rcases hqi.prime.dvd_or_dvd hqd with h1 | h2
      · rw [eq_of_monic_of_associated hqm hq₀_m
          (hqi.associated_of_dvd hq₀_irr (hqi.prime.dvd_of_dvd_pow h1))]
        exact mem_insert_self _ _
      · exact mem_insert_of_mem (hg'f q hqm hqi h2)
    · intro g hg; simp only [mem_monicOn, mem_sigma, mem_filter, mem_range] at hg ⊢
      obtain ⟨hgm, hgd, hgf⟩ := hg; set e := multiplicity q₀ g
      have hfin := FiniteMultiplicity.of_not_isUnit hq₀_irr.not_isUnit hgm.ne_zero
      have hpm : (q₀ ^ e).Monic := hq₀_m.pow e
      have hmul_eq := mul_divByMonic_of_dvd hpm (pow_multiplicity_dvd q₀ g)
      have hg'm : (g /ₘ q₀ ^ e).Monic := by
        have hlc := congrArg leadingCoeff hmul_eq
        rwa [leadingCoeff_mul, hpm.leadingCoeff, one_mul, hgm.leadingCoeff] at hlc
      have hdeg_add : e * q₀.natDegree + (g /ₘ q₀ ^ e).natDegree = n := by
        have h := congrArg natDegree hmul_eq; rwa [hpm.natDegree_mul hg'm, natDegree_pow, hgd] at h
      have hndvd : ¬ q₀ ∣ g /ₘ q₀ ^ e := fun ⟨r, hr⟩ ↦ by
        have := hfin.le_multiplicity_of_pow_dvd ⟨r, by rw [← hmul_eq, hr, pow_succ]; ring⟩; omega
      exact ⟨⟨by omega, dvd_mul_left q₀.natDegree e⟩, hg'm, by omega, fun q hqm hqi hqd ↦
        (mem_insert.mp (hgf q hqm hqi
          (dvd_trans hqd ⟨q₀ ^ e, by rw [mul_comm, hmul_eq]⟩))).resolve_left fun h ↦
          hndvd (h ▸ hqd)⟩
    · rintro ⟨k, g'⟩ h; simp only [mem_sigma, mem_filter, mem_range, mem_monicOn] at h
      obtain ⟨⟨_, hk_dvd⟩, hg'm, _, hg'f⟩ := h; set m := k / q₀.natDegree
      have hfin := FiniteMultiplicity.of_not_isUnit hq₀_irr.not_isUnit
        ((hq₀_m.pow m).mul hg'm).ne_zero
      have hmult : multiplicity q₀ (q₀ ^ m * g') = m := le_antisymm (by
        by_contra hgt
        have hd := dvd_trans (pow_dvd_pow q₀ (by omega : m + 1 ≤ _))
          (pow_multiplicity_dvd q₀ (q₀ ^ m * g'))
        rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero m hq₀_irr.ne_zero)] at hd
        exact hq₀ (hg'f q₀ hq₀_m hq₀_irr hd)) (hfin.le_multiplicity_of_pow_dvd ⟨g', rfl⟩)
      exact Sigma.ext (by dsimp only; rw [hmult, Nat.div_mul_cancel hk_dvd]) (heq_of_eq <| by
        dsimp only; rw [hmult]; exact mul_left_cancel₀ (hq₀_m.pow m).ne_zero
          (mul_divByMonic_of_dvd (hq₀_m.pow m) (dvd_mul_right (q₀ ^ m) g')))
    · intro g _; dsimp only; rw [Nat.mul_div_cancel _ hq₀_pos]
      exact mul_divByMonic_of_dvd (hq₀_m.pow _) (pow_multiplicity_dvd q₀ g)
    · rintro ⟨k, g'⟩ h; simp only [mem_sigma, mem_filter, mem_monicOn] at h
      dsimp only; rw [hmul _ _ (hq₀_m.pow _) h.2.1, hpow hq₀_m]

/-- Formal generating $L$-series $\sum_{n \ge 0} \bigl(\sum_{g \in \mathcal{M}_n} w(g)\bigr) X^n$
over monic polynomials in $F[X]$ associated to a weight $w$. -/
noncomputable def monicLSeries (w : F[X] → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ ∑ g ∈ monicPolys F n, w g

lemma monicLSeries_def (w : F[X] → ℂ) :
    monicLSeries w = PowerSeries.mk fun n ↦ ∑ g ∈ monicPolys F n, w g := rfl

@[simp, grind =]
theorem coeff_monicLSeries (w : F[X] → ℂ) (n : ℕ) :
    PowerSeries.coeff n (monicLSeries w) = ∑ g ∈ monicPolys F n, w g :=
  PowerSeries.coeff_mk n _

/-- Constant term of `ExponentialSum.monicLSeries`: `[X^0] monicLSeries w = w 1`. -/
theorem coeff_zero_monicLSeries (w : F[X] → ℂ) :
    PowerSeries.coeff 0 (monicLSeries w) = w 1 := by
  rw [coeff_monicLSeries, monicPolys_zero, sum_singleton]

/-- Irreducible-factor logarithmic-derivative trace sequence
$\sum_{\deg q \mid n} (\deg q) w(q)^{n / \deg q}$ over monic irreducibles in $F[X]$. -/
noncomputable def monicTraceSum (w : F[X] → ℂ) (n : ℕ) : ℂ :=
  ∑ q ∈ monicIrredsLe F n,
    if q.natDegree ∣ n then (q.natDegree : ℂ) * (w q) ^ (n / q.natDegree) else 0

lemma monicTraceSum_def (w : F[X] → ℂ) (n : ℕ) :
    monicTraceSum w n = ∑ q ∈ monicIrredsLe F n,
      if q.natDegree ∣ n then (q.natDegree : ℂ) * (w q) ^ (n / q.natDegree) else 0 := rfl

@[simp, grind =]
theorem monicTraceSum_zero (w : F[X] → ℂ) : monicTraceSum w 0 = 0 := by
  simp [monicTraceSum_def]

/-- **Monic Euler product identity over an arbitrary finite field**: for any weight $w : F[X] \to
\mathbb{C}$ satisfying $w(1) = 1$ and $w(g_1 g_2) = w(g_1) w(g_2)$ on monic polynomials,
`monicLSeries w` equals `PowerSeries.seqZeta (monicTraceSum w)`. -/
theorem monicLSeries_eq_seqZeta {w : F[X] → ℂ} (h1 : w 1 = 1)
    (hmul : ∀ g₁ g₂ : F[X], g₁.Monic → g₂.Monic → w (g₁ * g₂) = w g₁ * w g₂) :
    monicLSeries w = PowerSeries.seqZeta (monicTraceSum w) := by
  ext n; rw [coeff_monicLSeries]; set T : Finset F[X] := monicIrredsLe F n
  have hT : ∀ q ∈ T, q.Monic ∧ Irreducible q := fun q hq ↦
    ⟨(mem_monicIrredsLe.mp hq).1, (mem_monicIrredsLe.mp hq).2.1⟩
  have hset : monicOn T n = monicPolys F n := by
    ext g; simp only [mem_monicOn, mem_monicPolys]
    exact ⟨fun ⟨hm, hd, _⟩ ↦ ⟨hm, hd⟩, fun ⟨hm, hd⟩ ↦ ⟨hm, hd, fun q hqm hqi hqd ↦
      mem_monicIrredsLe.mpr ⟨hqm, hqi, (natDegree_le_of_dvd hqd hm.ne_zero).trans_eq hd⟩⟩⟩
  rw [← hset, ← coeff_prod_twistedEulerFactor_monic h1 hmul T hT n,
    show (∏ q ∈ T, twistedEulerFactor q.natDegree (w q)) = PowerSeries.seqZeta (fun k ↦
      ∑ q ∈ T, if q.natDegree ∣ k then (q.natDegree : ℂ) * (w q) ^ (k / q.natDegree) else 0) by
      rw [PowerSeries.seqZeta_sum]; exact prod_congr rfl fun q hq ↦
        twistedEulerFactor_eq_seqZeta
          (natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible (hT q hq).2)) (w q)]
  refine coeff_seqZeta_eq_of_eq_le (N := n) (fun k hk1 hkn ↦ ?_) le_rfl
  rw [monicTraceSum_def]
  exact (sum_subset
    (fun q hq ↦ let ⟨hqm, hqi, hqd⟩ := mem_monicIrredsLe.mp hq
      mem_monicIrredsLe.mpr ⟨hqm, hqi, hqd.trans hkn⟩)
    (fun q hq hqnot ↦ by
      have hnd : ¬ q.natDegree ∣ k := fun hd ↦ hqnot (mem_monicIrredsLe.mpr
        ⟨(hT q hq).1, (hT q hq).2, Nat.le_of_dvd (by omega) hd⟩)
      simp [hnd])).symm

end MonicEulerProduct

end ExponentialSum
