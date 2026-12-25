module

public import PaperLib.Combinatorics.SpectralGraph.HashimotoMatrix
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.RingTheory.PowerSeries.Exp

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Ihara–Selberg Zeta Function and Complex Euler Product

This module develops the formal power series and analytic Euler product theory of the
Ihara–Selberg zeta function of a finite simple graph `G`, building on the Hashimoto non-backtracking
matrix and prime reduced cycle classes in
`PaperLib.Combinatorics.SpectralGraph.HashimotoMatrix`:

1. **Ihara–Selberg formal power series identities**:
   `SimpleGraph.iharaZetaSeries`, its determinant inverse identity
   `SimpleGraph.iharaZetaSeries_mul_det_one_sub_X_smul`, its exponential trace formula
   `SimpleGraph.iharaZetaSeries_eq_exp_trace`, and its logarithmic derivative identity
   `SimpleGraph.derivative_iharaZetaSeries_mul_det`.
2. **Complex Euler product convergence**:
   absolute summability `SimpleGraph.summable_norm_primeReducedCycleClass` and unconditional
   infinite product convergence `SimpleGraph.hasProd_one_sub_primeReducedCycleClass` and
   `SimpleGraph.hasProd_inv_one_sub_primeReducedCycleClass` in the disk
   `‖u‖ * Fintype.card G.Dart < 1`.
3. **Concrete witnesses on `K_2` and `K_3`**:
   explicit evaluations of prime reduced cycles, Hashimoto determinants, and Ihara zeta series on
   `(⊤ : SimpleGraph (Fin 2))` and `(⊤ : SimpleGraph (Fin 3))`.

## Main declarations

- `SimpleGraph.iharaZetaCoeff`, `SimpleGraph.iharaZetaSeries`,
  `SimpleGraph.iharaZetaSeries_mul_det_one_sub_X_smul`,
  `SimpleGraph.iharaZetaSeries_eq_exp_trace`, `SimpleGraph.derivative_iharaZetaSeries_mul_det`:
  formal Ihara–Selberg power series and determinant/exponential identities.
- `SimpleGraph.summable_norm_primeReducedCycleClass`,
  `SimpleGraph.hasProd_one_sub_primeReducedCycleClass`,
  `SimpleGraph.hasProd_inv_one_sub_primeReducedCycleClass`: complex Euler product convergence.
- `SimpleGraph.isEmpty_primeReducedCycleClass_completeGraph_fin_two`,
  `SimpleGraph.iharaZetaSeries_completeGraph_fin_two`,
  `SimpleGraph.primeReducedCycleCount_completeGraph_fin_three`,
  `SimpleGraph.det_one_sub_smul_hashimotoMatrix_completeGraph_fin_three`,
  `SimpleGraph.coeff_iharaZetaSeries_completeGraph_fin_three`: explicit witnesses on `K_2`
  and `K_3`.

## References

* Yusuke Ide, Takashi Komatsu, Norio Konno, Iwao Sato, *Metzler/Zeta Correspondence*,
  arXiv:2205.00457 (2022) (source licensed under CC0 1.0).
-/

@[expose] public section

open scoped Matrix Finset Polynomial

namespace SimpleGraph

/-! ### 1. Ihara–Selberg Formal Power Series and Complex Euler Product -/

section IharaZetaSeries

/-- The `n`-th Taylor coefficient of the Ihara–Selberg zeta series of `G`, equal to the number of
multisets of prime reduced cycle classes of total length `n`. -/
noncomputable def iharaZetaCoeff {V : Type*} (G : SimpleGraph V) (n : ℕ) : ℕ :=
  PowerSeries.coeff n (∏ d ∈ Finset.Icc 1 n,
    (PowerSeries.mk fun m ↦ if d ∣ m then (1 : ℕ) else 0) ^ G.primeReducedCycleCount d)

/-- The Ihara–Selberg formal power series `ζ_G(X) ∈ R⟦X⟧` over any commutative ring `R`. -/
noncomputable def iharaZetaSeries {V : Type*} (G : SimpleGraph V) (R : Type*) [CommRing R] :
    PowerSeries R :=
  PowerSeries.mk fun n ↦ (G.iharaZetaCoeff n : R)

/-- Definitional equation for `SimpleGraph.iharaZetaSeries`. -/
theorem iharaZetaSeries_def {V : Type*} (G : SimpleGraph V) (R : Type*) [CommRing R] :
    G.iharaZetaSeries R = PowerSeries.mk fun n ↦ (G.iharaZetaCoeff n : R) := rfl

/-- Coefficient formula for `SimpleGraph.iharaZetaSeries`. -/
@[simp, grind =]
theorem coeff_iharaZetaSeries {V : Type*} (G : SimpleGraph V) (R : Type*) [CommRing R] (n : ℕ) :
    PowerSeries.coeff n (G.iharaZetaSeries R) = (G.iharaZetaCoeff n : R) := PowerSeries.coeff_mk _ _

/-- Constant term of `SimpleGraph.iharaZetaSeries` is `1`. -/
@[simp]
theorem constantCoeff_iharaZetaSeries {V : Type*} (G : SimpleGraph V) (R : Type*) [CommRing R] :
    PowerSeries.constantCoeff (G.iharaZetaSeries R) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_iharaZetaSeries]; simp [iharaZetaCoeff]

/-- Ring homomorphisms preserve `SimpleGraph.iharaZetaSeries`. -/
theorem map_iharaZetaSeries {V : Type*} (G : SimpleGraph V) {R S : Type*} [CommRing R]
    [CommRing S] (φ : R →+* S) :
    (G.iharaZetaSeries R).map φ = G.iharaZetaSeries S := by ext n; simp [iharaZetaSeries]

private lemma dvd_iff_dvd_sub {d m : ℕ} (hle : d ≤ m) : d ∣ m ↔ d ∣ (m - d) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle; simp [Nat.dvd_add_self_left]

private lemma coeff_one_sub_X_pow_mul_indicator {R : Type*} [CommRing R] {d : ℕ} (hd : 1 ≤ d) :
    (1 - PowerSeries.X ^ d) * (PowerSeries.mk fun m ↦ if d ∣ m then (1 : R) else 0) = 1 := by
  ext m; rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk,
    PowerSeries.coeff_one]
  by_cases hlt : m < d
  · simp only [Nat.not_le_of_gt hlt, ↓reduceIte, sub_zero]
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · simp
    · simp [Nat.ne_of_gt hm0, Nat.not_dvd_of_pos_of_lt hm0 hlt]
  · have hle : d ≤ m := Nat.le_of_not_lt hlt
    have hm0 : m ≠ 0 := by omega
    simp only [hle, hm0, ↓reduceIte]
    by_cases hdvd : d ∣ m
    · simp [hdvd, (dvd_iff_dvd_sub hle).mp hdvd]
    · simp [hdvd, show ¬ d ∣ (m - d) from fun h ↦ hdvd ((dvd_iff_dvd_sub hle).mpr h)]

private lemma polynomial_derivative_prod {ι R : Type*} [CommRing R] [DecidableEq ι] (s : Finset ι)
    (f : ι → R[X]) :
    Polynomial.derivative (∏ i ∈ s, f i) =
      ∑ i ∈ s, Polynomial.derivative (f i) * ∏ j ∈ s.erase i, f j := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Polynomial.derivative_mul, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.erase_insert_of_ne (fun h : a = i ↦ ha (h ▸ hi)),
      Finset.prod_insert (fun h ↦ ha (Finset.mem_of_mem_erase h))]; ring

private lemma polynomial_derivative_det {ι R : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R[X]) :
    Polynomial.derivative M.det = (M.adjugate * M.map Polynomial.derivative).trace := by
  rw [Matrix.det_apply, map_sum]
  simp_rw [Units.smul_def, map_zsmul, polynomial_derivative_prod, Finset.smul_sum]
  rw [Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.map_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcramer : (M.updateCol j (fun i ↦ Polynomial.derivative (M i j))).det =
      ∑ i : ι, M.adjugate j i * Polynomial.derivative (M i j) := by
    rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec, dotProduct]
  rw [← hcramer, Matrix.det_apply]; refine Finset.sum_congr rfl fun σ _ ↦ ?_; congr 1
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Matrix.updateCol_self]
  congr 1; refine Finset.prod_congr rfl fun k hk ↦ ?_
  rw [Matrix.updateCol_ne (Finset.ne_of_mem_erase hk)]

private lemma derivative_det_one_sub_X_smul_powerSeries {ι R : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] (T : Matrix ι ι R) :
    PowerSeries.derivative (1 - (PowerSeries.X : PowerSeries R) • T.map PowerSeries.C).det =
      -(1 - (PowerSeries.X : PowerSeries R) • T.map PowerSeries.C).det *
        PowerSeries.mk fun n ↦ (T ^ (n + 1)).trace := by
  let ιP : R[X] →+* PowerSeries R := Polynomial.coeToPowerSeries.ringHom
  let MP : Matrix ι ι R[X] := 1 - (Polynomial.X : R[X]) • T.map Polynomial.C
  let MS : Matrix ι ι (PowerSeries R) :=
    (1 : Matrix ι ι (PowerSeries R)) - (PowerSeries.X : PowerSeries R) • T.map PowerSeries.C
  have hιX : ιP Polynomial.X = PowerSeries.X := by ext n; simp [ιP, PowerSeries.coeff_X]
  have hιC : ∀ c : R, ιP (Polynomial.C c) = PowerSeries.C c := fun c ↦ by
    ext n; rcases n with _ | n <;> simp [ιP]
  have hmapM : MP.map ιP = MS := by
    ext i j; by_cases hij : i = j <;>
      simp only [MP, MS, Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
        map_sub, map_one, map_zero, map_mul, hιX, hιC, hij, ↓reduceIte, smul_eq_mul]
  have hdet_eq : (MP.det : PowerSeries R) = MS.det := by
    change ιP MP.det = MS.det; rw [← hmapM, RingHom.map_det]; rfl
  have hderiv_map : MP.map Polynomial.derivative = -(T.map Polynomial.C) := by
    ext i j; by_cases hij : i = j <;> simp [MP, hij]
  have hjac : PowerSeries.derivative MS.det =
      ((MS.adjugate * (-(T.map PowerSeries.C)))).trace := by
    rw [← hdet_eq, PowerSeries.derivative_coe, polynomial_derivative_det, hderiv_map]
    change ιP ((MP.adjugate * (-(T.map Polynomial.C))).trace) = _
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.neg_apply, map_sum,
      map_mul, map_neg, Matrix.map_apply]
    have hadj : MP.adjugate.map ιP = MS.adjugate := by
      change ιP.mapMatrix MP.adjugate = MS.adjugate
      rw [RingHom.map_adjugate]; change (MP.map ιP).adjugate = MS.adjugate; rw [hmapM]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1; · exact congrFun (congrFun hadj j) i
    · simp [hιC]
  ext n; rw [hjac]
  let S : Matrix ι ι (PowerSeries R) :=
    ∑ k ∈ Finset.range (n + 1), (PowerSeries.X : PowerSeries R) ^ k • (T ^ k).map PowerSeries.C
  have hgeom : MS * S =
      1 - (PowerSeries.X : PowerSeries R) ^ (n + 1) • (T ^ (n + 1)).map PowerSeries.C := by
    have hsub : MS * S = S - (PowerSeries.X : PowerSeries R) • T.map PowerSeries.C * S := by
      simp [MS, sub_mul]
    have hshift : (PowerSeries.X : PowerSeries R) • T.map PowerSeries.C * S =
        ∑ k ∈ Finset.range (n + 1),
          (PowerSeries.X : PowerSeries R) ^ (k + 1) • (T ^ (k + 1)).map PowerSeries.C := by
      simp only [S, Matrix.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.map_mul]; simp [pow_succ']
    dsimp only [S]
    rw [hsub, hshift, ← Finset.sum_sub_distrib,
      Finset.sum_range_sub'
        (fun k ↦ (PowerSeries.X : PowerSeries R) ^ k • (T ^ k).map PowerSeries.C) (n + 1)]; simp
  have hadj_mul := congrArg (fun X ↦ X * S * (-(T.map PowerSeries.C))) (Matrix.adjugate_mul MS)
  rw [Matrix.mul_assoc MS.adjugate MS S, hgeom, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul] at hadj_mul
  have htrace := congrArg Matrix.trace hadj_mul
  rw [Matrix.trace_sub, Matrix.trace_smul] at htrace
  have hrem_zero : PowerSeries.coeff n
      ((MS.adjugate *
        ((PowerSeries.X : PowerSeries R) ^ (n + 1) • (T ^ (n + 1)).map PowerSeries.C) *
        (-(T.map PowerSeries.C))).trace) = 0 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.neg_apply, smul_eq_mul, Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    have hmul : MS.adjugate i k * ((PowerSeries.X : PowerSeries R) ^ (n + 1) *
          (T ^ (n + 1)).map PowerSeries.C k j) * -(T.map PowerSeries.C j i) =
        (PowerSeries.X : PowerSeries R) ^ (n + 1) *
          (MS.adjugate i k * (T ^ (n + 1)).map PowerSeries.C k j * -(T.map PowerSeries.C j i)) := by
      ring
    rw [hmul, PowerSeries.coeff_X_pow_mul']; simp
  have hmain_eq : PowerSeries.coeff n ((MS.adjugate * (-(T.map PowerSeries.C))).trace) =
      PowerSeries.coeff n (MS.det • (S * (-(T.map PowerSeries.C))).trace) := by
    have hcoeff := congrArg (PowerSeries.coeff n) htrace
    rw [map_sub, hrem_zero, sub_zero] at hcoeff; exact hcoeff
  have hS_trace : (S * (-(T.map PowerSeries.C))).trace =
      -∑ k ∈ Finset.range (n + 1), (T ^ (k + 1)).trace • (PowerSeries.X : PowerSeries R) ^ k := by
    simp only [S, Finset.sum_mul, Matrix.mul_neg, Matrix.trace_sum, Matrix.trace_neg,
      Finset.sum_neg_distrib]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, ← Matrix.map_mul, ← pow_succ]
    simp [Matrix.trace, Algebra.smul_def, mul_comm]
  rw [hmain_eq, hS_trace, smul_eq_mul, mul_neg, neg_mul, map_neg, map_neg]; congr 1
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun ⟨a, b⟩ hab ↦ ?_; congr 1
  have hb : b < n + 1 := Nat.lt_succ_of_le (Finset.mem_antidiagonal.mp hab ▸ Nat.le_add_left b a)
  simp only [PowerSeries.coeff_mk, map_sum, PowerSeries.coeff_smul,
    PowerSeries.coeff_X_pow, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_range, hb, ↓reduceIte]

private noncomputable def expSeries {R : Type*} [CommRing R] [Algebra ℚ R]
    (f : PowerSeries R) : PowerSeries R := (PowerSeries.exp R).subst f

private lemma derivative_expSeries {R : Type*} [CommRing R] [Algebra ℚ R] {f : PowerSeries R}
    (hf : PowerSeries.constantCoeff f = 0) :
    PowerSeries.derivative (expSeries f) = expSeries f * PowerSeries.derivative f := by
  rw [expSeries, PowerSeries.derivative_subst (PowerSeries.HasSubst.of_constantCoeff_zero' hf),
    PowerSeries.derivative_exp]

private lemma constantCoeff_expSeries {R : Type*} [CommRing R] [Algebra ℚ R] {f : PowerSeries R}
    (hf : PowerSeries.constantCoeff f = 0) : PowerSeries.constantCoeff (expSeries f) = 1 := by
  rw [expSeries, PowerSeries.constantCoeff_eq,
    PowerSeries.constantCoeff_subst_of_constantCoeff_zero hf, PowerSeries.constantCoeff_exp,
    map_one]

private lemma expSeries_zero {R : Type*} [CommRing R] [Algebra ℚ R] :
    expSeries (0 : PowerSeries R) = 1 := by
  ext n; rw [expSeries,
    PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)),
    PowerSeries.coeff_one]
  rcases n with _ | n
  · refine (finsum_eq_single _ 0 fun d hd ↦ by simp [hd]).trans (by simp [PowerSeries.coeff_exp])
  · refine finsum_eq_zero_of_forall_eq_zero fun d ↦ ?_
    rcases d with _ | d <;> simp [zero_pow (Nat.succ_ne_zero _)]

private lemma eq_of_derivative_eq_of_algebra_rat {R : Type*} [CommRing R] [Algebra ℚ R]
    {f g : PowerSeries R} (hd : PowerSeries.derivative f = PowerSeries.derivative g)
    (hc : PowerSeries.constantCoeff f = PowerSeries.constantCoeff g) : f = g := by
  ext n; rcases n with _ | n
  · simpa only [PowerSeries.coeff_zero_eq_constantCoeff] using hc
  · have h1 := congrArg (PowerSeries.coeff n) hd
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative] at h1
    have hmul := congrArg (fun x : R ↦ x * algebraMap ℚ R (1 / ((n : ℚ) + 1))) h1
    have hinv : ((n : R) + 1) * algebraMap ℚ R (1 / ((n : ℚ) + 1)) = 1 := by
      have : ((n : R) + 1) = algebraMap ℚ R ((n : ℚ) + 1) := by simp
      rw [this, ← map_mul, mul_one_div_cancel (by exact_mod_cast Nat.succ_ne_zero n), map_one]
    simpa only [mul_assoc, hinv, mul_one] using hmul

private lemma expSeries_add {R : Type*} [CommRing R] [Algebra ℚ R]
    {f g : PowerSeries R}
    (hf : PowerSeries.constantCoeff f = 0) (hg : PowerSeries.constantCoeff g = 0) :
    expSeries (f + g) = expSeries f * expSeries g := by
  have hfg : PowerSeries.constantCoeff (f + g) = 0 := by simp [hf, hg]
  have hnf : PowerSeries.constantCoeff (-f) = 0 := by rw [map_neg, hf, neg_zero]
  have hng : PowerSeries.constantCoeff (-g) = 0 := by rw [map_neg, hg, neg_zero]
  have hneg (h : PowerSeries R) (hh : PowerSeries.constantCoeff h = 0) :
      expSeries h * expSeries (-h) = 1 := by
    have hnh : PowerSeries.constantCoeff (-h) = 0 := by rw [map_neg, hh, neg_zero]
    refine eq_of_derivative_eq_of_algebra_rat ?_ (by simp [constantCoeff_expSeries, hh, hnh])
    rw [Derivation.leibniz, PowerSeries.derivative_one, derivative_expSeries hh,
      derivative_expSeries hnh, map_neg, smul_eq_mul]; ring
  have h1 : expSeries (f + g) * (expSeries (-f) * expSeries (-g)) = 1 := by
    refine eq_of_derivative_eq_of_algebra_rat ?_ (by simp [constantCoeff_expSeries, hnf, hng, hfg])
    rw [Derivation.leibniz, Derivation.leibniz, PowerSeries.derivative_one,
      derivative_expSeries hfg, derivative_expSeries hnf, derivative_expSeries hng,
      map_add, map_neg, map_neg, smul_eq_mul]; ring
  calc
    expSeries (f + g) = expSeries (f + g) * (expSeries f * expSeries (-f)) *
        (expSeries g * expSeries (-g)) := by rw [hneg f hf, hneg g hg, mul_one, mul_one]
    _ = (expSeries (f + g) * (expSeries (-f) * expSeries (-g))) *
          (expSeries f * expSeries g) := by ring
    _ = expSeries f * expSeries g := by rw [h1, one_mul]

private lemma expSeries_sum {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℚ)
    (hf : ∀ i ∈ s, PowerSeries.constantCoeff (f i) = 0) :
    expSeries (∑ i ∈ s, f i) = ∏ i ∈ s, expSeries (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty, expSeries_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha,
      expSeries_add (hf a (Finset.mem_insert_self a s))
        (by rw [map_sum]; exact Finset.sum_eq_zero fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma coeff_expSeries_congr_of_le {R : Type*} [CommRing R] [Algebra ℚ R] [HasUniqueDiv R]
    (f g : PowerSeries R)
    (hf : PowerSeries.constantCoeff f = 0) (hg : PowerSeries.constantCoeff g = 0) (n : ℕ)
    (h : ∀ m ≤ n, PowerSeries.coeff m f = PowerSeries.coeff m g) :
    PowerSeries.coeff n (expSeries f) = PowerSeries.coeff n (expSeries g) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_expSeries, hf, hg]
    | succ k =>
      have h1 := congrArg (PowerSeries.coeff k) (derivative_expSeries hf)
      have h2 := congrArg (PowerSeries.coeff k) (derivative_expSeries hg)
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul] at h1
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul] at h2
      have hsum : ∑ x ∈ Finset.antidiagonal k,
            PowerSeries.coeff x.1 (expSeries f) * PowerSeries.coeff x.2 (PowerSeries.derivative f) =
          ∑ x ∈ Finset.antidiagonal k,
            PowerSeries.coeff x.1 (expSeries g) *
              PowerSeries.coeff x.2 (PowerSeries.derivative g) := by
        refine Finset.sum_congr rfl fun ⟨a, b⟩ hab ↦ ?_
        have hab_eq : a + b = k := Finset.mem_antidiagonal.mp hab
        rw [ih a (by omega) (fun m hm ↦ h m (by omega)),
          PowerSeries.coeff_derivative, PowerSeries.coeff_derivative, h (b + 1) (by omega)]
      have hmul_eq : PowerSeries.coeff (k + 1) (expSeries f) * ((k : R) + 1) =
          PowerSeries.coeff (k + 1) (expSeries g) * ((k : R) + 1) := h1.trans (hsum.trans h2.symm)
      have hcast : ((k : R) + 1) = (((k + 1 : ℕ) : R)) := by push_cast; rfl
      rw [hcast, mul_comm _ (((k + 1 : ℕ) : R)), ← nsmul_eq_mul,
        mul_comm _ (((k + 1 : ℕ) : R)), ← nsmul_eq_mul] at hmul_eq
      exact smul_right_injective R (Nat.succ_ne_zero k) hmul_eq

private lemma coeff_expSeries_monomial (k : ℕ) (hk : 1 ≤ k) (a : ℂ) (m : ℕ) :
    PowerSeries.coeff m (expSeries (a • PowerSeries.X ^ k)) =
      if k ∣ m then a ^ (m / k) / ((m / k).factorial : ℂ) else 0 := by
  have hk0 : k ≠ 0 := Nat.ne_of_gt hk
  have hX0 : PowerSeries.constantCoeff (a • (PowerSeries.X : PowerSeries ℂ) ^ k) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_smul,
      PowerSeries.coeff_X_pow]; simp [hk0.symm]
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_expSeries, hX0]
    | succ r =>
      have hd := congrArg (PowerSeries.coeff r) (derivative_expSeries hX0)
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul, Derivation.map_smul,
        PowerSeries.derivative_pow, PowerSeries.derivative_X, mul_one] at hd
      have hr_ne : ((r : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
      have hsum : ∑ x ∈ Finset.antidiagonal r,
            PowerSeries.coeff x.1 (expSeries (a • PowerSeries.X ^ k)) *
              PowerSeries.coeff x.2 (a • ((k : PowerSeries ℂ) * PowerSeries.X ^ (k - 1))) =
          if k ∣ (r + 1) then
            a ^ ((r + 1) / k) / (((r + 1) / k - 1).factorial : ℂ) * (k : ℂ) else 0 := by
        by_cases hlt : r < k - 1
        · have hndvd : ¬ (k ∣ (r + 1)) := fun hdvd ↦ by
            have hle1 := Nat.le_of_dvd (Nat.succ_pos r) hdvd; omega
          simp only [hndvd, ↓reduceIte]; refine Finset.sum_eq_zero fun ⟨x₁, x₂⟩ hx ↦ ?_
          have hx_eq : x₁ + x₂ = r := Finset.mem_antidiagonal.mp hx
          have hx2_ne : x₂ ≠ k - 1 := by omega
          simp [PowerSeries.coeff_X_pow, hx2_ne]
        · have hle : k - 1 ≤ r := Nat.le_of_not_lt hlt
          have hmem : (r - (k - 1), k - 1) ∈ Finset.antidiagonal r :=
            Finset.mem_antidiagonal.mpr (Nat.sub_add_cancel hle)
          rw [Finset.sum_eq_single (r - (k - 1), k - 1)]
          · simp only [PowerSeries.coeff_smul, PowerSeries.coeff_natCast_mul,
              PowerSeries.coeff_X_pow, ↓reduceIte, smul_eq_mul, mul_one]
            rw [ih (r - (k - 1)) (by omega)]
            have hsub_eq : r - (k - 1) + k = r + 1 := by omega
            have hiff : k ∣ (r - (k - 1)) ↔ k ∣ (r + 1) := by
              rw [← hsub_eq]; exact ⟨fun h ↦ dvd_add h (dvd_refl k), Nat.dvd_add_self_right.mp⟩
            by_cases hdvd : k ∣ (r + 1)
            · simp only [hdvd, hiff.mpr hdvd, ↓reduceIte]
              have hdiv_pos : 1 ≤ (r + 1) / k :=
                Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos r) hdvd) hk
              have hdiv_sub : (r - (k - 1)) / k = (r + 1) / k - 1 := by
                have h1 := Nat.add_div_right (r - (k - 1)) hk; rw [hsub_eq] at h1; omega
              rw [hdiv_sub, ← mul_assoc, div_mul_eq_mul_div, ← pow_succ,
                Nat.sub_add_cancel hdiv_pos]
            · simp [hdvd, mt hiff.mp hdvd]
          · intro ⟨x₁, x₂⟩ hx hne
            have hx_eq : x₁ + x₂ = r := Finset.mem_antidiagonal.mp hx
            have hx2_ne : x₂ ≠ k - 1 := fun h2 ↦ hne (Prod.ext (by omega) h2)
            simp [PowerSeries.coeff_X_pow, hx2_ne]
          · intro hnot; exact absurd hmem hnot
      rw [hsum] at hd
      by_cases hdvd : k ∣ (r + 1)
      · simp only [hdvd, ↓reduceIte] at hd ⊢
        have hdiv_pos : 1 ≤ (r + 1) / k := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos r) hdvd) hk
        have hfac : ((r + 1) / k).factorial = ((r + 1) / k) * ((r + 1) / k - 1).factorial := by
          conv_lhs => rw [← Nat.sub_add_cancel hdiv_pos]
          rw [Nat.factorial_succ, Nat.sub_add_cancel hdiv_pos]
        have hmul_k : (((r + 1) / k : ℕ) : ℂ) * (k : ℂ) = (r : ℂ) + 1 := by
          exact_mod_cast Nat.div_mul_cancel hdvd
        apply mul_right_cancel₀ hr_ne; rw [hd, hfac, Nat.cast_mul, ← hmul_k]
        field_simp [(Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _) :
            (((r + 1) / k - 1).factorial : ℂ) ≠ 0),
          (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hdiv_pos) : (((r + 1) / k : ℕ) : ℂ) ≠ 0),
          (Nat.cast_ne_zero.mpr hk0 : (k : ℂ) ≠ 0)]
      · simp only [hdvd, ↓reduceIte] at hd ⊢; exact mul_eq_zero.mp hd |>.resolve_right hr_ne

private lemma not_dvd_of_not_mem_range_mul_left {k m : ℕ}
    (hm : m ∉ Set.range (fun j : ℕ ↦ j * k)) : ¬ k ∣ m := by
  intro ⟨j, hj⟩; exact hm ⟨j, by linarith⟩

private lemma exp_monomial_hasSum (k : ℕ) (hk : 1 ≤ k) (a u : ℂ) :
    HasSum (fun m : ℕ ↦ PowerSeries.coeff m (expSeries (a • PowerSeries.X ^ k)) * u ^ m)
      (Complex.exp (a * u ^ k)) := by
  have hk0 : k ≠ 0 := Nat.ne_of_gt hk
  simp_rw [coeff_expSeries_monomial k hk a]
  have hsum_j : HasSum (fun j : ℕ ↦ (a * u ^ k) ^ j / (j.factorial : ℂ))
      (Complex.exp (a * u ^ k)) := by
    rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp (a * u ^ k)
  have hg : ∀ m ∉ Set.range (fun j : ℕ ↦ j * k),
      ((if k ∣ m then a ^ (m / k) / ((m / k).factorial : ℂ) else 0) * u ^ m) = 0 := fun m hm ↦ by
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_dvd_of_not_mem_range_mul_left hm), zero_mul]
  refine ((mul_left_injective₀ hk0).hasSum_iff hg).mp (hsum_j.congr_fun fun j ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [mul_comm j k, ite_eq_left_iff.mpr fun h ↦ absurd (dvd_mul_right k j) h,
    Nat.mul_div_cancel_left j hk, mul_pow, ← pow_mul, div_mul_eq_mul_div]

private lemma exp_monomial_summable_norm (k : ℕ) (hk : 1 ≤ k) (a u : ℂ) :
    Summable (fun m : ℕ ↦ ‖PowerSeries.coeff m (expSeries (a • PowerSeries.X ^ k)) * u ^ m‖) := by
  refine (exp_monomial_hasSum k hk ‖a‖ ‖u‖).summable.norm.congr fun m ↦ ?_
  simp only [coeff_expSeries_monomial k hk, norm_mul, norm_pow, apply_ite norm, norm_div,
    Complex.norm_natCast, norm_zero, Complex.norm_of_nonneg (norm_nonneg a),
    Complex.norm_of_nonneg (norm_nonneg u)]

private lemma constantCoeff_det_one_sub_X_smul {ι R : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] (T : Matrix ι ι R) :
    PowerSeries.constantCoeff
      (1 - (PowerSeries.X : PowerSeries R) • T.map PowerSeries.C).det = 1 := by
  rw [RingHom.map_det]
  have hM : (1 - (PowerSeries.X : PowerSeries R) • T.map PowerSeries.C).map
      PowerSeries.constantCoeff = (1 : Matrix ι ι R) := by
    ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  rw [show PowerSeries.constantCoeff.mapMatrix
    (1 - (PowerSeries.X : PowerSeries R) • T.map PowerSeries.C) = (1 : Matrix ι ι R) from hM,
    Matrix.det_one]

section GraphZeta

variable {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

private noncomputable def traceLogSeries : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ if n = 0 then 0 else ((G.hashimotoMatrix ℚ ^ n).trace) / (n : ℚ)

private lemma constantCoeff_traceLogSeries : PowerSeries.constantCoeff (traceLogSeries G) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, traceLogSeries, PowerSeries.coeff_mk]; simp

private lemma derivative_traceLogSeries :
    PowerSeries.derivative (traceLogSeries G) =
      PowerSeries.mk fun n ↦ (G.hashimotoMatrix ℚ ^ (n + 1)).trace := by
  ext n
  rw [PowerSeries.coeff_derivative, traceLogSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.cast_add, Nat.cast_one]
  exact div_mul_cancel₀ _ (by positivity : (n : ℚ) + 1 ≠ 0)

private lemma det_one_sub_X_smul_mul_exp_traceLogSeries :
    (1 - (PowerSeries.X : PowerSeries ℚ) • (G.hashimotoMatrix ℚ).map PowerSeries.C).det *
      expSeries (traceLogSeries G) = 1 := by
  let P : PowerSeries ℚ :=
    (1 - (PowerSeries.X : PowerSeries ℚ) • (G.hashimotoMatrix ℚ).map PowerSeries.C).det
  let E : PowerSeries ℚ := expSeries (traceLogSeries G)
  have hderiv : PowerSeries.derivative (P * E) = 0 := by
    rw [Derivation.leibniz, derivative_det_one_sub_X_smul_powerSeries,
      derivative_expSeries (constantCoeff_traceLogSeries G), derivative_traceLogSeries]
    simp only [smul_eq_mul, P, E]; ring
  have hconst : PowerSeries.constantCoeff (P * E) = 1 := by
    rw [map_mul, constantCoeff_expSeries (constantCoeff_traceLogSeries G), mul_one]
    exact constantCoeff_det_one_sub_X_smul _
  exact PowerSeries.derivative.ext (hderiv.trans PowerSeries.derivative_one.symm)
    (by rw [hconst, map_one])

private noncomputable def cycleCycleLogSeries (d : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun m ↦
    if m = 0 then 0 else if d ∣ m then (1 : ℚ) / ((m / d : ℕ) : ℚ) else 0

private lemma constantCoeff_cycleCycleLogSeries (d : ℕ) :
    PowerSeries.constantCoeff (cycleCycleLogSeries d) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, cycleCycleLogSeries, PowerSeries.coeff_mk]
  simp

private lemma one_sub_X_pow_mul_exp_cycleCycleLogSeries {d : ℕ} (hd : 1 ≤ d) (c : ℕ) :
    (1 - (PowerSeries.X : PowerSeries ℚ) ^ d) ^ c *
      expSeries ((c : ℚ) • cycleCycleLogSeries d) = 1 := by
  have hd0 : d ≠ 0 := Nat.ne_of_gt hd
  have hderiv_S : PowerSeries.derivative (cycleCycleLogSeries d) =
      PowerSeries.mk fun m ↦ if d ∣ (m + 1) then (d : ℚ) else 0 := by
    ext m; rw [PowerSeries.coeff_derivative, cycleCycleLogSeries, PowerSeries.coeff_mk,
      PowerSeries.coeff_mk]; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    by_cases hdvd : d ∣ (m + 1)
    · simp only [hdvd, ↓reduceIte]
      have hdiv_pos : 0 < (m + 1) / d := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos m) hdvd) hd
      have hdiv_ne : (((m + 1) / d : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hdiv_pos)
      have hmul : (((m + 1) / d : ℕ) : ℚ) * (d : ℚ) = ((m + 1 : ℕ) : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      rw [one_div, inv_mul_eq_iff_eq_mul₀ hdiv_ne]; push_cast at hmul; exact hmul.symm
    · simp [hdvd]
  have hrel_S : (1 - PowerSeries.X ^ d) * PowerSeries.derivative (cycleCycleLogSeries d) =
      (d : ℚ) • PowerSeries.X ^ (d - 1) := by
    rw [hderiv_S]; ext m
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk,
      PowerSeries.coeff_smul, PowerSeries.coeff_X_pow, smul_eq_mul, mul_ite, mul_one, mul_zero]
    by_cases hlt : m < d
    · simp only [Nat.not_le_of_gt hlt, ↓reduceIte, sub_zero]
      by_cases hm : m = d - 1
      · subst hm; simp [Nat.sub_add_cancel hd]
      · simp [hm, Nat.not_dvd_of_pos_of_lt (Nat.succ_pos m) (by omega : m + 1 < d)]
    · have hle : d ≤ m := Nat.le_of_not_lt hlt
      have hm_ne : m ≠ d - 1 := by omega
      simp only [hle, hm_ne, ↓reduceIte]
      have hiff : d ∣ (m + 1) ↔ d ∣ (m - d + 1) := by
        have hsub_add : m - d + 1 + d = m + 1 := by omega
        nth_rw 1 [← hsub_add]
        exact ⟨fun h ↦ (Nat.dvd_add_self_right).mp h, fun h ↦ dvd_add h (dvd_refl d)⟩
      by_cases hdvd : d ∣ (m + 1)
      · simp [hdvd, hiff.mp hdvd]
      · simp [hdvd, mt hiff.mpr hdvd]
  have hderiv_pow : PowerSeries.derivative ((1 - (PowerSeries.X : PowerSeries ℚ) ^ d) ^ c) =
      -(c : PowerSeries ℚ) * ((1 - PowerSeries.X ^ d) ^ (c - 1) *
        ((d : PowerSeries ℚ) * PowerSeries.X ^ (d - 1))) := by
    rw [PowerSeries.derivative_pow, map_sub, PowerSeries.derivative_one, zero_sub,
      PowerSeries.derivative_pow, PowerSeries.derivative_X, mul_one]
    ring
  have hc0 : PowerSeries.constantCoeff ((c : ℚ) • cycleCycleLogSeries d) = 0 := by
    simp [constantCoeff_cycleCycleLogSeries]
  have hderiv_prod : PowerSeries.derivative
      ((1 - PowerSeries.X ^ d) ^ c * expSeries ((c : ℚ) • cycleCycleLogSeries d)) = 0 := by
    rw [Derivation.leibniz, hderiv_pow, derivative_expSeries hc0, Derivation.map_smul]
    rcases c with _ | c
    · simp
    · generalize expSeries (((c + 1 : ℕ) : ℚ) • cycleCycleLogSeries d) = E
      simp only [Nat.add_sub_cancel, smul_eq_mul, Nat.cast_add, Nat.cast_one]
      have hrel' : (1 - (PowerSeries.X : PowerSeries ℚ) ^ d) *
            PowerSeries.derivative (cycleCycleLogSeries d) =
          (d : PowerSeries ℚ) * PowerSeries.X ^ (d - 1) := by
        simpa [Algebra.smul_def] using hrel_S
      have hsmul_cast : (((c : ℚ) + 1) • PowerSeries.derivative (cycleCycleLogSeries d)) =
          ((c : PowerSeries ℚ) + 1) * PowerSeries.derivative (cycleCycleLogSeries d) := by
        rw [add_smul, one_smul, Algebra.smul_def, map_natCast]; ring
      rw [hsmul_cast]
      calc
        (1 - (PowerSeries.X : PowerSeries ℚ) ^ d) ^ (c + 1) *
              (E * (((c : PowerSeries ℚ) + 1) * PowerSeries.derivative (cycleCycleLogSeries d))) +
            E * (-((c : PowerSeries ℚ) + 1) * ((1 - PowerSeries.X ^ d) ^ c *
              ((d : PowerSeries ℚ) * PowerSeries.X ^ (d - 1))))
            = ((c : PowerSeries ℚ) + 1) * (1 - PowerSeries.X ^ d) ^ c * E *
                ((1 - PowerSeries.X ^ d) * PowerSeries.derivative (cycleCycleLogSeries d) -
                  (d : PowerSeries ℚ) * PowerSeries.X ^ (d - 1)) := by
              rw [pow_succ']; ring
        _ = 0 := by rw [hrel', sub_self, mul_zero]
  have hconst : PowerSeries.constantCoeff
      ((1 - PowerSeries.X ^ d) ^ c * expSeries ((c : ℚ) • cycleCycleLogSeries d)) = 1 := by
    rw [map_mul, map_pow, map_sub, map_one, constantCoeff_expSeries hc0, mul_one]
    have hX0 : PowerSeries.constantCoeff ((PowerSeries.X : PowerSeries ℚ) ^ d) = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_X_pow]; simp [hd0.symm]
    simp [hX0]
  exact PowerSeries.derivative.ext
    (hderiv_prod.trans PowerSeries.derivative_one.symm) (by rw [hconst, map_one])

private lemma iharaZetaSeries_eq_expSeries_traceLogSeries :
    G.iharaZetaSeries ℚ = expSeries (traceLogSeries G) := by
  ext n
  let P_prod : PowerSeries ℚ :=
    ∏ d ∈ Finset.Icc 1 n, (1 - PowerSeries.X ^ d) ^ G.primeReducedCycleCount d
  let E_prod : PowerSeries ℚ :=
    ∏ d ∈ Finset.Icc 1 n, expSeries ((G.primeReducedCycleCount d : ℚ) • cycleCycleLogSeries d)
  let Q_prod : PowerSeries ℚ :=
    ∏ d ∈ Finset.Icc 1 n,
      (PowerSeries.mk fun m ↦ if d ∣ m then (1 : ℚ) else 0) ^ G.primeReducedCycleCount d
  have hPE : P_prod * E_prod = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun d hd ↦
      one_sub_X_pow_mul_exp_cycleCycleLogSeries (Finset.mem_Icc.mp hd).1 _
  have hPQ : P_prod * Q_prod = 1 := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun d hd ↦ by
      rw [← mul_pow, coeff_one_sub_X_pow_mul_indicator (Finset.mem_Icc.mp hd).1, one_pow]
  have hQE : Q_prod = E_prod := by
    calc Q_prod = (P_prod * E_prod) * Q_prod := by rw [hPE, one_mul]
      _ = (P_prod * Q_prod) * E_prod := by ring
      _ = E_prod := by rw [hPQ, one_mul]
  have hQ_coeff : PowerSeries.coeff n Q_prod = (G.iharaZetaCoeff n : ℚ) := by
    simp only [Q_prod, iharaZetaCoeff]
    change PowerSeries.coeff n _ = (Nat.castRingHom ℚ) (PowerSeries.coeff n _)
    rw [← PowerSeries.coeff_map]; congr 1; rw [map_prod]
    refine Finset.prod_congr rfl fun d _ ↦ ?_
    rw [map_pow]; congr 1; ext m; simp [apply_ite (Nat.castRingHom ℚ)]
  have hsum0 : PowerSeries.constantCoeff
      (∑ d ∈ Finset.Icc 1 n, (G.primeReducedCycleCount d : ℚ) • cycleCycleLogSeries d) = 0 := by
    rw [map_sum]; exact Finset.sum_eq_zero fun d _ ↦ by simp [constantCoeff_cycleCycleLogSeries]
  rw [coeff_iharaZetaSeries, ← hQ_coeff, hQE]; dsimp only [E_prod]
  rw [← expSeries_sum _ _ fun d _ ↦ by simp [constantCoeff_cycleCycleLogSeries]]
  refine coeff_expSeries_congr_of_le _ _ hsum0 (constantCoeff_traceLogSeries G) n fun m hm ↦ ?_
  simp only [map_sum, PowerSeries.coeff_smul, cycleCycleLogSeries, traceLogSeries,
    PowerSeries.coeff_mk, smul_eq_mul]
  by_cases hm0 : m = 0
  · simp [hm0]
  · simp only [hm0, ↓reduceIte, mul_ite, mul_zero]
    have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0; have : NeZero m := ⟨hm0⟩
    rw [G.trace_hashimotoMatrix_pow_eq_sum_divisors ℚ m, Finset.sum_div, ← Finset.sum_filter]
    have hfilt : (Finset.Icc 1 n).filter (fun d ↦ d ∣ m) = m.divisors := by
      ext d; simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      exact ⟨fun ⟨_, hdvd⟩ ↦ ⟨hdvd, hm0⟩, fun ⟨hdvd, _⟩ ↦
        ⟨⟨Nat.pos_of_dvd_of_pos hdvd hm_pos, le_trans (Nat.le_of_dvd hm_pos hdvd) hm⟩, hdvd⟩⟩
    rw [hfilt]; refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hmul : (d : ℚ) * ((m / d : ℕ) : ℚ) = (m : ℚ) := by
      exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    rw [← hmul, mul_one_div, div_mul_eq_div_div,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)))]

private lemma map_det_one_sub_X_smul {ι R S : Type*} [CommRing R] [CommRing S] [Fintype ι]
    [DecidableEq ι] (T : Matrix ι ι R) (φ : R →+* S) :
    PowerSeries.map φ (1 - (PowerSeries.X : PowerSeries R) • T.map PowerSeries.C).det =
      (1 - (PowerSeries.X : PowerSeries S) • (T.map φ).map PowerSeries.C).det := by
  rw [RingHom.map_det]; congr 1; ext i j; by_cases hij : i = j <;> simp [hij]

/-- **Ihara–Selberg determinant inverse identity** over any commutative ring `R`:
`ζ_G(X) * det(I - X T) = 1` in `R⟦X⟧`. -/
theorem iharaZetaSeries_mul_det_one_sub_X_smul (R : Type*) [CommRing R] :
    G.iharaZetaSeries R *
        (1 - (PowerSeries.X : PowerSeries R) • (G.hashimotoMatrix R).map PowerSeries.C).det =
      1 := by
  have hQ : G.iharaZetaSeries ℚ *
      (1 - (PowerSeries.X : PowerSeries ℚ) • (G.hashimotoMatrix ℚ).map PowerSeries.C).det = 1 := by
    rw [G.iharaZetaSeries_eq_expSeries_traceLogSeries, mul_comm]
    exact det_one_sub_X_smul_mul_exp_traceLogSeries G
  have hZ : G.iharaZetaSeries ℤ *
      (1 - (PowerSeries.X : PowerSeries ℤ) • (G.hashimotoMatrix ℤ).map PowerSeries.C).det = 1 := by
    ext n; have hcoeff := congrArg (PowerSeries.coeff n) hQ
    rw [← G.map_iharaZetaSeries (Int.castRingHom ℚ),
      ← RingHom.map_hashimotoMatrix G (Int.castRingHom ℚ), ← map_det_one_sub_X_smul, ← map_mul,
      PowerSeries.coeff_map, PowerSeries.coeff_one] at hcoeff
    exact Int.cast_injective (α := ℚ) (by simpa [PowerSeries.coeff_one] using hcoeff)
  have hR := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
  rw [map_mul, G.map_iharaZetaSeries (Int.castRingHom R), map_det_one_sub_X_smul,
    RingHom.map_hashimotoMatrix G (Int.castRingHom R), map_one] at hR; exact hR

/-- **Exponential trace formula for the Ihara–Selberg zeta series** over any `ℚ`-algebra `R`:
`ζ_G(X) = (PowerSeries.exp R).subst (∑_{n ≥ 1} (Tr(T^n) / n) X^n)`. -/
theorem iharaZetaSeries_eq_exp_trace (R : Type*) [CommRing R] [Algebra ℚ R] :
    G.iharaZetaSeries R =
      (PowerSeries.exp R).subst
        (PowerSeries.mk fun n ↦
          if n = 0 then 0
          else ((G.hashimotoMatrix R ^ n).trace) * algebraMap ℚ R (1 / (n : ℚ))) := by
  let g : PowerSeries R := PowerSeries.mk fun n ↦
    if n = 0 then 0 else ((G.hashimotoMatrix R ^ n).trace) * algebraMap ℚ R (1 / (n : ℚ))
  have hg0 : PowerSeries.constantCoeff g = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp [g]
  have hP : (1 - (PowerSeries.X : PowerSeries R) • (G.hashimotoMatrix R).map PowerSeries.C).det *
      (PowerSeries.exp R).subst g = 1 := by
    refine eq_of_derivative_eq_of_algebra_rat ?_ ?_
    · rw [Derivation.leibniz, derivative_det_one_sub_X_smul_powerSeries,
        PowerSeries.derivative_subst (PowerSeries.HasSubst.of_constantCoeff_zero' hg0),
        PowerSeries.derivative_exp, PowerSeries.derivative_one]
      have hdg : PowerSeries.derivative g =
          PowerSeries.mk fun n ↦ (G.hashimotoMatrix R ^ (n + 1)).trace := by
        ext n; rw [PowerSeries.coeff_derivative]; dsimp only [g]; rw [PowerSeries.coeff_mk,
          PowerSeries.coeff_mk]; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false,
          ↓reduceIte, Nat.cast_add, Nat.cast_one]
        have hcast : ((n : ℚ) + 1) * (1 / ((n : ℚ) + 1)) = 1 :=
          mul_one_div_cancel (by positivity : (n : ℚ) + 1 ≠ 0)
        have hnat : ((n : R) + 1) = algebraMap ℚ R ((n : ℚ) + 1) := by simp
        calc (G.hashimotoMatrix R ^ (n + 1)).trace * algebraMap ℚ R (1 / ((n : ℚ) + 1)) *
              ((n : R) + 1) = (G.hashimotoMatrix R ^ (n + 1)).trace *
                algebraMap ℚ R (((n : ℚ) + 1) * (1 / ((n : ℚ) + 1))) := by rw [hnat, map_mul]; ring
          _ = (G.hashimotoMatrix R ^ (n + 1)).trace := by rw [hcast, map_one, mul_one]
      rw [hdg]; simp only [smul_eq_mul]; ring
    · rw [map_mul, map_one, ← one_mul (1 : R)]; congr 1
      · exact constantCoeff_det_one_sub_X_smul _
      · rw [PowerSeries.constantCoeff_eq,
          PowerSeries.constantCoeff_subst_of_constantCoeff_zero hg0, PowerSeries.constantCoeff_exp,
          map_one]
  calc G.iharaZetaSeries R = G.iharaZetaSeries R *
          ((1 - (PowerSeries.X : PowerSeries R) • (G.hashimotoMatrix R).map PowerSeries.C).det *
            (PowerSeries.exp R).subst g) := by rw [hP, mul_one]
    _ = (G.iharaZetaSeries R *
          (1 - (PowerSeries.X : PowerSeries R) • (G.hashimotoMatrix R).map PowerSeries.C).det) *
          (PowerSeries.exp R).subst g := by ring
    _ = (PowerSeries.exp R).subst g := by
          rw [G.iharaZetaSeries_mul_det_one_sub_X_smul R, one_mul]

/-- **Logarithmic derivative identity** for the Ihara–Selberg zeta series over any commutative
ring `R`:
`ζ_G'(X) * det(I - X T) = ∑_{n ≥ 0} Tr(T^{n+1}) X^n`. -/
theorem derivative_iharaZetaSeries_mul_det (R : Type*) [CommRing R] :
    PowerSeries.derivative (G.iharaZetaSeries R) *
        (1 - (PowerSeries.X : PowerSeries R) • (G.hashimotoMatrix R).map PowerSeries.C).det =
      PowerSeries.mk fun n ↦ (G.hashimotoMatrix R ^ (n + 1)).trace := by
  let Z := G.iharaZetaSeries R
  let P := (1 - (PowerSeries.X : PowerSeries R) • (G.hashimotoMatrix R).map PowerSeries.C).det
  have hZP : Z * P = 1 := G.iharaZetaSeries_mul_det_one_sub_X_smul R
  have hd := congrArg PowerSeries.derivative hZP
  rw [Derivation.leibniz, PowerSeries.derivative_one,
    derivative_det_one_sub_X_smul_powerSeries] at hd
  calc PowerSeries.derivative Z * P = PowerSeries.derivative Z * P +
          Z * (-P * PowerSeries.mk fun n ↦ (G.hashimotoMatrix R ^ (n + 1)).trace) +
          Z * P * PowerSeries.mk fun n ↦ (G.hashimotoMatrix R ^ (n + 1)).trace := by ring
    _ = 0 + Z * P * PowerSeries.mk fun n ↦ (G.hashimotoMatrix R ^ (n + 1)).trace := by
          rw [← hd]; simp only [smul_eq_mul, Z, P]; ring
    _ = PowerSeries.mk fun n ↦ (G.hashimotoMatrix R ^ (n + 1)).trace := by
          rw [zero_add, hZP, one_mul]

section ComplexConvergence

omit [DecidableEq V] in
private lemma one_le_card_dart_of_primeReducedCycleClass
    (c : G.PrimeReducedCycleClass) : 1 ≤ Fintype.card G.Dart := by
  induction c using Quotient.ind with
  | _ p =>
    have : NeZero p.1.val := ⟨Nat.ne_of_gt p.1.property⟩
    exact Fintype.card_pos_iff.mpr ⟨p.2.val.dart 0⟩

omit [DecidableEq V] in
private lemma norm_pow_length_lt_one {u : ℂ}
    (hu : ‖u‖ * (Fintype.card G.Dart : ℝ) < 1) (c : G.PrimeReducedCycleClass) :
    ‖u ^ c.length‖ < 1 := by
  have hd_real : (1 : ℝ) ≤ (Fintype.card G.Dart : ℝ) :=
    Nat.one_le_cast.mpr (one_le_card_dart_of_primeReducedCycleClass G c)
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg u) (by nlinarith [norm_nonneg u])
    (Nat.ne_of_gt c.length_pos)

private lemma hashimotoMatrix_pow_nonneg (n : ℕ) (e f : G.Dart) :
    0 ≤ (G.hashimotoMatrix ℝ ^ n) e f := by
  induction n generalizing e f with
  | zero => by_cases hef : e = f <;> simp [hef]
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_nonneg fun g _ ↦ mul_nonneg (ih e g) ?_
    simp only [hashimotoMatrix_apply]; split_ifs <;> norm_num

private lemma trace_hashimotoMatrix_pow_nonneg (n : ℕ) :
    0 ≤ (G.hashimotoMatrix ℝ ^ n).trace :=
  Finset.sum_nonneg fun _ _ ↦ hashimotoMatrix_pow_nonneg G n _ _

private lemma trace_hashimotoMatrix_pow_complex_eq_real (n : ℕ) :
    (G.hashimotoMatrix ℂ ^ n).trace = ((G.hashimotoMatrix ℝ ^ n).trace : ℂ) := by
  have hpow : (G.hashimotoMatrix ℂ ^ n) = (G.hashimotoMatrix ℝ ^ n).map (algebraMap ℝ ℂ) := by
    rw [← RingHom.map_hashimotoMatrix G (algebraMap ℝ ℂ)]
    exact (RingHom.map_pow (RingHom.mapMatrix (algebraMap ℝ ℂ)) (G.hashimotoMatrix ℝ) n).symm
  simp [hpow, Matrix.trace]

private lemma hashimotoMatrix_pow_succ_le_card_pow (m : ℕ) (e f : G.Dart) :
    (G.hashimotoMatrix ℝ ^ (m + 1)) e f ≤ (Fintype.card G.Dart : ℝ) ^ m := by
  induction m generalizing e f with
  | zero => simp only [zero_add, pow_one, pow_zero, hashimotoMatrix_apply]; split_ifs <;> norm_num
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    calc ∑ g : G.Dart, (G.hashimotoMatrix ℝ ^ (m + 1)) e g * G.hashimotoMatrix ℝ g f ≤
          ∑ _g : G.Dart, (Fintype.card G.Dart : ℝ) ^ m * 1 :=
          Finset.sum_le_sum fun g _ ↦ mul_le_mul (ih e g)
            (by simp only [hashimotoMatrix_apply]; split_ifs <;> norm_num)
            (by simp only [hashimotoMatrix_apply]; split_ifs <;> norm_num)
            (pow_nonneg (Nat.cast_nonneg _) m)
      _ = (Fintype.card G.Dart : ℝ) ^ (m + 1) := by simp [pow_succ']

private lemma trace_hashimotoMatrix_pow_le_card_pow {n : ℕ} (hn : 1 ≤ n) :
    (G.hashimotoMatrix ℝ ^ n).trace ≤ (Fintype.card G.Dart : ℝ) ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  simp only [Matrix.trace, Matrix.diag_apply]
  calc ∑ e : G.Dart, (G.hashimotoMatrix ℝ ^ (m + 1)) e e ≤
        ∑ _e : G.Dart, (Fintype.card G.Dart : ℝ) ^ m :=
        Finset.sum_le_sum fun e _ ↦ hashimotoMatrix_pow_succ_le_card_pow G m e e
    _ = (Fintype.card G.Dart : ℝ) ^ (m + 1) := by simp [pow_succ']

private lemma summable_norm_trace_div_mul_pow {u : ℂ}
    (hu : ‖u‖ * (Fintype.card G.Dart : ℝ) < 1) :
    Summable (fun n : ℕ ↦
      ‖if n = 0 then (0 : ℂ) else ((G.hashimotoMatrix ℂ ^ n).trace) / (n : ℂ) * u ^ n‖) := by
  refine (summable_geometric_of_lt_one (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
    (by linarith)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · simp only [Nat.ne_of_gt hn, ↓reduceIte, norm_mul, norm_div, Complex.norm_natCast, norm_pow,
      trace_hashimotoMatrix_pow_complex_eq_real, Complex.norm_real,
      Real.norm_of_nonneg (trace_hashimotoMatrix_pow_nonneg G n)]
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right
      ((div_le_div₀ (pow_nonneg (Nat.cast_nonneg _) n)
        (trace_hashimotoMatrix_pow_le_card_pow G hn) zero_lt_one
        (Nat.one_le_cast.mpr hn)).trans_eq (div_one _)) (pow_nonneg (norm_nonneg _) n)

omit [DecidableEq V] in
private lemma primeReducedCycleCount_le_card_dart_pow {n : ℕ} (hn : 1 ≤ n) :
    (G.primeReducedCycleCount n : ℝ) ≤ (Fintype.card G.Dart : ℝ) ^ n := by
  classical
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hsum : (n : ℝ) * (G.primeReducedCycleCount n : ℝ) ≤ (G.hashimotoMatrix ℝ ^ n).trace := by
    rw [G.trace_hashimotoMatrix_pow_eq_sum_divisors ℝ n]
    exact Finset.single_le_sum (fun d _ ↦ mul_nonneg (Nat.cast_nonneg d) (Nat.cast_nonneg _))
      (Nat.mem_divisors.mpr ⟨dvd_refl n, Nat.ne_of_gt hn⟩)
  have htr_le := trace_hashimotoMatrix_pow_le_card_pow G hn
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  nlinarith [show (0 : ℝ) ≤ (G.primeReducedCycleCount n : ℝ) from Nat.cast_nonneg _]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma finite_primeReducedCycleClass_length (hfin : Finite V) (n : ℕ) :
    Finite { c : G.PrimeReducedCycleClass // c.length = n } := by
  have _ : Finite V := hfin
  have _ : Finite G.Dart :=
    Finite.of_injective (fun d : G.Dart ↦ (d.fst, d.snd)) fun _ _ h ↦ Dart.ext _ _ h
  refine Finite.of_injective
    (fun c : { c : G.PrimeReducedCycleClass // c.length = n } ↦ fun i : Fin n ↦
      have hlen : (Quotient.out c.val).1.val = n :=
        (congrArg PrimeReducedCycleClass.length (Quotient.out_eq c.val)).trans c.property
      @ClosedReducedDartWalk.dart _ _ _ ⟨Nat.ne_of_gt (Quotient.out c.val).1.property⟩
        (Quotient.out c.val).2.val ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hlen.symm⟩) ?_
  intro a b h; apply Subtype.ext; rw [← Quotient.out_eq a.val, ← Quotient.out_eq b.val]
  have hlena : (Quotient.out a.val).1.val = n :=
    (congrArg PrimeReducedCycleClass.length (Quotient.out_eq a.val)).trans a.property
  have hlenb : (Quotient.out b.val).1.val = n :=
    (congrArg PrimeReducedCycleClass.length (Quotient.out_eq b.val)).trans b.property
  apply Quotient.sound
  refine ⟨Subtype.ext (hlena.trans hlenb.symm), ⟨0, (Quotient.out a.val).1.property⟩, fun i ↦ ?_⟩
  have hi := congrFun h ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hlena⟩
  have h0 : i + ⟨0, (Quotient.out a.val).1.property⟩ = i :=
    Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt i.isLt])
  have hcast : (⟨i.val, Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_eq i.isLt hlena) hlenb.symm⟩ :
      Fin (Quotient.out b.val).1.val) = Fin.cast (hlena.trans hlenb.symm) i := rfl
  simpa [h0, hcast] using hi

omit [DecidableEq V] in
/-- Absolute summability of `u ^ c.length` over all prime reduced cycle classes `c` whenever
`‖u‖ * Fintype.card G.Dart < 1`. -/
theorem summable_norm_primeReducedCycleClass {u : ℂ}
    (hu : ‖u‖ * (Fintype.card G.Dart : ℝ) < 1) :
    Summable (fun c : G.PrimeReducedCycleClass ↦ ‖u ^ c.length‖) := by
  classical
  have hfin_k : ∀ k : ℕ, Finite { c : G.PrimeReducedCycleClass // c.length = k } :=
    fun k ↦ finite_primeReducedCycleClass_length G (Finite.of_fintype V) k
  have hft_k : ∀ k : ℕ, Fintype { c : G.PrimeReducedCycleClass // c.length = k } :=
    fun k ↦ @Fintype.ofFinite _ (hfin_k k)
  let equiv :
      G.PrimeReducedCycleClass ≃ Σ n : ℕ, { c : G.PrimeReducedCycleClass // c.length = n } :=
    { toFun := fun c ↦ ⟨c.length, ⟨c, rfl⟩⟩, invFun := fun p ↦ p.2.val
      left_inv := fun _ ↦ rfl, right_inv := fun ⟨n, ⟨c, hc⟩⟩ ↦ by subst hc; rfl }
  refine (equiv.summable_iff (f := fun p : Σ n : ℕ,
      { c : G.PrimeReducedCycleClass // c.length = n } ↦ ‖u ^ p.2.val.length‖)).mpr ?_
  refine (summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).mpr ⟨fun k ↦ ?_, ?_⟩
  · exact (@hasSum_fintype _ _ _ _ (hft_k k)
      (fun c : { c : G.PrimeReducedCycleClass // c.length = k } ↦ ‖u ^ c.val.length‖)).summable
  refine (summable_geometric_of_lt_one (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
    (by linarith)).of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
  have _ : Fintype { c : G.PrimeReducedCycleClass // c.length = n } := hft_k n
  rw [tsum_fintype]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hemp : IsEmpty { c : G.PrimeReducedCycleClass // c.length = 0 } :=
      ⟨fun ⟨c, hc⟩ ↦ Nat.ne_of_gt c.length_pos hc⟩
    simp
  · calc
      ∑ c : { c : G.PrimeReducedCycleClass // c.length = n }, ‖u ^ c.val.length‖
          = (G.primeReducedCycleCount n : ℝ) * ‖u‖ ^ n := by
            simp_rw [fun c : { c : G.PrimeReducedCycleClass // c.length = n } ↦
              show ‖u ^ c.val.length‖ = ‖u‖ ^ n by rw [c.property, norm_pow]]
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
              ← primeReducedCycleCount_def]
      _ ≤ ((Fintype.card G.Dart : ℝ) * ‖u‖) ^ n := by
            rw [mul_pow]; exact mul_le_mul_of_nonneg_right
              (primeReducedCycleCount_le_card_dart_pow G hn) (pow_nonneg (norm_nonneg _) n)

private lemma norm_natCast_add_one (k : ℕ) : ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := by
  have : ((k : ℂ) + 1) = ((k + 1 : ℕ) : ℂ) := by simp
  rw [this, Complex.norm_natCast]; simp

private lemma tsum_log_primeReducedCycleClass_eq {u : ℂ}
    (hu : ‖u‖ * (Fintype.card G.Dart : ℝ) < 1) :
    (∑' c : G.PrimeReducedCycleClass, Complex.log (1 - u ^ c.length)) =
      -(∑' n : ℕ, if n = 0 then 0 else ((G.hashimotoMatrix ℂ ^ n).trace) / (n : ℂ) * u ^ n) := by
  classical
  have : ∀ k : ℕ, Fintype { c : G.PrimeReducedCycleClass // c.length = k } :=
    fun k ↦ @Fintype.ofFinite _ (finite_primeReducedCycleClass_length G (Finite.of_fintype V) k)
  let term : ℕ → ℂ := fun n ↦
    if n = 0 then 0 else ((G.hashimotoMatrix ℂ ^ n).trace) / (n : ℂ) * u ^ n
  have h1 : -(∑' c : G.PrimeReducedCycleClass, Complex.log (1 - u ^ c.length)) =
      ∑' c : G.PrimeReducedCycleClass, ∑' k : ℕ, (u ^ c.length) ^ (k + 1) / ((k : ℂ) + 1) := by
    rw [← tsum_neg]
    exact tsum_congr fun c ↦
      (Complex.hasSum_taylorSeries_neg_log' (norm_pow_length_lt_one G hu c)).tsum_eq.symm
  let f2 : G.PrimeReducedCycleClass × ℕ → ℂ := fun p ↦
    (u ^ p.1.length) ^ (p.2 + 1) / ((p.2 : ℂ) + 1)
  have hf2_norm : Summable (fun p : G.PrimeReducedCycleClass × ℕ ↦ ‖f2 p‖) := by
    refine (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mpr ⟨fun c ↦ ?_, ?_⟩
    · refine ((summable_geometric_of_lt_one (norm_nonneg _)
        (norm_pow_length_lt_one G hu c)).comp_injective
        (add_left_injective 1)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
      simp only [f2, norm_div, norm_pow, norm_natCast_add_one]
      exact div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    · by_cases hemp : IsEmpty G.PrimeReducedCycleClass
      · exact summable_empty
      · obtain ⟨c₀⟩ := not_isEmpty_iff.mp hemp
        have hd_real : (1 : ℝ) ≤ (Fintype.card G.Dart : ℝ) :=
          Nat.one_le_cast.mpr (one_le_card_dart_of_primeReducedCycleClass G c₀)
        have hu1 : ‖u‖ < 1 := by nlinarith [norm_nonneg u]
        refine ((G.summable_norm_primeReducedCycleClass hu).mul_left (1 - ‖u‖)⁻¹).of_nonneg_of_le
          (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun c ↦ ?_
        have hgeom_c : Summable (fun k : ℕ ↦ ‖u ^ c.length‖ * ‖u‖ ^ k) :=
          (summable_geometric_of_lt_one (norm_nonneg u) hu1).mul_left _
        have hterm_le : ∀ k : ℕ, ‖f2 (c, k)‖ ≤ ‖u ^ c.length‖ * ‖u‖ ^ k := fun k ↦ by
          simp only [f2, norm_div, norm_pow, norm_natCast_add_one]
          refine (div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k])).trans ?_
          rw [pow_succ']
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
            (pow_le_of_le_one (norm_nonneg u) (le_of_lt hu1) (Nat.ne_of_gt c.length_pos)) k)
            (by positivity)
        calc
          ∑' k : ℕ, ‖f2 (c, k)‖ ≤ ∑' k : ℕ, ‖u ^ c.length‖ * ‖u‖ ^ k :=
            (hgeom_c.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le).tsum_le_tsum
              hterm_le hgeom_c
          _ = (1 - ‖u‖)⁻¹ * ‖u ^ c.length‖ := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg u) hu1, mul_comm]
  have hfiber : ∀ n : ℕ,
      HasSum (fun p : { p : G.PrimeReducedCycleClass × ℕ // p.1.length * (p.2 + 1) = n } ↦
        f2 p.val) (term n) := by
    intro n; rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hemp : IsEmpty { p : G.PrimeReducedCycleClass × ℕ // p.1.length * (p.2 + 1) = 0 } :=
        ⟨fun ⟨⟨c, k⟩, hk⟩ ↦ Nat.ne_of_gt (Nat.mul_pos c.length_pos (Nat.succ_pos k)) hk⟩
      simp [term, hasSum_empty]
    · have hn0 : n ≠ 0 := Nat.ne_of_gt hn; have : NeZero n := ⟨hn0⟩
      let equiv_fib :
          { p : G.PrimeReducedCycleClass × ℕ // p.1.length * (p.2 + 1) = n } ≃
            Σ d : { d : ℕ // d ∈ n.divisors },
              { c : G.PrimeReducedCycleClass // c.length = d.val } :=
        { toFun := fun ⟨⟨c, k⟩, hk⟩ ↦
            ⟨⟨c.length, Nat.mem_divisors.mpr ⟨⟨k + 1, hk.symm⟩, hn0⟩⟩, ⟨c, rfl⟩⟩
          invFun := fun ⟨⟨d, hd⟩, ⟨c, hc⟩⟩ ↦
            ⟨⟨c, n / d - 1⟩, by
              rw [hc, Nat.sub_add_cancel (Nat.div_pos
                (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hd)) (Nat.pos_of_mem_divisors hd)),
                Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]⟩
          left_inv := fun ⟨⟨c, k⟩, hk⟩ ↦ by
            ext; · rfl
            · dsimp only
              rw [show n / c.length = k + 1 by rw [← hk, Nat.mul_div_cancel_left _ c.length_pos]]
              simp
          right_inv := fun ⟨⟨d, hd⟩, ⟨c, hc⟩⟩ ↦ by dsimp only at hc; subst hc; rfl }
      have hfin_sum := hasSum_fintype
        (fun q : Σ d : { d : ℕ // d ∈ n.divisors },
          { c : G.PrimeReducedCycleClass // c.length = d.val } ↦ f2 (equiv_fib.symm q).val)
      suffices hsum_eq :
          (∑ q : Σ d : { d : ℕ // d ∈ n.divisors },
            { c : G.PrimeReducedCycleClass // c.length = d.val }, f2 (equiv_fib.symm q).val) =
            term n by
        rw [hsum_eq] at hfin_sum; simpa [Function.comp_def] using equiv_fib.hasSum_iff.mpr hfin_sum
      simp only [term, hn0, ↓reduceIte, f2]
      rw [G.trace_hashimotoMatrix_pow_eq_sum_divisors ℂ n, Finset.sum_div, Finset.sum_mul,
        Fintype.sum_sigma, ← Finset.sum_coe_sort n.divisors]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      have hd_pos : 0 < d.val := Nat.pos_of_mem_divisors d.property
      have hdvd : d.val ∣ n := Nat.dvd_of_mem_divisors d.property
      have hq_pos : 0 < n / d.val := Nat.div_pos (Nat.le_of_dvd hn hdvd) hd_pos
      have hq_cast : ((n / d.val - 1 : ℕ) : ℂ) + 1 = ((n / d.val : ℕ) : ℂ) := by
        exact_mod_cast Nat.sub_add_cancel hq_pos
      have hconst : ∀ c : { c : G.PrimeReducedCycleClass // c.length = d.val },
          (u ^ (equiv_fib.symm ⟨d, c⟩).val.1.length) ^ ((equiv_fib.symm ⟨d, c⟩).val.2 + 1) /
            (((equiv_fib.symm ⟨d, c⟩).val.2 : ℂ) + 1) =
          u ^ n / ((n / d.val : ℕ) : ℂ) := fun c ↦ by
        simp only [equiv_fib, Equiv.coe_fn_symm_mk, c.property, Nat.sub_add_cancel hq_pos, ←
            pow_mul,
          Nat.mul_div_cancel' hdvd, hq_cast]
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Nat.card_eq_fintype_card, ← primeReducedCycleCount_def]
      have hmul : (d.val : ℂ) * ((n / d.val : ℕ) : ℂ) = (n : ℂ) := by
        exact_mod_cast Nat.mul_div_cancel' hdvd
      rw [← hmul, div_mul_eq_div_div,
        mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd_pos))]
      ring
  let equiv_all : (Σ n : ℕ, { p : G.PrimeReducedCycleClass × ℕ //
      p.1.length * (p.2 + 1) = n }) ≃ (G.PrimeReducedCycleClass × ℕ) :=
    { toFun := fun ⟨_, p⟩ ↦ p.val, invFun := fun p ↦ ⟨p.1.length * (p.2 + 1), ⟨p, rfl⟩⟩
      left_inv := fun ⟨_, ⟨_, rfl⟩⟩ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hterm_hasSum := HasSum.sigma
    ((equiv_all.hasSum_iff).mpr (Summable.of_norm hf2_norm).hasSum) hfiber
  exact neg_eq_iff_eq_neg.mp
    (by rw [h1, ← (Summable.of_norm hf2_norm).tsum_prod, hterm_hasSum.tsum_eq])

private noncomputable def traceLogSeriesReal : PowerSeries ℝ :=
  PowerSeries.mk fun n ↦ if n = 0 then 0 else ((G.hashimotoMatrix ℝ ^ n).trace) / (n : ℝ)

private lemma constantCoeff_traceLogSeriesReal :
    PowerSeries.constantCoeff (traceLogSeriesReal G) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, traceLogSeriesReal, PowerSeries.coeff_mk]
  simp

private lemma iharaZetaCoeff_eq_coeff_expSeries_traceLogSeriesReal (m : ℕ) :
    (G.iharaZetaCoeff m : ℝ) = PowerSeries.coeff m (expSeries (traceLogSeriesReal G)) := by
  have h := congrArg (PowerSeries.coeff m) (G.iharaZetaSeries_eq_exp_trace ℝ)
  rw [coeff_iharaZetaSeries] at h; refine h.trans ?_; congr 2; ext n
  simp only [traceLogSeriesReal, PowerSeries.coeff_mk]
  by_cases hn0 : n = 0 <;> simp [hn0, div_eq_mul_inv]

private lemma norm_coeff_expSeries_le_of_deriv {R : Type*} [NormedCommRing R] [NormOneClass R]
    [NormMulClass R] [Algebra ℚ R] (hnorm_nat : ∀ k : ℕ, ‖(k : R) + 1‖ = (k : ℝ) + 1)
    (f : PowerSeries R) (g : PowerSeries ℝ)
    (hf0 : PowerSeries.constantCoeff f = 0) (hg0 : PowerSeries.constantCoeff g = 0)
    (hnn : ∀ i : ℕ, 0 ≤ PowerSeries.coeff i (expSeries g))
    (hd : ∀ b : ℕ, ‖PowerSeries.coeff b (PowerSeries.derivative f)‖ ≤
      PowerSeries.coeff b (PowerSeries.derivative g)) (m : ℕ) :
    ‖PowerSeries.coeff m (expSeries f)‖ ≤ PowerSeries.coeff m (expSeries g) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_expSeries, hf0, hg0]
    | succ j =>
      have h1 := congrArg (PowerSeries.coeff j) (derivative_expSeries hf0)
      have h2 := congrArg (PowerSeries.coeff j) (derivative_expSeries hg0)
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul] at h1
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul] at h2
      have hmul1 : ‖PowerSeries.coeff (j + 1) (expSeries f)‖ * ((j : ℝ) + 1) =
          ‖PowerSeries.coeff (j + 1) (expSeries f) * ((j : R) + 1)‖ := by rw [norm_mul, hnorm_nat j]
      refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < (j : ℝ) + 1)
      rw [hmul1, h1, h2]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ⟨a, b⟩ hab ↦ ?_)
      have hab_eq : a + b = j := Finset.mem_antidiagonal.mp hab
      rw [norm_mul]; exact mul_le_mul (ih a (by omega)) (hd b) (norm_nonneg _) (hnn a)

omit [DecidableEq V] in
private lemma iharaZetaCoeff_le_card_dart_pow (m : ℕ) :
    (G.iharaZetaCoeff m : ℝ) ≤ (Fintype.card G.Dart : ℝ) ^ m := by
  classical
  let D : ℝ := Fintype.card G.Dart
  let g : PowerSeries ℝ := PowerSeries.mk fun n ↦ if n = 0 then 0 else D ^ n / (n : ℝ)
  have hg0 : PowerSeries.constantCoeff g = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp [g]
  have hg_eq : expSeries g = (PowerSeries.mk fun k ↦ D ^ k : PowerSeries ℝ) := by
    have h1 : (1 - D • (PowerSeries.X : PowerSeries ℝ)) * expSeries g = 1 := by
      refine PowerSeries.derivative.ext ?_ (by simp [constantCoeff_expSeries, hg0])
      have hderiv_lhs : PowerSeries.derivative (1 - D • (PowerSeries.X : PowerSeries ℝ)) =
          -PowerSeries.C D := by
        rw [map_sub, PowerSeries.derivative_one, zero_sub, Derivation.map_smul,
          PowerSeries.derivative_X, Algebra.smul_def, PowerSeries.algebraMap_eq, mul_one]
      have hdg : PowerSeries.derivative g =
          (PowerSeries.mk fun r ↦ D ^ (r + 1) : PowerSeries ℝ) := by
        ext r; dsimp only [g]; rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mk,
          PowerSeries.coeff_mk]; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        push_cast; exact div_mul_cancel₀ _ (by positivity : ((r : ℝ) + 1) ≠ 0)
      have hgeom : (1 - PowerSeries.C D * PowerSeries.X) *
          (PowerSeries.mk fun r ↦ D ^ (r + 1) : PowerSeries ℝ) = PowerSeries.C D := by
        ext r; rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_C]
        rcases r with _ | r
        · simp [pow_one]
        · rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
            PowerSeries.coeff_mk, pow_succ']; simp
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_expSeries hg0, hderiv_lhs, hdg,
        Algebra.smul_def, PowerSeries.algebraMap_eq, PowerSeries.derivative_one]
      calc (1 - PowerSeries.C D * PowerSeries.X) *
              (expSeries g * (PowerSeries.mk fun r ↦ D ^ (r + 1) : PowerSeries ℝ)) +
            expSeries g * (-PowerSeries.C D) =
          expSeries g * ((1 - PowerSeries.C D * PowerSeries.X) *
            (PowerSeries.mk fun r ↦ D ^ (r + 1) : PowerSeries ℝ) - PowerSeries.C D) := by ring
        _ = 0 := by rw [hgeom, sub_self, mul_zero]
    have hinv : (1 - D • (PowerSeries.X : PowerSeries ℝ)) *
        (PowerSeries.mk fun k ↦ D ^ k : PowerSeries ℝ) = 1 := by
      ext k; rw [Algebra.smul_def, PowerSeries.algebraMap_eq, sub_mul, one_mul, map_sub,
        PowerSeries.coeff_mk, PowerSeries.coeff_one]
      rcases k with _ | k
      · simp
      · rw [mul_assoc, PowerSeries.coeff_C_mul (a := D), PowerSeries.coeff_succ_X_mul,
          PowerSeries.coeff_mk, pow_succ']; simp
    calc expSeries g = ((1 - D • (PowerSeries.X : PowerSeries ℝ)) *
          (PowerSeries.mk fun k ↦ D ^ k : PowerSeries ℝ)) * expSeries g := by rw [hinv, one_mul]
      _ = ((1 - D • (PowerSeries.X : PowerSeries ℝ)) * expSeries g) *
            (PowerSeries.mk fun k ↦ D ^ k : PowerSeries ℝ) := by ring
      _ = (PowerSeries.mk fun k ↦ D ^ k : PowerSeries ℝ) := by rw [h1, one_mul]
  have hle := norm_coeff_expSeries_le_of_deriv (fun k ↦ Real.norm_of_nonneg (by positivity))
    (traceLogSeriesReal G) g (constantCoeff_traceLogSeriesReal G) hg0
    (fun i ↦ by rw [hg_eq, PowerSeries.coeff_mk]; exact pow_nonneg (Nat.cast_nonneg _) i)
    (fun b ↦ by
      dsimp only [traceLogSeriesReal, g]
      simp only [PowerSeries.coeff_derivative, PowerSeries.coeff_mk,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Real.norm_eq_abs]
      push_cast; have hb1_ne : ((b : ℝ) + 1) ≠ 0 := by positivity
      rw [div_mul_cancel₀ _ hb1_ne, div_mul_cancel₀ _ hb1_ne,
        abs_of_nonneg (trace_hashimotoMatrix_pow_nonneg G (b + 1))]
      exact trace_hashimotoMatrix_pow_le_card_pow G (Nat.succ_pos b)) m
  rw [← Real.norm_of_nonneg (Nat.cast_nonneg _ : 0 ≤ (G.iharaZetaCoeff m : ℝ)),
    iharaZetaCoeff_eq_coeff_expSeries_traceLogSeriesReal]
  exact hle.trans (by rw [hg_eq, PowerSeries.coeff_mk])

omit [DecidableEq V] in
private lemma summable_norm_iharaZetaCoeff_mul_pow {u : ℂ}
    (hu : ‖u‖ * (Fintype.card G.Dart : ℝ) < 1) :
    Summable (fun m : ℕ ↦ ‖(G.iharaZetaCoeff m : ℂ) * u ^ m‖) := by
  refine (summable_geometric_of_lt_one (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
    (by linarith)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
  rw [norm_mul, Complex.norm_natCast, norm_pow, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (iharaZetaCoeff_le_card_dart_pow G m) (pow_nonneg (norm_nonneg _) m)

private lemma hasSum_antidiagonal_of_hasSum_prod {f g : ℕ → ℂ} {s t : ℂ}
    (h : HasSum (fun x : ℕ × ℕ ↦ f x.1 * g x.2) (s * t)) :
    HasSum (fun m : ℕ ↦ ∑ x ∈ Finset.antidiagonal m, f x.1 * g x.2) (s * t) := by
  let equiv_anti : (Σ m : ℕ, { x : ℕ × ℕ // x.1 + x.2 = m }) ≃ ℕ × ℕ :=
    { toFun := fun ⟨_, x⟩ ↦ x.val, invFun := fun x ↦ ⟨x.1 + x.2, ⟨x, rfl⟩⟩
      left_inv := fun ⟨_, ⟨_, rfl⟩⟩ ↦ rfl, right_inv := fun _ ↦ rfl }
  refine HasSum.sigma ((equiv_anti.hasSum_iff).mpr h) fun m ↦ ?_
  let equiv_fib : { x : ℕ × ℕ // x.1 + x.2 = m } ≃ Finset.antidiagonal m :=
    { toFun := fun x ↦ ⟨x.val, Finset.mem_antidiagonal.mpr x.property⟩
      invFun := fun x ↦ ⟨x.val, Finset.mem_antidiagonal.mp x.property⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hfin := hasSum_fintype (fun x : Finset.antidiagonal m ↦ f x.val.1 * g x.val.2)
  rw [Finset.sum_coe_sort (Finset.antidiagonal m) (fun x ↦ f x.1 * g x.2)] at hfin
  exact equiv_fib.hasSum_iff.mpr hfin

private lemma exp_tsum_trace_eq_tsum_iharaZetaCoeff {u : ℂ}
    (hu : ‖u‖ * (Fintype.card G.Dart : ℝ) < 1) :
    Complex.exp (∑' n : ℕ,
        if n = 0 then 0 else ((G.hashimotoMatrix ℂ ^ n).trace) / (n : ℂ) * u ^ n) =
      ∑' m : ℕ, (G.iharaZetaCoeff m : ℂ) * u ^ m := by
  let term : ℕ → ℂ := fun n ↦
    if n = 0 then 0 else ((G.hashimotoMatrix ℂ ^ n).trace) / (n : ℂ) * u ^ n
  have hsum_term_norm := summable_norm_trace_div_mul_pow G hu
  have hzeta_norm := summable_norm_iharaZetaCoeff_mul_pow G hu
  let S_part (N : ℕ) : PowerSeries ℂ :=
    ∑ k ∈ Finset.Icc 1 N, (((G.hashimotoMatrix ℂ ^ k).trace) / (k : ℂ)) • PowerSeries.X ^ k
  have hS0 : ∀ N : ℕ, PowerSeries.constantCoeff (S_part N) = 0 := fun N ↦ by
    rw [map_sum]; refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk0 : k ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hk).1
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_smul,
      PowerSeries.coeff_X_pow]; simp [hk0.symm]
  have hcoeff_part_bound : ∀ (N m : ℕ),
      ‖PowerSeries.coeff m (expSeries (S_part N))‖ ≤ (G.iharaZetaCoeff m : ℝ) := fun N m ↦ by
    have hle := norm_coeff_expSeries_le_of_deriv norm_natCast_add_one
      (S_part N) (traceLogSeriesReal G) (hS0 N) (constantCoeff_traceLogSeriesReal G)
      (fun i ↦ by
        rw [← iharaZetaCoeff_eq_coeff_expSeries_traceLogSeriesReal]; exact Nat.cast_nonneg _)
      (fun b ↦ by
        dsimp only [S_part, traceLogSeriesReal]
        simp only [PowerSeries.coeff_derivative, map_sum, PowerSeries.coeff_mk,
          Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, PowerSeries.coeff_smul,
          PowerSeries.coeff_X_pow, smul_eq_mul, mul_ite, mul_one, mul_zero]
        by_cases hb1 : b + 1 ∈ Finset.Icc 1 N
        · rw [Finset.sum_eq_single (b + 1)]
          · simp only [↓reduceIte, norm_mul, norm_div, Complex.norm_natCast,
              trace_hashimotoMatrix_pow_complex_eq_real, Complex.norm_real,
              Real.norm_of_nonneg (trace_hashimotoMatrix_pow_nonneg G (b + 1)),
              norm_natCast_add_one]
            push_cast; rw [div_mul_cancel₀ _ (by positivity : ((b : ℝ) + 1) ≠ 0)]
          · intro k _ hkne; simp [hkne.symm]
          · intro hnot; exact absurd hb1 hnot
        · have hzero : (∑ x ∈ Finset.Icc 1 N,
              (if b + 1 = x then (G.hashimotoMatrix ℂ ^ x).trace / (x : ℂ) else 0) *
                ((b : ℂ) + 1)) = 0 := Finset.sum_eq_zero fun x hx ↦ by
            simp [show b + 1 ≠ x from fun h ↦ hb1 (h ▸ hx)]
          rw [hzero, norm_zero]
          exact mul_nonneg (div_nonneg (trace_hashimotoMatrix_pow_nonneg G (b + 1))
            (by positivity)) (by positivity)) m
    exact hle.trans (le_of_eq (iharaZetaCoeff_eq_coeff_expSeries_traceLogSeriesReal G m).symm)
  have hpart_hasSum : ∀ N : ℕ,
      HasSum (fun m : ℕ ↦ PowerSeries.coeff m (expSeries (S_part N)) * u ^ m)
        (Complex.exp (∑ n ∈ Finset.Icc 1 N, term n)) := fun N ↦ by
    induction N with
    | zero =>
      simp only [Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.sum_empty, Complex.exp_zero,
        show S_part 0 = 0 by simp [S_part], expSeries_zero, PowerSeries.coeff_one]
      rw [show (fun m : ℕ ↦ (if m = 0 then (1 : ℂ) else 0) * u ^ m) =
          fun m ↦ if m = 0 then (1 : ℂ) else 0 from funext fun m ↦ by rcases m with _ | m <;> simp]
      exact hasSum_ite_eq 0 1
    | succ N ih =>
      have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      let a : ℂ := ((G.hashimotoMatrix ℂ ^ (N + 1)).trace) / ((N + 1 : ℕ) : ℂ)
      have ha0 : PowerSeries.constantCoeff (a • (PowerSeries.X : PowerSeries ℂ) ^ (N + 1)) = 0 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_smul,
          PowerSeries.coeff_X_pow]; simp
      have hexp_succ : expSeries (S_part (N + 1)) =
          expSeries (S_part N) * expSeries (a • PowerSeries.X ^ (N + 1)) := by
        rw [show S_part (N + 1) = S_part N + a • PowerSeries.X ^ (N + 1) by
          simp only [S_part, hIcc, Finset.sum_insert (by simp : N + 1 ∉ Finset.Icc 1 N),
            a, add_comm],
          expSeries_add (hS0 N) ha0]
      rw [show ∑ n ∈ Finset.Icc 1 (N + 1), term n =
            (∑ n ∈ Finset.Icc 1 N, term n) + a * u ^ (N + 1) by
          rw [hIcc, Finset.sum_insert (by simp : N + 1 ∉ Finset.Icc 1 N), add_comm]; simp [term, a],
        Complex.exp_add]
      have hs1_norm :
          Summable (fun m : ℕ ↦ ‖PowerSeries.coeff m (expSeries (S_part N)) * u ^ m‖) :=
        hzeta_norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ by
          rw [norm_mul, norm_mul, Complex.norm_natCast]
          exact mul_le_mul_of_nonneg_right (hcoeff_part_bound N m) (norm_nonneg _)
      have hprod_sum : Summable (fun x : ℕ × ℕ ↦
          (PowerSeries.coeff x.1 (expSeries (S_part N)) * u ^ x.1) *
            (PowerSeries.coeff x.2 (expSeries (a • PowerSeries.X ^ (N + 1))) * u ^ x.2)) := by
        refine Summable.of_norm ?_; simp_rw [norm_mul]
        simpa only [norm_mul] using
          hs1_norm.mul_of_nonneg (exp_monomial_summable_norm (N + 1) (by omega) a u)
            (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
      have hmertens := hasSum_antidiagonal_of_hasSum_prod
        (HasSum.mul ih (exp_monomial_hasSum (N + 1) (by omega) a u) hprod_sum)
      rw [hexp_succ]; refine hmertens.congr_fun fun m ↦ ?_
      rw [PowerSeries.coeff_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ⟨x₁, x₂⟩ hx ↦ ?_
      rw [← Finset.mem_antidiagonal.mp hx, pow_add]; ring
  have hcoeff_agree : ∀ (N m : ℕ), m ≤ N →
      PowerSeries.coeff m (expSeries (S_part N)) = (G.iharaZetaCoeff m : ℂ) := fun N m hm ↦ by
    let g_full : PowerSeries ℂ := PowerSeries.mk fun n ↦
      if n = 0 then 0 else ((G.hashimotoMatrix ℂ ^ n).trace) * algebraMap ℚ ℂ (1 / (n : ℚ))
    have hg0 : PowerSeries.constantCoeff g_full = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp [g_full]
    have h1 := coeff_expSeries_congr_of_le (S_part N) g_full (hS0 N) hg0 m fun k hkm ↦ by
      simp only [S_part, g_full, map_sum, PowerSeries.coeff_smul, PowerSeries.coeff_X_pow,
        smul_eq_mul, mul_ite, mul_one, mul_zero, PowerSeries.coeff_mk]
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp
      · rw [Finset.sum_eq_single k (fun r _ hrne ↦ by simp [hrne.symm])
          (fun hnot ↦ absurd (Finset.mem_Icc.mpr ⟨hkpos, le_trans hkm hm⟩) hnot)]
        simp [Nat.ne_of_gt hkpos, div_eq_mul_inv]
    have h2 := congrArg (PowerSeries.coeff m) (G.iharaZetaSeries_eq_exp_trace ℂ)
    rw [coeff_iharaZetaSeries] at h2; exact h1.trans h2.symm
  have htend1 : Filter.Tendsto (fun N : ℕ ↦ Complex.exp (∑ n ∈ Finset.Icc 1 N, term n))
      Filter.atTop (nhds (Complex.exp (∑' n : ℕ, term n))) := by
    refine Complex.continuous_exp.continuousAt.tendsto.comp ?_
    have hsum_range : ∀ N : ℕ,
        ∑ n ∈ Finset.Icc 1 N, term n = ∑ n ∈ Finset.range (N + 1), term n := fun N ↦ by
      have hrange : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hrange, Finset.sum_insert (by simp), show term 0 = 0 by simp [term], zero_add]
    simp_rw [hsum_range]
    exact (Summable.of_norm hsum_term_norm).hasSum.tendsto_sum_nat.comp
      (Filter.tendsto_add_atTop_nat 1)
  have htend2 : Filter.Tendsto
      (fun N : ℕ ↦ ∑' m : ℕ, PowerSeries.coeff m (expSeries (S_part N)) * u ^ m)
      Filter.atTop (nhds (∑' m : ℕ, (G.iharaZetaCoeff m : ℂ) * u ^ m)) :=
    tendsto_tsum_of_dominated_convergence hzeta_norm
      (fun m ↦ tendsto_atTop_of_eventually_const (i₀ := m) fun N hN ↦ by rw [hcoeff_agree N m hN])
      (Filter.Eventually.of_forall fun N m ↦ by
        rw [norm_mul, norm_mul, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_right (hcoeff_part_bound N m) (norm_nonneg _))
  rw [show (fun N : ℕ ↦ Complex.exp (∑ n ∈ Finset.Icc 1 N, term n)) =
      (fun N : ℕ ↦ ∑' m : ℕ, PowerSeries.coeff m (expSeries (S_part N)) * u ^ m) from
    funext fun N ↦ (hpart_hasSum N).tsum_eq.symm] at htend1
  exact tendsto_nhds_unique htend1 htend2

private lemma det_one_sub_smul_mul_tsum_iharaZetaCoeff_eq_one {u : ℂ}
    (hu : ‖u‖ * (Fintype.card G.Dart : ℝ) < 1) :
    (1 - u • G.hashimotoMatrix ℂ).det * (∑' m : ℕ, (G.iharaZetaCoeff m : ℂ) * u ^ m) = 1 := by
  have hzeta_norm := summable_norm_iharaZetaCoeff_mul_pow G hu
  let P_poly : ℂ[X] :=
    (1 - (Polynomial.X : ℂ[X]) • (G.hashimotoMatrix ℂ).map Polynomial.C).det
  have hP_eval : Polynomial.eval u P_poly = (1 - u • G.hashimotoMatrix ℂ).det := by
    change Polynomial.evalRingHom u P_poly = _; dsimp only [P_poly]; rw [RingHom.map_det]
    congr 1; ext i j
    by_cases hij : i = j <;> simp [hij, hashimotoMatrix_apply]; split_ifs <;> simp
  have hP_hasSum : HasSum (fun k : ℕ ↦ P_poly.coeff k * u ^ k)
      (1 - u • G.hashimotoMatrix ℂ).det := by
    rw [← hP_eval, Polynomial.eval_eq_sum_range]
    exact hasSum_sum_of_ne_finset_zero fun k hk ↦ by
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa using hk), zero_mul]
  have hprod_sum : Summable (fun x : ℕ × ℕ ↦
      (P_poly.coeff x.1 * u ^ x.1) * ((G.iharaZetaCoeff x.2 : ℂ) * u ^ x.2)) := by
    refine Summable.of_norm ?_; simp_rw [norm_mul]
    have hP_norm : Summable (fun k : ℕ ↦ ‖P_poly.coeff k * u ^ k‖) :=
      summable_of_ne_finset_zero (s := Finset.range (P_poly.natDegree + 1)) fun k hk ↦ by
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa using hk), zero_mul, norm_zero]
    simpa only [norm_mul] using
      hP_norm.mul_of_nonneg hzeta_norm (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have hmertens := hasSum_antidiagonal_of_hasSum_prod
    (HasSum.mul hP_hasSum (Summable.of_norm hzeta_norm).hasSum hprod_sum)
  rw [← hmertens.tsum_eq]
  have hcoeff_eq : ∀ n : ℕ,
      (∑ x ∈ Finset.antidiagonal n,
        (P_poly.coeff x.1 * u ^ x.1) * ((G.iharaZetaCoeff x.2 : ℂ) * u ^ x.2)) =
        if n = 0 then 1 else 0 := fun n ↦ by
    have h1 := congrArg (PowerSeries.coeff n) (G.iharaZetaSeries_mul_det_one_sub_X_smul ℂ)
    rw [mul_comm, PowerSeries.coeff_mul, PowerSeries.coeff_one] at h1
    have hP_coeff : ∀ k : ℕ,
        PowerSeries.coeff k
            ((1 : Matrix G.Dart G.Dart (PowerSeries ℂ)) -
              (PowerSeries.X : PowerSeries ℂ) •
                (G.hashimotoMatrix ℂ).map (PowerSeries.C (R := ℂ))).det =
          P_poly.coeff k := fun k ↦ by
      have hmap : Polynomial.coeToPowerSeries.ringHom P_poly =
          ((1 : Matrix G.Dart G.Dart (PowerSeries ℂ)) -
            (PowerSeries.X : PowerSeries ℂ) •
              (G.hashimotoMatrix ℂ).map (PowerSeries.C (R := ℂ))).det := by
        let ιP := Polynomial.coeToPowerSeries.ringHom (R := ℂ)
        have hX : ιP Polynomial.X = PowerSeries.X := by ext r; simp [ιP, PowerSeries.coeff_X]
        have hC : ∀ c : ℂ, ιP (Polynomial.C c) = PowerSeries.C c := fun c ↦ by
          ext r; rcases r with _ | r <;> simp [ιP]
        change ιP P_poly = _; dsimp only [P_poly]; rw [RingHom.map_det]; congr 1
        change ((1 : Matrix G.Dart G.Dart ℂ[X]) -
          (Polynomial.X : ℂ[X]) • (G.hashimotoMatrix ℂ).map Polynomial.C).map ιP = _
        ext i j; by_cases hij : i = j <;>
          simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
            map_sub, map_one, map_zero, map_mul, hX, hC, hij, ↓reduceIte, smul_eq_mul]
      rw [← hmap, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe]
    calc ∑ x ∈ Finset.antidiagonal n,
          (P_poly.coeff x.1 * u ^ x.1) * ((G.iharaZetaCoeff x.2 : ℂ) * u ^ x.2) =
        (∑ x ∈ Finset.antidiagonal n,
          PowerSeries.coeff x.1
            ((1 : Matrix G.Dart G.Dart (PowerSeries ℂ)) -
              (PowerSeries.X : PowerSeries ℂ) •
                (G.hashimotoMatrix ℂ).map (PowerSeries.C (R := ℂ))).det *
            PowerSeries.coeff x.2 (G.iharaZetaSeries ℂ)) * u ^ n := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ⟨a, b⟩ hab ↦ ?_
          dsimp only; rw [hP_coeff a, coeff_iharaZetaSeries, mul_mul_mul_comm, ← pow_add,
            Finset.mem_antidiagonal.mp hab]
      _ = if n = 0 then 1 else 0 := by rw [h1]; split_ifs with hn <;> simp [hn]
  simp_rw [hcoeff_eq]; exact tsum_ite_eq 0 1

/-- **Complex Ihara–Selberg Euler product (inverse zeta product)**: for every `u : ℂ` with
`‖u‖ * Fintype.card G.Dart < 1`, the infinite product `∏_c (1 - u ^ c.length)` over all prime
reduced cycle classes converges unconditionally (`HasProd`) to `det(I - u T)`. -/
theorem hasProd_one_sub_primeReducedCycleClass {u : ℂ}
    (hu : ‖u‖ * (Fintype.card G.Dart : ℝ) < 1) :
    HasProd (fun c : G.PrimeReducedCycleClass ↦ 1 - u ^ c.length)
      (1 - u • G.hashimotoMatrix ℂ).det := by
  have hsum_log : Summable (fun c : G.PrimeReducedCycleClass ↦ Complex.log (1 - u ^ c.length)) := by
    simpa [sub_eq_add_neg] using Complex.summable_log_one_add_of_summable
      (Summable.of_norm (by simpa using G.summable_norm_primeReducedCycleClass hu))
  have hne_zero : ∀ c : G.PrimeReducedCycleClass, 1 - u ^ c.length ≠ 0 := fun c h0 ↦ by
    have hnorm := congrArg norm ((sub_eq_zero.mp h0).symm : u ^ c.length = 1)
    rw [norm_one] at hnorm; linarith [norm_pow_length_lt_one G hu c]
  have hfinal : Complex.exp (∑' c : G.PrimeReducedCycleClass, Complex.log (1 - u ^ c.length)) =
      (1 - u • G.hashimotoMatrix ℂ).det := by
    rw [tsum_log_primeReducedCycleClass_eq G hu, Complex.exp_neg,
      exp_tsum_trace_eq_tsum_iharaZetaCoeff G hu]
    exact inv_eq_of_mul_eq_one_left (det_one_sub_smul_mul_tsum_iharaZetaCoeff_eq_one G hu)
  simpa only [hfinal] using Complex.hasProd_of_hasSum_log hne_zero hsum_log.hasSum

/-- **Complex Ihara–Selberg Euler product (zeta function product)**: for every `u : ℂ` with
`‖u‖ * Fintype.card G.Dart < 1`, the infinite product `∏_c (1 - u ^ c.length)⁻¹` over all prime
reduced cycle classes converges unconditionally (`HasProd`) to `det(I - u T)⁻¹`. -/
theorem hasProd_inv_one_sub_primeReducedCycleClass {u : ℂ}
    (hu : ‖u‖ * (Fintype.card G.Dart : ℝ) < 1) :
    HasProd (fun c : G.PrimeReducedCycleClass ↦ (1 - u ^ c.length)⁻¹)
      (1 - u • G.hashimotoMatrix ℂ).det⁻¹ := by
  have hprod := G.hasProd_one_sub_primeReducedCycleClass hu
  have hdet_ne : (1 - u • G.hashimotoMatrix ℂ).det ≠ 0 :=
    left_ne_zero_of_mul_eq_one (det_one_sub_smul_mul_tsum_iharaZetaCoeff_eq_one G hu)
  unfold HasProd at hprod ⊢; simp_rw [Finset.prod_inv_distrib]; exact hprod.inv₀ hdet_ne

end ComplexConvergence

end GraphZeta

end IharaZetaSeries

/-! ### 2. Concrete Non-Vacuity and Benchmark Witnesses on `K_2` and `K_3` -/

private lemma fin_two_eq_of_ne {a b c : Fin 2} (hab : a ≠ b) (hbc : b ≠ c) : c = a := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all

/-- `K_2` (`⊤ : SimpleGraph (Fin 2)`) has no closed reduced dart walks of any positive length. -/
theorem isEmpty_closedReducedDartWalk_completeGraph_fin_two (n : ℕ) [NeZero n] :
    IsEmpty ((⊤ : SimpleGraph (Fin 2)).ClosedReducedDartWalk n) := by
  refine ⟨fun w ↦ ?_⟩; have hlen := w.three_le_length
  let i0 : Fin n := ⟨0, by omega⟩; let i1 : Fin n := ⟨1, by omega⟩
  have hi01 : i0 + 1 = i1 := by ext; simp [i0, i1, Nat.mod_eq_of_lt (by omega : 1 < n)]
  have ha0 : (w.dart i0).snd = (w.dart i1).fst := hi01 ▸ w.adj i0
  exact (hi01 ▸ w.nonbacktracking i0) (Dart.ext _ _ (Prod.ext ha0.symm
    (fin_two_eq_of_ne (w.dart i0).fst_ne_snd (ha0 ▸ (w.dart i1).fst_ne_snd))))

/-- `K_2` (`⊤ : SimpleGraph (Fin 2)`) has no prime reduced cycle classes. -/
theorem isEmpty_primeReducedCycleClass_completeGraph_fin_two :
    IsEmpty (⊤ : SimpleGraph (Fin 2)).PrimeReducedCycleClass := by
  refine ⟨fun c ↦ ?_⟩; induction c using Quotient.ind with
  | _ p =>
    have : NeZero p.1.val := ⟨Nat.ne_of_gt p.1.property⟩
    exact (isEmpty_closedReducedDartWalk_completeGraph_fin_two p.1.val).false p.2.val

/-- The Hashimoto matrix of `K_2` (`⊤ : SimpleGraph (Fin 2)`) vanishes identically. -/
theorem _root_.PaperLib.SimpleGraph.hashimotoMatrix_completeGraph_fin_two (R : Type*) [Ring R] :
    (⊤ : SimpleGraph (Fin 2)).hashimotoMatrix R = 0 := by
  ext e f; simp only [hashimotoMatrix_apply, Matrix.zero_apply, ite_eq_right_iff]
  rintro ⟨hsf, hne⟩; exact absurd (Dart.ext _ _ (Prod.ext hsf.symm
    (fin_two_eq_of_ne e.fst_ne_snd (hsf ▸ f.fst_ne_snd)))) hne

/-- For `K_2` (`⊤ : SimpleGraph (Fin 2)`), `det(I - u T) = 1` over every commutative ring `R`. -/
theorem det_one_sub_smul_hashimotoMatrix_completeGraph_fin_two (R : Type*) [CommRing R] (u : R) :
    (1 - u • (⊤ : SimpleGraph (Fin 2)).hashimotoMatrix R).det = 1 := by
  rw [PaperLib.SimpleGraph.hashimotoMatrix_completeGraph_fin_two, smul_zero, sub_zero,
    Matrix.det_one]

/-- The Ihara–Selberg zeta series of `K_2` (`⊤ : SimpleGraph (Fin 2)`) is `1` over every
commutative ring `R`. -/
theorem iharaZetaSeries_completeGraph_fin_two (R : Type*) [CommRing R] :
    (⊤ : SimpleGraph (Fin 2)).iharaZetaSeries R = 1 := by
  have hcnt0 : ∀ d : ℕ, (⊤ : SimpleGraph (Fin 2)).primeReducedCycleCount d = 0 := fun d ↦ by
    have : IsEmpty { c : (⊤ : SimpleGraph (Fin 2)).PrimeReducedCycleClass // c.length = d } :=
      ⟨fun c ↦ isEmpty_primeReducedCycleClass_completeGraph_fin_two.false c.val⟩
    rw [primeReducedCycleCount_def]; simp
  ext n; rw [coeff_iharaZetaSeries, iharaZetaCoeff, PowerSeries.coeff_one]
  simp_rw [hcnt0, pow_zero, Finset.prod_const_one]; rcases n with _ | n <;> simp

private lemma fin_three_third_eq {a b c d : Fin 3} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hcd : c ≠ d) (hdb : d ≠ b) : d = a := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all

/-- `K_3` (`⊤ : SimpleGraph (Fin 3)`) has `2` prime reduced cycle classes of length `3` and `0`
of any other length. -/
theorem primeReducedCycleCount_completeGraph_fin_three (n : ℕ) :
    (⊤ : SimpleGraph (Fin 3)).primeReducedCycleCount n = if n = 3 then 2 else 0 := by
  let K3 : SimpleGraph (Fin 3) := ⊤
  have hstep3 : ∀ (m : ℕ) [NeZero m] (w : K3.ClosedReducedDartWalk m) (i : Fin m),
      w.dart (i + 3) = w.dart i := by
    intro m _ w i
    have h0 := w.adj i; have h1 := w.adj (i + 1); have h2 := w.adj (i + 1 + 1)
    have hnb0 := w.nonbacktracking i; have hnb1 := w.nonbacktracking (i + 1)
    have hnb2 := w.nonbacktracking (i + 1 + 1)
    rw [show i + 1 + 1 + 1 = i + 3 by ext; simp [Fin.val_add]] at h2 hnb2
    have hne0 : (w.dart (i + 1)).snd ≠ (w.dart i).fst := fun heq ↦
      hnb0 (Dart.ext _ _ (Prod.ext h0.symm heq))
    have hne1 : (w.dart (i + 1 + 1)).snd ≠ (w.dart (i + 1)).fst := fun heq ↦
      hnb1 (Dart.ext _ _ (Prod.ext h1.symm heq))
    have hne2 : (w.dart (i + 3)).snd ≠ (w.dart (i + 1 + 1)).fst := fun heq ↦
      hnb2 (Dart.ext _ _ (Prod.ext h2.symm heq))
    exact Dart.ext _ _ (Prod.ext
      (h2.symm.trans (fin_three_third_eq (w.dart i).fst_ne_snd (h0 ▸ (w.dart (i + 1)).fst_ne_snd)
        hne0 (h1 ▸ (w.dart (i + 1 + 1)).fst_ne_snd) (h0 ▸ hne1)))
      (fin_three_third_eq (h0 ▸ (w.dart (i + 1)).fst_ne_snd) (h1 ▸ (w.dart (i + 1 + 1)).fst_ne_snd)
        (h0 ▸ hne1) (h2 ▸ (w.dart (i + 3)).fst_ne_snd) (h1 ▸ hne2)))
  by_cases hn3 : n = 3
  · subst hn3; simp only [↓reduceIte]
    have hsum := K3.card_closedReducedDartWalk_eq_sum_divisors 3
    rw [show Fintype.card (K3.ClosedReducedDartWalk 3) = 6 by decide,
      show (3 : ℕ).divisors = {1, 3} by decide, Finset.sum_pair (by decide)] at hsum
    have hcnt1 : K3.primeReducedCycleCount 1 = 0 := by
      have : IsEmpty { c : K3.PrimeReducedCycleClass // c.length = 1 } :=
        ⟨fun ⟨c, hc⟩ ↦ by have := c.three_le_length; omega⟩
      rw [primeReducedCycleCount_def]; simp
    rw [hcnt1, mul_zero, zero_add] at hsum
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) hsum.symm
  · simp only [hn3, ↓reduceIte]
    have hemp : IsEmpty { c : K3.PrimeReducedCycleClass // c.length = n } := by
      refine ⟨fun ⟨c, hc⟩ ↦ ?_⟩; have hlen3 := c.three_le_length
      induction c using Quotient.ind with
      | _ p =>
        change p.1.val = n at hc; change 3 ≤ p.1.val at hlen3; subst hc; have : NeZero p.1.val :=
          ⟨Nat.ne_of_gt p.1.property⟩
        have hval := congrArg Fin.val (p.2.property (3 : Fin p.1.val) (hstep3 p.1.val p.2.val))
        change 3 % p.1.val =
            0 at hval; rw [Nat.mod_eq_of_lt (by omega : 3 < p.1.val)] at hval; omega
    rw [primeReducedCycleCount_def]; simp

/-- For `K_3` (`⊤ : SimpleGraph (Fin 3)`), `det(I - u T) = (1 - u ^ 3) ^ 2` over every
commutative ring `R`. -/
theorem det_one_sub_smul_hashimotoMatrix_completeGraph_fin_three (R : Type*) [CommRing R] (u : R) :
    (1 - u • (⊤ : SimpleGraph (Fin 3)).hashimotoMatrix R).det = (1 - u ^ 3) ^ 2 := by
  let K3 : SimpleGraph (Fin 3) := ⊤
  rw [K3.bass_det_identity_of_card_le u (by decide),
    show #K3.edgeFinset - Fintype.card (Fin 3) = 0 by decide, pow_zero, one_mul]
  have hdeg : ∀ v : Fin 3, K3.degree v = 2 := fun v ↦ by fin_cases v <;> decide
  have hM : (1 - u • K3.adjMatrix R +
      u ^ 2 • (Matrix.diagonal (fun v ↦ (K3.degree v : R)) - 1)) =
      Matrix.of ![![1 + u ^ 2, -u, -u], ![-u, 1 + u ^ 2, -u], ![-u, -u, 1 + u ^ 2]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [K3, hdeg] <;> ring
  rw [hM, Matrix.det_fin_three]; simp; ring

/-- For `K_3` (`⊤ : SimpleGraph (Fin 3)`), the `(3 * k)`-th Taylor coefficient of the
Ihara–Selberg zeta series is `k + 1`. -/
theorem coeff_iharaZetaSeries_completeGraph_fin_three (R : Type*) [CommRing R] (k : ℕ) :
    PowerSeries.coeff (3 * k) ((⊤ : SimpleGraph (Fin 3)).iharaZetaSeries R) = (k + 1 : R) := by
  let K3 : SimpleGraph (Fin 3) := ⊤
  let F : PowerSeries R := PowerSeries.mk fun m ↦ if 3 ∣ m then ((m / 3 + 1 : ℕ) : R) else 0
  have hdet : (1 - (PowerSeries.X : PowerSeries R) • (K3.hashimotoMatrix R).map PowerSeries.C).det =
      (1 - PowerSeries.X ^ 3) ^ 2 := by
    have h := det_one_sub_smul_hashimotoMatrix_completeGraph_fin_three (PowerSeries R) PowerSeries.X
    rwa [RingHom.map_hashimotoMatrix K3 (PowerSeries.C (R := R))]
  have hZF : (1 - (PowerSeries.X : PowerSeries R) ^ 3) ^ 2 * F = 1 := by
    rw [sq, mul_assoc]
    have h1 : (1 - (PowerSeries.X : PowerSeries R) ^ 3) * F =
        PowerSeries.mk fun r ↦ if 3 ∣ r then (1 : R) else 0 := by
      ext r; rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk,
        PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      by_cases hlt : r < 3
      · simp only [Nat.not_le_of_gt hlt, ↓reduceIte, sub_zero]; interval_cases r <;> simp
      · have hle : 3 ≤ r := Nat.le_of_not_lt hlt; simp only [hle, ↓reduceIte]
        by_cases hdvd : 3 ∣ r
        · simp only [hdvd, (dvd_iff_dvd_sub hle).mp hdvd, ↓reduceIte, Nat.cast_add, Nat.cast_one]
          rw [← show (r - 3) / 3 + 1 = r / 3 by omega, Nat.cast_add, Nat.cast_one]; ring
        · simp [hdvd, show ¬ 3 ∣ (r - 3) from fun h ↦ hdvd ((dvd_iff_dvd_sub hle).mpr h)]
    rw [h1]; exact coeff_one_sub_X_pow_mul_indicator (by decide : 1 ≤ 3)
  have hZP := K3.iharaZetaSeries_mul_det_one_sub_X_smul R; rw [hdet] at hZP
  calc PowerSeries.coeff (3 * k) (K3.iharaZetaSeries R) =
        PowerSeries.coeff (3 * k) ((K3.iharaZetaSeries R * (1 - PowerSeries.X ^ 3) ^ 2) * F) := by
          rw [mul_assoc, hZF, mul_one]
    _ = (k + 1 : R) := by rw [hZP, one_mul]; simp [F, Nat.mul_div_cancel_left k (by decide : 0 < 3)]

end SimpleGraph
