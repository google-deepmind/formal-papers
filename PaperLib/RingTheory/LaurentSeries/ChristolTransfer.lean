module

public import PaperLib.Meta.Megatheorem
public import PaperLib.RingTheory.LaurentSeries.AnalyticElement
public import Mathlib.NumberTheory.Padics.Complex
public import TauCeti.RingTheory.PowerSeries.Cartier
public import TauCeti.RingTheory.PowerSeries.OpenDisc.Basic

import PaperLib.RingTheory.LaurentSeries.ChristolUniformPart
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.NumberTheory.Padics.Complex.Basic

/-!
# Christol's Regular-Singular Disc Transfer Theorem for Analytic Elements

Generic-disc Taylor shift $\iota_1 : E_L \to \mathcal{O}(D(t, 1^-))$, generic-disc solvability of
linear Euler differential systems $\delta X = A X$, Cartier stability of convergence on the open
unit disc, and Christol's regular-singular disc transfer theorem (`Astérisque` 119–120 (1984),
pp. 151–168, Théorème 2) equating generic-disc solvability at $|z| = 1^-$ with open-unit-disc
convergence of the uniform part $Y_A$ at $z = 0$ when all eigenvalues of $A(0)$ vanish.

## Main declarations

- `LaurentSeries.AnalyticElement.scaledHasse`: continuous $L$-linear Hasse-Euler operator
  $\Delta_k$ on `AnalyticElement L`.
- `LaurentSeries.AnalyticElement.genericDiscHom`: generic-disc Taylor shift
  $\iota_1 : E_L \to \mathrm{OnOpenDisc.subring}\, E_L\, 1$.
- `LaurentSeries.AnalyticElement.genericDiscEulerDeriv`: shifted Euler derivation
  $(1 + X)\frac{d}{dX}$ on `OnOpenDisc.subring (AnalyticElement L) 1` intertwining $\delta$.
- `LaurentSeries.AnalyticElement.HasGenericDiscSolution`: existence of an invertible fundamental
  solution matrix over `OnOpenDisc.subring (AnalyticElement L) 1`.
- `LaurentSeries.DiscAnalyticElement.hasGenericDiscSolution_iff_exists_onOpenDisc_uniformPart`:
  Christol's regular-singular disc transfer theorem, proved unconditionally under standard Lean
  axioms via `DworkRobbaBound`, `OpenDiscWeierstrass`, and `ChristolUniformPart`.
- `LaurentSeries.DiscAnalyticElement.hasGenericDiscSolution_zero`,
  `LaurentSeries.DiscAnalyticElement.hasGenericDiscSolution_unipotent_monomial`: unconditional
  base and non-constant unipotent witnesses proved under standard Lean axioms.
- `LaurentSeries.DiscAnalyticElement.not_hasGenericDiscSolution_inv_natCast_prime`: sharpness
  counterexample proved under standard Lean axioms when nilpotency of $A(0)$ is omitted.

## References

* Daniel Vargas-Montoya, *On the Algebraic Independence of $E$- and $G$-Functions, I: A $p$-adic
  Criterion*, arXiv:2502.00768 (2025) (source licensed under CC BY 4.0).
-/

public section

universe u

namespace LaurentSeries

open Filter
open scoped Topology Polynomial PowerSeries Matrix nonZeroDivisors

namespace AnalyticElement

section GenericDisc

private lemma isUnit_oneAddXZ : IsUnit (1 + PowerSeries.X : ℤ⟦X⟧) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)

private noncomputable def oneAddXUnitZ : (ℤ⟦X⟧)ˣ := isUnit_oneAddXZ.unit

private lemma coe_oneAddXUnitZ : (oneAddXUnitZ : ℤ⟦X⟧) = 1 + PowerSeries.X :=
  isUnit_oneAddXZ.unit_spec

private noncomputable def intBinomAux (n : ℤ) (k : ℕ) : ℤ :=
  PowerSeries.coeff k ((oneAddXUnitZ ^ n : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧)

private lemma intBinomAux_zero_right (n : ℤ) : intBinomAux n 0 = 1 := by
  let φ : (ℤ⟦X⟧)ˣ →* ℤˣ := Units.map (PowerSeries.constantCoeff (R := ℤ)).toMonoidHom
  have h1 : φ oneAddXUnitZ = 1 := Units.ext (by simp [φ, coe_oneAddXUnitZ])
  have hn : (φ (oneAddXUnitZ ^ n)).val = 1 := by rw [map_zpow, h1, one_zpow, Units.val_one]
  rwa [intBinomAux, PowerSeries.coeff_zero_eq_constantCoeff_apply]

private lemma intBinomAux_zero_left (k : ℕ) : intBinomAux 0 k = if k = 0 then 1 else 0 := by
  simp [intBinomAux, PowerSeries.coeff_one]

private lemma intBinomAux_natCast (m k : ℕ) : intBinomAux (m : ℤ) k = m.choose k := by
  rw [intBinomAux, zpow_natCast, Units.val_pow_eq_pow_val, coe_oneAddXUnitZ]
  have hcoe : (1 + PowerSeries.X : ℤ⟦X⟧) ^ m =
      (((1 + Polynomial.X : ℤ[X]) ^ m : ℤ[X]) : ℤ⟦X⟧) := by
    simp [Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X]
  rw [hcoe, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]

private lemma sum_antidiagonal_intBinomAux (a b : ℤ) (k : ℕ) :
    ∑ ij ∈ Finset.antidiagonal k, intBinomAux a ij.1 * intBinomAux b ij.2 =
      intBinomAux (a + b) k := by
  rw [intBinomAux, zpow_add, Units.val_mul, PowerSeries.coeff_mul]; rfl

private noncomputable def psShiftedAux (R : Type*) [CommRing R] : Derivation R R⟦X⟧ R⟦X⟧ :=
  (1 + PowerSeries.X : R⟦X⟧) • PowerSeries.derivative (R := R)

private lemma psShiftedAux_eq (R : Type*) [CommRing R] (g : R⟦X⟧) :
    psShiftedAux R g = (1 + PowerSeries.X) * PowerSeries.derivative g := by
  simp [psShiftedAux, smul_eq_mul]

private lemma coeff_psShiftedAux {R : Type*} [CommRing R] (k : ℕ) (g : R⟦X⟧) :
    (psShiftedAux R g).coeff k =
      ((k + 1 : ℕ) : R) * g.coeff (k + 1) + (k : R) * g.coeff k := by
  rw [psShiftedAux_eq, add_mul, one_mul, map_add, PowerSeries.coeff_derivative]
  cases k with
  | zero => simp [PowerSeries.coeff_zero_X_mul]
  | succ k => rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]; push_cast; ring

private lemma psShiftedAux_oneAddXUnitZ_zpow (n : ℤ) :
    psShiftedAux ℤ ((oneAddXUnitZ ^ n : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧) =
      n • ((oneAddXUnitZ ^ n : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧) := by
  have h1X : psShiftedAux ℤ (1 + PowerSeries.X) = 1 + PowerSeries.X := by
    rw [psShiftedAux_eq, map_add, PowerSeries.derivative_one, PowerSeries.derivative_X,
      zero_add, mul_one]
  have hnat : ∀ m : ℕ, psShiftedAux ℤ ((oneAddXUnitZ ^ (m : ℤ) : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧) =
      (m : ℤ) • ((oneAddXUnitZ ^ (m : ℤ) : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧) := fun m ↦ by
    induction m with
    | zero => simp [Derivation.map_one_eq_zero]
    | succ m ih =>
      rw [Nat.cast_succ, zpow_add_one, Units.val_mul, coe_oneAddXUnitZ, Derivation.leibniz,
        h1X, ih, smul_eq_mul, smul_eq_mul]; ring
  cases n with
  | ofNat m => exact hnat m
  | negSucc m =>
    set k : ℕ := m + 1
    change psShiftedAux ℤ ((oneAddXUnitZ ^ (-(k : ℤ)) : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧) =
      (-(k : ℤ)) • ((oneAddXUnitZ ^ (-(k : ℤ)) : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧)
    set uPos : ℤ⟦X⟧ := ((oneAddXUnitZ ^ (k : ℤ) : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧)
    set uNeg : ℤ⟦X⟧ := ((oneAddXUnitZ ^ (-(k : ℤ)) : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧)
    have hmul : uPos * uNeg = 1 := by
      dsimp [uPos, uNeg]
      rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
    have hd := congrArg (psShiftedAux ℤ) hmul
    rw [Derivation.leibniz, Derivation.map_one_eq_zero, hnat k, smul_eq_mul, smul_eq_mul,
      zsmul_eq_mul] at hd
    have hd' : uNeg * (uPos * psShiftedAux ℤ uNeg + uNeg * ((k : ℤ) * uPos)) = uNeg * 0 :=
      congrArg (uNeg * ·) hd
    rw [mul_zero, mul_add, ← mul_assoc uNeg uPos, mul_comm uNeg uPos, hmul, one_mul,
      show uNeg * (uNeg * ((k : ℤ) * uPos)) = (k : ℤ) * ((uPos * uNeg) * uNeg) by ring,
      hmul, one_mul] at hd'
    rw [zsmul_eq_mul, Int.cast_neg, neg_mul, eq_neg_iff_add_eq_zero]; exact hd'

private lemma mul_intBinomAux_succ_add (n : ℤ) (k : ℕ) :
    ((k + 1 : ℕ) : ℤ) * intBinomAux n (k + 1) + (k : ℤ) * intBinomAux n k =
      n * intBinomAux n k := by
  simpa [coeff_psShiftedAux, intBinomAux, zsmul_eq_mul] using
    congrArg (PowerSeries.coeff k) (psShiftedAux_oneAddXUnitZ_zpow n)

variable {L : Type u} [NormedField L] [IsUltrametricDist L] [CompleteSpace L]

private noncomputable def amiceScaledHasse (k : ℕ) : AmiceRing L →L[L] AmiceRing L :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        { coeff := fun n ↦ (intBinomAux n k : L) * f.coeff n
          tendsto_neg_coeff := Metric.tendsto_atTop.mpr fun ε hε ↦ by
            obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp f.tendsto_neg_coeff ε hε
            refine ⟨N, fun m hm ↦ ?_⟩
            rw [dist_zero_right, norm_mul]
            exact (mul_le_mul_of_nonneg_right
              (IsUltrametricDist.norm_intCast_le_one L _) (norm_nonneg _)).trans_lt
              (by rw [one_mul]; simpa [dist_zero_right] using hN m hm)
          bddAbove_norm_coeff :=
            ⟨‖f‖, Set.forall_mem_range.mpr fun n ↦
              (norm_mul_le _ _).trans <|
                (mul_le_of_le_one_left (norm_nonneg _)
                  (IsUltrametricDist.norm_intCast_le_one L _)).trans
                  (AmiceRing.norm_coeff_le_norm f n)⟩ }
      map_add' := fun f g ↦ AmiceRing.ext fun n ↦ mul_add _ (f.coeff n) (g.coeff n)
      map_smul' := fun c f ↦ AmiceRing.ext fun n ↦ by
        change (intBinomAux n k : L) * (c * f.coeff n) =
          c * ((intBinomAux n k : L) * f.coeff n)
        ring }
    1 fun f ↦ by
      rw [one_mul]
      exact AmiceRing.norm_le_iff.mpr fun n ↦
        (norm_mul_le _ _).trans <|
          (mul_le_of_le_one_left (norm_nonneg _)
            (IsUltrametricDist.norm_intCast_le_one L _)).trans
            (AmiceRing.norm_coeff_le_norm f n)

private lemma coeff_amiceScaledHasse (k : ℕ) (f : AmiceRing L) (n : ℤ) :
    (amiceScaledHasse k f).coeff n = (intBinomAux n k : L) * f.coeff n := rfl

private lemma norm_amiceScaledHasse_le (k : ℕ) (f : AmiceRing L) :
    ‖amiceScaledHasse k f‖ ≤ ‖f‖ :=
  AmiceRing.norm_le_iff.mpr fun n ↦
    (norm_mul_le _ _).trans <|
      (mul_le_of_le_one_left (norm_nonneg _)
        (IsUltrametricDist.norm_intCast_le_one L _)).trans
        (AmiceRing.norm_coeff_le_norm f n)

private lemma amiceScaledHasse_mul (k : ℕ) (f g : AmiceRing L) :
    amiceScaledHasse k (f * g) =
      ∑ ij ∈ Finset.antidiagonal k, amiceScaledHasse ij.1 f * amiceScaledHasse ij.2 g := by
  apply AmiceRing.ext; intro n
  have hsum_coeff :
      (∑ ij ∈ Finset.antidiagonal k, amiceScaledHasse ij.1 f * amiceScaledHasse ij.2 g).coeff n =
        ∑ ij ∈ Finset.antidiagonal k,
          (amiceScaledHasse ij.1 f * amiceScaledHasse ij.2 g).coeff n := by
    induction (Finset.antidiagonal k) using Finset.cons_induction with
    | empty => simp
    | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, AmiceRing.coeff_add, ih]
  have htsum_sum := (hasSum_sum fun ij (_ : ij ∈ Finset.antidiagonal k) ↦
    (AmiceRing.summable_coeff_mul_coeff (amiceScaledHasse ij.1 f)
      (amiceScaledHasse ij.2 g) n).hasSum).tsum_eq.symm
  rw [hsum_coeff, coeff_amiceScaledHasse, AmiceRing.coeff_mul, ← tsum_mul_left]
  simp_rw [AmiceRing.coeff_mul]; rw [htsum_sum]; refine tsum_congr fun m ↦ ?_
  have hv := congrArg (Int.cast (R := L)) (sum_antidiagonal_intBinomAux m (n - m) k)
  rw [show m + (n - m) = n by omega, Int.cast_sum] at hv
  rw [← hv, Finset.sum_mul]; refine Finset.sum_congr rfl fun ij _ ↦ ?_
  simp only [coeff_amiceScaledHasse, Int.cast_mul]; ring

private lemma amiceScaledHasse_ofPolynomial_mem_range (k : ℕ) (P : L[X]) :
    amiceScaledHasse k (AmiceRing.ofPolynomial P) ∈
      Set.range (AmiceRing.ofPolynomial (K := L)) := by
  let Pk : L[X] :=
    ∑ m ∈ Finset.range (P.natDegree + 1), Polynomial.monomial m ((m.choose k : L) * P.coeff m)
  refine ⟨Pk, AmiceRing.ext fun n ↦ ?_⟩
  rw [AmiceRing.coeff_ofPolynomial, coeff_amiceScaledHasse, AmiceRing.coeff_ofPolynomial]
  split_ifs with hn
  · simp only [Pk, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply]
    by_cases hle : n.toNat < P.natDegree + 1
    · rw [Finset.sum_eq_single n.toNat (fun b _ hb ↦ ite_eq_right_iff.mpr fun h ↦ (hb h.symm).elim)
        (fun h ↦ (h (Finset.mem_range.mpr hle)).elim), ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
      have hcast : (intBinomAux n k : L) = ((n.toNat).choose k : L) := by
        conv_lhs => rw [← Int.toNat_of_nonneg hn, intBinomAux_natCast, Int.cast_natCast]
      rw [hcast]
    · rw [Finset.sum_eq_zero fun b hb ↦ ite_eq_right_iff.mpr fun h ↦ by
          have := Finset.mem_range.mp hb; omega,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  · rw [mul_zero]

private lemma amiceScaledHasse_ofRatFunc_mem_range (k : ℕ) (r : RatFunc L) :
    amiceScaledHasse k (AmiceRing.ofRatFunc r) ∈ Set.range (AmiceRing.ofRatFunc (K := L)) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    let R : Subring (AmiceRing L) := (AmiceRing.ofRatFunc (K := L)).toRingHom.range
    change amiceScaledHasse k (AmiceRing.ofRatFunc r) ∈ R
    have hpoly : ∀ (j : ℕ) (P : L[X]), amiceScaledHasse j (AmiceRing.ofPolynomial P) ∈ R :=
      fun j P ↦ by
        obtain ⟨Q, hQ⟩ := amiceScaledHasse_ofPolynomial_mem_range j P
        exact ⟨algebraMap L[X] (RatFunc L) Q, by rw [← hQ, ← AmiceRing.ofRatFunc_algebraMap]; rfl⟩
    have hrel : AmiceRing.ofPolynomial r.denom * AmiceRing.ofRatFunc r =
        AmiceRing.ofPolynomial r.num := by
      conv_lhs => rhs; rw [← r.num_div_denom]
      exact AmiceRing.ofRatFunc_div_mul_ofPolynomial r.num r.denom_ne_zero
    have hk_eq := congrArg (amiceScaledHasse k) hrel
    have hmem0 : (0, k) ∈ Finset.antidiagonal k := Finset.mem_antidiagonal.mpr (zero_add k)
    have h0_apply : ∀ g : AmiceRing L, amiceScaledHasse 0 g = g := fun g ↦
      AmiceRing.ext fun n ↦ by simp [coeff_amiceScaledHasse, intBinomAux_zero_right]
    rw [amiceScaledHasse_mul, ← Finset.insert_erase hmem0,
      Finset.sum_insert (Finset.notMem_erase _ _), h0_apply] at hk_eq
    have hS_mem : (∑ ij ∈ (Finset.antidiagonal k).erase (0, k),
        amiceScaledHasse ij.1 (AmiceRing.ofPolynomial r.denom) *
          amiceScaledHasse ij.2 (AmiceRing.ofRatFunc r)) ∈ R := R.sum_mem fun ij hij ↦ by
      have := Finset.mem_antidiagonal.mp (Finset.mem_of_mem_erase hij)
      have hne := Finset.ne_of_mem_erase hij
      exact R.mul_mem (hpoly ij.1 r.denom)
        (ih ij.2 (by by_contra hge; exact hne (Prod.ext (by omega) (by omega))))
    have hprod_mem :
        AmiceRing.ofPolynomial r.denom * amiceScaledHasse k (AmiceRing.ofRatFunc r) ∈ R := by
      rw [eq_sub_of_add_eq hk_eq]; exact R.sub_mem (hpoly k r.num) hS_mem
    have hden_ne : algebraMap L[X] (RatFunc L) r.denom ≠ 0 :=
      RatFunc.algebraMap_ne_zero r.denom_ne_zero
    have hcancel : AmiceRing.ofRatFunc (algebraMap L[X] (RatFunc L) r.denom)⁻¹ *
        (AmiceRing.ofPolynomial r.denom * amiceScaledHasse k (AmiceRing.ofRatFunc r)) =
        amiceScaledHasse k (AmiceRing.ofRatFunc r) := by
      rw [← mul_assoc, ← AmiceRing.ofRatFunc_algebraMap, ← map_mul, inv_mul_cancel₀ hden_ne,
        map_one, one_mul]
    rw [← hcancel]; exact R.mul_mem ⟨_, rfl⟩ hprod_mem

/-- Continuous $L$-linear Hasse-Euler operator $\Delta_k$ on `AnalyticElement L`, mapping
$\sum_{n \in \mathbb{Z}} a_n Z^n \mapsto \sum_{n \in \mathbb{Z}} \binom{n}{k} a_n Z^n$. -/
noncomputable def scaledHasse (k : ℕ) : AnalyticElement L →L[L] AnalyticElement L :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨amiceScaledHasse k f.val,
        closure_mono (by
          rintro _ ⟨_, ⟨r, rfl⟩, rfl⟩
          exact amiceScaledHasse_ofRatFunc_mem_range k r)
          (image_closure_subset_closure_image (amiceScaledHasse k).continuous
            ⟨f.val, f.property, rfl⟩)⟩
      map_add' := fun f g ↦ AnalyticElement.ext (map_add (amiceScaledHasse k) f.val g.val)
      map_smul' := fun c f ↦ AnalyticElement.ext (map_smul (amiceScaledHasse k) c f.val) }
    1 fun f ↦ by rw [one_mul]; exact norm_amiceScaledHasse_le k f.val

/-- `scaledHasse k` is contracting with respect to the Gauss norm. -/
theorem norm_scaledHasse_le (k : ℕ) (f : AnalyticElement L) :
    ‖scaledHasse k f‖ ≤ ‖f‖ := norm_amiceScaledHasse_le k f.val

@[simp] theorem scaledHasse_zero_apply (f : AnalyticElement L) :
    scaledHasse 0 f = f :=
  AnalyticElement.ext <| AmiceRing.ext fun n ↦ by
    change (amiceScaledHasse 0 f.val).coeff n = f.val.coeff n
    simp [coeff_amiceScaledHasse, intBinomAux_zero_right]

@[simp] theorem scaledHasse_one (k : ℕ) :
    scaledHasse k (1 : AnalyticElement L) = if k = 0 then 1 else 0 := by
  apply AnalyticElement.toAmice_injective; apply AmiceRing.ext; intro n
  change (intBinomAux n k : L) * (1 : AmiceRing L).coeff n = _
  rw [AmiceRing.coeff_one]
  split_ifs with hn hk hk
  · subst hn; subst hk; simp [intBinomAux_zero_right]
  · subst hn; simp [intBinomAux_zero_left, hk]
  · subst hk; simp [AmiceRing.coeff_one, hn]
  · simp

@[simp] theorem scaledHasse_algebraMap (k : ℕ) (c : L) :
    scaledHasse k (algebraMap L (AnalyticElement L) c) =
      if k = 0 then algebraMap L (AnalyticElement L) c else 0 := by
  have hc : algebraMap L (AnalyticElement L) c = c • (1 : AnalyticElement L) := by
    rw [Algebra.smul_def, mul_one]
  rw [hc, map_smul, scaledHasse_one]; split_ifs <;> simp [Algebra.smul_def]

/-- Vandermonde-Leibniz formula for `scaledHasse` on products in `AnalyticElement L`. -/
theorem scaledHasse_mul (k : ℕ) (f g : AnalyticElement L) :
    scaledHasse k (f * g) =
      ∑ ij ∈ Finset.antidiagonal k, scaledHasse ij.1 f * scaledHasse ij.2 g := by
  apply AnalyticElement.toAmice_injective
  change amiceScaledHasse k (f.val * g.val) = _
  rw [amiceScaledHasse_mul, map_sum]; rfl

/-- Recurrence `(k + 1) * Δ_{k+1} f + k * Δ_k f = Δ_k (δ f)` on `AnalyticElement L`. -/
theorem add_nsmul_scaledHasse (k : ℕ) (f : AnalyticElement L) :
    ((k + 1 : ℕ) : AnalyticElement L) * scaledHasse (k + 1) f +
      (k : AnalyticElement L) * scaledHasse k f =
        scaledHasse k (eulerDeriv f) := by
  apply AnalyticElement.toAmice_injective; apply AmiceRing.ext; intro n
  have h1 : ∀ (m : ℕ) (g : AnalyticElement L),
      (toAmice ((m : AnalyticElement L) * g)).coeff n =
        (m : L) * (toAmice g).coeff n := fun m g ↦ by
    rw [show (m : AnalyticElement L) * g = (m : L) • g by rw [Algebra.smul_def, map_natCast],
      map_smul, AmiceRing.coeff_smul]
  rw [map_add, AmiceRing.coeff_add, h1, h1]
  change (k + 1 : ℕ) * ((intBinomAux n (k + 1) : L) * f.val.coeff n) +
      (k : L) * ((intBinomAux n k : L) * f.val.coeff n) =
    (intBinomAux n k : L) * ((n : L) * f.val.coeff n)
  have hrec := congrArg (Int.cast (R := L)) (mul_intBinomAux_succ_add n k)
  push_cast at hrec ⊢; linear_combination f.val.coeff n * hrec

/-- Generic-disc Taylor shift $\iota_1 : E_L \to \mathrm{OnOpenDisc.subring}\, E_L\, 1$ sending
$f(Z) \mapsto \sum_{k \ge 0} (\Delta_k f) X^k$. -/
noncomputable def genericDiscHom :
    AnalyticElement L →+* PowerSeries.OnOpenDisc.subring (AnalyticElement L) 1 where
  toFun f := ⟨PowerSeries.mk fun k ↦ scaledHasse k f,
    PowerSeries.OnOpenDisc.mem_subring.mpr <| PowerSeries.onOpenDisc_of_bddAbove_norm_coeff
      ⟨‖f‖, Set.forall_mem_range.mpr fun k ↦ by
        rw [PowerSeries.coeff_mk]; exact norm_scaledHasse_le k f⟩⟩
  map_one' := Subtype.ext <| PowerSeries.ext fun k ↦ by simp [PowerSeries.coeff_one]
  map_zero' := Subtype.ext <| PowerSeries.ext fun k ↦ by simp
  map_add' f g := Subtype.ext <| PowerSeries.ext fun k ↦ by simp
  map_mul' f g := Subtype.ext <| PowerSeries.ext fun k ↦ by
    simp [PowerSeries.coeff_mul, scaledHasse_mul]

@[simp] theorem coeff_genericDiscHom (f : AnalyticElement L) (k : ℕ) :
    (genericDiscHom f : (AnalyticElement L)⟦X⟧).coeff k = scaledHasse k f := by
  change (PowerSeries.mk fun m ↦ scaledHasse m f).coeff k = scaledHasse k f; simp

@[simp] theorem constantCoeff_genericDiscHom (f : AnalyticElement L) :
    PowerSeries.constantCoeff (genericDiscHom f : (AnalyticElement L)⟦X⟧) = f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_genericDiscHom, scaledHasse_zero_apply]

/-- `genericDiscHom` is injective because evaluation at $X = 0$ recovers $f$. -/
theorem genericDiscHom_injective : Function.Injective (genericDiscHom (L := L)) := fun _ _ h ↦ by
  simpa using congrArg (fun x : PowerSeries.OnOpenDisc.subring (AnalyticElement L) 1 ↦
    PowerSeries.constantCoeff (x : (AnalyticElement L)⟦X⟧)) h

/-- The shifted Euler derivation $(1 + X)\frac{d}{dX}$ on
`PowerSeries.OnOpenDisc.subring (AnalyticElement L) 1`. -/
noncomputable def genericDiscEulerDeriv :
    Derivation ℤ (PowerSeries.OnOpenDisc.subring (AnalyticElement L) 1)
      (PowerSeries.OnOpenDisc.subring (AnalyticElement L) 1) where
  toFun g := ⟨psShiftedAux (AnalyticElement L) g.val,
    PowerSeries.OnOpenDisc.mem_subring.mpr <| by
      rw [psShiftedAux_eq]
      exact (PowerSeries.onOpenDisc_one.add PowerSeries.onOpenDisc_X).mul
        (PowerSeries.OnOpenDisc.mem_subring.mp g.property).derivative⟩
  map_add' f g := Subtype.ext <| map_add (psShiftedAux (AnalyticElement L)) f.val g.val
  map_smul' c f := Subtype.ext <| map_zsmul (psShiftedAux (AnalyticElement L)) c f.val
  map_one_eq_zero' := Subtype.ext <| (psShiftedAux (AnalyticElement L)).map_one_eq_zero
  leibniz' f g := Subtype.ext <| (psShiftedAux (AnalyticElement L)).leibniz f.val g.val

@[simp] theorem coe_genericDiscEulerDeriv
    (g : PowerSeries.OnOpenDisc.subring (AnalyticElement L) 1) :
    (genericDiscEulerDeriv g : (AnalyticElement L)⟦X⟧) =
      (1 + PowerSeries.X) * PowerSeries.derivative g.val :=
  psShiftedAux_eq (AnalyticElement L) g.val

/-- Intertwining identity $(1 + X)\frac{d}{dX}(\iota_1(f)) = \iota_1(\delta f)$. -/
@[simp] theorem genericDiscEulerDeriv_genericDiscHom (f : AnalyticElement L) :
    genericDiscEulerDeriv (genericDiscHom f) = genericDiscHom (eulerDeriv f) := by
  apply Subtype.ext; ext k
  have hc : (genericDiscEulerDeriv (genericDiscHom f) : (AnalyticElement L)⟦X⟧).coeff k =
      (psShiftedAux (AnalyticElement L) (genericDiscHom f : (AnalyticElement L)⟦X⟧)).coeff k := rfl
  rw [hc, coeff_psShiftedAux, coeff_genericDiscHom, coeff_genericDiscHom, coeff_genericDiscHom,
    add_nsmul_scaledHasse]

/-- Generic-disc solvability of the differential system $\delta U = A U$: existence of an
invertible fundamental matrix $U \in \mathrm{GL}_n(\mathcal{O}(D(t, 1^-)))$ satisfying
$(1 + X)\frac{d}{dX} U = \iota_1(A) U$. -/
def HasGenericDiscSolution {n : ℕ} (A : Matrix (Fin n) (Fin n) (AnalyticElement L)) : Prop :=
  ∃ U : (Matrix (Fin n) (Fin n) (PowerSeries.OnOpenDisc.subring (AnalyticElement L) 1))ˣ,
    (U : Matrix (Fin n) (Fin n) _).map genericDiscEulerDeriv =
      A.map genericDiscHom * (U : Matrix (Fin n) (Fin n) _)

@[simp] theorem hasGenericDiscSolution_iff {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (AnalyticElement L)) :
    HasGenericDiscSolution A ↔
      ∃ U : (Matrix (Fin n) (Fin n) (PowerSeries.OnOpenDisc.subring (AnalyticElement L) 1))ˣ,
        (U : Matrix (Fin n) (Fin n) _).map genericDiscEulerDeriv =
          A.map genericDiscHom * (U : Matrix (Fin n) (Fin n) _) := Iff.rfl

end GenericDisc

end AnalyticElement

namespace DiscAnalyticElement

/-- Stability of open-unit-disc convergence (`PowerSeries.OnOpenDisc 1`) under the residue-zero
Cartier operator $\Lambda_p$. -/
theorem onOpenDisc_one_cartier {R : Type*} [NormedCommRing R] {p : ℕ} (hp : p ≠ 0) {f : R⟦X⟧}
    (hf : f.OnOpenDisc 1) : (PowerSeries.cartier R p 0 f).OnOpenDisc 1 := by
  rw [PowerSeries.onOpenDisc_iff] at hf ⊢
  intro r hr0 hr1
  rw [PowerSeries.isRestricted_iff']
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hp)) with hp1 | hp2
  · subst hp1
    simpa [PowerSeries.coeff_cartier] using (PowerSeries.isRestricted_iff' r f).mp (hf r hr0 hr1)
  · have hp_pos : (0 : ℝ) < p := by positivity
    let s : ℝ := r ^ (1 / (p : ℝ))
    have hs0 : 0 < s := Real.rpow_pos_of_pos hr0 _
    have hs1 : s < 1 := Real.rpow_lt_one hr0.le hr1 (by positivity)
    have hsp : s ^ p = r := by
      calc s ^ p = (r ^ (1 / (p : ℝ))) ^ (p : ℝ) := (Real.rpow_natCast _ p).symm
        _ = r := by rw [← Real.rpow_mul hr0.le, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    have hlim := ((PowerSeries.isRestricted_iff' s f).mp (hf s hs0 hs1)).comp
      (tendsto_atTop_atTop_of_monotone (fun a b hab ↦ Nat.mul_le_mul_left p hab)
        fun b ↦ ⟨b, Nat.le_mul_of_pos_left b (Nat.pos_of_ne_zero hp)⟩)
    refine hlim.congr fun m ↦ ?_
    simp only [Function.comp_apply, PowerSeries.coeff_cartier, add_zero, pow_mul, hsp]

section DiscHasse

variable {L : Type u} [NormedField L] [IsUltrametricDist L] [CompleteSpace L] [IsAlgClosed L]

private lemma scaledHasse_mem_discAnalyticElement (g : DiscAnalyticElement L L) (k : ℕ) :
    AnalyticElement.scaledHasse k g.val ∈ DiscAnalyticElement L L := by
  rw [mem_discAnalyticElement_iff (fun _ : L ↦ rfl)]
  intro m hm
  have hgm : g.val.val.coeff m = 0 :=
    (mem_discAnalyticElement_iff (fun _ : L ↦ rfl) g.val).mp g.property m hm
  change (AnalyticElement.intBinomAux m k : L) * g.val.val.coeff m = 0
  rw [hgm, mul_zero]

end DiscHasse

/-- **Christol's regular-singular disc transfer theorem** (G. Christol, *Un théorème de transfert
pour les disques singuliers réguliers*, Astérisque 119–120 (1984), pp. 151–168, Théorème 2):
over a complete algebraically closed ultrametric extension $L / \mathbb{Q}_p$, for any square
matrix $A \in M_n(E_{0, L})$ whose constant-term matrix $A(0) \in M_n(L)$ is nilpotent
($A(0)^n = 0$), the differential system $\delta U = A U$ admits an invertible generic-disc
fundamental matrix on $D(t, 1^-)$ if and only if its normalized uniform part $Y_A \in M_n(L⟦X⟧)$
($Y_A(0) = I_n$, $\delta Y_A = A Y_A - Y_A A(0)$) has all entries converging on the open unit
disc $D(0, 1^-)$. -/
theorem hasGenericDiscSolution_iff_exists_onOpenDisc_uniformPart
    (p : ℕ) [Fact p.Prime] {L : Type u}
    [NormedField L] [IsUltrametricDist L] [CompleteSpace L] [IsAlgClosed L]
    [NormedAlgebra ℚ_[p] L] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (DiscAnalyticElement L L))
    (hnil : (A.map (fun g ↦ (g : AnalyticElement L).val.coeff 0)) ^ n = 0) :
    AnalyticElement.HasGenericDiscSolution (A.map Subtype.val) ↔
      ∃ Y : Matrix (Fin n) (Fin n) L⟦X⟧,
        (∀ i j : Fin n, (Y i j).OnOpenDisc 1) ∧
        Y.map PowerSeries.constantCoeff = 1 ∧
        Y.map (fun f ↦ PowerSeries.X * PowerSeries.derivative f) =
          A.map (DiscAnalyticElement.toPowerSeries fun _ ↦ rfl) * Y -
            Y * (A.map (fun g ↦ PowerSeries.C ((g : AnalyticElement L).val.coeff 0))) := by
  have hcore := ChristolUniformPart.hasGenericDiscSolution_iff_exists_onOpenDisc_uniformPart_core
    p (L := L) (ι := AnalyticElement.genericDiscHom)
    AnalyticElement.constantCoeff_genericDiscHom
    (fun f ↦ by
      rw [← AnalyticElement.coe_genericDiscEulerDeriv,
        AnalyticElement.genericDiscEulerDeriv_genericDiscHom])
    (fun f k ↦ by
      rw [AnalyticElement.coeff_genericDiscHom]
      exact AnalyticElement.norm_scaledHasse_le k f)
    (fun g k ↦ by
      rw [AnalyticElement.coeff_genericDiscHom]
      exact scaledHasse_mem_discAnalyticElement g k)
    (fun g k m ↦ by
      rw [AnalyticElement.coeff_genericDiscHom]
      change (AnalyticElement.intBinomAux (m : ℤ) k : L) * g.val.val.coeff (m : ℤ) =
        (m.choose k : L) * g.val.val.coeff (m : ℤ)
      rw [AnalyticElement.intBinomAux_natCast, Int.cast_natCast])
    A hnil
  refine Iff.trans ?_ hcore
  rw [AnalyticElement.hasGenericDiscSolution_iff]
  refine exists_congr fun U ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine Matrix.ext fun i j ↦ ?_
    have hij := congrArg Subtype.val (congr_fun (congr_fun h i) j)
    simpa [Matrix.map_apply, AnalyticElement.coe_genericDiscEulerDeriv] using hij
  · refine Matrix.ext fun i j ↦ Subtype.ext ?_
    have hij := congr_fun (congr_fun h i) j
    simpa [Matrix.map_apply, AnalyticElement.coe_genericDiscEulerDeriv] using hij

/-- Specialization of `hasGenericDiscSolution_iff_exists_onOpenDisc_uniformPart` to the complex
$p$-adic field $\mathbb{C}_p$. -/
theorem hasGenericDiscSolution_padicComplex_iff_exists_onOpenDisc_uniformPart
    (p : ℕ) [Fact p.Prime] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (DiscAnalyticElement ℂ_[p] ℂ_[p]))
    (hnil : (A.map (fun g ↦ (g : AnalyticElement ℂ_[p]).val.coeff 0)) ^ n = 0) :
    AnalyticElement.HasGenericDiscSolution (A.map Subtype.val) ↔
      ∃ Y : Matrix (Fin n) (Fin n) ℂ_[p]⟦X⟧,
        (∀ i j : Fin n, (Y i j).OnOpenDisc 1) ∧
        Y.map PowerSeries.constantCoeff = 1 ∧
        Y.map (fun f ↦ PowerSeries.X * PowerSeries.derivative f) =
          A.map (DiscAnalyticElement.toPowerSeries fun _ ↦ rfl) * Y -
            Y * (A.map (fun g ↦ PowerSeries.C ((g : AnalyticElement ℂ_[p]).val.coeff 0))) :=
  hasGenericDiscSolution_iff_exists_onOpenDisc_uniformPart p A hnil

/-- **Christol's analytic-element regularity for regular-singular intertwining systems**
(G. Christol, *Un théorème de transfert pour les disques singuliers réguliers*, Astérisque
119–120 (1984), pp. 151–168, Proposition 3 & Théorème 2; see also G. Christol, *Fonctions et
éléments algébriques*, Pacific J. Math. 125 (1986), pp. 1–37, Proposition 4.3): over a complete
algebraically closed ultrametric extension $L / \mathbb{Q}_p$, let $A \in M_m(E_{0, L})$ and
$B \in M_n(E_{0, L})$ have nilpotent constant terms $A(0)^m = 0$ and $B(0)^n = 0$ and admit
invertible generic-disc fundamental matrices on $D(t, 1^-)$. Then every matrix
$H \in M_{m \times n}(E_L)$ of Krasner analytic elements satisfying $\delta H = A H - H B$ has
no poles in the open unit disc $D(0, 1^-)$, i.e. $H \in M_{m \times n}(E_{0, L})$. -/
megatheorem mem_of_eulerDeriv_eq_mul_sub_mul
    (p : ℕ) [Fact p.Prime] {L : Type u}
    [NormedField L] [IsUltrametricDist L] [CompleteSpace L] [IsAlgClosed L]
    [NormedAlgebra ℚ_[p] L] {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) (DiscAnalyticElement L L))
    (B : Matrix (Fin n) (Fin n) (DiscAnalyticElement L L))
    (hnilA : (A.map (fun g ↦ (g : AnalyticElement L).val.coeff 0)) ^ m = 0)
    (hnilB : (B.map (fun g ↦ (g : AnalyticElement L).val.coeff 0)) ^ n = 0)
    (hsolA : AnalyticElement.HasGenericDiscSolution (A.map Subtype.val))
    (hsolB : AnalyticElement.HasGenericDiscSolution (B.map Subtype.val))
    (H : Matrix (Fin m) (Fin n) (AnalyticElement L))
    (hH : H.map AnalyticElement.eulerDeriv =
      A.map Subtype.val * H - H * B.map Subtype.val) :
    ∀ i : Fin m, ∀ j : Fin n, H i j ∈ DiscAnalyticElement L L

/-- Specialization of `mem_of_eulerDeriv_eq_mul_sub_mul` to $\mathbb{C}_p$. -/
@[megatheorem_corollary]
theorem mem_of_eulerDeriv_eq_mul_sub_mul_padicComplex
    (p : ℕ) [Fact p.Prime] {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) (DiscAnalyticElement ℂ_[p] ℂ_[p]))
    (B : Matrix (Fin n) (Fin n) (DiscAnalyticElement ℂ_[p] ℂ_[p]))
    (hnilA : (A.map (fun g ↦ (g : AnalyticElement ℂ_[p]).val.coeff 0)) ^ m = 0)
    (hnilB : (B.map (fun g ↦ (g : AnalyticElement ℂ_[p]).val.coeff 0)) ^ n = 0)
    (hsolA : AnalyticElement.HasGenericDiscSolution (A.map Subtype.val))
    (hsolB : AnalyticElement.HasGenericDiscSolution (B.map Subtype.val))
    (H : Matrix (Fin m) (Fin n) (AnalyticElement ℂ_[p]))
    (hH : H.map AnalyticElement.eulerDeriv =
      A.map Subtype.val * H - H * B.map Subtype.val) :
    ∀ i : Fin m, ∀ j : Fin n, H i j ∈ DiscAnalyticElement ℂ_[p] ℂ_[p] :=
  mem_of_eulerDeriv_eq_mul_sub_mul p A B hnilA hnilB hsolA hsolB H hH

/-! ### Unconditional positive cases and sharpness counterexamples (standard Lean axioms) -/

/-- Unconditional base case (`A = 0`) of Christol's disc transfer equivalence, proved directly
under standard Lean axioms. -/
theorem hasGenericDiscSolution_zero {L : Type u}
    [NormedField L] [IsUltrametricDist L] [CompleteSpace L] [IsAlgClosed L] {n : ℕ} :
    let A : Matrix (Fin n) (Fin n) (DiscAnalyticElement L L) := 0
    AnalyticElement.HasGenericDiscSolution (A.map Subtype.val) ∧
      ∃ Y : Matrix (Fin n) (Fin n) L⟦X⟧,
        (∀ i j : Fin n, (Y i j).OnOpenDisc 1) ∧
        Y.map PowerSeries.constantCoeff = 1 ∧
        Y.map (fun f ↦ PowerSeries.X * PowerSeries.derivative f) =
          A.map (DiscAnalyticElement.toPowerSeries fun _ ↦ rfl) * Y -
            Y * (A.map (fun g ↦ PowerSeries.C ((g : AnalyticElement L).val.coeff 0))) := by
  intro A
  refine ⟨⟨1, ?_⟩, 1, fun i j ↦ ?_, ?_, ?_⟩
  · refine Matrix.ext fun i j ↦ ?_
    have h0 : (A.map Subtype.val).map AnalyticElement.genericDiscHom = 0 :=
      Matrix.ext fun r c ↦ by simp [A]
    rw [h0, zero_mul, Matrix.zero_apply]
    by_cases hij : i = j
    · subst hij; simp [Derivation.map_one_eq_zero]
    · simp [hij]
  · by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  · exact (PowerSeries.constantCoeff (R := L)).mapMatrix.map_one
  · have hA1 : A.map (DiscAnalyticElement.toPowerSeries fun _ ↦ rfl) = 0 :=
      Matrix.ext fun _ _ ↦ by simp [A]
    have hA0 : A.map (fun g ↦ PowerSeries.C ((g : AnalyticElement L).val.coeff 0)) = 0 :=
      Matrix.ext fun _ _ ↦ by simp [A]
    rw [hA1, hA0, zero_mul, mul_zero, sub_zero]
    exact Matrix.ext fun i j ↦ by by_cases hij : i = j <;> simp [hij]

/-- Non-constant $2 \times 2$ unipotent differential system $A(Z) = \begin{pmatrix} 0 & Z \\ 0 & 0
\end{pmatrix} \in M_2(E_{0, L})$, for which both generic-disc solvability and open-unit-disc
convergence of the uniform part hold unconditionally under standard Lean axioms. -/
theorem hasGenericDiscSolution_unipotent_monomial {L : Type u}
    [NormedField L] [IsUltrametricDist L] [CompleteSpace L] [IsAlgClosed L] :
    let zE0 : DiscAnalyticElement L L :=
      ⟨AnalyticElement.ofRatFunc RatFunc.X,
        Subalgebra.le_topologicalClosure _
          ⟨RatFunc.X, ⟨Polynomial.X, 1, fun _ _ ↦ by simp, by simp⟩, rfl⟩⟩
    let A : Matrix (Fin 2) (Fin 2) (DiscAnalyticElement L L) := !![0, zE0; 0, 0]
    (A.map (fun g ↦ (g : AnalyticElement L).val.coeff 0)) ^ 2 = 0 ∧
      AnalyticElement.HasGenericDiscSolution (A.map Subtype.val) ∧
      ∃ Y : Matrix (Fin 2) (Fin 2) L⟦X⟧,
        (∀ i j : Fin 2, (Y i j).OnOpenDisc 1) ∧
        Y.map PowerSeries.constantCoeff = 1 ∧
        Y.map (fun f ↦ PowerSeries.X * PowerSeries.derivative f) =
          A.map (DiscAnalyticElement.toPowerSeries fun _ ↦ rfl) * Y -
            Y * (A.map (fun g ↦ PowerSeries.C ((g : AnalyticElement L).val.coeff 0))) := by
  intro zE0 A
  let zE : AnalyticElement L := zE0.val
  have hz_coeff : ∀ n : ℤ, zE.val.coeff n = if n = 1 then 1 else 0 := fun n ↦ by
    change (AmiceRing.ofRatFunc (RatFunc.X : RatFunc L)).coeff n = _
    rw [← RatFunc.algebraMap_X, AmiceRing.ofRatFunc_algebraMap, AmiceRing.coeff_ofPolynomial]
    split_ifs with hn h1 h1
    · obtain rfl : n = 1 := h1; simp
    · have hne : n.toNat ≠ 1 := fun h ↦ h1 (by omega)
      simp [Polynomial.coeff_X, hne]
    · omega
    · rfl
  have hz0 : zE.val.coeff 0 = 0 := by rw [hz_coeff 0]; simp
  have hz_nil : (A.map (fun g ↦ (g : AnalyticElement L).val.coeff 0)) ^ 2 = 0 := by
    have h0 : A.map (fun g ↦ (g : AnalyticElement L).val.coeff 0) = 0 :=
      Matrix.ext fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp [A, show (zE0 : AnalyticElement L) = zE from rfl, hz0]
    rw [h0, sq, zero_mul]
  have hgd_z : (AnalyticElement.genericDiscHom zE : (AnalyticElement L)⟦X⟧) =
      PowerSeries.C zE * (1 + PowerSeries.X) := by
    refine PowerSeries.ext fun k ↦ ?_
    rw [AnalyticElement.coeff_genericDiscHom, mul_add, mul_one, map_add, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C]
    rcases k with _ | _ | k
    · simp [PowerSeries.coeff_X]
    · simp only [one_ne_zero, ↓reduceIte, zero_add, PowerSeries.coeff_X, mul_one]
      refine AnalyticElement.ext (AmiceRing.ext fun n ↦ ?_)
      change (AnalyticElement.intBinomAux n 1 : L) * zE.val.coeff n = zE.val.coeff n
      by_cases hn1 : n = 1
      · subst hn1
        have h11 : AnalyticElement.intBinomAux (1 : ℕ) 1 = 1 := by
          rw [AnalyticElement.intBinomAux_natCast]; simp
        simpa using congrArg (fun x : ℤ ↦ (x : L) * zE.val.coeff 1) h11
      · rw [hz_coeff n, ite_eq_right_iff.mpr fun h ↦ (hn1 h).elim, mul_zero]
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_add,
        PowerSeries.coeff_X, show k + 2 ≠ 1 by omega, mul_zero]
      refine AnalyticElement.ext (AmiceRing.ext fun n ↦ ?_)
      change (AnalyticElement.intBinomAux n (k + 2) : L) * zE.val.coeff n = 0
      by_cases hn1 : n = 1
      · subst hn1
        have h1k : AnalyticElement.intBinomAux (1 : ℕ) (k + 2) = 0 := by
          rw [AnalyticElement.intBinomAux_natCast]
          exact_mod_cast Nat.choose_eq_zero_of_lt (by omega : 1 < k + 2)
        simpa using congrArg (fun x : ℤ ↦ (x : L) * zE.val.coeff 1) h1k
      · rw [hz_coeff n, ite_eq_right_iff.mpr fun h ↦ (hn1 h).elim, mul_zero]
  let zX : PowerSeries.OnOpenDisc.subring (AnalyticElement L) 1 :=
    ⟨PowerSeries.C zE * PowerSeries.X,
      PowerSeries.OnOpenDisc.mem_subring.mpr <|
        (PowerSeries.onOpenDisc_C zE).mul PowerSeries.onOpenDisc_X⟩
  let Upos : Matrix (Fin 2) (Fin 2) (PowerSeries.OnOpenDisc.subring (AnalyticElement L) 1) :=
    !![1, zX; 0, 1]
  let Uneg : Matrix (Fin 2) (Fin 2) (PowerSeries.OnOpenDisc.subring (AnalyticElement L) 1) :=
    !![1, -zX; 0, 1]
  have hU_mul : Upos * Uneg = 1 :=
    Matrix.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [Upos, Uneg, Matrix.mul_apply, Fin.sum_univ_two]
  have hU_inv : Uneg * Upos = 1 :=
    Matrix.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [Upos, Uneg, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨hz_nil, ⟨⟨Upos, Uneg, hU_mul, hU_inv⟩, ?_⟩, !![1, PowerSeries.X; 0, 1], ?_, ?_, ?_⟩
  · refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j
    · simp [Upos, A, Matrix.mul_apply, Fin.sum_univ_two, Derivation.map_one_eq_zero]
    · refine Subtype.ext ?_
      have hlhs : ((Upos.map AnalyticElement.genericDiscEulerDeriv) 0 1 :
          (AnalyticElement L)⟦X⟧) = (AnalyticElement.genericDiscEulerDeriv zX :
            (AnalyticElement L)⟦X⟧) := by
        simp [Upos]
      have hrhs : (((A.map Subtype.val).map AnalyticElement.genericDiscHom * Upos) 0 1 :
          (AnalyticElement L)⟦X⟧) =
          (AnalyticElement.genericDiscHom zE : (AnalyticElement L)⟦X⟧) := by
        simp [A, Upos, Matrix.mul_apply, Fin.sum_univ_two, zE]
      change ((Upos.map AnalyticElement.genericDiscEulerDeriv) 0 1 : (AnalyticElement L)⟦X⟧) =
        (((A.map Subtype.val).map AnalyticElement.genericDiscHom * Upos) 0 1 :
          (AnalyticElement L)⟦X⟧)
      rw [hlhs, hrhs, AnalyticElement.coe_genericDiscEulerDeriv, hgd_z]
      dsimp only [zX]
      rw [Derivation.leibniz, PowerSeries.derivative_C, smul_zero, add_zero,
        PowerSeries.derivative_X, smul_eq_mul, mul_one, mul_comm]
    · simp [Upos, A, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Upos, A, Matrix.mul_apply, Fin.sum_univ_two, Derivation.map_one_eq_zero]
  · intro i j; fin_cases i <;> fin_cases j
    · exact PowerSeries.onOpenDisc_one
    · exact PowerSeries.onOpenDisc_X
    · exact PowerSeries.onOpenDisc_zero
    · exact PowerSeries.onOpenDisc_one
  · exact Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp
  · have hz_ps : DiscAnalyticElement.toPowerSeries (fun _ : L ↦ rfl) zE0 = PowerSeries.X := by
      refine PowerSeries.ext fun m ↦ ?_
      rw [DiscAnalyticElement.coeff_toPowerSeries, PowerSeries.coeff_X]
      change zE.val.coeff m = _
      rw [hz_coeff m]
      split_ifs with h1 h2 <;> first | rfl | omega
    have hA0 : A.map (fun g ↦ PowerSeries.C ((g : AnalyticElement L).val.coeff 0)) = 0 :=
      Matrix.ext fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp [A, show (zE0 : AnalyticElement L) = zE from rfl, hz0]
    rw [hA0, mul_zero, sub_zero]
    exact Matrix.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [A, hz_ps, Matrix.mul_apply, Fin.sum_univ_two]

/-- **Sharpness of nilpotency in Christol's disc transfer theorem**: over any complete
algebraically closed ultrametric extension $L / \mathbb{Q}_p$, the $1 \times 1$ constant matrix
$A = (p^{-1}) \in M_1(E_{0, L})$ admits the convergent uniform part $Y = I_1$ on $D(0, 1^-)$
satisfying $Y(0) = I_1$ and $\delta Y = A Y - Y A(0) = 0$, yet $A(0)^1 \ne 0$ and the generic-disc
differential system $\delta U = A U$ has **no** invertible solution on $D(t, 1^-)$. -/
theorem not_hasGenericDiscSolution_inv_natCast_prime
    (p : ℕ) [Fact p.Prime] {L : Type u}
    [NormedField L] [IsUltrametricDist L] [CompleteSpace L] [IsAlgClosed L]
    [NormedAlgebra ℚ_[p] L] :
    let A : Matrix (Fin 1) (Fin 1) (DiscAnalyticElement L L) :=
      Matrix.of fun _ _ ↦ algebraMap L (DiscAnalyticElement L L) ((p : L)⁻¹)
    (∃ Y : Matrix (Fin 1) (Fin 1) L⟦X⟧,
      (∀ i j : Fin 1, (Y i j).OnOpenDisc 1) ∧
      Y.map PowerSeries.constantCoeff = 1 ∧
      Y.map (fun f ↦ PowerSeries.X * PowerSeries.derivative f) =
        A.map (DiscAnalyticElement.toPowerSeries fun _ ↦ rfl) * Y -
          Y * (A.map (fun g ↦ PowerSeries.C ((g : AnalyticElement L).val.coeff 0)))) ∧
      ¬ AnalyticElement.HasGenericDiscSolution (A.map Subtype.val) := by
  intro A
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp_pos : (0 : ℝ) < p := by positivity
  have hpL_norm : ‖(p : L)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] L) p, norm_algebraMap' L]; exact Padic.norm_p
  let pinvE0 : DiscAnalyticElement L L := algebraMap L (DiscAnalyticElement L L) ((p : L)⁻¹)
  have hpinv_coe : (pinvE0 : AnalyticElement L) =
      algebraMap L (AnalyticElement L) ((p : L)⁻¹) := rfl
  refine ⟨⟨1, fun i j ↦ ?_, ?_, ?_⟩, ?_⟩
  · fin_cases i; fin_cases j; simp
  · exact Matrix.ext fun i j ↦ by fin_cases i; fin_cases j; simp
  · refine Matrix.ext fun i j ↦ ?_
    fin_cases i; fin_cases j
    have hps : DiscAnalyticElement.toPowerSeries (fun _ : L ↦ rfl) pinvE0 =
        PowerSeries.C ((pinvE0 : AnalyticElement L).val.coeff 0) := by
      refine PowerSeries.ext fun m ↦ ?_
      rw [DiscAnalyticElement.coeff_toPowerSeries, PowerSeries.coeff_C]
      change (algebraMap L (AmiceRing L) ((p : L)⁻¹)).coeff m =
        if m = 0 then (algebraMap L (AmiceRing L) ((p : L)⁻¹)).coeff 0 else 0
      rw [AmiceRing.coeff_algebraMap, AmiceRing.coeff_algebraMap]
      split_ifs with hm h0 <;> first | rfl | omega
    simp [A, pinvE0, hps]
  · rintro ⟨U, hU⟩
    let u : (AnalyticElement L)⟦X⟧ := (U.val 0 0).val
    have hu_disc : u.OnOpenDisc 1 := PowerSeries.OnOpenDisc.mem_subring.mp (U.val 0 0).property
    have hu0_ne : u.coeff 0 ≠ 0 := by
      have hmul := congrArg (fun M : Matrix (Fin 1) (Fin 1) _ ↦
        PowerSeries.constantCoeff (M 0 0).val) (Units.mul_inv U)
      simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq, Subring.coe_mul,
        Subring.coe_one, map_mul, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply] at hmul
      exact left_ne_zero_of_mul_eq_one hmul
    have hc0_pos : 0 < ‖u.coeff 0‖ := norm_pos_iff.mpr hu0_ne
    have hgd_pinv : (AnalyticElement.genericDiscHom (pinvE0 : AnalyticElement L) :
        (AnalyticElement L)⟦X⟧) =
        PowerSeries.C (algebraMap L (AnalyticElement L) ((p : L)⁻¹)) := by
      rw [hpinv_coe]; ext k
      rw [AnalyticElement.coeff_genericDiscHom, PowerSeries.coeff_C,
        AnalyticElement.scaledHasse_algebraMap]
    have hode := congrArg Subtype.val (congr_fun (congr_fun hU 0) 0)
    simp only [Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_one, Subring.coe_mul, A,
      Matrix.of_apply, AnalyticElement.coe_genericDiscEulerDeriv] at hode
    change (1 + PowerSeries.X) * PowerSeries.derivative u =
      (AnalyticElement.genericDiscHom (pinvE0 : AnalyticElement L) : (AnalyticElement L)⟦X⟧) * u
        at hode
    rw [hgd_pinv] at hode
    have hrec : ∀ k : ℕ, ((k + 1 : ℕ) : AnalyticElement L) * u.coeff (k + 1) =
        (algebraMap L (AnalyticElement L) ((p : L)⁻¹) - (k : AnalyticElement L)) * u.coeff k :=
      fun k ↦ by
        have hk := congrArg (PowerSeries.coeff k) hode
        rw [← AnalyticElement.psShiftedAux_eq, AnalyticElement.coeff_psShiftedAux,
          PowerSeries.coeff_C_mul] at hk
        linear_combination hk
    have hnorm_pinv : ‖algebraMap L (AnalyticElement L) ((p : L)⁻¹)‖ = (p : ℝ) := by
      rw [norm_algebraMap', norm_inv, hpL_norm, inv_inv]
    have hstep_norm : ∀ k : ℕ, ‖algebraMap L (AnalyticElement L) ((p : L)⁻¹) -
        (k : AnalyticElement L)‖ = (p : ℝ) := fun k ↦ by
      have hk_le : ‖-(k : AnalyticElement L)‖ ≤ 1 := by
        rw [norm_neg]; exact IsUltrametricDist.norm_natCast_le_one _ k
      rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
        (by rw [hnorm_pinv]; exact (hk_le.trans_lt hp1).ne'), hnorm_pinv,
        max_eq_left (hk_le.trans hp1.le)]
    have hgrowth : ∀ k : ℕ, ‖u.coeff 0‖ * (p : ℝ) ^ k ≤ ‖u.coeff k‖ := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        have hk1_le : ‖((k + 1 : ℕ) : AnalyticElement L)‖ ≤ 1 :=
          IsUltrametricDist.norm_natCast_le_one _ (k + 1)
        have heq := congrArg norm (hrec k)
        rw [norm_mul, norm_mul, hstep_norm k] at heq
        calc ‖u.coeff 0‖ * (p : ℝ) ^ (k + 1)
            = (p : ℝ) * (‖u.coeff 0‖ * (p : ℝ) ^ k) := by rw [pow_succ]; ring
          _ ≤ (p : ℝ) * ‖u.coeff k‖ := mul_le_mul_of_nonneg_left ih hp_pos.le
          _ = ‖((k + 1 : ℕ) : AnalyticElement L)‖ * ‖u.coeff (k + 1)‖ := heq.symm
          _ ≤ 1 * ‖u.coeff (k + 1)‖ := mul_le_mul_of_nonneg_right hk1_le (norm_nonneg _)
          _ = ‖u.coeff (k + 1)‖ := one_mul _
    let r : ℝ := (p : ℝ)⁻¹
    have hr0 : 0 < r := inv_pos.mpr hp_pos
    have hr1 : r < 1 := inv_lt_one_of_one_lt₀ hp1
    have hlim := (PowerSeries.isRestricted_iff' r u).mp
      (PowerSeries.onOpenDisc_iff.mp hu_disc r hr0 hr1)
    have hge : ∀ k : ℕ, ‖u.coeff 0‖ ≤ ‖u.coeff k‖ * r ^ k := fun k ↦ by
      calc ‖u.coeff 0‖
          = ‖u.coeff 0‖ * (p : ℝ) ^ k * ((p : ℝ)⁻¹) ^ k := by
            rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hp_pos.ne', one_pow, mul_one]
        _ ≤ ‖u.coeff k‖ * r ^ k :=
            mul_le_mul_of_nonneg_right (hgrowth k) (pow_nonneg hr0.le k)
    exact hc0_pos.not_ge (ge_of_tendsto hlim (Eventually.of_forall hge))

/-- Unconditional regularity base case (`A = 0, B = 0`) of `mem_of_eulerDeriv_eq_mul_sub_mul`
in characteristic zero: every matrix $H \in M_{m \times n}(E_L)$ with $\delta H = 0$ is constant,
hence belongs to $M_{m \times n}(E_{0, L})$. -/
theorem mem_of_eulerDeriv_eq_zero {L : Type u}
    [NormedField L] [IsUltrametricDist L] [CompleteSpace L] [IsAlgClosed L] [CharZero L]
    {m n : ℕ} (H : Matrix (Fin m) (Fin n) (AnalyticElement L))
    (hH : H.map AnalyticElement.eulerDeriv = 0) :
    ∀ i : Fin m, ∀ j : Fin n, H i j ∈ DiscAnalyticElement L L := by
  intro i j
  rw [mem_discAnalyticElement_iff (fun _ : L ↦ rfl)]
  intro k hk
  have hderiv : AnalyticElement.eulerDeriv (H i j) = 0 := by
    simpa using congr_fun (congr_fun hH i) j
  have hc : (k : L) * (H i j).val.coeff k = 0 := by
    have h0 := congrArg (fun f : AnalyticElement L ↦ (AnalyticElement.toAmice f).coeff k) hderiv
    rw [AnalyticElement.toAmice_eulerDeriv, AmiceRing.coeff_eulerDeriv,
      AnalyticElement.toAmice_apply, AnalyticElement.toAmice_apply, AnalyticElement.val_zero,
      AmiceRing.coeff_zero] at h0
    exact h0
  simpa [AnalyticElement.toAmice_apply] using
    (mul_eq_zero.mp hc).resolve_left (Int.cast_ne_zero.mpr hk.ne)

/-- **Sharpness of nilpotency in `mem_of_eulerDeriv_eq_mul_sub_mul`**: for $A = (-1) \in
M_1(E_{0, L})$ and $B = 0 \in M_1(E_{0, L})$, both systems admit invertible generic-disc
solutions ($U_A(X) = ((1 + X)^{-1})$ and $U_B(X) = I_1$), $B(0)^1 = 0$, and $H(Z) = (Z^{-1}) \in
M_1(E_L)$ satisfies $\delta H = A H - H B$, yet $A(0)^1 = -1 \ne 0$ and $Z^{-1} \notin E_{0, L}$. -/
theorem not_mem_discAnalyticElement_inv_X_of_eulerDeriv_neg_one {L : Type u}
    [NormedField L] [IsUltrametricDist L] [CompleteSpace L] [IsAlgClosed L] :
    let A : Matrix (Fin 1) (Fin 1) (DiscAnalyticElement L L) :=
      Matrix.of fun _ _ ↦ algebraMap L (DiscAnalyticElement L L) (-1)
    let B : Matrix (Fin 1) (Fin 1) (DiscAnalyticElement L L) := 0
    let H : Matrix (Fin 1) (Fin 1) (AnalyticElement L) :=
      Matrix.of fun _ _ ↦ AnalyticElement.ofRatFunc RatFunc.X⁻¹
    (B.map (fun g ↦ (g : AnalyticElement L).val.coeff 0)) ^ 1 = 0 ∧
      AnalyticElement.HasGenericDiscSolution (A.map Subtype.val) ∧
      AnalyticElement.HasGenericDiscSolution (B.map Subtype.val) ∧
      H.map AnalyticElement.eulerDeriv = A.map Subtype.val * H - H * B.map Subtype.val ∧
      H 0 0 ∉ DiscAnalyticElement L L := by
  intro A B H
  have hz_coeff : ∀ n : ℤ,
      (AnalyticElement.ofRatFunc (RatFunc.X : RatFunc L)).val.coeff n =
        if n = 1 then 1 else 0 := fun n ↦ by
    change (AmiceRing.ofRatFunc (RatFunc.X : RatFunc L)).coeff n = _
    rw [← RatFunc.algebraMap_X, AmiceRing.ofRatFunc_algebraMap, AmiceRing.coeff_ofPolynomial]
    split_ifs with hn h1 h1
    · obtain rfl : n = 1 := h1; simp
    · have hne : n.toNat ≠ 1 := fun h ↦ h1 (by omega)
      simp [Polynomial.coeff_X, hne]
    · omega
    · rfl
  have hprod : AnalyticElement.ofRatFunc (RatFunc.X : RatFunc L) *
      AnalyticElement.ofRatFunc (RatFunc.X⁻¹ : RatFunc L) = 1 := by
    rw [← map_mul, mul_inv_cancel₀ RatFunc.X_ne_zero, map_one]
  refine ⟨by simp [B], ?_, (hasGenericDiscSolution_zero (L := L) (n := 1)).1, ?_, ?_⟩
  · let oneAddX : (AnalyticElement L)⟦X⟧ := 1 + PowerSeries.X
    let invOneAddX : (AnalyticElement L)⟦X⟧ := PowerSeries.mk fun k ↦ (-1 : AnalyticElement L) ^ k
    have hmul1 : oneAddX * invOneAddX = 1 := by
      refine PowerSeries.ext fun k ↦ ?_
      rw [PowerSeries.coeff_one]
      cases k with
      | zero => simp [oneAddX, invOneAddX]
      | succ k =>
        dsimp only [oneAddX]
        rw [add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul,
          ite_eq_right_iff.mpr fun h ↦ (Nat.succ_ne_zero k h).elim]
        simp [invOneAddX, pow_succ, mul_neg, mul_one]
    have hmul2 : invOneAddX * oneAddX = 1 := mul_comm invOneAddX oneAddX ▸ hmul1
    have hdisc_pos : oneAddX.OnOpenDisc 1 :=
      PowerSeries.onOpenDisc_one.add PowerSeries.onOpenDisc_X
    have hdisc_inv : invOneAddX.OnOpenDisc 1 := by
      rw [PowerSeries.onOpenDisc_iff]
      intro r hr0 hr1
      rw [PowerSeries.isRestricted_iff']
      refine squeeze_zero (fun k ↦ by positivity) (fun k ↦ ?_)
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1)
      simp [invOneAddX]
    let uPos : PowerSeries.OnOpenDisc.subring (AnalyticElement L) 1 :=
      ⟨invOneAddX, PowerSeries.OnOpenDisc.mem_subring.mpr hdisc_inv⟩
    let uNeg : PowerSeries.OnOpenDisc.subring (AnalyticElement L) 1 :=
      ⟨oneAddX, PowerSeries.OnOpenDisc.mem_subring.mpr hdisc_pos⟩
    let Upos : Matrix (Fin 1) (Fin 1) (PowerSeries.OnOpenDisc.subring (AnalyticElement L) 1) :=
      Matrix.of fun _ _ ↦ uPos
    let Uneg : Matrix (Fin 1) (Fin 1) (PowerSeries.OnOpenDisc.subring (AnalyticElement L) 1) :=
      Matrix.of fun _ _ ↦ uNeg
    have hU1 : Upos * Uneg = 1 := Matrix.ext fun i j ↦ by
      fin_cases i; fin_cases j
      simp only [Upos, Uneg, Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply,
        Matrix.one_apply_eq]
      exact Subtype.ext hmul2
    have hU2 : Uneg * Upos = 1 := Matrix.ext fun i j ↦ by
      fin_cases i; fin_cases j
      simp only [Upos, Uneg, Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply,
        Matrix.one_apply_eq]
      exact Subtype.ext hmul1
    refine ⟨⟨Upos, Uneg, hU1, hU2⟩, Matrix.ext fun i j ↦ ?_⟩
    fin_cases i; fin_cases j
    apply Subtype.ext
    simp only [Upos, A, Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply,
      Subring.coe_mul, AnalyticElement.coe_genericDiscEulerDeriv]
    have hgdA : (AnalyticElement.genericDiscHom
        (algebraMap L (AnalyticElement L) (-1)) : (AnalyticElement L)⟦X⟧) = -1 := by
      ext k
      rw [AnalyticElement.coeff_genericDiscHom, AnalyticElement.scaledHasse_algebraMap]
      cases k <;> simp
    have hcid : oneAddX = 1 + PowerSeries.X := rfl
    have hderiv_prod := congrArg PowerSeries.derivative hmul1
    rw [Derivation.leibniz, hcid, map_add, PowerSeries.derivative_one, PowerSeries.derivative_X,
      zero_add, smul_eq_mul, smul_eq_mul, mul_one] at hderiv_prod
    change (1 + PowerSeries.X) * PowerSeries.derivative invOneAddX =
      (AnalyticElement.genericDiscHom
        (algebraMap L (AnalyticElement L) (-1)) : (AnalyticElement L)⟦X⟧) * invOneAddX
    rw [hgdA]
    linear_combination hderiv_prod
  · refine Matrix.ext fun i j ↦ ?_
    fin_cases i; fin_cases j
    simp only [H, A, B, Matrix.map_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one,
      Matrix.of_apply, Matrix.zero_apply, ZeroMemClass.coe_zero, mul_zero, sub_zero]
    have hXne : (AnalyticElement.ofRatFunc (RatFunc.X : RatFunc L)) ≠ 0 := by
      rw [ne_eq, map_eq_zero]; exact RatFunc.X_ne_zero
    have hderX : AnalyticElement.eulerDeriv
        (AnalyticElement.ofRatFunc (RatFunc.X : RatFunc L)) =
        AnalyticElement.ofRatFunc (RatFunc.X : RatFunc L) := by
      refine AnalyticElement.ext (AmiceRing.ext fun m ↦ ?_)
      rw [← AnalyticElement.toAmice_apply, AnalyticElement.toAmice_eulerDeriv,
        AmiceRing.coeff_eulerDeriv, AnalyticElement.toAmice_apply, hz_coeff m]
      split_ifs with hm <;> simp [hm]
    have hder1 := congrArg AnalyticElement.eulerDeriv hprod
    rw [Derivation.leibniz, hderX, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at hder1
    apply mul_left_cancel₀ hXne
    have hmap_neg : (algebraMap L (DiscAnalyticElement L L) (-1) : AnalyticElement L) = -1 := by
      simp
    rw [hmap_neg]
    linear_combination hder1
  · intro hmem
    let zE0 : DiscAnalyticElement L L :=
      ⟨AnalyticElement.ofRatFunc RatFunc.X,
        Subalgebra.le_topologicalClosure _
          ⟨RatFunc.X, ⟨Polynomial.X, 1, fun _ _ ↦ by simp, by simp⟩, rfl⟩⟩
    have hmul_E0 : zE0 * ⟨H 0 0, hmem⟩ = 1 := Subtype.ext hprod
    have hcc := congrArg
      (fun g : DiscAnalyticElement L L ↦
        PowerSeries.constantCoeff (DiscAnalyticElement.toPowerSeries (fun _ : L ↦ rfl) g))
      hmul_E0
    rw [map_mul, map_one, map_mul, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      DiscAnalyticElement.coeff_toPowerSeries] at hcc
    change (AnalyticElement.ofRatFunc (RatFunc.X : RatFunc L)).val.coeff 0 * _ = 1 at hcc
    rw [hz_coeff 0] at hcc
    simp at hcc

end DiscAnalyticElement

end LaurentSeries
