module

public import PaperLib.NumberTheory.Kloosterman.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import PaperLib.NumberTheory.ExponentialSum.ArtinSchreierBound
import PaperLib.NumberTheory.ExponentialSum.KummerCover
import PaperLib.NumberTheory.ExponentialSum.MonicLSeries
import PaperLib.NumberTheory.FunctionField.ZetaSeries
import PaperLib.NumberTheory.Kloosterman.WeilBound.SharpBound
import Mathlib.RingTheory.Trace.Basic
import TauCeti.FieldTheory.FunctionField.Place.Extension.Galois
import TauCeti.FieldTheory.FunctionField.Place.Extension.Independence
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Residue
import TauCeti.FieldTheory.Kummer.Cyclic
import TauCeti.NumberTheory.GaussSum.Basic
import TauCeti.NumberTheory.LegendreSymbol.AddCharacter
import TauCeti.NumberTheory.MulChar.Real
import TauCeti.RingTheory.Polynomial.Resultant.AdjoinRoot
import TauCeti.RingTheory.Valuation.Discrete.PowerSubSelf

/-!
# Weil's Sharp Bound for Multiplicatively Twisted Kloosterman Sums over Finite Fields

This module proves Weil's sharp bound
$$
  \|K(\psi, \chi; a, b)\| \le 2\sqrt{|F|}
$$
for multiplicatively twisted Kloosterman sums over an arbitrary finite field $F$, for every
nontrivial additive character $\psi : F \to \mathbb{C}^\times$ ($\psi \ne 1$), every multiplicative
character $\chi : F \to \mathbb{C}$, and all parameters $(a, b) \neq (0, 0)$ in $F \times F$, under
standard Lean axioms.

- When $\chi = 1$, the estimate reduces to `AddChar.norm_kloostermanSum_le_two_mul_sqrt_card`.
- When $a = 0$ or $b = 0$ with $\chi \ne 1$, $K(\psi, \chi; a, b)$ reduces to a rotated Gauss sum
  of modulus $\sqrt{|F|} \le 2\sqrt{|F|}$.
- When $\chi \ne 1$ and $a, b \ne 0$, setting $d = \mathrm{orderOf}(\chi) \ge 2$, the pure Kummer
  cover $K = F(X)[Y]/(Y^d - X)$ and Artin–Schreier cover $E = K[Z]/(Z^p - Z - c(a X + b X^{-1}))$
  factor `artinSchreierFieldLSeries p SfK fK 1` into `artinSchreierFieldLSeries p SfF fF 1` times
  $\prod_{j = 1}^{d - 1} L_{\chi^j, \psi}(a, b; T)$ over $S_F = \{P_\infty, P_0\}$. Since each
  twisted $L$-series is a polynomial of degree at most $2$ with linear coefficient
  $K(\psi, \chi^j; a, b)$, the curve Riemann hypothesis for $E / F$ gives
  $\|K(\psi, \chi; a, b)\| \le 2\sqrt{|F|}$.

## Main declarations

- `AddChar.norm_mulCharKloostermanSum_le_two_mul_sqrt_card`: Weil's $2\sqrt{|F|}$ bound for
  `AddChar.mulCharKloostermanSum`.
- `AddChar.witness_zmod_five_mulCharKloostermanSum_bound`: active non-degenerate witness over
  `ZMod 5` with nontrivial $\chi$, $\psi$, $a = 1$, $b \ne 0$, and $K(\psi, \chi; 1, b) \ne 0$.
- `AddChar.sharpness_mulCharKloostermanSum_zero_zero_zmod_eleven`: sharpness witness at
  $(a, b) = (0, 0)$ over `ZMod 11`, where $\|K(\psi_{11}, \mathbf{1}; 0, 0)\| = 10 > 2\sqrt{11}$.
- `AddChar.sharpness_mulCharKloostermanSum_one_left_zmod_eleven`: sharpness witness at $\psi = 1$
  over `ZMod 11`, where $\|K(1, \mathbf{1}; 1, 1)\| = 10 > 2\sqrt{11}$.

## References

* David Covert, Derrick Hart, Alex Iosevich, Ignacio Uriarte-Tuero, *An analog of the
  Furstenberg-Katznelson-Weiss theorem on triangles in sets of positive density in finite field
  geometries*, arXiv:0804.4894 (2008) (source licensed under CC BY 3.0).
-/

public section

namespace AddChar

open Polynomial Finset ExponentialSum TauCeti
open scoped BigOperators IntermediateField PowerSeries

section TwistedLPoly

variable {F : Type*} [Field F]

private noncomputable def twistedKloostWeight (χ : MulChar F ℂ) (ψ : AddChar F ℂ) (a b : F)
    (h : F[X]) : ℂ :=
  let _ := Classical.decEq F
  if h.coeff 0 = 0 then 0
  else χ ((-1 : F) ^ h.natDegree * h.coeff 0) *
    (ψ (a * (-h.nextCoeff) + b * (-(h.coeff 1) * (h.coeff 0)⁻¹)) : ℂ)

private lemma twistedKloostWeight_def [DecidableEq F] (χ : MulChar F ℂ) (ψ : AddChar F ℂ)
    (a b : F) (h : F[X]) :
    twistedKloostWeight χ ψ a b h =
      if h.coeff 0 = 0 then 0
      else χ ((-1 : F) ^ h.natDegree * h.coeff 0) *
        (ψ (a * (-h.nextCoeff) + b * (-(h.coeff 1) * (h.coeff 0)⁻¹)) : ℂ) := by
  classical dsimp only [twistedKloostWeight]; split_ifs <;> rfl

private lemma coeff_mul_one_eq (h₁ h₂ : F[X]) :
    (h₁ * h₂).coeff 1 = h₁.coeff 0 * h₂.coeff 1 + h₁.coeff 1 * h₂.coeff 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ]; simp

private lemma twistedKloostWeight_one (χ : MulChar F ℂ) (ψ : AddChar F ℂ) (a b : F) :
    twistedKloostWeight χ ψ a b 1 = 1 := by
  classical simp [twistedKloostWeight, nextCoeff, coeff_one]

private lemma twistedKloostWeight_mul (χ : MulChar F ℂ) (ψ : AddChar F ℂ) (a b : F)
    {h₁ h₂ : F[X]} (hm₁ : h₁.Monic) (hm₂ : h₂.Monic) :
    twistedKloostWeight χ ψ a b (h₁ * h₂) =
      twistedKloostWeight χ ψ a b h₁ * twistedKloostWeight χ ψ a b h₂ := by
  classical
  simp only [twistedKloostWeight_def, mul_coeff_zero, mul_eq_zero]
  by_cases h01 : h₁.coeff 0 = 0
  · simp [h01]
  · by_cases h02 : h₂.coeff 0 = 0
    · simp [h02]
    · simp only [h01, h02, or_self, ↓reduceIte, hm₁.natDegree_mul hm₂, pow_add,
        hm₁.nextCoeff_mul hm₂, coeff_mul_one_eq]
      have h1 : (-1 : F) ^ h₁.natDegree * (-1 : F) ^ h₂.natDegree * (h₁.coeff 0 * h₂.coeff 0) =
          ((-1 : F) ^ h₁.natDegree * h₁.coeff 0) * ((-1 : F) ^ h₂.natDegree * h₂.coeff 0) := by
        ring
      have h2 : a * -(h₁.nextCoeff + h₂.nextCoeff) +
          b * (-(h₁.coeff 0 * h₂.coeff 1 + h₁.coeff 1 * h₂.coeff 0) *
            (h₁.coeff 0 * h₂.coeff 0)⁻¹) =
          (a * (-h₁.nextCoeff) + b * (-(h₁.coeff 1) * (h₁.coeff 0)⁻¹)) +
          (a * (-h₂.nextCoeff) + b * (-(h₂.coeff 1) * (h₂.coeff 0)⁻¹)) := by
        field_simp [h01, h02]; ring
      rw [h1, map_mul, h2, AddChar.map_add_eq_mul]; ring

private def finSplitOne {n : ℕ} (j : Fin n) :
    F × ({i : Fin n // i ≠ j} → F) ≃ (Fin n → F) where
  toFun p i := if h : i = j then p.1 else p.2 ⟨i, h⟩
  invFun c := (c j, fun i ↦ c i.val)
  left_inv p := Prod.ext (by simp) (funext fun ⟨i, hi⟩ ↦ by simp [hi])
  right_inv c := funext fun i ↦ by dsimp only; split_ifs with h <;> [rw [h]; rfl]

private lemma mkMonic_finSplitOne {n : ℕ} (j : Fin n) (x : F) (r : {i : Fin n // i ≠ j} → F) :
    mkMonic n (finSplitOne j (x, r)) = mkMonic n (finSplitOne j (0, r)) + C x * X ^ j.val := by
  ext k; rw [coeff_add, coeff_mkMonic, coeff_mkMonic, coeff_C_mul_X_pow]
  by_cases hkn : k < n
  · simp only [hkn, ↓reduceDIte, finSplitOne, Equiv.coe_fn_mk]
    by_cases hkj : k = j.val
    · subst hkj; simp
    · simp [hkj, show (⟨k, hkn⟩ : Fin n) ≠ j from fun h ↦ hkj (congrArg Fin.val h)]
  · simp [hkn, show k ≠ j.val by omega]

variable [Fintype F]

private lemma coeff_one_monicLSeries_twisted [Fintype Fˣ] (χ : MulChar F ℂ) (ψ : AddChar F ℂ)
    (a b : F) :
    PowerSeries.coeff 1 (monicLSeries (twistedKloostWeight χ ψ a b)) =
      mulCharKloostermanSum ψ χ a b := by
  classical
  rw [coeff_monicLSeries, monicPolys_one,
    sum_image fun _ _ _ _ h ↦ by simpa using congrArg (fun g : F[X] ↦ g.coeff 0) h,
    Fintype.sum_eq_zero_add_sum_units (fun x : F ↦ twistedKloostWeight χ ψ a b (X - C x))]
  have h0 : twistedKloostWeight χ ψ a b (X - C (0 : F)) = 0 := by
    rw [twistedKloostWeight_def]; simp
  rw [h0, zero_add, mulCharKloostermanSum_def]
  refine sum_congr rfl fun u _ ↦ ?_
  have hnx : (-(u : F)) ≠ 0 := neg_ne_zero.mpr u.ne_zero
  have hnext : (X - C (u : F) : F[X]).nextCoeff = -(u : F) := by
    rw [nextCoeff_of_natDegree_pos (by simp), natDegree_X_sub_C]; simp
  rw [twistedKloostWeight_def]
  simp only [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, hnx, ↓reduceIte,
    natDegree_X_sub_C, pow_one, neg_mul, one_mul, neg_neg, hnext, coeff_X_one, coeff_C_succ,
    sub_zero, inv_neg, mul_neg]
  rw [Units.val_inv_eq_inv_val]

private lemma coeff_monicLSeries_twisted_eq_zero (χ : MulChar F ℂ) {ψ : AddChar F ℂ}
    (hψ : ψ ≠ 1) {a : F} (ha : a ≠ 0) (b : F) {n : ℕ} (hn : 3 ≤ n) :
    PowerSeries.coeff n (monicLSeries (twistedKloostWeight χ ψ a b)) = 0 := by
  classical
  have hnpos : 0 < n := by omega
  set j : Fin n := ⟨n - 1, by omega⟩
  rw [coeff_monicLSeries, monicPolys_eq_image_mkMonic,
    sum_image (fun _ _ _ _ h ↦ mkMonic_injective n h),
    ← Equiv.sum_comp (finSplitOne j), Fintype.sum_prod_type_right]
  refine sum_eq_zero fun r _ ↦ ?_
  set base : F[X] := mkMonic n (finSplitOne j (0, r))
  have hc_eq : ∀ k : ℕ, k ≠ j.val → ∀ x : F,
      (mkMonic n (finSplitOne j (x, r))).coeff k = base.coeff k := fun k hk x ↦ by
    rw [mkMonic_finSplitOne, coeff_add, coeff_C_mul_X_pow]; simp [hk]; rfl
  have hc0 : ∀ x, (mkMonic n (finSplitOne j (x, r))).coeff 0 = base.coeff 0 :=
    hc_eq 0 (by dsimp [j]; omega)
  have hc1 : ∀ x, (mkMonic n (finSplitOne j (x, r))).coeff 1 = base.coeff 1 :=
    hc_eq 1 (by dsimp [j]; omega)
  have hcnext : ∀ x, (mkMonic n (finSplitOne j (x, r))).nextCoeff = x := fun x ↦ by
    rw [nextCoeff_of_natDegree_pos (by rw [mkMonic_natDegree]; exact hnpos),
      mkMonic_natDegree, coeff_mkMonic]
    simp [show n - 1 < n by omega, j, finSplitOne]
  by_cases hb0 : base.coeff 0 = 0
  · exact sum_eq_zero fun x _ ↦ by rw [twistedKloostWeight_def, hc0, hb0]; simp
  · set pref : ℂ := χ ((-1 : F) ^ n * base.coeff 0) *
      (ψ (b * (-base.coeff 1 * (base.coeff 0)⁻¹)) : ℂ)
    have hsum : (∑ x : F, twistedKloostWeight χ ψ a b (mkMonic n (finSplitOne j (x, r)))) =
        pref * ∑ x : F, (ψ ((-a) * x) : ℂ) := by
      rw [mul_sum]; refine sum_congr rfl fun x _ ↦ ?_
      rw [twistedKloostWeight_def, hc0, ite_eq_right hb0, mkMonic_natDegree, hc1, hcnext,
        AddChar.map_add_eq_mul, show a * -x = (-a) * x by ring]
      ring
    have hne : ψ.mulShift (-a) ≠ 1 := fun h1 ↦ hψ <| by
      ext y; have hy := DFunLike.congr_fun h1 ((-a)⁻¹ * y)
      rw [AddChar.mulShift_apply, ← mul_assoc, mul_inv_cancel₀ (neg_ne_zero.mpr ha), one_mul] at hy
      exact hy
    have hzero : ∑ x : F, (ψ ((-a) * x) : ℂ) = 0 := by
      simpa [AddChar.mulShift_apply] using AddChar.sum_eq_zero_of_ne_one hne
    rw [hsum, hzero, mul_zero]

private noncomputable def twistedKloostLPoly (χ : MulChar F ℂ) (ψ : AddChar F ℂ) (a b : F) :
    ℂ[X] :=
  ∑ i ∈ range 3, monomial i (PowerSeries.coeff i (monicLSeries (twistedKloostWeight χ ψ a b)))

private lemma coeff_twistedKloostLPoly (χ : MulChar F ℂ) (ψ : AddChar F ℂ) (a b : F) (k : ℕ) :
    (twistedKloostLPoly χ ψ a b).coeff k =
      if k ≤ 2 then PowerSeries.coeff k (monicLSeries (twistedKloostWeight χ ψ a b)) else 0 := by
  simp only [twistedKloostLPoly, finsetSum_coeff, coeff_monomial_apply, sum_ite_eq, mem_range]
  split_ifs with h1 h2 <;> first | rfl | omega

private lemma natDegree_twistedKloostLPoly_le (χ : MulChar F ℂ) (ψ : AddChar F ℂ) (a b : F) :
    (twistedKloostLPoly χ ψ a b).natDegree ≤ 2 :=
  natDegree_le_iff_coeff_eq_zero.mpr fun _ hk ↦ by
    rw [coeff_twistedKloostLPoly, ite_eq_right (by omega)]

private lemma coeff_zero_twistedKloostLPoly (χ : MulChar F ℂ) (ψ : AddChar F ℂ) (a b : F) :
    (twistedKloostLPoly χ ψ a b).coeff 0 = 1 := by
  rw [coeff_twistedKloostLPoly, ite_eq_left (by omega), coeff_zero_monicLSeries,
    twistedKloostWeight_one]

private lemma coe_twistedKloostLPoly_eq (χ : MulChar F ℂ) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    {a : F} (ha : a ≠ 0) (b : F) :
    ((twistedKloostLPoly χ ψ a b : ℂ[X]) : PowerSeries ℂ) =
      monicLSeries (twistedKloostWeight χ ψ a b) := by
  ext n; rw [coeff_coe, coeff_twistedKloostLPoly]
  split_ifs with hle
  · rfl
  · exact (coeff_monicLSeries_twisted_eq_zero χ hψ ha b (by omega)).symm

end TwistedLPoly

section KummerTraceBridge

private lemma norm_residue_X_adicOfIrreducible {F : Type*} [Field F] {q : F[X]} (hqm : q.Monic)
    (hqi : Irreducible q)
    (hmem : (RatFunc.X : RatFunc F) ∈ (Place.adicOfIrreducible hqi).integers) :
    Algebra.norm F (IsLocalRing.residue (Place.adicOfIrreducible hqi).integers ⟨_, hmem⟩) =
      (-1 : F) ^ q.natDegree * q.coeff 0 := by
  revert hmem; rw [Place.adicOfIrreducible_def hqi]; intro hmem
  set P := Place.ofPrime F (RatFunc F) (IsDedekindDomain.HeightOneSpectrum.ofIrreducible hqi)
  rw [show IsLocalRing.residue P.integers ⟨_, hmem⟩ = algebraMap F[X] P.ResidueField X by
      rw [Place.algebraMap_residueField]; congr 1,
    ← Place.quotientAlgEquivResidueFieldOfPrime_mk, Algebra.norm_eq_of_algEquiv,
    ← Ideal.quotientEquivAlgOfEq_mk F
      (IsDedekindDomain.HeightOneSpectrum.ofIrreducible_asIdeal hqi).symm,
    Algebra.norm_eq_of_algEquiv]
  change Algebra.norm F (AdjoinRoot.mk q X) = (-1 : F) ^ q.natDegree * q.coeff 0
  have _ : Fact (Irreducible q) := ⟨hqi⟩
  have hfr : Module.finrank F (AdjoinRoot q) = q.natDegree := by
    rw [(AdjoinRoot.powerBasis hqi.ne_zero).finrank, AdjoinRoot.powerBasis_dim hqi.ne_zero]
  rw [show AdjoinRoot.mk q X =
        algebraMap F (AdjoinRoot q) (-1) * (AdjoinRoot.of q 0 - AdjoinRoot.root q) by
      rw [AdjoinRoot.mk_X, map_zero, zero_sub, map_neg, map_one]; ring,
    map_mul, Algebra.norm_algebraMap, hfr, AdjoinRoot.norm_algebraMap_sub_root hqm 0,
    coeff_zero_eq_eval_zero]

private lemma artinSchreierFieldTraceSum_eq_sum_filter {F L : Type*} [Field F] [Finite F]
    [Field L] [Algebra F L] (hL : IsFunctionField F L) (p : ℕ) [Fact p.Prime] [CharP F p]
    [DecidableEq (Place F L)] (S : Finset (Place F L)) (x : L) {n : ℕ} (hn : 0 < n) :
    artinSchreierFieldTraceSum p S x 1 n =
      ∑ P ∈ (Place.finite_setOf_degree_le hL n).toFinset.filter (· ∉ S),
        if P.degree ∣ n then
          (P.degree : ℂ) * (FiniteField.traceAddChar p F (placeFieldTraceEval P x)) ^
            (n / P.degree) else 0 := by
  classical
  have h_one_val : (1 : ZMod p).val = 1 := by
    have _ : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩; exact ZMod.val_one p
  set Sdeg := (Place.finite_setOf_degree_le hL n).toFinset
  have hsupp : (Function.support fun P : Place F L ↦
      if P ∉ S ∧ P.degree ∣ n then
        (P.degree : ℂ) * (FiniteField.traceAddChar p F (placeFieldTraceEval P x)) ^
          ((1 : ZMod p).val * (n / P.degree)) else 0) ⊆ (Sdeg : Set (Place F L)) := by
    intro P hP
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hP
    exact mem_coe.mpr ((Set.Finite.mem_toFinset _).mpr (Nat.le_of_dvd hn hP.1.2))
  rw [artinSchreierFieldTraceSum_def, finsum_eq_sum_of_support_subset _ hsupp,
    ← sum_filter_add_sum_filter_not Sdeg (· ∉ S)]
  have hz : (∑ P ∈ Sdeg.filter (fun P ↦ ¬ P ∉ S),
      if P ∉ S ∧ P.degree ∣ n then
        (P.degree : ℂ) * (FiniteField.traceAddChar p F (placeFieldTraceEval P x)) ^
          ((1 : ZMod p).val * (n / P.degree)) else 0) = 0 :=
    sum_eq_zero fun P hP ↦ by simp [(mem_filter.mp hP).2]
  rw [hz, add_zero]
  exact sum_congr rfl fun P hP ↦ by simp [(mem_filter.mp hP).2, h_one_val]

variable {F : Type*} [Field F] [Fintype F]

private lemma kummer_ramificationIdx_not_dvd_char {d : ℕ}
    (hd_pos : 0 < d) (hd : d ∣ Fintype.card F - 1)
    [Fact (Irreducible (X ^ d - C (ratFuncKummerElement F 1 0) : (RatFunc F)[X]))]
    (Q : Place F (AdjoinRoot (X ^ d - C (ratFuncKummerElement F 1 0) : (RatFunc F)[X]))) :
    ¬ ringChar F ∣ Q.ramificationIdx (RatFunc F) := by
  set u := ratFuncKummerElement F 1 0
  let K := AdjoinRoot (X ^ d - C u : (RatFunc F)[X])
  set y : K := AdjoinRoot.root (X ^ d - C u : (RatFunc F)[X])
  have _ : NeZero d := ⟨hd_pos.ne'⟩
  have hmon : (X ^ d - C u : (RatFunc F)[X]).Monic := monic_X_pow_sub_C u hd_pos.ne'
  have hy_pow : y ^ d = algebraMap (RatFunc F) K u := by
    have h0 := AdjoinRoot.eval₂_root (X ^ d - C u : (RatFunc F)[X])
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] at h0; exact sub_eq_zero.mp h0
  have hgen : (RatFunc F)⟮y⟯ = ⊤ := IntermediateField.adjoin_root_eq_top _
  have _ : FiniteDimensional (RatFunc F) K := (AdjoinRoot.powerBasis hmon.ne_zero).finite
  have hfin : Module.finrank (RatFunc F) K = d := by
    rw [(AdjoinRoot.powerBasis hmon.ne_zero).finrank, AdjoinRoot.powerBasis_dim hmon.ne_zero,
      natDegree_X_pow_sub_C]
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_of_dvd_card_sub_one (F := F) hd_pos hd
  have hζ_rf : IsPrimitiveRoot (algebraMap F (RatFunc F) ζ) d :=
    hζ.map_of_injective (algebraMap F (RatFunc F)).injective
  have _ : IsGalois (RatFunc F) K := isGalois_of_pow_eq_of_adjoin_eq_top hζ_rf hy_pow hgen
  have hfund := Place.ncard_mul_ramificationIdx_mul_relativeDegree_eq_finrank
    (k := F) (F := RatFunc F) Q
  have hedvd : Q.ramificationIdx (RatFunc F) ∣ d := by
    have h1 : Q.ramificationIdx (RatFunc F) ∣ Module.finrank (RatFunc F) K := by
      rw [← hfund]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    rwa [hfin] at h1
  intro hpe
  exact natCast_ne_zero_of_dvd_card_sub_one hd ((ringChar.spec F d).mpr (hpe.trans hedvd))

private lemma artinSchreierFieldTraceSum_ratFunc_eq (p : ℕ) [Fact p.Prime] [CharP F p]
    (c a b : F) {n : ℕ} (hn : 0 < n) :
    let _ := Classical.decEq (Place F (RatFunc F))
    let Pinf : Place F (RatFunc F) := Place.infty F
    let P0 : Place F (RatFunc F) := Place.adicOfIrreducible (irreducible_X (R := F))
    let SfF : Finset (Place F (RatFunc F)) := {Pinf, P0}
    let fF : RatFunc F := RatFunc.C (c * a) * RatFunc.X + RatFunc.C (c * b) * RatFunc.X⁻¹
    artinSchreierFieldTraceSum p SfF fF 1 n =
      monicTraceSum (twistedKloostWeight 1 ((FiniteField.traceAddChar p F).mulShift c) a b) n := by
  classical
  intro hdec Pinf P0 SfF fF
  let hF : IsFunctionField F (RatFunc F) := IsFunctionField.ratFunc F
  let _ : DecidableEq (Place F (RatFunc F)) := hdec
  set ψ := (FiniteField.traceAddChar p F).mulShift c
  have hfF_scale : fF = algebraMap F (RatFunc F) c *
      (RatFunc.C a * RatFunc.X + RatFunc.C b * RatFunc.X⁻¹) := by
    change RatFunc.C (c * a) * RatFunc.X + RatFunc.C (c * b) * RatFunc.X⁻¹ =
      RatFunc.C c * (RatFunc.C a * RatFunc.X + RatFunc.C b * RatFunc.X⁻¹)
    simp only [map_mul]; ring
  rw [artinSchreierFieldTraceSum_eq_sum_filter hF p SfF fF hn, monicTraceSum_def]
  set T_F := (Place.finite_setOf_degree_le hF n).toFinset.filter (· ∉ SfF)
  let toPoly : Place F (RatFunc F) → F[X] := fun P ↦
    match (Place.ratFuncEquivMonicIrreducible F).symm P with
    | none => 0 | some q => q.val
  have htoPoly : ∀ P : Place F (RatFunc F), P ∉ SfF →
      ∃ (q : F[X]) (_ : q.Monic) (hqi : Irreducible q),
        toPoly P = q ∧ P = Place.adicOfIrreducible hqi := fun P hP ↦ by
    have hne : P ≠ Pinf := fun h ↦ hP (by simp [SfF, h])
    rcases hopt : (Place.ratFuncEquivMonicIrreducible F).symm P with _ | ⟨q, hqm, hqi⟩
    · have := congrArg (Place.ratFuncEquivMonicIrreducible F) hopt
      rw [Equiv.apply_symm_apply, Place.ratFuncEquivMonicIrreducible_none] at this
      exact absurd this hne
    · have := congrArg (Place.ratFuncEquivMonicIrreducible F) hopt
      rw [Equiv.apply_symm_apply, Place.ratFuncEquivMonicIrreducible_some] at this
      exact ⟨q, hqm, hqi, by simp [toPoly, hopt], this⟩
  rw [← sum_fiberwise_of_maps_to (t := monicIrredsLe F n) (g := toPoly) fun P hP ↦ by
      obtain ⟨hPdeg, hPnot⟩ := mem_filter.mp hP
      obtain ⟨q, hqm, hqi, hto, hPeq⟩ := htoPoly P hPnot
      rw [hto, mem_monicIrredsLe]
      exact ⟨hqm, hqi, by
        rw [← Place.degree_adicOfIrreducible hqi, ← hPeq]
        exact (Set.Finite.mem_toFinset _).mp hPdeg⟩]
  refine sum_congr rfl fun q hq ↦ ?_
  obtain ⟨hqm, hqi, hqle⟩ := mem_monicIrredsLe.mp hq
  set P := Place.adicOfIrreducible hqi
  have hP_deg : P.degree = q.natDegree := Place.degree_adicOfIrreducible hqi
  have hq_pos : 0 < q.natDegree := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hqi)
  by_cases hq0 : q.coeff 0 = 0
  · have hqX : q = X := by
      have hXdvd : (X : F[X]) ∣ q := by
        simpa only [map_zero, sub_zero] using
          dvd_iff_isRoot.mpr (show q.IsRoot 0 by rwa [IsRoot, ← coeff_zero_eq_eval_zero])
      exact eq_of_monic_of_associated hqm monic_X ((irreducible_X.associated_of_dvd hqi hXdvd).symm)
    have hP0 : P = P0 := by subst hqX; rfl
    have hempty : T_F.filter (fun P' ↦ toPoly P' = q) = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro P' hP'
      obtain ⟨hP'T, hto⟩ := mem_filter.mp hP'
      have hP'not : P' ∉ SfF := (mem_filter.mp hP'T).2
      obtain ⟨q', _, hqi', hto', hP'eq⟩ := htoPoly P' hP'not
      have hqq : q' = q := hto'.symm.trans hto; subst hqq
      have hP'0 : Place.adicOfIrreducible hqi' = P0 := hP0
      exact hP'not (by rw [hP'eq, hP'0]; simp [SfF])
    have hw0 : twistedKloostWeight 1 ψ a b q = 0 := by rw [twistedKloostWeight_def, ite_eq_left hq0]
    rw [hempty, sum_empty]
    by_cases hqn : q.natDegree ∣ n
    · simp [hqn, hw0, zero_pow (Nat.div_pos (Nat.le_of_dvd hn hqn) hq_pos).ne']
    · simp [hqn]
  · have hPgood : P ∉ SfF := by
      simp only [SfF, mem_insert, mem_singleton, not_or]
      refine ⟨Place.adicOfIrreducible_ne_infty hqi, fun h0 ↦ ?_⟩
      have hass := (Place.adicOfIrreducible_eq_adicOfIrreducible_iff hqi irreducible_X).mp h0
      exact hq0 (by simp [eq_of_monic_of_associated hqm monic_X hass])
    have hsing : T_F.filter (fun P' ↦ toPoly P' = q) = {P} := by
      ext P'; simp only [mem_filter, mem_singleton, T_F, Set.Finite.mem_toFinset]
      constructor
      · rintro ⟨⟨_, hP'good⟩, hto⟩
        obtain ⟨q', _, _, hto', hP'eq⟩ := htoPoly P' hP'good
        have : q' = q := hto'.symm.trans hto; subst this; exact hP'eq
      · rintro rfl
        refine ⟨⟨by change P.degree ≤ n; rw [hP_deg]; exact hqle, hPgood⟩, ?_⟩
        simp only [toPoly, show P = Place.adicOfIrreducible hqi from rfl,
          Place.ratFuncEquivMonicIrreducible_symm_adicOfIrreducible F ⟨q, hqm, hqi⟩]
    rw [hsing, sum_singleton, hP_deg]
    by_cases hqn : q.natDegree ∣ n
    · simp only [hqn, ↓reduceIte]
      have htr := placeFieldTraceEval_linear_inv_adicOfIrreducible hqm hqi hq0 a b
      have htriv : twistedKloostWeight 1 ψ a b q =
          (ψ (a * (-q.nextCoeff) + b * (-(q.coeff 1) * (q.coeff 0)⁻¹)) : ℂ) := by
        have h1 : (-1 : F) ^ q.natDegree * q.coeff 0 ≠ 0 :=
          mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hq0
        rw [twistedKloostWeight_def, ite_eq_right hq0,
          MulChar.one_apply (isUnit_iff_ne_zero.mpr h1), one_mul]
      rw [htriv, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, hfF_scale,
        placeFieldTraceEval_smul P c, htr, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
        AddChar.mulShift_apply]
      congr 1; exact congrArg (FiniteField.traceAddChar p F) (by ring)
    · simp [hqn]

private lemma artinSchreierFieldTraceSum_kummer_eq (p : ℕ) [Fact p.Prime] [CharP F p]
    {χ : MulChar F ℂ}
    [Fact (Irreducible (X ^ orderOf χ - C (ratFuncKummerElement F 1 0) : (RatFunc F)[X]))]
    (c a b : F) {n : ℕ} (hn : 0 < n) :
    let d := orderOf χ
    let uK := ratFuncKummerElement F 1 0
    let K := AdjoinRoot (X ^ d - C uK : (RatFunc F)[X])
    let _ : FiniteDimensional (RatFunc F) K :=
      (AdjoinRoot.powerBasis (monic_X_pow_sub_C uK (orderOf_mulChar_pos χ).ne').ne_zero).finite
    let _ := Classical.decEq (Place F (RatFunc F))
    let _ := Classical.decEq (Place F K)
    let Pinf : Place F (RatFunc F) := Place.infty F
    let P0 : Place F (RatFunc F) := Place.adicOfIrreducible (irreducible_X (R := F))
    let SfF : Finset (Place F (RatFunc F)) := {Pinf, P0}
    let SfK : Finset (Place F K) := SfF.biUnion fun P ↦
      (Place.finite_setOf_restrict_eq F (RatFunc F) (k' := F) (F' := K) P).toFinset
    let fF : RatFunc F := RatFunc.C (c * a) * RatFunc.X + RatFunc.C (c * b) * RatFunc.X⁻¹
    let fK : K := algebraMap (RatFunc F) K fF
    artinSchreierFieldTraceSum p SfK fK 1 n =
      monicTraceSum (twistedKloostWeight 1 ((FiniteField.traceAddChar p F).mulShift c) a b) n +
        ∑ j ∈ Ico 1 d,
          monicTraceSum
            (twistedKloostWeight (χ ^ j) ((FiniteField.traceAddChar p F).mulShift c) a b) n := by
  classical
  intro d uK K hfinK hdecF hdecK Pinf P0 SfF SfK fF fK
  let _ : DecidableEq (Place F (RatFunc F)) := hdecF
  let _ : DecidableEq (Place F K) := hdecK
  have hd_pos := orderOf_mulChar_pos χ
  have hd_dvd := orderOf_mulChar_dvd_card_sub_one χ
  have hmonK : (X ^ d - C uK : (RatFunc F)[X]).Monic := monic_X_pow_sub_C uK hd_pos.ne'
  have hF : IsFunctionField F (RatFunc F) := IsFunctionField.ratFunc F
  have hK : IsFunctionField F K := hF.finite_extension
  set y : K := AdjoinRoot.root (X ^ d - C uK : (RatFunc F)[X])
  have hgen : (RatFunc F)⟮y⟯ = ⊤ := IntermediateField.adjoin_root_eq_top _
  have hmin : minpoly (RatFunc F) y = X ^ d - C uK :=
    (minpoly.eq_of_irreducible_of_monic Fact.out
      (by rw [aeval_def]; exact AdjoinRoot.eval₂_root _) hmonK).symm
  set ψ := (FiniteField.traceAddChar p F).mulShift c
  have hfF_scale : fF = algebraMap F (RatFunc F) c *
      (RatFunc.C a * RatFunc.X + RatFunc.C b * RatFunc.X⁻¹) := by
    change RatFunc.C (c * a) * RatFunc.X + RatFunc.C (c * b) * RatFunc.X⁻¹ =
      RatFunc.C c * (RatFunc.C a * RatFunc.X + RatFunc.C b * RatFunc.X⁻¹)
    simp only [map_mul]; ring
  have hfK_scale : fK = algebraMap F K c *
      algebraMap (RatFunc F) K (RatFunc.C a * RatFunc.X + RatFunc.C b * RatFunc.X⁻¹) := by
    change algebraMap (RatFunc F) K fF = _
    rw [hfF_scale, map_mul, ← IsScalarTower.algebraMap_apply F (RatFunc F) K]
  rw [artinSchreierFieldTraceSum_eq_sum_filter hK p SfK fK hn]
  set T_K := (Place.finite_setOf_degree_le hK n).toFinset.filter (· ∉ SfK)
  have hmem_SfK : ∀ Q : Place F K, Q ∈ SfK ↔ Q.restrict F (RatFunc F) ∈ SfF := fun Q ↦ by
    simp only [SfK, mem_biUnion, Set.Finite.mem_toFinset]
    exact ⟨fun ⟨P, hP, hQr⟩ ↦ hQr ▸ hP, fun h ↦ ⟨Q.restrict F (RatFunc F), h, rfl⟩⟩
  let toPoly : Place F K → F[X] := fun Q ↦
    match (Place.ratFuncEquivMonicIrreducible F).symm (Q.restrict F (RatFunc F)) with
    | none => 0 | some q => q.val
  have htoPoly : ∀ Q : Place F K, Q.restrict F (RatFunc F) ∉ SfF →
      ∃ (q : F[X]) (_ : q.Monic) (hqi : Irreducible q),
        toPoly Q = q ∧ Q.restrict F (RatFunc F) = Place.adicOfIrreducible hqi := fun Q hQ ↦ by
    have hne : Q.restrict F (RatFunc F) ≠ Pinf := fun h ↦ hQ (by simp [SfF, h])
    rcases hopt : (Place.ratFuncEquivMonicIrreducible F).symm (Q.restrict F (RatFunc F))
      with _ | ⟨q, hqm, hqi⟩
    · have := congrArg (Place.ratFuncEquivMonicIrreducible F) hopt
      rw [Equiv.apply_symm_apply, Place.ratFuncEquivMonicIrreducible_none] at this
      exact absurd this hne
    · have := congrArg (Place.ratFuncEquivMonicIrreducible F) hopt
      rw [Equiv.apply_symm_apply, Place.ratFuncEquivMonicIrreducible_some] at this
      exact ⟨q, hqm, hqi, by simp [toPoly, hopt], this⟩
  have hfibre : ∀ q ∈ monicIrredsLe F n,
      (∑ Q ∈ T_K.filter (fun Q ↦ toPoly Q = q),
        if Q.degree ∣ n then
          (Q.degree : ℂ) * (FiniteField.traceAddChar p F (placeFieldTraceEval Q fK)) ^
            (n / Q.degree) else 0) =
      (if q.natDegree ∣ n then
          (q.natDegree : ℂ) * (twistedKloostWeight 1 ψ a b q) ^ (n / q.natDegree)
        else 0) +
      ∑ j ∈ Ico 1 d,
        if q.natDegree ∣ n then
          (q.natDegree : ℂ) *
            (twistedKloostWeight (χ ^ j) ψ a b q) ^ (n / q.natDegree) else 0 := by
    intro q hq; obtain ⟨hqm, hqi, _⟩ := mem_monicIrredsLe.mp hq
    set P := Place.adicOfIrreducible hqi
    have hP_deg : P.degree = q.natDegree := Place.degree_adicOfIrreducible hqi
    have hq_pos : 0 < q.natDegree :=
      natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hqi)
    by_cases hq0 : q.coeff 0 = 0
    · have hqX : q = X := by
        have hXdvd : (X : F[X]) ∣ q := by
          simpa only [map_zero, sub_zero] using
            dvd_iff_isRoot.mpr (show q.IsRoot 0 by rwa [IsRoot, ← coeff_zero_eq_eval_zero])
        exact eq_of_monic_of_associated hqm monic_X
          ((irreducible_X.associated_of_dvd hqi hXdvd).symm)
      have hP0 : P = P0 := by subst hqX; rfl
      have hfil_empty : T_K.filter (fun Q ↦ toPoly Q = q) = ∅ := by
        rw [eq_empty_iff_forall_notMem]; intro Q hQ
        obtain ⟨hQT, hto⟩ := mem_filter.mp hQ
        have hQgood : Q.restrict F (RatFunc F) ∉ SfF := (hmem_SfK Q).not.mp (mem_filter.mp hQT).2
        obtain ⟨q', _, hqi', hto', hQr⟩ := htoPoly Q hQgood
        have hqq : q' = q := hto'.symm.trans hto; subst hqq
        have hP'0 : Place.adicOfIrreducible hqi' = P0 := hP0
        exact hQgood (by rw [hQr, hP'0]; simp [SfF])
      have hzero : ∀ ξ : MulChar F ℂ, twistedKloostWeight ξ ψ a b q = 0 := fun ξ ↦ by
        rw [twistedKloostWeight_def, ite_eq_left hq0]
      rw [hfil_empty, sum_empty]
      by_cases hqn : q.natDegree ∣ n
      · have hpos : 0 < n / q.natDegree := Nat.div_pos (Nat.le_of_dvd hn hqn) hq_pos
        simp [hqn, hzero, zero_pow hpos.ne']
      · simp [hqn]
    · have hPgood : P ∉ SfF := by
        simp only [SfF, mem_insert, mem_singleton, not_or]
        refine ⟨Place.adicOfIrreducible_ne_infty hqi, fun h0 ↦ ?_⟩
        have hass := (Place.adicOfIrreducible_eq_adicOfIrreducible_iff hqi irreducible_X).mp h0
        exact hq0 (by simp [eq_of_monic_of_associated hqm monic_X hass])
      set fib := (Place.finite_setOf_restrict_eq F (RatFunc F) (k' := F) (F' := K) P).toFinset
      have hsub_fib : T_K.filter (fun Q ↦ toPoly Q = q) ⊆ fib := fun Q hQ ↦ by
        obtain ⟨hQT, hto⟩ := mem_filter.mp hQ
        have hQgood : Q.restrict F (RatFunc F) ∉ SfF := (hmem_SfK Q).not.mp (mem_filter.mp hQT).2
        obtain ⟨q', _, _, hto', hQr⟩ := htoPoly Q hQgood
        have : q' = q := hto'.symm.trans hto; subst this; exact (Set.Finite.mem_toFinset _).mpr hQr
      rw [show (∑ Q ∈ T_K.filter (fun Q ↦ toPoly Q = q),
            if Q.degree ∣ n then
              (Q.degree : ℂ) * (FiniteField.traceAddChar p F (placeFieldTraceEval Q fK)) ^
                (n / Q.degree) else 0) =
          ∑ Q ∈ fib, if Q.degree ∣ n then
            (Q.degree : ℂ) * (FiniteField.traceAddChar p F (placeFieldTraceEval Q fK)) ^
              (n / Q.degree) else 0 by
        refine sum_subset hsub_fib fun Q hQ hnot ↦ ?_
        by_cases hdvd : Q.degree ∣ n
        · exfalso; apply hnot
          have hQr : Q.restrict F (RatFunc F) = P := (Set.Finite.mem_toFinset _).mp hQ
          refine mem_filter.mpr ⟨mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr
            (Nat.le_of_dvd hn hdvd), (hmem_SfK Q).not.mpr (hQr ▸ hPgood)⟩, ?_⟩
          simp only [toPoly, hQr]
          rw [show P = Place.adicOfIrreducible hqi from rfl,
            Place.ratFuncEquivMonicIrreducible_symm_adicOfIrreducible F ⟨q, hqm, hqi⟩]
        · simp [hdvd]]
      by_cases hqn : q.natDegree ∣ n
      · simp only [hqn, ↓reduceIte]; set k := n / q.natDegree
        have hk_pos : 0 < k := Nat.div_pos (Nat.le_of_dvd hn hqn) hq_pos
        have hk_mul : q.natDegree * k = n := Nat.mul_div_cancel' hqn
        have hP_tr := placeFieldTraceEval_linear_inv_adicOfIrreducible hqm hqi hq0 a b
        have htriv_q : twistedKloostWeight 1 ψ a b q =
            (ψ (a * (-q.nextCoeff) + b * (-(q.coeff 1) * (q.coeff 0)⁻¹)) : ℂ) := by
          have h1 : (-1 : F) ^ q.natDegree * q.coeff 0 ≠ 0 :=
            mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hq0
          rw [twistedKloostWeight_def, ite_eq_right hq0,
            MulChar.one_apply (isUnit_iff_ne_zero.mpr h1), one_mul]
        have hterm : ∀ Q ∈ fib,
            (if Q.degree ∣ n then
              (Q.degree : ℂ) * (FiniteField.traceAddChar p F (placeFieldTraceEval Q fK)) ^
                (n / Q.degree) else 0) =
            (q.natDegree : ℂ) * (twistedKloostWeight 1 ψ a b q) ^ k *
              (if Place.relativeDegree F (RatFunc F) Q ∣ k then
                (Place.relativeDegree F (RatFunc F) Q : ℂ) else 0) := by
          intro Q hQ; have hQr : Q.restrict F (RatFunc F) = P := (Set.Finite.mem_toFinset _).mp hQ
          have hQdeg : Q.degree = q.natDegree * Place.relativeDegree F (RatFunc F) Q := by
            rw [Place.degree_eq_degree_restrict_mul_relativeDegree F (RatFunc F) Q, hQr, hP_deg]
          have hdvd_iff : Q.degree ∣ n ↔ Place.relativeDegree F (RatFunc F) Q ∣ k := by
            rw [hQdeg, ← hk_mul, mul_dvd_mul_iff_left hq_pos.ne']
          by_cases hdiv : Place.relativeDegree F (RatFunc F) Q ∣ k
          · simp only [hdvd_iff.mpr hdiv, hdiv, ↓reduceIte]
            have htr := placeFieldTraceEval_algebraMap_restrict hF Q
              (RatFunc.C a * RatFunc.X + RatFunc.C b * RatFunc.X⁻¹)
            rw [hQr] at htr
            have hdiv_mul : (n / Q.degree) * Place.relativeDegree F (RatFunc F) Q = k := by
              obtain ⟨t, ht⟩ := hdiv
              have hQpos := hQdeg ▸ mul_pos hq_pos (Place.one_le_relativeDegree F (RatFunc F) Q)
              rw [show n = Q.degree * t by rw [hQdeg, ← hk_mul, ht]; ring,
                Nat.mul_div_cancel_left t hQpos, ht, mul_comm]
            have harg : ((n / Q.degree : ℕ) : F) *
                (c * ((Place.relativeDegree F (RatFunc F) Q : F) *
                  (a * (-q.nextCoeff) + b * (-(q.coeff 1) * (q.coeff 0)⁻¹)))) =
              c * ((k : F) * (a * (-q.nextCoeff) + b * (-(q.coeff 1) * (q.coeff 0)⁻¹))) := by
              rw [← hdiv_mul, Nat.cast_mul]; ring
            rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, hfK_scale, placeFieldTraceEval_smul Q c,
              htr, hP_tr, htriv_q, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, AddChar.mulShift_apply,
              harg, hQdeg, Nat.cast_mul]
            ring
          · simp [hdiv, mt hdvd_iff.mp hdiv]
        rw [sum_congr rfl hterm, ← mul_sum]
        have huK_eq : uK = RatFunc.X := by simp [uK, ratFuncKummerElement_def]
        have hu_ord0 : P.ord uK = 0 := by
          have hnqX : ¬ Associated q (X : F[X]) := fun hass ↦ hq0 <| by
            obtain ⟨g, rfl⟩ := hass.dvd_iff_dvd_left.mp dvd_rfl; simp
          rw [huK_eq, Place.ord_adicOfIrreducible_X_of_not_associated hqi hnqX]
        have hu_mem : uK ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr (by omega)
        set c₀ : P.ResidueField := IsLocalRing.residue P.integers ⟨uK, hu_mem⟩
        have hc₀_ne : c₀ ≠ 0 := fun h0 ↦ by
          have hpos := (P.mem_maximalIdeal_iff_ord_pos
            (ratFuncKummerElement_ne_zero (F := F) 1 0)).mp
            ((IsLocalRing.residue_eq_zero_iff _).mp h0)
          change 0 < P.ord uK at hpos; omega
        set φ : P.integers[X] := X ^ d - C ⟨uK, hu_mem⟩
        have hφ_min : φ.map (algebraMap P.integers (RatFunc F)) = minpoly (RatFunc F) y := by
          rw [hmin]; simp only [φ, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]; rfl
        have _ := P.finiteDimensional_residueField hF
        have _ : Finite P.ResidueField := Module.finite_of_finite F
        have hdL : (d : P.ResidueField) ≠ 0 := by
          rw [← map_natCast (algebraMap F P.ResidueField)]
          exact (_root_.map_ne_zero _).mpr (natCast_ne_zero_of_dvd_card_sub_one hd_dvd)
        have hsep := separable_X_pow_sub_C c₀ hdL hc₀_ne
        have hmonP : (X ^ d - C c₀ : P.ResidueField[X]).Monic := monic_X_pow_sub_C c₀ hd_pos.ne'
        let _ : DecidableEq P.ResidueField := Classical.decEq _
        set Sfac := (UniqueFactorizationMonoid.normalizedFactors
          (X ^ d - C c₀ : P.ResidueField[X])).toFinset
        have hprod_fac : ∏ γ : Sfac, (γ : P.ResidueField[X]) =
            φ.map (IsLocalRing.residue P.integers) := by
          rw [show φ.map (IsLocalRing.residue P.integers) = X ^ d - C c₀ by simp [φ, c₀],
            show (∏ γ : Sfac, (γ : P.ResidueField[X])) = ∏ γ ∈ Sfac, γ from
              prod_coe_sort Sfac (fun γ ↦ γ),
            prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr
              ((UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hmonP.ne_zero).mp
                hsep.squarefree),
            Multiset.map_id', UniqueFactorizationMonoid.prod_normalizedFactors_eq hmonP.ne_zero,
            hmonP.normalize_eq_self]
        obtain ⟨e, he⟩ := Place.exists_equiv_restrict_eq_of_prod_eq_map_residue (k := F) (k' := F)
          hF P hgen hφ_min (ι := Sfac) (γ := Subtype.val)
          (fun i ↦ ((Polynomial.mem_normalizedFactors_iff hmonP.ne_zero).mp
            (Multiset.mem_toFinset.mp i.property)).2.1)
          (fun i ↦ ((Polynomial.mem_normalizedFactors_iff hmonP.ne_zero).mp
            (Multiset.mem_toFinset.mp i.property)).1)
          Subtype.val_injective hprod_fac
        have hsum_fib : (∑ Q ∈ fib, if Place.relativeDegree F (RatFunc F) Q ∣ k then
            (Place.relativeDegree F (RatFunc F) Q : ℂ) else 0) =
            ∑ γ ∈ Sfac, if γ.natDegree ∣ k then (γ.natDegree : ℂ) else 0 :=
          (Finset.sum_bij (fun γ hγ ↦ (e ⟨γ, hγ⟩).val)
            (fun γ hγ ↦ (Set.Finite.mem_toFinset _).mpr (e ⟨γ, hγ⟩).property)
            (fun _ _ _ _ h ↦ congrArg Subtype.val (e.injective (Subtype.ext h)))
            (fun Q hQ ↦ ⟨(e.symm ⟨Q, (Set.Finite.mem_toFinset _).mp hQ⟩).val,
              (e.symm ⟨Q, (Set.Finite.mem_toFinset _).mp hQ⟩).property, by simp⟩)
            fun γ hγ ↦ by rw [he ⟨γ, hγ⟩]).symm
        rw [hsum_fib, sum_natDegree_factors_X_pow_sub_C χ hc₀_ne hk_pos, mul_add, mul_one, mul_sum]
        congr 1; refine sum_congr rfl fun j hj ↦ ?_
        have hX_mem : (RatFunc.X : RatFunc F) ∈ P.integers := by
          rw [Place.mem_integers_iff_ord_nonneg,
            show (RatFunc.X : RatFunc F) = algebraMap F[X] (RatFunc F) X from rfl,
            Place.ord_adicOfIrreducible_algebraMap hqi]; exact Nat.cast_nonneg _
        have hnorm_c0 : Algebra.norm F c₀ = (-1 : F) ^ q.natDegree * q.coeff 0 := by
          have hsub : (⟨uK, hu_mem⟩ : P.integers) = ⟨RatFunc.X, hX_mem⟩ := Subtype.ext huK_eq
          change Algebra.norm F (IsLocalRing.residue P.integers ⟨uK, hu_mem⟩) = _
          rw [hsub, norm_residue_X_adicOfIrreducible hqm hqi hX_mem]
        have hmatch : (χ ^ j) (Algebra.norm F c₀) * twistedKloostWeight 1 ψ a b q =
            twistedKloostWeight (χ ^ j) ψ a b q := by
          rw [hnorm_c0, htriv_q, twistedKloostWeight_def, ite_eq_right hq0]
        rw [← hmatch, mul_pow]; ring
      · simp only [hqn, ↓reduceIte, sum_const_zero, add_zero]
        refine sum_eq_zero fun Q hQ ↦ by
          have hnd : ¬ Q.degree ∣ n := fun hdvd ↦ hqn <| by
            rw [Place.degree_eq_degree_restrict_mul_relativeDegree F (RatFunc F) Q,
              (Set.Finite.mem_toFinset _).mp hQ, hP_deg] at hdvd
            exact dvd_trans (dvd_mul_right _ _) hdvd
          simp [hnd]
  rw [← sum_fiberwise_of_maps_to (t := monicIrredsLe F n) (g := toPoly) (fun Q hQ ↦ by
      obtain ⟨hQdeg, hQnot⟩ := mem_filter.mp hQ
      have hQgood : Q.restrict F (RatFunc F) ∉ SfF := (hmem_SfK Q).not.mp hQnot
      obtain ⟨q, hqm, hqi, hto, hQr⟩ := htoPoly Q hQgood; rw [hto, mem_monicIrredsLe]
      have hle : q.natDegree ≤ Q.degree := by
        rw [← Place.degree_adicOfIrreducible hqi, ← hQr,
          Place.degree_eq_degree_restrict_mul_relativeDegree F (RatFunc F) Q]
        exact Nat.le_mul_of_pos_right _ (Place.one_le_relativeDegree F (RatFunc F) Q)
      exact ⟨hqm, hqi, hle.trans ((Set.Finite.mem_toFinset _).mp hQdeg)⟩),
    sum_congr rfl hfibre, sum_add_distrib, sum_comm]
  simp only [monicTraceSum_def]

end KummerTraceBridge

section MainBound

private lemma norm_mulCharKloostermanSum_le_two_mul_sqrt_card_ne_zero {F : Type*} [Field F]
    [Fintype F] [Fintype Fˣ] {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {χ : MulChar F ℂ} (hχ : χ ≠ 1)
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖mulCharKloostermanSum ψ χ a b‖ ≤ 2 * Real.sqrt (Fintype.card F) := by
  classical
  set p := ringChar F
  have hp : p.Prime := CharP.char_is_prime F p
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : CharP F p := ringChar.charP F
  obtain ⟨c, rfl, hc_iff⟩ := exists_mulShift_traceAddChar_eq p ψ
  have hc : c ≠ 0 := hc_iff.mpr hψ
  have hca : c * a ≠ 0 := mul_ne_zero hc ha
  have hcb : c * b ≠ 0 := mul_ne_zero hc hb
  set d := orderOf χ
  have hd_pos : 0 < d := orderOf_mulChar_pos χ
  have hd_ne1 : d ≠ 1 := fun h1 ↦ hχ (orderOf_eq_one_iff.mp h1)
  have hd_ge2 : 2 ≤ d := by omega
  have hd_dvd : d ∣ Fintype.card F - 1 := orderOf_mulChar_dvd_card_sub_one χ
  set uK := ratFuncKummerElement F 1 0
  have hgcd : Nat.gcd d (Nat.gcd 1 0) = 1 := by simp
  have _ : Fact (Irreducible (X ^ d - C uK : (RatFunc F)[X])) :=
    ⟨irreducible_X_pow_sub_C_ratFuncKummer hd_pos hd_dvd hgcd⟩
  let K := AdjoinRoot (X ^ d - C uK : (RatFunc F)[X])
  have hmonK : (X ^ d - C uK : (RatFunc F)[X]).Monic := monic_X_pow_sub_C uK hd_pos.ne'
  have _ : FiniteDimensional (RatFunc F) K := (AdjoinRoot.powerBasis hmonK.ne_zero).finite
  have hF : IsFunctionField F (RatFunc F) := IsFunctionField.ratFunc F
  have hK : IsFunctionField F K := hF.finite_extension
  have hexK : IsIntegrallyClosedIn F K :=
    isIntegrallyClosedIn_adjoinRoot_ratFuncKummer hd_pos hd_dvd hgcd
  set fF : RatFunc F := RatFunc.C (c * a) * RatFunc.X + RatFunc.C (c * b) * RatFunc.X⁻¹
  set fK : K := algebraMap (RatFunc F) K fF
  set Pinf : Place F (RatFunc F) := Place.infty F
  set P0 : Place F (RatFunc F) := Place.adicOfIrreducible (irreducible_X (R := F))
  set SfF : Finset (Place F (RatFunc F)) := {Pinf, P0}
  have hCa : (RatFunc.C (c * a) : RatFunc F) ≠ 0 :=
    (map_ne_zero (algebraMap F (RatFunc F))).mpr hca
  have hCb : (RatFunc.C (c * b) : RatFunc F) ≠ 0 :=
    (map_ne_zero (algebraMap F (RatFunc F))).mpr hcb
  have hord_Pinf : Pinf.ord fF = -1 := by
    have h1 : Pinf.ord (RatFunc.C (c * a) * RatFunc.X) = -1 := by
      rw [Place.ord_infty, RatFunc.intDegree_mul hCa RatFunc.X_ne_zero, RatFunc.intDegree_C,
        RatFunc.intDegree_X]; omega
    have h2 : Pinf.ord (RatFunc.C (c * b) * RatFunc.X⁻¹) = 1 := by
      rw [Place.ord_infty, RatFunc.intDegree_mul hCb (inv_ne_zero RatFunc.X_ne_zero),
        RatFunc.intDegree_C, RatFunc.intDegree_inv, RatFunc.intDegree_X]; omega
    rw [show fF = RatFunc.C (c * a) * RatFunc.X + RatFunc.C (c * b) * RatFunc.X⁻¹ from rfl,
      Pinf.ord_add_eq_min_of_ord_ne (mul_ne_zero hCa RatFunc.X_ne_zero)
        (mul_ne_zero hCb (inv_ne_zero RatFunc.X_ne_zero)) (by omega), h1, h2]; rfl
  have hord_P0 : P0.ord fF = -1 := by
    have h1 : P0.ord (RatFunc.C (c * a) * RatFunc.X) = 1 := by
      rw [P0.ord_mul hCa RatFunc.X_ne_zero,
        show RatFunc.C (c * a) = algebraMap F (RatFunc F) (c * a) from rfl,
        P0.ord_algebraMap, Place.ord_adicOfIrreducible_X_self]; omega
    have h2 : P0.ord (RatFunc.C (c * b) * RatFunc.X⁻¹) = -1 := by
      rw [P0.ord_mul hCb (inv_ne_zero RatFunc.X_ne_zero),
        show RatFunc.C (c * b) = algebraMap F (RatFunc F) (c * b) from rfl,
        P0.ord_algebraMap, P0.ord_inv, Place.ord_adicOfIrreducible_X_self]; omega
    rw [show fF = RatFunc.C (c * a) * RatFunc.X + RatFunc.C (c * b) * RatFunc.X⁻¹ from rfl,
      P0.ord_add_eq_min_of_ord_ne (mul_ne_zero hCa RatFunc.X_ne_zero)
        (mul_ne_zero hCb (inv_ne_zero RatFunc.X_ne_zero)) (by omega), h1, h2]; rfl
  have hord_SfF : ∀ P ∈ SfF, P.ord fF = -(1 : ℕ) := fun P hP ↦ by
    simp only [SfF, mem_insert, mem_singleton] at hP
    rcases hP with rfl | rfl <;> [exact hord_Pinf; exact hord_P0]
  have hreg_SfF : ∀ P : Place F (RatFunc F), P ∉ SfF → fF ∈ P.integers := fun P hP ↦ by
    rcases Place.eq_infty_or_exists_eq_adicOfIrreducible P with rfl | ⟨q, hqi, rfl⟩
    · exact absurd (by simp [SfF, Pinf]) hP
    · have hX : (RatFunc.X : RatFunc F) ∈ (Place.adicOfIrreducible hqi).integers := by
        rw [Place.mem_integers_iff_ord_nonneg,
          show (RatFunc.X : RatFunc F) = algebraMap F[X] (RatFunc F) X from rfl,
          Place.ord_adicOfIrreducible_algebraMap hqi]; exact Nat.cast_nonneg _
      have hnqX : ¬ Associated q (X : F[X]) := fun hass ↦ hP <| by
        simp only [SfF, mem_insert, mem_singleton]
        exact Or.inr ((Place.adicOfIrreducible_eq_adicOfIrreducible_iff hqi irreducible_X).mpr hass)
      have hXi : (RatFunc.X⁻¹ : RatFunc F) ∈ (Place.adicOfIrreducible hqi).integers := by
        rw [Place.mem_integers_iff_ord_nonneg, Place.ord_inv,
          Place.ord_adicOfIrreducible_X_of_not_associated hqi hnqX, neg_zero]
      exact add_mem (mul_mem ((Place.adicOfIrreducible hqi).algebraMap_mem_integers (c * a)) hX)
        (mul_mem ((Place.adicOfIrreducible hqi).algebraMap_mem_integers (c * b)) hXi)
  set SfK : Finset (Place F K) :=
    SfF.biUnion fun P ↦
      (Place.finite_setOf_restrict_eq F (RatFunc F) (k' := F) (F' := K) P).toFinset
  have hmem_SfK : ∀ Q : Place F K, Q ∈ SfK ↔ Q.restrict F (RatFunc F) ∈ SfF := fun Q ↦ by
    simp only [SfK, mem_biUnion, Set.Finite.mem_toFinset]
    exact ⟨fun ⟨P, hP, hQr⟩ ↦ hQr ▸ hP, fun h ↦ ⟨Q.restrict F (RatFunc F), h, rfl⟩⟩
  obtain ⟨Q₀, hQ₀⟩ : SfK.Nonempty := by
    obtain ⟨Qinf, hQinf⟩ := Place.restrict_surjective_of_finiteDimensional (k' := F) (F' := K)
      hF hK Pinf
    dsimp only at hQinf
    exact ⟨Qinf, (hmem_SfK Qinf).mpr (by rw [hQinf]; simp [SfF])⟩
  set mK : Place F K → ℕ := fun Q ↦ Q.ramificationIdx (RatFunc F)
  have hord_SfK : ∀ Q ∈ SfK, Q.ord fK = -(mK Q : ℤ) := fun Q hQ ↦ by
    rw [Place.ord_algebraMap_restrict F (RatFunc F) Q fF,
      hord_SfF _ ((hmem_SfK Q).mp hQ), Nat.cast_one, mul_neg_one]
  have hprime_SfK : ∀ Q ∈ SfK, ¬ p ∣ mK Q := fun Q _ ↦
    kummer_ramificationIdx_not_dvd_char hd_pos hd_dvd Q
  have hreg_SfK : ∀ Q : Place F K, Q ∉ SfK → fK ∈ Q.integers := fun Q hQ ↦ by
    rw [← Place.mem_integers_restrict_iff F (RatFunc F) Q fF]
    exact hreg_SfF _ (mt (hmem_SfK Q).mpr hQ)
  have _ : CharP K p := charP_of_injective_algebraMap (algebraMap F K).injective p
  have hord₀_neg : Q₀.ord fK < 0 := by
    rw [hord_SfK Q₀ hQ₀]
    have hpos : 0 < Place.ramificationIdx (RatFunc F) Q₀ := Place.ramificationIdx_pos (RatFunc F) Q₀
    change -(Place.ramificationIdx (RatFunc F) Q₀ : ℤ) < 0; omega
  have hord₀_ndvd : ¬ (p : ℤ) ∣ Q₀.ord fK := by
    rw [hord_SfK Q₀ hQ₀, dvd_neg]; exact_mod_cast hprime_SfK Q₀ hQ₀
  have _ : Fact (Irreducible (X ^ p - X - C fK : K[X])) :=
    ⟨ArtinSchreier.irreducible_X_pow_sub_X_sub_C p <|
      ne_pow_sub_self_of_exists_reduced_artinSchreier_pole (v := Q₀.valuation) p
        ⟨0, by simpa only [zero_pow hp.ne_zero, sub_self, sub_zero, Place.ord_valuation]
            using hord₀_neg,
          by simpa only [zero_pow hp.ne_zero, sub_self, sub_zero, Place.ord_valuation]
            using hord₀_ndvd⟩⟩
  let E := AdjoinRoot (X ^ p - X - C fK : K[X])
  set z : E := AdjoinRoot.root (X ^ p - X - C fK : K[X])
  have hz : z ^ p - z = algebraMap K E fK := ArtinSchreier.root_pow_sub_root_of_dvd dvd_rfl
  have hgenE : K⟮z⟯ = ⊤ := IntermediateField.adjoin_root_eq_top _
  let _ := ArtinSchreier.isSplittingField hz hgenE
  have _ : FiniteDimensional K E := IsSplittingField.finiteDimensional E (X ^ p - X - C fK)
  have hE : IsFunctionField F E := hK.finite_extension
  have hexE : IsIntegrallyClosedIn F E :=
    isIntegrallyClosedIn_of_exists_reduced_artinSchreier_pole hK hexK p hgenE hz Q₀
      ⟨0, by simpa only [zero_pow hp.ne_zero, sub_self, sub_zero] using hord₀_neg,
        by simpa only [zero_pow hp.ne_zero, sub_self, sub_zero] using hord₀_ndvd⟩
  set M_K_int : ℤ := 2 * (genus F K : ℤ) - 2 + ∑ Q ∈ SfK, ((mK Q : ℤ) + 1) * (Q.degree : ℤ)
  have hMK_nn : 0 ≤ M_K_int := by
    have ht := single_le_sum (f := fun Q ↦ ((mK Q : ℤ) + 1) * (Q.degree : ℤ))
      (fun Q _ ↦ mul_nonneg (by positivity) (Nat.cast_nonneg _)) hQ₀
    have hm0 : 1 ≤ mK Q₀ := Place.ramificationIdx_pos (RatFunc F) Q₀
    have h2 : (2 : ℤ) ≤ ((mK Q₀ : ℤ) + 1) * (Q₀.degree : ℤ) := by
      nlinarith [Q₀.one_le_degree_of_isFunctionField hK]
    omega
  set M_K : ℕ := M_K_int.toNat
  let PK : ZMod p → ℂ[X] := fun r ↦
    ∑ i ∈ range (M_K + 1), monomial i (PowerSeries.coeff i (artinSchreierFieldLSeries p SfK fK r))
  have hPK_coe : ∀ r : ZMod p, r ≠ 0 →
      ((PK r : ℂ[X]) : PowerSeries ℂ) = artinSchreierFieldLSeries p SfK fK r := fun r hr ↦ by
    ext n; rw [coeff_coe]
    simp only [PK, finsetSum_coeff, coeff_monomial_apply, sum_ite_eq, mem_range, Nat.lt_succ_iff]
    split_ifs with hle
    · rfl
    · exact (coeff_artinSchreierFieldLSeries_eq_zero_of_gt p hK hexK SfK mK ⟨Q₀, hQ₀⟩
        hord_SfK hprime_SfK hreg_SfK hr (by omega)).symm
  have hPK1_dvd : PK 1 ∣ (zetaPolynomial F E).map (Int.castRingHom ℂ) := by
    have hpoly : (zetaPolynomial F E).map (Int.castRingHom ℂ) =
        (zetaPolynomial F K).map (Int.castRingHom ℂ) * ∏ r ∈ univ.erase (0 : ZMod p), PK r :=
      coe_injective ℂ <| by
        rw [zetaPolynomial_artinSchreierField_eq_prod p hK hexK hgenE hz SfK mK ⟨Q₀, hQ₀⟩
          hord_SfK hprime_SfK hreg_SfK]
        change _ = coeToPowerSeries.ringHom _
        rw [map_mul, map_prod]
        exact congrArg _ (prod_congr rfl fun r hr ↦ (hPK_coe r (mem_erase.mp hr).1).symm)
    rw [hpoly]
    exact (dvd_prod_of_mem PK (mem_erase.mpr ⟨one_ne_zero, mem_univ 1⟩)).mul_left _
  set ψ₀ := (FiniteField.traceAddChar p F).mulShift c
  have hL_rel :
      artinSchreierFieldLSeries p SfK fK 1 =
        artinSchreierFieldLSeries p SfF fF 1 *
          ∏ j ∈ Ico 1 d, monicLSeries (twistedKloostWeight (χ ^ j) ψ₀ a b) := by
    rw [artinSchreierFieldLSeries_def, artinSchreierFieldLSeries_def]
    simp_rw [fun j ↦ monicLSeries_eq_seqZeta (twistedKloostWeight_one (χ ^ j) ψ₀ a b)
      (fun _ _ h₁ h₂ ↦ twistedKloostWeight_mul (χ ^ j) ψ₀ a b h₁ h₂)]
    rw [← PowerSeries.seqZeta_sum, ← PowerSeries.seqZeta_add_apply]
    refine PowerSeries.seqZeta_congr fun n hn ↦ ?_
    have hn0 : 0 < n := Nat.pos_of_ne_zero hn
    rw [artinSchreierFieldTraceSum_kummer_eq p c a b hn0,
      artinSchreierFieldTraceSum_ratFunc_eq p c a b hn0]
  have hF_ps : artinSchreierFieldLSeries p SfF fF 1 =
      ((twistedKloostLPoly 1 ψ₀ a b : ℂ[X]) : PowerSeries ℂ) := by
    rw [coe_twistedKloostLPoly_eq 1 hψ ha b, artinSchreierFieldLSeries_def,
      monicLSeries_eq_seqZeta (twistedKloostWeight_one 1 ψ₀ a b)
        (fun _ _ h₁ h₂ ↦ twistedKloostWeight_mul 1 ψ₀ a b h₁ h₂)]
    exact PowerSeries.seqZeta_congr fun n hn ↦
      artinSchreierFieldTraceSum_ratFunc_eq p c a b (Nat.pos_of_ne_zero hn)
  have hpoly_ps :
      ((PK 1 : ℂ[X]) : PowerSeries ℂ) =
        ((twistedKloostLPoly 1 ψ₀ a b *
          ∏ j ∈ Ico 1 d, twistedKloostLPoly (χ ^ j) ψ₀ a b : ℂ[X]) : PowerSeries ℂ) := by
    change _ = coeToPowerSeries.ringHom _
    simp only [map_mul, map_prod, coeToPowerSeries.ringHom_apply]
    rw [hPK_coe 1 one_ne_zero, ← hF_ps,
      prod_congr rfl fun j _ ↦ coe_twistedKloostLPoly_eq (χ ^ j) hψ ha b, hL_rel]
  set P := twistedKloostLPoly χ ψ₀ a b
  have hP_dvd : P ∣ (zetaPolynomial F E).map (Int.castRingHom ℂ) := by
    have h1 : P ∣ PK 1 := by
      rw [coe_injective ℂ hpoly_ps]
      have hdvd := dvd_prod_of_mem (fun j ↦ twistedKloostLPoly (χ ^ j) ψ₀ a b)
        (mem_Ico.mpr ⟨le_rfl, hd_ge2⟩)
      rw [pow_one] at hdvd; exact hdvd.mul_left _
    exact h1.trans hPK1_dvd
  rw [← coeff_one_monicLSeries_twisted χ ψ₀ a b,
    ← show P.coeff 1 = PowerSeries.coeff 1 (monicLSeries (twistedKloostWeight χ ψ₀ a b)) by
      rw [coeff_twistedKloostLPoly, ite_eq_left (by omega)]]
  refine norm_coeff_one_le_of_roots_bound (Real.sqrt_nonneg _)
    (coeff_zero_twistedKloostLPoly χ ψ₀ a b) (natDegree_twistedKloostLPoly_le χ ψ₀ a b)
    fun ω _ hω_eval ↦ ?_
  obtain ⟨R, hR⟩ := hP_dvd
  have h0 : ((zetaPolynomial F E).map (Int.castRingHom ℂ)).eval ω⁻¹ = 0 := by
    rw [hR, eval_mul, hω_eval, zero_mul]
  have haev : aeval ω⁻¹ (zetaPolynomial F E) = 0 := by rw [aeval_def, ← eval_map]; exact h0
  have hnorm := norm_eq_inv_sqrt_of_aeval_zetaPolynomial_eq_zero hE hexE haev
  rw [norm_inv, inv_inj, Nat.card_eq_fintype_card] at hnorm
  exact hnorm.le

/-- **Weil's sharp bound for multiplicatively twisted Kloosterman sums**: for any finite field $F$,
nontrivial additive character $\psi : F \to \mathbb{C}^\times$, arbitrary multiplicative character
$\chi : F \to \mathbb{C}$, and $(a, b) \neq (0, 0)$ in $F \times F$,
$$
  \|K(\psi, \chi; a, b)\| \le 2\sqrt{|F|}.
$$ -/
theorem norm_mulCharKloostermanSum_le_two_mul_sqrt_card
    {F : Type*} [Field F] [Fintype F] [Fintype Fˣ]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (χ : MulChar F ℂ)
    {a b : F} (hab : a ≠ 0 ∨ b ≠ 0) :
    ‖mulCharKloostermanSum ψ χ a b‖ ≤ 2 * Real.sqrt (Fintype.card F) := by
  by_cases hχ : χ = 1
  · subst hχ; rw [mulCharKloostermanSum_one]; exact norm_kloostermanSum_le_two_mul_sqrt_card hψ hab
  · by_cases ha : a = 0
    · subst ha
      have hb : b ≠ 0 := hab.resolve_left (not_not.mpr rfl)
      have hχinv : χ⁻¹ ≠ 1 := fun h ↦ hχ (inv_eq_one.mp h)
      have hgauss : ‖gaussSum χ⁻¹ ψ‖ = Real.sqrt (Fintype.card F) :=
        TauCeti.norm_gaussSum hχinv (IsPrimitive.of_ne_one hψ)
      have hcb : ‖χ b‖ = 1 := by simpa using χ.norm_apply_unit (Units.mk0 b hb)
      rw [mulCharKloostermanSum_zero_left ψ χ hb, norm_mul, hcb, one_mul, hgauss]
      have hnn : 0 ≤ Real.sqrt (Fintype.card F) := Real.sqrt_nonneg _
      linarith
    · by_cases hb : b = 0
      · subst hb
        have hgauss : ‖gaussSum χ ψ‖ = Real.sqrt (Fintype.card F) :=
          TauCeti.norm_gaussSum hχ (IsPrimitive.of_ne_one hψ)
        have hca : ‖χ⁻¹ a‖ = 1 := by simpa using χ⁻¹.norm_apply_unit (Units.mk0 a ha)
        rw [mulCharKloostermanSum_zero_right ψ χ ha, norm_mul, hca, one_mul, hgauss]
        have hnn : 0 ≤ Real.sqrt (Fintype.card F) := Real.sqrt_nonneg _
        linarith
      · exact norm_mulCharKloostermanSum_le_two_mul_sqrt_card_ne_zero hψ hχ ha hb

end MainBound

section Witnesses

/-- **Non-vacuity witness (`ZMod 5`, quadratic twist)**: there exist nontrivial characters
$\psi \ne 1$, $\chi \ne 1$ and $u \in (\mathrm{ZMod}\,5)^\times$ such that $a = 1 \ne 0$,
$b = u \ne 0$, $K(\psi, \chi; 1, u) \ne 0$, and $\|K(\psi, \chi; 1, u)\| \le 2\sqrt{5}$. -/
theorem witness_zmod_five_mulCharKloostermanSum_bound :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let ψ : AddChar (ZMod 5) ℂ := ZMod.stdAddChar
    let χ : MulChar (ZMod 5) ℂ := (quadraticChar (ZMod 5)).ringHomComp (Int.castRingHom ℂ)
    ψ ≠ 1 ∧ χ ≠ 1 ∧ ∃ u : (ZMod 5)ˣ,
      mulCharKloostermanSum ψ χ 1 (u : ZMod 5) ≠ 0 ∧
        ‖mulCharKloostermanSum ψ χ 1 (u : ZMod 5)‖ ≤ 2 * Real.sqrt (Fintype.card (ZMod 5)) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  set ψ : AddChar (ZMod 5) ℂ := ZMod.stdAddChar
  set χ : MulChar (ZMod 5) ℂ := (quadraticChar (ZMod 5)).ringHomComp (Int.castRingHom ℂ)
  have hψ : ψ ≠ 1 := IsPrimitive.ne_one (ZMod.isPrimitive_stdAddChar 5)
  have hchar : ringChar (ZMod 5) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have hχ : χ ≠ 1 := (MulChar.ringHomComp_ne_one_iff Int.cast_injective).mpr
    (quadraticChar_ne_one hchar)
  have hne : ∃ u : (ZMod 5)ˣ, mulCharKloostermanSum ψ χ 1 (u : ZMod 5) ≠ 0 := by
    by_contra hall; push Not at hall
    have hm := sum_unit_norm_mulCharKloostermanSum_sq_of_ne_one hψ hχ
      (one_ne_zero : (1 : ZMod 5) ≠ 0)
    simp [hall, ZMod.card] at hm
    norm_num at hm
  obtain ⟨u, hu⟩ := hne
  exact ⟨hψ, hχ, u, hu,
    norm_mulCharKloostermanSum_le_two_mul_sqrt_card hψ χ (Or.inl one_ne_zero)⟩

/-- **Sharpness witness at $(a, b) = (0, 0)$ over `ZMod 11`**: the non-degeneracy assumption
$a \ne 0 \lor b \ne 0$ in `AddChar.norm_mulCharKloostermanSum_le_two_mul_sqrt_card` is sharp, since
$\|K(\psi_{11}, \mathbf{1}; 0, 0)\| = 10 > 2\sqrt{11}$. -/
theorem sharpness_mulCharKloostermanSum_zero_zero_zmod_eleven :
    let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    let ψ : AddChar (ZMod 11) ℂ := ZMod.stdAddChar
    ψ ≠ 1 ∧
      ‖mulCharKloostermanSum ψ 1 0 0‖ = 10 ∧
      2 * Real.sqrt (Fintype.card (ZMod 11)) < ‖mulCharKloostermanSum ψ 1 0 0‖ := by
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  set ψ : AddChar (ZMod 11) ℂ := ZMod.stdAddChar
  have hψ : ψ ≠ 1 := IsPrimitive.ne_one (ZMod.isPrimitive_stdAddChar 11)
  have hval : ‖mulCharKloostermanSum ψ 1 0 0‖ = 10 := by
    rw [mulCharKloostermanSum_one, kloostermanSum_zero_zero_field, ZMod.card]
    norm_num
  have hsq : 2 * Real.sqrt (Fintype.card (ZMod 11)) < 10 := by
    rw [ZMod.card]
    have h11 : ((11 : ℕ) : ℝ) = 11 := by norm_num
    rw [h11]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 11), Real.sqrt_nonneg 11]
  exact ⟨hψ, hval, hval ▸ hsq⟩

/-- **Sharpness witness at $\psi = 1$ over `ZMod 11`**: the nontriviality assumption
$\psi \ne 1$ in `AddChar.norm_mulCharKloostermanSum_le_two_mul_sqrt_card` is sharp, since
$\|K(1, \mathbf{1}; 1, 1)\| = 10 > 2\sqrt{11}$. -/
theorem sharpness_mulCharKloostermanSum_one_left_zmod_eleven :
    ‖mulCharKloostermanSum (1 : AddChar (ZMod 11) ℂ) 1 1 1‖ = 10 ∧
      2 * Real.sqrt (Fintype.card (ZMod 11)) <
        ‖mulCharKloostermanSum (1 : AddChar (ZMod 11) ℂ) 1 1 1‖ := by
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hval : ‖mulCharKloostermanSum (1 : AddChar (ZMod 11) ℂ) 1 1 1‖ = 10 := by
    rw [mulCharKloostermanSum_one, kloostermanSum_one_left, ZMod.card_units]
    norm_num
  have hsq : 2 * Real.sqrt (Fintype.card (ZMod 11)) < 10 := by
    rw [ZMod.card]
    have h11 : ((11 : ℕ) : ℝ) = 11 := by norm_num
    rw [h11]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 11), Real.sqrt_nonneg 11]
  exact ⟨hval, hval ▸ hsq⟩

end Witnesses

end AddChar
