module

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.ProjectiveHypersurface.Scheme
public import PaperLib.AlgebraicGeometry.OpenImmersion.ClosedComplement
public import PaperLib.NumberTheory.ArithmeticGeometry.HasseWeilZeta
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Sharpness Counterexamples for Deligne's Weil Conjectures

This module establishes (under standard Lean axioms) hypothesis-sharpness counterexamples showing
that neither the
properness hypothesis nor the smoothness hypothesis can be omitted from Deligne's Weil Conjectures
(`AlgebraicGeometry.deligne_weil_theorem`):

1. **Non-proper smooth $1$-dimensional counterexamples**:
   - The punctured affine line $\mathbb{G}_{m, k}$ (`AlgebraicGeometry.puncturedAffineLineHom`) is
     smooth of relative dimension $1$ over $\mathrm{Spec}\,k$ with rational point count
     $|\mathbb{G}_{m, k}(L)| = |L| - 1$ and zeta series $(1 - |k| T) Z(\mathbb{G}_{m, k} / k, T) =
     1 - T$, refuting the $d = 1$ Weil Conjectures conclusion
     (`AlgebraicGeometry.not_deligne_weil_puncturedAffineLine`).
   - The affine line $\mathbb{A}^1_k$ (`𝔸(ULift (Fin 1); Spec (.of k)) ↘ Spec (.of k)`) is smooth
     of relative dimension $1$ over $\mathrm{Spec}\,k$ with $(1 - |k| T) Z(\mathbb{A}^1_k / k, T)
     = 1$, refuting the $d = 1$ Weil Conjectures conclusion
     (`AlgebraicGeometry.not_deligne_weil_affineLine`).
2. **Proper singular $1$-dimensional counterexample**:
   - The split nodal plane cubic $C = V_+(X_1^2 X_2 + X_0 X_1 X_2 - X_0^3) \subset \mathbb{P}^2_k$
     (`AlgebraicGeometry.nodalCubic`) is proper over $\mathrm{Spec}\,k$ and has $|C(L)| = |L|$ in
     every characteristic (including characteristics $2$ and $3$), yielding
     $(1 - |k| T) Z(C / k, T) = 1$ and refuting the $d = 1$ Weil Conjectures conclusion
     (`AlgebraicGeometry.not_deligne_weil_nodalCubic`).

## Main declarations

- `AlgebraicGeometry.instSmoothOfRelativeDimensionPuncturedAffineLineHom`,
  `AlgebraicGeometry.numberOfRationalPoints_puncturedAffineLine`,
  `AlgebraicGeometry.hasseWeilZeta_puncturedAffineLine`,
  `AlgebraicGeometry.not_deligne_weil_puncturedAffineLine`,
  `AlgebraicGeometry.not_deligne_weil_affineLine`
- `AlgebraicGeometry.nodalCubicPoly`, `AlgebraicGeometry.nodalCubicPoly_def`,
  `AlgebraicGeometry.aeval_nodalCubicPoly`, `AlgebraicGeometry.eval_nodalCubicPoly`,
  `AlgebraicGeometry.isHomogeneous_nodalCubicPoly`,
  `AlgebraicGeometry.nodalCubic`, `AlgebraicGeometry.nodalCubic_def`,
  `AlgebraicGeometry.instOverNodalCubic`, `AlgebraicGeometry.nodalCubicToSpec`,
  `AlgebraicGeometry.nodalCubicToSpec_def`, `AlgebraicGeometry.instIsProperNodalCubicToSpec`,
  `AlgebraicGeometry.numberOfRationalPoints_nodalCubic`,
  `AlgebraicGeometry.hasseWeilZeta_nodalCubic`,
  `AlgebraicGeometry.not_deligne_weil_nodalCubic`
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Polynomial PowerSeries

universe u

namespace AlgebraicGeometry

section SharpnessCounterexamples

private lemma natDegree_eq_of_reverse_comp_eq {p q : Polynomial ℤ} {c : ℤ}
    (hp0 : p.coeff 0 = 1) (hc : c ≠ 0)
    (hrev : p.reverse.comp (Polynomial.C c * Polynomial.X) = Polynomial.C p.leadingCoeff * q) :
    q.natDegree = p.natDegree := by
  have hp_ne : p ≠ 0 := fun h ↦ by simp [h] at hp0
  have htrail : p.natTrailingDegree = 0 :=
    Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr (by simp [hp0]))
  have hrev_deg : p.reverse.natDegree = p.natDegree := by
    rw [Polynomial.reverse_natDegree, htrail, tsub_zero]
  have hcX_deg : (Polynomial.C c * Polynomial.X).natDegree = 1 := by
    rw [Polynomial.natDegree_C_mul hc, Polynomial.natDegree_X]
  have hlhs : (p.reverse.comp (Polynomial.C c * Polynomial.X)).natDegree = p.natDegree := by
    rw [Polynomial.natDegree_comp, hrev_deg, hcX_deg, mul_one]
  have hrhs : (Polynomial.C p.leadingCoeff * q).natDegree = q.natDegree :=
    Polynomial.natDegree_C_mul (Polynomial.leadingCoeff_ne_zero.mpr hp_ne)
  rw [← hrhs, ← hrev, hlhs]

private lemma not_deligne_weil_one_of_one_sub_card_mul_zeta_eq_one
    {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} (a : X ⟶ Spec (.of k))
    (hzeta : (1 - PowerSeries.C (Nat.card k : ℚ) * PowerSeries.X) * a.hasseWeilZeta = 1) :
    ¬ ∃ P : Fin (2 * 1 + 1) → Polynomial ℤ,
        (∀ i, (P i).coeff 0 = 1) ∧
        (∏ i ∈ Finset.univ.filter (fun i : Fin (2 * 1 + 1) ↦ Even i.val),
            ((P i).map (Int.castRingHom ℚ) : PowerSeries ℚ)) * a.hasseWeilZeta =
          ∏ i ∈ Finset.univ.filter (fun i : Fin (2 * 1 + 1) ↦ Odd i.val),
            ((P i).map (Int.castRingHom ℚ) : PowerSeries ℚ) ∧
        (∀ (i : Fin (2 * 1 + 1)) (ρ : ℂ),
          ((P i).map (Int.castRingHom ℂ)).IsRoot ρ →
            ‖ρ⁻¹‖ = (Nat.card k : ℝ) ^ ((i.val : ℝ) / 2)) ∧
        (∀ i : Fin (2 * 1 + 1),
          (P i).reverse.comp (Polynomial.C ((Nat.card k : ℤ) ^ 1) * Polynomial.X) =
            Polynomial.C (P i).leadingCoeff * P ⟨2 * 1 - i.val, by omega⟩) := by
  rintro ⟨P, h0, hrat, hpure, hpd⟩
  let q : ℕ := Nat.card k
  have hq2 : 2 ≤ q := Finite.one_lt_card
  have hq_real_gt : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
  have hev : Finset.univ.filter (fun i : Fin 3 ↦ Even i.val) = {0, 2} := by decide
  have hodd : Finset.univ.filter (fun i : Fin 3 ↦ Odd i.val) = {1} := by decide
  rw [hev, hodd, Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2), Finset.prod_singleton] at hrat
  let p0Q : PowerSeries ℚ := (P 0).map (Int.castRingHom ℚ)
  let p1Q : PowerSeries ℚ := (P 1).map (Int.castRingHom ℚ)
  let p2Q : PowerSeries ℚ := (P 2).map (Int.castRingHom ℚ)
  have hmul_ps : p0Q * p2Q = p1Q * (1 - PowerSeries.C (q : ℚ) * PowerSeries.X) := by
    have hz : a.hasseWeilZeta * (1 - PowerSeries.C (q : ℚ) * PowerSeries.X) = 1 := by
      rw [mul_comm]; exact hzeta
    calc
      p0Q * p2Q = (p0Q * p2Q) * 1 := (mul_one _).symm
      _ = (p0Q * p2Q) * (a.hasseWeilZeta * (1 - PowerSeries.C (q : ℚ) * PowerSeries.X)) := by
            rw [hz]
      _ = ((p0Q * p2Q) * a.hasseWeilZeta) * (1 - PowerSeries.C (q : ℚ) * PowerSeries.X) := by ring
      _ = p1Q * (1 - PowerSeries.C (q : ℚ) * PowerSeries.X) := by rw [hrat]
  have hpolyQ :
      (P 0).map (Int.castRingHom ℚ) * (P 2).map (Int.castRingHom ℚ) =
        (P 1).map (Int.castRingHom ℚ) * (1 - Polynomial.C (q : ℚ) * Polynomial.X) := by
    apply Polynomial.coe_injective
    simpa only [p0Q, p1Q, p2Q, Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one,
      Polynomial.coe_C, Polynomial.coe_X] using hmul_ps
  have hpolyC :
      (P 0).map (Int.castRingHom ℂ) * (P 2).map (Int.castRingHom ℂ) =
        (P 1).map (Int.castRingHom ℂ) * (1 - Polynomial.C (q : ℂ) * Polynomial.X) := by
    have hmap := congrArg (Polynomial.map (algebraMap ℚ ℂ)) hpolyQ
    have hcomp : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ := by ext x; simp
    have hqC : Polynomial.map (algebraMap ℚ ℂ) (Polynomial.C (q : ℚ)) = Polynomial.C (q : ℂ) := by
      simp
    simpa only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X,
      Polynomial.map_map, hcomp, hqC] using hmap
  have hqC_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have heval_qinv := congrArg (Polynomial.eval ((q : ℂ)⁻¹)) hpolyC
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_C,
    Polynomial.eval_X, mul_inv_cancel₀ hqC_ne, sub_self, mul_zero, mul_eq_zero] at heval_qinv
  have hP0_ne : ((P 0).map (Int.castRingHom ℂ)).eval ((q : ℂ)⁻¹) ≠ 0 := fun hroot0 ↦ by
    have hnorm := hpure 0 ((q : ℂ)⁻¹) hroot0
    rw [inv_inv, Complex.norm_natCast] at hnorm
    simp only [Fin.val_zero, Nat.cast_zero, zero_div, Real.rpow_zero] at hnorm
    linarith
  have hP2_root : ((P 2).map (Int.castRingHom ℂ)).IsRoot ((q : ℂ)⁻¹) :=
    heval_qinv.resolve_left hP0_ne
  have hP2_pos : 0 < (P 2).natDegree := by
    by_contra hle
    have hP2_eq1 : P 2 = 1 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_not_pos hle), h0 2, map_one]
    rw [hP2_eq1, Polynomial.map_one, Polynomial.IsRoot.def, Polynomial.eval_one] at hP2_root
    exact one_ne_zero hP2_root
  have hP0_eq_P2 : (P 0).natDegree = (P 2).natDegree := by
    simpa using natDegree_eq_of_reverse_comp_eq (h0 2)
      (by exact_mod_cast (show q ^ 1 ≠ 0 by positivity)) (hpd 2)
  have hP0C_deg : 0 < ((P 0).map (Int.castRingHom ℂ)).degree := by
    rw [Polynomial.degree_eq_natDegree (fun h0' ↦ by
      have hc := congrArg (fun f : Polynomial ℂ ↦ f.coeff 0) h0'; simp [h0 0] at hc),
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hP0_eq_P2]
    exact_mod_cast hP2_pos
  obtain ⟨ρ, hρ0⟩ := Complex.exists_root hP0C_deg
  have hρ_norm : ‖ρ⁻¹‖ = 1 := by simpa using hpure 0 ρ hρ0
  have heval_ρ := congrArg (Polynomial.eval ρ) hpolyC
  rw [Polynomial.eval_mul, hρ0, zero_mul, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    eq_comm, mul_eq_zero] at heval_ρ
  rcases heval_ρ with hρ1 | hρq
  · have hnorm1 := hpure 1 ρ hρ1
    rw [hρ_norm] at hnorm1
    have hgt : (1 : ℝ) < (q : ℝ) ^ ((1 : ℝ) / 2) := Real.one_lt_rpow hq_real_gt (by norm_num)
    simp only [Fin.val_one, Nat.cast_one] at hnorm1; linarith
  · have hqρ : (q : ℂ) * ρ = 1 := (sub_eq_zero.mp hρq).symm
    have hρ_ne : ρ ≠ 0 := fun h0' ↦ by simp [h0'] at hqρ
    have hinv : ρ⁻¹ = (q : ℂ) := by
      apply mul_left_cancel₀ hρ_ne; rw [mul_inv_cancel₀ hρ_ne, mul_comm, hqρ]
    rw [hinv, Complex.norm_natCast] at hρ_norm; linarith

private noncomputable def localizationAwayXAlgHomEquivUnits (k L : Type u) [CommRing k] [Field L]
    [Algebra k L] :
    (Localization.Away (Polynomial.X : Polynomial k) →ₐ[k] L) ≃ Lˣ where
  toFun φ :=
    Units.mk0 (φ (algebraMap (Polynomial k) _ Polynomial.X))
      (((IsLocalization.Away.algebraMap_isUnit (Polynomial.X : Polynomial k)).map φ).ne_zero)
  invFun u :=
    { toRingHom :=
        IsLocalization.Away.lift (x := (Polynomial.X : Polynomial k))
          (g := (Polynomial.aeval (u : L) : Polynomial k →ₐ[k] L).toRingHom) (by simp)
      commutes' := fun c ↦ by
        change IsLocalization.Away.lift (x := (Polynomial.X : Polynomial k))
          (g := (Polynomial.aeval (u : L) : Polynomial k →ₐ[k] L).toRingHom) (by simp)
          (algebraMap (Polynomial k) _ (Polynomial.C c)) = algebraMap k L c
        rw [IsLocalization.Away.lift_eq]; simp }
  left_inv φ := by
    have hne : φ (algebraMap (Polynomial k) _ Polynomial.X) ≠ 0 :=
      ((IsLocalization.Away.algebraMap_isUnit (Polynomial.X : Polynomial k)).map φ).ne_zero
    apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial k))
    apply Polynomial.ringHom_ext
    · intro x
      change IsLocalization.Away.lift (x := (Polynomial.X : Polynomial k))
        (g := (Polynomial.aeval _ : Polynomial k →ₐ[k] L).toRingHom) (by simp [hne])
        (algebraMap (Polynomial k) _ (Polynomial.C x)) =
        φ (algebraMap (Polynomial k) _ (Polynomial.C x))
      rw [IsLocalization.Away.lift_eq, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.aeval_C, ← φ.commutes x, IsScalarTower.algebraMap_apply k (Polynomial k),
        Polynomial.algebraMap_eq]
    · change IsLocalization.Away.lift (x := (Polynomial.X : Polynomial k))
        (g := (Polynomial.aeval _ : Polynomial k →ₐ[k] L).toRingHom) (by simp [hne])
        (algebraMap (Polynomial k) _ Polynomial.X) = φ (algebraMap (Polynomial k) _ Polynomial.X)
      rw [IsLocalization.Away.lift_eq]; simp
  right_inv u := by
    ext
    change IsLocalization.Away.lift (x := (Polynomial.X : Polynomial k))
      (g := (Polynomial.aeval (u : L) : Polynomial k →ₐ[k] L).toRingHom) (by simp)
      (algebraMap (Polynomial k) _ Polynomial.X) = (u : L)
    rw [IsLocalization.Away.lift_eq]; simp

/-- The punctured affine line $\mathbb{G}_{m, k} \to \mathrm{Spec}\,k$ is smooth of pure relative
dimension `1`. -/
instance instSmoothOfRelativeDimensionPuncturedAffineLineHom (k : Type u) [Field k] :
    SmoothOfRelativeDimension 1 (puncturedAffineLineHom k) := by
  have hpoly : Algebra.IsStandardSmoothOfRelativeDimension 1 k (Polynomial k) := by
    have : Algebra.IsStandardSmoothOfRelativeDimension 1 k (MvPolynomial PUnit.{u + 1} k) := by
      simpa using Algebra.IsStandardSmoothOfRelativeDimension.mvPolynomial k PUnit.{u + 1}
    exact Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv (n := 1)
      (MvPolynomial.uniqueAlgEquiv k PUnit.{u + 1})
  have hA1 : SmoothOfRelativeDimension 1 (Spec.algebraMap k (Polynomial k)) := by
    rw [Spec.algebraMap, HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)]
    exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
      ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap (n := 1)).mpr hpoly)
  rw [puncturedAffineLineHom_def]
  exact inferInstanceAs
    (SmoothOfRelativeDimension (0 + 1) (puncturedAffineLineι k ≫ Spec.algebraMap k (Polynomial k)))

/-- For any field `L` over `k`, the punctured affine line `puncturedAffineLineHom k` has
`Nat.card L - 1` `L`-rational points. -/
theorem numberOfRationalPoints_puncturedAffineLine (k L : Type u) [Field k] [Field L]
    [Algebra k L] :
    (puncturedAffineLineHom k).numberOfRationalPoints L = Nat.card L - 1 := by
  classical
  let A := Localization.Away (Polynomial.X : Polynomial k)
  have hhom : puncturedAffineLineHom k = Spec.map (CommRingCat.ofHom (algebraMap k A)) := by
    rw [puncturedAffineLineHom_def, puncturedAffineLineι_def]
    change Spec.map (CommRingCat.ofHom (algebraMap (Polynomial k) A)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k))) =
      Spec.map (CommRingCat.ofHom (algebraMap k A))
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have hcard : (puncturedAffineLineHom k).numberOfRationalPoints L = Nat.card (A →ₐ[k] L) := by
    rw [hhom]
    exact Scheme.Hom.numberOfRationalPoints_spec_eq_natCard_algHom A L
  rw [hcard, Nat.card_congr (localizationAwayXAlgHomEquivUnits k L)]
  by_cases hfin : Finite L
  · have := Fintype.ofFinite L
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_units]
  · have hinf : Infinite L := not_finite_iff_infinite.mp hfin
    have hinfU : Infinite Lˣ := by
      by_contra h
      rw [not_infinite_iff_finite] at h
      refine hfin (Finite.of_injective
        (fun x : L ↦ if hx : x = 0 then (none : Option Lˣ) else some (Units.mk0 x hx)) ?_)
      intro a b hab
      by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp_all [Units.ext_iff]
    rw [Nat.card_eq_zero_of_infinite, Nat.card_eq_zero_of_infinite]

/-- Rationality of the Hasse–Weil zeta series of the punctured affine line `𝔾_{m, k}`:
`(1 - C |k| * X) * Z(𝔾_{m, k} / k, X) = 1 - X`. -/
theorem hasseWeilZeta_puncturedAffineLine (k : Type u) [Field k] [Finite k] :
    (1 - PowerSeries.C (Nat.card k : ℚ) * PowerSeries.X) *
      (puncturedAffineLineHom k).hasseWeilZeta = 1 - PowerSeries.X := by
  have hext (n : ℕ) (hn : n ≠ 0) :
      ((puncturedAffineLineHom k).extensionPointCount n : ℚ) = (Nat.card k : ℚ) ^ n - 1 := by
    have : CharP k (ringChar k) := ringChar.charP k; have : NeZero n := ⟨hn⟩
    rw [(puncturedAffineLineHom k).extensionPointCount_of_neZero n,
      numberOfRationalPoints_puncturedAffineLine, Nat.card_congr Equiv.ulift,
      FiniteField.natCard_extension,
      Nat.cast_sub (Nat.one_le_pow n (Nat.card k) Nat.card_pos), Nat.cast_pow, Nat.cast_one]
  have h1 :
      (1 - PowerSeries.C (Nat.card k : ℚ) * PowerSeries.X) *
        ((puncturedAffineLineHom k).hasseWeilZeta *
          PowerSeries.seqZeta (fun n ↦ (1 : ℚ) ^ n)) = 1 := by
    have h2 : (puncturedAffineLineHom k).hasseWeilZeta *
        PowerSeries.seqZeta (fun n ↦ (1 : ℚ) ^ n) =
        PowerSeries.seqZeta (fun n ↦ (Nat.card k : ℚ) ^ n) := by
      rw [Scheme.Hom.hasseWeilZeta_def, ← PowerSeries.seqZeta_add_apply]
      exact PowerSeries.seqZeta_congr fun n hn ↦ by rw [hext n hn, one_pow, sub_add_cancel]
    rw [h2, mul_comm]; exact PowerSeries.seqZeta_geom_mul_one_sub (Nat.card k : ℚ)
  have hseq1 : PowerSeries.seqZeta (fun n ↦ (1 : ℚ) ^ n) * (1 - PowerSeries.X) = 1 := by
    simpa using PowerSeries.seqZeta_geom_mul_one_sub (1 : ℚ)
  calc
    (1 - PowerSeries.C (Nat.card k : ℚ) * PowerSeries.X) *
        (puncturedAffineLineHom k).hasseWeilZeta
        = ((1 - PowerSeries.C (Nat.card k : ℚ) * PowerSeries.X) *
            ((puncturedAffineLineHom k).hasseWeilZeta *
              PowerSeries.seqZeta (fun n ↦ (1 : ℚ) ^ n))) * (1 - PowerSeries.X) := by
          rw [mul_assoc, mul_assoc, hseq1, mul_one]
    _ = 1 - PowerSeries.X := by rw [h1, one_mul]

/-- **Sharpness counterexample 1 (non-proper smooth curve `𝔾_{m, k}`)**: the punctured affine line
`puncturedAffineLineHom k` is smooth of dimension `1` over `Spec (.of k)` yet fails the `d = 1`
conclusion of `deligne_weil_theorem` under standard Lean axioms. -/
theorem not_deligne_weil_puncturedAffineLine (k : Type u) [Field k] [Finite k] :
    ¬ ∃ P : Fin (2 * 1 + 1) → Polynomial ℤ,
        (∀ i, (P i).coeff 0 = 1) ∧
        (∏ i ∈ Finset.univ.filter (fun i : Fin (2 * 1 + 1) ↦ Even i.val),
            ((P i).map (Int.castRingHom ℚ) : PowerSeries ℚ)) *
            (puncturedAffineLineHom k).hasseWeilZeta =
          ∏ i ∈ Finset.univ.filter (fun i : Fin (2 * 1 + 1) ↦ Odd i.val),
            ((P i).map (Int.castRingHom ℚ) : PowerSeries ℚ) ∧
        (∀ (i : Fin (2 * 1 + 1)) (ρ : ℂ),
          ((P i).map (Int.castRingHom ℂ)).IsRoot ρ →
            ‖ρ⁻¹‖ = (Nat.card k : ℝ) ^ ((i.val : ℝ) / 2)) ∧
        (∀ i : Fin (2 * 1 + 1),
          (P i).reverse.comp (Polynomial.C ((Nat.card k : ℤ) ^ 1) * Polynomial.X) =
            Polynomial.C (P i).leadingCoeff * P ⟨2 * 1 - i.val, by omega⟩) := by
  rintro ⟨P, _, hrat, hpure, _⟩
  let q : ℕ := Nat.card k
  have hq2 : 2 ≤ q := Finite.one_lt_card
  have hev : Finset.univ.filter (fun i : Fin 3 ↦ Even i.val) = {0, 2} := by decide
  have hodd : Finset.univ.filter (fun i : Fin 3 ↦ Odd i.val) = {1} := by decide
  rw [hev, hodd, Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2), Finset.prod_singleton] at hrat
  let p0Q : PowerSeries ℚ := (P 0).map (Int.castRingHom ℚ)
  let p1Q : PowerSeries ℚ := (P 1).map (Int.castRingHom ℚ)
  let p2Q : PowerSeries ℚ := (P 2).map (Int.castRingHom ℚ)
  have hmul_ps :
      (p0Q * p2Q) * (1 - PowerSeries.X) = p1Q * (1 - PowerSeries.C (q : ℚ) * PowerSeries.X) := by
    calc
      (p0Q * p2Q) * (1 - PowerSeries.X)
          = (p0Q * p2Q) * ((1 - PowerSeries.C (q : ℚ) * PowerSeries.X) *
                (puncturedAffineLineHom k).hasseWeilZeta) := by
            rw [hasseWeilZeta_puncturedAffineLine]
      _ = ((p0Q * p2Q) * (puncturedAffineLineHom k).hasseWeilZeta) *
              (1 - PowerSeries.C (q : ℚ) * PowerSeries.X) := by ring
      _ = p1Q * (1 - PowerSeries.C (q : ℚ) * PowerSeries.X) := by rw [hrat]
  have hpolyQ :
      (P 0).map (Int.castRingHom ℚ) * (P 2).map (Int.castRingHom ℚ) * (1 - Polynomial.X) =
        (P 1).map (Int.castRingHom ℚ) * (1 - Polynomial.C (q : ℚ) * Polynomial.X) := by
    apply Polynomial.coe_injective
    simpa only [p0Q, p1Q, p2Q, Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one,
      Polynomial.coe_C, Polynomial.coe_X] using hmul_ps
  have heval1 := congrArg (Polynomial.eval (1 : ℚ)) hpolyQ
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
    Polynomial.eval_C, sub_self, mul_zero, mul_one] at heval1
  have h1q : (1 : ℚ) - (q : ℚ) ≠ 0 := by
    have : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq2
    linarith
  have hroot1Q : ((P 1).map (Int.castRingHom ℚ)).IsRoot 1 :=
    (mul_eq_zero.mp heval1.symm).resolve_right h1q
  have hroot1C : ((P 1).map (Int.castRingHom ℂ)).IsRoot 1 := by
    have hmap := congrArg (algebraMap ℚ ℂ) hroot1Q
    rw [Polynomial.IsRoot.def]
    simpa [Polynomial.eval_map, Polynomial.eval₂_map] using hmap
  have hnorm1 := hpure 1 1 hroot1C
  simp only [inv_one, norm_one, Fin.val_one, Nat.cast_one] at hnorm1
  have hgt : (1 : ℝ) < (q : ℝ) ^ ((1 : ℝ) / 2) :=
    Real.one_lt_rpow (by exact_mod_cast (show 1 < q by omega)) (by norm_num)
  linarith

/-- **Sharpness counterexample 2 (non-proper smooth curve `𝔸^1_k`)**: the affine line
`𝔸(ULift.{u} (Fin 1); Spec (.of k)) ↘ Spec (.of k)` is smooth of relative dimension `1` over
`Spec (.of k)` yet fails the `d = 1` conclusion of `deligne_weil_theorem` in Lean with standard
axioms. -/
theorem not_deligne_weil_affineLine (k : Type u) [Field k] [Finite k] :
    ¬ ∃ P : Fin (2 * 1 + 1) → Polynomial ℤ,
        (∀ i, (P i).coeff 0 = 1) ∧
        (∏ i ∈ Finset.univ.filter (fun i : Fin (2 * 1 + 1) ↦ Even i.val),
            ((P i).map (Int.castRingHom ℚ) : PowerSeries ℚ)) *
            (𝔸(ULift.{u} (Fin 1); Spec (.of k)) ↘ Spec (.of k)).hasseWeilZeta =
          ∏ i ∈ Finset.univ.filter (fun i : Fin (2 * 1 + 1) ↦ Odd i.val),
            ((P i).map (Int.castRingHom ℚ) : PowerSeries ℚ) ∧
        (∀ (i : Fin (2 * 1 + 1)) (ρ : ℂ),
          ((P i).map (Int.castRingHom ℂ)).IsRoot ρ →
            ‖ρ⁻¹‖ = (Nat.card k : ℝ) ^ ((i.val : ℝ) / 2)) ∧
        (∀ i : Fin (2 * 1 + 1),
          (P i).reverse.comp (Polynomial.C ((Nat.card k : ℤ) ^ 1) * Polynomial.X) =
            Polynomial.C (P i).leadingCoeff * P ⟨2 * 1 - i.val, by omega⟩) := by
  refine not_deligne_weil_one_of_one_sub_card_mul_zeta_eq_one
    (𝔸(ULift.{u} (Fin 1); Spec (.of k)) ↘ Spec (.of k)) ?_
  simpa [mul_comm, pow_one] using Scheme.Hom.hasseWeilZeta_affineSpace_mul_one_sub (F := k) 1

/-- The defining ternary cubic polynomial `X₁² X₂ + X₀ X₁ X₂ - X₀³` of the split nodal plane cubic
over any commutative ring `k`. -/
noncomputable def nodalCubicPoly (k : Type u) [CommRing k] : MvPolynomial (Fin 3) k :=
  MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 +
    MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 - MvPolynomial.X 0 ^ 3

/-- Unfolding lemma for `AlgebraicGeometry.nodalCubicPoly`. -/
theorem nodalCubicPoly_def (k : Type u) [CommRing k] :
    nodalCubicPoly k =
      MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 +
        MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 - MvPolynomial.X 0 ^ 3 :=
  rfl

/-- Algebra-evaluation formula for `AlgebraicGeometry.nodalCubicPoly`. -/
@[simp, grind =]
theorem aeval_nodalCubicPoly {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]
    (v : Fin 3 → A) :
    MvPolynomial.aeval v (nodalCubicPoly k) = v 1 ^ 2 * v 2 + v 0 * v 1 * v 2 - v 0 ^ 3 := by
  rw [nodalCubicPoly_def]; simp

/-- Ring-evaluation formula for `AlgebraicGeometry.nodalCubicPoly`. -/
@[simp, grind =]
theorem eval_nodalCubicPoly {k : Type u} [CommRing k] (v : Fin 3 → k) :
    MvPolynomial.eval v (nodalCubicPoly k) = v 1 ^ 2 * v 2 + v 0 * v 1 * v 2 - v 0 ^ 3 := by
  rw [nodalCubicPoly_def]; simp

/-- `nodalCubicPoly k` is homogeneous of degree `3`. -/
theorem isHomogeneous_nodalCubicPoly (k : Type u) [CommRing k] :
    (nodalCubicPoly k).IsHomogeneous 3 := by
  rw [nodalCubicPoly_def]
  have h1 : (MvPolynomial.X (1 : Fin 3) ^ 2 * MvPolynomial.X 2 :
      MvPolynomial (Fin 3) k).IsHomogeneous 3 := by
    simpa using ((MvPolynomial.isHomogeneous_X k (1 : Fin 3)).pow 2).mul
      (MvPolynomial.isHomogeneous_X k (2 : Fin 3))
  have h2 : (MvPolynomial.X (0 : Fin 3) * MvPolynomial.X 1 * MvPolynomial.X 2 :
      MvPolynomial (Fin 3) k).IsHomogeneous 3 := by
    simpa using ((MvPolynomial.isHomogeneous_X k (0 : Fin 3)).mul
      (MvPolynomial.isHomogeneous_X k (1 : Fin 3))).mul
      (MvPolynomial.isHomogeneous_X k (2 : Fin 3))
  have h3 : (MvPolynomial.X (0 : Fin 3) ^ 3 : MvPolynomial (Fin 3) k).IsHomogeneous 3 := by
    simpa using (MvPolynomial.isHomogeneous_X k (0 : Fin 3)).pow 3
  exact (h1.add h2).sub h3

/-- The split nodal plane cubic `V_+(X₁² X₂ + X₀ X₁ X₂ - X₀³) ⊂ ℙ²_k` as a projective hypersurface
scheme over `Spec (.of k)`. -/
noncomputable def nodalCubic (k : Type u) [CommRing k] : Scheme.{u} :=
  TauCeti.AlgebraicGeometry.projectiveHypersurface (isHomogeneous_nodalCubicPoly k)

/-- Unfolding lemma for `AlgebraicGeometry.nodalCubic`. -/
theorem nodalCubic_def (k : Type u) [CommRing k] :
    nodalCubic k =
      TauCeti.AlgebraicGeometry.projectiveHypersurface (isHomogeneous_nodalCubicPoly k) :=
  rfl

/-- `nodalCubic k` is a scheme over `Spec (.of k)`. -/
noncomputable instance instOverNodalCubic (k : Type u) [CommRing k] :
    (nodalCubic k).Over (Spec (.of k)) :=
  inferInstanceAs
    ((TauCeti.AlgebraicGeometry.projectiveHypersurface (isHomogeneous_nodalCubicPoly k)).Over
      (Spec (.of k)))

/-- The structure morphism `nodalCubic k ⟶ Spec (.of k)` of the split nodal plane cubic. -/
noncomputable def nodalCubicToSpec (k : Type u) [CommRing k] : nodalCubic k ⟶ Spec (.of k) :=
  nodalCubic k ↘ Spec (.of k)

/-- Unfolding lemma for `AlgebraicGeometry.nodalCubicToSpec`. -/
theorem nodalCubicToSpec_def (k : Type u) [CommRing k] :
    nodalCubicToSpec k = (nodalCubic k ↘ Spec (.of k)) :=
  rfl

/-- The split nodal plane cubic is proper over `Spec (.of k)`. -/
instance instIsProperNodalCubicToSpec (k : Type u) [CommRing k] :
    IsProper (nodalCubicToSpec k) :=
  inferInstanceAs
    (IsProper
      (TauCeti.AlgebraicGeometry.projectiveHypersurface (isHomogeneous_nodalCubicPoly k) ↘
        Spec (.of k)))

private noncomputable def nodalCubicParamEquiv (k L : Type u) [CommRing k] [Field L]
    [Algebra k L] :
    L ≃ (nodalCubicPoly k).projectiveZeroSet L := by
  classical
  let toVec : L → (Fin 3 → L) := fun t ↦
    if t = 0 then ![0, 1, 0]
    else if t = -1 then ![0, 0, 1]
    else ![t * (t + 1), t ^ 2 * (t + 1), 1]
  have hne : ∀ t : L, toVec t ≠ 0 := fun t ↦ by
    dsimp only [toVec]; split_ifs
    · exact fun h ↦ one_ne_zero (congrFun h 1)
    · exact fun h ↦ one_ne_zero (congrFun h 2)
    · exact fun h ↦ one_ne_zero (congrFun h 2)
  have hmem : ∀ t : L, Projectivization.mk L (toVec t) (hne t) ∈
      (nodalCubicPoly k).projectiveZeroSet L := fun t ↦ by
    rw [(isHomogeneous_nodalCubicPoly k).mem_projectiveZeroSet_mk_iff (hne t), aeval_nodalCubicPoly]
    dsimp only [toVec]; split_ifs <;> simp; ring
  let invFun : (nodalCubicPoly k).projectiveZeroSet L → L := fun p ↦
    if p.val.rep 2 = 0 then 0 else if p.val.rep 0 = 0 then -1 else p.val.rep 1 / p.val.rep 0
  refine
    { toFun := fun t ↦ ⟨Projectivization.mk L (toVec t) (hne t), hmem t⟩
      invFun := invFun
      left_inv := fun t ↦ ?_
      right_inv := fun p ↦ ?_ }
  · dsimp only [invFun]
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff L _ _ _ _).mp
      (Projectivization.mk_rep (Projectivization.mk L (toVec t) (hne t)))
    have hc_ne : (c : L) ≠ 0 := c.ne_zero
    have hv (i : Fin 3) : (Projectivization.mk L (toVec t) (hne t)).rep i =
        (c : L) * toVec t i := (congrFun hc i).symm
    by_cases ht0 : t = 0
    · have hv2 : (Projectivization.mk L (toVec t) (hne t)).rep 2 = 0 := by
        rw [hv 2]; simp [toVec, ht0]
      simp only [hv2, ↓reduceIte]; exact ht0.symm
    · by_cases ht1 : t = -1
      · have hv2 : (Projectivization.mk L (toVec t) (hne t)).rep 2 ≠ 0 := by
          rw [hv 2]; simp [toVec, ht1, hc_ne]
        have hv0 : (Projectivization.mk L (toVec t) (hne t)).rep 0 = 0 := by
          rw [hv 0]; simp [toVec, ht1]
        simp only [hv2, hv0, ↓reduceIte]; exact ht1.symm
      · have htp1 : t + 1 ≠ 0 := fun h ↦ ht1 (eq_neg_of_add_eq_zero_left h)
        have hv2 : (Projectivization.mk L (toVec t) (hne t)).rep 2 ≠ 0 := by
          rw [hv 2]; simp [toVec, ht0, ht1, hc_ne]
        have hv0 : (Projectivization.mk L (toVec t) (hne t)).rep 0 ≠ 0 := by
          rw [hv 0]; simp [toVec, ht0, ht1, hc_ne, htp1]
        simp only [hv2, hv0, ↓reduceIte]
        rw [hv 1, hv 0]
        simp only [toVec, ht0, ht1, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp [hc_ne, ht0, htp1]
  · ext1
    change Projectivization.mk L (toVec (invFun p)) (hne (invFun p)) = p.val
    set v := p.val.rep
    have hv_ne : v ≠ 0 := p.val.rep_ne_zero
    have hpoly : v 1 ^ 2 * v 2 + v 0 * v 1 * v 2 - v 0 ^ 3 = 0 := by
      have hp := ((isHomogeneous_nodalCubicPoly k).mem_projectiveZeroSet_iff_aeval_rep p.val).mp
          p.property
      rwa [aeval_nodalCubicPoly] at hp
    conv_rhs => rw [← p.val.mk_rep]
    rw [Projectivization.mk_eq_mk_iff]
    dsimp only [invFun]
    change ∃ c : Lˣ, c • v = toVec (if v 2 = 0 then 0 else if v 0 = 0 then -1 else v 1 / v 0)
    by_cases hv2 : v 2 = 0
    · simp only [hv2, ↓reduceIte]
      have hv0 : v 0 = 0 := by
        rw [hv2] at hpoly; exact eq_zero_of_pow_eq_zero (by linear_combination -hpoly : v 0 ^ 3 = 0)
      have hv1 : v 1 ≠ 0 := fun h1 ↦ hv_ne (funext fun i ↦ by fin_cases i <;> assumption)
      refine ⟨(Units.mk0 (v 1) hv1)⁻¹, funext fun i ↦ ?_⟩
      fin_cases i
      · change (v 1)⁻¹ * v 0 = toVec 0 0; simp [toVec, hv0]
      · change (v 1)⁻¹ * v 1 = toVec 0 1
        dsimp only [toVec]; simp [inv_mul_cancel₀ hv1]
      · change (v 1)⁻¹ * v 2 = toVec 0 2; simp [toVec, hv2]
    · by_cases hv0 : v 0 = 0
      · simp only [hv2, hv0, ↓reduceIte]
        have hv1 : v 1 = 0 := by
          rw [hv0] at hpoly
          have hsq : v 1 ^ 2 * v 2 = 0 := by linear_combination hpoly
          exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hsq).resolve_right hv2)
        have hm1 : (-1 : L) ≠ 0 := neg_ne_zero.mpr one_ne_zero
        refine ⟨(Units.mk0 (v 2) hv2)⁻¹, funext fun i ↦ ?_⟩
        fin_cases i
        · change (v 2)⁻¹ * v 0 = toVec (-1) 0; simp [toVec, hm1, hv0]
        · change (v 2)⁻¹ * v 1 = toVec (-1) 1; simp [toVec, hm1, hv1]
        · change (v 2)⁻¹ * v 2 = toVec (-1) 2
          dsimp only [toVec]; simp [hm1, inv_mul_cancel₀ hv2]
      · simp only [hv2, hv0, ↓reduceIte]
        set t : L := v 1 / v 0
        have ht_eq : t * (t + 1) = v 0 / v 2 := by
          have : v 1 ^ 2 * v 2 + v 0 * v 1 * v 2 = v 0 ^ 3 := sub_eq_zero.mp hpoly
          dsimp only [t]; field_simp [hv0, hv2]; linear_combination this
        have ht0 : t ≠ 0 := fun h0' ↦ by
          rw [h0', zero_mul] at ht_eq; exact (div_ne_zero hv0 hv2) ht_eq.symm
        have ht1 : t ≠ -1 := fun h1' ↦ by
          rw [h1', neg_add_cancel, mul_zero] at ht_eq; exact (div_ne_zero hv0 hv2) ht_eq.symm
        refine ⟨(Units.mk0 (v 2) hv2)⁻¹, funext fun i ↦ ?_⟩
        fin_cases i
        · change (v 2)⁻¹ * v 0 = toVec t 0
          simp only [toVec, ht0, ht1, ↓reduceIte, Matrix.cons_val_zero]; rw [ht_eq, div_eq_inv_mul]
        · change (v 2)⁻¹ * v 1 = toVec t 1
          simp only [toVec, ht0, ht1, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_zero]
          have hsq : t ^ 2 * (t + 1) = t * (t * (t + 1)) := by ring
          rw [hsq, ht_eq]; dsimp only [t]; field_simp [hv0, hv2]
        · change (v 2)⁻¹ * v 2 = toVec t 2
          dsimp only [toVec]; simp [ht0, ht1, inv_mul_cancel₀ hv2]

open TauCeti.AlgebraicGeometry.projectiveHypersurface in
/-- Over every field `L` over `k` (in all characteristics, including characteristics `2` and `3`),
the split nodal plane cubic `nodalCubicToSpec k` has exactly `Nat.card L` `L`-rational points. -/
theorem numberOfRationalPoints_nodalCubic (k L : Type u) [CommRing k] [Field L] [Algebra k L] :
    (nodalCubicToSpec k).numberOfRationalPoints L = Nat.card L := by
  change (TauCeti.AlgebraicGeometry.projectiveHypersurface (isHomogeneous_nodalCubicPoly k) ↘
      Spec (.of k)).numberOfRationalPoints L = Nat.card L
  rw [numberOfRationalPoints_eq_natCard_projectiveZeroSet (isHomogeneous_nodalCubicPoly k) L]
  exact (Nat.card_congr (nodalCubicParamEquiv k L)).symm

/-- Rationality of the Hasse–Weil zeta series of the split nodal plane cubic over a finite field
`k`: `(1 - C |k| * X) * Z(nodalCubic k / k, X) = 1`. -/
theorem hasseWeilZeta_nodalCubic (k : Type u) [Field k] [Finite k] :
    (1 - PowerSeries.C (Nat.card k : ℚ) * PowerSeries.X) *
      (nodalCubicToSpec k).hasseWeilZeta = 1 := by
  have h1 : (nodalCubicToSpec k).hasseWeilZeta =
      PowerSeries.seqZeta (fun n ↦ (Nat.card k : ℚ) ^ n) := by
    rw [Scheme.Hom.hasseWeilZeta_def]
    refine PowerSeries.seqZeta_congr fun n hn ↦ ?_
    have : CharP k (ringChar k) := ringChar.charP k; have : NeZero n := ⟨hn⟩
    rw [(nodalCubicToSpec k).extensionPointCount_of_neZero n,
      numberOfRationalPoints_nodalCubic, Nat.card_congr Equiv.ulift,
      FiniteField.natCard_extension, Nat.cast_pow]
  rw [h1, mul_comm]; exact PowerSeries.seqZeta_geom_mul_one_sub (Nat.card k : ℚ)

/-- **Sharpness counterexample 3 (proper singular curve)**: the split nodal plane cubic
`nodalCubicToSpec k` is proper over `Spec (.of k)` yet fails the `d = 1` conclusion of
`deligne_weil_theorem` under standard Lean axioms (in every characteristic). -/
theorem not_deligne_weil_nodalCubic (k : Type u) [Field k] [Finite k] :
    ¬ ∃ P : Fin (2 * 1 + 1) → Polynomial ℤ,
        (∀ i, (P i).coeff 0 = 1) ∧
        (∏ i ∈ Finset.univ.filter (fun i : Fin (2 * 1 + 1) ↦ Even i.val),
            ((P i).map (Int.castRingHom ℚ) : PowerSeries ℚ)) *
            (nodalCubicToSpec k).hasseWeilZeta =
          ∏ i ∈ Finset.univ.filter (fun i : Fin (2 * 1 + 1) ↦ Odd i.val),
            ((P i).map (Int.castRingHom ℚ) : PowerSeries ℚ) ∧
        (∀ (i : Fin (2 * 1 + 1)) (ρ : ℂ),
          ((P i).map (Int.castRingHom ℂ)).IsRoot ρ →
            ‖ρ⁻¹‖ = (Nat.card k : ℝ) ^ ((i.val : ℝ) / 2)) ∧
        (∀ i : Fin (2 * 1 + 1),
          (P i).reverse.comp (Polynomial.C ((Nat.card k : ℤ) ^ 1) * Polynomial.X) =
            Polynomial.C (P i).leadingCoeff * P ⟨2 * 1 - i.val, by omega⟩) :=
  not_deligne_weil_one_of_one_sub_card_mul_zeta_eq_one (nodalCubicToSpec k)
    (hasseWeilZeta_nodalCubic k)

end SharpnessCounterexamples

end AlgebraicGeometry
