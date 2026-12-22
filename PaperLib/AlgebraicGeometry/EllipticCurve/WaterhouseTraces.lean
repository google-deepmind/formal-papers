/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount

import PaperLib.AlgebraicGeometry.EllipticCurve.EisensteinCM
import PaperLib.AlgebraicGeometry.EllipticCurve.SpecialAut
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.NumberTheory.SumTwoSquares
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FinitePoint
import TauCeti.AlgebraicGeometry.EllipticCurve.CurveX3SubX
import TauCeti.AlgebraicGeometry.EllipticCurve.HasseBound
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Charpoly
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Supersingular
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Supersingular
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Supersingular

/-!
# Waterhouse's Theorem on Frobenius Traces and Finite-Field Point-Count Bounds

This module formalizes Waterhouse's classification of possible Frobenius traces of elliptic curves
over finite fields under standard Lean axioms, together with general Hasse point-count bounds,
order-divisibility obstructions for group embeddings $\mathbb{Z}/m\mathbb{Z} \times
\mathbb{Z}/n\mathbb{Z} \hookrightarrow W(F)$, and finite-field supersingular trace specializations.

## Main results

- `PaperLib.WeierstrassCurve.frobeniusTrace_waterhouse_cases`: **Waterhouse's theorem**. For an
  elliptic curve $W$ over a finite field $F$ of characteristic $p$ with $\lvert F\rvert = p^a$, the
  Frobenius trace $\beta = p^a + 1 - \lvert W(F)\rvert$ satisfies one of the six Waterhouse
  conditions:
  1. $\gcd(\beta, p) = 1$ (ordinary),
  2. $a$ even and $\beta = \pm 2 p^{a/2}$,
  3. $a$ even, $p \not\equiv 1 \pmod{3}$, and $\beta = \pm p^{a/2}$,
  4. $a$ odd, $p \in \{2, 3\}$, and $\beta = \pm p^{(a+1)/2}$,
  5. $a$ odd and $\beta = 0$,
  6. $a$ even, $p \not\equiv 1 \pmod{4}$, and $\beta = 0$.
- `PaperLib.WeierstrassCurve.card_point_le_add_one_add_natSqrt`,
  `PaperLib.WeierstrassCurve.add_one_sub_natSqrt_le_card_point`: general Hasse upper and lower
  bounds on $\lvert W(F)\rvert$ for an arbitrary finite field $F$ of order $q = \lvert F\rvert$.
- `PaperLib.WeierstrassCurve.not_dvd_card_point_of_hasse_upper`,
  `PaperLib.WeierstrassCurve.not_injective_addMonoidHom_prod_zmod_of_not_dvd_card_point`,
  `PaperLib.WeierstrassCurve.not_injective_addMonoidHom_prod_zmod_of_hasse_upper`: general
  divisibility and $\mathbb{Z}/m\mathbb{Z} \times \mathbb{Z}/n\mathbb{Z}$ group-embedding
  obstructions for elliptic curves over arbitrary finite fields.
- `PaperLib.WeierstrassCurve.frobeniusTrace_mem_supersingular_of_even`: for an elliptic curve $W$
  over a finite field $F$ of characteristic $p$ and cardinality $p^{2m}$ whose Frobenius trace is
  divisible by $p$, $\beta \in \{0, \pm p^m, \pm 2 p^m\}$ (with sharper congruence restrictions when
  $p \equiv 1 \pmod{3}$ or $p \equiv 1 \pmod{4}$).

## References

- M. Deuring, *Die Typen der Multiplikatorenringe elliptischer Funktionenkörper*,
  Abh. Math. Sem. Univ. Hamburg **14** (1941), 197–272.
- W. C. Waterhouse, *Abelian varieties over finite fields*,
  Ann. Sci. École Norm. Sup. (4) **2** (1969), 521–560.
- R. Schoof, *Nonsingular plane cubic curves over finite fields*,
  J. Combin. Theory Ser. A **46** (1987), 183–211.
- J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed.,
  Graduate Texts in Mathematics, vol. 106, Springer, 2009.
- N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*,
  Princeton University Press, 1985.
* Maarten Derickx, Filip Najman, *Classification of torsion of elliptic curves over quartic
  fields*, arXiv:2412.16016 (2024) (source licensed under CC BY 4.0).
-/

open Polynomial TauCeti.Isogeny _root_.WeierstrassCurve

namespace PaperLib.WeierstrassCurve

/-! ### Arithmetic helpers: Eisenstein norm representation for $p \equiv 1 \pmod{3}$ -/

section PrimeNormHelpers

private lemma exists_cubeRoot_mod_prime {p : ℕ} [Fact p.Prime] (hp : p % 3 = 1) :
    ∃ ζ : ZMod p, ζ ^ 2 + ζ + 1 = 0 := by
  let _ : Fintype (ZMod p)ˣ := inferInstance
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  set m : ℕ := (p - 1) / 3
  have hm3 : 3 * m = p - 1 := by omega
  have hp_ge : 4 ≤ p := by
    have h2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    omega
  have hm_pos : 0 < m := by omega
  set c : ZMod p := ((g ^ m : (ZMod p)ˣ) : ZMod p)
  have hc3 : c ^ 3 = 1 := by
    have hpow : (g ^ m) ^ 3 = 1 := by
      rw [← pow_mul, mul_comm, hm3, ← hord, pow_orderOf_eq_one]
    have hval := congrArg (fun u : (ZMod p)ˣ ↦ (u : ZMod p)) hpow
    simpa [c, Units.val_pow_eq_pow_val] using hval
  have hc1 : c ≠ 1 := by
    intro h1
    have hgu : g ^ m = 1 := Units.ext (by simpa [c] using h1)
    have hdvd : orderOf g ∣ m := orderOf_dvd_iff_pow_eq_one.mpr hgu
    rw [hord] at hdvd
    have hle : p - 1 ≤ m := Nat.le_of_dvd hm_pos hdvd
    omega
  have hc_quad : c ^ 2 + c + 1 = 0 := by
    have hfac : (c - 1) * (c ^ 2 + c + 1) = 0 := by linear_combination hc3
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hc1)
  exact ⟨c, hc_quad⟩

private lemma exists_eisenstein_norm_eq_prime {p : ℕ} [Fact p.Prime] (hp : p % 3 = 1) :
    ∃ r s : ℤ, r ^ 2 - r * s + s ^ 2 = p := by
  classical
  have hp_prime : p.Prime := Fact.out
  obtain ⟨c, hc_quad⟩ := exists_cubeRoot_mod_prime hp
  set K : ℕ := Nat.sqrt p
  have hK_gt : p < (K + 1) ^ 2 := Nat.lt_succ_sqrt' p
  let S : Finset (ℕ × ℕ) := Finset.Iic K ×ˢ Finset.Iic K
  have hS_card : S.card = (K + 1) ^ 2 := by
    simp [S, Finset.card_product, Nat.card_Iic, sq]
  let f : ℕ × ℕ → ZMod p := fun xy ↦ (xy.1 : ZMod p) - c * (xy.2 : ZMod p)
  have hlt : (Finset.univ : Finset (ZMod p)).card < S.card := by
    rw [Finset.card_univ, ZMod.card, hS_card]
    exact hK_gt
  obtain ⟨⟨x₁, y₁⟩, hx₁, ⟨x₂, y₂⟩, hx₂, hne, hfeq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (f := f) hlt fun _ _ ↦ Finset.mem_univ _
  set r : ℤ := (x₁ : ℤ) - (x₂ : ℤ)
  set s : ℤ := (y₁ : ℤ) - (y₂ : ℤ)
  have hx₁K : x₁ ≤ K := (Finset.mem_Iic.mp (Finset.mem_product.mp hx₁).1)
  have hy₁K : y₁ ≤ K := (Finset.mem_Iic.mp (Finset.mem_product.mp hx₁).2)
  have hx₂K : x₂ ≤ K := (Finset.mem_Iic.mp (Finset.mem_product.mp hx₂).1)
  have hy₂K : y₂ ≤ K := (Finset.mem_Iic.mp (Finset.mem_product.mp hx₂).2)
  have hrs_ne : r ≠ 0 ∨ s ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (Prod.ext (by omega) (by omega))
  have hr_abs : r.natAbs ≤ K := by omega
  have hs_abs : s.natAbs ≤ K := by omega
  have hrs_mod : (r : ZMod p) = c * (s : ZMod p) := by
    have hf' : (x₁ : ZMod p) - c * (y₁ : ZMod p) = (x₂ : ZMod p) - c * (y₂ : ZMod p) := hfeq
    simp only [r, s, Int.cast_sub, Int.cast_natCast]
    linear_combination hf'
  have hnorm_mod : ((r ^ 2 + r * s + s ^ 2 : ℤ) : ZMod p) = 0 := by
    push_cast
    rw [hrs_mod]
    linear_combination (s : ZMod p) ^ 2 * hc_quad
  have hp_dvd : (p : ℤ) ∣ r ^ 2 + r * s + s ^ 2 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hnorm_mod
  have hpos : 0 < r ^ 2 + r * s + s ^ 2 := by
    have h4 : 4 * (r ^ 2 + r * s + s ^ 2) = (2 * r + s) ^ 2 + 3 * s ^ 2 := by ring
    rcases hrs_ne with hr0 | hs0
    · nlinarith [sq_pos_iff.mpr hr0, sq_nonneg (2 * r + s), sq_nonneg s]
    · nlinarith [sq_pos_iff.mpr hs0, sq_nonneg (2 * r + s)]
  have hle_K : r ^ 2 ≤ (K : ℤ) ^ 2 ∧ s ^ 2 ≤ (K : ℤ) ^ 2 := by
    refine ⟨?_, ?_⟩
    · calc r ^ 2 = (r.natAbs : ℤ) ^ 2 := (Int.natAbs_sq r).symm
        _ ≤ (K : ℤ) ^ 2 := by gcongr
    · calc s ^ 2 = (s.natAbs : ℤ) ^ 2 := (Int.natAbs_sq s).symm
        _ ≤ (K : ℤ) ^ 2 := by gcongr
  have hK_sq : (K : ℤ) ^ 2 < p := by
    have hle : K ^ 2 ≤ p := Nat.sqrt_le' p
    have hne_sq : K ^ 2 ≠ p := fun h ↦ hp_prime.not_isSquare ⟨K, by rw [← sq, h]⟩
    exact_mod_cast lt_of_le_of_ne hle hne_sq
  have hlt_3p : r ^ 2 + r * s + s ^ 2 < 3 * (p : ℤ) := by
    have h1 : 2 * (r ^ 2 + r * s + s ^ 2) = r ^ 2 + s ^ 2 + (r + s) ^ 2 := by ring
    have h2 : (r + s) ^ 2 ≤ 2 * (r ^ 2 + s ^ 2) := by
      have : (r - s) ^ 2 ≥ 0 := sq_nonneg (r - s)
      linarith
    linarith [hle_K.1, hle_K.2, hK_sq]
  obtain ⟨k, hk⟩ := hp_dvd
  have hk_pos : 0 < k := by nlinarith [hp_prime.pos]
  have hk_lt : k < 3 := by nlinarith [hp_prime.pos]
  interval_cases k
  · exact ⟨r, -s, by linear_combination hk⟩
  · exfalso
    have hp_odd : (p : ℤ) % 2 = 1 := by
      rcases hp_prime.eq_two_or_odd with rfl | hodd
      · norm_num at hp
      · exact_mod_cast hodd
    have hmod4 : (r ^ 2 + r * s + s ^ 2) % 4 = 2 := by
      rw [hk]
      omega
    rcases Int.even_or_odd r with ⟨a, ha⟩ | ⟨a, ha⟩ <;>
      rcases Int.even_or_odd s with ⟨b, hb⟩ | ⟨b, hb⟩
    · have : r ^ 2 + r * s + s ^ 2 = 4 * (a ^ 2 + a * b + b ^ 2) := by rw [ha, hb]; ring
      omega
    · have : r ^ 2 + r * s + s ^ 2 =
          4 * (a ^ 2 + a * b + b ^ 2 + b) + 2 * a + 1 := by rw [ha, hb]; ring
      omega
    · have : r ^ 2 + r * s + s ^ 2 =
          4 * (a ^ 2 + a + a * b + b ^ 2) + 2 * b + 1 := by rw [ha, hb]; ring
      omega
    · have : r ^ 2 + r * s + s ^ 2 =
          4 * (a ^ 2 + a * b + b ^ 2 + a + b) + 2 * (a + b) + 3 := by rw [ha, hb]; ring
      omega

end PrimeNormHelpers

/-! ### Supersingularity exclusions for $y^2 = x^3 - x$ ($p \equiv 1 \pmod 4$) and
$y^2 = x^3 + 1$ ($p \equiv 1 \pmod 3$) -/

section SupersingularExclusions

private lemma not_isSupersingular_of_separable_factor {p : ℕ} [Fact p.Prime]
    (E : WeierstrassCurve (ZMod p)) [E.IsElliptic] (hss : E.IsSupersingular p)
    (φ ψ : Hom E.toAffine E.toAffine) (hcomp : ψ * φ = (p : ℤ) • 1)
    (hdeg : φ.degree = p)
    (hdiff : φ.pullbackDifferential (Affine.invariantDifferential E.toAffine) ≠ 0) :
    False := by
  have hp_prime : p.Prime := Fact.out
  have hp_sep : (mulByIntIsogenyOfNeZero E.toAffine
      (mod_cast hp_prime.ne_zero : (p : ℤ) ≠ 0)).separableDegree = 1 :=
    (isSupersingular_iff_separableDegree_mulByIntIsogenyOfNeZero_eq_one p E).mp hss
  have hφ0 : φ ≠ 0 := fun h0 ↦ by
    rw [h0, Hom.degree_zero] at hdeg
    exact hp_prime.ne_zero hdeg.symm
  have hψ0 : ψ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hcomp
    have h0' : (p : ℤ) • Hom.id E.toAffine = (0 : ℤ) • Hom.id E.toAffine := by
      simpa [Hom.one_def] using hcomp.symm
    exact hp_prime.ne_zero (Int.natCast_eq_zero.mp (Hom.zsmul_id_injective h0'))
  obtain ⟨χ₁, hχ₁⟩ := φ.eq_zero_or_exists_ofIsogeny.resolve_left hφ0
  obtain ⟨χ₂, hχ₂⟩ := ψ.eq_zero_or_exists_ofIsogeny.resolve_left hψ0
  have hχ_comp : χ₂.comp χ₁ =
      mulByIntIsogenyOfNeZero E.toAffine (mod_cast hp_prime.ne_zero : (p : ℤ) ≠ 0) := by
    apply Hom.ofIsogeny_injective
    rw [← Hom.ofIsogeny_comp_ofIsogeny, ← Hom.mul_def, ← hχ₁, ← hχ₂, hcomp,
      ofIsogeny_mulByIntIsogeny, Hom.one_def]
  have hχ₁_sep : Algebra.IsSeparable χ₁.fieldPullback.fieldRange E.toAffine.FunctionField := by
    rw [isSeparable_iff_pullbackDifferential_ne_zero, ← Hom.pullbackDifferential_ofIsogeny, ← hχ₁]
    exact hdiff
  have hsep_eq : χ₁.separableDegree = p := by
    rw [separableDegree_eq_degree_of_isSeparable, ← Hom.degree_ofIsogeny, ← hχ₁, hdeg]
  have hsep_prod := congrArg separableDegree hχ_comp
  rw [separableDegree_comp, hsep_eq, hp_sep] at hsep_prod
  have hp_le : p ≤ 1 := Nat.le_of_dvd one_pos ⟨χ₂.separableDegree, by linarith⟩
  exact absurd hp_le (Nat.not_le_of_gt hp_prime.one_lt)

private lemma not_isSupersingular_curveX3SubX_of_mod_four_eq_one {p : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 1) : ¬ (TauCeti.CurveX3SubX.curve (ZMod p)).IsSupersingular p := by
  have hp_prime : p.Prime := Fact.out
  have hp5 : 5 ≤ p := by
    rcases hp_prime.eq_two_or_odd with rfl | _
    · norm_num at hp4
    · have h3 : p ≠ 3 := by intro h3; subst h3; norm_num at hp4
      have h2 := hp_prime.two_le
      omega
  have _ : NeZero (2 : ZMod p) := ⟨by
    intro h2
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    exact absurd (Nat.le_of_dvd (by decide) hdvd) (by omega)⟩
  let E := TauCeti.CurveX3SubX.curve (ZMod p)
  have hE_ell : E.IsElliptic := inferInstance
  obtain ⟨i, hi_sq⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by omega)
  have hi : i ^ 2 = -1 := by rw [← sq] at hi_sq; exact hi_sq.symm
  obtain ⟨r, s, hrs⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  have hr_pos : 0 < r := by
    rcases eq_or_ne r 0 with rfl | hr0
    · exfalso; rw [zero_pow two_ne_zero, zero_add] at hrs
      exact hp_prime.not_isSquare ⟨s, hrs ▸ sq s⟩
    · exact Nat.pos_of_ne_zero hr0
  have hr_lt : r < p := by
    have : r ^ 2 ≤ p := by omega
    nlinarith
  let u : (ZMod p)ˣ := unitOfSqEqNegOne hi
  have hsmul : VariableChange.scaleHom u • E = E := by
    have hi4 : ((u⁻¹ : (ZMod p)ˣ) : ZMod p) ^ 4 = 1 := by
      simp only [u, coe_unitOfSqEqNegOne_inv]
      linear_combination (i ^ 2 - 1) * hi
    have hE_short : E = shortCurve (-1 : ZMod p) 0 := by
      ext <;> simp [E]
    rw [hE_short, VariableChange.scaleHom_smul_shortCurve, hi4, one_mul, mul_zero]
  let α : Hom E.toAffine E.toAffine := Hom.ofIsogeny (variableChangeIsogeny _ hsmul)
  have hα_sq : α * α = -1 := by
    have hC : VariableChange.scaleHom u * VariableChange.scaleHom u = E.negVariableChange := by
      ext
      · simp only [VariableChange.mul_def, VariableChange.scaleHom_u, negVariableChange_u,
          Units.val_mul, Units.val_neg, Units.val_one, u, coe_unitOfSqEqNegOne]
        linear_combination hi
      · simp [VariableChange.mul_def]
      · simp only [VariableChange.mul_def, VariableChange.scaleHom_r, VariableChange.scaleHom_s,
          negVariableChange_s, E]
        simp
      · simp [VariableChange.mul_def, E]
    simp only [α, Hom.mul_def, Hom.ofIsogeny_comp_ofIsogeny, variableChangeIsogeny_comp,
      hC, variableChangeIsogeny_negVariableChange, Hom.ofIsogeny_negIsogeny]
  have hα_dual : α.dual = -α := by
    have h1 : α.dual * α = 1 := by
      rw [Hom.mul_def, Hom.dual_comp_self, Hom.degree_ofIsogeny, degree_variableChangeIsogeny,
        one_nsmul, Hom.one_def]
    have h2 : (-α) * α = 1 := by rw [neg_mul, hα_sq, neg_neg]
    exact mul_right_cancel₀ (Hom.ofIsogeny_ne_zero _) (h1.trans h2.symm)
  have hα_diff : α.pullbackDifferential (Affine.invariantDifferential E.toAffine) =
      i • Affine.invariantDifferential E.toAffine := by
    simp [α, pullbackDifferential_variableChangeIsogeny_invariantDifferential, u]
  let φ₁ : Hom E.toAffine E.toAffine := (r : ℤ) • 1 + (s : ℤ) • α
  let φ₂ : Hom E.toAffine E.toAffine := (r : ℤ) • 1 - (s : ℤ) • α
  have hproduct : φ₂ * φ₁ = (p : ℤ) • 1 := by
    have h1 : φ₂ * φ₁ =
        ((r : ℤ) ^ 2 • (1 : Hom E.toAffine E.toAffine) - (s : ℤ) ^ 2 • (α * α)) := by
      simp only [φ₁, φ₂, sub_mul, mul_add, smul_mul_smul_comm, mul_one, one_mul, sq]
      rw [mul_comm (s : ℤ) (r : ℤ)]
      abel
    rw [h1, hα_sq, smul_neg, sub_neg_eq_add, ← add_smul, ← Nat.cast_pow, ← Nat.cast_pow,
      ← Nat.cast_add, hrs]
  have hφ₁_dual : φ₁.dual = φ₂ := by
    simp only [φ₁, φ₂, Hom.dual_add, Hom.dual_zsmul, Hom.one_def, Hom.dual_id, hα_dual,
      smul_neg, sub_eq_add_neg]
  have hdeg₁ : φ₁.degree = p := by
    have hdc := φ₁.dual_comp_self
    rw [← Hom.mul_def, hφ₁_dual, hproduct, natCast_zsmul] at hdc
    exact Nat.cast_injective (Hom.zsmul_id_injective hdc).symm
  have hdeg₂ : φ₂.degree = p := by
    rw [← hφ₁_dual, Hom.degree_dual, hdeg₁]
  have hdiff₁ : φ₁.pullbackDifferential (Affine.invariantDifferential E.toAffine) =
      ((r : ZMod p) + (s : ZMod p) * i) • Affine.invariantDifferential E.toAffine := by
    change ((r : ℤ) • (1 : Hom E.toAffine E.toAffine) +
      (s : ℤ) • α).pullbackDifferential (Affine.invariantDifferential E.toAffine) = _
    rw [Hom.pullbackDifferential_add_invariantDifferential,
      Hom.pullbackDifferential_zsmul_invariantDifferential,
      Hom.pullbackDifferential_zsmul_invariantDifferential, Hom.one_def,
      Hom.pullbackDifferential_id, LinearMap.id_apply, hα_diff, natCast_zsmul, natCast_zsmul,
      add_smul, mul_smul, ← Nat.cast_smul_eq_nsmul (ZMod p) r,
      ← Nat.cast_smul_eq_nsmul (ZMod p) s]
  have hdiff₂ : φ₂.pullbackDifferential (Affine.invariantDifferential E.toAffine) =
      ((r : ZMod p) - (s : ZMod p) * i) • Affine.invariantDifferential E.toAffine := by
    change ((r : ℤ) • (1 : Hom E.toAffine E.toAffine) -
      (s : ℤ) • α).pullbackDifferential (Affine.invariantDifferential E.toAffine) = _
    rw [Hom.pullbackDifferential_sub_invariantDifferential,
      Hom.pullbackDifferential_zsmul_invariantDifferential,
      Hom.pullbackDifferential_zsmul_invariantDifferential, Hom.one_def,
      Hom.pullbackDifferential_id, LinearMap.id_apply, hα_diff, natCast_zsmul, natCast_zsmul,
      sub_smul, mul_smul, ← Nat.cast_smul_eq_nsmul (ZMod p) r,
      ← Nat.cast_smul_eq_nsmul (ZMod p) s]
  have hne : (r : ZMod p) + (s : ZMod p) * i ≠ 0 ∨ (r : ZMod p) - (s : ZMod p) * i ≠ 0 := by
    by_contra h
    push Not at h
    have h2r : ((2 * r : ℕ) : ZMod p) = 0 := by
      have hadd : (r : ZMod p) + (r : ZMod p) = 0 := by linear_combination h.1 + h.2
      push_cast
      linear_combination hadd
    rw [ZMod.natCast_eq_zero_iff] at h2r
    have hdvd : p ∣ r := (hp_prime.dvd_mul.mp h2r).resolve_left (fun hp2 ↦ by
      have := Nat.le_of_dvd (by decide) hp2; omega)
    exact absurd (Nat.le_of_dvd hr_pos hdvd) (by omega)
  intro hss
  rcases hne with h1 | h2
  · refine not_isSupersingular_of_separable_factor E hss φ₁ φ₂ hproduct hdeg₁ ?_
    rw [hdiff₁]
    exact smul_ne_zero h1 (Affine.invariantDifferential_ne_zero E.toAffine)
  · have hprod' : φ₁ * φ₂ = (p : ℤ) • 1 := by
      have hcomm : φ₁ * φ₂ = φ₂ * φ₁ := by
        simp only [φ₁, φ₂, add_mul, mul_sub, sub_mul, mul_add, smul_mul_smul_comm, mul_one,
          one_mul]
        rw [mul_comm (r : ℤ) (s : ℤ)]
        abel
      rw [hcomm, hproduct]
    refine not_isSupersingular_of_separable_factor E hss φ₂ φ₁ hprod' hdeg₂ ?_
    rw [hdiff₂]
    exact smul_ne_zero h2 (Affine.invariantDifferential_ne_zero E.toAffine)

private lemma not_isSupersingular_shortCurve_zero_one_of_mod_three_eq_one {p : ℕ} [Fact p.Prime]
    (hp3 : p % 3 = 1) : ¬ (shortCurve (0 : ZMod p) 1).IsSupersingular p := by
  have hp_prime : p.Prime := Fact.out
  have hp7 : 7 ≤ p := by
    rcases hp_prime.eq_two_or_odd with rfl | hodd
    · norm_num at hp3
    · have h3 : p ≠ 3 := by intro h3; subst h3; norm_num at hp3
      have h5 : p ≠ 5 := by intro h5; subst h5; norm_num at hp3
      have h2 := hp_prime.two_le
      omega
  let E := shortCurve (0 : ZMod p) 1
  have hE_ell : E.IsElliptic := by
    rw [isElliptic_iff, Δ_of_isShortNF, shortCurve_a₄, shortCurve_a₆, isUnit_iff_ne_zero]
    intro h
    have h432 : ((-432 : ℤ) : ZMod p) = 0 := by
      push_cast
      linear_combination h
    have hdvd : (p : ℤ) ∣ -432 := (ZMod.intCast_zmod_eq_zero_iff_dvd (-432) p).mp h432
    have hpos : p ∣ 432 := Int.natCast_dvd.mp (dvd_neg.mp hdvd)
    have hp23 : p ∣ 2 ^ 4 * 3 ^ 3 := hpos
    rcases hp_prime.dvd_mul.mp hp23 with h2 | h3
    · have := hp_prime.dvd_of_dvd_pow h2; have := Nat.le_of_dvd (by decide) this; omega
    · have := hp_prime.dvd_of_dvd_pow h3; have := Nat.le_of_dvd (by decide) this; omega
  obtain ⟨ζ, hζ_quad⟩ := exists_cubeRoot_mod_prime hp3
  obtain ⟨r, s, hrs⟩ := exists_eisenstein_norm_eq_prime (p := p) hp3
  let ι := E.toAffine.eisensteinIntCMAction (shortCurve_a₄ (0 : ZMod p) 1) ζ hζ_quad
  let z : EisensteinInt := ⟨r, s⟩
  let zbar : EisensteinInt := star z
  have hz_prod : zbar * z = (p : EisensteinInt) := by
    have hnorm := QuadraticAlgebra.algebraMap_norm_eq_mul_star z
    have hzn : z.norm = p := by
      have hzn' : EisensteinInt.eisensteinNorm z = p := by
        rw [EisensteinInt.eisensteinNorm_def]
        exact hrs
      rw [EisensteinInt.eisensteinNorm_eq_norm] at hzn'
      exact hzn'
    rw [hzn] at hnorm
    have hmap : algebraMap ℤ EisensteinInt (p : ℤ) = (p : EisensteinInt) := by
      rw [Algebra.algebraMap_eq_smul_one, zsmul_one, Int.cast_natCast]
    rw [hmap] at hnorm
    calc zbar * z = z * star z := mul_comm _ _
      _ = (p : EisensteinInt) := hnorm.symm
  let φ₁ : Hom E.toAffine E.toAffine := ι z
  let φ₂ : Hom E.toAffine E.toAffine := ι zbar
  have hprod : φ₂ * φ₁ = (p : ℤ) • 1 := by
    rw [← map_mul ι, hz_prod, map_natCast, ← nsmul_one, natCast_zsmul]
  have hω_dual : (ι QuadraticAlgebra.omega).dual = ι (star QuadraticAlgebra.omega) := by
    have hdeg_ω : (ι QuadraticAlgebra.omega).degree = 1 := by
      have h3 : (ι QuadraticAlgebra.omega) ^ 3 = 1 := by
        rw [← map_pow, EisensteinInt.omega_pow_three, map_one]
      have hd3 : (ι QuadraticAlgebra.omega).degree ^ 3 = 1 := by
        have h := congrArg Hom.degree h3
        rw [Hom.one_def, Hom.degree_id] at h
        simpa [pow_three, Hom.mul_def, Hom.degree_comp] using h
      exact Nat.pow_eq_one.mp hd3 |>.resolve_right (by decide)
    have h1 : (ι QuadraticAlgebra.omega).dual * (ι QuadraticAlgebra.omega) = 1 := by
      rw [Hom.mul_def, Hom.dual_comp_self, hdeg_ω, one_nsmul, Hom.one_def]
    have h2 : ι (star QuadraticAlgebra.omega) * ι QuadraticAlgebra.omega = 1 := by
      rw [← map_mul]
      have hsw : star (QuadraticAlgebra.omega : EisensteinInt) * QuadraticAlgebra.omega = 1 := by
        ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
      rw [hsw, map_one]
    have hω_ne : ι QuadraticAlgebra.omega ≠ 0 := by
      intro h0
      have hdeg0 := hdeg_ω
      rw [h0, Hom.degree_zero] at hdeg0
      omega
    exact mul_right_cancel₀ hω_ne (h1.trans h2.symm)
  have hφ₁_dual : φ₁.dual = φ₂ := by
    have hz_eq : z = r • 1 + s • QuadraticAlgebra.omega := by
      ext <;> simp [z]
    have hzbar_eq : zbar = r • 1 + s • star QuadraticAlgebra.omega := by
      simp only [zbar, hz_eq, star_add, star_zsmul, star_one]
    rw [show φ₁ = ι (r • 1 + s • QuadraticAlgebra.omega) by simp [φ₁, hz_eq]]
    rw [show φ₂ = ι (r • 1 + s • star QuadraticAlgebra.omega) by simp [φ₂, hzbar_eq]]
    simp only [map_add, map_zsmul, map_one, Hom.dual_add, Hom.dual_zsmul, Hom.one_def,
      Hom.dual_id, hω_dual]
  have hdeg₁ : φ₁.degree = p := by
    have hdc := φ₁.dual_comp_self
    rw [← Hom.mul_def, hφ₁_dual, hprod, natCast_zsmul] at hdc
    exact Nat.cast_injective (Hom.zsmul_id_injective hdc).symm
  have hdeg₂ : φ₂.degree = p := by
    rw [← hφ₁_dual, Hom.degree_dual, hdeg₁]
  have hdiff₁ : φ₁.pullbackDifferential (Affine.invariantDifferential E.toAffine) =
      ((r : ZMod p) + (s : ZMod p) * ζ) • Affine.invariantDifferential E.toAffine := by
    simpa [φ₁, z] using
      E.toAffine.pullbackDifferential_eisensteinIntCMAction_invariantDifferential
        (shortCurve_a₄ (0 : ZMod p) 1) hζ_quad z
  have hdiff₂ : φ₂.pullbackDifferential (Affine.invariantDifferential E.toAffine) =
      (((r - s : ℤ) : ZMod p) + ((-s : ℤ) : ZMod p) * ζ) •
        Affine.invariantDifferential E.toAffine := by
    have hstar : zbar = ⟨r - s, -s⟩ := EisensteinInt.star_mk_eisenstein r s
    simpa [φ₂, hstar] using
      E.toAffine.pullbackDifferential_eisensteinIntCMAction_invariantDifferential
        (shortCurve_a₄ (0 : ZMod p) 1) hζ_quad zbar
  have hne : (r : ZMod p) + (s : ZMod p) * ζ ≠ 0 ∨
      ((r - s : ℤ) : ZMod p) + ((-s : ℤ) : ZMod p) * ζ ≠ 0 := by
    by_contra h
    push Not at h
    have hdiff_sub : (s : ZMod p) * (2 * ζ + 1) = 0 := by
      have h2' := h.2
      push_cast at h2'
      linear_combination h.1 - h2'
    have h2z1_sq : (2 * ζ + 1) ^ 2 = (-3 : ZMod p) := by linear_combination 4 * hζ_quad
    have hm3_ne : ((-3 : ℤ) : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : (p : ℤ) ∣ 3 := dvd_neg.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd (-3) p).mp h0)
      have := Int.le_of_dvd (by decide) hdvd
      omega
    have h2z1_ne : 2 * ζ + 1 ≠ 0 := fun h0 ↦ by
      apply hm3_ne
      push_cast
      rw [← h2z1_sq, h0, zero_pow two_ne_zero]
    have hs0 : (s : ZMod p) = 0 := (mul_eq_zero.mp hdiff_sub).resolve_right h2z1_ne
    have hr0 : (r : ZMod p) = 0 := by linear_combination h.1 - ζ * hs0
    have hps : (p : ℤ) ∣ s := (ZMod.intCast_zmod_eq_zero_iff_dvd s p).mp hs0
    have hpr : (p : ℤ) ∣ r := (ZMod.intCast_zmod_eq_zero_iff_dvd r p).mp hr0
    have hp2 : (p : ℤ) ^ 2 ∣ r ^ 2 - r * s + s ^ 2 := by
      obtain ⟨a, rfl⟩ := hpr
      obtain ⟨b, rfl⟩ := hps
      refine ⟨a ^ 2 - a * b + b ^ 2, by ring⟩
    rw [hrs] at hp2
    have hle : (p : ℤ) ^ 2 ≤ p := Int.le_of_dvd (by exact_mod_cast hp_prime.pos) hp2
    nlinarith [show (7 : ℤ) ≤ p by exact_mod_cast hp7]
  intro hss
  rcases hne with h1 | h2
  · refine not_isSupersingular_of_separable_factor E hss φ₁ φ₂ hprod hdeg₁ ?_
    rw [hdiff₁]
    exact smul_ne_zero h1 (Affine.invariantDifferential_ne_zero E.toAffine)
  · have hprod' : φ₁ * φ₂ = (p : ℤ) • 1 := by
      have hcomm : z * zbar = zbar * z := mul_comm z zbar
      calc φ₁ * φ₂ = ι (z * zbar) := (map_mul ι z zbar).symm
        _ = ι (zbar * z) := by rw [hcomm]
        _ = φ₂ * φ₁ := map_mul ι zbar z
        _ = (p : ℤ) • 1 := hprod
    refine not_isSupersingular_of_separable_factor E hss φ₂ φ₁ hprod' hdeg₂ ?_
    rw [hdiff₂]
    exact smul_ne_zero h2 (Affine.invariantDifferential_ne_zero E.toAffine)

end SupersingularExclusions

/-! ### Geometric automorphism obstructions for $p \equiv 1 \pmod 4$ and $p \equiv 1 \pmod 3$ -/

section GeometricObstructions

private lemma exists_smul_eq_curveX3SubX_baseChange {F Ω : Type*} [Field F] [Field Ω]
    [IsAlgClosed Ω] [Algebra F Ω] {p : ℕ} [Fact p.Prime] [CharP F p]
    [Algebra (ZMod p) Ω] (hp5 : 5 ≤ p)
    (W : WeierstrassCurve F) [W.IsElliptic] (hc6 : W.c₆ = 0) :
    ∃ C : VariableChange Ω,
      C • (W.baseChange Ω) = (TauCeti.CurveX3SubX.curve (ZMod p)).baseChange Ω := by
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  have _ : CharP Ω p := (Algebra.charP_iff F Ω p).mp inferInstance
  have h2 : (2 : Ω) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := by
      rw [← CharP.cast_eq_zero_iff Ω p 2]; exact_mod_cast h0
    exact absurd (Nat.le_of_dvd (by decide) hdvd) (by omega)
  have h3 : (3 : Ω) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 3 := by
      rw [← CharP.cast_eq_zero_iff Ω p 3]; exact_mod_cast h0
    exact absurd (Nat.le_of_dvd (by decide) hdvd) (by omega)
  let _ : Invertible (2 : Ω) := invertibleOfNonzero h2
  let _ : Invertible (3 : Ω) := invertibleOfNonzero h3
  set W₁ := (W.baseChange Ω).toShortNF • (W.baseChange Ω) with hW₁
  have hW₁_short : W₁.IsShortNF := (W.baseChange Ω).toShortNF_spec
  have hW₁_ell : W₁.IsElliptic := inferInstance
  have hc6_W₁ : W₁.c₆ = 0 := by
    rw [hW₁, variableChange_c₆, _root_.WeierstrassCurve.baseChange, map_c₆, hc6, map_zero, mul_zero]
  rw [c₆_of_isShortNF] at hc6_W₁
  have h864 : (-864 : Ω) ≠ 0 := by
    have hprod : (-864 : Ω) = -(2 ^ 5 * 3 ^ 3) := by norm_num
    rw [hprod, neg_ne_zero]
    exact mul_ne_zero (pow_ne_zero 5 h2) (pow_ne_zero 3 h3)
  have ha6 : W₁.a₆ = 0 := (mul_eq_zero.mp hc6_W₁).resolve_left h864
  have hΔ : W₁.Δ ≠ 0 := W₁.isUnit_Δ.ne_zero
  rw [Δ_of_isShortNF, ha6] at hΔ
  have ha4 : W₁.a₄ ≠ 0 := fun h ↦ hΔ (by rw [h]; norm_num)
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (-W₁.a₄) (n := 4) (by decide)
  have hu_ne : u ≠ 0 := fun h ↦ ha4 (neg_eq_zero.mp (by rw [← hu, h]; norm_num))
  let C₂ : VariableChange Ω := ⟨Units.mk0 u hu_ne, 0, 0, 0⟩
  refine ⟨C₂ * (W.baseChange Ω).toShortNF, ?_⟩
  rw [mul_smul, ← hW₁, ← shortCurve_a₄_a₆ W₁, ha6]
  have hC₂u : ((C₂.u⁻¹ : Ωˣ) : Ω) ^ 4 * W₁.a₄ = -1 := by
    have hmul : u ^ 4 * ((C₂.u⁻¹ : Ωˣ) : Ω) ^ 4 = 1 := by
      change ((Units.mk0 u hu_ne : Ωˣ) : Ω) ^ 4 * ((C₂.u⁻¹ : Ωˣ) : Ω) ^ 4 = 1
      rw [← mul_pow, Units.mul_inv, one_pow]
    linear_combination -hmul + ((C₂.u⁻¹ : Ωˣ) : Ω) ^ 4 * hu
  have hX3 : TauCeti.CurveX3SubX.curve (ZMod p) = shortCurve (-1 : ZMod p) 0 := by
    ext <;> simp
  rw [hX3, baseChange_shortCurve, map_neg, map_one, map_zero,
    show C₂ = VariableChange.scaleHom C₂.u from (VariableChange.scaleHom_def C₂.u).symm,
    VariableChange.scaleHom_smul_shortCurve, hC₂u, mul_zero]

private lemma exists_smul_eq_shortCurve_zero_one_baseChange {F Ω : Type*} [Field F] [Field Ω]
    [IsAlgClosed Ω] [Algebra F Ω] {p : ℕ} [Fact p.Prime] [CharP F p]
    [Algebra (ZMod p) Ω] (hp7 : 7 ≤ p)
    (W : WeierstrassCurve F) [W.IsElliptic] (hc4 : W.c₄ = 0) :
    ∃ C : VariableChange Ω,
      C • (W.baseChange Ω) = (shortCurve (0 : ZMod p) 1).baseChange Ω := by
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  have _ : CharP Ω p := (Algebra.charP_iff F Ω p).mp inferInstance
  have h2 : (2 : Ω) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := by
      rw [← CharP.cast_eq_zero_iff Ω p 2]; exact_mod_cast h0
    exact absurd (Nat.le_of_dvd (by decide) hdvd) (by omega)
  have h3 : (3 : Ω) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 3 := by
      rw [← CharP.cast_eq_zero_iff Ω p 3]; exact_mod_cast h0
    exact absurd (Nat.le_of_dvd (by decide) hdvd) (by omega)
  let _ : Invertible (2 : Ω) := invertibleOfNonzero h2
  let _ : Invertible (3 : Ω) := invertibleOfNonzero h3
  set W₁ := (W.baseChange Ω).toShortNF • (W.baseChange Ω) with hW₁
  have hW₁_short : W₁.IsShortNF := (W.baseChange Ω).toShortNF_spec
  have hW₁_ell : W₁.IsElliptic := inferInstance
  have hc4_W₁ : W₁.c₄ = 0 := by
    rw [hW₁, variableChange_c₄, _root_.WeierstrassCurve.baseChange, map_c₄, hc4, map_zero, mul_zero]
  rw [c₄_of_isShortNF] at hc4_W₁
  have h48 : (-48 : Ω) ≠ 0 := by
    have hprod : (-48 : Ω) = -(2 ^ 4 * 3) := by norm_num
    rw [hprod, neg_ne_zero]
    exact mul_ne_zero (pow_ne_zero 4 h2) h3
  have ha4 : W₁.a₄ = 0 := (mul_eq_zero.mp hc4_W₁).resolve_left h48
  have hΔ : W₁.Δ ≠ 0 := W₁.isUnit_Δ.ne_zero
  rw [Δ_of_isShortNF, ha4] at hΔ
  have ha6 : W₁.a₆ ≠ 0 := fun h ↦ hΔ (by rw [h]; norm_num)
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq W₁.a₆ (n := 6) (by decide)
  have hu_ne : u ≠ 0 := fun h ↦ ha6 (by rw [← hu, h]; norm_num)
  let C₂ : VariableChange Ω := ⟨Units.mk0 u hu_ne, 0, 0, 0⟩
  refine ⟨C₂ * (W.baseChange Ω).toShortNF, ?_⟩
  rw [mul_smul, ← hW₁, ← shortCurve_a₄_a₆ W₁, ha4]
  have hC₂u : ((C₂.u⁻¹ : Ωˣ) : Ω) ^ 6 * W₁.a₆ = 1 := by
    have hmul : u ^ 6 * ((C₂.u⁻¹ : Ωˣ) : Ω) ^ 6 = 1 := by
      change ((Units.mk0 u hu_ne : Ωˣ) : Ω) ^ 6 * ((C₂.u⁻¹ : Ωˣ) : Ω) ^ 6 = 1
      rw [← mul_pow, Units.mul_inv, one_pow]
    linear_combination hmul - ((C₂.u⁻¹ : Ωˣ) : Ω) ^ 6 * hu
  rw [baseChange_shortCurve, map_zero, map_one,
    show C₂ = VariableChange.scaleHom C₂.u from (VariableChange.scaleHom_def C₂.u).symm,
    VariableChange.scaleHom_smul_shortCurve, mul_zero, hC₂u]

private lemma two_ne_zero_hom {F : Type*} [Field F] (W : WeierstrassCurve F) [W.IsElliptic] :
    ((2 : ℤ) : Hom W.toAffine W.toAffine) ≠ 0 := by
  intro h
  have h2 : (2 : ℤ) • Hom.id W.toAffine = (0 : ℤ) • Hom.id W.toAffine := by
    calc (2 : ℤ) • Hom.id W.toAffine = ((2 : ℤ) : Hom W.toAffine W.toAffine) := by
          rw [← Hom.one_def, zsmul_one]
      _ = 0 := h
      _ = (0 : ℤ) • Hom.id W.toAffine := (zero_smul _ _).symm
  have h0 : (2 : ℤ) = 0 := Hom.zsmul_id_injective h2
  omega

private lemma three_ne_zero_hom {F : Type*} [Field F] (W : WeierstrassCurve F) [W.IsElliptic] :
    ((3 : ℤ) : Hom W.toAffine W.toAffine) ≠ 0 := by
  intro h
  have h3 : (3 : ℤ) • Hom.id W.toAffine = (0 : ℤ) • Hom.id W.toAffine := by
    calc (3 : ℤ) • Hom.id W.toAffine = ((3 : ℤ) : Hom W.toAffine W.toAffine) := by
          rw [← Hom.one_def, zsmul_one]
      _ = 0 := h
      _ = (0 : ℤ) • Hom.id W.toAffine := (zero_smul _ _).symm
  have h0 : (3 : ℤ) = 0 := Hom.zsmul_id_injective h3
  omega

private lemma not_isSupersingular_of_sq_eq_neg_one_end_of_mod_four_eq_one
    {F : Type*} [Field F] {p : ℕ} [Fact p.Prime] [CharP F p] (hp4 : p % 4 = 1)
    (W : WeierstrassCurve F) [W.IsElliptic]
    (hu : ∃ u : Hom W.toAffine W.toAffine, u * u = -1) :
    ¬ W.IsSupersingular p := by
  intro hss
  obtain ⟨u, hu_sq⟩ := hu
  have hp_prime : p.Prime := Fact.out
  have hp5 : 5 ≤ p := by
    rcases hp_prime.eq_two_or_odd with rfl | _
    · norm_num at hp4
    · have h3 : p ≠ 3 := by intro h3; subst h3; norm_num at hp4
      have h2 := hp_prime.two_le
      omega
  let U : (Hom W.toAffine W.toAffine)ˣ := ⟨u, -u, by rw [mul_neg, hu_sq, neg_neg],
    by rw [neg_mul, hu_sq, neg_neg]⟩
  let C : W.autGroup := (Hom.autGroupEquivUnits W.toAffine).symm U
  have hU2 : U ^ 2 = -1 := Units.ext (by simp [U, sq, hu_sq])
  have hneg_one : (-1 : (Hom W.toAffine W.toAffine)ˣ) ≠ 1 := by
    intro h
    have h0 : (-1 : Hom W.toAffine W.toAffine) = 1 := congrArg Units.val h
    have h2 : ((2 : ℤ) : Hom W.toAffine W.toAffine) = 0 := by
      have hsub : (1 : Hom W.toAffine W.toAffine) - (-1) = 0 := by rw [h0, sub_self]
      calc ((2 : ℤ) : Hom W.toAffine W.toAffine)
          = (1 : Hom W.toAffine W.toAffine) + 1 := by norm_cast
        _ = (1 : Hom W.toAffine W.toAffine) - (-1) := (sub_neg_eq_add _ _).symm
        _ = 0 := hsub
    exact two_ne_zero_hom W h2
  have hC_ne : C.val ≠ 1 ∧ C.val ≠ W.negVariableChange := by
    have hneg : (⟨W.negVariableChange, W.negVariableChange_smul_self⟩ : W.autGroup) ^ 2 = 1 :=
      Subtype.ext (by rw [sq, Subgroup.coe_mul, W.negVariableChange_mul_self]; rfl)
    have hC2 : C ^ 2 ≠ 1 := by
      intro h
      have hU2_eq : U ^ 2 = 1 := by
        have hmap := congrArg (Hom.autGroupEquivUnits W.toAffine) h
        simpa [C, map_pow, map_one] using hmap
      exact hneg_one (hU2.symm.trans hU2_eq)
    refine ⟨fun h1' ↦ hC2 ?_, fun hn' ↦ hC2 ?_⟩
    · have hC1 : C = 1 := Subtype.ext h1'
      rw [hC1, one_pow]
    · have hCn : C = ⟨W.negVariableChange, W.negVariableChange_smul_self⟩ := Subtype.ext hn'
      rw [hCn, hneg]
  have hc4_or_c6 : W.c₄ = 0 ∨ W.c₆ = 0 := by
    by_contra h
    push Not at h
    rcases W.eq_one_or_eq_negVariableChange_of_c₄_ne_zero_of_c₆_ne_zero_of_smul_eq
        h.1 h.2 (MulAction.mem_stabilizer_iff.mp C.property) with h1 | h2
    · exact hC_ne.1 h1
    · exact hC_ne.2 h2
  have hC4 : orderOf C = 4 := by
    have hU4 : orderOf U = 4 := by
      refine (orderOf_eq_iff (by decide : 0 < 4)).mpr ⟨?_, fun m hm4 hm0 hm1 ↦ ?_⟩
      · exact Units.ext (by
          have hu4 : u ^ 4 = 1 := by
            calc u ^ 4 = (u * u) * (u * u) := by
                  rw [pow_succ, pow_succ, pow_succ, pow_one, mul_assoc]
              _ = (-1) * (-1) := by rw [hu_sq]
              _ = 1 := by norm_num
          simpa [U] using hu4)
      · interval_cases m
        · rw [pow_one] at hm1
          have h1 : (1 : Hom W.toAffine W.toAffine) = -1 := by
            have hsq := congrArg
              (fun x : (Hom W.toAffine W.toAffine)ˣ ↦ (x : Hom W.toAffine W.toAffine) ^ 2) hm1
            simpa [U, sq, hu_sq] using hsq.symm
          have h2 : ((2 : ℤ) : Hom W.toAffine W.toAffine) = 0 := by
            have hsub : (1 : Hom W.toAffine W.toAffine) - (-1) = 0 := by rw [← h1, sub_self]
            calc ((2 : ℤ) : Hom W.toAffine W.toAffine)
                = (1 : Hom W.toAffine W.toAffine) + 1 := by norm_cast
              _ = (1 : Hom W.toAffine W.toAffine) - (-1) := (sub_neg_eq_add _ _).symm
              _ = 0 := hsub
          exact two_ne_zero_hom W h2
        · exact hneg_one (hU2.symm.trans hm1)
        · have h3 : U ^ 3 = U ^ 2 * U := by rw [pow_succ]
          rw [hm1, hU2] at h3
          have hu1 : (-1 : Hom W.toAffine W.toAffine) * u = 1 := congrArg Units.val h3.symm
          have hu_eq : u = -1 := by
            have hneg : -u = 1 := by simpa using hu1
            exact neg_eq_iff_eq_neg.mp hneg
          have h1 : (1 : Hom W.toAffine W.toAffine) = -1 := by
            calc (1 : Hom W.toAffine W.toAffine) = (-1) * (-1) := by norm_num
              _ = u * u := by rw [hu_eq]
              _ = -1 := hu_sq
          have h2 : ((2 : ℤ) : Hom W.toAffine W.toAffine) = 0 := by
            have hsub : (1 : Hom W.toAffine W.toAffine) - (-1) = 0 := by rw [← h1, sub_self]
            calc ((2 : ℤ) : Hom W.toAffine W.toAffine)
                = (1 : Hom W.toAffine W.toAffine) + 1 := by norm_cast
              _ = (1 : Hom W.toAffine W.toAffine) - (-1) := (sub_neg_eq_add _ _).symm
              _ = 0 := hsub
          exact two_ne_zero_hom W h2
    rw [← (Hom.autGroupEquivUnits W.toAffine).orderOf_eq C, MulEquiv.apply_symm_apply, hU4]
  have hc6 : W.c₆ = 0 := by
    rcases hc4_or_c6 with hc4 | hc6
    · exfalso
      have h2 : (2 : F) ≠ 0 := fun h0 ↦ by
        have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff F p 2).mp (by exact_mod_cast h0)
        exact absurd (Nat.le_of_dvd (by decide) hdvd) (by omega)
      have h3 : (3 : F) ≠ 0 := fun h0 ↦ by
        have hdvd : p ∣ 3 := (CharP.cast_eq_zero_iff F p 3).mp (by exact_mod_cast h0)
        exact absurd (Nat.le_of_dvd (by decide) hdvd) (by omega)
      let _ : Invertible (2 : F) := invertibleOfNonzero h2
      let _ : Invertible (3 : F) := invertibleOfNonzero h3
      set W₁ := W.toShortNF • W with hW₁
      have hW₁_short : W₁.IsShortNF := W.toShortNF_spec
      have hW₁_ell : W₁.IsElliptic := inferInstance
      have hc4' : W₁.c₄ = 0 := by rw [hW₁, variableChange_c₄, hc4, mul_zero]
      rw [c₄_of_isShortNF] at hc4'
      have h48 : (-48 : F) ≠ 0 := by
        have hprod : (-48 : F) = -(2 ^ 4 * 3) := by norm_num
        rw [hprod, neg_ne_zero]
        exact mul_ne_zero (pow_ne_zero 4 h2) h3
      have ha4 : W₁.a₄ = 0 := (mul_eq_zero.mp hc4').resolve_left h48
      have hΔ : W₁.Δ ≠ 0 := W₁.isUnit_Δ.ne_zero
      rw [Δ_of_isShortNF, ha4] at hΔ
      have ha6 : W₁.a₆ ≠ 0 := fun h ↦ hΔ (by rw [h]; norm_num)
      have hW_eq : shortCurve (0 : F) W₁.a₆ = W.toShortNF • W := by
        rw [← hW₁, ← ha4, shortCurve_a₄_a₆ W₁]
      let eAut := MulAction.stabilizerEquivStabilizer hW_eq
      let C' : (shortCurve (0 : F) W₁.a₆).autGroup := eAut C
      have hC'4 : orderOf C' = 4 := (eAut.orderOf_eq C).trans hC4
      have hu6 : (C'.val.u : F) ^ 6 = 1 :=
        ((mem_autGroup_shortCurve_zero_left_iff h2 h3 ha6 C'.val).mp C'.property).2.2.2
      have hC'6 : C' ^ 6 = 1 := by
        apply (autGroupShortCurveZeroLeftMulEquiv h2 h3 ha6).injective
        rw [map_pow, map_one]
        exact Subtype.ext (Units.ext (by simpa [Subgroup.coe_pow] using hu6))
      have hdvd : 4 ∣ 6 := hC'4 ▸ orderOf_dvd_iff_pow_eq_one.mpr hC'6
      omega
    · exact hc6
  let Ω := AlgebraicClosure F
  let _ : Algebra (ZMod p) Ω := ZMod.algebra Ω p
  have _ : NeZero (2 : ZMod p) := ⟨fun h2 ↦ by
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    exact absurd (Nat.le_of_dvd (by decide) hdvd) (by omega)⟩
  obtain ⟨D, hD⟩ := exists_smul_eq_curveX3SubX_baseChange (F := F) (Ω := Ω) hp5 W hc6
  have hss_Ω : (W.baseChange Ω).IsSupersingular p := (isSupersingular_baseChange_iff Ω).mpr hss
  have hss_X3 : ((TauCeti.CurveX3SubX.curve (ZMod p)).baseChange Ω).IsSupersingular p := by
    rw [← hD, isSupersingular_variableChange_iff]
    exact hss_Ω
  have hss_base : (TauCeti.CurveX3SubX.curve (ZMod p)).IsSupersingular p :=
    (isSupersingular_baseChange_iff Ω).mp hss_X3
  exact not_isSupersingular_curveX3SubX_of_mod_four_eq_one hp4 hss_base

private lemma not_isSupersingular_of_cubic_unit_end_of_mod_three_eq_one
    {F : Type*} [Field F] {p : ℕ} [Fact p.Prime] [CharP F p] (hp3 : p % 3 = 1)
    (W : WeierstrassCurve F) [W.IsElliptic]
    (hu : ∃ u : Hom W.toAffine W.toAffine, u * u + u + 1 = 0) :
    ¬ W.IsSupersingular p := by
  intro hss
  obtain ⟨u, hu_eq⟩ := hu
  have hp_prime : p.Prime := Fact.out
  have hp7 : 7 ≤ p := by
    rcases hp_prime.eq_two_or_odd with rfl | hodd
    · norm_num at hp3
    · have h3 : p ≠ 3 := by intro h3; subst h3; norm_num at hp3
      have h5 : p ≠ 5 := by intro h5; subst h5; norm_num at hp3
      have h2 := hp_prime.two_le
      omega
  have hu3 : u ^ 3 = 1 := by
    have hfac : u ^ 3 - 1 = (u - 1) * (u * u + u + 1) := by
      simp only [sub_mul, mul_add, one_mul, mul_one, pow_succ, pow_zero]
      rw [← mul_assoc]
      abel
    rw [hu_eq, mul_zero] at hfac
    exact sub_eq_zero.mp hfac
  let U : (Hom W.toAffine W.toAffine)ˣ := ⟨u, u ^ 2, by rw [← pow_succ', hu3],
    by rw [← pow_succ, hu3]⟩
  let C : W.autGroup := (Hom.autGroupEquivUnits W.toAffine).symm U
  have hU_ne_one : U ≠ 1 := by
    intro h
    have h1 : u = 1 := congrArg Units.val h
    rw [h1, mul_one] at hu_eq
    have h3 : ((3 : ℤ) : Hom W.toAffine W.toAffine) = 0 := by
      calc ((3 : ℤ) : Hom W.toAffine W.toAffine)
          = (1 : Hom W.toAffine W.toAffine) + 1 + 1 := by norm_cast
        _ = 0 := hu_eq
    exact three_ne_zero_hom W h3
  have hC3 : orderOf C = 3 := by
    have hU3 : U ^ 3 = 1 := Units.ext (by simpa [U] using hu3)
    have hord : orderOf U = 3 := orderOf_eq_prime hU3 hU_ne_one
    rw [← (Hom.autGroupEquivUnits W.toAffine).orderOf_eq C, MulEquiv.apply_symm_apply, hord]
  have hC_ne : C.val ≠ 1 ∧ C.val ≠ W.negVariableChange := by
    have hneg : (⟨W.negVariableChange, W.negVariableChange_smul_self⟩ : W.autGroup) ^ 2 = 1 :=
      Subtype.ext (by rw [sq, Subgroup.coe_mul, W.negVariableChange_mul_self]; rfl)
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hC1 : C = 1 := Subtype.ext h
      have hdvd : orderOf C ∣ 1 := orderOf_dvd_iff_pow_eq_one.mpr (by rw [hC1, pow_one])
      have hle : orderOf C ≤ 1 := Nat.le_of_dvd one_pos hdvd
      omega
    · have hCn : C = ⟨W.negVariableChange, W.negVariableChange_smul_self⟩ := Subtype.ext h
      have hdvd : orderOf C ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr (by rw [hCn, hneg])
      have hle : orderOf C ≤ 2 := Nat.le_of_dvd (by decide) hdvd
      omega
  have hc4_or_c6 : W.c₄ = 0 ∨ W.c₆ = 0 := by
    by_contra h
    push Not at h
    rcases W.eq_one_or_eq_negVariableChange_of_c₄_ne_zero_of_c₆_ne_zero_of_smul_eq
        h.1 h.2 (MulAction.mem_stabilizer_iff.mp C.property) with h1 | h2
    · exact hC_ne.1 h1
    · exact hC_ne.2 h2
  have hc4 : W.c₄ = 0 := by
    rcases hc4_or_c6 with hc4 | hc6
    · exact hc4
    · exfalso
      have h2 : (2 : F) ≠ 0 := fun h0 ↦ by
        have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff F p 2).mp (by exact_mod_cast h0)
        exact absurd (Nat.le_of_dvd (by decide) hdvd) (by omega)
      have h3 : (3 : F) ≠ 0 := fun h0 ↦ by
        have hdvd : p ∣ 3 := (CharP.cast_eq_zero_iff F p 3).mp (by exact_mod_cast h0)
        exact absurd (Nat.le_of_dvd (by decide) hdvd) (by omega)
      let _ : Invertible (2 : F) := invertibleOfNonzero h2
      let _ : Invertible (3 : F) := invertibleOfNonzero h3
      set W₁ := W.toShortNF • W with hW₁
      have hW₁_short : W₁.IsShortNF := W.toShortNF_spec
      have hW₁_ell : W₁.IsElliptic := inferInstance
      have hc6' : W₁.c₆ = 0 := by rw [hW₁, variableChange_c₆, hc6, mul_zero]
      rw [c₆_of_isShortNF] at hc6'
      have h864 : (-864 : F) ≠ 0 := by
        have hprod : (-864 : F) = -(2 ^ 5 * 3 ^ 3) := by norm_num
        rw [hprod, neg_ne_zero]
        exact mul_ne_zero (pow_ne_zero 5 h2) (pow_ne_zero 3 h3)
      have ha6 : W₁.a₆ = 0 := (mul_eq_zero.mp hc6').resolve_left h864
      have hΔ : W₁.Δ ≠ 0 := W₁.isUnit_Δ.ne_zero
      rw [Δ_of_isShortNF, ha6] at hΔ
      have ha4 : W₁.a₄ ≠ 0 := fun h ↦ hΔ (by rw [h]; norm_num)
      have hW_eq : shortCurve W₁.a₄ (0 : F) = W.toShortNF • W := by
        rw [← hW₁, ← ha6, shortCurve_a₄_a₆ W₁]
      let eAut := MulAction.stabilizerEquivStabilizer hW_eq
      let C' : (shortCurve W₁.a₄ (0 : F)).autGroup := eAut C
      have hC'3 : orderOf C' = 3 := (eAut.orderOf_eq C).trans hC3
      have hu4 : (C'.val.u : F) ^ 4 = 1 :=
        ((mem_autGroup_shortCurve_zero_right_iff h2 h3 ha4 C'.val).mp C'.property).2.2.2
      have hC'4 : C' ^ 4 = 1 := by
        apply (autGroupShortCurveZeroRightMulEquiv h2 h3 ha4).injective
        rw [map_pow, map_one]
        exact Subtype.ext (Units.ext (by simpa [Subgroup.coe_pow] using hu4))
      have hdvd : 3 ∣ 4 := hC'3 ▸ orderOf_dvd_iff_pow_eq_one.mpr hC'4
      omega
  let Ω := AlgebraicClosure F
  let _ : Algebra (ZMod p) Ω := ZMod.algebra Ω p
  obtain ⟨D, hD⟩ := exists_smul_eq_shortCurve_zero_one_baseChange (F := F) (Ω := Ω) hp7 W hc4
  have hss_Ω : (W.baseChange Ω).IsSupersingular p := (isSupersingular_baseChange_iff Ω).mpr hss
  have hss_E0 : ((shortCurve (0 : ZMod p) 1).baseChange Ω).IsSupersingular p := by
    rw [← hD, isSupersingular_variableChange_iff]
    exact hss_Ω
  have hss_base : (shortCurve (0 : ZMod p) 1).IsSupersingular p := by
    have hE0_ell : (shortCurve (0 : ZMod p) 1).IsElliptic := by
      rw [isElliptic_iff, Δ_of_isShortNF, shortCurve_a₄, shortCurve_a₆, isUnit_iff_ne_zero]
      intro h
      have h432 : ((-432 : ℤ) : ZMod p) = 0 := by
        push_cast
        linear_combination h
      have hdvd : (p : ℤ) ∣ -432 := (ZMod.intCast_zmod_eq_zero_iff_dvd (-432) p).mp h432
      have hpos : p ∣ 432 := Int.natCast_dvd.mp (dvd_neg.mp hdvd)
      rcases hp_prime.dvd_mul.mp (show p ∣ 2 ^ 4 * 3 ^ 3 from hpos) with h2 | h3
      · have := hp_prime.dvd_of_dvd_pow h2; have := Nat.le_of_dvd (by decide) this; omega
      · have := hp_prime.dvd_of_dvd_pow h3; have := Nat.le_of_dvd (by decide) this; omega
    exact (isSupersingular_baseChange_iff Ω).mp hss_E0
  exact not_isSupersingular_shortCurve_zero_one_of_mod_three_eq_one hp3 hss_base

end GeometricObstructions

/-! ### Waterhouse's Theorem -/

section WaterhouseTheorem

private lemma factor_through_iterateRelativeFrobenius {F : Type*} [Field F] {p a : ℕ}
    [CharP F p] [Fact p.Prime] {W : WeierstrassCurve F}
    (φ : TauCeti.Isogeny W.toAffine W.toAffine)
    (hdeg : φ.degree = p ^ a) (hins : φ.inseparableDegree = p ^ a) :
    ∃ u : TauCeti.Isogeny (W.toAffine.map (iterateFrobenius F p a)) W.toAffine,
      u.degree = 1 ∧ u.comp (iterateRelativeFrobeniusIsogeny p W.toAffine a) = φ := by
  obtain ⟨u, hu, -⟩ := existsUnique_comp_iterateRelativeFrobeniusIsogeny_eq p φ hins
  have hdeg_u : u.degree * p ^ a = p ^ a := by
    have h := congrArg TauCeti.Isogeny.degree hu
    rwa [TauCeti.Isogeny.degree_comp, degree_iterateRelativeFrobeniusIsogeny, hdeg] at h
  have hpa_pos : 0 < p ^ a := expChar_pow_pos F p a
  exact ⟨u, (Nat.mul_eq_right hpa_pos.ne').mp hdeg_u, hu⟩

/-- **Waterhouse's theorem** on Frobenius traces of elliptic curves over finite fields:
for an elliptic curve $W$ over a finite field $F$ of characteristic $p$ with $\lvert F\rvert = p^a$,
the Frobenius trace $\beta = p^a + 1 - \lvert W(F)\rvert$ satisfies one of the six Waterhouse
conditions:
1. $\gcd(\beta, p) = 1$,
2. $a$ is even and $\beta = \pm 2 p^{a/2}$,
3. $a$ is even, $p \not\equiv 1 \pmod 3$, and $\beta = \pm p^{a/2}$,
4. $a$ is odd, $p \in \{2, 3\}$, and $\beta = \pm p^{(a+1)/2}$,
5. $a$ is odd and $\beta = 0$,
6. $a$ is even, $p \not\equiv 1 \pmod 4$, and $\beta = 0$. -/
public theorem frobeniusTrace_waterhouse_cases {F : Type*} [Field F] [Finite F] (p a : ℕ)
    [CharP F p] (W : WeierstrassCurve F) [W.IsElliptic] (hq : Nat.card F = p ^ a) :
    let β : ℤ := W.frobeniusTrace
    Int.gcd β p = 1 ∨
      (Even a ∧ (β = 2 * (p : ℤ) ^ (a / 2) ∨ β = -(2 * (p : ℤ) ^ (a / 2)))) ∨
      (Even a ∧ p % 3 ≠ 1 ∧ (β = (p : ℤ) ^ (a / 2) ∨ β = -((p : ℤ) ^ (a / 2)))) ∨
      (Odd a ∧ (p = 2 ∨ p = 3) ∧
        (β = (p : ℤ) ^ ((a + 1) / 2) ∨ β = -((p : ℤ) ^ ((a + 1) / 2)))) ∨
      (Odd a ∧ β = 0) ∨
      (Even a ∧ p % 4 ≠ 1 ∧ β = 0) := by
  intro β
  have hp_prime : p.Prime := CharP.char_is_prime F p
  have _ : Fact p.Prime := ⟨hp_prime⟩
  have ha_pos : 0 < a := by
    rcases eq_or_ne a 0 with rfl | ha0
    · rw [pow_zero] at hq
      exact absurd hq (Finite.one_lt_card (α := F)).ne'
    · exact Nat.pos_of_ne_zero ha0
  by_cases hpβ : (p : ℤ) ∣ β
  swap
  · left
    exact (hp_prime.coprime_iff_not_dvd.mpr fun hdvd ↦ hpβ (Int.natCast_dvd.mpr hdvd)).symm
  right
  have hss : W.IsSupersingular p := (isSupersingular_iff_dvd_frobeniusTrace p W).mpr hpβ
  have hHasse : β ^ 2 ≤ 4 * (p : ℤ) ^ a := by
    simpa [β, hq] using W.frobeniusTrace_sq_le_four_mul_card
  set π := frobeniusIsogeny W.toAffine
  set πhat := dualFrobeniusIsogeny W.toAffine
  have hπ_deg : π.degree = p ^ a := by rw [degree_frobeniusIsogeny, hq]
  have hπ_ins : π.inseparableDegree = p ^ a := by rw [inseparableDegree_frobeniusIsogeny, hq]
  have hπhat_pi : IsPurelyInseparable πhat.fieldPullback.fieldRange W.toAffine.FunctionField :=
    (isSupersingular_iff_isPurelyInseparable_dualFrobeniusIsogeny p W).mp hss
  have hπhat_deg : πhat.degree = p ^ a := by rw [degree_dualFrobeniusIsogeny, hq]
  have hπhat_ins : πhat.inseparableDegree = p ^ a := by
    rw [inseparableDegree_eq_degree_of_isPurelyInseparable, hπhat_deg]
  obtain ⟨u₁, hu₁_deg, hu₁⟩ := factor_through_iterateRelativeFrobenius π hπ_deg hπ_ins
  obtain ⟨u₂, hu₂_deg, hu₂⟩ := factor_through_iterateRelativeFrobenius πhat hπhat_deg hπhat_ins
  set Fa := iterateRelativeFrobeniusIsogeny p W.toAffine a
  have hβ_comp : β • Hom.id W.toAffine =
      (Hom.ofIsogeny u₁ + Hom.ofIsogeny u₂).comp (Hom.ofIsogeny Fa) := by
    rw [← ofIsogeny_frobeniusIsogeny_add_ofIsogeny_dualFrobeniusIsogeny,
      show frobeniusIsogeny W.toAffine = u₁.comp Fa from hu₁.symm,
      show dualFrobeniusIsogeny W.toAffine = u₂.comp Fa from hu₂.symm,
      ← Hom.ofIsogeny_comp_ofIsogeny, ← Hom.ofIsogeny_comp_ofIsogeny, Hom.add_comp]
  set u12 : Hom (W.toAffine.map (iterateFrobenius F p a)) W.toAffine :=
    Hom.ofIsogeny u₁ + Hom.ofIsogeny u₂
  set d : ℕ := u12.degree
  have hdeg_eq : β.natAbs ^ 2 = d * p ^ a := by
    have h := congrArg Hom.degree hβ_comp
    rw [Hom.degree_zsmul, Hom.degree_id, mul_one, Hom.degree_comp, Hom.degree_ofIsogeny,
      degree_iterateRelativeFrobeniusIsogeny] at h
    exact h
  have hd_le : d ≤ 4 := by
    have h1 : (d : ℤ) * (p : ℤ) ^ a ≤ 4 * (p : ℤ) ^ a := by
      have hdeg_z : (d : ℤ) * (p : ℤ) ^ a = β ^ 2 := by
        have hnat := congrArg Int.ofNat hdeg_eq
        calc (d : ℤ) * (p : ℤ) ^ a = Int.ofNat (d * p ^ a) := by simp [Int.ofNat_eq_natCast]
          _ = Int.ofNat (β.natAbs ^ 2) := hnat.symm
          _ = (β.natAbs : ℤ) ^ 2 := by simp [Int.ofNat_eq_natCast]
          _ = β ^ 2 := Int.natAbs_sq β
      rw [hdeg_z]
      exact hHasse
    have hpa_pos : (0 : ℤ) < (p : ℤ) ^ a := pow_pos (by exact_mod_cast hp_prime.pos) a
    exact_mod_cast le_of_mul_le_mul_right h1 hpa_pos
  by_cases hd0 : d = 0
  · have hβ0 : β = 0 := by
      rw [hd0, zero_mul, pow_eq_zero_iff two_ne_zero] at hdeg_eq
      exact Int.natAbs_eq_zero.mp hdeg_eq
    rcases Nat.even_or_odd a with ha_even | ha_odd
    · right; right; right; right
      refine ⟨ha_even, ?_, hβ0⟩
      intro hp4
      obtain ⟨m, rfl⟩ := ha_even
      have hm_pos : 0 < m := by omega
      have hpm_ne : ((p ^ m : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (pow_ne_zero m hp_prime.ne_zero)
      let φpm := mulByIntIsogenyOfNeZero W.toAffine hpm_ne
      have hpm_deg : φpm.degree = p ^ (m + m) := by
        rw [degree_mulByIntIsogenyOfNeZero, Int.natAbs_natCast, ← pow_mul, mul_two]
      have hpm_sep : φpm.separableDegree = 1 := by
        simpa [φpm] using
          (isSupersingular_iff_separableDegree_mulByIntIsogenyOfNeZero_pow_eq_one p W
            hm_pos.ne').mp hss
      have hpm_ins : φpm.inseparableDegree = p ^ (m + m) := by
        have hmul := φpm.separableDegree_mul_inseparableDegree
        rw [hpm_sep, one_mul, hpm_deg] at hmul
        exact hmul
      obtain ⟨u₃, _, hu₃⟩ := factor_through_iterateRelativeFrobenius φpm hpm_deg hpm_ins
      obtain ⟨u₁_inv, hu₁_inv_left, hu₁_inv_right⟩ :=
        exists_comp_eq_id_and_comp_eq_id_of_degree_eq_one u₁ hu₁_deg
      let u : Hom W.toAffine W.toAffine := Hom.ofIsogeny (u₃.comp u₁_inv)
      have hu_pi : u * Hom.ofIsogeny π = ((p ^ m : ℕ) : ℤ) • 1 := by
        have hpi_eq : π = u₁.comp Fa := hu₁.symm
        calc u * Hom.ofIsogeny π
            = (Hom.ofIsogeny u₃).comp ((Hom.ofIsogeny u₁_inv).comp
                ((Hom.ofIsogeny u₁).comp (Hom.ofIsogeny Fa))) := by
              rw [Hom.mul_def, show u = (Hom.ofIsogeny u₃).comp (Hom.ofIsogeny u₁_inv) from
                  (Hom.ofIsogeny_comp_ofIsogeny u₃ u₁_inv).symm,
                hpi_eq, ← Hom.ofIsogeny_comp_ofIsogeny, Hom.comp_assoc]
          _ = (Hom.ofIsogeny u₃).comp
                (((Hom.ofIsogeny u₁_inv).comp (Hom.ofIsogeny u₁)).comp (Hom.ofIsogeny Fa)) := by
              rw [← Hom.comp_assoc (Hom.ofIsogeny u₁_inv)]
          _ = (Hom.ofIsogeny u₃).comp (Hom.ofIsogeny Fa) := by
              rw [Hom.ofIsogeny_comp_ofIsogeny, hu₁_inv_left, ← Hom.id_def, Hom.id_comp]
          _ = Hom.ofIsogeny φpm := by
              rw [Hom.ofIsogeny_comp_ofIsogeny, hu₃]
          _ = ((p ^ m : ℕ) : ℤ) • 1 := by
              rw [ofIsogeny_mulByIntIsogeny, Hom.one_def]
      have hπ_sq : Hom.ofIsogeny π * Hom.ofIsogeny π = -(((p ^ (m + m) : ℕ) : ℤ) • 1) := by
        have h := ofIsogeny_frobeniusIsogeny_comp_ofIsogeny_frobeniusIsogeny W.toAffine
        have hβ' : W.frobeniusTrace = 0 := hβ0
        rw [hβ', zero_smul, zero_sub, hq, ← Hom.mul_def, ← Hom.one_def] at h
        simpa [natCast_zsmul] using h
      have hpu_comm : u * Hom.ofIsogeny π = Hom.ofIsogeny π * u := by
        rw [Hom.mul_def, Hom.mul_def, Hom.frobenius_comp]
      have hsq_eq : (u * u) * (Hom.ofIsogeny π * Hom.ofIsogeny π) =
          (-1) * (Hom.ofIsogeny π * Hom.ofIsogeny π) := by
        calc (u * u) * (Hom.ofIsogeny π * Hom.ofIsogeny π)
            = u * (u * Hom.ofIsogeny π) * Hom.ofIsogeny π := by simp only [mul_assoc]
          _ = u * (Hom.ofIsogeny π * u) * Hom.ofIsogeny π := by rw [hpu_comm]
          _ = (u * Hom.ofIsogeny π) * (u * Hom.ofIsogeny π) := by simp only [mul_assoc]
          _ = (((p ^ m : ℕ) : ℤ) • (1 : Hom W.toAffine W.toAffine)) *
                (((p ^ m : ℕ) : ℤ) • 1) := by rw [hu_pi]
          _ = ((p ^ (m + m) : ℕ) : ℤ) • (1 : Hom W.toAffine W.toAffine) := by
                rw [smul_mul_smul_comm, one_mul, ← Nat.cast_mul, ← pow_add]
          _ = -(Hom.ofIsogeny π * Hom.ofIsogeny π) := by rw [hπ_sq, neg_neg]
          _ = (-1) * (Hom.ofIsogeny π * Hom.ofIsogeny π) := by rw [neg_one_mul]
      have hpi2_ne : Hom.ofIsogeny π * Hom.ofIsogeny π ≠ 0 :=
        mul_ne_zero (Hom.ofIsogeny_ne_zero _) (Hom.ofIsogeny_ne_zero _)
      have hu_sq : u * u = -1 := mul_right_cancel₀ hpi2_ne hsq_eq
      exact not_isSupersingular_of_sq_eq_neg_one_end_of_mod_four_eq_one hp4 W ⟨u, hu_sq⟩ hss
    · right; right; right; left
      exact ⟨ha_odd, hβ0⟩
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
    rcases Nat.even_or_odd a with ha_even | ha_odd
    · obtain ⟨m, rfl⟩ := ha_even
      have hsq_d : IsSquare d := by
        have hmul : (β.natAbs) ^ 2 = d * (p ^ m) ^ 2 := by
          rw [hdeg_eq, ← pow_mul, mul_two]
        have hpm_ne : p ^ m ≠ 0 := pow_ne_zero m hp_prime.ne_zero
        have hdvd : p ^ m ∣ β.natAbs := by
          have : (p ^ m) ^ 2 ∣ β.natAbs ^ 2 := ⟨d, by linarith⟩
          exact (Nat.pow_dvd_pow_iff two_ne_zero).mp this
        obtain ⟨k, hk⟩ := hdvd
        have hmul' : k ^ 2 * (p ^ m) ^ 2 = d * (p ^ m) ^ 2 := by
          rw [hk, mul_pow, mul_comm ((p ^ m) ^ 2) (k ^ 2)] at hmul
          exact hmul
        have hdk : k ^ 2 = d := mul_right_cancel₀ (pow_ne_zero 2 hpm_ne) hmul'
        exact ⟨k, hdk.symm ▸ sq k⟩
      interval_cases hd_val : d
      · right; left
        have hm_div : (m + m) / 2 = m := by omega
        have hβ_pm : β = (p : ℤ) ^ m ∨ β = -((p : ℤ) ^ m) := by
          rw [one_mul, show p ^ (m + m) = (p ^ m) ^ 2 by rw [← pow_mul, mul_two]] at hdeg_eq
          have hpow : β.natAbs = p ^ m := (Nat.pow_left_injective two_ne_zero) hdeg_eq
          rcases Int.natAbs_eq β with hpos | hneg
          · left; rw [hpos, hpow]; push_cast; rfl
          · right; rw [hneg, hpow]; push_cast; rfl
        refine ⟨⟨m, rfl⟩, ?_, ?_⟩
        · intro hp3
          obtain ⟨u₁_inv, hu₁_left, hu₁_right⟩ :=
            exists_comp_eq_id_and_comp_eq_id_of_degree_eq_one u₁ hu₁_deg
          let v : Hom W.toAffine W.toAffine := Hom.ofIsogeny (u₂.comp u₁_inv)
          have h1v : 1 + v = u12.comp (Hom.ofIsogeny u₁_inv) := by
            calc (1 : Hom W.toAffine W.toAffine) + v
                = Hom.ofIsogeny (TauCeti.Isogeny.id W.toAffine) +
                    Hom.ofIsogeny (u₂.comp u₁_inv) := by rw [Hom.one_def, ← Hom.id_def]
              _ = Hom.ofIsogeny (u₁.comp u₁_inv) + Hom.ofIsogeny (u₂.comp u₁_inv) := by
                    rw [hu₁_right]
              _ = (Hom.ofIsogeny u₁).comp (Hom.ofIsogeny u₁_inv) +
                    (Hom.ofIsogeny u₂).comp (Hom.ofIsogeny u₁_inv) := by
                    rw [Hom.ofIsogeny_comp_ofIsogeny, Hom.ofIsogeny_comp_ofIsogeny]
              _ = u12.comp (Hom.ofIsogeny u₁_inv) := (Hom.add_comp _ _ _).symm
          have hdeg_v : v.degree = 1 := by
            rw [Hom.degree_ofIsogeny, TauCeti.Isogeny.degree_comp, hu₂_deg,
              (degree_eq_one_of_comp_eq_id hu₁_left).1, mul_one]
          have hdeg_1v : (1 + v).degree = 1 := by
            rw [h1v, Hom.degree_comp, show u12.degree = 1 from hd_val, Hom.degree_ofIsogeny,
              (degree_eq_one_of_comp_eq_id hu₁_left).1, mul_one]
          have hv_dual_mul : v.dual * v = 1 := by
            rw [Hom.mul_def, Hom.dual_comp_self, hdeg_v, one_nsmul, Hom.one_def]
          have h1v_dual_mul : (1 + v).dual * (1 + v) = 1 := by
            rw [Hom.mul_def, Hom.dual_comp_self, hdeg_1v, one_nsmul, Hom.one_def]
          have h1v_exp : (1 + v).dual * (1 + v) = 1 + v + v.dual + v.dual * v := by
            rw [Hom.dual_add, Hom.one_def, Hom.dual_id, ← Hom.one_def]
            simp only [add_mul, mul_add, one_mul, mul_one]
            abel
          rw [h1v_exp, hv_dual_mul] at h1v_dual_mul
          have hmul_v : (1 + v + v.dual + 1) * v = 1 * v := congrArg (· * v) h1v_dual_mul
          have hlhs : (1 + v + v.dual + 1) * v = v + v * v + v.dual * v + v := by
            simp only [add_mul, one_mul]
          rw [hlhs, hv_dual_mul, one_mul] at hmul_v
          have hv_quad : v * v + v + 1 = 0 := by
            have hsub : (v + v * v + 1 + v) - v = v - v := congrArg (· - v) hmul_v
            rw [sub_self] at hsub
            calc v * v + v + 1 = (v + v * v + 1 + v) - v := by abel
              _ = 0 := hsub
          exact not_isSupersingular_of_cubic_unit_end_of_mod_three_eq_one hp3 W ⟨v, hv_quad⟩ hss
        · simpa [hm_div] using hβ_pm
      · exfalso; obtain ⟨k, hk⟩ := hsq_d
        have : k ≤ 2 := by nlinarith
        interval_cases k <;> omega
      · exfalso; obtain ⟨k, hk⟩ := hsq_d
        have : k ≤ 2 := by nlinarith
        interval_cases k <;> omega
      · left
        have hm_div : (m + m) / 2 = m := by omega
        have hβ_pm : β = 2 * (p : ℤ) ^ m ∨ β = -(2 * (p : ℤ) ^ m) := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num,
            show p ^ (m + m) = (p ^ m) ^ 2 by rw [← pow_mul, mul_two], ← mul_pow] at hdeg_eq
          have hpow : β.natAbs = 2 * p ^ m := (Nat.pow_left_injective two_ne_zero) hdeg_eq
          rcases Int.natAbs_eq β with hpos | hneg
          · left; rw [hpos, hpow]; push_cast; rfl
          · right; rw [hneg, hpow]; push_cast; rfl
        refine ⟨⟨m, rfl⟩, ?_⟩
        simpa [hm_div] using hβ_pm
    · right; right; left
      have hfact := congrArg (fun n : ℕ ↦ n.factorization p) hdeg_eq
      rw [Nat.factorization_pow, smul_apply, smul_eq_mul,
        Nat.factorization_mul hd0 (expChar_pow_pos F p a).ne', add_apply,
        hp_prime.factorization_pow] at hfact
      simp only [Finsupp.single_eq_same] at hfact
      have hvd_odd : Odd (d.factorization p) := by
        obtain ⟨k, rfl⟩ := ha_odd
        have heq : 2 * β.natAbs.factorization p = d.factorization p + (2 * k + 1) := hfact
        have hle_fact : 2 * k + 1 ≤ 2 * β.natAbs.factorization p := by omega
        refine ⟨β.natAbs.factorization p - k - 1, ?_⟩
        omega
      have hvd_pos : d.factorization p ≠ 0 := fun h0 ↦ by
        rw [h0] at hvd_odd; exact absurd hvd_odd (by decide)
      have hp_dvd_d : p ∣ d := Nat.dvd_of_factorization_pos hvd_pos
      have hp_le_4 : p ≤ 4 := (Nat.le_of_dvd hd_pos hp_dvd_d).trans hd_le
      have hp23 : p = 2 ∨ p = 3 := by
        rcases hp_prime.eq_two_or_odd with rfl | hodd
        · exact Or.inl rfl
        · right
          have h2 : 2 ≤ p := hp_prime.two_le
          have hlt4 : p ≤ 4 := hp_le_4
          have hodd' : p % 2 = 1 := hodd
          omega
      have hd_eq_p : d = p := by
        rcases hp23 with rfl | rfl
        · interval_cases hd_val : d
          · omega
          · rfl
          · omega
          · have h4fact : (4 : ℕ).factorization 2 = 2 := by
              rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.Prime.factorization_pow Nat.prime_two]
              simp
            rw [h4fact] at hvd_odd
            exact absurd hvd_odd (by decide)
        · have := Nat.le_of_dvd hd_pos hp_dvd_d
          omega
      rw [hd_eq_p, ← pow_succ'] at hdeg_eq
      obtain ⟨k, rfl⟩ := ha_odd
      have hk_div : (2 * k + 1 + 1) / 2 = k + 1 := by omega
      have hpow_eq : β.natAbs ^ 2 = (p ^ (k + 1)) ^ 2 := by
        rw [hdeg_eq, ← pow_mul]
        congr 1
        omega
      have habs_eq : β.natAbs = p ^ (k + 1) := Nat.pow_left_injective two_ne_zero hpow_eq
      have hβ_pm : β = (p : ℤ) ^ (k + 1) ∨ β = -((p : ℤ) ^ (k + 1)) := by
        rcases Int.natAbs_eq β with hpos | hneg
        · left; rw [hpos, habs_eq]; push_cast; rfl
        · right; rw [hneg, habs_eq]; push_cast; rfl
      refine ⟨⟨k, rfl⟩, hp23, ?_⟩
      simpa [hk_div] using hβ_pm

end WaterhouseTheorem

/-! ### General Hasse Point-Count Bounds, Supersingular Even-Degree Traces, and Group Embeddings -/

section PointCountBounds

private lemma prod_zmod_card_dvd_of_injective {m n : ℕ} {G : Type*} [AddCommGroup G]
    (f : ZMod m × ZMod n →+ G) (hf : Function.Injective f) :
    m * n ∣ Nat.card G := by
  have h1 : Nat.card (ZMod m × ZMod n) ∣ Nat.card G := AddSubgroup.card_dvd_of_injective f hf
  simpa [Nat.card_prod, Nat.card_zmod] using h1

/-- **Hasse upper bound on rational point counts**: for an elliptic curve $W$ over any finite field
$F$ of cardinality $q = \lvert F\rvert$,
$\lvert W(F)\rvert \le q + 1 + \lfloor 2\sqrt{q}\rfloor = q + 1 + \lfloor \sqrt{4q}\rfloor$. -/
public theorem card_point_le_add_one_add_natSqrt {F : Type*} [Field F] [Finite F]
    (W : WeierstrassCurve F) [W.IsElliptic] :
    Nat.card W.toAffine.Point ≤ Nat.card F + 1 + Nat.sqrt (4 * Nat.card F) := by
  have hHasse :
      ((Nat.card W.toAffine.Point : ℤ) - ((Nat.card F : ℤ) + 1)) ^ 2 ≤ 4 * (Nat.card F : ℤ) :=
    W.hasse_bound
  by_cases hle : Nat.card W.toAffine.Point ≤ Nat.card F + 1
  · omega
  · have hdiff_sq : (Nat.card W.toAffine.Point - (Nat.card F + 1)) ^ 2 ≤ 4 * Nat.card F := by
      have hsub :
          ((Nat.card W.toAffine.Point - (Nat.card F + 1) : ℕ) : ℤ) =
            (Nat.card W.toAffine.Point : ℤ) - ((Nat.card F : ℤ) + 1) := by omega
      have hsq : ((Nat.card W.toAffine.Point - (Nat.card F + 1) : ℕ) : ℤ) ^ 2 ≤
          (4 * Nat.card F : ℕ) := by
        rw [hsub]
        simpa using hHasse
      exact_mod_cast hsq
    have hdiff_le : Nat.card W.toAffine.Point - (Nat.card F + 1) ≤ Nat.sqrt (4 * Nat.card F) :=
      Nat.le_sqrt.mpr (by simpa [sq] using hdiff_sq)
    omega

/-- **Hasse lower bound on rational point counts**: for an elliptic curve $W$ over any finite field
$F$ of cardinality $q = \lvert F\rvert$,
$q + 1 - \lfloor \sqrt{4q}\rfloor \le \lvert W(F)\rvert$. -/
public theorem add_one_sub_natSqrt_le_card_point {F : Type*} [Field F] [Finite F]
    (W : WeierstrassCurve F) [W.IsElliptic] :
    Nat.card F + 1 - Nat.sqrt (4 * Nat.card F) ≤ Nat.card W.toAffine.Point := by
  have hHasse :
      ((Nat.card W.toAffine.Point : ℤ) - ((Nat.card F : ℤ) + 1)) ^ 2 ≤ 4 * (Nat.card F : ℤ) :=
    W.hasse_bound
  by_cases hle : Nat.card F + 1 ≤ Nat.card W.toAffine.Point
  · omega
  · have hdiff_sq : (Nat.card F + 1 - Nat.card W.toAffine.Point) ^ 2 ≤ 4 * Nat.card F := by
      have hsub :
          ((Nat.card F + 1 - Nat.card W.toAffine.Point : ℕ) : ℤ) =
            -((Nat.card W.toAffine.Point : ℤ) - ((Nat.card F : ℤ) + 1)) := by omega
      have hsq : ((Nat.card F + 1 - Nat.card W.toAffine.Point : ℕ) : ℤ) ^ 2 ≤
          (4 * Nat.card F : ℕ) := by
        rw [hsub, neg_sq]
        simpa using hHasse
      exact_mod_cast hsq
    have hdiff_le : Nat.card F + 1 - Nat.card W.toAffine.Point ≤ Nat.sqrt (4 * Nat.card F) :=
      Nat.le_sqrt.mpr (by simpa [sq] using hdiff_sq)
    omega

/-- Over any finite field $F$, no integer $N > \lvert F\rvert + 1 + \lfloor\sqrt{4\lvert F\rvert}
\rfloor$ divides $\lvert W(F)\rvert$. -/
public theorem not_dvd_card_point_of_hasse_upper {F : Type*} [Field F] [Finite F]
    (W : WeierstrassCurve F) [W.IsElliptic] {N : ℕ}
    (hN : Nat.card F + 1 + Nat.sqrt (4 * Nat.card F) < N) :
    ¬ (N ∣ Nat.card W.toAffine.Point) := by
  intro hdvd
  have hle : Nat.card W.toAffine.Point ≤ Nat.card F + 1 + Nat.sqrt (4 * Nat.card F) :=
    card_point_le_add_one_add_natSqrt W
  have hN_le : N ≤ Nat.card W.toAffine.Point := Nat.le_of_dvd Nat.card_pos hdvd
  omega

/-- Over any finite field $F$, if $m n \nmid \lvert W(F)\rvert$, then there is no injective
additive group homomorphism $\mathbb{Z}/m\mathbb{Z} \times \mathbb{Z}/n\mathbb{Z} \to_+ W(F)$. -/
public theorem not_injective_addMonoidHom_prod_zmod_of_not_dvd_card_point {F : Type*} [Field F]
    [DecidableEq F] (W : WeierstrassCurve F) {m n : ℕ}
    (hndvd : ¬ (m * n ∣ Nat.card W.toAffine.Point))
    (f : ZMod m × ZMod n →+ W.toAffine.Point) : ¬ Function.Injective f :=
  fun hf ↦ hndvd (prod_zmod_card_dvd_of_injective f hf)

/-- Over any finite field $F$, there is no injective additive group homomorphism
$\mathbb{Z}/m\mathbb{Z} \times \mathbb{Z}/n\mathbb{Z} \to_+ W(F)$ whenever
$m n > \lvert F\rvert + 1 + \lfloor\sqrt{4\lvert F\rvert}\rfloor$. -/
public theorem not_injective_addMonoidHom_prod_zmod_of_hasse_upper {F : Type*} [Field F]
    [DecidableEq F] [Finite F] (W : WeierstrassCurve F) [W.IsElliptic] {m n : ℕ}
    (hmn : Nat.card F + 1 + Nat.sqrt (4 * Nat.card F) < m * n)
    (f : ZMod m × ZMod n →+ W.toAffine.Point) : ¬ Function.Injective f :=
  not_injective_addMonoidHom_prod_zmod_of_not_dvd_card_point W
    (not_dvd_card_point_of_hasse_upper W hmn) f

/-- Over a finite field $F$ of characteristic $p$ and even extension degree $2m$
($\lvert F\rvert = p^{2m}$), if an elliptic curve $W / F$ has supersingular Frobenius trace
($p \mid \beta$), then $\beta$ lies in the Waterhouse even-degree supersingular spectrum:
$\beta = \pm 2 p^m$, or $p \not\equiv 1 \pmod 3$ and $\beta = \pm p^m$, or
$p \not\equiv 1 \pmod 4$ and $\beta = 0$. -/
public theorem frobeniusTrace_mem_supersingular_of_even {F : Type*} [Field F] [Finite F]
    (p m : ℕ) [CharP F p] (W : WeierstrassCurve F) [W.IsElliptic]
    (hq : Nat.card F = p ^ (2 * m)) (hdvd : (p : ℤ) ∣ W.frobeniusTrace) :
    (W.frobeniusTrace = 2 * (p : ℤ) ^ m ∨ W.frobeniusTrace = -(2 * (p : ℤ) ^ m)) ∨
      (p % 3 ≠ 1 ∧ (W.frobeniusTrace = (p : ℤ) ^ m ∨ W.frobeniusTrace = -((p : ℤ) ^ m))) ∨
      (p % 4 ≠ 1 ∧ W.frobeniusTrace = 0) := by
  have hp_prime : p.Prime := CharP.char_is_prime F p
  have hW := frobeniusTrace_waterhouse_cases p (2 * m) W hq
  have hdiv : (2 * m) / 2 = m := Nat.mul_div_cancel_left m two_pos
  have hnot_odd : ¬ Odd (2 * m) := Nat.not_odd_iff_even.mpr ⟨m, by ring⟩
  rcases hW with hgcd | h2 | h3 | h4 | h5 | h6
  · exfalso
    have hdvd_gcd : p ∣ Int.gcd W.frobeniusTrace p :=
      Nat.dvd_gcd (Int.natCast_dvd.mp hdvd) dvd_rfl
    change p ∣ Int.gcd W.frobeniusTrace p at hdvd_gcd
    rw [hgcd] at hdvd_gcd
    exact absurd (Nat.le_of_dvd one_pos hdvd_gcd) (Nat.not_le_of_gt hp_prime.one_lt)
  · left
    simpa [hdiv] using h2.2
  · right; left
    exact ⟨h3.2.1, by simpa [hdiv] using h3.2.2⟩
  · exact absurd h4.1 hnot_odd
  · exact absurd h5.1 hnot_odd
  · right; right
    exact ⟨h6.2.1, h6.2.2⟩

end PointCountBounds

/-! Non-vacuity check: ordinary curve $y^2 = x^3 + x$ over $\mathbb{F}_5$ has trace $2$. -/
example :
    let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let W : WeierstrassCurve (ZMod 5) := ⟨0, 0, 0, 1, 0⟩
    W.IsElliptic ∧ W.frobeniusTrace = 2 ∧ Int.gcd W.frobeniusTrace 5 = 1 := by
  let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let W : WeierstrassCurve (ZMod 5) := ⟨0, 0, 0, 1, 0⟩
  have hE : W.IsElliptic := by rw [isElliptic_iff]; decide
  have hpc : W.pointCount = 4 := by
    rw [pointCount_def, Nat.card_congr (Equiv.subtypeEquivRight
      (q := fun P : ZMod 5 × ZMod 5 ↦ P.2 ^ 2 = P.1 ^ 3 + P.1) fun P ↦ by
        rw [Affine.equation_iff]; simp [W]), Nat.card_eq_fintype_card]
    decide
  have htr : W.frobeniusTrace = 2 := by
    rw [frobeniusTrace_def, hpc, Nat.card_zmod]
    norm_num
  exact ⟨hE, htr, by rw [htr]; decide⟩

end PaperLib.WeierstrassCurve
