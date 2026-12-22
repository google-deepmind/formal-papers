module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.RationalRoot
import TauCeti.LinearAlgebra.Charpoly.Quotient

/-!
# Mahler-Type Expansion Factors for Polynomials, Endomorphisms, and Matrices

This module develops Mahler-type dilation expansion factors for complex polynomials, integer
polynomials, real and rational linear endomorphisms, real matrices, and integer lattice
endomorphisms, together with the minimal-invariant-subspace characterization relating the
arithmetic-progression expansion factor $H^\circ(T)$ and the ambient expansion factor $H(T)$.

## Main declarations

- `Polynomial.dilateFactor`, `Polynomial.intDilateFactor`, `Polynomial.dilateFactorMin`:
  complex and integer polynomial Mahler-type dilation factors and minimal divisor factor
  $H^\circ(f) \in \mathrm{WithTop}\,\mathbb{R}$, with multiplicativity, divisibility monotonicity,
  attainment, and irreducibility equality.
- `LinearMap.dilateExpansion`, `LinearMap.circDilateExpansion`, `LinearMap.ratDilateExpansion`,
  `LinearMap.intDilateExpansion`, `Matrix.dilateExpansion`, `Matrix.circDilateExpansion`:
  operator and matrix expansion factors, conjugation invariance, invariant-subspace
  multiplicativity and monotonicity, epigraph zero-extension invariance
  (`LinearMap.dilateExpansion_prod_zero`), and `ℤ`/`ℚ`/`ℝ` scalar-extension bridges.
- `LinearMap.circDilateExpansion_eq_iInf_ratDilateExpansion`,
  `LinearMap.exists_minimal_invariant_submodule_circDilateExpansion`,
  `LinearMap.dilateFactorMin_charpoly_eq_iInf_ratDilateExpansion`,
  `LinearMap.exists_minimal_invariant_submodule_eq_dilateFactorMin`,
  `LinearMap.circDilateExpansion_eq_dilateExpansion_of_simple`: minimal-invariant-subspace
  characterization of $H^\circ(T)$.
- Non-vacuity and separation witnesses: `Polynomial.dilateFactorMin_one`,
  `Matrix.circDilateExpansion_lt_dilateExpansion_diag_zero_two`,
  `Matrix.circDilateExpansion_eq_dilateExpansion_companion_X_sq_sub_two`,
  `LinearMap.exists_extends_circDilateExpansion_lt_dilateExpansion`, and
  `LinearMap.exists_extends_circDilateExpansion_eq_dilateExpansion`.

## References

* D. Krachun, F. Petrov, *Tight lower bound on $|A+\lambda A|$ for algebraic integer $\lambda$*,
  arXiv:2311.09399 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped Polynomial nonZeroDivisors Matrix

namespace Polynomial

/-! ### 1. Polynomial Expansion Factors `dilateFactor`, `intDilateFactor`, `dilateFactorMin` -/

section ComplexFactor

/-- The complex Mahler-type **dilation factor** of `f : ℂ[X]`, defined as
`‖f.leadingCoeff‖ * ∏ z, (1 + ‖z‖)` over the multiset of complex roots of `f`. -/
noncomputable def dilateFactor (f : ℂ[X]) : ℝ :=
  ‖f.leadingCoeff‖ * (f.roots.map (fun z ↦ 1 + ‖z‖)).prod

/-- Definitional expansion of `Polynomial.dilateFactor`. -/
theorem dilateFactor_def (f : ℂ[X]) :
    f.dilateFactor = ‖f.leadingCoeff‖ * (f.roots.map (fun z ↦ 1 + ‖z‖)).prod := by
  rfl

private lemma one_le_prod_one_add_norm_roots (f : ℂ[X]) :
    1 ≤ (f.roots.map (fun z ↦ 1 + ‖z‖)).prod := by
  refine Multiset.one_le_prod fun x hx ↦ ?_
  obtain ⟨z, -, rfl⟩ := Multiset.mem_map.mp hx
  linarith [norm_nonneg z]

/-- The dilation factor of any complex polynomial is nonnegative. -/
theorem dilateFactor_nonneg (f : ℂ[X]) : 0 ≤ f.dilateFactor := by
  rw [dilateFactor_def]
  exact mul_nonneg (norm_nonneg _) (le_trans zero_le_one (one_le_prod_one_add_norm_roots f))

@[simp] theorem dilateFactor_zero : (0 : ℂ[X]).dilateFactor = 0 := by simp [dilateFactor_def]

@[simp] theorem dilateFactor_one : (1 : ℂ[X]).dilateFactor = 1 := by simp [dilateFactor_def]

@[simp] theorem dilateFactor_C (c : ℂ) : (C c).dilateFactor = ‖c‖ := by simp [dilateFactor_def]

@[simp] theorem dilateFactor_X : (X : ℂ[X]).dilateFactor = 1 := by simp [dilateFactor_def]

@[simp]
theorem dilateFactor_X_sub_C (z : ℂ) : (X - C z).dilateFactor = 1 + ‖z‖ := by
  simp [dilateFactor_def]

@[simp]
theorem dilateFactor_X_add_C (z : ℂ) : (X + C z).dilateFactor = 1 + ‖z‖ := by
  have h : (X + C z : ℂ[X]) = X - C (-z) := by rw [map_neg, sub_neg_eq_add]
  rw [h, dilateFactor_X_sub_C, norm_neg]

/-- Multiplicativity of `Polynomial.dilateFactor` on all complex polynomials. -/
theorem dilateFactor_mul (p q : ℂ[X]) :
    (p * q).dilateFactor = p.dilateFactor * q.dilateFactor := by
  by_cases hp : p = 0
  · subst hp; simp
  by_cases hq : q = 0
  · subst hq; simp
  rw [dilateFactor_def, dilateFactor_def, dilateFactor_def, leadingCoeff_mul, norm_mul,
    roots_mul (mul_ne_zero hp hq), Multiset.map_add, Multiset.prod_add]
  ring

/-- Multiplicativity of `Polynomial.dilateFactor` over finite products. -/
theorem dilateFactor_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) :
    (∏ i ∈ s, f i).dilateFactor = ∏ i ∈ s, (f i).dilateFactor := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, dilateFactor_mul, ih, Finset.prod_insert hi]

/-- For a linear factor `C a * X + C b` with `a ≠ 0`, `dilateFactor` equals `‖a‖ + ‖b‖`. -/
theorem dilateFactor_C_mul_X_add_C (a b : ℂ) :
    (C a * X + C b).dilateFactor = if a = 0 then ‖b‖ else ‖a‖ + ‖b‖ := by
  by_cases ha : a = 0
  · subst ha; simp
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ha)]
  have hfac : (C a * X + C b : ℂ[X]) = C a * (X - C (-b / a)) := by
    rw [mul_sub, ← C_mul, mul_div_cancel₀ _ ha, map_neg, sub_neg_eq_add]
  rw [hfac, dilateFactor_mul, dilateFactor_C, dilateFactor_X_sub_C, neg_div, norm_neg, norm_div,
    mul_add, mul_one, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr ha)]

/-- Any monic complex polynomial has `dilateFactor` at least `1`. -/
theorem one_le_dilateFactor_of_monic {f : ℂ[X]} (hf : f.Monic) : 1 ≤ f.dilateFactor := by
  rw [dilateFactor_def, hf.leadingCoeff, norm_one, one_mul]
  exact one_le_prod_one_add_norm_roots f

end ComplexFactor

section IntFactor

/-- The **Mahler-type dilation factor** of an integer polynomial `f : ℤ[X]`, defined as
`|f.leadingCoeff| * ∏ z, (1 + ‖z‖)` over the multiset of complex roots of `f`. -/
noncomputable def intDilateFactor (f : ℤ[X]) : ℝ :=
  |((f.leadingCoeff : ℤ) : ℝ)| * ((f.map (algebraMap ℤ ℂ)).roots.map (fun z ↦ 1 + ‖z‖)).prod

/-- Definitional expansion of `Polynomial.intDilateFactor`. -/
theorem intDilateFactor_def (f : ℤ[X]) :
    f.intDilateFactor =
      |((f.leadingCoeff : ℤ) : ℝ)| *
        ((f.map (algebraMap ℤ ℂ)).roots.map (fun z ↦ 1 + ‖z‖)).prod := by
  rfl

/-- `Polynomial.intDilateFactor f` equals `Polynomial.dilateFactor` of `f` mapped to `ℂ[X]`. -/
theorem intDilateFactor_eq_dilateFactor_map (f : ℤ[X]) :
    f.intDilateFactor = (f.map (algebraMap ℤ ℂ)).dilateFactor := by
  rw [intDilateFactor_def, dilateFactor_def,
    leadingCoeff_map_of_injective (FaithfulSMul.algebraMap_injective ℤ ℂ)]
  simp [Complex.norm_intCast]

/-- `Polynomial.intDilateFactor` is always nonnegative. -/
theorem intDilateFactor_nonneg (f : ℤ[X]) : 0 ≤ f.intDilateFactor := by
  rw [intDilateFactor_eq_dilateFactor_map]
  exact dilateFactor_nonneg _

@[simp]
theorem intDilateFactor_zero : (0 : ℤ[X]).intDilateFactor = 0 := by
  simp [intDilateFactor_eq_dilateFactor_map]

@[simp]
theorem intDilateFactor_one : (1 : ℤ[X]).intDilateFactor = 1 := by
  simp [intDilateFactor_eq_dilateFactor_map]

@[simp]
theorem intDilateFactor_X : (X : ℤ[X]).intDilateFactor = 1 := by
  simp [intDilateFactor_eq_dilateFactor_map]

/-- Every nonzero integer polynomial has `intDilateFactor` at least `1`. -/
theorem one_le_intDilateFactor {f : ℤ[X]} (hf : f ≠ 0) : 1 ≤ f.intDilateFactor := by
  rw [intDilateFactor_def]
  have hlc : (1 : ℤ) ≤ |f.leadingCoeff| := Int.one_le_abs (leadingCoeff_ne_zero.mpr hf)
  exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hlc) (one_le_prod_one_add_norm_roots _)

@[simp]
theorem intDilateFactor_neg (f : ℤ[X]) : (-f).intDilateFactor = f.intDilateFactor := by
  simp [intDilateFactor_def]

/-- Multiplicativity of `Polynomial.intDilateFactor` on `ℤ[X]`. -/
theorem intDilateFactor_mul (f g : ℤ[X]) :
    (f * g).intDilateFactor = f.intDilateFactor * g.intDilateFactor := by
  simp [intDilateFactor_eq_dilateFactor_map, dilateFactor_mul]

/-- Monotonicity of `Polynomial.intDilateFactor` under divisibility when the target is nonzero. -/
theorem intDilateFactor_le_of_dvd {f g : ℤ[X]} (hgf : g ∣ f) (hf : f ≠ 0) :
    g.intDilateFactor ≤ f.intDilateFactor := by
  obtain ⟨h, rfl⟩ := hgf
  rw [intDilateFactor_mul]
  exact le_mul_of_one_le_right (intDilateFactor_nonneg g)
    (one_le_intDilateFactor (right_ne_zero_of_mul hf))

/-- Invariance of `Polynomial.intDilateFactor` under any finite complex linear factorization
`∏ i ∈ s, (C (a i) * X + C (b i))` with `a i ≠ 0` on `s`. -/
theorem intDilateFactor_eq_prod_of_splits (f : ℤ[X]) {ι : Type*} (s : Finset ι) (a b : ι → ℂ)
    (ha : ∀ i ∈ s, a i ≠ 0)
    (hf : f.map (algebraMap ℤ ℂ) = ∏ i ∈ s, (C (a i) * X + C (b i))) :
    f.intDilateFactor = ∏ i ∈ s, (‖a i‖ + ‖b i‖) := by
  rw [intDilateFactor_eq_dilateFactor_map, hf, dilateFactor_prod]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [dilateFactor_C_mul_X_add_C, ite_eq_right_iff.mpr (fun h ↦ absurd h (ha i hi))]

end IntFactor

section DilateFactorMin

/-- The minimal dilation factor `H^\circ(f)` of `f : ℂ[X]`, defined as the infimum in `WithTop ℝ`
of `g.intDilateFactor` over all irreducible `g : ℤ[X]` of degree at least `1` dividing `f` in
`ℂ[X]`. -/
noncomputable def dilateFactorMin (f : ℂ[X]) : WithTop ℝ :=
  sInf ((fun g : ℤ[X] ↦ (g.intDilateFactor : WithTop ℝ)) ''
    {g : ℤ[X] | Irreducible g ∧ 1 ≤ g.natDegree ∧ g.map (algebraMap ℤ ℂ) ∣ f})

/-- Definitional expansion of `Polynomial.dilateFactorMin`. -/
theorem dilateFactorMin_def (f : ℂ[X]) :
    f.dilateFactorMin = sInf ((fun g : ℤ[X] ↦ (g.intDilateFactor : WithTop ℝ)) ''
      {g : ℤ[X] | Irreducible g ∧ 1 ≤ g.natDegree ∧ g.map (algebraMap ℤ ℂ) ∣ f}) := by
  rfl

private lemma coe_intCast_rat_comp_complex :
    (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = algebraMap ℤ ℂ :=
  RingHom.ext_int _ _

private lemma exists_complex_root_of_natDegree_pos {g : ℤ[X]} (hg : 1 ≤ g.natDegree) :
    ∃ z : ℂ, (g.map (algebraMap ℤ ℂ)).IsRoot z := by
  have hdeg : 0 < (g.map (algebraMap ℤ ℂ)).natDegree := by
    rw [natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℂ)]
    exact hg
  have hne : (g.map (algebraMap ℤ ℂ)).roots ≠ 0 := by
    rw [← Multiset.card_pos, ← (IsAlgClosed.splits _).natDegree_eq_card_roots]
    exact hdeg
  obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero hne
  exact ⟨z, (mem_roots'.mp hz).2⟩

private lemma rat_dvd_of_shared_complex_root {p q : ℚ[X]} (hp : Irreducible p) {z : ℂ}
    (hzp : (p.map (algebraMap ℚ ℂ)).IsRoot z) (hzq : (q.map (algebraMap ℚ ℂ)).IsRoot z) :
    p ∣ q := by
  let d : ℚ[X] := EuclideanDomain.gcd p q
  have hd_not_unit : ¬ IsUnit d := by
    intro hunit
    have hbez := EuclideanDomain.gcd_eq_gcd_ab p q
    have hevd : (d.map (algebraMap ℚ ℂ)).eval z = 0 := by
      rw [show d = p * EuclideanDomain.gcdA p q + q * EuclideanDomain.gcdB p q from hbez,
        Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, eval_add, eval_mul,
        eval_mul, hzp, hzq]
      ring
    have hunitC : IsUnit ((d.map (algebraMap ℚ ℂ)).eval z) :=
      ((evalRingHom z).comp (mapRingHom (algebraMap ℚ ℂ))).isUnit_map hunit
    rw [hevd] at hunitC
    exact not_isUnit_zero hunitC
  obtain ⟨r, hr⟩ := EuclideanDomain.gcd_dvd_left p q
  obtain ⟨u, hu⟩ := (hp.isUnit_or_isUnit hr).resolve_left hd_not_unit
  have hp_dvd_d : p ∣ d := ⟨(u⁻¹ : ℚ[X]ˣ), by rw [hr, mul_assoc, ← hu, Units.mul_inv, mul_one]⟩
  exact hp_dvd_d.trans (EuclideanDomain.gcd_dvd_right p q)

private lemma rat_dvd_of_irreducible_complex_dvd {p q : ℚ[X]} (hp : Irreducible p)
    (hdvd : p.map (algebraMap ℚ ℂ) ∣ q.map (algebraMap ℚ ℂ)) : p ∣ q := by
  have hp_deg : 0 < (p.map (algebraMap ℚ ℂ)).natDegree := by
    rw [natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℚ ℂ)]
    refine Nat.pos_of_ne_zero fun h0 ↦ hp.not_isUnit ?_
    have hpC := eq_C_of_natDegree_eq_zero h0
    exact hpC ▸ isUnit_C.mpr (Ne.isUnit fun hc0 ↦ hp.ne_zero (by rw [hpC, hc0, C_0]))
  have hne : (p.map (algebraMap ℚ ℂ)).roots ≠ 0 := by
    rw [← Multiset.card_pos, ← (IsAlgClosed.splits _).natDegree_eq_card_roots]
    exact hp_deg
  obtain ⟨z, hz_mem⟩ := Multiset.exists_mem_of_ne_zero hne
  have hz_p : (p.map (algebraMap ℚ ℂ)).IsRoot z := (mem_roots'.mp hz_mem).2
  have hz_q : (q.map (algebraMap ℚ ℂ)).IsRoot z := by
    obtain ⟨r, hr⟩ := hdvd
    rw [IsRoot, hr, eval_mul, hz_p, zero_mul]
  exact rat_dvd_of_shared_complex_root hp hz_p hz_q

private lemma associated_of_shared_complex_root {g₁ g₂ : ℤ[X]}
    (hg₁ : Irreducible g₁) (hd₁ : 1 ≤ g₁.natDegree) (hg₂ : Irreducible g₂) {z : ℂ}
    (hz₁ : (g₁.map (algebraMap ℤ ℂ)).IsRoot z) (hz₂ : (g₂.map (algebraMap ℤ ℂ)).IsRoot z) :
    Associated g₁ g₂ := by
  have hg₁_prim : g₁.IsPrimitive := hg₁.isPrimitive (by omega)
  have hp₁_irr : Irreducible (g₁.map (Int.castRingHom ℚ)) :=
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hg₁_prim).mp hg₁
  have hz₁' : ((g₁.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ)).IsRoot z := by
    simpa [Polynomial.map_map, coe_intCast_rat_comp_complex] using hz₁
  have hz₂' : ((g₂.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ)).IsRoot z := by
    simpa [Polynomial.map_map, coe_intCast_rat_comp_complex] using hz₂
  have hp_dvd := rat_dvd_of_shared_complex_root hp₁_irr hz₁' hz₂'
  exact hg₁.associated_of_dvd hg₂
    ((IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast g₁ g₂ hg₁_prim).mpr hp_dvd)

private lemma intDilateFactor_eq_of_associated {g₁ g₂ : ℤ[X]} (h : Associated g₁ g₂) :
    g₁.intDilateFactor = g₂.intDilateFactor := by
  obtain ⟨u, rfl⟩ := h
  obtain ⟨r, hr, hru⟩ := Polynomial.isUnit_iff.mp u.isUnit
  rw [← hru]
  rcases Int.isUnit_iff.mp hr with rfl | rfl <;> simp

private lemma dilateFactorMin_bddBelow (f : ℂ[X]) :
    BddBelow ((fun g : ℤ[X] ↦ (g.intDilateFactor : WithTop ℝ)) ''
      {g : ℤ[X] | Irreducible g ∧ 1 ≤ g.natDegree ∧ g.map (algebraMap ℤ ℂ) ∣ f}) := by
  refine ⟨(1 : WithTop ℝ), ?_⟩
  rintro _ ⟨g, ⟨_, hgdeg, _⟩, rfl⟩
  exact WithTop.coe_le_coe.mpr (one_le_intDilateFactor fun h0 ↦ by simp [h0] at hgdeg)

/-- `Polynomial.dilateFactorMin f = ⊤` if and only if no irreducible `g : ℤ[X]` of degree at
least `1` divides `f` in `ℂ[X]`. -/
theorem dilateFactorMin_eq_top_iff (f : ℂ[X]) :
    f.dilateFactorMin = ⊤ ↔
      ¬ ∃ g : ℤ[X], Irreducible g ∧ 1 ≤ g.natDegree ∧ g.map (algebraMap ℤ ℂ) ∣ f := by
  let D : Set ℤ[X] := {g : ℤ[X] | Irreducible g ∧ 1 ≤ g.natDegree ∧ g.map (algebraMap ℤ ℂ) ∣ f}
  change sInf ((fun g : ℤ[X] ↦ (g.intDilateFactor : WithTop ℝ)) '' D) = ⊤ ↔ ¬ ∃ g, g ∈ D
  constructor
  · intro htop ⟨g, hg⟩
    have hnot : ¬ ((fun g : ℤ[X] ↦ (g.intDilateFactor : WithTop ℝ)) '' D ⊆ {⊤}) := by
      intro hsub
      have := hsub (Set.mem_image_of_mem _ hg)
      simp at this
    have heq := WithTop.sInf_eq hnot (dilateFactorMin_bddBelow f)
    rw [htop] at heq
    exact WithTop.top_ne_coe heq
  · intro hne
    have hD : D = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun g hg ↦ hne ⟨g, hg⟩
    simp [hD]

/-- `Polynomial.dilateFactorMin f ≠ ⊤` if and only if some irreducible `g : ℤ[X]` of degree at
least `1` divides `f` in `ℂ[X]`. -/
theorem dilateFactorMin_ne_top_iff (f : ℂ[X]) :
    f.dilateFactorMin ≠ ⊤ ↔
      ∃ g : ℤ[X], Irreducible g ∧ 1 ≤ g.natDegree ∧ g.map (algebraMap ℤ ℂ) ∣ f := by
  rw [ne_eq, dilateFactorMin_eq_top_iff, not_not]

/-- Any irreducible `g : ℤ[X]` of degree at least `1` dividing `f` in `ℂ[X]` upper-bounds
`f.dilateFactorMin`. -/
theorem dilateFactorMin_le_of_mem {f : ℂ[X]} {g : ℤ[X]} (hg_irr : Irreducible g)
    (hg_deg : 1 ≤ g.natDegree) (hg_dvd : g.map (algebraMap ℤ ℂ) ∣ f) :
    f.dilateFactorMin ≤ (g.intDilateFactor : WithTop ℝ) := by
  rw [dilateFactorMin_def]
  exact csInf_le (dilateFactorMin_bddBelow f) ⟨g, ⟨hg_irr, hg_deg, hg_dvd⟩, rfl⟩

/-- Whenever `f.dilateFactorMin ≠ ⊤`, the infimum defining `Polynomial.dilateFactorMin f` is
attained by an irreducible `g : ℤ[X]` of degree at least `1` dividing `f` in `ℂ[X]`. -/
theorem exists_irreducible_int_eq_dilateFactorMin {f : ℂ[X]} (hf : f.dilateFactorMin ≠ ⊤) :
    ∃ g : ℤ[X], Irreducible g ∧ 1 ≤ g.natDegree ∧ g.map (algebraMap ℤ ℂ) ∣ f ∧
      (g.intDilateFactor : WithTop ℝ) = f.dilateFactorMin := by
  by_cases hf0 : f = 0
  · subst hf0
    refine ⟨X, irreducible_X, by simp, dvd_zero _, le_antisymm ?_ ?_⟩
    · refine le_csInf ⟨(X.intDilateFactor : WithTop ℝ),
        ⟨X, ⟨irreducible_X, by simp, dvd_zero _⟩, rfl⟩⟩ ?_
      rintro _ ⟨g, ⟨_, hgdeg, _⟩, rfl⟩
      simpa using WithTop.coe_le_coe.mpr (one_le_intDilateFactor fun h0 ↦ by simp [h0] at hgdeg)
    · exact dilateFactorMin_le_of_mem irreducible_X (by simp) (dvd_zero _)
  let D : Set ℤ[X] := {g : ℤ[X] | Irreducible g ∧ 1 ≤ g.natDegree ∧ g.map (algebraMap ℤ ℂ) ∣ f}
  obtain ⟨g₀, hg₀⟩ := (dilateFactorMin_ne_top_iff f).mp hf
  classical
  let valOfRoot : ℂ → ℝ := fun z ↦
    if h : ∃ g ∈ D, (g.map (algebraMap ℤ ℂ)).IsRoot z then (Classical.choose h).intDilateFactor
    else 0
  let F : Finset ℝ := f.roots.toFinset.image valOfRoot
  have hsub : (fun g : ℤ[X] ↦ g.intDilateFactor) '' D ⊆ (F : Set ℝ) := by
    rintro _ ⟨g, hgD, rfl⟩
    obtain ⟨z, hz_root_g⟩ := exists_complex_root_of_natDegree_pos hgD.2.1
    have hz_root_f : f.IsRoot z := by
      obtain ⟨q, hq⟩ := hgD.2.2
      rw [IsRoot, hq, eval_mul, hz_root_g, zero_mul]
    have hex : ∃ h ∈ D, (h.map (algebraMap ℤ ℂ)).IsRoot z := ⟨g, hgD, hz_root_g⟩
    have hassoc := associated_of_shared_complex_root hgD.1 hgD.2.1 (Classical.choose_spec hex).1.1
      hz_root_g (Classical.choose_spec hex).2
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨z, Multiset.mem_toFinset.mpr (mem_roots'.mpr ⟨hf0, hz_root_f⟩), ?_⟩)
    simp only [valOfRoot]; split_ifs
    exact (intDilateFactor_eq_of_associated hassoc).symm
  have hS_fin : ((fun g : ℤ[X] ↦ g.intDilateFactor) '' D).Finite := F.finite_toSet.subset hsub
  let Sfin : Finset ℝ := hS_fin.toFinset
  have hSfin_ne : Sfin.Nonempty := ⟨g₀.intDilateFactor, hS_fin.mem_toFinset.mpr ⟨g₀, hg₀, rfl⟩⟩
  obtain ⟨gmin, hgmin_D, hgmin_eq⟩ := hS_fin.mem_toFinset.mp (Finset.min'_mem Sfin hSfin_ne)
  change gmin.intDilateFactor = Sfin.min' hSfin_ne at hgmin_eq
  refine ⟨gmin, hgmin_D.1, hgmin_D.2.1, hgmin_D.2.2, le_antisymm ?_ ?_⟩
  · rw [hgmin_eq, dilateFactorMin_def]
    refine le_csInf ⟨(g₀.intDilateFactor : WithTop ℝ), g₀, hg₀, rfl⟩ ?_
    rintro _ ⟨g, hgD, rfl⟩
    exact WithTop.coe_le_coe.mpr (Finset.min'_le Sfin g.intDilateFactor
      (hS_fin.mem_toFinset.mpr ⟨g, hgD, rfl⟩))
  · exact dilateFactorMin_le_of_mem hgmin_D.1 hgmin_D.2.1 hgmin_D.2.2

/-- Divisibility in `ℂ[X]` reverses `Polynomial.dilateFactorMin`. -/
theorem dilateFactorMin_le_of_dvd {p q : ℂ[X]} (hpq : p ∣ q) :
    q.dilateFactorMin ≤ p.dilateFactorMin := by
  by_cases hp : p.dilateFactorMin = ⊤
  · rw [hp]; exact le_top
  obtain ⟨g, hg_irr, hg_deg, hg_dvd, hg_eq⟩ := exists_irreducible_int_eq_dilateFactorMin hp
  rw [← hg_eq]
  exact dilateFactorMin_le_of_mem hg_irr hg_deg (hg_dvd.trans hpq)

/-- Every complex polynomial satisfies `1 ≤ f.dilateFactorMin` in `WithTop ℝ`. -/
theorem one_le_dilateFactorMin (f : ℂ[X]) : (1 : WithTop ℝ) ≤ f.dilateFactorMin := by
  by_cases hf : f.dilateFactorMin = ⊤
  · rw [hf]; exact le_top
  obtain ⟨g, _, hg_deg, _, hg_eq⟩ := exists_irreducible_int_eq_dilateFactorMin hf
  rw [← hg_eq]
  exact WithTop.coe_le_coe.mpr (one_le_intDilateFactor fun h0 ↦ by simp [h0] at hg_deg)

@[simp]
theorem dilateFactorMin_zero : (0 : ℂ[X]).dilateFactorMin = (1 : WithTop ℝ) :=
  le_antisymm
    ((dilateFactorMin_le_of_mem irreducible_X (by simp) (dvd_zero _)).trans_eq (by simp))
    (one_le_dilateFactorMin 0)

/-- Any nonzero constant complex polynomial has `dilateFactorMin` equal to `⊤`. -/
theorem dilateFactorMin_C {c : ℂ} (hc : c ≠ 0) : (C c).dilateFactorMin = ⊤ := by
  rw [dilateFactorMin_eq_top_iff]
  rintro ⟨g, _, hg_deg, hg_dvd⟩
  have hdeg0 : (g.map (algebraMap ℤ ℂ)).natDegree = 0 := Nat.eq_zero_of_le_zero
    ((natDegree_le_of_dvd hg_dvd (C_ne_zero.mpr hc)).trans_eq (natDegree_C c))
  rw [natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℂ)] at hdeg0
  omega

@[simp]
theorem dilateFactorMin_one : (1 : ℂ[X]).dilateFactorMin = ⊤ := by
  simpa using dilateFactorMin_C (c := (1 : ℂ)) one_ne_zero

private lemma exists_irreducible_int_dvd_of_natDegree_pos {g : ℤ[X]} (hg : 1 ≤ g.natDegree) :
    ∃ h : ℤ[X], Irreducible h ∧ 1 ≤ h.natDegree ∧ h ∣ g := by
  let gp : ℤ[X] := g.primPart
  have hgpQ_pos : 0 < (gp.map (algebraMap ℤ ℚ)).natDegree := by
    rw [natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ)]
    change 0 < g.primPart.natDegree
    rw [natDegree_primPart]
    exact hg
  obtain ⟨q, hq_irr, hq_dvd⟩ := exists_irreducible_of_natDegree_pos hgpQ_pos
  let qZ : ℤ[X] := IsLocalization.integerNormalization ℤ⁰ q
  obtain ⟨b, hb_mem, hb_eq⟩ := IsLocalization.integerNormalization_spec ℤ⁰ q
  have hb_ne : (b : ℤ) ≠ 0 := nonZeroDivisors.ne_zero hb_mem
  have h2 : qZ.map (algebraMap ℤ ℚ) = C (b : ℚ) * q := by
    simpa [Algebra.smul_def, smul_eq_C_mul] using hb_eq
  have hqZ_ne : qZ ≠ 0 := by
    intro h0
    have hq0 : qZ.map (algebraMap ℤ ℚ) = 0 := by rw [show qZ = 0 from h0, Polynomial.map_zero]
    rw [h2, mul_eq_zero, C_eq_zero] at hq0
    exact hq0.elim (fun hb0 ↦ hb_ne (by exact_mod_cast hb0)) hq_irr.ne_zero
  let h : ℤ[X] := qZ.primPart
  have hh_prim : h.IsPrimitive := isPrimitive_primPart qZ
  have hcontent_ne : qZ.content ≠ 0 := content_eq_zero_iff.not.mpr hqZ_ne
  have hmap_assoc : Associated (h.map (algebraMap ℤ ℚ)) q := by
    have h1 : qZ.map (algebraMap ℤ ℚ) = C (qZ.content : ℚ) * h.map (algebraMap ℤ ℚ) := by
      conv_lhs => rw [eq_C_content_mul_primPart qZ, Polynomial.map_mul, map_C]
      rfl
    have hc0 : (C (qZ.content : ℚ) : ℚ[X]) ≠ 0 := C_ne_zero.mpr (by exact_mod_cast hcontent_ne)
    have h3 : h.map (algebraMap ℤ ℚ) = C ((b : ℚ) / (qZ.content : ℚ)) * q := by
      apply mul_left_cancel₀ hc0
      rw [← h1, h2, ← mul_assoc, ← C_mul, mul_div_cancel₀ _ (by exact_mod_cast hcontent_ne)]
    have hdiv_unit : IsUnit (C ((b : ℚ) / (qZ.content : ℚ))) := isUnit_C.mpr
      (Ne.isUnit (div_ne_zero (by exact_mod_cast hb_ne) (by exact_mod_cast hcontent_ne)))
    exact (Associated.of_eq h3).trans (associated_unit_mul_left q _ hdiv_unit)
  have hhQ_irr : Irreducible (h.map (algebraMap ℤ ℚ)) := hmap_assoc.irreducible_iff.mpr hq_irr
  have hh_irr : Irreducible h :=
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hh_prim).mpr hhQ_irr
  have hh_deg : 1 ≤ h.natDegree := by
    by_contra hlt
    have h0Q : (h.map (algebraMap ℤ ℚ)).natDegree = 0 := by
      rw [natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ)]
      omega
    have hC := eq_C_of_natDegree_eq_zero h0Q
    exact hhQ_irr.not_isUnit
      (hC ▸ isUnit_C.mpr (Ne.isUnit fun hc0 ↦ hhQ_irr.ne_zero (by rw [hC, hc0, C_0])))
  have hh_dvd_gp : h ∣ gp :=
    (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast h gp hh_prim).mpr
      (hmap_assoc.dvd.trans hq_dvd)
  exact ⟨h, hh_irr, hh_deg, hh_dvd_gp.trans (primPart_dvd g)⟩

/-- Any integer polynomial `g : ℤ[X]` of degree at least `1` dividing `f` in `ℂ[X]` upper-bounds
`f.dilateFactorMin` by `g.intDilateFactor`. -/
theorem dilateFactorMin_le_of_int_dvd {f : ℂ[X]} {g : ℤ[X]} (hg_deg : 1 ≤ g.natDegree)
    (hg_dvd : g.map (algebraMap ℤ ℂ) ∣ f) :
    f.dilateFactorMin ≤ (g.intDilateFactor : WithTop ℝ) := by
  obtain ⟨h, hh_irr, hh_deg, hh_dvd⟩ := exists_irreducible_int_dvd_of_natDegree_pos hg_deg
  have hg_ne : g ≠ 0 := fun h0 ↦ by simp [h0] at hg_deg
  refine (dilateFactorMin_le_of_mem hh_irr hh_deg ?_).trans
    (WithTop.coe_le_coe.mpr (intDilateFactor_le_of_dvd hh_dvd hg_ne))
  exact (Polynomial.map_dvd _ hh_dvd).trans hg_dvd

/-- For any irreducible `f : ℤ[X]` of degree at least `1`,
`dilateFactorMin (f.map (algebraMap ℤ ℂ))` coincides with `f.intDilateFactor`. -/
theorem dilateFactorMin_eq_intDilateFactor_of_irreducible {f : ℤ[X]} (hf : Irreducible f)
    (hdeg : 1 ≤ f.natDegree) :
    (f.map (algebraMap ℤ ℂ)).dilateFactorMin = (f.intDilateFactor : WithTop ℝ) := by
  refine le_antisymm (dilateFactorMin_le_of_mem hf hdeg dvd_rfl) ?_
  rw [dilateFactorMin_def]
  refine le_csInf ⟨(f.intDilateFactor : WithTop ℝ), f, ⟨hf, hdeg, dvd_rfl⟩, rfl⟩ ?_
  rintro _ ⟨g, ⟨hg_irr, hg_deg, hg_dvd⟩, rfl⟩
  obtain ⟨z, hz_g⟩ := exists_complex_root_of_natDegree_pos hg_deg
  have hz_f : (f.map (algebraMap ℤ ℂ)).IsRoot z := by
    obtain ⟨q, hq⟩ := hg_dvd
    rw [IsRoot, hq, eval_mul, hz_g, zero_mul]
  rw [intDilateFactor_eq_of_associated
    (associated_of_shared_complex_root hf hdeg hg_irr hz_f hz_g)]

end DilateFactorMin

end Polynomial

namespace LinearMap

/-! ### 2. Operator Expansion Factors and Scalar-Extension Bridges -/

section RealOperators

variable {E E₁ E₂ : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  [AddCommGroup E₁] [Module ℝ E₁] [FiniteDimensional ℝ E₁]
  [AddCommGroup E₂] [Module ℝ E₂] [FiniteDimensional ℝ E₂]

/-- The **ambient dilation expansion factor** `H(T)` of a real linear endomorphism
`T : Module.End ℝ E`, defined as `∏ z, (1 + ‖z‖)` over its complex eigenvalues. -/
noncomputable def dilateExpansion (T : Module.End ℝ E) : ℝ :=
  ((T.charpoly.map (algebraMap ℝ ℂ)).roots.map (fun z ↦ 1 + ‖z‖)).prod

/-- Definitional expansion of `LinearMap.dilateExpansion`. -/
theorem dilateExpansion_def (T : Module.End ℝ E) :
    T.dilateExpansion =
      ((T.charpoly.map (algebraMap ℝ ℂ)).roots.map (fun z ↦ 1 + ‖z‖)).prod := by rfl

/-- `LinearMap.dilateExpansion T` equals `Polynomial.dilateFactor` of `T.charpoly` over `ℂ`. -/
theorem dilateExpansion_eq_dilateFactor (T : Module.End ℝ E) :
    T.dilateExpansion = (T.charpoly.map (algebraMap ℝ ℂ)).dilateFactor := by
  have hm : (T.charpoly.map (algebraMap ℝ ℂ)).Monic :=
    (T.charpoly_monic).map (algebraMap ℝ ℂ)
  rw [dilateExpansion_def, Polynomial.dilateFactor_def, hm.leadingCoeff, norm_one, one_mul]

/-- The **minimal arithmetic-progression expansion factor** `H^\circ(T)` of a real linear
endomorphism `T : Module.End ℝ E`, defined as `Polynomial.dilateFactorMin` of its complexified
characteristic polynomial. -/
noncomputable def circDilateExpansion (T : Module.End ℝ E) : WithTop ℝ :=
  Polynomial.dilateFactorMin (T.charpoly.map (algebraMap ℝ ℂ))

/-- Definitional expansion of `LinearMap.circDilateExpansion`. -/
theorem circDilateExpansion_def (T : Module.End ℝ E) :
    T.circDilateExpansion = Polynomial.dilateFactorMin (T.charpoly.map (algebraMap ℝ ℂ)) := by rfl

/-- For every finite-dimensional real endomorphism `T`, `1 ≤ T.dilateExpansion`. -/
theorem one_le_dilateExpansion (T : Module.End ℝ E) : 1 ≤ T.dilateExpansion := by
  rw [dilateExpansion_eq_dilateFactor]
  exact Polynomial.one_le_dilateFactor_of_monic ((T.charpoly_monic).map (algebraMap ℝ ℂ))

/-- `LinearMap.dilateExpansion` is always nonnegative. -/
theorem dilateExpansion_nonneg (T : Module.End ℝ E) : 0 ≤ T.dilateExpansion :=
  le_trans zero_le_one (one_le_dilateExpansion T)

/-- For every finite-dimensional real endomorphism `T`, `1 ≤ T.circDilateExpansion`. -/
theorem one_le_circDilateExpansion (T : Module.End ℝ E) :
    (1 : WithTop ℝ) ≤ T.circDilateExpansion :=
  Polynomial.one_le_dilateFactorMin _

@[simp]
theorem dilateExpansion_zero : (0 : Module.End ℝ E).dilateExpansion = 1 := by
  rw [dilateExpansion_eq_dilateFactor, charpoly_zero, Polynomial.map_pow, Polynomial.map_X]
  induction (Module.finrank ℝ E) with
  | zero => simp
  | succ n ih => rw [pow_succ, Polynomial.dilateFactor_mul, ih, Polynomial.dilateFactor_X, mul_one]

/-- Conjugating a real endomorphism by a linear equivalence preserves `dilateExpansion`. -/
theorem dilateExpansion_conj (e : E₁ ≃ₗ[ℝ] E₂) (T : Module.End ℝ E₁) :
    (e.conj T).dilateExpansion = T.dilateExpansion := by
  rw [dilateExpansion_def, dilateExpansion_def, e.charpoly_conj]

/-- Conjugating a real endomorphism by a linear equivalence preserves `circDilateExpansion`. -/
theorem circDilateExpansion_conj (e : E₁ ≃ₗ[ℝ] E₂) (T : Module.End ℝ E₁) :
    (e.conj T).circDilateExpansion = T.circDilateExpansion := by
  rw [circDilateExpansion_def, circDilateExpansion_def, e.charpoly_conj]

/-- Multiplicativity of `LinearMap.dilateExpansion` on an invariant subspace and its quotient. -/
theorem dilateExpansion_eq_mul_of_invariant (T : Module.End ℝ E) (W : Submodule ℝ E)
    (hW : ∀ x ∈ W, T x ∈ W) :
    T.dilateExpansion =
      (T.restrict hW).dilateExpansion * (W.mapQ W T hW).dilateExpansion := by
  rw [dilateExpansion_eq_dilateFactor, dilateExpansion_eq_dilateFactor,
    dilateExpansion_eq_dilateFactor,
    charpoly_eq_charpoly_restrict_mul_charpoly_mapQ W T hW, Polynomial.map_mul,
    Polynomial.dilateFactor_mul]

/-- Monotonicity of `LinearMap.dilateExpansion` under inclusion of invariant subspaces. -/
theorem dilateExpansion_mono_submodule (T : Module.End ℝ E) {W₁ W₂ : Submodule ℝ E}
    (h₁₂ : W₁ ≤ W₂) (hW₁ : ∀ x ∈ W₁, T x ∈ W₁) (hW₂ : ∀ x ∈ W₂, T x ∈ W₂) :
    (T.restrict hW₁).dilateExpansion ≤ (T.restrict hW₂).dilateExpansion := by
  let W₁' : Submodule ℝ W₂ := W₁.comap W₂.subtype
  have hW₁' : ∀ x ∈ W₁', T.restrict hW₂ x ∈ W₁' := fun ⟨x, _⟩ hx₁ ↦ hW₁ x hx₁
  let e : W₁' ≃ₗ[ℝ] W₁ :=
    { toFun := fun ⟨⟨x, _⟩, hx₁⟩ ↦ ⟨x, hx₁⟩, invFun := fun ⟨x, hx₁⟩ ↦ ⟨⟨x, h₁₂ hx₁⟩, hx₁⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hconj : e.conj ((T.restrict hW₂).restrict hW₁') = T.restrict hW₁ := by ext ⟨x, hx₁⟩; rfl
  rw [dilateExpansion_eq_mul_of_invariant (T.restrict hW₂) W₁' hW₁', ← dilateExpansion_conj e,
    hconj]
  exact le_mul_of_one_le_right (dilateExpansion_nonneg _) (one_le_dilateExpansion _)

/-- Extending `T : Module.End ℝ E` by zero to `E × ℝ` via `(x, t) ↦ (T x, 0)` preserves
`dilateExpansion` (used in epigraph-type reductions). -/
@[simp]
theorem dilateExpansion_prod_zero (T : Module.End ℝ E) :
    (T.prodMap (0 : Module.End ℝ ℝ)).dilateExpansion = T.dilateExpansion := by
  rw [dilateExpansion_eq_dilateFactor, dilateExpansion_eq_dilateFactor, charpoly_prodMap,
    charpoly_zero, Module.finrank_self, pow_one, Polynomial.map_mul, Polynomial.map_X,
    Polynomial.dilateFactor_mul, Polynomial.dilateFactor_X, mul_one]

end RealOperators

section RationalAndIntOperators

variable {V V₁ V₂ : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup V₁] [Module ℚ V₁] [FiniteDimensional ℚ V₁]
  [AddCommGroup V₂] [Module ℚ V₂] [FiniteDimensional ℚ V₂]

/-- The **rational dilation expansion factor** of a `ℚ`-linear endomorphism `T : Module.End ℚ V`,
defined as `∏ z, (1 + ‖z‖)` over its complex eigenvalues. -/
noncomputable def ratDilateExpansion (T : Module.End ℚ V) : ℝ :=
  ((T.charpoly.map (algebraMap ℚ ℂ)).roots.map (fun z ↦ 1 + ‖z‖)).prod

/-- Definitional expansion of `LinearMap.ratDilateExpansion`. -/
theorem ratDilateExpansion_def (T : Module.End ℚ V) :
    T.ratDilateExpansion =
      ((T.charpoly.map (algebraMap ℚ ℂ)).roots.map (fun z ↦ 1 + ‖z‖)).prod := by rfl

/-- `LinearMap.ratDilateExpansion T` equals `Polynomial.dilateFactor` of `T.charpoly` over `ℂ`. -/
theorem ratDilateExpansion_eq_dilateFactor (T : Module.End ℚ V) :
    T.ratDilateExpansion = (T.charpoly.map (algebraMap ℚ ℂ)).dilateFactor := by
  have hm : (T.charpoly.map (algebraMap ℚ ℂ)).Monic :=
    (T.charpoly_monic).map (algebraMap ℚ ℂ)
  rw [ratDilateExpansion_def, Polynomial.dilateFactor_def, hm.leadingCoeff, norm_one, one_mul]

/-- For every finite-dimensional rational endomorphism `T`, `1 ≤ T.ratDilateExpansion`. -/
theorem one_le_ratDilateExpansion (T : Module.End ℚ V) : 1 ≤ T.ratDilateExpansion := by
  rw [ratDilateExpansion_eq_dilateFactor]
  exact Polynomial.one_le_dilateFactor_of_monic ((T.charpoly_monic).map (algebraMap ℚ ℂ))

/-- `LinearMap.ratDilateExpansion` is always nonnegative. -/
theorem ratDilateExpansion_nonneg (T : Module.End ℚ V) : 0 ≤ T.ratDilateExpansion :=
  le_trans zero_le_one (one_le_ratDilateExpansion T)

@[simp]
theorem ratDilateExpansion_zero : (0 : Module.End ℚ V).ratDilateExpansion = 1 := by
  rw [ratDilateExpansion_eq_dilateFactor, charpoly_zero, Polynomial.map_pow, Polynomial.map_X]
  induction (Module.finrank ℚ V) with
  | zero => simp
  | succ n ih => rw [pow_succ, Polynomial.dilateFactor_mul, ih, Polynomial.dilateFactor_X, mul_one]

/-- Conjugating a rational endomorphism by a `ℚ`-linear equivalence preserves
`ratDilateExpansion`. -/
theorem ratDilateExpansion_conj (e : V₁ ≃ₗ[ℚ] V₂) (T : Module.End ℚ V₁) :
    (e.conj T).ratDilateExpansion = T.ratDilateExpansion := by
  rw [ratDilateExpansion_def, ratDilateExpansion_def, e.charpoly_conj]

/-- Multiplicativity of `LinearMap.ratDilateExpansion` on a `T`-invariant subspace and its
quotient. -/
theorem ratDilateExpansion_eq_mul_of_invariant (T : Module.End ℚ V) (W : Submodule ℚ V)
    (hW : ∀ x ∈ W, T x ∈ W) :
    T.ratDilateExpansion =
      (T.restrict hW).ratDilateExpansion * (W.mapQ W T hW).ratDilateExpansion := by
  rw [ratDilateExpansion_eq_dilateFactor, ratDilateExpansion_eq_dilateFactor,
    ratDilateExpansion_eq_dilateFactor,
    charpoly_eq_charpoly_restrict_mul_charpoly_mapQ W T hW, Polynomial.map_mul,
    Polynomial.dilateFactor_mul]

/-- Monotonicity of `LinearMap.ratDilateExpansion` under inclusion of `T`-invariant subspaces. -/
theorem ratDilateExpansion_mono_submodule (T : Module.End ℚ V) {W₁ W₂ : Submodule ℚ V}
    (h₁₂ : W₁ ≤ W₂) (hW₁ : ∀ x ∈ W₁, T x ∈ W₁) (hW₂ : ∀ x ∈ W₂, T x ∈ W₂) :
    (T.restrict hW₁).ratDilateExpansion ≤ (T.restrict hW₂).ratDilateExpansion := by
  let W₁' : Submodule ℚ W₂ := W₁.comap W₂.subtype
  have hW₁' : ∀ x ∈ W₁', T.restrict hW₂ x ∈ W₁' := fun ⟨x, _⟩ hx₁ ↦ hW₁ x hx₁
  let e : W₁' ≃ₗ[ℚ] W₁ :=
    { toFun := fun ⟨⟨x, _⟩, hx₁⟩ ↦ ⟨x, hx₁⟩, invFun := fun ⟨x, hx₁⟩ ↦ ⟨⟨x, h₁₂ hx₁⟩, hx₁⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hconj : e.conj ((T.restrict hW₂).restrict hW₁') = T.restrict hW₁ := by ext ⟨x, hx₁⟩; rfl
  rw [ratDilateExpansion_eq_mul_of_invariant (T.restrict hW₂) W₁' hW₁', ← ratDilateExpansion_conj e,
    hconj]
  exact le_mul_of_one_le_right (ratDilateExpansion_nonneg _) (one_le_ratDilateExpansion _)

variable {M M₁ M₂ : Type*} [AddCommGroup M] [Module ℤ M] [Module.Free ℤ M] [Module.Finite ℤ M]
  [AddCommGroup M₁] [Module ℤ M₁] [Module.Free ℤ M₁] [Module.Finite ℤ M₁]
  [AddCommGroup M₂] [Module ℤ M₂] [Module.Free ℤ M₂] [Module.Finite ℤ M₂]

/-- The **integer dilation expansion factor** of an endomorphism `T : Module.End ℤ M` of a finite
free `ℤ`-module, defined as `T.charpoly.intDilateFactor`. -/
noncomputable def intDilateExpansion (T : Module.End ℤ M) : ℝ :=
  T.charpoly.intDilateFactor

/-- Definitional expansion of `LinearMap.intDilateExpansion`. -/
theorem intDilateExpansion_def (T : Module.End ℤ M) :
    T.intDilateExpansion = T.charpoly.intDilateFactor := by rfl

/-- For every finite free `ℤ`-endomorphism `T`, `1 ≤ T.intDilateExpansion`. -/
theorem one_le_intDilateExpansion (T : Module.End ℤ M) : 1 ≤ T.intDilateExpansion := by
  rw [intDilateExpansion_def]
  exact Polynomial.one_le_intDilateFactor (T.charpoly_monic).ne_zero

/-- Conjugating a `ℤ`-linear endomorphism by a `ℤ`-linear equivalence preserves
`intDilateExpansion`. -/
theorem intDilateExpansion_conj (e : M₁ ≃ₗ[ℤ] M₂) (T : Module.End ℤ M₁) :
    (e.conj T).intDilateExpansion = T.intDilateExpansion := by
  rw [intDilateExpansion_def, intDilateExpansion_def, e.charpoly_conj]

end RationalAndIntOperators

section ScalarBridges

/-- If an endomorphism `T_S` on `Fin d → S` extends `T_R` on `Fin d → R` along a ring
homomorphism `φ : R →+* S`, then `T_S.charpoly = T_R.charpoly.map φ`. -/
theorem charpoly_eq_map_of_extends {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {d : ℕ} (T_R : Module.End R (Fin d → R)) (T_S : Module.End S (Fin d → S))
    (h : ∀ v : Fin d → R, T_S (φ ∘ v) = φ ∘ T_R v) :
    T_S.charpoly = T_R.charpoly.map φ := by
  let bR := Pi.basisFun R (Fin d)
  let bS := Pi.basisFun S (Fin d)
  rw [← charpoly_toMatrix T_S bS, ← charpoly_toMatrix T_R bR, ← Matrix.charpoly_map]
  congr 1
  ext i j
  rw [Matrix.map_apply, toMatrix_apply, toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_repr]
  have hbj : bS j = φ ∘ bR j := by
    ext k
    simp only [bS, bR, Pi.basisFun_apply, Function.comp_apply]
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [hkj]
  rw [hbj, h (bR j), Function.comp_apply]

/-- If `T_ℚ` on `Fin d → ℚ` extends `T_ℤ` on `Fin d → ℤ`, then
`T_ℚ.charpoly = T_ℤ.charpoly.map (algebraMap ℤ ℚ)`. -/
theorem charpoly_rat_eq_map_int {d : ℕ} (T_ℤ : Module.End ℤ (Fin d → ℤ))
    (T_ℚ : Module.End ℚ (Fin d → ℚ))
    (hℚ : ∀ v : Fin d → ℤ, T_ℚ (fun i ↦ (v i : ℚ)) = fun i ↦ (T_ℤ v i : ℚ)) :
    T_ℚ.charpoly = T_ℤ.charpoly.map (algebraMap ℤ ℚ) :=
  charpoly_eq_map_of_extends (algebraMap ℤ ℚ) T_ℤ T_ℚ fun v ↦ by
    simpa [Function.comp_def] using hℚ v

/-- If `T_ℝ` on `Fin d → ℝ` extends `T_ℤ` on `Fin d → ℤ`, then
`T_ℝ.charpoly = T_ℤ.charpoly.map (algebraMap ℤ ℝ)`. -/
theorem charpoly_real_eq_map_int {d : ℕ} (T_ℤ : Module.End ℤ (Fin d → ℤ))
    (T_ℝ : Module.End ℝ (Fin d → ℝ))
    (hℝ : ∀ v : Fin d → ℤ, T_ℝ (fun i ↦ (v i : ℝ)) = fun i ↦ (T_ℤ v i : ℝ)) :
    T_ℝ.charpoly = T_ℤ.charpoly.map (algebraMap ℤ ℝ) :=
  charpoly_eq_map_of_extends (algebraMap ℤ ℝ) T_ℤ T_ℝ fun v ↦ by
    simpa [Function.comp_def] using hℝ v

/-- If both `T_ℚ` and `T_ℝ` extend `T_ℤ`, then `T_ℝ.charpoly = T_ℚ.charpoly.map (algebraMap ℚ ℝ)`.
-/
theorem charpoly_real_eq_map_rat {d : ℕ} (T_ℤ : Module.End ℤ (Fin d → ℤ))
    (T_ℚ : Module.End ℚ (Fin d → ℚ)) (T_ℝ : Module.End ℝ (Fin d → ℝ))
    (hℚ : ∀ v : Fin d → ℤ, T_ℚ (fun i ↦ (v i : ℚ)) = fun i ↦ (T_ℤ v i : ℚ))
    (hℝ : ∀ v : Fin d → ℤ, T_ℝ (fun i ↦ (v i : ℝ)) = fun i ↦ (T_ℤ v i : ℝ)) :
    T_ℝ.charpoly = T_ℚ.charpoly.map (algebraMap ℚ ℝ) := by
  rw [charpoly_real_eq_map_int T_ℤ T_ℝ hℝ, charpoly_rat_eq_map_int T_ℤ T_ℚ hℚ,
    Polynomial.map_map]
  congr 1

/-- If `T_ℝ` extends `T_ℤ`, then `T_ℝ.dilateExpansion = T_ℤ.intDilateExpansion`. -/
theorem dilateExpansion_eq_intDilateExpansion {d : ℕ} (T_ℤ : Module.End ℤ (Fin d → ℤ))
    (T_ℝ : Module.End ℝ (Fin d → ℝ))
    (hℝ : ∀ v : Fin d → ℤ, T_ℝ (fun i ↦ (v i : ℝ)) = fun i ↦ (T_ℤ v i : ℝ)) :
    T_ℝ.dilateExpansion = T_ℤ.intDilateExpansion := by
  rw [dilateExpansion_eq_dilateFactor, intDilateExpansion_def,
    Polynomial.intDilateFactor_eq_dilateFactor_map, charpoly_real_eq_map_int T_ℤ T_ℝ hℝ,
    Polynomial.map_map]
  congr 2

/-- If `T_ℚ` extends `T_ℤ`, then `T_ℚ.ratDilateExpansion = T_ℤ.intDilateExpansion`. -/
theorem ratDilateExpansion_eq_intDilateExpansion {d : ℕ} (T_ℤ : Module.End ℤ (Fin d → ℤ))
    (T_ℚ : Module.End ℚ (Fin d → ℚ))
    (hℚ : ∀ v : Fin d → ℤ, T_ℚ (fun i ↦ (v i : ℚ)) = fun i ↦ (T_ℤ v i : ℚ)) :
    T_ℚ.ratDilateExpansion = T_ℤ.intDilateExpansion := by
  rw [ratDilateExpansion_eq_dilateFactor, intDilateExpansion_def,
    Polynomial.intDilateFactor_eq_dilateFactor_map, charpoly_rat_eq_map_int T_ℤ T_ℚ hℚ,
    Polynomial.map_map]
  congr 2

/-- If `T_ℚ` and `T_ℝ` extend `T_ℤ`, then `T_ℝ.dilateExpansion = T_ℚ.ratDilateExpansion`. -/
theorem dilateExpansion_eq_ratDilateExpansion {d : ℕ} (T_ℤ : Module.End ℤ (Fin d → ℤ))
    (T_ℚ : Module.End ℚ (Fin d → ℚ)) (T_ℝ : Module.End ℝ (Fin d → ℝ))
    (hℚ : ∀ v : Fin d → ℤ, T_ℚ (fun i ↦ (v i : ℚ)) = fun i ↦ (T_ℤ v i : ℚ))
    (hℝ : ∀ v : Fin d → ℤ, T_ℝ (fun i ↦ (v i : ℝ)) = fun i ↦ (T_ℤ v i : ℝ)) :
    T_ℝ.dilateExpansion = T_ℚ.ratDilateExpansion := by
  rw [dilateExpansion_eq_intDilateExpansion T_ℤ T_ℝ hℝ,
    ratDilateExpansion_eq_intDilateExpansion T_ℤ T_ℚ hℚ]

/-- Whenever `1 ≤ d` and `T_ℝ` extends `T_ℤ`, `T_ℝ.circDilateExpansion ≠ ⊤`. -/
theorem circDilateExpansion_ne_top_of_extends {d : ℕ} (hd : 1 ≤ d)
    (T_ℤ : Module.End ℤ (Fin d → ℤ)) (T_ℝ : Module.End ℝ (Fin d → ℝ))
    (hℝ : ∀ v : Fin d → ℤ, T_ℝ (fun i ↦ (v i : ℝ)) = fun i ↦ (T_ℤ v i : ℝ)) :
    T_ℝ.circDilateExpansion ≠ ⊤ := by
  rw [circDilateExpansion_def, charpoly_real_eq_map_int T_ℤ T_ℝ hℝ, Polynomial.map_map]
  have hmap : (algebraMap ℝ ℂ).comp (algebraMap ℤ ℝ) = algebraMap ℤ ℂ := RingHom.ext_int _ _
  rw [hmap]
  have hdeg : 1 ≤ T_ℤ.charpoly.natDegree := by
    rw [charpoly_natDegree, Module.finrank_pi, Fintype.card_fin]; exact hd
  intro htop
  have hle := Polynomial.dilateFactorMin_le_of_int_dvd hdeg dvd_rfl
  rw [htop, top_le_iff] at hle
  exact WithTop.coe_ne_top hle

end ScalarBridges

/-! ### 3. Proposition 2.1 and Remark 1 (`circDilateExpansion` via Minimal Invariant Subspaces) -/

section MinimalInvariantSubspace

private lemma matrix_aeval_mulVec_of_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℂ} {v : n → ℂ} {z : ℂ} (hv : B *ᵥ v = z • v) (p : ℂ[X]) :
    (Polynomial.aeval B p) *ᵥ v = (p.eval z) • v := by
  have hpow : ∀ k : ℕ, (B ^ k) *ᵥ v = (z ^ k) • v := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv, smul_smul, ← pow_succ]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, Matrix.add_mulVec, hp, hq, Polynomial.eval_add, add_smul]
  | monomial k c =>
    rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, Matrix.smul_mulVec, hpow k, smul_smul]

private lemma map_aeval_matrix {n R S : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CommRing S] (φ : R →+* S) (B : Matrix n n R) (p : R[X]) :
    (Polynomial.aeval B p).map φ = Polynomial.aeval (B.map φ) (p.map φ) := by
  have hpow : ∀ k : ℕ, (B ^ k).map φ = (B.map φ) ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Matrix.map_mul, ih, pow_succ]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add (Polynomial.aeval B), Polynomial.map_add φ, map_add (Polynomial.aeval (B.map φ)),
      ← hp, ← hq]
    ext i j; simp
  | monomial k c =>
    rw [Polynomial.aeval_monomial, Polynomial.map_monomial, Polynomial.aeval_monomial,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      smul_mul_assoc, one_mul]
    ext i j
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
      map_mul, ← Matrix.map_apply (f := φ), hpow]

private lemma aeval_restrict_apply {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : Module.End K V) {W : Submodule K V} (hW : ∀ x ∈ W, T x ∈ W)
    (p : K[X]) (x : W) :
    ((Polynomial.aeval (T.restrict hW) p x : W) : V) = Polynomial.aeval T p (x : V) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, Submodule.coe_add, hp, hq]
  | monomial k c =>
    have hpow : ∀ n : ℕ, (((T.restrict hW) ^ n) x : V) = (T ^ n) (x : V) := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
        change T (((T.restrict hW) ^ n) x : V) = T ((T ^ n) (x : V))
        rw [ih]
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      LinearMap.smul_apply, Submodule.coe_smul, hpow]

private lemma exists_invariant_submodule_charpoly_eq {V : Type*} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] (T : Module.End ℚ V) {g : ℚ[X]} (hg_mon : g.Monic)
    (hg_irr : Irreducible g) (hg_dvd : g ∣ T.charpoly) :
    ∃ (W : Submodule ℚ V) (_ : W ≠ ⊥) (hW : ∀ x ∈ W, T x ∈ W),
      (T.restrict hW).charpoly = g := by
  classical
  let b := Module.Free.chooseBasis ℚ V
  let A := LinearMap.toMatrix b b T
  have hA_char : A.charpoly = T.charpoly := LinearMap.charpoly_toMatrix T b
  have hg_deg : 0 < g.natDegree := Nat.pos_of_ne_zero fun h0 ↦ hg_irr.not_isUnit
    (Polynomial.eq_one_of_monic_natDegree_zero hg_mon h0 ▸ isUnit_one)
  have hgC_deg : 0 < (g.map (algebraMap ℚ ℂ)).degree := by
    rw [Polynomial.degree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℚ ℂ)]
    exact Polynomial.natDegree_pos_iff_degree_pos.mp hg_deg
  obtain ⟨z, hz_g⟩ := Complex.exists_root hgC_deg
  have hz_A : ((A.map (algebraMap ℚ ℂ)).charpoly).IsRoot z := by
    obtain ⟨q, hq⟩ := hg_dvd
    rw [← hA_char] at hq
    rw [Matrix.charpoly_map, hq, Polynomial.map_mul, Polynomial.IsRoot, Polynomial.eval_mul,
      hz_g.eq_zero, zero_mul]
  have heig : Module.End.HasEigenvalue (A.map (algebraMap ℚ ℂ)).mulVecLin z := by
    rwa [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_mulVecLin]
  obtain ⟨v, hv_vec⟩ := heig.exists_hasEigenvector
  have hmul_v : (A.map (algebraMap ℚ ℂ)) *ᵥ v = z • v := by
    simpa [Matrix.mulVecLin_apply] using hv_vec.apply_eq_smul
  have haeval_v : ((Polynomial.aeval A g).map (algebraMap ℚ ℂ)) *ᵥ v = 0 := by
    rw [map_aeval_matrix, matrix_aeval_mulVec_of_mulVec hmul_v, hz_g.eq_zero, zero_smul]
  have hdetQ : (Polynomial.aeval A g).det = 0 := by
    apply FaithfulSMul.algebraMap_injective ℚ ℂ
    rw [map_zero, RingHom.map_det]
    exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_vec.2, haeval_v⟩
  obtain ⟨u, hu_ne, hu_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetQ
  let w : V := b.equivFun.symm u
  have hw_ne : w ≠ 0 := fun hw0 ↦ hu_ne <| by
    rw [← b.equivFun.apply_symm_apply u]; change b.equivFun w = 0; rw [hw0, map_zero]
  have hw_ann : Polynomial.aeval T g w = 0 := by
    apply b.equivFun.injective
    have h2 : LinearMap.toMatrix b b (Polynomial.aeval T g) = Polynomial.aeval A g :=
      (Polynomial.aeval_algHom_apply (algEquivMatrix b).toAlgHom T g).symm
    have h3 := LinearMap.toMatrix_mulVec_repr b b (Polynomial.aeval T g) w
    rw [h2, ← b.equivFun_apply, ← b.equivFun_apply,
      show b.equivFun w = u from b.equivFun.apply_symm_apply u] at h3
    rw [← h3, hu_zero, map_zero]
  let W : Submodule ℚ V := Submodule.span ℚ (Set.range fun n : ℕ ↦ (T ^ n) w)
  have hW_ne : W ≠ ⊥ := fun hbot ↦ hw_ne <| by
    have hw_mem : w ∈ W := Submodule.subset_span ⟨0, by simp⟩
    rwa [hbot, Submodule.mem_bot] at hw_mem
  have hW_inv : ∀ x ∈ W, T x ∈ W := fun x hx ↦ by
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨n, rfl⟩ := hy
      exact Submodule.subset_span ⟨n + 1, by simp only [pow_succ', mul_apply_eq_comp]⟩
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact W.add_mem hx hy
    | smul c x _ hx => rw [map_smul]; exact W.smul_mem c hx
  have hcommT : ∀ x, Polynomial.aeval T g (T x) = T (Polynomial.aeval T g x) := fun x ↦ by
    have hX : T = Polynomial.aeval T (Polynomial.X : ℚ[X]) := by simp
    have h1 : Polynomial.aeval T g * T = T * Polynomial.aeval T g := by
      conv_lhs => rhs; rw [hX]
      conv_rhs => lhs; rw [hX]
      rw [← map_mul, ← map_mul, mul_comm g Polynomial.X]
    rw [← mul_apply_eq_comp (Polynomial.aeval T g) T x, h1, mul_apply_eq_comp]
  have hpow_ann : ∀ n : ℕ, Polynomial.aeval T g ((T ^ n) w) = 0 := fun n ↦ by
    induction n with
    | zero => simpa using hw_ann
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, hcommT, ih, map_zero]
  have hT_res_ann : Polynomial.aeval (T.restrict hW_inv) g = 0 := by
    ext ⟨x, hx⟩
    rw [LinearMap.zero_apply, Submodule.coe_zero, aeval_restrict_apply]
    induction hx using Submodule.span_induction with
    | mem y hy => obtain ⟨n, rfl⟩ := hy; exact hpow_ann n
    | zero => simp
    | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
    | smul c a _ ha => rw [map_smul, ha, smul_zero]
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hW_ne
  have hmin_not_unit : ¬ IsUnit (minpoly ℚ (T.restrict hW_inv)) := fun hunit ↦ by
    have hmin1 := Polynomial.eq_one_of_monic_natDegree_zero (minpoly.monic (LinearMap.isIntegral _))
      (Polynomial.natDegree_eq_zero_of_isUnit hunit)
    have hae := minpoly.aeval ℚ (T.restrict hW_inv)
    rw [hmin1, map_one] at hae
    exact one_ne_zero hae
  have hmin_eq : minpoly ℚ (T.restrict hW_inv) = g := by
    obtain ⟨q, hq⟩ := minpoly.dvd ℚ (T.restrict hW_inv) hT_res_ann
    have hq_unit : IsUnit q := (hg_irr.isUnit_or_isUnit hq).resolve_left hmin_not_unit
    have hqC :=
      Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.natDegree_eq_zero_of_isUnit hq_unit)
    have hq_lc : q.coeff 0 = 1 := by
      have h1 := congr_arg Polynomial.leadingCoeff hq
      rw [hg_mon.leadingCoeff, Polynomial.leadingCoeff_mul,
        (minpoly.monic (LinearMap.isIntegral _)).leadingCoeff, one_mul, hqC,
        Polynomial.leadingCoeff_C] at h1
      exact h1.symm
    rw [hq, hqC, hq_lc, map_one, mul_one]
  have hW_le : W ≤ Submodule.span ℚ (Set.range fun j : Fin g.natDegree ↦ (T ^ (j : ℕ)) w) := by
    rw [Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    have hdiv : Polynomial.X ^ n = Polynomial.X ^ n %ₘ g + (Polynomial.X ^ n /ₘ g) * g := by
      rw [mul_comm _ g, Polynomial.modByMonic_add_div]
    have hev : (T ^ n) w = Polynomial.aeval T (Polynomial.X ^ n %ₘ g) w := by
      have h1 : (T ^ n) w = Polynomial.aeval T (Polynomial.X ^ n : ℚ[X]) w := by simp
      rw [h1]; conv_lhs => rw [hdiv]
      rw [map_add, map_mul, LinearMap.add_apply, mul_apply_eq_comp, hw_ann, map_zero, add_zero]
    dsimp only
    rw [hev, (Polynomial.X ^ n %ₘ g).as_sum_support_C_mul_X_pow, map_sum, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun i hi ↦ ?_
    have hilt : i < g.natDegree := WithBot.coe_lt_coe.mp <|
      (Polynomial.le_degree_of_ne_zero (Polynomial.mem_support_iff.mp hi)).trans_lt
        ((Polynomial.degree_modByMonic_lt (Polynomial.X ^ n) hg_mon).trans_eq
          (Polynomial.degree_eq_natDegree hg_mon.ne_zero))
    rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, LinearMap.smul_apply]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hilt⟩, rfl⟩)
  refine ⟨W, hW_ne, hW_inv, Polynomial.eq_of_monic_of_dvd_of_natDegree_le hg_mon
    (T.restrict hW_inv).charpoly_monic (hmin_eq ▸ (T.restrict hW_inv).minpoly_dvd_charpoly) ?_⟩
  rw [charpoly_natDegree]
  exact (Submodule.finrank_mono hW_le).trans <| (finrank_span_le_card _).trans <| by
    rw [Set.toFinset_range]; exact Finset.card_image_le.trans_eq (Fintype.card_fin g.natDegree)

private lemma minimal_invariant_of_irreducible_charpoly {V : Type*} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] (T : Module.End ℚ V) (W : Submodule ℚ V) (hW_inv : ∀ x ∈ W, T x ∈ W)
    (hirr : Irreducible (T.restrict hW_inv).charpoly) :
    ∀ U ≤ W, U ≠ ⊥ → (∀ x ∈ U, T x ∈ U) → U = W := by
  intro U hUW hU_ne hU_inv
  let U' : Submodule ℚ W := U.comap W.subtype
  have hU'_inv : ∀ x ∈ U', T.restrict hW_inv x ∈ U' := fun ⟨x, _⟩ hxU ↦ hU_inv x hxU
  have hfac := charpoly_eq_charpoly_restrict_mul_charpoly_mapQ U' (T.restrict hW_inv) hU'_inv
  have hU'_ne : U' ≠ ⊥ := fun hbot ↦ hU_ne <| eq_bot_iff.mpr fun x hxU ↦ by
    have hxU' : (⟨x, hUW hxU⟩ : W) ∈ U' := hxU
    rw [hbot, Submodule.mem_bot] at hxU'
    rw [Submodule.mem_bot]
    exact congr_arg Subtype.val hxU'
  have : Nontrivial U' := Submodule.nontrivial_iff_ne_bot.mpr hU'_ne
  have hnot_unit : ¬ IsUnit ((T.restrict hW_inv).restrict hU'_inv).charpoly := fun hu ↦ by
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [charpoly_natDegree] at h0
    exact (Module.finrank_pos (R := ℚ) (M := U')).ne' h0
  have hQ_deg0 := Polynomial.natDegree_eq_zero_of_isUnit
    ((hirr.isUnit_or_isUnit hfac).resolve_left hnot_unit)
  rw [charpoly_natDegree] at hQ_deg0
  have : Subsingleton (W ⧸ U') := Module.finrank_zero_iff.mp hQ_deg0
  have hU'_top : U' = ⊤ := Submodule.Quotient.subsingleton_iff.mp inferInstance
  exact le_antisymm hUW fun x hxW ↦ by
    have hxU' : (⟨x, hxW⟩ : W) ∈ U' := hU'_top ▸ Submodule.mem_top
    exact hxU'

private lemma ratDilateExpansion_invariant_iInf_bddBelow {V : Type*} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] (T : Module.End ℚ V) :
    BddBelow (Set.range fun W : Submodule ℚ V ↦
      ⨅ (_ : W ≠ ⊥) (hW : ∀ x ∈ W, T x ∈ W), ((T.restrict hW).ratDilateExpansion : WithTop ℝ)) := by
  refine ⟨(1 : WithTop ℝ), ?_⟩
  rintro _ ⟨W, rfl⟩
  dsimp only
  by_cases hW_ne : W ≠ ⊥
  · have : Nonempty (W ≠ ⊥) := ⟨hW_ne⟩
    by_cases hW_inv : ∀ x ∈ W, T x ∈ W
    · have : Nonempty (∀ x ∈ W, T x ∈ W) := ⟨hW_inv⟩
      exact le_ciInf fun _ ↦ le_ciInf fun hW ↦
        WithTop.coe_le_coe.mpr (one_le_ratDilateExpansion _)
    · have : IsEmpty (∀ x ∈ W, T x ∈ W) := ⟨hW_inv⟩
      refine le_ciInf fun _ ↦ ?_
      rw [WithTop.iInf_empty]
      exact le_top
  · have : IsEmpty (W ≠ ⊥) := ⟨hW_ne⟩
    rw [WithTop.iInf_empty]
    exact le_top

/-- General `V`-endomorphism form of Proposition 2.1: if `V` is a nontrivial finite-dimensional
`ℚ`-vector space and `T_ℚ.charpoly` has integer coefficients, then
`dilateFactorMin (T_ℚ.charpoly.map (algebraMap ℚ ℂ))` equals the infimum of
`(T_ℚ.restrict hW).ratDilateExpansion` over all nontrivial `T_ℚ`-invariant subspaces `W ≤ V`, and
this infimum is attained by an invariant subspace having no proper nontrivial invariant subspaces.
-/
theorem exists_minimal_invariant_submodule_eq_dilateFactorMin {V : Type*} [AddCommGroup V]
    [Module ℚ V] [FiniteDimensional ℚ V] [Nontrivial V] (T_ℚ : Module.End ℚ V)
    (hchar : T_ℚ.charpoly ∈ Set.range (Polynomial.map (algebraMap ℤ ℚ))) :
    ∃ (W : Submodule ℚ V) (_ : W ≠ ⊥) (hW_inv : ∀ x ∈ W, T_ℚ x ∈ W),
      Polynomial.dilateFactorMin (T_ℚ.charpoly.map (algebraMap ℚ ℂ)) =
        ((T_ℚ.restrict hW_inv).ratDilateExpansion : WithTop ℝ) ∧
      ∀ U ≤ W, U ≠ ⊥ → (∀ x ∈ U, T_ℚ x ∈ U) → U = W := by
  obtain ⟨P, hP⟩ := hchar
  have hP_mon : P.Monic :=
    Polynomial.monic_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ) (hP ▸ T_ℚ.charpoly_monic)
  have hP_deg : 1 ≤ P.natDegree := by
    have hdegQ : (P.map (algebraMap ℤ ℚ)).natDegree = Module.finrank ℚ V := by
      rw [hP, charpoly_natDegree]
    rw [Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ)] at hdegQ
    exact hdegQ ▸ Module.finrank_pos
  have hne_top : Polynomial.dilateFactorMin (T_ℚ.charpoly.map (algebraMap ℚ ℂ)) ≠ ⊤ := by
    rw [← hP, Polynomial.map_map]
    have hmap : (algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ) = algebraMap ℤ ℂ := RingHom.ext_int _ _
    rw [hmap]
    intro htop
    have hle := Polynomial.dilateFactorMin_le_of_int_dvd hP_deg dvd_rfl
    rw [htop, top_le_iff] at hle
    exact WithTop.coe_ne_top hle
  obtain ⟨g, hg_irr, hg_deg, hg_dvdC, hg_eq⟩ :=
    Polynomial.exists_irreducible_int_eq_dilateFactorMin hne_top
  have hg_prim : g.IsPrimitive := hg_irr.isPrimitive (by omega)
  let gQ : ℚ[X] := g.map (Int.castRingHom ℚ)
  have hgQ_irr : Irreducible gQ :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hg_prim).mp hg_irr
  have hgQ_dvd : gQ ∣ T_ℚ.charpoly := Polynomial.rat_dvd_of_irreducible_complex_dvd hgQ_irr
    (by simpa [gQ, Polynomial.map_map, Polynomial.coe_intCast_rat_comp_complex] using hg_dvdC)
  let g_mon : ℚ[X] := gQ * Polynomial.C gQ.leadingCoeff⁻¹
  have hg_mon_monic : g_mon.Monic := Polynomial.monic_mul_leadingCoeff_inv hgQ_irr.ne_zero
  have hg_mon_assoc : Associated gQ g_mon := associated_mul_unit_right gQ _ <|
    Polynomial.isUnit_C.mpr
      (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hgQ_irr.ne_zero)).isUnit
  have hg_mon_irr : Irreducible g_mon := hg_mon_assoc.irreducible_iff.mp hgQ_irr
  have hg_mon_dvd : g_mon ∣ T_ℚ.charpoly := hg_mon_assoc.symm.dvd.trans hgQ_dvd
  obtain ⟨W, hW_ne, hW_inv, hW_char⟩ :=
    exists_invariant_submodule_charpoly_eq T_ℚ hg_mon_monic hg_mon_irr hg_mon_dvd
  obtain ⟨g', hg'⟩ : ∃ g' : ℤ[X], g'.map (algebraMap ℤ ℚ) = g_mon := by
    obtain ⟨g', hg'⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ hP_mon (hP ▸ hg_mon_dvd)
    rw [hg_mon_monic.leadingCoeff, Polynomial.C_1, mul_one] at hg'
    exact ⟨g', hg'⟩
  have hg'_mon : g'.Monic :=
    Polynomial.monic_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ) (hg' ▸ hg_mon_monic)
  have hg'_irr : Irreducible g' :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hg'_mon.isPrimitive).mpr
      (hg' ▸ hg_mon_irr)
  have hassoc_int : Associated g' g := hg'_irr.associated_of_dvd hg_irr <|
    (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast g' g hg'_mon.isPrimitive).mpr <| by
      change g'.map (algebraMap ℤ ℚ) ∣ gQ; rw [hg']; exact hg_mon_assoc.symm.dvd
  have hval_eq : g.intDilateFactor = (T_ℚ.restrict hW_inv).ratDilateExpansion := by
    rw [← Polynomial.intDilateFactor_eq_of_associated hassoc_int,
      Polynomial.intDilateFactor_eq_dilateFactor_map, ratDilateExpansion_eq_dilateFactor,
      hW_char, ← hg', Polynomial.map_map]
    congr 2
  refine ⟨W, hW_ne, hW_inv, ?_,
    minimal_invariant_of_irreducible_charpoly T_ℚ W hW_inv (hW_char ▸ hg_mon_irr)⟩
  rw [← hg_eq, hval_eq]

/-- General `V`-endomorphism form of Proposition 2.1: infimum over nontrivial `T_ℚ`-invariant
subspaces equals `Polynomial.dilateFactorMin (T_ℚ.charpoly.map (algebraMap ℚ ℂ))`. -/
theorem dilateFactorMin_charpoly_eq_iInf_ratDilateExpansion {V : Type*} [AddCommGroup V]
    [Module ℚ V] [FiniteDimensional ℚ V] [Nontrivial V] (T_ℚ : Module.End ℚ V)
    (hchar : T_ℚ.charpoly ∈ Set.range (Polynomial.map (algebraMap ℤ ℚ))) :
    Polynomial.dilateFactorMin (T_ℚ.charpoly.map (algebraMap ℚ ℂ)) =
      ⨅ (W : Submodule ℚ V) (_ : W ≠ ⊥) (hW : ∀ x ∈ W, T_ℚ x ∈ W),
        ((T_ℚ.restrict hW).ratDilateExpansion : WithTop ℝ) := by
  obtain ⟨P, hP⟩ := hchar
  have hP_mon : P.Monic :=
    Polynomial.monic_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ) (hP ▸ T_ℚ.charpoly_monic)
  obtain ⟨W₀, hW₀_ne, hW₀_inv, hW₀_eq, _⟩ :=
    exists_minimal_invariant_submodule_eq_dilateFactorMin T_ℚ ⟨P, hP⟩
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun W ↦ ?_
    by_cases hW_ne : W ≠ ⊥
    · have : Nonempty (W ≠ ⊥) := ⟨hW_ne⟩
      refine le_ciInf fun _ ↦ ?_
      by_cases hW_inv : ∀ x ∈ W, T_ℚ x ∈ W
      · have : Nonempty (∀ x ∈ W, T_ℚ x ∈ W) := ⟨hW_inv⟩
        refine le_ciInf fun hW ↦ ?_
        have hdvdP : (T_ℚ.restrict hW).charpoly ∣ P.map (algebraMap ℤ ℚ) := by
          rw [hP]
          exact ⟨(W.mapQ W T_ℚ hW).charpoly,
            charpoly_eq_charpoly_restrict_mul_charpoly_mapQ W T_ℚ hW⟩
        obtain ⟨g, hg⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ hP_mon hdvdP
        rw [(T_ℚ.restrict hW).charpoly_monic.leadingCoeff, Polynomial.C_1, mul_one] at hg
        have hg_deg : 1 ≤ g.natDegree := by
          rw [← Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ),
            hg, charpoly_natDegree]
          have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hW_ne
          exact Module.finrank_pos
        have hg_dvdC : g.map (algebraMap ℤ ℂ) ∣ T_ℚ.charpoly.map (algebraMap ℚ ℂ) := by
          have h1 : g.map (algebraMap ℤ ℂ) = (T_ℚ.restrict hW).charpoly.map (algebraMap ℚ ℂ) := by
            rw [← hg, Polynomial.map_map]; congr 1
          rw [h1]
          exact Polynomial.map_dvd _
            ⟨(W.mapQ W T_ℚ hW).charpoly, charpoly_eq_charpoly_restrict_mul_charpoly_mapQ W T_ℚ hW⟩
        have hval : (g.intDilateFactor : WithTop ℝ) =
            ((T_ℚ.restrict hW).ratDilateExpansion : WithTop ℝ) := by
          congr 1
          rw [Polynomial.intDilateFactor_eq_dilateFactor_map, ratDilateExpansion_eq_dilateFactor,
            ← hg, Polynomial.map_map]
          congr 2
        rw [← hval]
        exact Polynomial.dilateFactorMin_le_of_int_dvd hg_deg hg_dvdC
      · have : IsEmpty (∀ x ∈ W, T_ℚ x ∈ W) := ⟨hW_inv⟩
        rw [WithTop.iInf_empty]; exact le_top
    · have : IsEmpty (W ≠ ⊥) := ⟨hW_ne⟩
      rw [WithTop.iInf_empty]; exact le_top
  · rw [hW₀_eq]
    have : Nonempty (∀ x ∈ W₀, T_ℚ x ∈ W₀) := ⟨hW₀_inv⟩
    have hb2 : BddBelow (Set.range fun (_ : W₀ ≠ ⊥) ↦
        ⨅ (hW : ∀ x ∈ W₀, T_ℚ x ∈ W₀), ((T_ℚ.restrict hW).ratDilateExpansion : WithTop ℝ)) :=
      ⟨(1 : WithTop ℝ), by
        rintro _ ⟨_, rfl⟩
        exact le_ciInf fun hW ↦ WithTop.coe_le_coe.mpr (one_le_ratDilateExpansion _)⟩
    have hb3 : BddBelow (Set.range fun (hW : ∀ x ∈ W₀, T_ℚ x ∈ W₀) ↦
        ((T_ℚ.restrict hW).ratDilateExpansion : WithTop ℝ)) :=
      ⟨(1 : WithTop ℝ), by
        rintro _ ⟨_, rfl⟩; exact WithTop.coe_le_coe.mpr (one_le_ratDilateExpansion _)⟩
    exact (ciInf_le (ratDilateExpansion_invariant_iInf_bddBelow T_ℚ) W₀).trans
      ((ciInf_le hb2 hW₀_ne).trans (ciInf_le hb3 hW₀_inv))

/-- When `T_ℚ : Module.End ℚ V` has no proper nontrivial invariant subspaces,
`Polynomial.dilateFactorMin (T_ℚ.charpoly.map (algebraMap ℚ ℂ))` equals
`(T_ℚ.ratDilateExpansion : WithTop ℝ)`. -/
theorem dilateFactorMin_charpoly_eq_ratDilateExpansion_of_simple {V : Type*} [AddCommGroup V]
    [Module ℚ V] [FiniteDimensional ℚ V] [Nontrivial V] (T_ℚ : Module.End ℚ V)
    (hchar : T_ℚ.charpoly ∈ Set.range (Polynomial.map (algebraMap ℤ ℚ)))
    (hsimple : ∀ W : Submodule ℚ V, W ≠ ⊥ → (∀ x ∈ W, T_ℚ x ∈ W) → W = ⊤) :
    Polynomial.dilateFactorMin (T_ℚ.charpoly.map (algebraMap ℚ ℂ)) =
      (T_ℚ.ratDilateExpansion : WithTop ℝ) := by
  obtain ⟨W, hW_ne, hW_inv, hW_eq, _⟩ :=
    exists_minimal_invariant_submodule_eq_dilateFactorMin T_ℚ hchar
  have hW_top : W = ⊤ := hsimple W hW_ne hW_inv
  subst hW_top
  let e : (⊤ : Submodule ℚ V) ≃ₗ[ℚ] V := Submodule.topEquiv
  have hconj : e.conj (T_ℚ.restrict hW_inv) = T_ℚ := by ext x; rfl
  rw [hW_eq, ← ratDilateExpansion_conj e, hconj]

private lemma charpoly_map_complex_eq_of_extends {d : ℕ} (T_ℤ : Module.End ℤ (Fin d → ℤ))
    (T_ℚ : Module.End ℚ (Fin d → ℚ)) (T_ℝ : Module.End ℝ (Fin d → ℝ))
    (hℚ : ∀ v : Fin d → ℤ, T_ℚ (fun i ↦ (v i : ℚ)) = fun i ↦ (T_ℤ v i : ℚ))
    (hℝ : ∀ v : Fin d → ℤ, T_ℝ (fun i ↦ (v i : ℝ)) = fun i ↦ (T_ℤ v i : ℝ)) :
    T_ℝ.charpoly.map (algebraMap ℝ ℂ) = T_ℚ.charpoly.map (algebraMap ℚ ℂ) := by
  rw [charpoly_real_eq_map_int T_ℤ T_ℝ hℝ, charpoly_rat_eq_map_int T_ℤ T_ℚ hℚ,
    Polynomial.map_map, Polynomial.map_map]
  congr 1

/-- **Proposition 2.1**: For `1 ≤ d` and `T_ℚ`, `T_ℝ` extending `T_ℤ : Module.End ℤ (Fin d → ℤ)`,
`T_ℝ.circDilateExpansion` equals the infimum of `(T_ℚ.restrict hW).ratDilateExpansion` over all
nontrivial `T_ℚ`-invariant subspaces `W ≤ ℚ^d`. -/
theorem circDilateExpansion_eq_iInf_ratDilateExpansion {d : ℕ} (hd : 1 ≤ d)
    (T_ℤ : Module.End ℤ (Fin d → ℤ)) (T_ℚ : Module.End ℚ (Fin d → ℚ))
    (T_ℝ : Module.End ℝ (Fin d → ℝ))
    (hℚ : ∀ v : Fin d → ℤ, T_ℚ (fun i ↦ (v i : ℚ)) = fun i ↦ (T_ℤ v i : ℚ))
    (hℝ : ∀ v : Fin d → ℤ, T_ℝ (fun i ↦ (v i : ℝ)) = fun i ↦ (T_ℤ v i : ℝ)) :
    T_ℝ.circDilateExpansion =
      ⨅ (W : Submodule ℚ (Fin d → ℚ)) (_ : W ≠ ⊥) (hW : ∀ x ∈ W, T_ℚ x ∈ W),
        ((T_ℚ.restrict hW).ratDilateExpansion : WithTop ℝ) := by
  have : NeZero d := ⟨by omega⟩
  rw [circDilateExpansion_def, charpoly_map_complex_eq_of_extends T_ℤ T_ℚ T_ℝ hℚ hℝ]
  exact dilateFactorMin_charpoly_eq_iInf_ratDilateExpansion T_ℚ
    ⟨T_ℤ.charpoly, (charpoly_rat_eq_map_int T_ℤ T_ℚ hℚ).symm⟩

/-- **Remark 1** (minimal invariant subspace): For `1 ≤ d` and `T_ℚ`, `T_ℝ` extending `T_ℤ`, there
exists a nontrivial `T_ℚ`-invariant subspace `W ≤ ℚ^d` attaining `T_ℝ.circDilateExpansion` that
contains no proper nontrivial `T_ℚ`-invariant subspaces. -/
theorem exists_minimal_invariant_submodule_circDilateExpansion {d : ℕ} (hd : 1 ≤ d)
    (T_ℤ : Module.End ℤ (Fin d → ℤ)) (T_ℚ : Module.End ℚ (Fin d → ℚ))
    (T_ℝ : Module.End ℝ (Fin d → ℝ))
    (hℚ : ∀ v : Fin d → ℤ, T_ℚ (fun i ↦ (v i : ℚ)) = fun i ↦ (T_ℤ v i : ℚ))
    (hℝ : ∀ v : Fin d → ℤ, T_ℝ (fun i ↦ (v i : ℝ)) = fun i ↦ (T_ℤ v i : ℝ)) :
    ∃ (W : Submodule ℚ (Fin d → ℚ)) (_ : W ≠ ⊥) (hW_inv : ∀ x ∈ W, T_ℚ x ∈ W),
      T_ℝ.circDilateExpansion = ((T_ℚ.restrict hW_inv).ratDilateExpansion : WithTop ℝ) ∧
      ∀ U ≤ W, U ≠ ⊥ → (∀ x ∈ U, T_ℚ x ∈ U) → U = W := by
  have : NeZero d := ⟨by omega⟩
  rw [circDilateExpansion_def, charpoly_map_complex_eq_of_extends T_ℤ T_ℚ T_ℝ hℚ hℝ]
  exact exists_minimal_invariant_submodule_eq_dilateFactorMin T_ℚ
    ⟨T_ℤ.charpoly, (charpoly_rat_eq_map_int T_ℤ T_ℚ hℚ).symm⟩

/-- If `T_ℚ` has no proper nontrivial invariant subspaces, then
`T_ℝ.circDilateExpansion = (T_ℝ.dilateExpansion : WithTop ℝ)`. -/
theorem circDilateExpansion_eq_dilateExpansion_of_simple {d : ℕ} (hd : 1 ≤ d)
    (T_ℤ : Module.End ℤ (Fin d → ℤ)) (T_ℚ : Module.End ℚ (Fin d → ℚ))
    (T_ℝ : Module.End ℝ (Fin d → ℝ))
    (hℚ : ∀ v : Fin d → ℤ, T_ℚ (fun i ↦ (v i : ℚ)) = fun i ↦ (T_ℤ v i : ℚ))
    (hℝ : ∀ v : Fin d → ℤ, T_ℝ (fun i ↦ (v i : ℝ)) = fun i ↦ (T_ℤ v i : ℝ))
    (hsimple : ∀ W : Submodule ℚ (Fin d → ℚ), W ≠ ⊥ → (∀ x ∈ W, T_ℚ x ∈ W) → W = ⊤) :
    T_ℝ.circDilateExpansion = (T_ℝ.dilateExpansion : WithTop ℝ) := by
  have : NeZero d := ⟨by omega⟩
  rw [circDilateExpansion_def, charpoly_map_complex_eq_of_extends T_ℤ T_ℚ T_ℝ hℚ hℝ,
    dilateFactorMin_charpoly_eq_ratDilateExpansion_of_simple T_ℚ
      ⟨T_ℤ.charpoly, (charpoly_rat_eq_map_int T_ℤ T_ℚ hℚ).symm⟩ hsimple,
    dilateExpansion_eq_ratDilateExpansion T_ℤ T_ℚ T_ℝ hℚ hℝ]

/-- For `1 ≤ d` and `T_ℝ` extending `T_ℤ`, `T_ℝ.circDilateExpansion ≤ T_ℝ.dilateExpansion`. -/
theorem circDilateExpansion_le_dilateExpansion_of_extends {d : ℕ} (hd : 1 ≤ d)
    (T_ℤ : Module.End ℤ (Fin d → ℤ)) (T_ℝ : Module.End ℝ (Fin d → ℝ))
    (hℝ : ∀ v : Fin d → ℤ, T_ℝ (fun i ↦ (v i : ℝ)) = fun i ↦ (T_ℤ v i : ℝ)) :
    T_ℝ.circDilateExpansion ≤ (T_ℝ.dilateExpansion : WithTop ℝ) := by
  have hdeg : 1 ≤ T_ℤ.charpoly.natDegree := by
    rw [charpoly_natDegree, Module.finrank_pi, Fintype.card_fin]; exact hd
  have hmap : T_ℝ.charpoly.map (algebraMap ℝ ℂ) = T_ℤ.charpoly.map (algebraMap ℤ ℂ) := by
    rw [charpoly_real_eq_map_int T_ℤ T_ℝ hℝ, Polynomial.map_map]; congr 1
  rw [circDilateExpansion_def, hmap, dilateExpansion_eq_intDilateExpansion T_ℤ T_ℝ hℝ,
    intDilateExpansion_def]
  exact Polynomial.dilateFactorMin_le_of_int_dvd hdeg dvd_rfl

end MinimalInvariantSubspace

end LinearMap

namespace Matrix

/-! ### 4. Matrix Expansion Factors and Concrete Witnesses -/

section MatrixDefs

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The **ambient dilation expansion factor** `H(M)` of a real square matrix `M : Matrix n n ℝ`,
defined as `∏ z, (1 + ‖z‖)` over its complex eigenvalues. -/
noncomputable def dilateExpansion (M : Matrix n n ℝ) : ℝ :=
  ((M.charpoly.map (algebraMap ℝ ℂ)).roots.map (fun z ↦ 1 + ‖z‖)).prod

/-- Definitional expansion of `Matrix.dilateExpansion`. -/
theorem dilateExpansion_def (M : Matrix n n ℝ) :
    M.dilateExpansion =
      ((M.charpoly.map (algebraMap ℝ ℂ)).roots.map (fun z ↦ 1 + ‖z‖)).prod := by rfl

/-- The **minimal arithmetic-progression expansion factor** `H^\circ(M)` of a real square matrix
`M : Matrix n n ℝ`. -/
noncomputable def circDilateExpansion (M : Matrix n n ℝ) : WithTop ℝ :=
  Polynomial.dilateFactorMin (M.charpoly.map (algebraMap ℝ ℂ))

/-- Definitional expansion of `Matrix.circDilateExpansion`. -/
theorem circDilateExpansion_def (M : Matrix n n ℝ) :
    M.circDilateExpansion = Polynomial.dilateFactorMin (M.charpoly.map (algebraMap ℝ ℂ)) := by rfl

/-- `Matrix.dilateExpansion M` equals `(Matrix.toLin' M).dilateExpansion`. -/
theorem dilateExpansion_eq_toLin' (M : Matrix n n ℝ) :
    M.dilateExpansion = (Matrix.toLin' M).dilateExpansion := by
  change M.dilateExpansion = M.mulVecLin.dilateExpansion
  rw [dilateExpansion_def, LinearMap.dilateExpansion_def, Matrix.charpoly_mulVecLin]

/-- `Matrix.circDilateExpansion M` equals `(Matrix.toLin' M).circDilateExpansion`. -/
theorem circDilateExpansion_eq_toLin' (M : Matrix n n ℝ) :
    M.circDilateExpansion = (Matrix.toLin' M).circDilateExpansion := by
  change M.circDilateExpansion = M.mulVecLin.circDilateExpansion
  rw [circDilateExpansion_def, LinearMap.circDilateExpansion_def, Matrix.charpoly_mulVecLin]

/-- Every real square matrix satisfies `1 ≤ M.dilateExpansion`. -/
theorem one_le_dilateExpansion (M : Matrix n n ℝ) : 1 ≤ M.dilateExpansion := by
  rw [dilateExpansion_eq_toLin']; exact (Matrix.toLin' M).one_le_dilateExpansion

end MatrixDefs

section Witnesses

/-- Diagonal separation witness: `diag(0, 2)` has `H(T) = 3`. -/
theorem dilateExpansion_diag_zero_two :
    (diagonal ![0, (2 : ℝ)]).dilateExpansion = 3 := by
  rw [show (diagonal ![0, (2 : ℝ)]).dilateExpansion =
      (diagonal ![0, (2 : ℝ)]).mulVecLin.dilateExpansion from dilateExpansion_eq_toLin' _,
    LinearMap.dilateExpansion_eq_dilateFactor, Matrix.charpoly_mulVecLin, charpoly_diagonal,
    Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_zero, sub_zero,
    Polynomial.map_mul, Polynomial.map_X, Polynomial.map_sub, Polynomial.map_C,
    Polynomial.dilateFactor_mul, Polynomial.dilateFactor_X, one_mul,
    Polynomial.dilateFactor_X_sub_C]
  norm_num

/-- Diagonal separation witness: `diag(0, 2)` has `H^\circ(T) = 1`. -/
theorem circDilateExpansion_diag_zero_two :
    (diagonal ![0, (2 : ℝ)]).circDilateExpansion = (1 : WithTop ℝ) := by
  refine le_antisymm ?_ (Polynomial.one_le_dilateFactorMin _)
  rw [circDilateExpansion_def, charpoly_diagonal, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_zero, sub_zero,
    Polynomial.map_mul, Polynomial.map_X]
  refine (Polynomial.dilateFactorMin_le_of_mem Polynomial.irreducible_X (by simp)
    ⟨(Polynomial.X - Polynomial.C (2 : ℝ)).map (algebraMap ℝ ℂ), by simp⟩).trans_eq (by simp)

/-- Diagonal separation witness: `H^\circ(diag(0, 2)) = 1 < 3 = H(diag(0, 2))`. -/
theorem circDilateExpansion_lt_dilateExpansion_diag_zero_two :
    (diagonal ![0, (2 : ℝ)]).circDilateExpansion <
      ((diagonal ![0, (2 : ℝ)]).dilateExpansion : WithTop ℝ) := by
  rw [circDilateExpansion_diag_zero_two, dilateExpansion_diag_zero_two]
  exact WithTop.coe_lt_coe.mpr (by norm_num)

private lemma charpoly_companion_X_sq_sub_two :
    (!![(0 : ℝ), 2; 1, 0]).charpoly = Polynomial.X ^ 2 - Polynomial.C 2 := by
  rw [charpoly_fin_two, show (!![(0 : ℝ), 2; 1, 0]).trace = 0 by simp [Matrix.trace],
    show (!![(0 : ℝ), 2; 1, 0]).det = -2 by rw [Matrix.det_fin_two]; norm_num,
    map_zero, zero_mul, sub_zero, map_neg, map_ofNat]
  ring

private lemma irreducible_int_X_sq_sub_two : Irreducible (Polynomial.X ^ 2 - 2 : ℤ[X]) := by
  let f : ℤ[X] := Polynomial.X ^ 2 - Polynomial.C 2
  have hf_eq : (Polynomial.X ^ 2 - 2 : ℤ[X]) = f := by simp [f]
  have hf_mon : f.Monic := Polynomial.monic_X_pow_sub_C 2 (by omega)
  have hfQ_irr : Irreducible (f.map (algebraMap ℤ ℚ)) := by
    refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
    · rw [Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ),
        Polynomial.natDegree_X_pow_sub_C]
      decide
    · intro q hroot
      rw [Polynomial.IsRoot, Polynomial.eval_map_algebraMap] at hroot
      have hqQ : q ^ 2 = 2 := by
        simp only [f, map_sub, map_pow, Polynomial.aeval_X, map_ofNat] at hroot
        linarith
      have hq2 : (q : ℝ) ^ 2 = (Real.sqrt 2) ^ 2 := by
        calc (q : ℝ) ^ 2 = ((q ^ 2 : ℚ) : ℝ) := by push_cast; rfl
          _ = (2 : ℝ) := by rw [hqQ]; norm_num
          _ = (Real.sqrt 2) ^ 2 := (Real.sq_sqrt (by norm_num)).symm
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hq2 with hpos | hneg
      · exact irrational_sqrt_two.ne_rat q hpos.symm
      · exact irrational_sqrt_two.ne_rat (-q) (by push_cast; linarith)
  rw [hf_eq]
  exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hf_mon.isPrimitive).mpr
    hfQ_irr

private lemma dilateFactor_X_sq_sub_two_complex :
    ((Polynomial.X ^ 2 - 2 : ℤ[X]).map (algebraMap ℤ ℂ)).dilateFactor =
      (1 + Real.sqrt 2) ^ 2 := by
  have hfac : ((Polynomial.X ^ 2 - 2 : ℤ[X]).map (algebraMap ℤ ℂ)) =
      (Polynomial.X - Polynomial.C (Real.sqrt 2 : ℂ)) *
        (Polynomial.X + Polynomial.C (Real.sqrt 2 : ℂ)) := by
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat]
    have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [← Polynomial.C_ofNat (R := ℂ) 2, ← hsq, map_pow]
    ring
  rw [hfac, Polynomial.dilateFactor_mul, Polynomial.dilateFactor_X_sub_C,
    Polynomial.dilateFactor_X_add_C, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg 2), sq]

/-- Companion matrix witness for `X^2 - 2`: `H(!![0, 2; 1, 0]) = (1 + Real.sqrt 2)^2`. -/
theorem dilateExpansion_companion_X_sq_sub_two :
    (!![(0 : ℝ), 2; 1, 0]).dilateExpansion = (1 + Real.sqrt 2) ^ 2 := by
  rw [show (!![(0 : ℝ), 2; 1, 0]).dilateExpansion =
      (!![(0 : ℝ), 2; 1, 0]).mulVecLin.dilateExpansion from dilateExpansion_eq_toLin' _,
    LinearMap.dilateExpansion_eq_dilateFactor, Matrix.charpoly_mulVecLin,
    charpoly_companion_X_sq_sub_two]
  have heq : ((Polynomial.X ^ 2 - Polynomial.C (2 : ℝ)).map (algebraMap ℝ ℂ)) =
      (Polynomial.X ^ 2 - 2 : ℤ[X]).map (algebraMap ℤ ℂ) := by
    simp [Polynomial.C_ofNat]
  rw [heq, dilateFactor_X_sq_sub_two_complex]

/-- Companion matrix witness for `X^2 - 2`: `H^\circ(!![0, 2; 1, 0]) = (1 + Real.sqrt 2)^2`. -/
theorem circDilateExpansion_companion_X_sq_sub_two :
    (!![(0 : ℝ), 2; 1, 0]).circDilateExpansion = (((1 + Real.sqrt 2) ^ 2 : ℝ) : WithTop ℝ) := by
  rw [circDilateExpansion_def, charpoly_companion_X_sq_sub_two]
  have heq : ((Polynomial.X ^ 2 - Polynomial.C (2 : ℝ)).map (algebraMap ℝ ℂ)) =
      (Polynomial.X ^ 2 - 2 : ℤ[X]).map (algebraMap ℤ ℂ) := by
    simp [Polynomial.C_ofNat]
  rw [heq, Polynomial.dilateFactorMin_eq_intDilateFactor_of_irreducible
      irreducible_int_X_sq_sub_two
      (by rw [← Polynomial.C_ofNat (R := ℤ) 2, Polynomial.natDegree_X_pow_sub_C]; omega),
    Polynomial.intDilateFactor_eq_dilateFactor_map, dilateFactor_X_sq_sub_two_complex]

/-- Companion matrix witness for `X^2 - 2`: `H^\circ(T) = H(T)`. -/
theorem circDilateExpansion_eq_dilateExpansion_companion_X_sq_sub_two :
    (!![(0 : ℝ), 2; 1, 0]).circDilateExpansion =
      ((!![(0 : ℝ), 2; 1, 0]).dilateExpansion : WithTop ℝ) := by
  rw [circDilateExpansion_companion_X_sq_sub_two, dilateExpansion_companion_X_sq_sub_two]

end Witnesses

end Matrix

namespace LinearMap

section EndomorphismWitnesses

private lemma toLin'_map_extends {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {d : ℕ} (M : Matrix (Fin d) (Fin d) R) (v : Fin d → R) :
    Matrix.toLin' (M.map φ) (φ ∘ v) = φ ∘ Matrix.toLin' M v := by
  ext i
  simp [Matrix.mulVec, dotProduct, map_sum, map_mul]

/-- Existence of an integer lattice endomorphism on `ℤ^2` strictly separating `H^\circ(T) < H(T)`
with `H^\circ(T) = 1` and `H(T) = 3`. -/
theorem exists_extends_circDilateExpansion_lt_dilateExpansion :
    ∃ (T_ℤ : Module.End ℤ (Fin 2 → ℤ)) (T_ℚ : Module.End ℚ (Fin 2 → ℚ))
      (T_ℝ : Module.End ℝ (Fin 2 → ℝ)),
      (∀ v : Fin 2 → ℤ, T_ℚ (fun i ↦ (v i : ℚ)) = fun i ↦ (T_ℤ v i : ℚ)) ∧
      (∀ v : Fin 2 → ℤ, T_ℝ (fun i ↦ (v i : ℝ)) = fun i ↦ (T_ℤ v i : ℝ)) ∧
      T_ℝ.circDilateExpansion = (1 : WithTop ℝ) ∧
      T_ℝ.dilateExpansion = 3 ∧
      T_ℝ.circDilateExpansion < (T_ℝ.dilateExpansion : WithTop ℝ) := by
  let M_ℤ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.diagonal ![0, 2]
  have hM_ℝ : M_ℤ.map (algebraMap ℤ ℝ) = Matrix.diagonal ![0, (2 : ℝ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M_ℤ]
  refine ⟨Matrix.toLin' M_ℤ, Matrix.toLin' (M_ℤ.map (algebraMap ℤ ℚ)),
    Matrix.toLin' (M_ℤ.map (algebraMap ℤ ℝ)),
    fun v ↦ by simpa [Function.comp_def] using toLin'_map_extends (algebraMap ℤ ℚ) M_ℤ v,
    fun v ↦ by simpa [Function.comp_def] using toLin'_map_extends (algebraMap ℤ ℝ) M_ℤ v,
    ?_, ?_, ?_⟩
  · rw [← Matrix.circDilateExpansion_eq_toLin', hM_ℝ, Matrix.circDilateExpansion_diag_zero_two]
  · rw [← Matrix.dilateExpansion_eq_toLin', hM_ℝ, Matrix.dilateExpansion_diag_zero_two]
  · rw [← Matrix.circDilateExpansion_eq_toLin', ← Matrix.dilateExpansion_eq_toLin', hM_ℝ]
    exact Matrix.circDilateExpansion_lt_dilateExpansion_diag_zero_two

/-- Existence of an integer lattice endomorphism on `ℤ^2` achieving `H^\circ(T) = H(T) =
(1 + Real.sqrt 2)^2`. -/
theorem exists_extends_circDilateExpansion_eq_dilateExpansion :
    ∃ (T_ℤ : Module.End ℤ (Fin 2 → ℤ)) (T_ℚ : Module.End ℚ (Fin 2 → ℚ))
      (T_ℝ : Module.End ℝ (Fin 2 → ℝ)),
      (∀ v : Fin 2 → ℤ, T_ℚ (fun i ↦ (v i : ℚ)) = fun i ↦ (T_ℤ v i : ℚ)) ∧
      (∀ v : Fin 2 → ℤ, T_ℝ (fun i ↦ (v i : ℝ)) = fun i ↦ (T_ℤ v i : ℝ)) ∧
      T_ℝ.circDilateExpansion = (((1 + Real.sqrt 2) ^ 2 : ℝ) : WithTop ℝ) ∧
      T_ℝ.dilateExpansion = (1 + Real.sqrt 2) ^ 2 ∧
      T_ℝ.circDilateExpansion = (T_ℝ.dilateExpansion : WithTop ℝ) := by
  let M_ℤ : Matrix (Fin 2) (Fin 2) ℤ := !![0, 2; 1, 0]
  have hM_ℝ : M_ℤ.map (algebraMap ℤ ℝ) = !![(0 : ℝ), 2; 1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M_ℤ]
  refine ⟨Matrix.toLin' M_ℤ, Matrix.toLin' (M_ℤ.map (algebraMap ℤ ℚ)),
    Matrix.toLin' (M_ℤ.map (algebraMap ℤ ℝ)),
    fun v ↦ by simpa [Function.comp_def] using toLin'_map_extends (algebraMap ℤ ℚ) M_ℤ v,
    fun v ↦ by simpa [Function.comp_def] using toLin'_map_extends (algebraMap ℤ ℝ) M_ℤ v,
    ?_, ?_, ?_⟩
  · rw [← Matrix.circDilateExpansion_eq_toLin', hM_ℝ,
      Matrix.circDilateExpansion_companion_X_sq_sub_two]
  · rw [← Matrix.dilateExpansion_eq_toLin', hM_ℝ, Matrix.dilateExpansion_companion_X_sq_sub_two]
  · rw [← Matrix.circDilateExpansion_eq_toLin', ← Matrix.dilateExpansion_eq_toLin', hM_ℝ]
    exact Matrix.circDilateExpansion_eq_dilateExpansion_companion_X_sq_sub_two

end EndomorphismWitnesses

end LinearMap
