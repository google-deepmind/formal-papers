module

public import PaperLib.NumberTheory.Kloosterman.WeilBound.CarlitzChar

import Mathlib.FieldTheory.Finite.Extension
import TauCeti.RingTheory.Polynomial.Monic.Factorization
import TauCeti.RingTheory.PowerSeries.Trunc

/-!
# Trace-Lift Decomposition, Newton's Recurrence, and Carlitz's Extension Identity

This module establishes the irreducible-polynomial trace-lift decomposition of finite-extension
Kloosterman sums, Newton's convolution recurrence via formal Euler products and logarithmic
differentiation in $\mathbb{C}[[X]]$, and Carlitz's extension identity
$K_E(\psi \circ \mathrm{Tr}_{E/F}; a, b) = -(\alpha^n + \beta^n)$ over finite extensions $E/F$ of
degree $n \ge 1$.

## Main declarations

- `Polynomial.monicIrredNonzeroConstFinset`, `Polynomial.mem_monicIrredNonzeroConstFinset_iff`:
  finite set of monic irreducible polynomials over `F` with nonzero constant term and degree
  at most `N`.
- `AddChar.kloostermanSum_comp_trace_eq_sum`,
  `AddChar.kloostermanSum_comp_trace_eq_of_finrank_eq`: irreducible trace-lift decomposition and
  degree-only invariance.
- `Polynomial.newton_recurrence_carlitzDegreeSum`,
  `Polynomial.one_add_mul_X_add_mul_X_sq_eq_iff`,
  `AddChar.kloostermanSum_comp_trace_eq_neg_pow_add_pow`: Newton's recurrence, quadratic
  factorization equivalence, and Carlitz's extension identity.

## References

* Haode Yan, Kangquan Li, *A class of locally differentially $4$-uniform power functions with
  Niho exponents*, arXiv:2604.13967 (2026) (source licensed under CC0 1.0).
-/

public section

open Finset

namespace Polynomial

/-! ### Irreducible monic nonzero-constant polynomial finset -/

section IrredFinset

/-- Finite set of all monic irreducible polynomials over a finite field `F` with nonzero constant
coefficient and degree at most `N`. -/
noncomputable def monicIrredNonzeroConstFinset (F : Type*) [Field F] [Fintype F] (N : ℕ) :
    Finset F[X] := by
  classical
  exact (Finset.Iic N).biUnion fun d ↦ (monicNonzeroConstDegreeFinset F d).filter Irreducible

/-- Membership criterion for `Polynomial.monicIrredNonzeroConstFinset F N`: `P` belongs if and
only if it lies in `Polynomial.monicNonzeroConstSubmonoid F`, is irreducible, and has degree at
most `N`. -/
@[simp, grind =]
theorem mem_monicIrredNonzeroConstFinset_iff {F : Type*} [Field F] [Fintype F] {N : ℕ}
    {P : F[X]} :
    P ∈ monicIrredNonzeroConstFinset F N ↔
      P ∈ monicNonzeroConstSubmonoid F ∧ Irreducible P ∧ P.natDegree ≤ N := by
  classical
  rw [monicIrredNonzeroConstFinset]
  simp only [Finset.mem_biUnion, Finset.mem_Iic, Finset.mem_filter,
    mem_monicNonzeroConstDegreeFinset_iff]
  exact ⟨fun ⟨_, hdN, ⟨hmem, hdeg⟩, hirr⟩ ↦ ⟨hmem, hirr, hdeg ▸ hdN⟩,
    fun ⟨hmem, hirr, hdeg⟩ ↦ ⟨P.natDegree, hdeg, ⟨hmem, rfl⟩, hirr⟩⟩

end IrredFinset

end Polynomial

namespace AddChar

/-! ### Trace-lift decomposition over finite extensions -/

section TraceLift

open Polynomial

private lemma minpoly_coeff_zero_ne_zero {F E : Type*} [Field F] [Field E] [Algebra F E]
    {x : E} (hx : x ≠ 0) (hxint : IsIntegral F x) : (minpoly F x).coeff 0 ≠ 0 := by
  intro hc0
  have hPX : minpoly F x = Polynomial.X := Polynomial.eq_of_monic_of_associated
    (minpoly.monic hxint) Polynomial.monic_X (Polynomial.irreducible_X.associated_of_dvd
      (minpoly.irreducible hxint) (Polynomial.X_dvd_iff.mpr hc0)).symm
  have hev := minpoly.aeval F x; rw [hPX, Polynomial.aeval_X] at hev; exact hx hev

private lemma minpoly_inv_eq_C_mul_reverse {F E : Type*} [Field F] [Field E] [Algebra F E]
    {x : E} (hx : x ≠ 0) (hxint : IsIntegral F x) :
    minpoly F x⁻¹ = Polynomial.C ((minpoly F x).coeff 0)⁻¹ * (minpoly F x).reverse := by
  set P := minpoly F x
  have hP0 : P.coeff 0 ≠ 0 := minpoly_coeff_zero_ne_zero hx hxint
  have htrail : P.natTrailingDegree = 0 := Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hP0)
  have hrev_deg : P.reverse.natDegree = P.natDegree := by
    rw [Polynomial.reverse_natDegree, htrail, Nat.sub_zero]
  set Q := Polynomial.C (P.coeff 0)⁻¹ * P.reverse
  have hQmon : Q.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      Polynomial.reverse_leadingCoeff, Polynomial.trailingCoeff, htrail, inv_mul_cancel₀ hP0]
  have hQdeg : Q.natDegree = P.natDegree := by
    rw [Polynomial.natDegree_C_mul (inv_ne_zero hP0), hrev_deg]
  have hxinv_int : IsIntegral F x⁻¹ := hxint.inv
  have hinv_alg : Invertible x := invertibleOfNonzero hx
  have haev_rev : Polynomial.aeval x⁻¹ P.reverse = 0 := by
    rw [Polynomial.aeval_def, ← invOf_eq_inv (a := x)]
    exact (Polynomial.eval₂_reverse_eq_zero_iff (algebraMap F E) x P).mpr (minpoly.aeval F x)
  have hsub : IntermediateField.adjoin F {x⁻¹} = IntermediateField.adjoin F {x} := by
    apply le_antisymm <;> rw [IntermediateField.adjoin_le_iff] <;> intro y hy <;>
      rw [Set.mem_singleton_iff.mp hy]
    · exact inv_mem (IntermediateField.subset_adjoin F {x} (Set.mem_singleton x))
    · have hxinv_mem :=
        inv_mem (IntermediateField.subset_adjoin F {x⁻¹} (Set.mem_singleton x⁻¹))
      rwa [inv_inv] at hxinv_mem
  have hfin_eq : (minpoly F x⁻¹).natDegree = P.natDegree := by
    rw [← IntermediateField.adjoin.finrank hxinv_int,
      (IntermediateField.equivOfEq hsub).toLinearEquiv.finrank_eq,
      IntermediateField.adjoin.finrank hxint]
  exact Polynomial.eq_of_monic_of_associated (minpoly.monic hxinv_int) hQmon
    (Polynomial.associated_of_dvd_of_natDegree_le
      (minpoly.dvd F x⁻¹ (by simp [Q, haev_rev])) hQmon.ne_zero (by rw [hQdeg, hfin_eq]))

private lemma trace_eq_finrank_div_mul_char_coeffs {F E : Type*} [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] (a b : F) {x : E} (hx : x ≠ 0) :
    Algebra.trace F E (algebraMap F E a * x + algebraMap F E b * x⁻¹) =
      (Module.finrank F E / (minpoly F x).natDegree) •
        (-a * (minpoly F x).coeff ((minpoly F x).natDegree - 1) -
          b * (minpoly F x).coeff 1 * ((minpoly F x).coeff 0)⁻¹) := by
  classical
  set P := minpoly F x
  set k := Module.finrank F E / P.natDegree
  have hxint : IsIntegral F x := .of_finite F x
  have hxinv_int : IsIntegral F x⁻¹ := hxint.inv
  have hPpos : 0 < P.natDegree := minpoly.natDegree_pos hxint
  have hP0 : P.coeff 0 ≠ 0 := minpoly_coeff_zero_ne_zero hx hxint
  have hk : Module.finrank (IntermediateField.adjoin F {x}) E = k := by
    have hmul := Module.finrank_mul_finrank F (IntermediateField.adjoin F {x}) E
    rw [IntermediateField.adjoin.finrank hxint] at hmul
    dsimp only [k]; rw [← hmul, Nat.mul_div_cancel_left _ hPpos]
  have hmin_inv := minpoly_inv_eq_C_mul_reverse hx hxint
  have hQdeg : (Polynomial.C (P.coeff 0)⁻¹ * P.reverse).natDegree = P.natDegree := by
    rw [Polynomial.natDegree_C_mul (inv_ne_zero hP0), Polynomial.reverse_natDegree,
      Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hP0), Nat.sub_zero]
  have hinv_deg : (minpoly F x⁻¹).natDegree = P.natDegree := by rw [hmin_inv, hQdeg]
  have hk_inv : Module.finrank (IntermediateField.adjoin F {x⁻¹}) E = k := by
    have hmul := Module.finrank_mul_finrank F (IntermediateField.adjoin F {x⁻¹}) E
    rw [IntermediateField.adjoin.finrank hxinv_int, hinv_deg] at hmul
    dsimp only [k]; rw [← hmul, Nat.mul_div_cancel_left _ hPpos]
  have htr_x : Algebra.trace F E x = -(k : F) * P.coeff (P.natDegree - 1) := by
    rw [trace_eq_finrank_mul_minpoly_nextCoeff, hk, Polynomial.nextCoeff_of_natDegree_pos hPpos]
    ring
  have htr_inv : Algebra.trace F E x⁻¹ = -(k : F) * (P.coeff 1 * (P.coeff 0)⁻¹) := by
    rw [trace_eq_finrank_mul_minpoly_nextCoeff, hk_inv, hmin_inv,
      Polynomial.nextCoeff_of_natDegree_pos (hQdeg ▸ hPpos), hQdeg, Polynomial.coeff_C_mul,
      Polynomial.coeff_reverse, Polynomial.revAt_le (Nat.sub_le P.natDegree 1),
      Nat.sub_sub_self hPpos]
    ring
  rw [map_add, ← Algebra.smul_def a x, ← Algebra.smul_def b x⁻¹, LinearMap.map_smul,
    LinearMap.map_smul, smul_eq_mul, smul_eq_mul, htr_x, htr_inv, nsmul_eq_mul]
  ring

private lemma card_filter_minpoly_eq {F E : Type*} [Field F] [Finite F]
    [Field E] [Finite E] [Fintype Eˣ] [Algebra F E] [DecidableEq F[X]]
    {P : F[X]} (hPmem : P ∈ monicNonzeroConstSubmonoid F) (hPirr : Irreducible P)
    (hdvd : P.natDegree ∣ Module.finrank F E) :
    (Finset.univ.filter fun u : Eˣ ↦ minpoly F (u : E) = P).card = P.natDegree := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  let _ : Fintype E := Fintype.ofFinite E
  have hPmon : P.Monic := (mem_monicNonzeroConstSubmonoid_iff.mp hPmem).1
  have hP0 : P.coeff 0 ≠ 0 := (mem_monicNonzeroConstSubmonoid_iff.mp hPmem).2
  have hcard_E : Fintype.card E = Nat.card F ^ Module.finrank F E := by
    rw [← Nat.card_eq_fintype_card]; exact Module.natCard_eq_pow_finrank
  have hPdvd : P ∣ Polynomial.X ^ Fintype.card E - Polynomial.X := by
    rw [hcard_E]; exact hPirr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp hdvd
  set p := ringChar F
  have hp_prime : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  obtain ⟨d, _, hq_pow⟩ := FiniteField.card F p
  have hp_dvd : p ∣ Fintype.card E := by
    rw [hcard_E, Nat.card_eq_fintype_card, hq_pow, ← pow_mul]
    exact dvd_pow_self p (Nat.mul_ne_zero d.pos.ne' (Module.finrank_pos (R := F) (M := E)).ne')
  have hsep : (P.map (algebraMap F E)).Separable :=
    ((galois_poly_separable p (Fintype.card E) hp_dvd).of_dvd hPdvd).map
  have hsplits : (P.map (algebraMap F E)).Splits :=
    (IsSplittingField.splits E (Polynomial.X ^ Fintype.card E - Polynomial.X : F[X])).of_dvd
      (Polynomial.map_ne_zero (Polynomial.X_pow_sub_X_ne_zero Fintype.one_lt_card))
      (Polynomial.map_dvd _ hPdvd)
  have hcard_roots : (P.map (algebraMap F E)).roots.card = P.natDegree := by
    rw [← Polynomial.natDegree_map (algebraMap F E),
      ← Polynomial.splits_iff_card_roots.mp hsplits]
  rw [← hcard_roots, ← Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep)]
  refine Finset.card_bij (fun u _ ↦ (u : E)) (fun u hu ↦ ?_)
    (fun u₁ _ u₂ _ heq ↦ Units.val_inj.mp heq) (fun r hr ↦ ?_)
  · rw [Finset.mem_filter] at hu
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.map_monic_ne_zero hPmon),
      Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def, ← hu.2, minpoly.aeval]
  · rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.map_monic_ne_zero hPmon),
      Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def] at hr
    have hr0 : r ≠ 0 := by
      rintro rfl; exact hP0 ((map_eq_zero (algebraMap F E)).mp
        (by simpa [Polynomial.aeval_def, Polynomial.eval₂_at_zero] using hr))
    exact ⟨Units.mk0 r hr0, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (minpoly.eq_of_irreducible_of_monic hPirr hr hPmon).symm⟩, rfl⟩

/-- **Trace-lift irreducible decomposition**: for any finite extension $E / F$ of degree
$n = [E : F]$,
\[
  K_E(\psi \circ \mathrm{Tr}_{E/F}; a, b) = \sum_{\substack{P \in \mathcal{P}^\times(F) \\
  \deg P \mid n}} (\deg P) \cdot \Lambda(P)^{n / \deg P}.
\] -/
theorem kloostermanSum_comp_trace_eq_sum {F E S : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Fintype Eˣ] [Algebra F E] [CommSemiring S]
    (ψ : AddChar F S) (a b : F) :
    kloostermanSum (ψ.compAddMonoidHom (Algebra.trace F E).toAddMonoidHom)
        (algebraMap F E a) (algebraMap F E b) =
      ∑ P ∈ monicIrredNonzeroConstFinset F (Module.finrank F E),
        if P.natDegree ∣ Module.finrank F E then
          P.natDegree • carlitzKloostermanChar ψ a b P ^ (Module.finrank F E / P.natDegree)
        else 0 := by
  classical
  let n := Module.finrank F E
  have hu_mem (u : Eˣ) : minpoly F (u : E) ∈ monicIrredNonzeroConstFinset F n ∧
      (minpoly F (u : E)).natDegree ∣ n := by
    have hint : IsIntegral F (u : E) := .of_finite F _
    have hdvd : (minpoly F (u : E)).natDegree ∣ n := by
      rw [← IntermediateField.adjoin.finrank hint]
      exact ⟨Module.finrank (IntermediateField.adjoin F {(u : E)}) E,
        (Module.finrank_mul_finrank F (IntermediateField.adjoin F {(u : E)}) E).symm⟩
    exact ⟨mem_monicIrredNonzeroConstFinset_iff.mpr ⟨mem_monicNonzeroConstSubmonoid_iff.mpr
      ⟨minpoly.monic hint, minpoly_coeff_zero_ne_zero u.ne_zero hint⟩,
      minpoly.irreducible hint, Nat.le_of_dvd Module.finrank_pos hdvd⟩, hdvd⟩
  have hterm (u : Eˣ) :
      ψ (Algebra.trace F E (algebraMap F E a * (u : E) + algebraMap F E b * ↑u⁻¹)) =
        carlitzKloostermanChar ψ a b (minpoly F (u : E)) ^ (n / (minpoly F (u : E)).natDegree) := by
    rw [Units.val_inv_eq_inv_val, trace_eq_finrank_div_mul_char_coeffs a b u.ne_zero,
      AddChar.map_nsmul_eq_pow]
    congr 1
    exact (carlitzKloostermanChar_of_mem ψ a b (mem_monicIrredNonzeroConstFinset_iff.mp
      (hu_mem u).1).1 (minpoly.natDegree_pos (.of_finite F (u : E)))).symm
  rw [kloostermanSum_def]
  simp only [compAddMonoidHom_apply, LinearMap.toAddMonoidHom_coe, hterm]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (t := monicIrredNonzeroConstFinset F n) (g := fun u : Eˣ ↦ minpoly F (u : E))
    (fun u _ ↦ (hu_mem u).1) (fun u : Eˣ ↦
      carlitzKloostermanChar ψ a b (minpoly F (u : E)) ^ (n / (minpoly F (u : E)).natDegree))]
  refine Finset.sum_congr rfl fun P hP ↦ ?_
  have hP' := mem_monicIrredNonzeroConstFinset_iff.mp hP
  by_cases hdvd : P.natDegree ∣ n
  · rw [ite_eq_left hdvd, Finset.sum_congr rfl (fun u hu ↦ by rw [(Finset.mem_filter.mp hu).2]),
      Finset.sum_const, card_filter_minpoly_eq hP'.1 hP'.2.1 hdvd]
  · rw [ite_eq_right hdvd]
    exact Finset.sum_eq_zero fun u hu ↦ (hdvd ((Finset.mem_filter.mp hu).2 ▸ (hu_mem u).2)).elim

/-- Degree-only invariance of trace-lifted Kloosterman sums: any two finite extensions of `F` of
the same degree have the same trace-lifted Kloosterman sum. -/
theorem kloostermanSum_comp_trace_eq_of_finrank_eq {F E₁ E₂ S : Type*} [Field F] [Finite F]
    [Field E₁] [Finite E₁] [Fintype E₁ˣ] [Algebra F E₁]
    [Field E₂] [Finite E₂] [Fintype E₂ˣ] [Algebra F E₂]
    [CommSemiring S] (hfin : Module.finrank F E₁ = Module.finrank F E₂)
    (ψ : AddChar F S) (a b : F) :
    kloostermanSum (ψ.compAddMonoidHom (Algebra.trace F E₁).toAddMonoidHom)
        (algebraMap F E₁ a) (algebraMap F E₁ b) =
      kloostermanSum (ψ.compAddMonoidHom (Algebra.trace F E₂).toAddMonoidHom)
        (algebraMap F E₂ a) (algebraMap F E₂ b) := by
  let _ : Fintype F := Fintype.ofFinite F
  rw [kloostermanSum_comp_trace_eq_sum, kloostermanSum_comp_trace_eq_sum, hfin]

end TraceLift

end AddChar

/-! ### Formal Euler product, Newton's recurrence, and Carlitz's extension identity -/

section EulerProductAndCarlitz

open Polynomial PowerSeries

private lemma multiset_count_finset_sum {α ι : Type*} [DecidableEq α] (s : Finset ι)
    (f : ι → Multiset α) (a : α) :
    Multiset.count a (∑ i ∈ s, f i) = ∑ i ∈ s, Multiset.count a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Multiset.count_add, ih]

private lemma derivative_prod_inv_units {R ι : Type*} [CommRing R] (s : Finset ι)
    (u : ι → R⟦X⟧ˣ) :
    d⁄dX (∏ i ∈ s, (↑(u i)⁻¹ : R⟦X⟧)) =
      (∏ i ∈ s, (↑(u i)⁻¹ : R⟦X⟧)) *
        ∑ i ∈ s, -(↑(u i)⁻¹ : R⟦X⟧) * d⁄dX (u i : R⟦X⟧) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, (d⁄dX).leibniz, ih, smul_eq_mul,
      smul_eq_mul, PowerSeries.derivative_inv]
    ring

private lemma trunc_inv_one_sub_C_mul_X_pow {R : Type*} [CommRing R] (r : R) {d : ℕ}
    (hd : 1 ≤ d) (N : ℕ) (u : R⟦X⟧ˣ)
    (hu : (u : R⟦X⟧) = 1 - PowerSeries.C r * PowerSeries.X ^ d) :
    PowerSeries.trunc (N + 1) (↑u⁻¹ : R⟦X⟧) =
      PowerSeries.trunc (N + 1)
        (∑ j ∈ Finset.range (N + 1), PowerSeries.C (r ^ j) * PowerSeries.X ^ (j * d)) := by
  let g : R⟦X⟧ := ∑ j ∈ Finset.range (N + 1), PowerSeries.C (r ^ j) * PowerSeries.X ^ (j * d)
  have hgeom : (u : R⟦X⟧) * g =
      1 - PowerSeries.C (r ^ (N + 1)) * PowerSeries.X ^ ((N + 1) * d) := by
    rw [hu, sub_mul, one_mul, Finset.mul_sum]
    have hterm (j : ℕ) : PowerSeries.C r * PowerSeries.X ^ d *
        (PowerSeries.C (r ^ j) * PowerSeries.X ^ (j * d)) =
        PowerSeries.C (r ^ (j + 1)) * PowerSeries.X ^ ((j + 1) * d) := by
      rw [pow_succ' r j, show (j + 1) * d = d + j * d by ring, map_mul, pow_add]; ring
    simp_rw [hterm]
    rw [← Finset.sum_sub_distrib, Finset.sum_range_sub'
      (fun j ↦ PowerSeries.C (r ^ j) * PowerSeries.X ^ (j * d)) (N + 1)]
    simp
  have htr_tail : PowerSeries.trunc (N + 1)
      (PowerSeries.C (r ^ (N + 1)) * PowerSeries.X ^ ((N + 1) * d)) = 0 := by
    ext k; rw [PowerSeries.coeff_trunc, PowerSeries.coeff_C_mul_X_pow]
    split_ifs with hk _
    · have : N + 1 ≤ (N + 1) * d := Nat.le_mul_of_pos_right _ hd; omega
    · rfl
    · rfl
  have hL := PowerSeries.trunc_mul_eq_of_trunc_eq
    (rfl : PowerSeries.trunc (N + 1) (↑u⁻¹ : R⟦X⟧) = PowerSeries.trunc (N + 1) (↑u⁻¹ : R⟦X⟧))
    (by rw [hgeom, map_sub, htr_tail, sub_zero] :
      PowerSeries.trunc (N + 1) ((u : R⟦X⟧) * g) = PowerSeries.trunc (N + 1) 1)
  rw [← mul_assoc, Units.inv_mul, one_mul, mul_one] at hL
  exact hL.symm

private lemma one_sub_C_mul_X_pow_mul_log_series {R : Type*} [CommRing R] (r : R) {d : ℕ}
    (hd : 1 ≤ d) :
    (1 - PowerSeries.C r * PowerSeries.X ^ d) *
        PowerSeries.mk (fun m ↦ if 1 ≤ m ∧ d ∣ m then (d : R) * r ^ (m / d) else 0) =
      PowerSeries.C ((d : R) * r) * PowerSeries.X ^ d := by
  ext m
  rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul_X_pow,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  rcases lt_trichotomy m d with hlt | rfl | hgt
  · have hndvd : ¬ (1 ≤ m ∧ d ∣ m) := fun ⟨hm1, hdvd⟩ ↦
      absurd (Nat.le_of_dvd hm1 hdvd) (not_le_of_gt hlt)
    rw [ite_eq_right (not_le_of_gt hlt), ite_eq_right hlt.ne, mul_zero, sub_zero,
      PowerSeries.coeff_mk, ite_eq_right hndvd]
  · rw [ite_eq_left le_rfl, ite_eq_left rfl, Nat.sub_self, PowerSeries.coeff_mk,
      PowerSeries.coeff_mk, ite_eq_left ⟨hd, dvd_rfl⟩, ite_eq_right (by simp), mul_zero,
      sub_zero, Nat.div_self hd, pow_one]
  · rw [ite_eq_left (by omega : d ≤ m), ite_eq_right hgt.ne', PowerSeries.coeff_mk,
      PowerSeries.coeff_mk]
    by_cases hdvd : d ∣ m
    · obtain ⟨k, hk⟩ := hdvd
      have hk2 : 2 ≤ k := by nlinarith
      have hk_sub : m - d = d * (k - 1) := by rw [hk, Nat.mul_sub_one]
      have hk_pow : r ^ k = r * r ^ (k - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ']
      rw [ite_eq_left ⟨by omega, ⟨k, hk⟩⟩, ite_eq_left ⟨by omega, ⟨k - 1, hk_sub⟩⟩, hk_sub, hk,
        Nat.mul_div_right _ hd, Nat.mul_div_right _ hd, hk_pow]
      ring
    · have hndvd_sub : ¬ d ∣ m - d := fun h ↦ hdvd <| by
        rw [← Nat.sub_add_cancel (by omega : d ≤ m)]; exact dvd_add h dvd_rfl
      rw [ite_eq_right fun h ↦ hdvd h.2, ite_eq_right fun h ↦ hndvd_sub h.2, mul_zero, sub_zero]

private lemma neg_X_mul_inv_mul_deriv_one_sub {R : Type*} [CommRing R] (r : R) {d : ℕ}
    (hd : 1 ≤ d) (u : R⟦X⟧ˣ) (hu : (u : R⟦X⟧) = 1 - PowerSeries.C r * PowerSeries.X ^ d) :
    PowerSeries.X * (-(↑u⁻¹ : R⟦X⟧) * d⁄dX (u : R⟦X⟧)) =
      PowerSeries.mk fun m ↦ if 1 ≤ m ∧ d ∣ m then (d : R) * r ^ (m / d) else 0 := by
  have hderiv : d⁄dX (u : R⟦X⟧) =
      -(PowerSeries.C ((d : R) * r) * PowerSeries.X ^ (d - 1)) := by
    rw [hu, map_sub, PowerSeries.derivative_one, zero_sub, (d⁄dX).leibniz, smul_eq_mul,
      smul_eq_mul, PowerSeries.derivative_C, mul_zero, add_zero, PowerSeries.derivative_pow,
      PowerSeries.derivative_X, mul_one, map_mul, map_natCast]
    ring
  have hX_d : (PowerSeries.X : R⟦X⟧) * PowerSeries.X ^ (d - 1) = PowerSeries.X ^ d := by
    conv_rhs => rw [← Nat.sub_add_cancel hd, pow_succ']
  have hrel := one_sub_C_mul_X_pow_mul_log_series r hd
  rw [← hu] at hrel
  have hmul_inv := congrArg ((↑u⁻¹ : R⟦X⟧) * ·) hrel
  rw [← mul_assoc, Units.inv_mul, one_mul] at hmul_inv
  calc PowerSeries.X * (-(↑u⁻¹ : R⟦X⟧) * d⁄dX (u : R⟦X⟧))
      = -(↑u⁻¹ : R⟦X⟧) * (PowerSeries.X * d⁄dX (u : R⟦X⟧)) := by ring
    _ = (↑u⁻¹ : R⟦X⟧) * (PowerSeries.C ((d : R) * r) * PowerSeries.X ^ d) := by
        rw [hderiv, ← hX_d]; ring
    _ = _ := hmul_inv.symm

private lemma coeff_euler_prod_eq_carlitzDegreeSum {F S : Type*} [Field F] [Fintype F]
    [CommSemiring S] (ψ : AddChar F S) (a b : F) (N k : ℕ) (hk : k ≤ N) :
    PowerSeries.coeff k
      (∏ P : monicIrredNonzeroConstFinset F N,
        ∑ j ∈ Finset.range (N + 1),
          PowerSeries.C (carlitzKloostermanChar ψ a b (P : F[X]) ^ j) *
            PowerSeries.X ^ (j * (P : F[X]).natDegree)) =
      carlitzDegreeSum ψ a b k := by
  classical
  let I := monicIrredNonzeroConstFinset F N
  let f : I → Fin (N + 1) → S⟦X⟧ := fun P j ↦
    PowerSeries.C (carlitzKloostermanChar ψ a b (P : F[X]) ^ (j : ℕ)) *
      PowerSeries.X ^ ((j : ℕ) * (P : F[X]).natDegree)
  have hsum_P (P : I) :
      (∑ j ∈ Finset.range (N + 1),
          PowerSeries.C (carlitzKloostermanChar ψ a b (P : F[X]) ^ j) *
            PowerSeries.X ^ (j * (P : F[X]).natDegree)) =
        ∑ j : Fin (N + 1), f P j :=
    (Fin.sum_univ_eq_sum_range (fun j ↦ PowerSeries.C
      (carlitzKloostermanChar ψ a b (P : F[X]) ^ j) *
      PowerSeries.X ^ (j * (P : F[X]).natDegree)) (N + 1)).symm
  have hprod :
      (∏ P : I, ∑ j ∈ Finset.range (N + 1),
          PowerSeries.C (carlitzKloostermanChar ψ a b (P : F[X]) ^ j) *
            PowerSeries.X ^ (j * (P : F[X]).natDegree)) =
        ∑ e : I → Fin (N + 1), ∏ P : I, f P (e P) := by
    rw [Finset.prod_congr rfl fun P _ ↦ hsum_P P, Fintype.prod_sum]
  let poly : (I → Fin (N + 1)) → F[X] := fun e ↦ ∏ P : I, (P : F[X]) ^ (e P : ℕ)
  have hpoly_mem (e : I → Fin (N + 1)) : poly e ∈ monicNonzeroConstSubmonoid F :=
    Submonoid.prod_mem _ fun P _ ↦
      Submonoid.pow_mem _ (mem_monicIrredNonzeroConstFinset_iff.mp P.property).1 _
  have hpoly_monic (e : I → Fin (N + 1)) : (poly e).Monic :=
    (mem_monicNonzeroConstSubmonoid_iff.mp (hpoly_mem e)).1
  have hpoly_deg (e : I → Fin (N + 1)) :
      (poly e).natDegree = ∑ P : I, (e P : ℕ) * (P : F[X]).natDegree := by
    dsimp only [poly]
    rw [natDegree_prod_of_monic _ _ fun P _ ↦
      (mem_monicNonzeroConstSubmonoid_iff.mp
        (mem_monicIrredNonzeroConstFinset_iff.mp P.property).1).1.pow _]
    exact Finset.sum_congr rfl fun P _ ↦ (mem_monicNonzeroConstSubmonoid_iff.mp
      (mem_monicIrredNonzeroConstFinset_iff.mp P.property).1).1.natDegree_pow _
  have hpoly_char (e : I → Fin (N + 1)) : carlitzKloostermanChar ψ a b (poly e) =
      ∏ P : I, carlitzKloostermanChar ψ a b (P : F[X]) ^ (e P : ℕ) := by
    have hsub : (⟨poly e, hpoly_mem e⟩ : monicNonzeroConstSubmonoid F) =
        ∏ P : I, ⟨(P : F[X]), (mem_monicIrredNonzeroConstFinset_iff.mp P.property).1⟩ ^
            (e P : ℕ) := by
      ext1; push_cast; rfl
    rw [← carlitzKloostermanCharHom_apply ψ a b ⟨poly e, hpoly_mem e⟩, hsub, map_prod]
    exact Finset.prod_congr rfl fun P _ ↦ by rw [map_pow, carlitzKloostermanCharHom_apply]
  have hterm (e : I → Fin (N + 1)) : (∏ P : I, f P (e P)) =
      PowerSeries.C (carlitzKloostermanChar ψ a b (poly e)) *
        PowerSeries.X ^ (poly e).natDegree := by
    dsimp only [f]
    rw [Finset.prod_mul_distrib, ← map_prod PowerSeries.C, Finset.prod_pow_eq_pow_sum,
      hpoly_char, hpoly_deg]
  rw [hprod, map_sum, Finset.sum_congr rfl fun e _ ↦ by rw [hterm e, PowerSeries.coeff_C_mul_X_pow]]
  rw [← Finset.sum_filter (p := fun e : I → Fin (N + 1) ↦ k = (poly e).natDegree)
    (f := fun e ↦ carlitzKloostermanChar ψ a b (poly e)), carlitzDegreeSum_def]
  have hnorm (e : I → Fin (N + 1)) :
      UniqueFactorizationMonoid.normalizedFactors (poly e) =
        ∑ P : I, Multiset.replicate (e P : ℕ) (P : F[X]) := by
    have hsub (s : Finset I) :
        UniqueFactorizationMonoid.normalizedFactors (∏ P ∈ s, (P : F[X]) ^ (e P : ℕ)) =
          ∑ P ∈ s, Multiset.replicate (e P : ℕ) (P : F[X]) := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert P s hPs ih =>
        have hP' := mem_monicIrredNonzeroConstFinset_iff.mp P.property
        have hP0 : (P : F[X]) ^ (e P : ℕ) ≠ 0 := pow_ne_zero _ hP'.2.1.ne_zero
        have hs0 : (∏ Q ∈ s, (Q : F[X]) ^ (e Q : ℕ)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun Q _ ↦
            pow_ne_zero _ (mem_monicIrredNonzeroConstFinset_iff.mp Q.property).2.1.ne_zero
        rw [Finset.prod_insert hPs, Finset.sum_insert hPs,
          UniqueFactorizationMonoid.normalizedFactors_mul hP0 hs0, ih,
          UniqueFactorizationMonoid.normalizedFactors_pow,
          UniqueFactorizationMonoid.normalizedFactors_irreducible hP'.2.1,
          (mem_monicNonzeroConstSubmonoid_iff.mp hP'.1).1.normalize_eq_self,
          Multiset.nsmul_singleton]
    exact hsub Finset.univ
  refine Finset.sum_bij (fun e _ ↦ poly e)
    (fun e he ↦ mem_monicNonzeroConstDegreeFinset_iff.mpr
      ⟨hpoly_mem e, (Finset.mem_filter.mp he).2.symm⟩)
    (fun e₁ _ e₂ _ heq ↦ _root_.funext fun P ↦ ?_) (fun g hg ↦ ?_) (fun _ _ ↦ rfl)
  · have hc := congrArg (fun p : F[X] ↦
      Multiset.count (P : F[X]) (UniqueFactorizationMonoid.normalizedFactors p)) heq
    rw [hnorm e₁, hnorm e₂, multiset_count_finset_sum, multiset_count_finset_sum] at hc
    have hpick (e : I → Fin (N + 1)) :
        ∑ Q : I, Multiset.count (P : F[X]) (Multiset.replicate (e Q : ℕ) (Q : F[X])) =
          (e P : ℕ) := by
      rw [Finset.sum_eq_single P (fun Q _ hQP ↦ by
        rw [Multiset.count_replicate, ite_eq_right]
        intro h; exact hQP (Subtype.ext h))
        fun h ↦ (h (Finset.mem_univ P)).elim]
      simp
    rw [hpick e₁, hpick e₂] at hc; exact Fin.ext hc
  · have hg' := mem_monicNonzeroConstDegreeFinset_iff.mp hg
    have hg_mon : g.Monic := (mem_monicNonzeroConstSubmonoid_iff.mp hg'.1).1
    have hg_nz : g ≠ 0 := hg_mon.ne_zero
    have hbound (P : I) :
        Multiset.count (P : F[X]) (UniqueFactorizationMonoid.normalizedFactors g) < N + 1 := by
      have hcard_le : (UniqueFactorizationMonoid.normalizedFactors g).card ≤ g.natDegree := by
        have h1 : (UniqueFactorizationMonoid.normalizedFactors g).card • 1 ≤
            ((UniqueFactorizationMonoid.normalizedFactors g).map natDegree).sum := by
          rw [← Multiset.card_map natDegree (UniqueFactorizationMonoid.normalizedFactors g)]
          exact Multiset.card_nsmul_le_sum fun d hd ↦ by
            obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hd
            exact (UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq).natDegree_pos
        have hmon_nf : (UniqueFactorizationMonoid.normalizedFactors g).prod.Monic := by
          simpa using monic_multiset_prod_of_monic _ id fun _ hq ↦
            hg_mon.monic_of_mem_normalizedFactors hq
        have hprod_eq : (UniqueFactorizationMonoid.normalizedFactors g).prod = g :=
          eq_of_monic_of_associated hmon_nf hg_mon
            (UniqueFactorizationMonoid.prod_normalizedFactors hg_nz)
        have hsum_deg :
            ((UniqueFactorizationMonoid.normalizedFactors g).map natDegree).sum = g.natDegree := by
          have hd := natDegree_multiset_prod_of_monic
            (UniqueFactorizationMonoid.normalizedFactors g)
            fun q hq ↦ hg_mon.monic_of_mem_normalizedFactors hq
          rw [hprod_eq] at hd; exact hd.symm
        simpa [smul_eq_mul] using h1.trans_eq hsum_deg
      have := Multiset.count_le_card (P : F[X]) (UniqueFactorizationMonoid.normalizedFactors g)
      omega
    let e : I → Fin (N + 1) := fun P ↦
      ⟨Multiset.count (P : F[X]) (UniqueFactorizationMonoid.normalizedFactors g), hbound P⟩
    have hnf_eq : UniqueFactorizationMonoid.normalizedFactors (poly e) =
        UniqueFactorizationMonoid.normalizedFactors g := by
      rw [hnorm]; ext q; rw [multiset_count_finset_sum]
      by_cases hq_mem : q ∈ I
      · let Q : I := ⟨q, hq_mem⟩
        rw [Finset.sum_eq_single Q (fun P _ hPQ ↦ by
          rw [Multiset.count_replicate, ite_eq_right]
          intro h; exact hPQ (Subtype.ext h))
          fun h ↦ (h (Finset.mem_univ Q)).elim]
        simp [e, Q]
      · have hz1 : ∑ P : I, Multiset.count q (Multiset.replicate (e P : ℕ) (P : F[X])) = 0 :=
          Finset.sum_eq_zero fun P _ ↦ by
            rw [Multiset.count_replicate, ite_eq_right]
            intro h; exact hq_mem (h ▸ P.property)
        have hz2 : Multiset.count q (UniqueFactorizationMonoid.normalizedFactors g) = 0 := by
          rw [Multiset.count_eq_zero]; intro hq_nf; apply hq_mem
          have hq_dvd := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hq_nf
          have hq_c0 : q.coeff 0 ≠ 0 := by
            rcases hq_dvd with ⟨r, hr⟩; intro hc0
            apply (mem_monicNonzeroConstSubmonoid_iff.mp hg'.1).2
            rw [hr, mul_coeff_zero, hc0, zero_mul]
          exact mem_monicIrredNonzeroConstFinset_iff.mpr ⟨mem_monicNonzeroConstSubmonoid_iff.mpr
            ⟨hg_mon.monic_of_mem_normalizedFactors hq_nf, hq_c0⟩,
            UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq_nf,
            (natDegree_le_of_dvd hq_dvd hg_nz).trans (hg'.2.le.trans hk)⟩
        rw [hz1, hz2]
    have hpoly_eq : poly e = g := by
      have h1 := UniqueFactorizationMonoid.prod_normalizedFactors (hpoly_monic e).ne_zero
      have h2 := UniqueFactorizationMonoid.prod_normalizedFactors hg_nz
      rw [hnf_eq] at h1
      exact eq_of_monic_of_associated (hpoly_monic e) hg_mon (h1.symm.trans h2)
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hpoly_eq ▸ hg'.2).symm⟩, hpoly_eq⟩

private noncomputable def carlitzTraceCoeff (F : Type*) [Field F] [Fintype F]
    (ψ : AddChar F ℂ) (a b : F) (m : ℕ) : ℂ :=
  ∑ P ∈ monicIrredNonzeroConstFinset F m,
    if P.natDegree ∣ m then
      (P.natDegree : ℂ) * carlitzKloostermanChar ψ a b P ^ (m / P.natDegree)
    else 0

private lemma euler_prod_log_deriv {F : Type*} [Field F] [Fintype F]
    (ψ : AddChar F ℂ) (a b : F) (N : ℕ) :
    ∃ (L : (PowerSeries ℂ)ˣ) (W : PowerSeries ℂ),
      PowerSeries.X * d⁄dX (L : PowerSeries ℂ) = (L : PowerSeries ℂ) * W ∧
      PowerSeries.coeff 0 W = 0 ∧
      (∀ k ≤ N, PowerSeries.coeff k (L : PowerSeries ℂ) = carlitzDegreeSum ψ a b k) ∧
      (∀ m, 1 ≤ m → m ≤ N → PowerSeries.coeff m W = carlitzTraceCoeff F ψ a b m) := by
  classical
  let I := monicIrredNonzeroConstFinset F N
  have hP_deg_pos (P : I) : 1 ≤ (P : F[X]).natDegree :=
    (mem_monicIrredNonzeroConstFinset_iff.mp P.property).2.1.natDegree_pos
  have hu_unit (P : I) : IsUnit (1 - PowerSeries.C (carlitzKloostermanChar ψ a b (P : F[X])) *
      PowerSeries.X ^ (P : F[X]).natDegree) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, map_one, map_mul, map_pow,
      PowerSeries.constantCoeff_X, zero_pow (Nat.ne_of_gt (hP_deg_pos P)), mul_zero, sub_zero]
    exact isUnit_one
  let u : I → (PowerSeries ℂ)ˣ := fun P ↦ (hu_unit P).unit
  let L : (PowerSeries ℂ)ˣ := ∏ P : I, (u P)⁻¹
  let W : PowerSeries ℂ := ∑ P : I, PowerSeries.mk fun m ↦
    if 1 ≤ m ∧ (P : F[X]).natDegree ∣ m then
      ((P : F[X]).natDegree : ℂ) *
        carlitzKloostermanChar ψ a b (P : F[X]) ^ (m / (P : F[X]).natDegree)
    else 0
  have hL_coe : (L : PowerSeries ℂ) = ∏ P : I, (↑(u P)⁻¹ : PowerSeries ℂ) := Units.coe_prod _ _
  refine ⟨L, W, ?_, ?_, ?_, ?_⟩
  · rw [hL_coe, derivative_prod_inv_units Finset.univ u, mul_left_comm, Finset.mul_sum]
    congr 1; dsimp only [W]
    exact Finset.sum_congr rfl fun P _ ↦
      neg_X_mul_inv_mul_deriv_one_sub _ (hP_deg_pos P) (u P) rfl
  · dsimp only [W]; rw [map_sum]; exact Finset.sum_eq_zero fun P _ ↦ by simp
  · intro k hk
    have htr_sub : ∀ s : Finset I,
        PowerSeries.trunc (N + 1) (∏ P ∈ s, (↑(u P)⁻¹ : PowerSeries ℂ)) =
          PowerSeries.trunc (N + 1) (∏ P ∈ s, ∑ j ∈ Finset.range (N + 1),
            PowerSeries.C (carlitzKloostermanChar ψ a b (P : F[X]) ^ j) *
              PowerSeries.X ^ (j * (P : F[X]).natDegree)) := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | insert P s hP ih =>
        rw [Finset.prod_insert hP, Finset.prod_insert hP]
        exact PowerSeries.trunc_mul_eq_of_trunc_eq
          (trunc_inv_one_sub_C_mul_X_pow (carlitzKloostermanChar ψ a b (P : F[X]))
            (hP_deg_pos P) N (u P) rfl) ih
    have htr : PowerSeries.trunc (N + 1) (L : PowerSeries ℂ) =
        PowerSeries.trunc (N + 1) (∏ P : I, ∑ j ∈ Finset.range (N + 1),
          PowerSeries.C (carlitzKloostermanChar ψ a b (P : F[X]) ^ j) *
            PowerSeries.X ^ (j * (P : F[X]).natDegree)) := by
      rw [hL_coe]; exact htr_sub Finset.univ
    rw [PowerSeries.coeff_eq_of_trunc_eq htr (Nat.lt_succ_of_le hk)]
    exact coeff_euler_prod_eq_carlitzDegreeSum ψ a b N k hk
  · intro m hm1 hmN
    dsimp only [W, carlitzTraceCoeff]
    rw [map_sum]
    simp_rw [PowerSeries.coeff_mk, show ∀ P : I, (1 ≤ m ∧ (P : F[X]).natDegree ∣ m ↔
      (P : F[X]).natDegree ∣ m) from fun _ ↦ and_iff_right hm1]
    rw [Finset.sum_coe_sort I (fun P ↦ if P.natDegree ∣ m then
      (P.natDegree : ℂ) * carlitzKloostermanChar ψ a b P ^ (m / P.natDegree) else 0)]
    refine (Finset.sum_subset (fun P hP ↦ ?_) (fun P hPI hPm ↦ ?_)).symm
    · have hP' := mem_monicIrredNonzeroConstFinset_iff.mp hP
      exact mem_monicIrredNonzeroConstFinset_iff.mpr ⟨hP'.1, hP'.2.1, hP'.2.2.trans hmN⟩
    · rw [ite_eq_right]; intro hdvd; apply hPm
      have hP' := mem_monicIrredNonzeroConstFinset_iff.mp hPI
      exact mem_monicIrredNonzeroConstFinset_iff.mpr ⟨hP'.1, hP'.2.1, Nat.le_of_dvd (by omega) hdvd⟩

/-- **Newton's convolution recurrence** for Carlitz's polynomial character sums: for every finite
field $F$, every family $(E_m)_{m \in [1, n]}$ of finite extensions with $[E_m : F] = m$, and
every $n \ge 1$,
\[
  n\,S_n = \sum_{m=1}^n K_{E_m}(\psi \circ \mathrm{Tr}_{E_m/F}; a, b)\,S_{n-m}.
\] -/
theorem Polynomial.newton_recurrence_carlitzDegreeSum {F : Type*} [Field F] [Fintype F]
    (ψ : AddChar F ℂ) (a b : F) {n : ℕ} (hn : 1 ≤ n)
    (E : ℕ → Type*) [∀ m, Field (E m)] [∀ m, Finite (E m)] [∀ m, Fintype (E m)ˣ]
    [∀ m, Algebra F (E m)] (hfin : ∀ m ∈ Finset.Icc 1 n, Module.finrank F (E m) = m) :
    (n : ℂ) * carlitzDegreeSum ψ a b n =
      ∑ m ∈ Finset.Icc 1 n,
        AddChar.kloostermanSum (ψ.compAddMonoidHom (Algebra.trace F (E m)).toAddMonoidHom)
          (algebraMap F (E m) a) (algebraMap F (E m) b) *
          carlitzDegreeSum ψ a b (n - m) := by
  obtain ⟨L, W, hderiv, hW0, hL, hW⟩ := euler_prod_log_deriv ψ a b n
  have hcoeff := congrArg (PowerSeries.coeff n) hderiv
  have hlhs : PowerSeries.coeff n (PowerSeries.X * d⁄dX (L : PowerSeries ℂ)) =
      (n : ℂ) * carlitzDegreeSum ψ a b n := by
    rw [show n = (n - 1) + 1 by omega, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
      ← show n = (n - 1) + 1 by omega, hL n le_rfl]
    push_cast [hn]; ring
  have hrhs : PowerSeries.coeff n ((L : PowerSeries ℂ) * W) =
      ∑ m ∈ Finset.Icc 1 n,
        AddChar.kloostermanSum (ψ.compAddMonoidHom (Algebra.trace F (E m)).toAddMonoidHom)
          (algebraMap F (E m) a) (algebraMap F (E m) b) *
          carlitzDegreeSum ψ a b (n - m) := by
    rw [mul_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ PowerSeries.coeff i W * PowerSeries.coeff j (L : PowerSeries ℂ)),
      Finset.sum_range_succ', hW0, zero_mul, add_zero]
    refine Finset.sum_bij (fun m _ ↦ m + 1)
      (fun m hm ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hm; omega⟩)
      (fun _ _ _ _ h ↦ Nat.succ_inj.mp h) (fun m hm ↦ ?_) (fun m hm ↦ ?_)
    · rw [Finset.mem_Icc] at hm; exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · rw [Finset.mem_range] at hm
      have hm' : m + 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [hL (n - (m + 1)) (by omega), hW (m + 1) (by omega) hm,
        AddChar.kloostermanSum_comp_trace_eq_sum, hfin (m + 1) hm']
      simp only [carlitzTraceCoeff, nsmul_eq_mul]
  rw [← hlhs, hcoeff, hrhs]

/-- Quadratic factorization equivalence
$(1 - \alpha X)(1 - \beta X) = 1 + K X + q X^2 \iff \alpha + \beta = -K \land \alpha \beta = q$
over any commutative ring. -/
theorem Polynomial.one_add_mul_X_add_mul_X_sq_eq_iff {R : Type*} [CommRing R]
    (α β K q : R) :
    (1 - C α * X) * (1 - C β * X) = 1 + C K * X + C q * X ^ 2 ↔ α + β = -K ∧ α * β = q := by
  have hexp : (1 - C α * X) * (1 - C β * X) = 1 + C (-(α + β)) * X + C (α * β) * X ^ 2 := by
    simp only [map_neg, map_add, map_mul]; ring
  rw [hexp]
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ by rw [h1, neg_neg, h2]⟩
  have h1 := congrArg (fun p : R[X] ↦ p.coeff 1) h
  have h2 := congrArg (fun p : R[X] ↦ p.coeff 2) h
  simp only [coeff_add, coeff_one, coeff_C_mul_X, coeff_C_mul_X_pow] at h1 h2
  norm_num at h1 h2; exact ⟨by linear_combination -h1, h2⟩

/-- **Carlitz's extension identity**: for a finite field $F$, nontrivial
$\psi : F \to \mathbb{C}^\times$, $a, b \in F^\times$, roots $\alpha, \beta \in \mathbb{C}$ with
$\alpha + \beta = -K(\psi; a, b)$ and $\alpha \beta = |F|$, and any finite extension $E / F$ of
degree $n \ge 1$, $K_E(\psi \circ \mathrm{Tr}_{E/F}; a, b) = -(\alpha^n + \beta^n)$. -/
theorem AddChar.kloostermanSum_comp_trace_eq_neg_pow_add_pow {F E : Type*} [Field F] [Fintype F]
    [Fintype Fˣ] [Field E] [Finite E] [Fintype Eˣ] [Algebra F E]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) {α β : ℂ}
    (hsum : α + β = -kloostermanSum ψ a b) (hmul : α * β = Fintype.card F)
    {n : ℕ} (hn : 1 ≤ n) (hfin : Module.finrank F E = n) :
    kloostermanSum (ψ.compAddMonoidHom (Algebra.trace F E).toAddMonoidHom)
        (algebraMap F E a) (algebraMap F E b) = -(α ^ n + β ^ n) := by
  obtain ⟨L, W, hderiv, _, hL, hW⟩ := euler_prod_log_deriv ψ a b n
  have hu (r : ℂ) : IsUnit (1 - PowerSeries.C r * PowerSeries.X) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, map_one, map_mul,
      PowerSeries.constantCoeff_X, mul_zero, sub_zero]
    exact isUnit_one
  let u₁ : (PowerSeries ℂ)ˣ := (hu α).unit
  let u₂ : (PowerSeries ℂ)ˣ := (hu β).unit
  let Q : (PowerSeries ℂ)ˣ := u₁ * u₂
  have hQ_val : (Q : PowerSeries ℂ) =
      1 + PowerSeries.C (kloostermanSum ψ a b) * PowerSeries.X +
        PowerSeries.C (Fintype.card F : ℂ) * PowerSeries.X ^ 2 := by
    change (1 - PowerSeries.C α * PowerSeries.X) * (1 - PowerSeries.C β * PowerSeries.X) = _
    have hp := (Polynomial.one_add_mul_X_add_mul_X_sq_eq_iff α β (kloostermanSum ψ a b)
      (Fintype.card F)).mpr ⟨hsum, hmul⟩
    simpa only [map_mul, map_sub, map_add, map_one, map_pow,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X] using
      congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℂ)) hp
  have htrunc : PowerSeries.trunc (n + 1) (L : PowerSeries ℂ) =
      PowerSeries.trunc (n + 1) (Q : PowerSeries ℂ) := by
    rw [PowerSeries.trunc_eq_trunc_iff]; intro k hk
    rw [hL k (Nat.lt_succ_iff.mp hk), hQ_val]
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | rfl | hk3
    · simp [carlitzDegreeSum_zero]
    · rw [carlitzDegreeSum_one, map_add, map_add, PowerSeries.coeff_one,
        ite_eq_right (by decide), PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
        ite_eq_left rfl, mul_one, PowerSeries.coeff_C_mul_X_pow, ite_eq_right (by decide),
        zero_add, add_zero]
    · rw [carlitzDegreeSum_two hψ ha hb, map_add, map_add, PowerSeries.coeff_one,
        ite_eq_right (by decide), PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
        ite_eq_right (by decide), mul_zero, PowerSeries.coeff_C_mul_X_pow, ite_eq_left rfl,
        zero_add, zero_add]
    · rw [carlitzDegreeSum_of_three_le hψ ha b hk3, map_add, map_add, PowerSeries.coeff_one,
        ite_eq_right (by omega : k ≠ 0), PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
        ite_eq_right (by omega : k ≠ 1), mul_zero, PowerSeries.coeff_C_mul_X_pow,
        ite_eq_right (by omega : k ≠ 2), zero_add, zero_add]
  have hcoeff_log := PowerSeries.coeff_eq_of_trunc_eq
    (PowerSeries.trunc_val_zpow_mul_derivative_eq_of_trunc_eq htrunc (-1)) (by omega : n - 1 < n)
  simp only [zpow_neg_one] at hcoeff_log
  have hX_log : PowerSeries.coeff n (PowerSeries.X * ((↑L⁻¹ : PowerSeries ℂ) * d⁄dX ↑L)) =
      PowerSeries.coeff n (PowerSeries.X * ((↑Q⁻¹ : PowerSeries ℂ) * d⁄dX ↑Q)) := by
    rw [show n = (n - 1) + 1 by omega, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
    exact hcoeff_log
  have hLHS : PowerSeries.coeff n (PowerSeries.X * ((↑L⁻¹ : PowerSeries ℂ) * d⁄dX ↑L)) =
      kloostermanSum (ψ.compAddMonoidHom (Algebra.trace F E).toAddMonoidHom)
        (algebraMap F E a) (algebraMap F E b) := by
    rw [show PowerSeries.X * ((↑L⁻¹ : PowerSeries ℂ) * d⁄dX (L : PowerSeries ℂ)) =
        (↑L⁻¹ : PowerSeries ℂ) * (PowerSeries.X * d⁄dX (L : PowerSeries ℂ)) by ring,
      hderiv, ← mul_assoc, Units.inv_mul, one_mul, hW n hn le_rfl,
      kloostermanSum_comp_trace_eq_sum, hfin]
    simp [carlitzTraceCoeff, nsmul_eq_mul]
  have hlog_unit (r : ℂ) (v : (PowerSeries ℂ)ˣ)
      (hv : (v : PowerSeries ℂ) = 1 - PowerSeries.C r * PowerSeries.X) :
      PowerSeries.coeff n (PowerSeries.X * ((↑v⁻¹ : PowerSeries ℂ) * d⁄dX (v : PowerSeries ℂ))) =
        -(r ^ n) := by
    have hneg := congrArg (-·) (neg_X_mul_inv_mul_deriv_one_sub r (le_refl 1) v
      (by simpa [pow_one] using hv))
    rw [show -(PowerSeries.X * (-(↑v⁻¹ : PowerSeries ℂ) * d⁄dX (v : PowerSeries ℂ))) =
        PowerSeries.X * ((↑v⁻¹ : PowerSeries ℂ) * d⁄dX (v : PowerSeries ℂ)) by ring] at hneg
    rw [hneg, map_neg, PowerSeries.coeff_mk, ite_eq_left ⟨hn, one_dvd n⟩, Nat.div_one,
      Nat.cast_one, one_mul]
  have hQ_split : PowerSeries.X * ((↑Q⁻¹ : PowerSeries ℂ) * d⁄dX (Q : PowerSeries ℂ)) =
      PowerSeries.X * ((↑u₁⁻¹ : PowerSeries ℂ) * d⁄dX (u₁ : PowerSeries ℂ)) +
        PowerSeries.X * ((↑u₂⁻¹ : PowerSeries ℂ) * d⁄dX (u₂ : PowerSeries ℂ)) := by
    have hQcoe : (Q : PowerSeries ℂ) = (u₁ : PowerSeries ℂ) * (u₂ : PowerSeries ℂ) :=
      Units.val_mul u₁ u₂
    have hQinv : (↑Q⁻¹ : PowerSeries ℂ) = (↑u₁⁻¹ : PowerSeries ℂ) * (↑u₂⁻¹ : PowerSeries ℂ) := by
      rw [show Q⁻¹ = u₁⁻¹ * u₂⁻¹ from mul_inv u₁ u₂, Units.val_mul]
    rw [hQcoe, hQinv, (d⁄dX).leibniz, smul_eq_mul, smul_eq_mul]
    calc PowerSeries.X * (((↑u₁⁻¹ : PowerSeries ℂ) * (↑u₂⁻¹ : PowerSeries ℂ)) *
          ((u₁ : PowerSeries ℂ) * d⁄dX (u₂ : PowerSeries ℂ) +
            (u₂ : PowerSeries ℂ) * d⁄dX (u₁ : PowerSeries ℂ)))
        = ((↑u₁⁻¹ : PowerSeries ℂ) * (u₁ : PowerSeries ℂ)) *
            (PowerSeries.X * ((↑u₂⁻¹ : PowerSeries ℂ) * d⁄dX (u₂ : PowerSeries ℂ))) +
          ((↑u₂⁻¹ : PowerSeries ℂ) * (u₂ : PowerSeries ℂ)) *
            (PowerSeries.X * ((↑u₁⁻¹ : PowerSeries ℂ) * d⁄dX (u₁ : PowerSeries ℂ))) := by ring
      _ = _ := by rw [Units.inv_mul, Units.inv_mul, one_mul, one_mul, add_comm]
  rw [← hLHS, hX_log, hQ_split, map_add, hlog_unit α u₁ rfl, hlog_unit β u₂ rfl]; ring

end EulerProductAndCarlitz

end
