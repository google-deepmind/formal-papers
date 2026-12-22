/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.Adjoin.PowerBasis
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Topology.Algebra.Valued.NormedValued
public import TauCeti.Analysis.Normed.Field.RootsOfUnity
public import TauCeti.Analysis.Normed.Ring.Ultra
public import TauCeti.RingTheory.Henselian.Factorization

/-!
# Finite Cyclotomic Towers over `ℚ_[p]` inside `PadicAlgCl p`

This module analyzes the algebraic cyclotomic extension `PadicCyclotomicAlg p = ℚ_[p](μ_∞)` inside
`PadicAlgCl p` via two-step finite towers `ℚ_[p] ⊆ ℚ_[p](ζ_m) ⊆ ℚ_[p](ζ_m, ζ_{p^(k+1)})` with
`1 ≤ m` and `¬ (p ∣ m)`. It establishes:

1. Exact supremum norms on unramified prime-to-`p` cyclotomic extensions `ℚ_[p](ζ_m)`, showing
   that norms of nonzero elements remain in `p^ℤ` and integral elements lie within `p⁻¹` of
   `ℤ[ζ_m]`;
2. Exact ultrametric power-basis norms on `ℚ_[p](ζ_m, ζ_{p^(k+1)})` with uniformizer
   `π = ζ_{p^(k+1)} - 1` of norm `p^(-1 / (p^k (p - 1)))`, pinning down both the value group and
   modulo-`p` integral approximations in `ℤ[ζ_m, ζ_{p^(k+1)}]`;
3. Exhaustion of `PadicCyclotomicAlg p` by such two-generator towers.

All results are proved under standard Lean axioms.

## Main Definitions and Theorems

* `PerfectoidField.exists_isPrimitiveRoot_padicAlgCl`: existence of primitive `n`-th roots of
  unity in `PadicAlgCl p` for all `0 < n`.
* `PerfectoidField.unramified_cyclotomic_step`: value group and `mod p` approximation on
  `ℚ_[p](ζ_m)` (`¬ p ∣ m`).
* `PerfectoidField.norm_sub_one_pow_eq_inv_prime`: uniformizer norm
  `‖ζ_{p^(k+1)} - 1‖ ^ (p ^ k * (p - 1)) = (p : ℝ)⁻¹`.
* `PerfectoidField.full_cyclotomic_tower_step`: value group and `mod p` / `mod m_K` approximations
  on `ℚ_[p](ζ_m, ζ_{p^(k+1)})`.
* `PerfectoidField.PadicCyclotomicAlg`: the subfield `ℚ_[p](μ_∞)` of `PadicAlgCl p`.
* `PerfectoidField.exists_tower_of_mem_padicCyclotomicAlg`: every element of `PadicCyclotomicAlg p`
  belongs to `ℚ_[p](ζ_m, ζ_{p^(k+1)})` for some `1 ≤ m` (`¬ p ∣ m`) and `k : ℕ`.

## References

* P. Scholze, *Perfectoid Spaces*, Publ. Math. Inst. Hautes Études Sci. **116** (2012), 245–313,
  `doi:10.1007/s10240-012-0042-x`.
* J. Neukirch, *Algebraic Number Theory*, Grundlehren der mathematischen Wissenschaften **322**,
  Springer-Verlag, Berlin, 1999, `doi:10.1007/978-3-662-03983-0`, ISBN 3-540-65399-6.
* J.-P. Serre, *Corps locaux*, 2nd ed., Publications de l'Université de Nancago **VIII**, Hermann,
  Paris, 1968.
* Gessica Alecci, Ihsane Hadeg, Franziska Jahnke, Margarete Ketelsen, Isabella Negrini,
  *Definability via the tilting correspondence*, arXiv:2605.23466 (2026) (source licensed under
  CC BY 4.0).
## Tags

p-adic numbers, cyclotomic extension, perfectoid field, unramified extension, value group
-/

noncomputable section

open Polynomial IsLocalRing
open scoped IntermediateField

namespace PerfectoidField

section Helpers

/-- In `PadicAlgCl p`, every positive order `n` admits a primitive `n`-th root of unity. -/
public theorem exists_isPrimitiveRoot_padicAlgCl (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n) :
    ∃ ζ : PadicAlgCl p, IsPrimitiveRoot ζ n := by
  let P : (PadicAlgCl p)[X] := Polynomial.cyclotomic n (PadicAlgCl p)
  have hdeg : 0 < P.degree := Polynomial.degree_cyclotomic_pos n (PadicAlgCl p) hn
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root P (ne_of_gt hdeg)
  exact ⟨ζ, (Polynomial.isRoot_cyclotomic_iff_charZero hn).mp hζ⟩

/-- Every nonzero `p`-adic number `x : ℚ_[p]` has norm `(p : ℝ) ^ r` for some integer `r`. -/
private theorem exists_zpow_eq_norm_padic {p : ℕ} [Fact p.Prime] {x : ℚ_[p]} (hx : x ≠ 0) :
    ∃ r : ℤ, ‖x‖ = (p : ℝ) ^ r :=
  ⟨-x.valuation, Padic.norm_eq_zpow_neg_valuation hx⟩

/-- Every `p`-adic integer `z : ℤ_[p]` is within `(p : ℝ)⁻¹` of a natural number `< p`. -/
private theorem exists_nat_lt_norm_sub_le_inv_p {p : ℕ} [Fact p.Prime] (z : ℤ_[p]) :
    ∃ n : ℕ, n < p ∧ ‖(z : ℚ_[p]) - (n : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ := by
  obtain ⟨n, hnp, hmem⟩ := PadicInt.exists_mem_range z
  refine ⟨n, hnp, ?_⟩
  have hlt : ‖(z - (n : ℤ_[p]) : ℤ_[p])‖ < 1 := by
    rwa [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton,
      ← PadicInt.norm_lt_one_iff_dvd] at hmem
  have hle : ‖(z - (n : ℤ_[p]) : ℤ_[p])‖ ≤ (p : ℝ) ^ (-1 : ℤ) := by
    rw [PadicInt.norm_le_pow_iff_norm_lt_pow_add_one]
    simpa using hlt
  rw [zpow_neg_one] at hle
  simpa [PadicInt.norm_def] using hle

/-- Ultrametric norm of a finite sum whose nonzero terms have pairwise distinct norms. -/
private theorem norm_sum_eq_sup_of_injOn_norm {K : Type*} [NormedField K] [IsUltrametricDist K]
    {ι : Type*} {s : Finset ι} {f : ι → K} (hs : s.Nonempty)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, f i ≠ 0 → f j ≠ 0 → ‖f i‖ = ‖f j‖ → i = j) :
    ‖∑ i ∈ s, f i‖ = s.sup' hs (fun i ↦ ‖f i‖) := by
  classical
  induction s using Finset.cons_induction with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | cons a t hat ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simp
    · rw [Finset.sum_cons, Finset.sup'_cons ht]
      have hinj_t : ∀ i ∈ t, ∀ j ∈ t, f i ≠ 0 → f j ≠ 0 → ‖f i‖ = ‖f j‖ → i = j :=
        fun i hi j hj hfi hfj heq ↦
          hinj i (Finset.mem_cons_of_mem hi) j (Finset.mem_cons_of_mem hj) hfi hfj heq
      have h_ih := ih ht hinj_t
      by_cases hfa : f a = 0
      · rw [hfa, zero_add, norm_zero, max_eq_right (le_trans (norm_nonneg _)
          (Finset.le_sup' (fun i ↦ ‖f i‖) ht.choose_spec)), h_ih]
      · by_cases hft : ∑ i ∈ t, f i = 0
        · rw [hft, add_zero]
          have h0 : t.sup' ht (fun i ↦ ‖f i‖) = 0 := by
            rw [← h_ih, hft, norm_zero]
          rw [h0, max_eq_left (norm_nonneg _)]
        · have hne_norm : ‖f a‖ ≠ ‖∑ i ∈ t, f i‖ := by
            rw [h_ih]
            obtain ⟨b, hbt, hb_sup⟩ := Finset.exists_mem_eq_sup' ht (fun i ↦ ‖f i‖)
            rw [hb_sup]
            intro heq
            have hfb : f b ≠ 0 := by
              intro h0
              rw [h0, norm_zero] at heq
              exact hfa (norm_eq_zero.mp heq)
            have hab : a = b :=
              hinj a (Finset.mem_cons_self a t) b (Finset.mem_cons_of_mem hbt) hfa hfb heq
            exact hat (hab ▸ hbt)
          rw [← h_ih]
          rcases lt_or_gt_of_ne hne_norm with hlt | hgt
          · have hmax : ‖f a + ∑ i ∈ t, f i‖ = ‖∑ i ∈ t, f i‖ := by
              rw [add_comm]
              exact (IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne').trans
                (max_eq_left hlt.le)
            rw [hmax, max_eq_right hlt.le]
          · exact (IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hgt.ne').trans rfl

/-- Over a field `K`, the powers `1, x, ..., x^(deg - 1)` of an integral element `x` in an
extension field `L` are `K`-linearly independent. -/
private theorem linearIndependent_pow_of_isIntegral {K L : Type*} [Field K] [Field L]
    [Algebra K L] {x : L} (hx : IsIntegral K x) :
    LinearIndependent K (fun i : Fin (minpoly K x).natDegree ↦ x ^ (i : ℕ)) := by
  let pb := Algebra.adjoin.powerBasis' hx
  have hli := pb.basis.linearIndependent.map'
    (Subalgebra.val (Algebra.adjoin K ({x} : Set L))).toLinearMap
    (LinearMap.ker_eq_bot_of_injective Subtype.val_injective)
  have heq : (⇑(Subalgebra.val (Algebra.adjoin K ({x} : Set L))).toLinearMap ∘ ⇑pb.basis) =
      fun i : Fin (minpoly K x).natDegree ↦ x ^ (i : ℕ) := by
    ext i
    rw [Function.comp_apply, AlgHom.coe_toLinearMap, pb.basis_eq_pow]
    simp [pb]
  rwa [heq] at hli

end Helpers

section TowerSteps

/-- Unramified cyclotomic step `F = ℚ_[p](ζ_m)` with `1 ≤ m` and `¬ (p ∣ m)`:
every nonzero element of `F` has norm in `p^ℤ`, and every element of `F` of norm `≤ 1` is within
`(p : ℝ)⁻¹` of an element of `Subring.closure {ζ_m}`. -/
public theorem unramified_cyclotomic_step {p : ℕ} [Fact p.Prime] {m : ℕ}
    (hm : 1 ≤ m) (hpm : ¬ p ∣ m) {ζ : PadicAlgCl p} (hζ : IsPrimitiveRoot ζ m) :
    let F : IntermediateField ℚ_[p] (PadicAlgCl p) := IntermediateField.adjoin ℚ_[p] ({ζ} : Set _)
    (∀ y : F, y ≠ 0 → ∃ r : ℤ, ‖(y : PadicAlgCl p)‖ = (p : ℝ) ^ r) ∧
    (∀ y : F, ‖(y : PadicAlgCl p)‖ ≤ 1 →
      ∃ w₀ ∈ Subring.closure ({ζ} : Set (PadicAlgCl p)),
        ‖(y : PadicAlgCl p) - w₀‖ ≤ (p : ℝ)⁻¹) := by
  intro F
  let _ : NormedField F := SubfieldClass.toNormedField F.toSubfield
  have hnorm_algMap : ∀ x : ℚ_[p], ‖algebraMap ℚ_[p] F x‖ = ‖x‖ := fun x ↦
    PadicAlgCl.norm_extends p x
  let _ : IsUltrametricDist F :=
    { dist_triangle_max := fun x y z ↦
        IsUltrametricDist.dist_triangle_max (x : PadicAlgCl p) (y : PadicAlgCl p)
          (z : PadicAlgCl p) }
  let _ : NontriviallyNormedField F :=
    { toNormedField := SubfieldClass.toNormedField F.toSubfield
      non_trivial := by
        refine ⟨algebraMap ℚ_[p] F ((p : ℚ_[p])⁻¹), ?_⟩
        rw [hnorm_algMap, norm_inv, Padic.norm_p, inv_inv]
        exact_mod_cast (Fact.out : p.Prime).one_lt }
  let OF : ValuationSubring F := (NormedField.valuation (K := F)).valuationSubring
  have hmem_OF : ∀ {x : F}, x ∈ OF ↔ ‖x‖ ≤ 1 := fun {x} ↦ by
    change x ∈ (NormedField.valuation (K := F)).valuationSubring ↔ ‖x‖ ≤ 1
    rw [Valuation.mem_valuationSubring_iff, NormedField.valuation_apply]
    exact NNReal.coe_le_coe.symm
  have hisUnit_OF : ∀ {x : OF}, IsUnit x → ‖(x : F)‖ = 1 := by
    rintro x ⟨u, rfl⟩
    have h1 : ‖((u : OF) : F)‖ ≤ 1 := hmem_OF.mp u.val.property
    have h2 : ‖(((u⁻¹ : OFˣ) : OF) : F)‖ ≤ 1 := hmem_OF.mp u⁻¹.val.property
    have hmul : ‖((u : OF) : F)‖ * ‖(((u⁻¹ : OFˣ) : OF) : F)‖ = 1 := by
      rw [← norm_mul]
      have : ((u : OF) : F) * (((u⁻¹ : OFˣ) : OF) : F) = 1 := by
        exact_mod_cast congrArg Subtype.val u.mul_inv
      rw [this, norm_one]
    nlinarith [norm_nonneg ((u : OF) : F), norm_nonneg (((u⁻¹ : OFˣ) : OF) : F)]
  let ιZ : ℤ_[p] →+* OF :=
    { toFun := fun z ↦ ⟨algebraMap ℚ_[p] F (z : ℚ_[p]), hmem_OF.mpr (by
        rw [hnorm_algMap]
        exact z.property)⟩
      map_one' := by ext; simp
      map_mul' := fun _ _ ↦ by ext; simp
      map_zero' := by ext; simp
      map_add' := fun _ _ ↦ by ext; simp }
  have _ : IsLocalHom ιZ :=
    { map_nonunit := fun z hz ↦ by
        have hnorm1 : ‖(ιZ z : F)‖ = 1 := hisUnit_OF hz
        have hnormz : ‖(z : ℚ_[p])‖ = 1 := by
          change ‖algebraMap ℚ_[p] F (z : ℚ_[p])‖ = 1 at hnorm1
          rwa [hnorm_algMap] at hnorm1
        exact PadicInt.isUnit_iff.mpr hnormz }
  let k₀ := ResidueField ℤ_[p]
  let kF := ResidueField OF
  let φres : k₀ →+* kF := ResidueField.map ιZ
  let _ : Algebra k₀ kF := φres.toAlgebra
  have _ : CharP k₀ p :=
    (PadicInt.residueField (p := p)).toRingHom.charP
      (PadicInt.residueField (p := p)).injective p
  let ζF_elt : F := ⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ_[p] ζ⟩
  have hζ_norm1 : ‖ζ‖ = 1 := (hζ.isOfFinOrder (by omega)).norm_eq_one
  let ζF : OF := ⟨ζF_elt, hmem_OF.mpr hζ_norm1.le⟩
  have hζF_pow : ζF ^ m = 1 := by
    ext
    change ζ ^ m = 1
    exact hζ.pow_eq_one
  let ζbar : kF := residue OF ζF
  have hζbar_pow : ζbar ^ m = 1 := by rw [← map_pow, hζF_pow, map_one]
  have hm0 : m ≠ 0 := by omega
  have hint_bar : IsIntegral k₀ ζbar :=
    ⟨X ^ m - 1, by simpa using monic_X_pow_sub_C (1 : k₀) hm0, by simp [hζbar_pow]⟩
  let g₀ : k₀[X] := minpoly k₀ ζbar
  let d : ℕ := g₀.natDegree
  have hd_pos : 0 < d := minpoly.natDegree_pos hint_bar
  have hg₀_mon : g₀.Monic := minpoly.monic hint_bar
  have hg₀_irr : Irreducible g₀ := minpoly.irreducible hint_bar
  have hg₀_dvd : g₀ ∣ (X ^ m - 1 : k₀[X]) :=
    minpoly.dvd k₀ ζbar (by simp [hζbar_pow])
  obtain ⟨h₀, hh₀⟩ := hg₀_dvd
  have hh₀_mon : h₀.Monic :=
    hg₀_mon.of_mul_monic_left (hh₀ ▸ by simpa using monic_X_pow_sub_C (1 : k₀) hm0)
  have hsep : (X ^ m - 1 : k₀[X]).Separable := by
    simpa using Polynomial.separable_X_pow_sub_C' (F := k₀) p m (1 : k₀) hpm one_ne_zero
  have hnot_dvd : ¬ g₀ ∣ h₀ := by
    rintro ⟨q₀, hq₀⟩
    have hmul : g₀ * g₀ ∣ X ^ m - 1 := ⟨q₀, by rw [hh₀, hq₀, mul_assoc]⟩
    exact hg₀_irr.not_isUnit (hsep.squarefree g₀ hmul)
  have hcop₀ : IsCoprime g₀ h₀ := hg₀_irr.coprime_iff_not_dvd.mpr hnot_dvd
  have hp₀_map : (X ^ m - 1 : ℤ_[p][X]).map (Ideal.Quotient.mk (maximalIdeal ℤ_[p])) = g₀ * h₀ := by
    change (X ^ m - 1 : ℤ_[p][X]).map (residue ℤ_[p]) = g₀ * h₀
    simpa using hh₀
  obtain ⟨G, H, hG_mon, -, hGH, -, hG_map, hH_map⟩ :=
    (maximalIdeal ℤ_[p]).exists_monic_mul_eq
      (by simpa using monic_X_pow_sub_C (1 : ℤ_[p]) hm0) hg₀_mon hh₀_mon hcop₀ hp₀_map
  have hG_deg : G.natDegree = d := by
    have h1 := hG_mon.natDegree_map (Ideal.Quotient.mk (maximalIdeal ℤ_[p]))
    rw [hG_map] at h1
    exact h1.symm
  have hG_eval : Polynomial.eval₂ ιZ ζF G = 0 := by
    have hprod : Polynomial.eval₂ ιZ ζF G * Polynomial.eval₂ ιZ ζF H = 0 := by
      rw [← Polynomial.eval₂_mul, hGH]
      simp [hζF_pow]
    rcases mul_eq_zero.mp hprod with hG0 | hH0
    · exact hG0
    · exfalso
      have hresH : Polynomial.aeval ζbar h₀ = 0 := by
        have h1 : residue OF (Polynomial.eval₂ ιZ ζF H) = 0 := by rw [hH0, map_zero]
        have hcomp : (residue OF).comp ιZ = (algebraMap k₀ kF).comp (residue ℤ_[p]) := by
          ext z
          exact ResidueField.map_residue ιZ z
        rw [Polynomial.hom_eval₂, hcomp, ← Polynomial.eval₂_map] at h1
        change Polynomial.eval₂ (algebraMap k₀ kF) ζbar h₀ = 0
        rw [← hH_map]
        exact h1
      exact hnot_dvd (minpoly.dvd k₀ ζbar hresH)
  let GQ : ℚ_[p][X] := G.map (algebraMap ℤ_[p] ℚ_[p])
  have hGQ_mon : GQ.Monic := hG_mon.map _
  have hGQ_deg : GQ.natDegree = d := (hG_mon.natDegree_map _).trans hG_deg
  have hGQ_aeval : Polynomial.aeval ζF_elt GQ = 0 := by
    have hval := congrArg (Subtype.val : OF → F) hG_eval
    rw [ZeroMemClass.coe_zero] at hval
    have hsub : (Subtype.val : OF → F) = OF.subtype := rfl
    rw [hsub, Polynomial.hom_eval₂] at hval
    have hcomp : OF.subtype.comp ιZ = (algebraMap ℚ_[p] F).comp (algebraMap ℤ_[p] ℚ_[p]) := by
      ext z; rfl
    rw [hcomp, ← Polynomial.eval₂_map] at hval
    exact hval
  have hfin_le : Module.finrank ℚ_[p] F ≤ d := by
    have hint_F : IsIntegral ℚ_[p] ζF_elt := ⟨GQ, hGQ_mon, hGQ_aeval⟩
    have hdvd_min : minpoly ℚ_[p] ζF_elt ∣ GQ := minpoly.dvd ℚ_[p] ζF_elt hGQ_aeval
    have hdeg_le : (minpoly ℚ_[p] ζF_elt).natDegree ≤ d :=
      hGQ_deg ▸ Polynomial.natDegree_le_of_dvd hdvd_min hGQ_mon.ne_zero
    have hfr : Module.finrank ℚ_[p] ℚ_[p]⟮ζF_elt⟯ = (minpoly ℚ_[p] ζF_elt).natDegree :=
      IntermediateField.adjoin.finrank hint_F
    have heqF : (ℚ_[p]⟮ζF_elt⟯ : IntermediateField ℚ_[p] F) = ⊤ := by
      ext y
      simp only [IntermediateField.mem_top, iff_true]
      have hy : (y : PadicAlgCl p) ∈ F := y.property
      rw [IntermediateField.mem_adjoin_simple_iff] at hy ⊢
      obtain ⟨f, g, hfg⟩ := hy
      refine ⟨f, g, Subtype.ext ?_⟩
      change F.val y = F.val (Polynomial.aeval ζF_elt f / Polynomial.aeval ζF_elt g)
      rw [map_div₀, ← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply]
      exact hfg
    have hfr2 : Module.finrank ℚ_[p] F = Module.finrank ℚ_[p] ℚ_[p]⟮ζF_elt⟯ := by
      rw [heqF]
      exact (IntermediateField.topEquiv.toLinearEquiv).finrank_eq.symm
    omega
  -- Linear independence of `1, ζbar, ..., ζbar^(d-1)` over `k₀` yields supremum norm on `F`
  have hli_bar : LinearIndependent k₀ (fun i : Fin d ↦ ζbar ^ (i : ℕ)) :=
    linearIndependent_pow_of_isIntegral hint_bar
  have _ : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
  have hnorm_sum : ∀ c : Fin d → ℚ_[p],
      ‖∑ i : Fin d, c i • ζF_elt ^ (i : ℕ)‖ =
        Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖c i‖) := by
    intro c
    by_cases hc : ∀ i, c i = 0
    · simp [hc]
    · push Not at hc
      obtain ⟨i₀, _, hi₀_sup⟩ :=
        Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : Fin d ↦ ‖c i‖)
      have hci₀_pos : 0 < ‖c i₀‖ := by
        rcases hc with ⟨j, hj⟩
        exact lt_of_lt_of_le (norm_pos_iff.mpr hj)
          (hi₀_sup ▸ Finset.le_sup' (fun i : Fin d ↦ ‖c i‖) (Finset.mem_univ j))
      have hci₀ : c i₀ ≠ 0 := norm_pos_iff.mp hci₀_pos
      let fZ : Fin d → ℤ_[p] := fun i ↦
        ⟨c i / c i₀, by
          rw [PadicInt.mem_subring_iff, norm_div]
          exact div_le_one_of_le₀
            (hi₀_sup ▸ Finset.le_sup' (fun j : Fin d ↦ ‖c j‖) (Finset.mem_univ i)) hci₀_pos.le⟩
      let u : OF := ∑ i : Fin d, ιZ (fZ i) * ζF ^ (i : ℕ)
      have hsum_u : ∑ i : Fin d, c i • ζF_elt ^ (i : ℕ) = algebraMap ℚ_[p] F (c i₀) * (u : F) := by
        have huF : (u : F) = ∑ i : Fin d, algebraMap ℚ_[p] F (fZ i : ℚ_[p]) * ζF_elt ^ (i : ℕ) := by
          change OF.subtype u = _
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [ιZ, ζF]
        rw [huF, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Algebra.smul_def, ← mul_assoc, ← map_mul]
        congr 2
        exact (mul_div_cancel₀ (c i) hci₀).symm
      have hres_ne : residue OF u ≠ 0 := by
        intro h0
        have hlin : ∑ i : Fin d, residue ℤ_[p] (fZ i) • ζbar ^ (i : ℕ) = 0 := by
          rw [← h0, map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_mul, map_pow]
          rfl
        have hi₀_zero := (Fintype.linearIndependent_iff.mp hli_bar)
          (fun i ↦ residue ℤ_[p] (fZ i)) hlin i₀
        have hfZi₀ : fZ i₀ = 1 := Subtype.ext (div_self hci₀)
        rw [hfZi₀, map_one] at hi₀_zero
        exact one_ne_zero hi₀_zero
      have hu_norm1 : ‖(u : F)‖ = 1 :=
        hisUnit_OF ((IsLocalRing.residue_ne_zero_iff_isUnit u).mp hres_ne)
      rw [hsum_u, norm_mul, hu_norm1, mul_one, hnorm_algMap, hi₀_sup]
  have hli_Q : LinearIndependent ℚ_[p] (fun i : Fin d ↦ ζF_elt ^ (i : ℕ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hsup : Finset.univ.sup' Finset.univ_nonempty (fun j : Fin d ↦ ‖c j‖) = 0 := by
      rw [← hnorm_sum c, hc, norm_zero]
    have hle : ‖c i‖ ≤ 0 :=
      hsup ▸ Finset.le_sup' (fun j : Fin d ↦ ‖c j‖) (Finset.mem_univ i)
    exact norm_le_zero_iff.mp hle
  have _ : FiniteDimensional ℚ_[p] F :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral ζ)
  have hfr_eq : Module.finrank ℚ_[p] F = d :=
    le_antisymm hfin_le (by simpa using hli_Q.fintype_card_le_finrank)
  let bF : Module.Basis (Fin d) ℚ_[p] F :=
    basisOfLinearIndependentOfCardEqFinrank hli_Q (by simp [hfr_eq])
  have hbF_apply : ∀ i : Fin d, bF i = ζF_elt ^ (i : ℕ) := fun i ↦ by
    simp [bF, coe_basisOfLinearIndependentOfCardEqFinrank]
  refine ⟨fun y hy ↦ ?_, fun y hy1 ↦ ?_⟩
  · let c : Fin d → ℚ_[p] := bF.repr y
    have hy_sum : y = ∑ i : Fin d, c i • ζF_elt ^ (i : ℕ) := by
      conv_lhs => rw [← bF.sum_repr y]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hbF_apply]
    have hnorm_y : ‖(y : PadicAlgCl p)‖ =
        Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖c i‖) := by
      change ‖y‖ = _
      rw [hy_sum, hnorm_sum]
    obtain ⟨i₀, _, hi₀_eq⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : Fin d ↦ ‖c i‖)
    have hci₀_ne : c i₀ ≠ 0 := by
      intro h0
      have h0y : ‖(y : PadicAlgCl p)‖ = 0 := by rw [hnorm_y, hi₀_eq, h0, norm_zero]
      exact hy (Subtype.ext (norm_eq_zero.mp h0y))
    rw [hnorm_y, hi₀_eq]
    exact exists_zpow_eq_norm_padic hci₀_ne
  · let c : Fin d → ℚ_[p] := bF.repr y
    have hy_sum : y = ∑ i : Fin d, c i • ζF_elt ^ (i : ℕ) := by
      conv_lhs => rw [← bF.sum_repr y]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hbF_apply]
    have hnorm_y : ‖(y : PadicAlgCl p)‖ =
        Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖c i‖) := by
      change ‖y‖ = _
      rw [hy_sum, hnorm_sum]
    have hc_le1 : ∀ i : Fin d, ‖c i‖ ≤ 1 := fun i ↦
      (Finset.le_sup' (fun j : Fin d ↦ ‖c j‖) (Finset.mem_univ i)).trans (hnorm_y ▸ hy1)
    have happrox : ∀ i : Fin d, ∃ n : ℕ, ‖c i - (n : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ := fun i ↦ by
      obtain ⟨n, _, hn⟩ := exists_nat_lt_norm_sub_le_inv_p ⟨c i, hc_le1 i⟩
      exact ⟨n, hn⟩
    choose n hn using happrox
    let w₀ : PadicAlgCl p := ∑ i : Fin d, (n i : PadicAlgCl p) * ζ ^ (i : ℕ)
    have hw₀_mem : w₀ ∈ Subring.closure ({ζ} : Set (PadicAlgCl p)) :=
      sum_mem fun i _ ↦ mul_mem (natCast_mem _ (n i))
        (pow_mem (Subring.subset_closure (Set.mem_singleton ζ)) (i : ℕ))
    refine ⟨w₀, hw₀_mem, ?_⟩
    have hy_val : (y : PadicAlgCl p) =
        ∑ i : Fin d, algebraMap ℚ_[p] (PadicAlgCl p) (c i) * ζ ^ (i : ℕ) := by
      change F.toSubring.subtype y = _
      rw [hy_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Algebra.smul_def]
      rfl
    rw [hy_val, ← Finset.sum_sub_distrib]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ ↦ ?_
    have hterm : algebraMap ℚ_[p] (PadicAlgCl p) (c i) * ζ ^ (i : ℕ) -
        (n i : PadicAlgCl p) * ζ ^ (i : ℕ) =
        algebraMap ℚ_[p] (PadicAlgCl p) (c i - (n i : ℚ_[p])) * ζ ^ (i : ℕ) := by
      simp [sub_mul]
    rw [hterm, norm_mul, norm_pow, hζ_norm1, one_pow, mul_one]
    exact (PadicAlgCl.norm_extends p (c i - (n i : ℚ_[p]))).trans_le (hn i)

/-- For a primitive `p^(k+1)`-th root of unity `ζ` in `PadicAlgCl p`, the uniformizer `ζ - 1`
satisfies `‖ζ - 1‖ ^ (p ^ k * (p - 1)) = (p : ℝ)⁻¹`. -/
public theorem norm_sub_one_pow_eq_inv_prime {p : ℕ} [Fact p.Prime] (k : ℕ)
    {ζ : PadicAlgCl p} (hζ : IsPrimitiveRoot ζ (p ^ (k + 1))) :
    ‖ζ - 1‖ ^ (p ^ k * (p - 1)) = (p : ℝ)⁻¹ := by
  have hp_prime : p.Prime := Fact.out
  have he₀_tot : (p ^ (k + 1)).totient = p ^ k * (p - 1) := by
    rw [Nat.totient_prime_pow hp_prime (Nat.succ_pos k)]
    rfl
  have _ : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp_prime.ne_zero⟩
  have htot := hζ.norm_sub_one_pow_totient
  rw [he₀_tot, Polynomial.eval_one_cyclotomic_prime_pow k] at htot
  have hp_norm : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
    change ‖((p : ℚ_[p]) : PadicAlgCl p)‖ = (p : ℝ)⁻¹
    rw [PadicAlgCl.norm_extends, Padic.norm_p]
  rwa [hp_norm] at htot

/-- Full finite cyclotomic tower step `E = ℚ_[p](ζ_m, ζ_{p^(k+1)})` with `1 ≤ m`, `¬ (p ∣ m)`,
and `k : ℕ`:
1. Every nonzero `z ∈ E` satisfies `‖z‖ ^ (p ^ k * (p - 1)) = (p : ℝ) ^ r` for some `r : ℤ`;
2. Every `z ∈ E` with `‖z‖ ≤ 1` is within `(p : ℝ)⁻¹` of `Subring.closure {ζ_m, ζ_{p^(k+1)}}`,
   and within `< 1` of `Subring.closure {ζ_m}`. -/
public theorem full_cyclotomic_tower_step {p : ℕ} [Fact p.Prime] {m : ℕ} (hm : 1 ≤ m)
    (hpm : ¬ p ∣ m) (k : ℕ) {ζm ζp : PadicAlgCl p}
    (hζm : IsPrimitiveRoot ζm m) (hζp : IsPrimitiveRoot ζp (p ^ (k + 1))) :
    let E : IntermediateField ℚ_[p] (PadicAlgCl p) :=
      IntermediateField.adjoin ℚ_[p] ({ζm, ζp} : Set (PadicAlgCl p))
    (∀ z : E, z ≠ 0 →
      ∃ r : ℤ, ‖(z : PadicAlgCl p)‖ ^ (p ^ k * (p - 1)) = (p : ℝ) ^ r) ∧
    (∀ z : E, ‖(z : PadicAlgCl p)‖ ≤ 1 →
      (∃ w ∈ Subring.closure ({ζm, ζp} : Set (PadicAlgCl p)),
        ‖(z : PadicAlgCl p) - w‖ ≤ (p : ℝ)⁻¹) ∧
      (∃ w₀ ∈ Subring.closure ({ζm} : Set (PadicAlgCl p)),
        ‖(z : PadicAlgCl p) - w₀‖ < 1)) := by
  intro E
  have hp_prime : p.Prime := Fact.out
  have hp_gt1 : (1 : ℝ) < p := mod_cast hp_prime.one_lt
  obtain ⟨hF_norm, hF_approx⟩ := unramified_cyclotomic_step hm hpm hζm
  let F : IntermediateField ℚ_[p] (PadicAlgCl p) :=
    IntermediateField.adjoin ℚ_[p] ({ζm} : Set (PadicAlgCl p))
  let _ : NormedField F := SubfieldClass.toNormedField F.toSubfield
  let EF : IntermediateField F (PadicAlgCl p) :=
    IntermediateField.adjoin F ({ζp} : Set (PadicAlgCl p))
  have hE_eq_EF : ∀ x : PadicAlgCl p, x ∈ E ↔ x ∈ EF := by
    intro x
    constructor
    · intro hx
      have hle : E ≤ EF.restrictScalars ℚ_[p] := by
        rw [IntermediateField.adjoin_le_iff]
        intro u hu
        rcases Set.mem_insert_iff.mp hu with hu1 | hu2
        · rw [hu1]
          exact EF.algebraMap_mem ⟨ζm, IntermediateField.mem_adjoin_simple_self ℚ_[p] ζm⟩
        · rw [Set.mem_singleton_iff.mp hu2]
          exact IntermediateField.mem_adjoin_simple_self F ζp
      exact hle hx
    · intro hx
      let E_over_F : IntermediateField F (PadicAlgCl p) :=
        { E.toSubfield with
          algebraMap_mem' := fun y ↦ by
            have hle : F ≤ E := IntermediateField.adjoin_le_iff.mpr
              (Set.singleton_subset_iff.mpr
                (IntermediateField.subset_adjoin ℚ_[p] ({ζm, ζp} : Set _) (Or.inl rfl)))
            exact hle y.property }
      have hle : EF ≤ E_over_F := by
        rw [IntermediateField.adjoin_le_iff]
        intro u hu
        rw [Set.mem_singleton_iff.mp hu]
        exact IntermediateField.subset_adjoin ℚ_[p] ({ζm, ζp} : Set _) (Or.inr rfl)
      exact hle hx
  let e₀ : ℕ := p ^ k * (p - 1)
  have he₀_pos : 0 < e₀ := Nat.mul_pos (pow_pos hp_prime.pos k) (Nat.sub_pos_of_lt hp_prime.one_lt)
  have he₀_tot : (p ^ (k + 1)).totient = e₀ := by
    rw [Nat.totient_prime_pow hp_prime (Nat.succ_pos k)]
    rfl
  let π : PadicAlgCl p := ζp - 1
  have hπ_pow : ‖π‖ ^ e₀ = (p : ℝ)⁻¹ := norm_sub_one_pow_eq_inv_prime k hζp
  have hπ_pos : 0 < ‖π‖ := by
    by_contra! hle
    have h0 : ‖π‖ = 0 := le_antisymm hle (norm_nonneg _)
    rw [h0, zero_pow he₀_pos.ne'] at hπ_pow
    exact (inv_pos.mpr (by positivity : (0 : ℝ) < p)).ne hπ_pow
  have hπ_lt1 : ‖π‖ < 1 := by
    by_contra! hge
    have h1 : 1 ≤ ‖π‖ ^ e₀ := one_le_pow₀ hge
    rw [hπ_pow] at h1
    exact (inv_lt_one_of_one_lt₀ hp_gt1).not_ge h1
  let ζp_EF : EF := ⟨ζp, IntermediateField.mem_adjoin_simple_self F ζp⟩
  let π_EF : EF := ζp_EF - 1
  have hfin_EF_le : Module.finrank F EF ≤ e₀ := by
    let Pcyc : F[X] := Polynomial.cyclotomic (p ^ (k + 1)) F
    have hP_mon : Pcyc.Monic := Polynomial.cyclotomic.monic (p ^ (k + 1)) F
    have hP_deg : Pcyc.natDegree = e₀ := by
      rw [Polynomial.natDegree_cyclotomic, he₀_tot]
    have hP_aeval : Polynomial.aeval ζp_EF Pcyc = 0 := by
      ext
      change EF.val (Polynomial.aeval ζp_EF Pcyc) = 0
      rw [← Polynomial.aeval_algHom_apply]
      change Polynomial.aeval ζp (Polynomial.cyclotomic (p ^ (k + 1)) F) = 0
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
      exact (Polynomial.isRoot_cyclotomic_iff_charZero (pow_pos hp_prime.pos (k + 1))).mpr hζp
    have hint_EF : IsIntegral F ζp_EF := ⟨Pcyc, hP_mon, hP_aeval⟩
    have hdvd : minpoly F ζp_EF ∣ Pcyc := minpoly.dvd F ζp_EF hP_aeval
    have hdeg_le : (minpoly F ζp_EF).natDegree ≤ e₀ :=
      hP_deg ▸ Polynomial.natDegree_le_of_dvd hdvd hP_mon.ne_zero
    have hfr : Module.finrank F F⟮ζp_EF⟯ = (minpoly F ζp_EF).natDegree :=
      IntermediateField.adjoin.finrank hint_EF
    have heqEF : (F⟮ζp_EF⟯ : IntermediateField F EF) = ⊤ := by
      ext y
      simp only [IntermediateField.mem_top, iff_true]
      have hy : (y : PadicAlgCl p) ∈ EF := y.property
      rw [IntermediateField.mem_adjoin_simple_iff] at hy ⊢
      obtain ⟨f, g, hfg⟩ := hy
      refine ⟨f, g, Subtype.ext ?_⟩
      change EF.val y = EF.val (Polynomial.aeval ζp_EF f / Polynomial.aeval ζp_EF g)
      rw [map_div₀, ← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply]
      exact hfg
    have hfr2 : Module.finrank F EF = Module.finrank F F⟮ζp_EF⟯ := by
      rw [heqEF]
      exact (IntermediateField.topEquiv.toLinearEquiv).finrank_eq.symm
    omega
  have _ : Nonempty (Fin e₀) := ⟨⟨0, he₀_pos⟩⟩
  have hnorm_sum_EF : ∀ c : Fin e₀ → F,
      ‖∑ i : Fin e₀, (c i : PadicAlgCl p) * π ^ (i : ℕ)‖ =
        Finset.univ.sup' Finset.univ_nonempty
          (fun i ↦ ‖(c i : PadicAlgCl p)‖ * ‖π‖ ^ (i : ℕ)) := by
    intro c
    have hrewrite : (fun i : Fin e₀ ↦ ‖(c i : PadicAlgCl p)‖ * ‖π‖ ^ (i : ℕ)) =
        (fun i : Fin e₀ ↦ ‖(c i : PadicAlgCl p) * π ^ (i : ℕ)‖) := by
      ext i
      rw [norm_mul, norm_pow]
    rw [hrewrite]
    refine norm_sum_eq_sup_of_injOn_norm Finset.univ_nonempty ?_
    intro i _ j _ hfi hfj heq
    have hci : c i ≠ 0 := fun h0 ↦ hfi (by simp [h0])
    have hcj : c j ≠ 0 := fun h0 ↦ hfj (by simp [h0])
    obtain ⟨ri, hri⟩ := hF_norm (c i) hci
    obtain ⟨rj, hrj⟩ := hF_norm (c j) hcj
    have hpow := congrArg (· ^ e₀) heq
    rw [norm_mul, norm_pow, mul_pow, hri, ← zpow_natCast ((p : ℝ) ^ ri) e₀, ← zpow_mul,
      ← pow_mul, mul_comm (i : ℕ) e₀, pow_mul, hπ_pow, inv_pow, ← zpow_natCast (p : ℝ) (i : ℕ),
      ← zpow_neg, ← zpow_add₀ (by positivity : (p : ℝ) ≠ 0)] at hpow
    rw [norm_mul, norm_pow, mul_pow, hrj, ← zpow_natCast ((p : ℝ) ^ rj) e₀, ← zpow_mul,
      ← pow_mul, mul_comm (j : ℕ) e₀, pow_mul, hπ_pow, inv_pow, ← zpow_natCast (p : ℝ) (j : ℕ),
      ← zpow_neg, ← zpow_add₀ (by positivity : (p : ℝ) ≠ 0)] at hpow
    have hexp : ri * (e₀ : ℤ) + -(i : ℤ) = rj * (e₀ : ℤ) + -(j : ℤ) :=
      zpow_right_injective₀ (by positivity) hp_gt1.ne' hpow
    have hdiff : (j : ℤ) - (i : ℤ) = (rj - ri) * (e₀ : ℤ) := by linarith
    have h_eq_r : rj - ri = 0 := by
      by_contra hne_r
      have habs : (e₀ : ℤ) ≤ |(rj - ri) * (e₀ : ℤ)| := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ e₀)]
        exact le_mul_of_one_le_left (by positivity) (Int.one_le_abs hne_r)
      rw [← hdiff] at habs
      have hi_lt : (i : ℕ) < e₀ := i.isLt
      have hj_lt : (j : ℕ) < e₀ := j.isLt
      have habs_lt : |(j : ℤ) - (i : ℤ)| < (e₀ : ℤ) :=
        abs_sub_lt_iff.mpr ⟨by omega, by omega⟩
      exact habs_lt.not_ge habs
    have hij_z : (j : ℤ) - (i : ℤ) = 0 := by rw [hdiff, h_eq_r, zero_mul]
    ext
    omega
  have hli_EF : LinearIndependent F (fun i : Fin e₀ ↦ π_EF ^ (i : ℕ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hc_val : ∑ j : Fin e₀, (c j : PadicAlgCl p) * π ^ (j : ℕ) = 0 := by
      have h1 := congrArg (EF.toSubring.subtype) hc
      rw [map_zero, map_sum] at h1
      exact (Finset.sum_congr rfl fun j _ ↦ rfl).trans h1
    have hsup : Finset.univ.sup' Finset.univ_nonempty
        (fun j : Fin e₀ ↦ ‖(c j : PadicAlgCl p)‖ * ‖π‖ ^ (j : ℕ)) = 0 := by
      rw [← hnorm_sum_EF c, hc_val, norm_zero]
    have hle : ‖(c i : PadicAlgCl p)‖ * ‖π‖ ^ (i : ℕ) ≤ 0 :=
      hsup ▸ Finset.le_sup' (fun j : Fin e₀ ↦ ‖(c j : PadicAlgCl p)‖ * ‖π‖ ^ (j : ℕ))
        (Finset.mem_univ i)
    have hci0 : ‖(c i : PadicAlgCl p)‖ = 0 := by
      have hpos : 0 < ‖π‖ ^ (i : ℕ) := pow_pos hπ_pos _
      nlinarith [norm_nonneg (c i : PadicAlgCl p)]
    exact Subtype.ext (norm_eq_zero.mp hci0)
  have _ : FiniteDimensional F EF :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral ζp)
  have hfr_EF : Module.finrank F EF = e₀ :=
    le_antisymm hfin_EF_le (by simpa using hli_EF.fintype_card_le_finrank)
  let bEF : Module.Basis (Fin e₀) F EF :=
    basisOfLinearIndependentOfCardEqFinrank hli_EF (by simp [hfr_EF])
  have hbEF_apply : ∀ i : Fin e₀, bEF i = π_EF ^ (i : ℕ) := fun i ↦ by
    simp [bEF, coe_basisOfLinearIndependentOfCardEqFinrank]
  refine ⟨fun z hz ↦ ?_, fun z hz1 ↦ ?_⟩
  · let zEF : EF := ⟨(z : PadicAlgCl p), (hE_eq_EF z.val).mp z.property⟩
    let c : Fin e₀ → F := bEF.repr zEF
    have hz_val : (z : PadicAlgCl p) = ∑ i : Fin e₀, (c i : PadicAlgCl p) * π ^ (i : ℕ) := by
      have h1 := congrArg (EF.toSubring.subtype) (bEF.sum_repr zEF).symm
      rw [map_sum] at h1
      refine h1.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [hbEF_apply i]
      rfl
    obtain ⟨i₀, _, hi₀_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i : Fin e₀ ↦ ‖(c i : PadicAlgCl p)‖ * ‖π‖ ^ (i : ℕ))
    have hnorm_z : ‖(z : PadicAlgCl p)‖ = ‖(c i₀ : PadicAlgCl p)‖ * ‖π‖ ^ (i₀ : ℕ) := by
      rw [hz_val, hnorm_sum_EF c, hi₀_eq]
    have hci₀_ne : c i₀ ≠ 0 := by
      intro h0
      have hz0 : ‖(z : PadicAlgCl p)‖ = 0 := by simp [hnorm_z, h0]
      exact hz (Subtype.ext (norm_eq_zero.mp hz0))
    obtain ⟨r₀, hr₀⟩ := hF_norm (c i₀) hci₀_ne
    refine ⟨r₀ * (e₀ : ℤ) - (i₀ : ℤ), ?_⟩
    change ‖(z : PadicAlgCl p)‖ ^ e₀ = (p : ℝ) ^ (r₀ * (e₀ : ℤ) - (i₀ : ℤ))
    rw [hnorm_z, mul_pow, hr₀, ← zpow_natCast ((p : ℝ) ^ r₀) e₀, ← zpow_mul, ← pow_mul,
      mul_comm (i₀ : ℕ) e₀, pow_mul, hπ_pow, inv_pow, ← zpow_natCast (p : ℝ) (i₀ : ℕ),
      ← zpow_neg, ← zpow_add₀ (by positivity : (p : ℝ) ≠ 0), sub_eq_add_neg]
  · let zEF : EF := ⟨(z : PadicAlgCl p), (hE_eq_EF z.val).mp z.property⟩
    let c : Fin e₀ → F := bEF.repr zEF
    have hz_val : (z : PadicAlgCl p) = ∑ i : Fin e₀, (c i : PadicAlgCl p) * π ^ (i : ℕ) := by
      have h1 := congrArg (EF.toSubring.subtype) (bEF.sum_repr zEF).symm
      rw [map_sum] at h1
      refine h1.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [hbEF_apply i]
      rfl
    have hc_le1 : ∀ i : Fin e₀, ‖(c i : PadicAlgCl p)‖ ≤ 1 := by
      intro i
      by_cases hci : c i = 0
      · simp [hci]
      · obtain ⟨ri, hri⟩ := hF_norm (c i) hci
        have hterm_le : ‖(c i : PadicAlgCl p)‖ * ‖π‖ ^ (i : ℕ) ≤ 1 := by
          have hle := Finset.le_sup'
            (fun j : Fin e₀ ↦ ‖(c j : PadicAlgCl p)‖ * ‖π‖ ^ (j : ℕ)) (Finset.mem_univ i)
          rw [← hnorm_sum_EF c, ← hz_val] at hle
          exact hle.trans hz1
        have hπ_gt : (p : ℝ)⁻¹ < ‖π‖ ^ (i : ℕ) := by
          rw [← hπ_pow]
          exact pow_lt_pow_right_of_lt_one₀ hπ_pos hπ_lt1 i.isLt
        have hci_pos : 0 < ‖(c i : PadicAlgCl p)‖ :=
          norm_pos_iff.mpr (fun h0 ↦ hci (Subtype.ext h0))
        have hci_lt_p : (p : ℝ) ^ ri < (p : ℝ) ^ (1 : ℤ) := by
          rw [zpow_one, ← hri]
          have hmul_lt : ‖(c i : PadicAlgCl p)‖ * (p : ℝ)⁻¹ < 1 :=
            lt_of_lt_of_le (mul_lt_mul_of_pos_left hπ_gt hci_pos) hterm_le
          have hmul2 := mul_lt_mul_of_pos_right hmul_lt (by positivity : (0 : ℝ) < p)
          rwa [mul_assoc, inv_mul_cancel₀ (by positivity : (p : ℝ) ≠ 0), mul_one,
            one_mul] at hmul2
        have hri_le0 : ri ≤ 0 := by
          have hlt1 : ri < 1 := (zpow_lt_zpow_iff_right₀ hp_gt1).mp hci_lt_p
          omega
        rw [hri]
        exact zpow_le_one_of_nonpos₀ hp_gt1.le hri_le0
    choose w_i hw_i_mem hw_i_dist using fun i : Fin e₀ ↦ hF_approx (c i) (hc_le1 i)
    refine ⟨?_, ?_⟩
    · let w : PadicAlgCl p := ∑ i : Fin e₀, w_i i * π ^ (i : ℕ)
      have hw_mem : w ∈ Subring.closure ({ζm, ζp} : Set (PadicAlgCl p)) := by
        refine sum_mem fun i _ ↦ mul_mem ?_ ?_
        · exact Subring.closure_mono (Set.singleton_subset_iff.mpr (Or.inl rfl)) (hw_i_mem i)
        · refine pow_mem ?_ (i : ℕ)
          exact sub_mem (Subring.subset_closure (Or.inr rfl)) (one_mem _)
      refine ⟨w, hw_mem, ?_⟩
      rw [hz_val, ← Finset.sum_sub_distrib]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ ↦ ?_
      rw [← sub_mul, norm_mul, norm_pow]
      calc
        ‖(c i : PadicAlgCl p) - w_i i‖ * ‖π‖ ^ (i : ℕ)
            ≤ (p : ℝ)⁻¹ * 1 := by
              gcongr
              · exact hw_i_dist i
              · exact pow_le_one₀ hπ_pos.le hπ_lt1.le
        _ = (p : ℝ)⁻¹ := mul_one _
    · refine ⟨w_i ⟨0, he₀_pos⟩, hw_i_mem ⟨0, he₀_pos⟩, ?_⟩
      rw [hz_val]
      have hsplit : (∑ i : Fin e₀, (c i : PadicAlgCl p) * π ^ (i : ℕ)) - w_i ⟨0, he₀_pos⟩ =
          ((c ⟨0, he₀_pos⟩ : PadicAlgCl p) - w_i ⟨0, he₀_pos⟩) +
            ∑ i ∈ Finset.univ.erase (⟨0, he₀_pos⟩ : Fin e₀),
              (c i : PadicAlgCl p) * π ^ (i : ℕ) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, he₀_pos⟩ : Fin e₀))]
        simp [pow_zero]
      rw [hsplit]
      refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
      · exact (hw_i_dist ⟨0, he₀_pos⟩).trans_lt (inv_lt_one_of_one_lt₀ hp_gt1)
      · rcases (Finset.univ.erase (⟨0, he₀_pos⟩ : Fin e₀)).eq_empty_or_nonempty with hemp | hne
        · rw [hemp, Finset.sum_empty, norm_zero]
          exact zero_lt_one
        · refine lt_of_le_of_lt
            (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hπ_pos.le ?_) hπ_lt1
          intro i hi
          have hi0 : (1 : ℕ) ≤ (i : ℕ) := by
            have hne0 : i ≠ ⟨0, he₀_pos⟩ := Finset.ne_of_mem_erase hi
            have : (i : ℕ) ≠ 0 := fun h ↦ hne0 (Fin.ext h)
            omega
          rw [norm_mul, norm_pow]
          calc
            ‖(c i : PadicAlgCl p)‖ * ‖π‖ ^ (i : ℕ)
                ≤ 1 * ‖π‖ ^ 1 :=
                  mul_le_mul (hc_le1 i) (pow_le_pow_of_le_one hπ_pos.le hπ_lt1.le hi0)
                    (pow_nonneg hπ_pos.le _) zero_le_one
            _ = ‖π‖ := by simp

end TowerSteps

section AlgebraicCyclotomic

/-- The algebraic cyclotomic subfield `ℚ_[p](μ_∞)` inside `PadicAlgCl p`, generated over `ℚ_[p]`
by all roots of unity in `PadicAlgCl p`. -/
@[expose]
public def PadicCyclotomicAlg (p : ℕ) [Fact p.Prime] :
    IntermediateField ℚ_[p] (PadicAlgCl p) :=
  IntermediateField.adjoin ℚ_[p] {ζ : PadicAlgCl p | ∃ n : ℕ, 0 < n ∧ ζ ^ n = 1}

/-- Every element of `PadicCyclotomicAlg p` lies in a two-generator cyclotomic tower
`ℚ_[p](ζ_m, ζ_{p^(k+1)})` with `1 ≤ m` and `¬ (p ∣ m)`. -/
public theorem exists_tower_of_mem_padicCyclotomicAlg {p : ℕ} [Fact p.Prime]
    (x : PadicCyclotomicAlg p) :
    ∃ (m k : ℕ) (ζm ζp : PadicAlgCl p),
      1 ≤ m ∧ ¬ p ∣ m ∧ IsPrimitiveRoot ζm m ∧ IsPrimitiveRoot ζp (p ^ (k + 1)) ∧
      (x : PadicAlgCl p) ∈ IntermediateField.adjoin ℚ_[p] ({ζm, ζp} : Set (PadicAlgCl p)) := by
  have hp_prime : p.Prime := Fact.out
  let S : Set (PadicAlgCl p) :=
    {u | ∃ (m k : ℕ) (ζm ζp : PadicAlgCl p),
      1 ≤ m ∧ ¬ p ∣ m ∧ IsPrimitiveRoot ζm m ∧ IsPrimitiveRoot ζp (p ^ (k + 1)) ∧
      u ∈ IntermediateField.adjoin ℚ_[p] ({ζm, ζp} : Set (PadicAlgCl p))}
  have hbase : ∀ r : ℚ_[p], algebraMap ℚ_[p] (PadicAlgCl p) r ∈ S := by
    intro r
    obtain ⟨ζp, hζp⟩ := exists_isPrimitiveRoot_padicAlgCl p hp_prime.pos
    refine ⟨1, 0, 1, ζp, le_rfl, hp_prime.not_dvd_one, IsPrimitiveRoot.one, by simpa using hζp,
      (IntermediateField.adjoin ℚ_[p] _).algebraMap_mem r⟩
  have hmerge : ∀ {u₁ u₂ : PadicAlgCl p}, u₁ ∈ S → u₂ ∈ S →
      ∃ (m k : ℕ) (ζm ζp : PadicAlgCl p),
        1 ≤ m ∧ ¬ p ∣ m ∧ IsPrimitiveRoot ζm m ∧ IsPrimitiveRoot ζp (p ^ (k + 1)) ∧
        u₁ ∈ IntermediateField.adjoin ℚ_[p] ({ζm, ζp} : Set (PadicAlgCl p)) ∧
        u₂ ∈ IntermediateField.adjoin ℚ_[p] ({ζm, ζp} : Set (PadicAlgCl p)) := by
    rintro u₁ u₂ ⟨m₁, k₁, ζm₁, ζp₁, hm₁, hpm₁, hζm₁, hζp₁, hu₁⟩
      ⟨m₂, k₂, ζm₂, ζp₂, hm₂, hpm₂, hζm₂, hζp₂, hu₂⟩
    let m := m₁ * m₂
    let k := k₁ + k₂ + 1
    have hm : 1 ≤ m := Nat.mul_pos hm₁ hm₂
    have _ : NeZero m := ⟨by omega⟩
    have _ : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp_prime.ne_zero⟩
    have hpm : ¬ p ∣ m := fun hdvd ↦ (hp_prime.dvd_mul.mp hdvd).elim hpm₁ hpm₂
    obtain ⟨ζm, hζm⟩ := exists_isPrimitiveRoot_padicAlgCl p hm
    obtain ⟨ζp, hζp⟩ := exists_isPrimitiveRoot_padicAlgCl p (pow_pos hp_prime.pos (k + 1))
    let E := IntermediateField.adjoin ℚ_[p] ({ζm, ζp} : Set (PadicAlgCl p))
    have hsub1 : IntermediateField.adjoin ℚ_[p] ({ζm₁, ζp₁} : Set (PadicAlgCl p)) ≤ E := by
      rw [IntermediateField.adjoin_le_iff]
      intro w hw
      rcases Set.mem_insert_iff.mp hw with hw1 | hw2
      · rw [hw1]
        have hw_pow : ζm₁ ^ m = 1 := by
          dsimp only [m]
          rw [pow_mul, hζm₁.pow_eq_one, one_pow]
        obtain ⟨j, _, hpow_eq⟩ := hζm.eq_pow_of_pow_eq_one hw_pow
        rw [← hpow_eq]
        exact pow_mem (IntermediateField.subset_adjoin _ _ (Or.inl rfl)) j
      · rw [Set.mem_singleton_iff.mp hw2]
        have hk1 : k₁ + 1 ≤ k + 1 := by omega
        have hw_pow : ζp₁ ^ (p ^ (k + 1)) = 1 := by
          obtain ⟨d, hd⟩ := pow_dvd_pow p hk1
          rw [hd, pow_mul, hζp₁.pow_eq_one, one_pow]
        obtain ⟨j, _, hpow_eq⟩ := hζp.eq_pow_of_pow_eq_one hw_pow
        rw [← hpow_eq]
        exact pow_mem (IntermediateField.subset_adjoin _ _ (Or.inr rfl)) j
    have hsub2 : IntermediateField.adjoin ℚ_[p] ({ζm₂, ζp₂} : Set (PadicAlgCl p)) ≤ E := by
      rw [IntermediateField.adjoin_le_iff]
      intro w hw
      rcases Set.mem_insert_iff.mp hw with hw1 | hw2
      · rw [hw1]
        have hw_pow : ζm₂ ^ m = 1 := by
          dsimp only [m]
          rw [mul_comm m₁ m₂, pow_mul, hζm₂.pow_eq_one, one_pow]
        obtain ⟨j, _, hpow_eq⟩ := hζm.eq_pow_of_pow_eq_one hw_pow
        rw [← hpow_eq]
        exact pow_mem (IntermediateField.subset_adjoin _ _ (Or.inl rfl)) j
      · rw [Set.mem_singleton_iff.mp hw2]
        have hk2 : k₂ + 1 ≤ k + 1 := by omega
        have hw_pow : ζp₂ ^ (p ^ (k + 1)) = 1 := by
          obtain ⟨d, hd⟩ := pow_dvd_pow p hk2
          rw [hd, pow_mul, hζp₂.pow_eq_one, one_pow]
        obtain ⟨j, _, hpow_eq⟩ := hζp.eq_pow_of_pow_eq_one hw_pow
        rw [← hpow_eq]
        exact pow_mem (IntermediateField.subset_adjoin _ _ (Or.inr rfl)) j
    exact ⟨m, k, ζm, ζp, hm, hpm, hζm, hζp, hsub1 hu₁, hsub2 hu₂⟩
  let SF : Subfield (PadicAlgCl p) :=
    { carrier := S
      zero_mem' := by simpa using hbase 0
      one_mem' := by simpa using hbase 1
      add_mem' := fun ha hb ↦ by
        obtain ⟨m, k, ζm, ζp, hm, hpm, hζm, hζp, ha', hb'⟩ := hmerge ha hb
        exact ⟨m, k, ζm, ζp, hm, hpm, hζm, hζp, add_mem ha' hb'⟩
      neg_mem' := by
        rintro a ⟨m, k, ζm, ζp, hm, hpm, hζm, hζp, ha⟩
        exact ⟨m, k, ζm, ζp, hm, hpm, hζm, hζp, neg_mem ha⟩
      mul_mem' := fun ha hb ↦ by
        obtain ⟨m, k, ζm, ζp, hm, hpm, hζm, hζp, ha', hb'⟩ := hmerge ha hb
        exact ⟨m, k, ζm, ζp, hm, hpm, hζm, hζp, mul_mem ha' hb'⟩
      inv_mem' := by
        rintro a ⟨m, k, ζm, ζp, hm, hpm, hζm, hζp, ha⟩
        exact ⟨m, k, ζm, ζp, hm, hpm, hζm, hζp, inv_mem ha⟩ }
  let IF : IntermediateField ℚ_[p] (PadicAlgCl p) :=
    { SF with algebraMap_mem' := hbase }
  have hle : PadicCyclotomicAlg p ≤ IF := by
    rw [PadicCyclotomicAlg, IntermediateField.adjoin_le_iff]
    rintro ζ ⟨n, hn, hζ_pow⟩
    let N := n * p
    have hN_pos : 0 < N := Nat.mul_pos hn hp_prime.pos
    let e := N.factorization p
    have he_pos : 1 ≤ e :=
      (hp_prime.dvd_iff_one_le_factorization hN_pos.ne').mp (dvd_mul_left p n)
    let k := e - 1
    have hk_eq : k + 1 = e := by omega
    let m := ordCompl[p] N
    have hm_pos : 1 ≤ m := Nat.ordCompl_pos p hN_pos.ne'
    have hpm : ¬ p ∣ m := Nat.not_dvd_ordCompl hp_prime hN_pos.ne'
    have hN_fac : p ^ (k + 1) * m = N := by
      rw [hk_eq]
      exact Nat.ordProj_mul_ordCompl_eq_self N p
    let qpow := p ^ (k + 1)
    have _ : NeZero m := ⟨by omega⟩
    have _ : NeZero qpow := ⟨pow_ne_zero _ hp_prime.ne_zero⟩
    obtain ⟨ζm, hζm⟩ := exists_isPrimitiveRoot_padicAlgCl p hm_pos
    obtain ⟨ζp, hζp⟩ := exists_isPrimitiveRoot_padicAlgCl p (pow_pos hp_prime.pos (k + 1))
    have hcop : Nat.Coprime m qpow :=
      (hp_prime.coprime_iff_not_dvd.mpr hpm).symm.pow_right (k + 1)
    have hbez : (1 : ℤ) = (m : ℤ) * Nat.gcdA m qpow + (qpow : ℤ) * Nat.gcdB m qpow := by
      have hgcd := Nat.gcd_eq_gcd_ab m qpow
      rwa [hcop.gcd_eq_one, Nat.cast_one] at hgcd
    have hζ_N : ζ ^ (m * qpow) = 1 := by
      rw [mul_comm m, hN_fac]
      change ζ ^ (n * p) = 1
      rw [pow_mul, hζ_pow, one_pow]
    have hζ_ne0 : ζ ≠ 0 := by
      intro h0
      rw [h0, zero_pow (Nat.mul_pos hm_pos (pow_pos hp_prime.pos _)).ne'] at hζ_N
      exact zero_ne_one hζ_N
    let u₁ : PadicAlgCl p := (ζ ^ qpow) ^ (Nat.gcdB m qpow)
    let u₂ : PadicAlgCl p := (ζ ^ m) ^ (Nat.gcdA m qpow)
    have hu₁_pow : u₁ ^ m = 1 := by
      dsimp only [u₁]
      rw [← zpow_natCast, ← zpow_mul, mul_comm (Nat.gcdB m qpow) (m : ℤ), zpow_mul,
        zpow_natCast, ← pow_mul, mul_comm qpow m, hζ_N, one_zpow]
    have hu₂_pow : u₂ ^ qpow = 1 := by
      dsimp only [u₂]
      rw [← zpow_natCast, ← zpow_mul, mul_comm (Nat.gcdA m qpow) (qpow : ℤ), zpow_mul,
        zpow_natCast, ← pow_mul, hζ_N, one_zpow]
    have hprod_eq : ζ = u₂ * u₁ := by
      have h1 : ζ = ζ ^ (1 : ℤ) := (zpow_one ζ).symm
      conv_lhs => rw [h1, hbez, zpow_add₀ hζ_ne0]
      dsimp only [u₁, u₂]
      rw [← zpow_natCast ζ m, ← zpow_mul, ← zpow_natCast ζ qpow, ← zpow_mul]
    obtain ⟨j₁, _, hj₁⟩ := hζm.eq_pow_of_pow_eq_one hu₁_pow
    obtain ⟨j₂, _, hj₂⟩ := hζp.eq_pow_of_pow_eq_one hu₂_pow
    refine ⟨m, k, ζm, ζp, hm_pos, hpm, hζm, hζp, ?_⟩
    rw [hprod_eq, ← hj₂, ← hj₁]
    exact mul_mem
      (pow_mem (IntermediateField.subset_adjoin _ _ (Or.inr rfl)) j₂)
      (pow_mem (IntermediateField.subset_adjoin _ _ (Or.inl rfl)) j₁)
  exact hle x.property

end AlgebraicCyclotomic

end PerfectoidField
