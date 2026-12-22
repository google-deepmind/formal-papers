module

public import PaperLib.NumericalAnalysis.SphericalDesign.SharpConfiguration

import PaperLib.Analysis.OrthogonalPolynomials.DiscreteChristoffel
import PaperLib.Geometry.SpherePacking.GegenbauerDelsarte
import PaperLib.NumericalAnalysis.Interpolation.HermiteNewton
import PaperLib.NumericalAnalysis.SphericalDesign.HermiteInterpolation
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Universal Optimality of Sharp Spherical Configurations

Proves the Cohn–Kumar linear programming positivity theorems for Hermite interpolants of
completely monotone potentials on $(0, 4]$ at the pairwise inner products of a sharp spherical
configuration on $S^d$, establishes the $m = 1$ base case and hypothesis-sharpness counterexamples,
and deduces universal optimality and equality rigidity under standard Lean axioms:

1. **Unconditional $m = 1$ base case and sharpness counterexamples**:
   `Quadrature.hermiteInterp_sphericalGegenbauerCoeff_nonneg_one` and
   `Quadrature.cohn_kumar_sharp_eq_iff_one` establish Hermite Gegenbauer nonnegativity and strict
   equality rigidity directly for $m = 1$;
   `Quadrature.exists_neg_gegenbauerCoeff_hermiteInterp_not_completelyMonotone` and
   `Quadrature.exists_zero_gegenbauerCoeff_hermiteInterp_one_of_strict` demonstrate sharpness of
   complete monotonicity and of the $m \ge 2$ condition for strict positivity.
2. **Cohn–Kumar Hermite Gegenbauer positivity theorems and universal optimality**:
   `Quadrature.hermiteInterp_sphericalGegenbauerCoeff_nonneg_of_isSharpConfiguration` and
   `Quadrature.hermiteInterp_sphericalGegenbauerCoeff_pos_of_isSharpConfiguration` prove the
   Cohn–Kumar (2007) positivity theorems for the Gegenbauer expansion of the Hermite interpolant via
   Gauss–Radau spherical quadrature, discrete Christoffel kernel positivity of partial nodal
   products, Gegenbauer linearization positivity, and iterated Rolle positivity of two-pass Newton
   divided differences, yielding `Quadrature.cohn_kumar_sharp_hermite_energy_le`,
   `Quadrature.cohn_kumar_sharp_universal_optimality`, and `Quadrature.cohn_kumar_sharp_eq_iff`.

## Main results

* `Quadrature.hermiteInterp_sphericalGegenbauerCoeff_nonneg_one`,
  `Quadrature.cohn_kumar_sharp_eq_iff_one`
* `Quadrature.exists_neg_gegenbauerCoeff_hermiteInterp_not_completelyMonotone`,
  `Quadrature.exists_zero_gegenbauerCoeff_hermiteInterp_one_of_strict`
* `Quadrature.hermiteInterp_sphericalGegenbauerCoeff_nonneg_of_isSharpConfiguration`,
  `Quadrature.hermiteInterp_sphericalGegenbauerCoeff_pos_of_isSharpConfiguration`
* `Quadrature.cohn_kumar_sharp_hermite_energy_le`,
  `Quadrature.cohn_kumar_sharp_universal_optimality`, `Quadrature.cohn_kumar_sharp_eq_iff`

## References

* H. Cohn and A. Kumar, *Universally optimal distribution of points on spheres*, J. Amer. Math.
  Soc. **20** (2007), no. 1, 99–148, Theorem 1.1, Theorem 3.1, and Sections 3–5.
* Sergiy Borodachov, *Min-Max Polarization for Certain Classes of Sharp Configurations on the
  Sphere*, arXiv:2203.13756 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset Filter MeasureTheory Metric PaperLib Polynomial Set TauCeti
open scoped RealInnerProductSpace Topology

attribute [local instance 10] Classical.propDecidable

namespace Quadrature

/-! ### 1. Unconditional $m = 1$ Base Case and Sharpness Counterexamples -/

private lemma inner_mem_Ico_of_ne {d : ℕ} {u v : UnitSphere d} (huv : u ≠ v) :
    ⟪(u : EuclideanSpace ℝ (Fin (d + 1))), (v : EuclideanSpace ℝ (Fin (d + 1)))⟫ ∈
      Set.Ico (-1 : ℝ) 1 := by
  have hne : (u : EuclideanSpace ℝ (Fin (d + 1))) ≠ (v : EuclideanSpace ℝ (Fin (d + 1))) :=
    fun h ↦ huv (Subtype.ext h)
  have hsub : 0 < ‖(u : EuclideanSpace ℝ (Fin (d + 1))) -
      (v : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hadd : 0 ≤ ‖(u : EuclideanSpace ℝ (Fin (d + 1))) +
      (v : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, mem_sphere_zero_iff_norm.mp u.property, mem_sphere_zero_iff_norm.mp
      v.property] at hsub
  rw [norm_add_sq_real, mem_sphere_zero_iff_norm.mp u.property, mem_sphere_zero_iff_norm.mp
      v.property] at hadd
  exact ⟨by linarith, by linarith⟩

private lemma pairInnerProducts_nonempty_of_isSharpConfiguration {d m N : ℕ} (hm : 1 ≤ m)
    {x : Fin N → UnitSphere d} (hx : IsSharpConfiguration d m x) :
    (pairInnerProducts x).Nonempty :=
  Finset.card_pos.mp (by rw [hx.card_pairInnerProducts]; omega)

private lemma pairInnerProducts_subset_Ico {d N : ℕ} (x : Fin N → UnitSphere d) :
    (pairInnerProducts x : Set ℝ) ⊆ Set.Ico (-1 : ℝ) 1 := fun _ ht ↦
  mem_Ico_of_mem_pairInnerProducts (Finset.mem_coe.mp ht)

/-- **Unconditional $m = 1$ Hermite Gegenbauer Nonnegativity (Standard Lean Axioms)**: for
$d \ge 1$, any $1$-sharp configuration $x$ on $S^d$, and any completely monotone potential $f$ on
$(0, 4]$, any polynomial $p$ of degree $\le 1$ matching the within-derivative of
$t \mapsto f(2 - 2t)$ on `pairInnerProducts x` satisfies $c_1(p) \ge 0$. -/
theorem hermiteInterp_sphericalGegenbauerCoeff_nonneg_one {d N : ℕ} (hd : 1 ≤ d)
    {x : Fin N → UnitSphere d} (hx : IsSharpConfiguration d 1 x) {f : ℝ → ℝ}
    (hf : TauCeti.CompletelyMonotoneOn f (Set.Ioc 0 4)) {p : ℝ[X]}
    (hp_deg : p.natDegree ≤ 1)
    (hp_deriv : ∀ t ∈ pairInnerProducts x,
      (Polynomial.derivative p).eval t =
        derivWithin (fun u ↦ f (2 - 2 * u)) (Set.Ico (-1) 1) t) :
    0 ≤ Polynomial.sphericalGegenbauerCoeff (d + 1) p 1 := by
  obtain ⟨t₁, ht₁_eq⟩ := Finset.card_eq_one.mp hx.card_pairInnerProducts
  have ht₁_mem : t₁ ∈ pairInnerProducts x := ht₁_eq ▸ Finset.mem_singleton_self t₁
  have ht₁_ico : t₁ ∈ Set.Ico (-1 : ℝ) 1 := mem_Ico_of_mem_pairInnerProducts ht₁_mem
  let a₀ : ℝ := p.coeff 0
  let a₁ : ℝ := p.coeff 1
  have hp_expand : p = Polynomial.C a₀ + Polynomial.C a₁ * Polynomial.X := by
    ext k
    rcases k with _ | _ | k
    · simp [a₀]
    · simp [a₁]
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < k + 2)]
  have hp_lin : p = Polynomial.C a₀ * Polynomial.sphericalGegenbauerPoly ℝ (d + 1) 0 +
      Polynomial.C a₁ * Polynomial.sphericalGegenbauerPoly ℝ (d + 1) 1 := by
    rw [Polynomial.sphericalGegenbauerPoly_zero, Polynomial.sphericalGegenbauerPoly_one, mul_one]
    exact hp_expand
  have hp_sum : p = ∑ k ∈ Finset.range (1 + 1),
      Polynomial.C (if k = 0 then a₀ else a₁) *
        Polynomial.sphericalGegenbauerPoly ℝ (d + 1) k := by
    rw [hp_lin, Finset.sum_range_succ, Finset.sum_range_one]
    simp
  have hc1 : Polynomial.sphericalGegenbauerCoeff (d + 1) p 1 = a₁ :=
    Polynomial.sphericalGegenbauerCoeff_unique (by omega) hp_sum le_rfl
  have ha1_eq : a₁ = (Polynomial.derivative p).eval t₁ := by
    have hderiv : Polynomial.derivative p = Polynomial.C a₁ := by
      conv_lhs => rw [hp_expand]
      simp [a₀, a₁]
    rw [hderiv, Polynomial.eval_C]
  rw [hc1, ha1_eq, hp_deriv t₁ ht₁_mem]
  exact NumericalAnalysis.derivWithin_chordal_nonneg hf ht₁_ico

/-- **Unconditional $m = 1$ Equality Rigidity (Standard Lean Axioms)**: for $d \ge 1$, a $1$-sharp
configuration $x$ on $S^d$, an injective $N$-point configuration $y$ on $S^d$, and a strictly
completely monotone potential $f$ on $(0, 4]$, $E_f(y) = E_f(x)$ holds if and only if $y$ is
$1$-sharp and realizes the same pairwise inner products as $x$. -/
theorem cohn_kumar_sharp_eq_iff_one {d N : ℕ} (hd : 1 ≤ d)
    {x y : Fin N → UnitSphere d} (hx : IsSharpConfiguration d 1 x) (hy : Function.Injective y)
    {f : ℝ → ℝ} (hf : TauCeti.CompletelyMonotoneOn f (Set.Ioc 0 4))
    (hf_strict : ∀ n : ℕ, ∀ r ∈ Set.Ioo (0 : ℝ) 4, 0 < (-1) ^ n * iteratedDeriv n f r) :
    pairChordalEnergy f y = pairChordalEnergy f x ↔
      IsSharpConfiguration d 1 y ∧ pairInnerProducts y = pairInnerProducts x := by
  obtain ⟨hd1_neg, hsanti_f, htan⟩ :=
    NumericalAnalysis.deriv_props_strict_completelyMonotoneOn_Ioc hf hf_strict
  obtain ⟨t₁, ht₁_eq⟩ := Finset.card_eq_one.mp hx.card_pairInnerProducts
  have ht₁_mem : t₁ ∈ Set.Ico (-1 : ℝ) 1 :=
    mem_Ico_of_mem_pairInnerProducts (ht₁_eq ▸ Finset.mem_singleton_self t₁)
  set r₁ : ℝ := 2 - 2 * t₁
  have hr₁_mem : r₁ ∈ Set.Ioc (0 : ℝ) 4 := ⟨by linarith [ht₁_mem.2], by linarith [ht₁_mem.1]⟩
  have hx_inner : ∀ ij ∈ (Finset.univ : Finset (Fin N)).offDiag,
      ⟪(x ij.1 : EuclideanSpace ℝ (Fin (d + 1))),
        (x ij.2 : EuclideanSpace ℝ (Fin (d + 1)))⟫ = t₁ := fun ij hij ↦ by
    have hne : ij.1 ≠ ij.2 := (Finset.mem_offDiag.mp hij).2.2
    have hmem : ⟪(x ij.1).val, (x ij.2).val⟫ ∈ pairInnerProducts x :=
      mem_pairInnerProducts_iff.mpr ⟨ij.1, ij.2, hne, hx.injective.ne hne, rfl⟩
    rwa [ht₁_eq, Finset.mem_singleton] at hmem
  have hN2 : 2 ≤ N := by
    obtain ⟨i, j, hij, _⟩ :=
      mem_pairInnerProducts_iff.mp (ht₁_eq ▸ Finset.mem_singleton_self t₁)
    have h1 : 1 ≤ N := hx.one_le_card
    by_contra hlt
    have hN1 : N = 1 := by omega
    have hi0 : i.val = 0 := by omega
    have hj0 : j.val = 0 := by omega
    exact hij (Fin.ext (hi0.trans hj0.symm))
  constructor
  · intro heq
    have hy_inner : ∀ ij ∈ (Finset.univ : Finset (Fin N)).offDiag,
        ⟪(y ij.1 : EuclideanSpace ℝ (Fin (d + 1))),
          (y ij.2 : EuclideanSpace ℝ (Fin (d + 1)))⟫ = t₁ := by
      by_cases hr₁4 : r₁ = 4
      · have hle : ∀ ij ∈ (Finset.univ : Finset (Fin N)).offDiag,
            f r₁ ≤ f (2 - 2 * ⟪(y ij.1).val, (y ij.2).val⟫) := fun ij hij ↦ by
          have hy_mem := inner_mem_Ico_of_ne (hy.ne (Finset.mem_offDiag.mp hij).2.2)
          have hry_mem : 2 - 2 * ⟪(y ij.1).val, (y ij.2).val⟫ ∈ Set.Ioc (0 : ℝ) 4 :=
            ⟨by linarith [hy_mem.2], by linarith [hy_mem.1]⟩
          rw [hr₁4]
          exact hsanti_f.antitoneOn hry_mem ⟨by norm_num, le_rfl⟩ hry_mem.2
        have hsum_eq : ∑ ij ∈ (Finset.univ : Finset (Fin N)).offDiag,
            (f (2 - 2 * ⟪(y ij.1).val, (y ij.2).val⟫) - f r₁) = 0 := by
          rw [Finset.sum_sub_distrib, ← pairChordalEnergy_eq_sum_inner, heq,
            pairChordalEnergy_eq_sum_inner]
          have hcongr : ∀ ij ∈ (Finset.univ : Finset (Fin N)).offDiag,
              f (2 - 2 * ⟪(x ij.1).val, (x ij.2).val⟫) = f r₁ := fun ij hij ↦ by
            rw [hx_inner ij hij]
          rw [Finset.sum_congr rfl hcongr, sub_self]
        have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun ij hij ↦
          sub_nonneg.mpr (hle ij hij)).mp hsum_eq
        intro ij hij
        have hy_mem := inner_mem_Ico_of_ne (hy.ne (Finset.mem_offDiag.mp hij).2.2)
        have hry_mem : 2 - 2 * ⟪(y ij.1).val, (y ij.2).val⟫ ∈ Set.Ioc (0 : ℝ) 4 :=
          ⟨by linarith [hy_mem.2], by linarith [hy_mem.1]⟩
        have hfeq : f (2 - 2 * ⟪(y ij.1).val, (y ij.2).val⟫) = f 4 := by
          have h0 := hterm0 ij hij
          rw [hr₁4] at h0
          linarith
        have heq_r : 2 - 2 * ⟪(y ij.1).val, (y ij.2).val⟫ = 4 :=
          hsanti_f.injOn hry_mem ⟨by norm_num, le_rfl⟩ hfeq
        linarith
      · have hr₁_open : r₁ ∈ Set.Ioo (0 : ℝ) 4 := ⟨hr₁_mem.1, lt_of_le_of_ne hr₁_mem.2 hr₁4⟩
        let a₀ : ℝ := f r₁ + 2 * deriv f r₁ * t₁
        let a₁ : ℝ := -2 * deriv f r₁
        let p : ℝ[X] := Polynomial.C a₀ * Polynomial.sphericalGegenbauerPoly ℝ (d + 1) 0 +
          Polynomial.C a₁ * Polynomial.sphericalGegenbauerPoly ℝ (d + 1) 1
        have hp_sum : p = ∑ k ∈ Finset.range (1 + 1),
            Polynomial.C (if k = 0 then a₀ else a₁) *
              Polynomial.sphericalGegenbauerPoly ℝ (d + 1) k := by
          simp [p, Finset.sum_range_succ]
        have hp_deg : p.natDegree ≤ 1 := by
          simp only [p, Polynomial.sphericalGegenbauerPoly_zero,
            Polynomial.sphericalGegenbauerPoly_one, mul_one]
          exact (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
            (Polynomial.natDegree_mul_le.trans (by simp)))
        have hp_pos : ∀ k : ℕ, 1 ≤ k → k ≤ 1 →
            0 < Polynomial.sphericalGegenbauerCoeff (d + 1) p k := by
          intro k hk1 hk1'
          obtain rfl : k = 1 := by omega
          rw [Polynomial.sphericalGegenbauerCoeff_unique (by omega) hp_sum le_rfl]
          simp only [one_ne_zero, ↓reduceIte, a₁]
          linarith [hd1_neg r₁ hr₁_open]
        have hp_eval : ∀ t : ℝ, p.eval t = f r₁ + deriv f r₁ * ((2 - 2 * t) - r₁) := fun t ↦ by
          simp only [p, a₀, a₁, r₁, Polynomial.sphericalGegenbauerPoly_zero,
            Polynomial.sphericalGegenbauerPoly_one, Polynomial.eval_add, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_X]
          ring
        have hx_p_eq : (∑ ij ∈ (Finset.univ : Finset (Fin N)).offDiag,
            p.eval ⟪(x ij.1).val, (x ij.2).val⟫) = pairChordalEnergy f x := by
          rw [pairChordalEnergy_eq_sum_inner]
          refine Finset.sum_congr rfl fun ij hij ↦ ?_
          rw [hx_inner ij hij, hp_eval t₁]
          change f r₁ + deriv f r₁ * (r₁ - r₁) = f r₁
          ring
        have hp_le_f : ∀ ij ∈ (Finset.univ : Finset (Fin N)).offDiag,
            p.eval ⟪(y ij.1).val, (y ij.2).val⟫ ≤ f (2 - 2 * ⟪(y ij.1).val, (y ij.2).val⟫) :=
          fun ij hij ↦ by
            have hy_mem := inner_mem_Ico_of_ne (hy.ne (Finset.mem_offDiag.mp hij).2.2)
            have hry_mem : 2 - 2 * ⟪(y ij.1).val, (y ij.2).val⟫ ∈ Set.Ioc (0 : ℝ) 4 :=
              ⟨by linarith [hy_mem.2], by linarith [hy_mem.1]⟩
            rw [hp_eval]
            by_cases hrr : 2 - 2 * ⟪(y ij.1).val, (y ij.2).val⟫ = r₁
            · rw [hrr]; ring_nf; exact le_rfl
            · exact (htan r₁ hr₁_open _ hry_mem hrr).le
        have hpoly_le := pairChordalEnergy_poly_le_of_gegenbauerCoeff_nonneg hd
          hx.isSphericalDesign hp_deg (fun k hk1 hk1' ↦ (hp_pos k hk1 hk1').le) y
        have hsum_y_le : (∑ ij ∈ (Finset.univ : Finset (Fin N)).offDiag,
            p.eval ⟪(y ij.1).val, (y ij.2).val⟫) ≤ pairChordalEnergy f y := by
          rw [pairChordalEnergy_eq_sum_inner]
          exact Finset.sum_le_sum hp_le_f
        have hsum_diff : ∑ ij ∈ (Finset.univ : Finset (Fin N)).offDiag,
            (f (2 - 2 * ⟪(y ij.1).val, (y ij.2).val⟫) -
              p.eval ⟪(y ij.1).val, (y ij.2).val⟫) = 0 := by
          rw [Finset.sum_sub_distrib, ← pairChordalEnergy_eq_sum_inner]
          linarith
        have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun ij hij ↦
          sub_nonneg.mpr (hp_le_f ij hij)).mp hsum_diff
        intro ij hij
        have hy_mem := inner_mem_Ico_of_ne (hy.ne (Finset.mem_offDiag.mp hij).2.2)
        have hry_mem : 2 - 2 * ⟪(y ij.1).val, (y ij.2).val⟫ ∈ Set.Ioc (0 : ℝ) 4 :=
          ⟨by linarith [hy_mem.2], by linarith [hy_mem.1]⟩
        by_contra hne
        have hrr : 2 - 2 * ⟪(y ij.1).val, (y ij.2).val⟫ ≠ r₁ := by
          dsimp [r₁]; intro h; apply hne; linarith
        have hlt := htan r₁ hr₁_open _ hry_mem hrr
        rw [← hp_eval] at hlt
        linarith [hterm0 ij hij]
    have hpair_eq : pairInnerProducts y = pairInnerProducts x := by
      rw [ht₁_eq]
      ext t
      rw [mem_pairInnerProducts_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨i, j, hij, _, rfl⟩
        exact hy_inner (i, j)
          (Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hij⟩)
      · rintro rfl
        refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by intro h; simp [Fin.ext_iff] at h,
          hy.ne (by intro h; simp [Fin.ext_iff] at h), ?_⟩
        exact hy_inner (⟨0, by omega⟩, ⟨1, by omega⟩)
          (Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _,
            by intro h; simp [Fin.ext_iff] at h⟩)
    have hdes_y : IsSphericalDesign d 1 y := by
      by_cases hr₁4 : r₁ = 4
      · rw [isSphericalDesign_iff_sum_sphericalGegenbauerPoly_eq_zero hd hx.one_le_card y]
        intro k hk1 hk1'
        obtain rfl : k = 1 := by omega
        have hx_sum := (isSphericalDesign_iff_sum_sphericalGegenbauerPoly_eq_zero hd
          hx.one_le_card x).mp hx.isSphericalDesign 1 le_rfl le_rfl
        have hsum_deg1 : ∀ (z : Fin N → UnitSphere d),
            (∀ ij ∈ (Finset.univ : Finset (Fin N)).offDiag,
              ⟪(z ij.1).val, (z ij.2).val⟫ = t₁) →
            (∑ i : Fin N, ∑ j : Fin N,
              (Polynomial.sphericalGegenbauerPoly ℝ (d + 1) 1).eval
                ⟪(z i).val, (z j).val⟫) =
              (N : ℝ) + ((N * (N - 1) : ℕ) : ℝ) * t₁ := fun z hz_inner ↦ by
          have h1 : ∀ ij ∈ (Finset.univ : Finset (Fin N)).offDiag,
              (Polynomial.sphericalGegenbauerPoly ℝ (d + 1) 1).eval
                ⟪(z ij.1).val, (z ij.2).val⟫ = t₁ := fun ij hij ↦ by
            rw [Polynomial.sphericalGegenbauerPoly_one, Polynomial.eval_X, hz_inner ij hij]
          have hdiag : ∀ ij ∈ (Finset.univ : Finset (Fin N)).diag,
              (Polynomial.sphericalGegenbauerPoly ℝ (d + 1) 1).eval
                ⟪(z ij.1).val, (z ij.2).val⟫ = 1 := fun ij hij ↦ by
            rw [(Finset.mem_diag.mp hij).2, Polynomial.sphericalGegenbauerPoly_one,
              Polynomial.eval_X, real_inner_self_eq_norm_sq,
              mem_sphere_zero_iff_norm.mp (z ij.2).property, one_pow]
          have hsplit : (∑ i : Fin N, ∑ j : Fin N,
              (Polynomial.sphericalGegenbauerPoly ℝ (d + 1) 1).eval
                ⟪(z i).val, (z j).val⟫) =
              (∑ ij ∈ (Finset.univ : Finset (Fin N)).diag,
                (Polynomial.sphericalGegenbauerPoly ℝ (d + 1) 1).eval
                  ⟪(z ij.1).val, (z ij.2).val⟫) +
              ∑ ij ∈ (Finset.univ : Finset (Fin N)).offDiag,
                (Polynomial.sphericalGegenbauerPoly ℝ (d + 1) 1).eval
                  ⟪(z ij.1).val, (z ij.2).val⟫ := by
            symm
            rw [← Finset.sum_union (Finset.disjoint_diag_offDiag Finset.univ),
              Finset.diag_union_offDiag, Finset.sum_product]
          have hcard_off : (Finset.univ : Finset (Fin N)).offDiag.card = N * (N - 1) := by
            rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin,
              Nat.mul_sub_left_distrib, Nat.mul_one]
          rw [hsplit, Finset.sum_congr rfl hdiag, Finset.sum_congr rfl h1, Finset.sum_const,
            Finset.sum_const, Finset.diag_card, Finset.card_univ, Fintype.card_fin,
            hcard_off, nsmul_eq_mul, nsmul_eq_mul, mul_one]
        have hcard_eq := hsum_deg1 x hx_inner
        have hsum_y_eq := hsum_deg1 y hy_inner
        linarith
      · let p : ℝ[X] := Polynomial.X
        have hp_deg : p.natDegree ≤ 1 := by simp [p]
        have hp_pos : ∀ k : ℕ, 1 ≤ k → k ≤ 1 →
            0 < Polynomial.sphericalGegenbauerCoeff (d + 1) p k := by
          intro k hk1 hk1'
          obtain rfl : k = 1 := by omega
          have hp_sum : p = ∑ j ∈ Finset.range (1 + 1),
              Polynomial.C (if j = 0 then (0 : ℝ) else 1) *
                Polynomial.sphericalGegenbauerPoly ℝ (d + 1) j := by
            simp [p, Finset.sum_range_succ]
          rw [Polynomial.sphericalGegenbauerCoeff_unique (by omega) hp_sum le_rfl]
          norm_num
        refine isSphericalDesign_of_pairChordalEnergy_poly_eq hd hx.isSphericalDesign
          hp_deg hp_pos ?_
        refine Finset.sum_congr rfl fun ij hij ↦ ?_
        rw [hy_inner ij hij, hx_inner ij hij]
    exact ⟨(isSharpConfiguration_iff _ _ _).mpr
      ⟨hy, hdes_y, by rw [hpair_eq, hx.card_pairInnerProducts]⟩, hpair_eq⟩
  · rintro ⟨_, hpair_eq⟩
    rw [pairChordalEnergy_eq_sum_inner, pairChordalEnergy_eq_sum_inner]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    have hne : ij.1 ≠ ij.2 := (Finset.mem_offDiag.mp hij).2.2
    have hy_mem : ⟪(y ij.1).val, (y ij.2).val⟫ ∈ pairInnerProducts y :=
      mem_pairInnerProducts_iff.mpr ⟨ij.1, ij.2, hne, hy.ne hne, rfl⟩
    rw [hpair_eq, ht₁_eq, Finset.mem_singleton] at hy_mem
    rw [hx_inner ij hij, hy_mem]

private noncomputable def circleAntipodalConfig : Fin 2 → UnitSphere 1 :=
  ![⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩,
    ⟨-EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩]

private lemma injective_circleAntipodalConfig : Function.Injective circleAntipodalConfig := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exfalso
    have h0 := congrArg (fun z : UnitSphere 1 ↦ z.val 0) hij
    simp [circleAntipodalConfig, EuclideanSpace.single] at h0; linarith
  · exfalso
    have h0 := congrArg (fun z : UnitSphere 1 ↦ z.val 0) hij
    simp [circleAntipodalConfig, EuclideanSpace.single] at h0; linarith
  · rfl

private lemma pairInnerProducts_circleAntipodalConfig :
    pairInnerProducts circleAntipodalConfig = {-1} := by
  ext t
  simp only [mem_pairInnerProducts_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨i, j, hij, _, rfl⟩
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · simp [circleAntipodalConfig]
    · simp [circleAntipodalConfig]
    · exact (hij rfl).elim
  · rintro rfl
    refine ⟨0, 1, by decide, injective_circleAntipodalConfig.ne (by decide), ?_⟩
    simp [circleAntipodalConfig]

private lemma isSharpConfiguration_circleAntipodalConfig :
    IsSharpConfiguration 1 1 circleAntipodalConfig := by
  rw [isSharpConfiguration_iff]
  refine ⟨injective_circleAntipodalConfig, ?_, ?_⟩
  · change IsSphericalDesign 1 1 circleAntipodalConfig
    rw [isSphericalDesign_iff_sum_sphericalGegenbauerPoly_eq_zero le_rfl (by omega)]
    intro k hk1 hk1'
    obtain rfl : k = 1 := by omega
    simp [Fin.sum_univ_two, circleAntipodalConfig]
  · rw [pairInnerProducts_circleAntipodalConfig, Finset.card_singleton]

/-- **Sharpness of Complete Monotonicity for Gegenbauer Positivity (Standard Lean Axioms)**:
without complete monotonicity of $f$ on $(0, 4]$, the Hermite interpolant of $t \mapsto f(2 - 2t)$
at the inner products of a $1$-sharp configuration on $S^1$ can have a strictly negative first
Gegenbauer coefficient. -/
theorem exists_neg_gegenbauerCoeff_hermiteInterp_not_completelyMonotone :
    ∃ (x : Fin 2 → UnitSphere 1) (f : ℝ → ℝ) (p : ℝ[X]),
      IsSharpConfiguration 1 1 x ∧
        ¬ TauCeti.CompletelyMonotoneOn f (Set.Ioc 0 4) ∧
        p.natDegree ≤ 1 ∧
        (∀ t ∈ pairInnerProducts x, p.eval t = f (2 - 2 * t)) ∧
        (∀ t ∈ pairInnerProducts x,
          (Polynomial.derivative p).eval t =
            derivWithin (fun u ↦ f (2 - 2 * u)) (Set.Ico (-1) 1) t) ∧
        Polynomial.sphericalGegenbauerCoeff 2 p 1 < 0 := by
  let f : ℝ → ℝ := fun r ↦ r
  let p : ℝ[X] := Polynomial.C 2 - Polynomial.C 2 * Polynomial.X
  refine ⟨circleAntipodalConfig, f, p, isSharpConfiguration_circleAntipodalConfig,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro hf
    have h1 := hf.neg_one_pow_mul_iteratedDerivWithin_nonneg (uniqueDiffOn_Ioc 0 4) 1
      (x := (1 : ℝ)) ⟨by norm_num, by norm_num⟩
    have heq : iteratedDerivWithin 1 f (Set.Ioc (0 : ℝ) 4) 1 = 1 := by
      rw [iteratedDerivWithin_one]
      exact (hasDerivAt_id (1 : ℝ)).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Ioc 0 4 1 ⟨by norm_num, by norm_num⟩)
    rw [heq, pow_one] at h1
    linarith
  · exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp)
      (Polynomial.natDegree_C_mul_le _ _ |>.trans (by simp)))
  · intro t ht
    rw [pairInnerProducts_circleAntipodalConfig, Finset.mem_singleton] at ht
    subst ht
    norm_num [p, f]
  · intro t ht
    rw [pairInnerProducts_circleAntipodalConfig, Finset.mem_singleton] at ht
    subst ht
    have hd : HasDerivAt (fun u : ℝ ↦ f (2 - 2 * u)) (-2) (-1) := by
      simpa [f] using ((hasDerivAt_id (-1 : ℝ)).const_mul (2 : ℝ)).const_sub (2 : ℝ)
    rw [hd.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Ico (-1) 1 (-1) (left_mem_Ico.mpr (by norm_num)))]
    simp [p]
  · have hp_sum : p = ∑ k ∈ Finset.range (1 + 1),
        Polynomial.C (if k = 0 then (2 : ℝ) else -2) *
          Polynomial.sphericalGegenbauerPoly ℝ 2 k := by
      simp [p, Finset.sum_range_succ]
      ring
    rw [Polynomial.sphericalGegenbauerCoeff_unique (by omega) hp_sum le_rfl]
    norm_num

private lemma iteratedDeriv_boundary_zero_kernel :
    ∀ (n : ℕ) (r : ℝ),
      iteratedDeriv n (fun t : ℝ ↦ (4 - t) ^ 2 * Real.exp (4 - t)) r =
        (-1 : ℝ) ^ n * (((4 - r) ^ 2 + 2 * (n : ℝ) * (4 - r) +
          (n : ℝ) * ((n : ℝ) - 1)) * Real.exp (4 - r))
  | 0, r => by simp
  | n + 1, r => by
    have hev : iteratedDeriv n (fun t : ℝ ↦ (4 - t) ^ 2 * Real.exp (4 - t)) =
        fun t : ℝ ↦ (-1 : ℝ) ^ n * (((4 - t) ^ 2 + 2 * (n : ℝ) * (4 - t) +
          (n : ℝ) * ((n : ℝ) - 1)) * Real.exp (4 - t)) :=
      funext (iteratedDeriv_boundary_zero_kernel n)
    rw [iteratedDeriv_succ, hev]
    have hd_y : HasDerivAt (fun t : ℝ ↦ 4 - t) (-1) r := by
      simpa using (hasDerivAt_id r).const_sub (4 : ℝ)
    have hd_poly : HasDerivAt
        (fun t : ℝ ↦ (4 - t) ^ 2 + 2 * (n : ℝ) * (4 - t) + (n : ℝ) * ((n : ℝ) - 1))
        (2 * (4 - r) * (-1) + 2 * (n : ℝ) * (-1)) r := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (4 - t) ^ 2) (2 * (4 - r) ^ 1 * (-1)) r :=
        hd_y.pow 2
      have h2 : HasDerivAt (fun t : ℝ ↦ 2 * (n : ℝ) * (4 - t)) (2 * (n : ℝ) * (-1)) r :=
        hd_y.const_mul (2 * (n : ℝ))
      simpa using (h1.add h2).add_const ((n : ℝ) * ((n : ℝ) - 1))
    have hd_exp : HasDerivAt (fun t : ℝ ↦ Real.exp (4 - t)) (Real.exp (4 - r) * (-1)) r :=
      hd_y.exp
    have hd_prod : HasDerivAt
        (fun t : ℝ ↦ (-1 : ℝ) ^ n * (((4 - t) ^ 2 + 2 * (n : ℝ) * (4 - t) +
          (n : ℝ) * ((n : ℝ) - 1)) * Real.exp (4 - t)))
        ((-1 : ℝ) ^ n * ((2 * (4 - r) * (-1) + 2 * (n : ℝ) * (-1)) * Real.exp (4 - r) +
          ((4 - r) ^ 2 + 2 * (n : ℝ) * (4 - r) + (n : ℝ) * ((n : ℝ) - 1)) *
            (Real.exp (4 - r) * (-1)))) r :=
      (hd_poly.mul hd_exp).const_mul ((-1 : ℝ) ^ n)
    rw [hd_prod.deriv, pow_succ]
    push_cast
    ring

/-- **Sharpness of $m \ge 2$ for Strict Gegenbauer Positivity (Standard Lean Axioms)**: there
exists a $1$-sharp configuration on $S^1$ and a strictly completely monotone function $f$ on
$(0, 4]$ whose degree-$1$ Hermite interpolant has vanishing Gegenbauer coefficient $c_1(p) = 0$.
-/
theorem exists_zero_gegenbauerCoeff_hermiteInterp_one_of_strict :
    ∃ (x : Fin 2 → UnitSphere 1) (f : ℝ → ℝ) (p : ℝ[X]),
      IsSharpConfiguration 1 1 x ∧
        TauCeti.CompletelyMonotoneOn f (Set.Ioc 0 4) ∧
        (∀ n : ℕ, ∀ r ∈ Set.Ioo (0 : ℝ) 4, 0 < (-1) ^ n * iteratedDeriv n f r) ∧
        p.natDegree ≤ 1 ∧
        (∀ t ∈ pairInnerProducts x, p.eval t = f (2 - 2 * t)) ∧
        (∀ t ∈ pairInnerProducts x,
          (Polynomial.derivative p).eval t =
            derivWithin (fun u ↦ f (2 - 2 * u)) (Set.Ico (-1) 1) t) ∧
        Polynomial.sphericalGegenbauerCoeff 2 p 1 = 0 := by
  let f : ℝ → ℝ := fun r ↦ (4 - r) ^ 2 * Real.exp (4 - r)
  have hcd : ContDiff ℝ (⊤ : ℕ∞) f :=
    ((contDiff_const.sub contDiff_id).pow 2).mul
      (Real.contDiff_exp.comp (contDiff_const.sub contDiff_id))
  have hpoly_nn : ∀ (n : ℕ) (y : ℝ), 0 ≤ y →
      0 ≤ y ^ 2 + 2 * (n : ℝ) * y + (n : ℝ) * ((n : ℝ) - 1) := by
    intro n y hy
    rcases n with _ | n
    · simpa using sq_nonneg y
    · have hn : (1 : ℝ) ≤ (n + 1 : ℕ) := by norm_cast; omega
      have h1 : 0 ≤ ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) :=
        mul_nonneg (by positivity) (sub_nonneg.mpr hn)
      positivity
  have hcm : TauCeti.CompletelyMonotoneOn f (Set.Ioc 0 4) := by
    refine TauCeti.CompletelyMonotoneOn.of_contDiff hcd fun n r hr ↦ ?_
    rw [iteratedDeriv_boundary_zero_kernel n r, ← mul_assoc, ← mul_pow,
      show (-1 : ℝ) * (-1) = 1 by ring, one_pow, one_mul]
    exact mul_nonneg (hpoly_nn n (4 - r) (sub_nonneg.mpr hr.2)) (Real.exp_pos _).le
  have hstrict : ∀ n : ℕ, ∀ r ∈ Set.Ioo (0 : ℝ) 4, 0 < (-1) ^ n * iteratedDeriv n f r := by
    intro n r hr
    rw [iteratedDeriv_boundary_zero_kernel n r, ← mul_assoc, ← mul_pow,
      show (-1 : ℝ) * (-1) = 1 by ring, one_pow, one_mul]
    have h4r : 0 < 4 - r := sub_pos.mpr hr.2
    rcases n with _ | n
    · simp only [CharP.cast_eq_zero, mul_zero, zero_mul, add_zero, zero_sub]
      exact mul_pos (sq_pos_of_pos h4r) (Real.exp_pos _)
    · have hn : (1 : ℝ) ≤ (n + 1 : ℕ) := by norm_cast; omega
      have h1 : 0 ≤ ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) :=
        mul_nonneg (by positivity) (sub_nonneg.mpr hn)
      exact mul_pos (by positivity) (Real.exp_pos _)
  refine ⟨circleAntipodalConfig, f, 0, isSharpConfiguration_circleAntipodalConfig,
    hcm, hstrict, by simp, ?_, ?_, ?_⟩
  · intro t ht
    rw [pairInnerProducts_circleAntipodalConfig, Finset.mem_singleton] at ht
    subst ht
    simp [f]; norm_num
  · intro t ht
    rw [pairInnerProducts_circleAntipodalConfig, Finset.mem_singleton] at ht
    subst ht
    have hd : HasDerivAt (fun u : ℝ ↦ f (2 - 2 * u)) 0 (-1) := by
      have hfn : (fun u : ℝ ↦ f (2 - 2 * u)) =
          fun u : ℝ ↦ (2 + 2 * u) ^ 2 * Real.exp (2 + 2 * u) := by
        ext u; dsimp [f]; ring_nf
      rw [hfn]
      have hlin : HasDerivAt (fun u : ℝ ↦ 2 + 2 * u) 2 (-1) := by
        simpa using ((hasDerivAt_id (-1 : ℝ)).const_mul (2 : ℝ)).const_add (2 : ℝ)
      have hsq : HasDerivAt (fun u : ℝ ↦ (2 + 2 * u) ^ 2)
          (2 * (2 + 2 * (-1 : ℝ)) ^ 1 * 2) (-1) := hlin.pow 2
      have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (2 + 2 * u))
          (Real.exp (2 + 2 * (-1 : ℝ)) * 2) (-1) := hlin.exp
      have hmul : HasDerivAt (fun u : ℝ ↦ (2 + 2 * u) ^ 2 * Real.exp (2 + 2 * u))
          ((2 * (2 + 2 * (-1 : ℝ)) ^ 1 * 2) * Real.exp (2 + 2 * (-1 : ℝ)) +
            (2 + 2 * (-1 : ℝ)) ^ 2 * (Real.exp (2 + 2 * (-1 : ℝ)) * 2)) (-1) :=
        hsq.mul hexp
      simpa using hmul
    rw [hd.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Ico (-1) 1 (-1) (left_mem_Ico.mpr (by norm_num)))]
    simp
  · have hp_sum : (0 : ℝ[X]) = ∑ k ∈ Finset.range (1 + 1),
        Polynomial.C (0 : ℝ) * Polynomial.sphericalGegenbauerPoly ℝ 2 k := by simp
    exact Polynomial.sphericalGegenbauerCoeff_unique (by omega) hp_sum le_rfl

/-! ### 2. Cohn–Kumar Gegenbauer Positivity Theorems and Universal Optimality -/

/-! #### 2a. Spherical Gegenbauer Coordinate Linearity and Cone Closure -/

private lemma sphericalGegenbauerCoeff_zero_poly {D : ℕ} (hD : 2 ≤ D) (k : ℕ) :
    Polynomial.sphericalGegenbauerCoeff D 0 k = 0 := by
  have hexp : (0 : ℝ[X]) = ∑ j ∈ Finset.range (k + 1),
      Polynomial.C (0 : ℝ) * Polynomial.sphericalGegenbauerPoly ℝ D j := by simp
  exact Polynomial.sphericalGegenbauerCoeff_unique hD hexp le_rfl

private lemma sphericalGegenbauerCoeff_add_poly {D : ℕ} (hD : 2 ≤ D) (p q : ℝ[X]) (k : ℕ) :
    Polynomial.sphericalGegenbauerCoeff D (p + q) k =
      Polynomial.sphericalGegenbauerCoeff D p k +
        Polynomial.sphericalGegenbauerCoeff D q k := by
  let M := max (max p.natDegree q.natDegree) k
  have hp := Polynomial.eq_sum_sphericalGegenbauerCoeff hD p
    (show p.natDegree ≤ M from le_trans (le_max_left _ _) (le_max_left _ _))
  have hq := Polynomial.eq_sum_sphericalGegenbauerCoeff hD q
    (show q.natDegree ≤ M from le_trans (le_max_right _ _) (le_max_left _ _))
  have hpq : p + q = ∑ j ∈ Finset.range (M + 1),
      Polynomial.C (Polynomial.sphericalGegenbauerCoeff D p j +
        Polynomial.sphericalGegenbauerCoeff D q j) *
        Polynomial.sphericalGegenbauerPoly ℝ D j := by
    conv_lhs => rw [hp, hq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_add, add_mul]
  exact Polynomial.sphericalGegenbauerCoeff_unique hD hpq (le_max_right _ k)

private lemma sphericalGegenbauerCoeff_C_mul_poly {D : ℕ} (hD : 2 ≤ D) (a : ℝ) (p : ℝ[X])
    (k : ℕ) :
    Polynomial.sphericalGegenbauerCoeff D (Polynomial.C a * p) k =
      a * Polynomial.sphericalGegenbauerCoeff D p k := by
  let M := max p.natDegree k
  have hp := Polynomial.eq_sum_sphericalGegenbauerCoeff hD p (le_max_left p.natDegree k)
  have hap : Polynomial.C a * p = ∑ j ∈ Finset.range (M + 1),
      Polynomial.C (a * Polynomial.sphericalGegenbauerCoeff D p j) *
        Polynomial.sphericalGegenbauerPoly ℝ D j := by
    conv_lhs => rw [hp, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, mul_assoc]
  exact Polynomial.sphericalGegenbauerCoeff_unique hD hap (le_max_right p.natDegree k)

private lemma sphericalGegenbauerCoeff_sum_poly {D : ℕ} (hD : 2 ≤ D) {ι : Type*} (s : Finset ι)
    (f : ι → ℝ[X]) (k : ℕ) :
    Polynomial.sphericalGegenbauerCoeff D (∑ i ∈ s, f i) k =
      ∑ i ∈ s, Polynomial.sphericalGegenbauerCoeff D (f i) k := by
  induction s using Finset.induction_on with
  | empty => simp [sphericalGegenbauerCoeff_zero_poly hD]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, sphericalGegenbauerCoeff_add_poly hD, ih, Finset.sum_insert hi]

private lemma sphericalGegenbauerCoeff_basis {D : ℕ} (hD : 2 ≤ D) (j k : ℕ) :
    Polynomial.sphericalGegenbauerCoeff D (Polynomial.sphericalGegenbauerPoly ℝ D j) k =
      if k = j then 1 else 0 := by
  let M := max j k
  have hj_mem : j ∈ Finset.range (M + 1) := Finset.mem_range.mpr (by omega)
  have hexp : Polynomial.sphericalGegenbauerPoly ℝ D j = ∑ l ∈ Finset.range (M + 1),
      Polynomial.C (if l = j then (1 : ℝ) else 0) *
        Polynomial.sphericalGegenbauerPoly ℝ D l := by
    rw [Finset.sum_eq_single j (fun l _ hlj ↦ by simp [hlj]) (fun hnot ↦ absurd hj_mem hnot)]
    simp
  exact Polynomial.sphericalGegenbauerCoeff_unique hD hexp (le_max_right j k)

private lemma sphericalGegenbauerCoeff_top {D : ℕ} (hD : 2 ≤ D) {p : ℝ[X]} {k : ℕ}
    (hp : p.natDegree ≤ k) :
    Polynomial.sphericalGegenbauerCoeff D p k =
      p.coeff k / (Polynomial.sphericalGegenbauerPoly ℝ D k).coeff k := by
  have hexp := Polynomial.eq_sum_sphericalGegenbauerCoeff hD p hp
  have hcoeff := congrArg (Polynomial.lcoeff ℝ k) hexp
  rw [map_sum, Finset.sum_range_succ, Polynomial.lcoeff_apply, Polynomial.lcoeff_apply,
    Polynomial.coeff_C_mul] at hcoeff
  have hlow : ∑ j ∈ Finset.range k,
      (Polynomial.lcoeff ℝ k) (Polynomial.C (Polynomial.sphericalGegenbauerCoeff D p j) *
        Polynomial.sphericalGegenbauerPoly ℝ D j) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [Polynomial.lcoeff_apply]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt
        (Polynomial.natDegree_C_mul_le _ _ |>.trans_lt
          (lt_of_le_of_lt (Polynomial.natDegree_sphericalGegenbauerPoly_le ℝ D j)
            (Finset.mem_range.mp hj)))
  rw [hlow, zero_add] at hcoeff
  exact (eq_div_iff (OrthogonalPolynomials.coeff_sphericalGegenbauerPoly_diag_pos hD k).ne').mpr
    hcoeff.symm

private lemma sphericalGegenbauerCoeff_mul_nonneg {D : ℕ} (hD : 2 ≤ D) {p q : ℝ[X]}
    (hp : ∀ a : ℕ, 0 ≤ Polynomial.sphericalGegenbauerCoeff D p a)
    (hq : ∀ b : ℕ, 0 ≤ Polynomial.sphericalGegenbauerCoeff D q b) (k : ℕ) :
    0 ≤ Polynomial.sphericalGegenbauerCoeff D (p * q) k := by
  have hbasis_mul : ∀ a b : ℕ,
      0 ≤ Polynomial.sphericalGegenbauerCoeff D
        (Polynomial.sphericalGegenbauerPoly ℝ D a *
          Polynomial.sphericalGegenbauerPoly ℝ D b) k := fun a b ↦ by
    obtain ⟨c, hc_nn, hmul⟩ :=
      OrthogonalPolynomials.exists_nonneg_sphericalGegenbauerPoly_mul hD a b
    by_cases hk : k ≤ a + b
    · rw [Polynomial.sphericalGegenbauerCoeff_unique hD hmul hk]
      exact hc_nn k
    · have hdeg : (Polynomial.sphericalGegenbauerPoly ℝ D a *
          Polynomial.sphericalGegenbauerPoly ℝ D b).natDegree < k :=
        Polynomial.natDegree_mul_le.trans_lt
          (lt_of_le_of_lt (add_le_add (Polynomial.natDegree_sphericalGegenbauerPoly_le ℝ D a)
            (Polynomial.natDegree_sphericalGegenbauerPoly_le ℝ D b)) (by omega))
      rw [Polynomial.sphericalGegenbauerCoeff_eq_zero_of_natDegree_lt hdeg]
  have hp_exp := Polynomial.eq_sum_sphericalGegenbauerCoeff hD p le_rfl
  have hq_exp := Polynomial.eq_sum_sphericalGegenbauerCoeff hD q le_rfl
  conv_rhs => rw [hp_exp, hq_exp, Finset.sum_mul_sum]
  rw [sphericalGegenbauerCoeff_sum_poly hD]
  refine Finset.sum_nonneg fun a _ ↦ ?_
  rw [sphericalGegenbauerCoeff_sum_poly hD]
  refine Finset.sum_nonneg fun b _ ↦ ?_
  have hrew : Polynomial.C (Polynomial.sphericalGegenbauerCoeff D p a) *
        Polynomial.sphericalGegenbauerPoly ℝ D a *
        (Polynomial.C (Polynomial.sphericalGegenbauerCoeff D q b) *
          Polynomial.sphericalGegenbauerPoly ℝ D b) =
      Polynomial.C (Polynomial.sphericalGegenbauerCoeff D p a *
        Polynomial.sphericalGegenbauerCoeff D q b) *
        (Polynomial.sphericalGegenbauerPoly ℝ D a *
          Polynomial.sphericalGegenbauerPoly ℝ D b) := by
    rw [map_mul]; ring
  rw [hrew, sphericalGegenbauerCoeff_C_mul_poly hD]
  exact mul_nonneg (mul_nonneg (hp a) (hq b)) (hbasis_mul a b)

/-! #### 2b. Zonal Orthogonality and Sharp Gauss–Radau Quadrature on $S^d$ -/

private lemma harmonicFinrank_pos {D : ℕ} (hD : 2 ≤ D) (k : ℕ) :
    0 < (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin D) ℝ k) : ℝ) := by
  have hpos := Polynomial.eval_one_orthonormalSphericalGegenbauer_pos hD k
  rw [Polynomial.eval_one_orthonormalSphericalGegenbauer hD k] at hpos
  exact Real.sqrt_pos.mp hpos

private lemma integral_sphericalGegenbauerPoly_inner_mul {d : ℕ} (hd : 1 ≤ d) (ξ : UnitSphere d)
    (j k : ℕ) :
    ∫ u, (Polynomial.sphericalGegenbauerPoly ℝ (d + 1) j).eval ⟪ξ.val, u.val⟫ *
        (Polynomial.sphericalGegenbauerPoly ℝ (d + 1) k).eval ⟪ξ.val, u.val⟫
        ∂(sphereProbMeasure d) =
      if j = k then
        ((Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ k) : ℝ))⁻¹
      else 0 := by
  have hD : 2 ≤ d + 1 := by omega
  set hj_dim : ℝ := (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ j) : ℝ)
  set hk_dim : ℝ := (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ k) : ℝ)
  have hhj_pos : 0 < hj_dim := harmonicFinrank_pos hD j
  have hhk_pos : 0 < hk_dim := harmonicFinrank_pos hD k
  have hzonal : ∀ (l : ℕ) (u : UnitSphere d),
      (MvPolynomial.zonalHarmonic l ξ : C(UnitSphere d, ℝ)) u =
        (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ l) : ℝ) *
          (Polynomial.sphericalGegenbauerPoly ℝ (d + 1) l).eval ⟪ξ.val, u.val⟫ := fun l u ↦ by
    rw [InnerProductSpace.zonalHarmonic_apply_eq_finrank_mul_sphericalGegenbauerPoly hD l ξ u,
      real_inner_comm]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte]
    have hrep := MvPolynomial.integral_zonalHarmonic_mul j ξ (MvPolynomial.zonalHarmonic j ξ)
    rw [← sphereProbMeasure_def] at hrep
    have hcongr : (fun u : UnitSphere d ↦
        (MvPolynomial.zonalHarmonic j ξ : C(UnitSphere d, ℝ)) u *
          (MvPolynomial.zonalHarmonic j ξ : C(UnitSphere d, ℝ)) u) =
        fun u ↦ (hj_dim * hj_dim) *
          ((Polynomial.sphericalGegenbauerPoly ℝ (d + 1) j).eval ⟪ξ.val, u.val⟫ *
            (Polynomial.sphericalGegenbauerPoly ℝ (d + 1) j).eval ⟪ξ.val, u.val⟫) := by
      ext u; rw [hzonal j u]; dsimp [hj_dim]; ring
    rw [hcongr, integral_const_mul, hzonal j ξ, real_inner_self_eq_norm_sq,
      mem_sphere_zero_iff_norm.mp ξ.property, one_pow,
      Polynomial.eval_one_sphericalGegenbauerPoly ℝ hD j, mul_one] at hrep
    apply mul_left_cancel₀ (mul_ne_zero hhj_pos.ne' hhj_pos.ne')
    rw [hrep]
    field_simp [hhj_pos.ne']
    dsimp [hj_dim, hk_dim]
    ring
  · simp only [hjk, ↓reduceIte]
    obtain ⟨Pj, hPj, hPj_eq⟩ :=
      MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp (MvPolynomial.zonalHarmonic j ξ).property
    obtain ⟨Pk, hPk, hPk_eq⟩ :=
      MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp (MvPolynomial.zonalHarmonic k ξ).property
    have horth := MvPolynomial.integral_sphereEval_mul_uniformSphereMeasure_eq_zero_of_ne
      hPj hPk hjk
    rw [← sphereProbMeasure_def, hPj_eq, hPk_eq] at horth
    have hcongr : (fun u : UnitSphere d ↦
        (MvPolynomial.zonalHarmonic j ξ : C(UnitSphere d, ℝ)) u *
          (MvPolynomial.zonalHarmonic k ξ : C(UnitSphere d, ℝ)) u) =
        fun u ↦ (hj_dim * hk_dim) *
          ((Polynomial.sphericalGegenbauerPoly ℝ (d + 1) j).eval ⟪ξ.val, u.val⟫ *
            (Polynomial.sphericalGegenbauerPoly ℝ (d + 1) k).eval ⟪ξ.val, u.val⟫) := by
      ext u; rw [hzonal j u, hzonal k u]; dsimp [hj_dim, hk_dim]; ring
    rw [hcongr, integral_const_mul] at horth
    exact (mul_eq_zero.mp horth).resolve_left (mul_ne_zero hhj_pos.ne' hhk_pos.ne')

private lemma integrable_finset_sum_fun {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a u ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a u)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_fun {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, (∑ i ∈ s, f i x) ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a u ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a u))
        (integrable_finset_sum_fun u fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integral_poly_eval_inner_mul_sphericalGegenbauerPoly {d : ℕ} (hd : 1 ≤ d)
    (ξ : UnitSphere d) (p : ℝ[X]) (k : ℕ) :
    ∫ u, p.eval ⟪ξ.val, u.val⟫ *
        (Polynomial.sphericalGegenbauerPoly ℝ (d + 1) k).eval ⟪ξ.val, u.val⟫
        ∂(sphereProbMeasure d) =
      Polynomial.sphericalGegenbauerCoeff (d + 1) p k /
        (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ k) : ℝ) := by
  have hD : 2 ≤ d + 1 := by omega
  let M := max p.natDegree k
  have hexp := Polynomial.eq_sum_sphericalGegenbauerCoeff hD p (le_max_left p.natDegree k)
  have hfn : (fun u : UnitSphere d ↦ p.eval ⟪ξ.val, u.val⟫ *
        (Polynomial.sphericalGegenbauerPoly ℝ (d + 1) k).eval ⟪ξ.val, u.val⟫) =
      fun u ↦ ∑ j ∈ Finset.range (M + 1),
        Polynomial.sphericalGegenbauerCoeff (d + 1) p j *
          ((Polynomial.sphericalGegenbauerPoly ℝ (d + 1) j).eval ⟪ξ.val, u.val⟫ *
            (Polynomial.sphericalGegenbauerPoly ℝ (d + 1) k).eval ⟪ξ.val, u.val⟫) := by
    ext u
    have hev : p.eval ⟪ξ.val, u.val⟫ = ∑ j ∈ Finset.range (M + 1),
        Polynomial.sphericalGegenbauerCoeff (d + 1) p j *
          (Polynomial.sphericalGegenbauerPoly ℝ (d + 1) j).eval ⟪ξ.val, u.val⟫ := by
      conv_lhs => rw [hexp, ← Polynomial.coe_evalRingHom, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by simp
    rw [hev, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _
  have hint : ∀ j ∈ Finset.range (M + 1), Integrable (fun u : UnitSphere d ↦
      Polynomial.sphericalGegenbauerCoeff (d + 1) p j *
        ((Polynomial.sphericalGegenbauerPoly ℝ (d + 1) j).eval ⟪ξ.val, u.val⟫ *
          (Polynomial.sphericalGegenbauerPoly ℝ (d + 1) k).eval ⟪ξ.val, u.val⟫))
      (sphereProbMeasure d) := fun j _ ↦ by
    have hcont_in : Continuous (fun u : UnitSphere d ↦ ⟪ξ.val, u.val⟫) :=
      continuous_const.inner continuous_subtypeVal
    have hcont : Continuous (fun u : UnitSphere d ↦
        Polynomial.sphericalGegenbauerCoeff (d + 1) p j *
          ((Polynomial.sphericalGegenbauerPoly ℝ (d + 1) j).eval ⟪ξ.val, u.val⟫ *
            (Polynomial.sphericalGegenbauerPoly ℝ (d + 1) k).eval ⟪ξ.val, u.val⟫)) :=
      continuous_const.mul
        (((Polynomial.sphericalGegenbauerPoly ℝ (d + 1) j).continuous.comp hcont_in).mul
          ((Polynomial.sphericalGegenbauerPoly ℝ (d + 1) k).continuous.comp hcont_in))
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [hfn, integral_finset_sum_fun _ hint]
  have hk_mem : k ∈ Finset.range (M + 1) := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_eq_single k
    (fun j _ hjk ↦ by
      rw [integral_const_mul, integral_sphericalGegenbauerPoly_inner_mul hd ξ j k]
      simp [hjk])
    (fun hnot ↦ absurd hk_mem hnot)]
  rw [integral_const_mul, integral_sphericalGegenbauerPoly_inner_mul hd ξ k k]
  simp [div_eq_mul_inv]

private lemma mvPoly_totalDegree_sum_le' {ι σ : Type*} (s : Finset ι)
    (g : ι → MvPolynomial σ ℝ) (M : ℕ) (hM : ∀ i ∈ s, (g i).totalDegree ≤ M) :
    (∑ i ∈ s, g i).totalDegree ≤ M := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (hM i (Finset.mem_insert_self i s))
        (ih fun j hj ↦ hM j (Finset.mem_insert_of_mem hj)))

private lemma integral_poly_eval_inner_of_design {d L N : ℕ} {x : Fin N → UnitSphere d}
    (hdes : IsSphericalDesign d L x) (i₀ : Fin N) {q : ℝ[X]} (hq : q.natDegree ≤ L) :
    ∫ u, q.eval ⟪(x i₀).val, u.val⟫ ∂(sphereProbMeasure d) =
      (N : ℝ)⁻¹ * ∑ j : Fin N, q.eval ⟪(x i₀).val, (x j).val⟫ := by
  let y₀ := x i₀
  let L_poly : MvPolynomial (Fin (d + 1)) ℝ :=
    ∑ r : Fin (d + 1), MvPolynomial.C (y₀.val r) * MvPolynomial.X r
  have hL_deg : L_poly.totalDegree ≤ 1 :=
    mvPoly_totalDegree_sum_le' _ _ _ fun r _ ↦
      (MvPolynomial.totalDegree_mul _ _).trans
        (by simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])
  have hL_eval : ∀ u : UnitSphere d, MvPolynomial.sphereEval L_poly u = ⟪y₀.val, u.val⟫ :=
      fun u ↦ by
    simp only [L_poly, map_sum, map_mul, sum_apply, mul_apply,
      MvPolynomial.sphereEval_apply, MvPolynomial.eval_C, MvPolynomial.eval_X,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
  let P : MvPolynomial (Fin (d + 1)) ℝ := Polynomial.aeval L_poly q
  have hP_deg : P.totalDegree ≤ L := by
    have hle : P.totalDegree ≤ q.natDegree := by
      dsimp [P]
      conv_lhs => rw [q.as_sum_range_C_mul_X_pow]
      rw [map_sum]
      refine mvPoly_totalDegree_sum_le' _ _ _ fun k hk ↦ ?_
      have hk_le : k ≤ q.natDegree := by have := Finset.mem_range.mp hk; omega
      rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, MvPolynomial.algebraMap_eq]
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact (MvPolynomial.totalDegree_pow L_poly k).trans
        ((Nat.mul_le_mul_left k hL_deg).trans (by simp [hk_le]))
    exact hle.trans hq
  have hP_eval : ∀ u : UnitSphere d, MvPolynomial.sphereEval P u = q.eval ⟪y₀.val, u.val⟫ :=
    fun u ↦ by
      change MvPolynomial.sphereEval (Polynomial.aeval L_poly q) u = q.eval ⟪y₀.val, u.val⟫
      conv_lhs => rw [q.as_sum_range_C_mul_X_pow]
      conv_rhs => rw [q.as_sum_range_C_mul_X_pow, ← Polynomial.coe_evalRingHom]
      simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
        MvPolynomial.algebraMap_eq, sum_apply, mul_apply,
        pow_apply, hL_eval u, Polynomial.coe_evalRingHom, Polynomial.eval_C,
        Polynomial.eval_X]
      exact Finset.sum_congr rfl fun k _ ↦ by simp
  have hcongr : (fun u : UnitSphere d ↦ q.eval ⟪y₀.val, u.val⟫) = MvPolynomial.sphereEval P :=
    funext fun u ↦ (hP_eval u).symm
  rw [show x i₀ = y₀ from rfl, hcongr, ((isSphericalDesign_iff d L x).mp hdes).2 P hP_deg]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ hP_eval (x j)

private lemma exists_unit_ortho_sphere {d : ℕ} (hd : 1 ≤ d) (u : UnitSphere d) :
    ∃ v : EuclideanSpace ℝ (Fin (d + 1)), ‖v‖ = 1 ∧ ⟪u.val, v⟫ = 0 := by
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))) := Submodule.span ℝ {u.val}
  have hW_le : Module.finrank ℝ W ≤ 1 := by
    simpa using finrank_span_le_card ({u.val} : Set (EuclideanSpace ℝ (Fin (d + 1))))
  have hsum := Submodule.finrank_add_finrank_orthogonal W
  rw [finrank_euclideanSpace_fin] at hsum
  have horth_pos : 0 < Module.finrank ℝ Wᗮ := by omega
  obtain ⟨⟨w, hw⟩, hw_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp horth_pos
  have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr fun h ↦ hw_ne (Subtype.ext h)
  refine ⟨‖w‖⁻¹ • w, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hnorm_pos.ne']
  · rw [inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.mp hw, mul_zero]

private lemma sharp_quadrature_weights {d m N : ℕ} (hd : 1 ≤ d) {x : Fin N → UnitSphere d}
    (hx : IsSharpConfiguration d m x) :
    ∃ w : ℝ → ℝ, (∀ s ∈ pairInnerProducts x, 0 < w s) ∧
      ∀ q : ℝ[X], q.natDegree ≤ 2 * m - 1 →
        ∫ u, q.eval ⟪(x ⟨0, hx.one_le_card⟩).val, u.val⟫ ∂(sphereProbMeasure d) =
          (N : ℝ)⁻¹ * q.eval 1 + ∑ s ∈ pairInnerProducts x, w s * q.eval s := by
  let i₀ : Fin N := ⟨0, hx.one_le_card⟩
  let x₀ := x i₀
  let S := pairInnerProducts x
  let w : ℝ → ℝ := fun s ↦
    (N : ℝ)⁻¹ * (((Finset.univ.erase i₀).filter fun j ↦ ⟪x₀.val, (x j).val⟫ = s).card : ℝ)
  have hquad : ∀ q : ℝ[X], q.natDegree ≤ 2 * m - 1 →
      ∫ u, q.eval ⟪x₀.val, u.val⟫ ∂(sphereProbMeasure d) =
        (N : ℝ)⁻¹ * q.eval 1 + ∑ s ∈ S, w s * q.eval s := fun q hq ↦ by
    rw [integral_poly_eval_inner_of_design hx.isSphericalDesign i₀ hq]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hdiag : ⟪x₀.val, x₀.val⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp x₀.property, one_pow]
    have hmaps : ∀ j ∈ Finset.univ.erase i₀, ⟪x₀.val, (x j).val⟫ ∈ S := fun j hj ↦ by
      have hne : i₀ ≠ j := (Finset.ne_of_mem_erase hj).symm
      exact mem_pairInnerProducts_iff.mpr ⟨i₀, j, hne, hx.injective.ne hne, rfl⟩
    have hfib := (Finset.sum_fiberwise_of_maps_to hmaps fun j ↦ q.eval ⟪x₀.val, (x j).val⟫).symm
    have hfib_eval : (∑ s ∈ S, ∑ j ∈ (Finset.univ.erase i₀).filter (fun j ↦ ⟪x₀.val,
        (x j).val⟫ = s),
          q.eval ⟪x₀.val, (x j).val⟫) =
        ∑ s ∈ S, (((Finset.univ.erase i₀).filter fun j ↦ ⟪x₀.val, (x j).val⟫ = s).card : ℝ) *
          q.eval s :=
      Finset.sum_congr rfl fun s _ ↦ by
        rw [Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2],
          Finset.sum_const, nsmul_eq_mul]
    rw [hdiag, hfib, hfib_eval, mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun s _ ↦ by dsimp [w]; ring
  refine ⟨w, fun s₀ hs₀ ↦ ?_, hquad⟩
  have hw_nn : 0 ≤ w s₀ := by dsimp [w]; positivity
  refine lt_of_le_of_ne hw_nn fun hw0 ↦ ?_
  have hw0' : w s₀ = 0 := hw0.symm
  have hm1 : 1 ≤ m := by
    rw [← hx.card_pairInnerProducts]
    exact Finset.card_pos.mpr ⟨s₀, hs₀⟩
  let R : ℝ[X] := (1 - Polynomial.X) * ∏ s ∈ S.erase s₀, (Polynomial.X - Polynomial.C s) ^ 2
  have hR_deg : R.natDegree ≤ 2 * m - 1 := by
    have h1 : (1 - Polynomial.X : ℝ[X]).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le 1 Polynomial.X).trans (by simp)
    have hprod : (∏ s ∈ S.erase s₀, (Polynomial.X - Polynomial.C s) ^ 2).natDegree ≤
        2 * (S.erase s₀).card := by
      refine (Polynomial.natDegree_prod_le (S.erase s₀) _).trans ?_
      have hsq : ∀ s ∈ S.erase s₀, ((Polynomial.X - Polynomial.C s) ^ 2).natDegree ≤ 2 :=
        fun s _ ↦ by rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C]
      exact (Finset.sum_le_sum hsq).trans (by simp [mul_comm])
    have hcard_er : (S.erase s₀).card = m - 1 := by
      rw [Finset.card_erase_of_mem hs₀, hx.card_pairInnerProducts]
    exact Polynomial.natDegree_mul_le.trans (by omega)
  have hR_eval : ∀ t : ℝ, R.eval t = (1 - t) * ∏ s ∈ S.erase s₀, (t - s) ^ 2 := fun t ↦ by
    simp only [R, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_X, Polynomial.eval_prod]
    congr 1
    exact Finset.prod_congr rfl fun s _ ↦ by simp
  have hint0 : ∫ u, R.eval ⟪x₀.val, u.val⟫ ∂(sphereProbMeasure d) = 0 := by
    rw [hquad R hR_deg, hR_eval 1, sub_self, zero_mul, mul_zero, zero_add]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    by_cases hss₀ : s = s₀
    · subst hss₀; rw [hw0', zero_mul]
    · rw [hR_eval s, Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hss₀, hs⟩) (by simp),
        mul_zero, mul_zero]
  have hR_nonneg : ∀ u : UnitSphere d, 0 ≤ R.eval ⟪x₀.val, u.val⟫ := fun u ↦ by
    rw [hR_eval]
    have hcs : ⟪x₀.val, u.val⟫ ≤ 1 := by
      have := real_inner_le_norm x₀.val u.val
      rwa [mem_sphere_zero_iff_norm.mp x₀.property, mem_sphere_zero_iff_norm.mp u.property,
          mul_one] at this
    exact mul_nonneg (sub_nonneg.mpr hcs) (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
  have hcont : Continuous (fun u : UnitSphere d ↦ R.eval ⟪x₀.val, u.val⟫) :=
    R.continuous.comp (continuous_const.inner continuous_subtypeVal)
  have hae := (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall hR_nonneg)
    (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp hint0
  have hall_u := eq_zero_of_continuous_ae_eq_zero hcont hae
  obtain ⟨v, hv_norm, hv_orth⟩ := exists_unit_ortho_sphere hd x₀
  have hs₀_ico : s₀ ∈ Set.Ico (-1 : ℝ) 1 := mem_Ico_of_mem_pairInnerProducts hs₀
  have hs₀_sq : 0 ≤ 1 - s₀ ^ 2 := by nlinarith [hs₀_ico.1, hs₀_ico.2]
  let z : EuclideanSpace ℝ (Fin (d + 1)) := s₀ • x₀.val + Real.sqrt (1 - s₀ ^ 2) • v
  have hz_norm : ‖z‖ = 1 := by
    have hsq : ‖z‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        mem_sphere_zero_iff_norm.mp x₀.property, hv_norm, mul_one, mul_one, sq_abs, sq_abs,
        Real.sq_sqrt hs₀_sq, inner_smul_left, inner_smul_right, hv_orth]
      simp
    nlinarith [norm_nonneg z]
  have hz_in : ⟪x₀.val, z⟫ = s₀ := by
    simp [z, inner_add_right, inner_smul_right, mem_sphere_zero_iff_norm.mp x₀.property, hv_orth]
  have hR_zero : R.eval s₀ = 0 := by
    have hu := hall_u ⟨z, mem_sphere_zero_iff_norm.mpr hz_norm⟩
    simpa [hz_in] using hu
  have hR_pos : 0 < R.eval s₀ := by
    rw [hR_eval]
    refine mul_pos (sub_pos.mpr hs₀_ico.2) (Finset.prod_pos fun s hs ↦ ?_)
    exact sq_pos_of_ne_zero (sub_ne_zero.mpr (Finset.ne_of_mem_erase hs).symm)
  exact hR_pos.ne' hR_zero

/-! #### 2c. Partial Nodal and Two-Pass Newton Positivity on Sharp Configurations -/

private lemma partialNodal_gegenbauerCoeff_nonneg_of_isSharpConfiguration {d m N : ℕ}
    (hd : 1 ≤ d) {x : Fin N → UnitSphere d} (hx : IsSharpConfiguration d m x)
    {t : Fin m → ℝ} (ht_mono : StrictMono t)
    (ht_mem : ∀ i : Fin m, t i ∈ pairInnerProducts x) {r : ℕ} (hr : r ≤ m) (a : ℕ) :
    0 ≤ Polynomial.sphericalGegenbauerCoeff (d + 1)
      (∏ i : Fin r, (Polynomial.X - Polynomial.C (t (Fin.castLE hr i)))) a := by
  have hD : 2 ≤ d + 1 := by omega
  rcases eq_or_ne r 0 with rfl | hr0
  · simp only [Fin.prod_univ_zero, ← Polynomial.sphericalGegenbauerPoly_zero ℝ (d + 1),
      sphericalGegenbauerCoeff_basis hD]
    split_ifs <;> norm_num
  have hS_eq : pairInnerProducts x = Finset.univ.image t := by
    refine (Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_).symm
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      exact ht_mem i
    · rw [hx.card_pairInnerProducts, Finset.card_image_of_injective _ ht_mono.injective,
        Finset.card_fin]
  obtain ⟨w, hw_pos, hquad⟩ := sharp_quadrature_weights hd hx
  have ht_lt_one : ∀ i : Fin m, t i < 1 := fun i ↦
    (mem_Ico_of_mem_pairInnerProducts (ht_mem i)).2
  by_cases hrm : r = m
  · -- Step 1: Full nodal polynomial `r = m` via Gauss–Radau quadrature on `S^d`.
    subst hrm
    let Φm : ℝ[X] := ∏ i : Fin r, (Polynomial.X - Polynomial.C (t i))
    have hcast_id : (∏ i : Fin r, (Polynomial.X - Polynomial.C (t (Fin.castLE le_rfl i)))) = Φm :=
      Finset.prod_congr rfl fun i _ ↦ rfl
    rw [hcast_id]
    have hΦm_monic : Φm.Monic :=
      Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C (t i)
    have hΦm_deg : Φm.natDegree = r := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C (t i)]
      simp
    rcases lt_trichotomy a r with ham | rfl | hma
    · have hint := integral_poly_eval_inner_mul_sphericalGegenbauerPoly hd
        (x ⟨0, hx.one_le_card⟩) Φm a
      have hprod_deg : (Φm * Polynomial.sphericalGegenbauerPoly ℝ (d + 1) a).natDegree ≤
          2 * r - 1 :=
        Polynomial.natDegree_mul_le.trans (by
          have := Polynomial.natDegree_sphericalGegenbauerPoly_le ℝ (d + 1) a; omega)
      have hq := hquad (Φm * Polynomial.sphericalGegenbauerPoly ℝ (d + 1) a) hprod_deg
      have hfn_eq : (fun u : UnitSphere d ↦
            Φm.eval ⟪(x ⟨0, hx.one_le_card⟩).val, u.val⟫ *
              (Polynomial.sphericalGegenbauerPoly ℝ (d + 1) a).eval
                ⟪(x ⟨0, hx.one_le_card⟩).val, u.val⟫) =
          fun u ↦ (Φm * Polynomial.sphericalGegenbauerPoly ℝ (d + 1) a).eval
            ⟪(x ⟨0, hx.one_le_card⟩).val, u.val⟫ := by ext u; simp
      rw [hfn_eq, hq, hS_eq, Finset.sum_image (fun i _ j _ hij ↦ ht_mono.injective hij)] at hint
      have hsum_nodes : ∑ i : Fin r,
          w (t i) * (Φm * Polynomial.sphericalGegenbauerPoly ℝ (d + 1) a).eval (t i) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          dsimp [Φm]
          rw [Polynomial.eval_mul, Polynomial.eval_prod,
            Finset.prod_eq_zero (Finset.mem_univ i) (by simp), zero_mul, mul_zero]
      rw [hsum_nodes, add_zero, Polynomial.eval_mul,
        Polynomial.eval_one_sphericalGegenbauerPoly ℝ hD a, mul_one] at hint
      have hΦm_one_pos : 0 < Φm.eval 1 := by
        dsimp [Φm]; rw [Polynomial.eval_prod]
        exact Finset.prod_pos fun i _ ↦ by
          simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
          linarith [ht_lt_one i]
      have hh_pos := harmonicFinrank_pos hD a
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hx.one_le_card
      have hdiv_pos : 0 < Polynomial.sphericalGegenbauerCoeff (d + 1) Φm a /
          (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ a) : ℝ) := by
        rw [← hint]; positivity
      exact ((div_pos_iff_of_pos_right hh_pos).mp hdiv_pos).le
    · rw [sphericalGegenbauerCoeff_top hD hΦm_deg.le,
        show Φm.coeff a = 1 by rw [← hΦm_monic.leadingCoeff, Polynomial.leadingCoeff, hΦm_deg]]
      exact div_nonneg zero_le_one
        (OrthogonalPolynomials.coeff_sphericalGegenbauerPoly_diag_pos hD a).le
    · rw [Polynomial.sphericalGegenbauerCoeff_eq_zero_of_natDegree_lt (hΦm_deg ▸ hma)]
  · -- Step 2: Partial nodal products `1 ≤ r < m` via descending Christoffel steps from `K_j`.
    have hr_lt : r < m := lt_of_le_of_ne hr hrm
    let K0 : ℕ → ℝ[X] := fun j ↦ ∑ l ∈ Finset.range (j + 1),
      Polynomial.C (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ l) : ℝ) *
        Polynomial.sphericalGegenbauerPoly ℝ (d + 1) l
    let ω0 : Fin m → ℝ := fun i ↦ w (t i) * (1 - t i)
    have hω0_pos : ∀ i : Fin m, 0 < ω0 i := fun i ↦
      mul_pos (hw_pos (t i) (ht_mem i)) (sub_pos.mpr (ht_lt_one i))
    have hK0_geg : ∀ j < m, ∀ b : ℕ,
        0 ≤ Polynomial.sphericalGegenbauerCoeff (d + 1) (K0 j) b := fun j _ b ↦ by
      dsimp [K0]
      rw [sphericalGegenbauerCoeff_sum_poly hD]
      refine Finset.sum_nonneg fun l _ ↦ ?_
      rw [sphericalGegenbauerCoeff_C_mul_poly hD, sphericalGegenbauerCoeff_basis hD]
      split_ifs <;> positivity
    have hK0_ortho : OrthogonalPolynomials.IsDiscreteOrthogonal m t ω0 K0 := by
      have hdeg_lead : ∀ j < m, (K0 j).natDegree = j ∧ 0 < (K0 j).leadingCoeff := fun j _ ↦ by
        have hle : (K0 j).natDegree ≤ j := by
          dsimp [K0]
          refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun l hl ↦ ?_
          have hl_le : l ≤ j := by have := Finset.mem_range.mp hl; omega
          exact (Polynomial.natDegree_C_mul_le _ _).trans
            ((Polynomial.natDegree_sphericalGegenbauerPoly_le ℝ (d + 1) l).trans hl_le)
        have hcoeff : (K0 j).coeff j =
            (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ j) : ℝ) *
              (Polynomial.sphericalGegenbauerPoly ℝ (d + 1) j).coeff j := by
          dsimp [K0]
          rw [← Polynomial.lcoeff_apply, map_sum, Finset.sum_range_succ, Polynomial.lcoeff_apply,
            Polynomial.coeff_C_mul]
          have hlow : ∑ l ∈ Finset.range j,
              (Polynomial.lcoeff ℝ j) (Polynomial.C (Module.finrank ℝ
                (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ l) : ℝ) *
                Polynomial.sphericalGegenbauerPoly ℝ (d + 1) l) = 0 :=
            Finset.sum_eq_zero fun l hl ↦ by
              rw [Polynomial.lcoeff_apply]
              exact Polynomial.coeff_eq_zero_of_natDegree_lt
                ((Polynomial.natDegree_C_mul_le _ _).trans_lt
                  (lt_of_le_of_lt (Polynomial.natDegree_sphericalGegenbauerPoly_le ℝ (d + 1) l)
                    (Finset.mem_range.mp hl)))
          rw [hlow, zero_add]
        have hpos : 0 < (K0 j).coeff j := by
          rw [hcoeff]
          exact mul_pos (harmonicFinrank_pos hD j)
            (OrthogonalPolynomials.coeff_sphericalGegenbauerPoly_diag_pos hD j)
        have heq : (K0 j).natDegree = j :=
          le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hpos.ne')
        exact ⟨heq, by rwa [Polynomial.leadingCoeff, heq]⟩
      have horth_lt : ∀ j < m, ∀ l < j,
          ∑ i : Fin m, ω0 i * (K0 j).eval (t i) * (K0 l).eval (t i) = 0 := fun j hj l hlj ↦ by
        let q : ℝ[X] := (1 - Polynomial.X) * K0 l
        have hq_deg : q.natDegree ≤ j := by
          have h1 : (1 - Polynomial.X : ℝ[X]).natDegree ≤ 1 :=
            (Polynomial.natDegree_sub_le 1 Polynomial.X).trans (by simp)
          have h2 : (K0 l).natDegree = l := (hdeg_lead l (by omega)).1
          exact Polynomial.natDegree_mul_le.trans (by omega)
        have hprod_deg : (K0 j * q).natDegree ≤ 2 * m - 1 :=
          Polynomial.natDegree_mul_le.trans (by rw [(hdeg_lead j hj).1]; omega)
        have hquad_eq := hquad (K0 j * q) hprod_deg
        rw [hS_eq, Finset.sum_image (fun i₁ _ i₂ _ h12 ↦ ht_mono.injective h12)] at hquad_eq
        have hq1 : (K0 j * q).eval 1 = 0 := by simp [q]
        rw [hq1, mul_zero, zero_add] at hquad_eq
        have hsum_rew : (∑ i : Fin m, ω0 i * (K0 j).eval (t i) * (K0 l).eval (t i)) =
            ∑ i : Fin m, w (t i) * (K0 j * q).eval (t i) :=
          Finset.sum_congr rfl fun i _ ↦ by
            dsimp [ω0, q]
            simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
              Polynomial.eval_X]
            ring
        rw [hsum_rew, ← hquad_eq]
        have hK0_ev : ∀ u : UnitSphere d, (K0 j * q).eval ⟪(x ⟨0, hx.one_le_card⟩).val, u.val⟫ =
            ∑ b ∈ Finset.range (j + 1),
              (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ b) : ℝ) *
                (q.eval ⟪(x ⟨0, hx.one_le_card⟩).val, u.val⟫ *
                  (Polynomial.sphericalGegenbauerPoly ℝ (d + 1) b).eval
                    ⟪(x ⟨0, hx.one_le_card⟩).val, u.val⟫) := fun u ↦ by
          rw [Polynomial.eval_mul]
          have hK : (K0 j).eval ⟪(x ⟨0, hx.one_le_card⟩).val, u.val⟫ =
              ∑ b ∈ Finset.range (j + 1),
                (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ b) : ℝ) *
                  (Polynomial.sphericalGegenbauerPoly ℝ (d + 1) b).eval
                    ⟪(x ⟨0, hx.one_le_card⟩).val, u.val⟫ := by
            dsimp [K0]; rw [← Polynomial.coe_evalRingHom, map_sum]
            exact Finset.sum_congr rfl fun b _ ↦ by simp
          rw [hK, Finset.sum_mul]
          exact Finset.sum_congr rfl fun b _ ↦ by ring
        have hint_b : ∀ b ∈ Finset.range (j + 1), Integrable (fun u : UnitSphere d ↦
            (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ b) : ℝ) *
              (q.eval ⟪(x ⟨0, hx.one_le_card⟩).val, u.val⟫ *
                (Polynomial.sphericalGegenbauerPoly ℝ (d + 1) b).eval
                  ⟪(x ⟨0, hx.one_le_card⟩).val, u.val⟫)) (sphereProbMeasure d) := fun b _ ↦ by
          have hcin : Continuous (fun u : UnitSphere d ↦ ⟪(x ⟨0, hx.one_le_card⟩).val, u.val⟫) :=
            continuous_const.inner continuous_subtypeVal
          exact (continuous_const.mul ((q.continuous.comp hcin).mul
            ((Polynomial.sphericalGegenbauerPoly ℝ (d + 1) b).continuous.comp
              hcin))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        rw [show (fun u : UnitSphere d ↦ (K0 j * q).eval ⟪(x ⟨0, hx.one_le_card⟩).val, u.val⟫) =
            _ from funext hK0_ev, integral_finset_sum_fun _ hint_b]
        have hterm : ∀ b ∈ Finset.range (j + 1),
            ∫ u, (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ b) : ℝ) *
              (q.eval ⟪(x ⟨0, hx.one_le_card⟩).val, u.val⟫ *
                (Polynomial.sphericalGegenbauerPoly ℝ (d + 1) b).eval
                  ⟪(x ⟨0, hx.one_le_card⟩).val, u.val⟫) ∂(sphereProbMeasure d) =
              Polynomial.sphericalGegenbauerCoeff (d + 1) q b := fun b _ ↦ by
          rw [integral_const_mul,
            integral_poly_eval_inner_mul_sphericalGegenbauerPoly hd (x ⟨0, hx.one_le_card⟩) q b,
            mul_div_cancel₀ _ (harmonicFinrank_pos hD b).ne']
        rw [Finset.sum_congr rfl hterm]
        have hq_exp := Polynomial.eq_sum_sphericalGegenbauerCoeff hD q hq_deg
        have hq_at_1 := congrArg (Polynomial.eval 1) hq_exp
        rw [← Polynomial.coe_evalRingHom, map_sum] at hq_at_1
        have hq1_sum : q.eval 1 = ∑ b ∈ Finset.range (j + 1),
            Polynomial.sphericalGegenbauerCoeff (d + 1) q b :=
          hq_at_1.trans (Finset.sum_congr rfl fun b _ ↦ by
            simp [Polynomial.eval_one_sphericalGegenbauerPoly ℝ hD b])
        have hq1_zero : q.eval 1 = 0 := by simp [q]
        linarith
      rw [OrthogonalPolynomials.isDiscreteOrthogonal_iff]
      refine ⟨fun j hj ↦ (hdeg_lead j hj).1, fun j hj ↦ (hdeg_lead j hj).2,
        fun j hj l hl hjl ↦ ?_⟩
      rcases lt_or_gt_of_ne hjl with hlt | hgt
      · rw [← horth_lt l hl j hlt]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      · exact horth_lt j hj l hgt
    exact hK0_ortho.partialNodal_inCone ht_mono hω0_pos
      (InCone := fun p ↦ ∀ b : ℕ, 0 ≤ Polynomial.sphericalGegenbauerCoeff (d + 1) p b)
      (fun b ↦ by rw [sphericalGegenbauerCoeff_zero_poly hD])
      (fun hp hq b ↦ by rw [sphericalGegenbauerCoeff_add_poly hD]; exact add_nonneg (hp b) (hq b))
      (fun hc hp b ↦ by rw [sphericalGegenbauerCoeff_C_mul_poly hD]; exact mul_nonneg hc (hp b))
      hK0_geg (Nat.pos_of_ne_zero hr0) hr_lt a

private lemma twoPassNodalBasis_gegenbauerCoeff_nonneg {d m N : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    {x : Fin N → UnitSphere d} (hx : IsSharpConfiguration d m x) {t : Fin m → ℝ}
    (ht_mono : StrictMono t) (ht_mem : ∀ i : Fin m, t i ∈ pairInnerProducts x)
    {r : ℕ} (hr : r ≤ 2 * m) (a : ℕ) :
    0 ≤ Polynomial.sphericalGegenbauerCoeff (d + 1) (NumericalAnalysis.twoPassNodalBasis hm t r)
      a := by
  have hD : 2 ≤ d + 1 := by omega
  by_cases hrm : r ≤ m
  · rw [NumericalAnalysis.twoPassNodalBasis_of_le hm t hrm]
    exact partialNodal_gegenbauerCoeff_nonneg_of_isSharpConfiguration hd hx ht_mono ht_mem hrm a
  · rw [show r = m + (r - m) by omega, NumericalAnalysis.twoPassNodalBasis_add_nodes hm t (r - m)]
    refine sphericalGegenbauerCoeff_mul_nonneg hD (fun b ↦ ?_) (fun b ↦ ?_) a
    · rw [NumericalAnalysis.twoPassNodalBasis_of_le hm t le_rfl]
      exact partialNodal_gegenbauerCoeff_nonneg_of_isSharpConfiguration hd hx ht_mono ht_mem
        le_rfl b
    · rw [NumericalAnalysis.twoPassNodalBasis_of_le hm t (by omega : r - m ≤ m)]
      exact partialNodal_gegenbauerCoeff_nonneg_of_isSharpConfiguration hd hx ht_mono ht_mem
        (by omega : r - m ≤ m) b

/-! #### 2d. Cohn–Kumar Gegenbauer Positivity, Universal Optimality, and Rigidity -/

/-- **Cohn–Kumar Hermite Interpolant Gegenbauer Nonnegativity** (Cohn and Kumar, *J. Amer.
Math. Soc.* **20** (2007), no. 1, 99–148, Theorem 3.1 & Sections 3–6): for $d \ge 1$,
$m \ge 1$, an $m$-sharp configuration $x : \mathrm{Fin}\,N \to S^d$, and a function $f$ completely
monotone on $(0, 4]$, the Hermite interpolant $p \in \mathbb{R}[X]$ of $t \mapsto f(2 - 2t)$ at
`pairInnerProducts x` of degree $\le 2m - 1$ has nonnegative spherical Gegenbauer coefficients
$c_k(p) \ge 0$ for all $1 \le k \le 2m - 1$. -/
theorem hermiteInterp_sphericalGegenbauerCoeff_nonneg_of_isSharpConfiguration
    {d m N : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) {x : Fin N → UnitSphere d}
    (hx : IsSharpConfiguration d m x) {f : ℝ → ℝ}
    (hf : TauCeti.CompletelyMonotoneOn f (Set.Ioc 0 4)) {p : ℝ[X]}
    (hp_deg : p.natDegree ≤ 2 * m - 1)
    (hp_val : ∀ t ∈ pairInnerProducts x, p.eval t = f (2 - 2 * t))
    (hp_deriv : ∀ t ∈ pairInnerProducts x,
      (Polynomial.derivative p).eval t =
        derivWithin (fun u ↦ f (2 - 2 * u)) (Set.Ico (-1) 1) t)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * m - 1) :
    0 ≤ Polynomial.sphericalGegenbauerCoeff (d + 1) p k := by
  by_cases hm1_eq : m = 1
  · subst hm1_eq
    obtain rfl : k = 1 := by omega
    exact hermiteInterp_sphericalGegenbauerCoeff_nonneg_one hd hx hf hp_deg hp_deriv
  · have hm2 : 2 ≤ m := by omega
    have hD : 2 ≤ d + 1 := by omega
    obtain ⟨t, ht_mono, ht_mem⟩ :=
      NumericalAnalysis.exists_strictMono_fin_of_card_eq hx.card_pairInnerProducts
    have ht_ico : ∀ i : Fin m, t i ∈ Set.Ico (-1 : ℝ) 1 :=
      fun i ↦ mem_Ico_of_mem_pairInnerProducts (ht_mem i)
    obtain ⟨coeff, hp_sum_raw⟩ :=
      NumericalAnalysis.exists_eq_sum_twoPassNodalBasis hm t (2 * m - 1) hp_deg
    have hp_sum : p = ∑ r ∈ Finset.range (2 * m),
        Polynomial.C (coeff r) * NumericalAnalysis.twoPassNodalBasis hm t r := by
      rwa [show 2 * m - 1 + 1 = 2 * m by omega] at hp_sum_raw
    rw [hp_sum, sphericalGegenbauerCoeff_sum_poly hD]
    refine Finset.sum_nonneg fun r hr ↦ ?_
    rw [sphericalGegenbauerCoeff_C_mul_poly hD]
    rcases eq_or_ne r 0 with rfl | hr_ne
    · have hB0_deg : (NumericalAnalysis.twoPassNodalBasis hm t 0).natDegree < k := by
        rw [NumericalAnalysis.natDegree_twoPassNodalBasis]; omega
      rw [Polynomial.sphericalGegenbauerCoeff_eq_zero_of_natDegree_lt hB0_deg, mul_zero]
    · have hd_nn := NumericalAnalysis.twoPassHermite_coeff_nonneg hm hm2 ht_mono ht_ico hf hp_sum
        (fun i ↦ hp_val (t i) (ht_mem i)) (fun i ↦ hp_deriv (t i) (ht_mem i))
        (Nat.pos_of_ne_zero hr_ne) (by have := Finset.mem_range.mp hr; omega)
      exact mul_nonneg hd_nn
        (twoPassNodalBasis_gegenbauerCoeff_nonneg hd hm hx ht_mono ht_mem
          (by have := Finset.mem_range.mp hr; omega) k)

/-- **Cohn–Kumar Hermite Interpolant Strict Gegenbauer Positivity** (Cohn and Kumar, *J. Amer.
Math. Soc.* **20** (2007), no. 1, 99–148, Theorem 3.1 & Sections 3–6): for $d \ge 1$,
$m \ge 2$, an $m$-sharp configuration $x : \mathrm{Fin}\,N \to S^d$, and a function $f$ completely
monotone on $(0, 4]$ with $(-1)^n f^{(n)}(r) > 0$ on $(0, 4)$ for all $n \ge 0$, the Hermite
interpolant $p \in \mathbb{R}[X]$ of $t \mapsto f(2 - 2t)$ at `pairInnerProducts x` of degree
$\le 2m - 1$ has strictly positive spherical Gegenbauer coefficients $c_k(p) > 0$ for all
$1 \le k \le 2m - 1$. -/
theorem hermiteInterp_sphericalGegenbauerCoeff_pos_of_isSharpConfiguration
    {d m N : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m) {x : Fin N → UnitSphere d}
    (hx : IsSharpConfiguration d m x) {f : ℝ → ℝ}
    (hf : TauCeti.CompletelyMonotoneOn f (Set.Ioc 0 4))
    (hf_strict : ∀ n : ℕ, ∀ r ∈ Set.Ioo (0 : ℝ) 4, 0 < (-1) ^ n * iteratedDeriv n f r)
    {p : ℝ[X]} (hp_deg : p.natDegree ≤ 2 * m - 1)
    (hp_val : ∀ t ∈ pairInnerProducts x, p.eval t = f (2 - 2 * t))
    (hp_deriv : ∀ t ∈ pairInnerProducts x,
      (Polynomial.derivative p).eval t =
        derivWithin (fun u ↦ f (2 - 2 * u)) (Set.Ico (-1) 1) t)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * m - 1) :
    0 < Polynomial.sphericalGegenbauerCoeff (d + 1) p k := by
  have hm1 : 1 ≤ m := by omega
  have hD : 2 ≤ d + 1 := by omega
  obtain ⟨t, ht_mono, ht_mem⟩ :=
    NumericalAnalysis.exists_strictMono_fin_of_card_eq hx.card_pairInnerProducts
  have ht_ico : ∀ i : Fin m, t i ∈ Set.Ico (-1 : ℝ) 1 :=
    fun i ↦ mem_Ico_of_mem_pairInnerProducts (ht_mem i)
  obtain ⟨coeff, hp_sum_raw⟩ :=
    NumericalAnalysis.exists_eq_sum_twoPassNodalBasis hm1 t (2 * m - 1) hp_deg
  have hp_sum : p = ∑ r ∈ Finset.range (2 * m),
      Polynomial.C (coeff r) * NumericalAnalysis.twoPassNodalBasis hm1 t r := by
    rwa [show 2 * m - 1 + 1 = 2 * m by omega] at hp_sum_raw
  have hd_pos : ∀ r : ℕ, 1 ≤ r → r ≤ 2 * m - 1 → 0 < coeff r := fun _ hr1 hr2 ↦
    NumericalAnalysis.twoPassHermite_coeff_pos hm1 hm ht_mono ht_ico hf hf_strict hp_sum
      (fun i ↦ hp_val (t i) (ht_mem i)) (fun i ↦ hp_deriv (t i) (ht_mem i)) hr1 hr2
  have hterm_nn : ∀ r ∈ Finset.range (2 * m),
      0 ≤ Polynomial.sphericalGegenbauerCoeff (d + 1)
        (Polynomial.C (coeff r) * NumericalAnalysis.twoPassNodalBasis hm1 t r) k :=
    fun r hr ↦ by
      rw [sphericalGegenbauerCoeff_C_mul_poly hD]
      rcases eq_or_ne r 0 with rfl | hr_ne
      · have hB0_deg : (NumericalAnalysis.twoPassNodalBasis hm1 t 0).natDegree < k := by
          rw [NumericalAnalysis.natDegree_twoPassNodalBasis]; omega
        rw [Polynomial.sphericalGegenbauerCoeff_eq_zero_of_natDegree_lt hB0_deg, mul_zero]
      · exact mul_nonneg (hd_pos r (Nat.pos_of_ne_zero hr_ne)
          (by have := Finset.mem_range.mp hr; omega)).le
          (twoPassNodalBasis_gegenbauerCoeff_nonneg hd hm1 hx ht_mono ht_mem
            (by have := Finset.mem_range.mp hr; omega) k)
  have hk_pos : 0 < Polynomial.sphericalGegenbauerCoeff (d + 1)
      (Polynomial.C (coeff k) * NumericalAnalysis.twoPassNodalBasis hm1 t k) k := by
    rw [sphericalGegenbauerCoeff_C_mul_poly hD,
      sphericalGegenbauerCoeff_top hD (NumericalAnalysis.natDegree_twoPassNodalBasis hm1 t k).le,
      show (NumericalAnalysis.twoPassNodalBasis hm1 t k).coeff k = 1 by
        rw [← (NumericalAnalysis.monic_twoPassNodalBasis hm1 t k).leadingCoeff,
          Polynomial.leadingCoeff, NumericalAnalysis.natDegree_twoPassNodalBasis]]
    exact mul_pos (hd_pos k hk1 hk2)
      (div_pos zero_lt_one (OrthogonalPolynomials.coeff_sphericalGegenbauerPoly_diag_pos hD k))
  rw [hp_sum, sphericalGegenbauerCoeff_sum_poly hD]
  exact lt_of_lt_of_le hk_pos
    (Finset.single_le_sum hterm_nn (Finset.mem_range.mpr (by omega)))

/-- **Hermite Interpolant Energy Lower Bound for Arbitrary Configurations**: for $d, m \ge 1$, an
$m$-sharp configuration $x$ on $S^d$, a completely monotone potential $f$ on $(0, 4]$, and the
Hermite interpolant $p$ of $t \mapsto f(2 - 2t)$ at `pairInnerProducts x`, the polynomial
$p$-energy of $x$ is at most that of any (not necessarily injective) $N$-point configuration $y$
on $S^d$. -/
theorem cohn_kumar_sharp_hermite_energy_le
    {d m N : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) {x : Fin N → UnitSphere d}
    (hx : IsSharpConfiguration d m x) {f : ℝ → ℝ}
    (hf : TauCeti.CompletelyMonotoneOn f (Set.Ioc 0 4)) {p : ℝ[X]}
    (hp_deg : p.natDegree ≤ 2 * m - 1)
    (hp_val : ∀ t ∈ pairInnerProducts x, p.eval t = f (2 - 2 * t))
    (hp_deriv : ∀ t ∈ pairInnerProducts x,
      (Polynomial.derivative p).eval t =
        derivWithin (fun u ↦ f (2 - 2 * u)) (Set.Ico (-1) 1) t)
    (y : Fin N → UnitSphere d) :
    ∑ ij ∈ (Finset.univ : Finset (Fin N)).offDiag,
      p.eval ⟪(x ij.1 : EuclideanSpace ℝ (Fin (d + 1))),
        (x ij.2 : EuclideanSpace ℝ (Fin (d + 1)))⟫ ≤
    ∑ ij ∈ (Finset.univ : Finset (Fin N)).offDiag,
      p.eval ⟪(y ij.1 : EuclideanSpace ℝ (Fin (d + 1))),
        (y ij.2 : EuclideanSpace ℝ (Fin (d + 1)))⟫ :=
  pairChordalEnergy_poly_le_of_gegenbauerCoeff_nonneg hd hx.isSphericalDesign hp_deg
    (fun _ hk1 hk2 ↦
      hermiteInterp_sphericalGegenbauerCoeff_nonneg_of_isSharpConfiguration hd hm hx hf hp_deg
        hp_val hp_deriv hk1 hk2)
    y

private lemma card_pairInnerProducts_zero_imp_N_eq_one {d N : ℕ} {x : Fin N → UnitSphere d}
    (hx : IsSharpConfiguration d 0 x) : N = 1 := by
  have hN1 : 1 ≤ N := hx.one_le_card
  by_contra hne
  have hN2 : 2 ≤ N := by omega
  have hmem : ⟪(x ⟨0, by omega⟩).val, (x ⟨1, by omega⟩).val⟫ ∈ pairInnerProducts x :=
    mem_pairInnerProducts_iff.mpr ⟨⟨0, by omega⟩, ⟨1, by omega⟩,
      by intro h; simp [Fin.ext_iff] at h,
      hx.injective.ne (by intro h; simp [Fin.ext_iff] at h), rfl⟩
  have hcard := hx.card_pairInnerProducts
  rw [Finset.card_eq_zero.mp hcard] at hmem
  exact Finset.notMem_empty _ hmem

/-- **Cohn–Kumar Universal Optimality of Sharp Configurations**: for
$d \ge 1$, every $m$-sharp configuration $x : \mathrm{Fin}\,N \to S^d$ minimizes
`pairChordalEnergy f` over all injective $N$-point configurations $y$ on $S^d$ for every
potential $f$ completely monotone on $(0, 4]$. -/
theorem cohn_kumar_sharp_universal_optimality
    {d m N : ℕ} (hd : 1 ≤ d) {x y : Fin N → UnitSphere d}
    (hx : IsSharpConfiguration d m x) (hy : Function.Injective y)
    {f : ℝ → ℝ} (hf : TauCeti.CompletelyMonotoneOn f (Set.Ioc 0 4)) :
    pairChordalEnergy f x ≤ pairChordalEnergy f y := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hN1 : N = 1 := card_pairInnerProducts_zero_imp_N_eq_one hx
    subst hN1
    simp [pairChordalEnergy_apply]
  · have hS_ne : (pairInnerProducts x).Nonempty :=
      pairInnerProducts_nonempty_of_isSharpConfiguration hm hx
    let g : ℝ → ℝ := fun u ↦ f (2 - 2 * u)
    let dv : ℝ → ℝ := derivWithin g (Set.Ico (-1) 1)
    obtain ⟨p, hp_deg_S, hp_val, hp_deriv⟩ := exists_hermiteInterp_finset hS_ne g dv
    have hp_deg : p.natDegree ≤ 2 * m - 1 := by
      rwa [hx.card_pairInnerProducts] at hp_deg_S
    have hx_eq : pairChordalEnergy f x =
        ∑ ij ∈ (Finset.univ : Finset (Fin N)).offDiag,
          p.eval ⟪(x ij.1).val, (x ij.2).val⟫ := by
      rw [pairChordalEnergy_eq_sum_inner]
      refine Finset.sum_congr rfl fun ij hij ↦ ?_
      have hne := (Finset.mem_offDiag.mp hij).2.2
      have hmem : ⟪(x ij.1).val, (x ij.2).val⟫ ∈ pairInnerProducts x :=
        mem_pairInnerProducts_iff.mpr ⟨ij.1, ij.2, hne, hx.injective.ne hne, rfl⟩
      exact (hp_val _ hmem).symm
    have hy_le : (∑ ij ∈ (Finset.univ : Finset (Fin N)).offDiag,
        p.eval ⟪(y ij.1).val, (y ij.2).val⟫) ≤ pairChordalEnergy f y := by
      rw [pairChordalEnergy_eq_sum_inner]
      refine Finset.sum_le_sum fun ij hij ↦ ?_
      have hne := (Finset.mem_offDiag.mp hij).2.2
      have hu : ⟪(y ij.1).val, (y ij.2).val⟫ ∈ Set.Ico (-1 : ℝ) 1 :=
        inner_mem_Ico_of_ne (hy.ne hne)
      exact hermiteInterp_le_of_completelyMonotoneOn hS_ne (pairInnerProducts_subset_Ico x) hf
        hp_deg_S hp_val hp_deriv hu
    exact hx_eq.le.trans ((cohn_kumar_sharp_hermite_energy_le hd hm hx hf hp_deg
      hp_val hp_deriv y).trans hy_le)

/-- **Cohn–Kumar Equality Rigidity for Sharp Configurations**: for
$d \ge 1$, an $m$-sharp configuration $x$ on $S^d$, an injective $N$-point configuration $y$ on
$S^d$, and a strictly completely monotone potential $f$ on $(0, 4]$, equality
$E_f(y) = E_f(x)$ holds if and only if $y$ is $m$-sharp and realizes the same pairwise inner
products as $x$. -/
theorem cohn_kumar_sharp_eq_iff
    {d m N : ℕ} (hd : 1 ≤ d) {x y : Fin N → UnitSphere d}
    (hx : IsSharpConfiguration d m x) (hy : Function.Injective y)
    {f : ℝ → ℝ} (hf : TauCeti.CompletelyMonotoneOn f (Set.Ioc 0 4))
    (hf_strict : ∀ n : ℕ, ∀ r ∈ Set.Ioo (0 : ℝ) 4, 0 < (-1) ^ n * iteratedDeriv n f r) :
    pairChordalEnergy f y = pairChordalEnergy f x ↔
      IsSharpConfiguration d m y ∧ pairInnerProducts y = pairInnerProducts x := by
  rcases lt_trichotomy m 1 with hm0 | rfl | hm2
  · obtain rfl : m = 0 := by omega
    have hN1 : N = 1 := card_pairInnerProducts_zero_imp_N_eq_one hx
    subst hN1
    have hpair_x : pairInnerProducts x = ∅ := Finset.card_eq_zero.mp hx.card_pairInnerProducts
    have hpair_y : pairInnerProducts y = ∅ := by
      ext t
      simp only [mem_pairInnerProducts_iff, Finset.notMem_empty, iff_false, not_exists, not_and]
      intro i j hij
      exact False.elim (hij (Subsingleton.elim i j))
    have hy_sharp : IsSharpConfiguration d 0 y := (isSharpConfiguration_iff _ _ _).mpr
      ⟨hy, isSphericalDesign_zero d le_rfl y, by rw [hpair_y, Finset.card_empty]⟩
    constructor
    · intro _; exact ⟨hy_sharp, hpair_y.trans hpair_x.symm⟩
    · intro _; simp [pairChordalEnergy_apply]
  · exact cohn_kumar_sharp_eq_iff_one hd hx hy hf hf_strict
  · have hm : 2 ≤ m := hm2
    have hS_ne : (pairInnerProducts x).Nonempty :=
      pairInnerProducts_nonempty_of_isSharpConfiguration (by omega) hx
    let g : ℝ → ℝ := fun u ↦ f (2 - 2 * u)
    let dv : ℝ → ℝ := derivWithin g (Set.Ico (-1) 1)
    obtain ⟨p, hp_deg_S, hp_val, hp_deriv⟩ := exists_hermiteInterp_finset hS_ne g dv
    have hp_deg : p.natDegree ≤ 2 * m - 1 := by
      rwa [hx.card_pairInnerProducts] at hp_deg_S
    constructor
    · intro heq
      have hp_pos : ∀ k : ℕ, 1 ≤ k → k ≤ 2 * m - 1 →
          0 < Polynomial.sphericalGegenbauerCoeff (d + 1) p k := fun _ hk1 hk2 ↦
        hermiteInterp_sphericalGegenbauerCoeff_pos_of_isSharpConfiguration hd hm hx hf
          hf_strict hp_deg hp_val hp_deriv hk1 hk2
      have hx_eq : pairChordalEnergy f x =
          ∑ ij ∈ (Finset.univ : Finset (Fin N)).offDiag,
            p.eval ⟪(x ij.1).val, (x ij.2).val⟫ := by
        rw [pairChordalEnergy_eq_sum_inner]
        refine Finset.sum_congr rfl fun ij hij ↦ ?_
        have hne := (Finset.mem_offDiag.mp hij).2.2
        have hmem : ⟪(x ij.1).val, (x ij.2).val⟫ ∈ pairInnerProducts x :=
          mem_pairInnerProducts_iff.mpr ⟨ij.1, ij.2, hne, hx.injective.ne hne, rfl⟩
        exact (hp_val _ hmem).symm
      have hp_le_fy : ∀ ij ∈ (Finset.univ : Finset (Fin N)).offDiag,
          p.eval ⟪(y ij.1).val, (y ij.2).val⟫ ≤ f (2 - 2 * ⟪(y ij.1).val, (y ij.2).val⟫) :=
        fun ij hij ↦ hermiteInterp_le_of_completelyMonotoneOn hS_ne
          (pairInnerProducts_subset_Ico x) hf hp_deg_S hp_val hp_deriv
          (inner_mem_Ico_of_ne (hy.ne (Finset.mem_offDiag.mp hij).2.2))
      have hpoly_le := cohn_kumar_sharp_hermite_energy_le hd (by omega) hx hf hp_deg hp_val
        hp_deriv y
      have hy_p_le : (∑ ij ∈ (Finset.univ : Finset (Fin N)).offDiag,
          p.eval ⟪(y ij.1).val, (y ij.2).val⟫) ≤ pairChordalEnergy f y := by
        rw [pairChordalEnergy_eq_sum_inner]
        exact Finset.sum_le_sum hp_le_fy
      have hpoly_eq : (∑ ij ∈ (Finset.univ : Finset (Fin N)).offDiag,
            p.eval ⟪(y ij.1).val, (y ij.2).val⟫) =
          ∑ ij ∈ (Finset.univ : Finset (Fin N)).offDiag,
            p.eval ⟪(x ij.1).val, (x ij.2).val⟫ := by
        linarith
      have hgap_zero : ∑ ij ∈ (Finset.univ : Finset (Fin N)).offDiag,
          (f (2 - 2 * ⟪(y ij.1).val, (y ij.2).val⟫) - p.eval ⟪(y ij.1).val, (y ij.2).val⟫) = 0 := by
        rw [Finset.sum_sub_distrib, ← pairChordalEnergy_eq_sum_inner]
        linarith
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun ij hij ↦
        sub_nonneg.mpr (hp_le_fy ij hij)).mp hgap_zero
      have hsub : pairInnerProducts y ⊆ pairInnerProducts x := by
        intro t ht
        obtain ⟨i, j, hij, _, rfl⟩ := mem_pairInnerProducts_iff.mp ht
        by_contra ht_not
        have hlt := hermiteInterp_lt_of_strict hS_ne (pairInnerProducts_subset_Ico x) hf
          hf_strict hp_deg_S hp_val hp_deriv (inner_mem_Ico_of_ne (hy.ne hij)) ht_not
        have h0 := hterm0 (i, j)
          (Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hij⟩)
        linarith
      have hdes_y : IsSphericalDesign d (2 * m - 1) y :=
        isSphericalDesign_of_pairChordalEnergy_poly_eq hd hx.isSphericalDesign hp_deg hp_pos
          hpoly_eq
      have hcard_ge : m ≤ (pairInnerProducts y).card :=
        card_pairInnerProducts_ge_of_odd_design hd hy hdes_y
      have hpair_eq : pairInnerProducts y = pairInnerProducts x :=
        Finset.eq_of_subset_of_card_le hsub (by rw [hx.card_pairInnerProducts]; exact hcard_ge)
      exact ⟨(isSharpConfiguration_iff _ _ _).mpr
        ⟨hy, hdes_y, by rw [hpair_eq, hx.card_pairInnerProducts]⟩, hpair_eq⟩
    · rintro ⟨hy_sharp, hpair_eq⟩
      refine le_antisymm ?_ (cohn_kumar_sharp_universal_optimality hd hx hy hf)
      exact cohn_kumar_sharp_universal_optimality hd hy_sharp hx.injective hf

end Quadrature

end
