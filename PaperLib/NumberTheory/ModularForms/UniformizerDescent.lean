module

public import TauCeti.Analysis.Complex.Fuchsian.Compactification.Extension
public import TauCeti.Analysis.Complex.Fuchsian.DirichletDomain.Cofinite
public import TauCeti.Analysis.Complex.RiemannSurface.Degree
public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Order
public import TauCeti.Analysis.Complex.RiemannSurface.RationalFunction
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.GLPos.Basic
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.Alternating
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.Basic
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.Card
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.ComplexTrace
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.FinTwo
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.OrderOf
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.Projectivization
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.Solvable
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.SpecialUnitary
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.ZMod
public import TauCeti.NumberTheory.ModularForms.Order.OfVanishing
public import TauCeti.NumberTheory.ModularForms.QExpansion.FunctionField

import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints
import Mathlib.NumberTheory.ModularForms.NormTrace
import TauCeti.Analysis.Complex.Fuchsian.Arithmetic.Basic
import TauCeti.Analysis.Complex.Fuchsian.Arithmetic.Meromorphic
import TauCeti.Analysis.Complex.Fuchsian.Arithmetic.ModularInvariant
import TauCeti.Analysis.Complex.Fuchsian.Arithmetic.NielsenCore
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Compactness
import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Cusp
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Comap
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Divisor
import TauCeti.Analysis.Complex.RiemannSurface.IdentityTheorem
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Action
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Translation

/-!
# Degree-One Uniformizer Polynomials and Modular Quotient Descent

On a compact connected Hausdorff Riemann surface $X$, any meromorphic function $t$ of topological
degree $1$ with $t(x_0) = \infty$ is a biholomorphism from $X$ onto $\mathbb{P}^1(\mathbb{C})$
with a simple pole at $x_0$, and every meromorphic function $G$ on $X$ holomorphic away from $x_0$
with $\mathrm{ord}_{x_0}(G) \ge -M$ is a unique complex polynomial $P(t)$ of degree at most $M$.

For arithmetic subgroups $\Gamma \le \mathrm{GL}_2(\mathbb{R})$ of determinant $1$, we construct
the effective projective image $\Gamma^{\mathrm{PSL}} \le \mathrm{PSL}_2(\mathbb{R})$, prove its
discreteness, cofiniteness, compactified quotient compactness, finite relative index, and explicit
width-$1$ cusp datum at $\infty$ when $\Gamma$ has period lattice $\mathbb{Z}$, descend
$\Gamma$-invariant meromorphic functions (and equal-weight modular form ratios) to the compactified
modular curve with interior/cusp order and $q$-expansion formulas, and count the degree of modular
units vanishing at all cusps.

## Main declarations

* `TauCeti.RiemannSurface.degree_eq_one_of_degree_comp`,
  `TauCeti.RiemannSurface.MeromorphicFunction.existsUnique_apply_eq_of_degree_one`,
  `TauCeti.RiemannSurface.MeromorphicFunction.ne_infty_of_ne_of_degree_one`,
  `TauCeti.RiemannSurface.MeromorphicFunction.order_eq_neg_one_of_degree_one`,
  `TauCeti.RiemannSurface.MeromorphicFunction.order_aeval_of_order_eq_neg_one`,
  `TauCeti.RiemannSurface.MeromorphicFunction.existsUnique_poly_of_degree_one`,
  `TauCeti.RiemannSurface.MeromorphicFunction.degree_coordinate`,
  `TauCeti.RiemannSurface.MeromorphicFunction.existsUnique_poly_coordinate`.
* `Subgroup.detOnePSLImage`, `Subgroup.detOnePSLImage_def`, `Subgroup.mem_detOnePSLImage_iff`,
  `Subgroup.detOnePSLImage_mono`, `Subgroup.map_sl2zToPSL2R_le_detOnePSLImage`,
  `Subgroup.detOnePSLImage_smul_eq`, `Subgroup.finiteRelIndex_detOnePSLImage`,
  `Subgroup.discreteTopology_detOnePSLImage`, `Subgroup.isCofinite_detOnePSLImage`,
  `Subgroup.compactSpace_compactifiedQuotient_detOnePSLImage`,
  `Subgroup.cuspDatumInftyDetOnePSLImage`.
* `Subgroup.exists_meromorphicFunction_of_modular_quotient`,
  `Subgroup.CompactifiedQuotient.order_ofQuotient_mk_eq_div`,
  `Subgroup.CompactifiedQuotient.div_le_order_ofQuotient_mk`,
  `Subgroup.CompactifiedQuotient.order_ofCusp_eq_analyticOrderAt`,
  `Subgroup.CompactifiedQuotient.laurentQExpansion_eq_qExpansion_of_analyticAt`,
  `Subgroup.CompactifiedQuotient.degree_eq_finsum_cusps_of_zeros_at_cusps`,
  `Subgroup.CompactifiedQuotient.degree_eq_card_cusps_of_zeros_at_cusps`,
  `ModularForm.exists_meromorphicFunction_div`, `ModularForm.order_ofQuotient_mk_div`.

## References

* Frits Beukers, Wei-Lun Tsai, Dongxi Ye, *Lucas congruences using modular forms*,
  arXiv:2408.16616 (2024) (source licensed under CC BY 4.0).
-/

public noncomputable section

open Asymptotics Filter Function MulAction OnePoint Polynomial Set Topology UpperHalfPlane
open scoped Manifold MatrixGroups ModularForm Pointwise

/-! ### Degree-One Holomorphic Maps and Uniformizer Polynomials on Riemann Surfaces -/

namespace TauCeti.RiemannSurface

section DegreeHelpers

variable {X Y Z : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y]
  [TopologicalSpace Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) 1 Z]

omit [IsManifold 𝓘(ℂ) 1 X] [IsManifold 𝓘(ℂ) 1 Y] in
private theorem exists_ne_of_degree_pos {f : X → Y} (hpos : 0 < degree f) :
    ∃ x₁ x₂ : X, f x₁ ≠ f x₂ := by
  by_contra! hconst
  rcases isEmpty_or_nonempty X with hX | hX
  · exact hpos.ne' (degree_eq_zero_of_isEmpty f)
  · obtain ⟨x₀⟩ := hX
    have heq : f = fun _ ↦ f x₀ := funext fun x ↦ hconst x x₀
    have hfib (y : Y) : fiberMultiplicitySum f y = 0 := by
      rw [fiberMultiplicitySum_def, heq]
      exact finsum_mem_eq_zero_of_forall_eq_zero fun x _ ↦ localMultiplicity_const (f x₀) x
    rw [degree_def] at hpos
    simp only [hfib] at hpos
    have hzero : (⨆ _ : Y, (0 : ℕ)) = 0 := by
      rcases isEmpty_or_nonempty Y with hY | hY <;> simp
    exact hpos.ne' hzero

/-- If `f : X → Y` and `g : Y → Z` are holomorphic maps with `X` compact preconnected and `Y`
preconnected, and `degree (g ∘ f) = degree f` with `0 < degree f`, then `degree g = 1`. -/
theorem degree_eq_one_of_degree_comp [CompactSpace X] [PreconnectedSpace X] [T2Space X]
    [PreconnectedSpace Y] [T2Space Y] [T2Space Z] {f : X → Y} {g : Y → Z}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g)
    (hcomp : degree (g ∘ f) = degree f) (hpos : 0 < degree f) :
    degree g = 1 := by
  obtain ⟨x₁, x₂, hfx⟩ := exists_ne_of_degree_pos hpos
  obtain ⟨x₁', x₂', hgfx⟩ := exists_ne_of_degree_pos (hcomp.symm ▸ hpos)
  have hmul := degree_comp_of_forall_not_eventuallyConst hf (not_eventuallyConst_of_ne hf hfx) hg
    (not_eventuallyConst_of_ne hg (hgfx : g (f x₁') ≠ g (f x₂')))
  rw [hcomp] at hmul
  exact Nat.eq_of_mul_eq_mul_right hpos (hmul.symm.trans (one_mul (degree f)).symm)

end DegreeHelpers

namespace MeromorphicFunction

private theorem coe_neg_one_withTop : ((-1 : ℤ) : WithTop ℤ) = -1 := by
  rw [WithTop.LinearOrderedAddCommGroup.coe_neg, WithTop.coe_one]

private theorem coe_neg_natCast_withTop (n : ℕ) :
    ((-(n : ℤ) : ℤ) : WithTop ℤ) = -((n : ℤ) : WithTop ℤ) :=
  WithTop.LinearOrderedAddCommGroup.coe_neg (n : ℤ)

section Connected

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [ConnectedSpace X]

/-- At a pole `x₀` of a meromorphic function `t`, its order equals the negative of the local
multiplicity of `t : X → OnePoint ℂ` at `x₀`. -/
theorem order_eq_neg_localMultiplicity_of_eq_infty {t : MeromorphicFunction X} {x₀ : X}
    (ht₀ : t x₀ = ∞) :
    order x₀ t = (-(localMultiplicity (t : X → OnePoint ℂ) x₀ : ℤ) : WithTop ℤ) := by
  have hne_all : ∃ x₁ : X, t x₁ ≠ ∞ := by
    by_contra! hall; exact t.coe_ne_infty (funext hall)
  obtain ⟨x₁, hx₁⟩ := hne_all
  have hne : ∃ a b : X, t a ≠ t b := ⟨x₁, x₀, fun h ↦ hx₁ (h.trans ht₀)⟩
  have hcomap : comap t t.mdifferentiable hne coordinate = t :=
    ext fun x ↦ by simp
  have hord := meromorphicOrderAt_finitePart_comap t t.mdifferentiable hne coordinate x₀
  rw [hcomap, ht₀, ← order_apply, ← order_apply, order_coordinate_infty, ← coe_neg_one_withTop]
    at hord
  rw [hord]
  change ((-1 : ℤ) : WithTop ℤ) * ((localMultiplicity (t : X → OnePoint ℂ) x₀ : ℤ) : WithTop ℤ) = _
  rw [← WithTop.coe_mul, neg_one_mul, coe_neg_natCast_withTop]

/-- At a zero `x₀` of a nonzero meromorphic function `t`, its order equals the local multiplicity
of `t : X → OnePoint ℂ` at `x₀`. -/
theorem order_eq_localMultiplicity_of_eq_zero {t : MeromorphicFunction X} {x₀ : X}
    (ht : t ≠ 0) (ht₀ : t x₀ = ((0 : ℂ) : OnePoint ℂ)) :
    order x₀ t = ((localMultiplicity (t : X → OnePoint ℂ) x₀ : ℤ) : WithTop ℤ) := by
  have hne_all : ∃ x₁ : X, t x₁ ≠ ((0 : ℂ) : OnePoint ℂ) := by
    by_contra! hall; exact ht (ext fun x ↦ (hall x).trans (congrFun coe_zero x).symm)
  obtain ⟨x₁, hx₁⟩ := hne_all
  have hne : ∃ a b : X, t a ≠ t b := ⟨x₁, x₀, fun h ↦ hx₁ (h.trans ht₀)⟩
  have hcomap : comap t t.mdifferentiable hne coordinate = t :=
    ext fun x ↦ by simp
  have hord := meromorphicOrderAt_finitePart_comap t t.mdifferentiable hne coordinate x₀
  rw [hcomap, ht₀, ← order_apply, ← order_apply, order_coordinate_zero] at hord
  rw [hord, ← WithTop.coe_one]
  change ((1 : ℤ) : WithTop ℤ) * ((localMultiplicity (t : X → OnePoint ℂ) x₀ : ℤ) : WithTop ℤ) = _
  rw [← WithTop.coe_mul, one_mul]

/-- If `order x₀ t = -1`, then for any nonzero polynomial `P : ℂ[X]`, `Polynomial.aeval t P` has
order `-(P.natDegree : ℤ)` at `x₀`. -/
theorem order_aeval_of_order_eq_neg_one {t : MeromorphicFunction X} {x₀ : X}
    (ht : order x₀ t = -1) {P : ℂ[X]} (hP : P ≠ 0) :
    order x₀ (Polynomial.aeval t P) = (-(P.natDegree : ℤ) : WithTop ℤ) := by
  have key : ∀ (n : ℕ) (Q : ℂ[X]), Q.natDegree = n → Q ≠ 0 →
      order x₀ (Polynomial.aeval t Q) = (-(n : ℤ) : WithTop ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro Q hdeg hQ
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, Polynomial.aeval_C,
          order_algebraMap (fun hc ↦ hQ (by rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, hc,
            map_zero]))]
        simp
      · have hlead_ne : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
        have hsplit : Q = Q.eraseLead + Polynomial.monomial n Q.leadingCoeff := by
          simpa [hdeg] using (Polynomial.eraseLead_add_monomial_natDegree_leadingCoeff Q).symm
        have hterm : order x₀ (Polynomial.aeval t (Polynomial.monomial n Q.leadingCoeff)) =
            (-(n : ℤ) : WithTop ℤ) := by
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
            Polynomial.aeval_X, (order x₀).map_mul, order_algebraMap hlead_ne, zero_add,
            (order x₀).map_pow, ht, ← coe_neg_one_withTop, ← WithTop.coe_nsmul, nsmul_eq_mul,
            mul_neg_one, coe_neg_natCast_withTop]
        rcases eq_or_ne Q.eraseLead 0 with he0 | he0
        · rw [hsplit, he0, zero_add, hterm]
        · have hlt : Q.eraseLead.natDegree < n := by
            have hle := Q.eraseLead_natDegree_le; omega
          have herase := ih Q.eraseLead.natDegree hlt Q.eraseLead rfl he0
          have hstrict : order x₀ (Polynomial.aeval t (Polynomial.monomial n Q.leadingCoeff)) <
              order x₀ (Polynomial.aeval t Q.eraseLead) := by
            rw [hterm, herase, ← coe_neg_natCast_withTop, ← coe_neg_natCast_withTop,
              WithTop.coe_lt_coe]
            omega
          rw [hsplit, map_add, add_comm, (order x₀).map_add_eq_of_lt_left hstrict, hterm]
  exact key P.natDegree P rfl hP

end Connected

section DegreeOne

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [CompactSpace X] [ConnectedSpace X] [T2Space X]

/-- A meromorphic function of degree `1` on a compact connected Hausdorff Riemann surface takes
each value in `OnePoint ℂ` at a unique point of `X`. -/
theorem existsUnique_apply_eq_of_degree_one {t : MeromorphicFunction X}
    (hdeg : degree (t : X → OnePoint ℂ) = 1) (y₀ : OnePoint ℂ) :
    ∃! x₀ : X, t x₀ = y₀ := by
  let φ := FiniteHolomorphicMap.ofMDifferentiable t.mdifferentiable
    (exists_ne_of_degree_pos (hdeg ▸ zero_lt_one))
  have hφ_coe : ⇑φ = ⇑t := FiniteHolomorphicMap.coe_ofMDifferentiable _ _
  have hφ_deg : degree φ = 1 := by rwa [hφ_coe]
  let e := biholomorphOfDegreeEqOne φ hφ_deg
  have hbij : Bijective ⇑e := ⟨e.injective, e.surjective⟩
  have heq : ⇑e = ⇑t := (biholomorphOfDegreeEqOne_toFun φ hφ_deg).trans hφ_coe
  have hex := hbij.existsUnique y₀
  rwa [heq] at hex

/-- If `t` has degree `1` and `t x₀ = ∞`, then `t` is finite at every point `x ≠ x₀`. -/
theorem ne_infty_of_ne_of_degree_one {t : MeromorphicFunction X} {x₀ : X}
    (ht₀ : t x₀ = ∞) (hdeg : degree (t : X → OnePoint ℂ) = 1) {x : X} (hx : x ≠ x₀) :
    t x ≠ ∞ := by
  obtain ⟨_, _, huniq⟩ := existsUnique_apply_eq_of_degree_one hdeg ∞
  exact fun htx ↦ hx ((huniq x htx).trans (huniq x₀ ht₀).symm)

/-- A meromorphic function `t` of degree `1` with `t x₀ = ∞` has a simple pole (`order x₀ t = -1`)
at `x₀`. -/
theorem order_eq_neg_one_of_degree_one {t : MeromorphicFunction X} {x₀ : X}
    (ht₀ : t x₀ = ∞) (hdeg : degree (t : X → OnePoint ℂ) = 1) :
    order x₀ t = -1 := by
  let φ := FiniteHolomorphicMap.ofMDifferentiable t.mdifferentiable
    (exists_ne_of_degree_pos (hdeg ▸ zero_lt_one))
  have hφ_coe : ⇑φ = ⇑t := FiniteHolomorphicMap.coe_ofMDifferentiable _ _
  have hpos : 0 < localMultiplicity φ x₀ := localMultiplicity_pos φ x₀
  have hle : localMultiplicity φ x₀ ≤ 1 := (localMultiplicity_le_degree φ x₀).trans (by
    rw [hφ_coe, hdeg])
  have hmult : localMultiplicity (t : X → OnePoint ℂ) x₀ = 1 := by rw [← hφ_coe]; omega
  rw [order_eq_neg_localMultiplicity_of_eq_infty ht₀, hmult, Nat.cast_one, WithTop.coe_one]

/-- **Degree-one uniformizer polynomial representation.** On a compact connected Hausdorff Riemann
surface `X`, if `t : MeromorphicFunction X` has degree `1` and `t x₀ = ∞`, then every meromorphic
function `G : MeromorphicFunction X` with no poles outside `{x₀}` and `order x₀ G ≥ -M` is
uniquely of the form `Polynomial.aeval t P` with `P.natDegree ≤ M`. -/
theorem existsUnique_poly_of_degree_one {t G : MeromorphicFunction X} {x₀ : X} {M : ℕ}
    (ht₀ : t x₀ = ∞) (hdeg : degree (t : X → OnePoint ℂ) = 1)
    (hG : ∀ x ≠ x₀, G x ≠ ∞) (hord : (-(M : ℤ) : WithTop ℤ) ≤ order x₀ G) :
    ∃! P : ℂ[X], P.natDegree ≤ M ∧ G = Polynomial.aeval t P := by
  have htord : order x₀ t = -1 := order_eq_neg_one_of_degree_one ht₀ hdeg
  have ht_ne_zero : t ≠ 0 := fun h0 ↦ by
    have hinf : ((0 : MeromorphicFunction X) : X → OnePoint ℂ) x₀ = ∞ := h0 ▸ ht₀
    rw [coe_zero] at hinf
    exact OnePoint.coe_ne_infty 0 hinf
  have hex : ∀ (m : ℕ) (F : MeromorphicFunction X),
      (∀ x ≠ x₀, F x ≠ ∞) → (-(m : ℤ) : WithTop ℤ) ≤ order x₀ F →
      ∃ P : ℂ[X], P.natDegree ≤ m ∧ F = Polynomial.aeval t P := by
    intro m
    induction m with
    | zero =>
      intro F hF hFord
      have hFx₀ : F x₀ ≠ ∞ := order_nonneg_iff.mp (by simpa using hFord)
      obtain ⟨c, hc⟩ := exists_algebraMap_eq_of_forall_ne_infty fun x ↦ by
        rcases eq_or_ne x x₀ with rfl | hx
        · exact hFx₀
        · exact hF x hx
      exact ⟨Polynomial.C c, Polynomial.natDegree_C c ▸ le_rfl,
        hc.symm.trans (Polynomial.aeval_C t c).symm⟩
    | succ m ih =>
      intro F hF hFord
      have hpow_ne : t ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) ht_ne_zero
      have hpow_ord : order x₀ (t ^ (m + 1)) = (-((m + 1 : ℕ) : ℤ) : WithTop ℤ) := by
        rw [(order x₀).map_pow, htord, ← coe_neg_one_withTop, ← WithTop.coe_nsmul,
          nsmul_eq_mul, mul_neg_one, coe_neg_natCast_withTop]
      let H : MeromorphicFunction X := F * (t ^ (m + 1))⁻¹
      have hHord : 0 ≤ order x₀ H := by
        rw [(order x₀).map_mul, (order x₀).map_inv, hpow_ord]
        cases ho : order x₀ F with
        | top => simp
        | coe a =>
          rw [ho, ← coe_neg_natCast_withTop] at hFord
          have ha : -((m + 1 : ℕ) : ℤ) ≤ a := WithTop.coe_le_coe.mp hFord
          rw [← coe_neg_natCast_withTop, ← WithTop.LinearOrderedAddCommGroup.coe_neg,
            ← WithTop.coe_add, WithTop.coe_nonneg]
          omega
      have hHx₀ : H x₀ ≠ ∞ := order_nonneg_iff.mp hHord
      let c : ℂ := H.finitePart x₀
      let K : MeromorphicFunction X := H - algebraMap ℂ (MeromorphicFunction X) c
      have hKx₀ : K x₀ = ((0 : ℂ) : OnePoint ℂ) := by
        simpa [K, c] using sub_apply_of_eq_coe (coe_finitePart hHx₀).symm
          (congrFun (coe_algebraMap (X := X) c) x₀)
      have hKpos : 0 < order x₀ K := order_pos_iff.mpr hKx₀
      let F' : MeromorphicFunction X := F - algebraMap ℂ (MeromorphicFunction X) c * t ^ (m + 1)
      have hKF' : K * t ^ (m + 1) = F' := by
        dsimp only [K, H, F']
        rw [sub_mul, mul_assoc, inv_mul_cancel₀ hpow_ne, mul_one]
      have hF'pole : ∀ x ≠ x₀, F' x ≠ ∞ := fun x hx ↦ by
        have htx : t x ≠ ∞ := ne_infty_of_ne_of_degree_one ht₀ hdeg hx
        have htermx : (algebraMap ℂ (MeromorphicFunction X) c * t ^ (m + 1)) x ≠ ∞ := by
          rw [mul_apply (by simp) (by rw [pow_apply htx]; exact OnePoint.coe_ne_infty _)]
          exact OnePoint.coe_ne_infty _
        rw [sub_apply (hF x hx) htermx]
        exact OnePoint.coe_ne_infty _
      have hF'ord : (-(m : ℤ) : WithTop ℤ) ≤ order x₀ F' := by
        rw [← hKF', (order x₀).map_mul, hpow_ord]
        cases hk : order x₀ K with
        | top => simp
        | coe b =>
          rw [hk] at hKpos
          have hb : 0 < b := WithTop.coe_pos.mp hKpos
          rw [← coe_neg_natCast_withTop, ← coe_neg_natCast_withTop, ← WithTop.coe_add,
            WithTop.coe_le_coe]
          omega
      obtain ⟨Q, hQdeg, hQF'⟩ := ih F' hF'pole hF'ord
      refine ⟨Q + Polynomial.C c * Polynomial.X ^ (m + 1),
        (Polynomial.natDegree_add_le _ _).trans
          (max_le (hQdeg.trans (Nat.le_succ m)) (Polynomial.natDegree_C_mul_X_pow_le c (m + 1))),
        ?_⟩
      rw [map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, ← hQF']
      dsimp only [F']
      abel
  obtain ⟨P, hPdeg, hPG⟩ := hex M G hG hord
  refine ⟨P, ⟨hPdeg, hPG⟩, fun Q ⟨_, hQG⟩ ↦ ?_⟩
  by_contra hQP
  have hdiff : Polynomial.aeval t (Q - P) = 0 := by rw [map_sub, ← hQG, ← hPG, sub_self]
  have htop := congrArg (order x₀) hdiff
  rw [order_aeval_of_order_eq_neg_one htord (sub_ne_zero.mpr hQP), (order x₀).map_zero,
    ← coe_neg_natCast_withTop] at htop
  exact WithTop.coe_ne_top htop

/-- The coordinate function `coordinate` on the Riemann sphere `OnePoint ℂ` has degree `1`. -/
theorem degree_coordinate : degree (coordinate : OnePoint ℂ → OnePoint ℂ) = 1 := by
  have hcoe : (coordinate : OnePoint ℂ → OnePoint ℂ) = id := funext coordinate_apply
  rw [hcoe, degree_id]

/-- Non-vacuity of `existsUnique_poly_of_degree_one` on `OnePoint ℂ` with `coordinate`: every
meromorphic function on `OnePoint ℂ` finite on `ℂ` of pole order at most `M` at `∞` is a unique
polynomial of degree at most `M` in `coordinate`. -/
theorem existsUnique_poly_coordinate {G : MeromorphicFunction (OnePoint ℂ)} {M : ℕ}
    (hG : ∀ x : OnePoint ℂ, x ≠ ∞ → G x ≠ ∞)
    (hord : (-(M : ℤ) : WithTop ℤ) ≤ order (∞ : OnePoint ℂ) G) :
    ∃! P : ℂ[X], P.natDegree ≤ M ∧ G = Polynomial.aeval coordinate P :=
  existsUnique_poly_of_degree_one (coordinate_apply ∞) degree_coordinate hG hord

/-- Unconditional concrete non-vacuity witness on `OnePoint ℂ`: `coordinate ^ 2 + 1` satisfies all
hypotheses of `existsUnique_poly_of_degree_one` at `∞` with bound `M = 2` and unique polynomial
`X ^ 2 + 1`. -/
theorem existsUnique_poly_coordinate_sq_add_one :
    (∃! P : ℂ[X], P.natDegree ≤ 2 ∧
        (coordinate ^ 2 + 1 : MeromorphicFunction (OnePoint ℂ)) = Polynomial.aeval coordinate P) ∧
      (Polynomial.X ^ 2 + 1 : ℂ[X]).natDegree ≤ 2 ∧
      (coordinate ^ 2 + 1 : MeromorphicFunction (OnePoint ℂ)) =
        Polynomial.aeval coordinate (Polynomial.X ^ 2 + 1 : ℂ[X]) := by
  have hP : (coordinate ^ 2 + 1 : MeromorphicFunction (OnePoint ℂ)) =
      Polynomial.aeval coordinate (Polynomial.X ^ 2 + 1 : ℂ[X]) := by simp
  have hdegP : (Polynomial.X ^ 2 + 1 : ℂ[X]).natDegree ≤ 2 := by compute_degree!
  have hne0 : (Polynomial.X ^ 2 + 1 : ℂ[X]) ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval (0 : ℂ)) h0
    simp at hev
  have hG : ∀ x : OnePoint ℂ, x ≠ ∞ →
      (coordinate ^ 2 + 1 : MeromorphicFunction (OnePoint ℂ)) x ≠ ∞ := by
    intro x hx
    lift x to ℂ using hx
    rw [hP, aeval_coordinate_apply_coe]
    exact OnePoint.coe_ne_infty _
  have hord : (-(2 : ℤ) : WithTop ℤ) ≤
      order (∞ : OnePoint ℂ) (coordinate ^ 2 + 1 : MeromorphicFunction (OnePoint ℂ)) := by
    rw [hP, order_aeval_of_order_eq_neg_one order_coordinate_infty hne0,
      ← coe_neg_natCast_withTop, ← WithTop.LinearOrderedAddCommGroup.coe_neg, WithTop.coe_le_coe]
    omega
  exact ⟨existsUnique_poly_coordinate hG hord, hdegP, hP⟩

end DegreeOne

end MeromorphicFunction

end TauCeti.RiemannSurface

/-! ### Projective Image of Arithmetic Determinant-One Subgroups of `GL(2, ℝ)` -/

namespace Subgroup

/-- Every determinant-one subgroup of `GL(2, ℝ)` lies in `GL(2, ℝ)⁺`. -/
theorem HasDetOne.le_glPos (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.HasDetOne] : Γ ≤ GL(2, ℝ)⁺ :=
  fun g hg ↦ (Matrix.mem_glpos g).mpr (by rw [HasDetOne.det_eq hg]; exact zero_lt_one)

/-- The effective projective image in `PSL(2, ℝ)` of a determinant-one subgroup `Γ ≤ GL(2, ℝ)`,
defined as the range of `Γ →* GL(2, ℝ)⁺ →* PSL(2, ℝ)` via `Matrix.GLPos.toPSL`. -/
def detOnePSLImage (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.HasDetOne] : Subgroup PSL(2, ℝ) :=
  (Matrix.GLPos.toPSL.comp (Subgroup.inclusion (HasDetOne.le_glPos Γ))).range

/-- Explicit definition of `Subgroup.detOnePSLImage`. -/
theorem detOnePSLImage_def (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.HasDetOne] :
    Γ.detOnePSLImage =
      (Matrix.GLPos.toPSL.comp (Subgroup.inclusion (HasDetOne.le_glPos Γ))).range := by
  rfl

/-- An element of `PSL(2, ℝ)` belongs to `Γ.detOnePSLImage` if and only if it is the image under
`Matrix.GLPos.toPSL` of some element of `Γ`. -/
@[simp, grind =]
theorem mem_detOnePSLImage_iff {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne] {p : PSL(2, ℝ)} :
    p ∈ Γ.detOnePSLImage ↔
      ∃ (g : GL (Fin 2) ℝ) (hg : g ∈ Γ), Matrix.GLPos.toPSL ⟨g, HasDetOne.le_glPos Γ hg⟩ = p := by
  rw [detOnePSLImage_def, MonoidHom.mem_range]
  exact ⟨fun ⟨⟨g, hg⟩, h⟩ ↦ ⟨g, hg, h⟩, fun ⟨g, hg, h⟩ ↦ ⟨⟨g, hg⟩, h⟩⟩

/-- Monotonicity of `Subgroup.detOnePSLImage` under subgroup inclusion. -/
theorem detOnePSLImage_mono {Δ Γ : Subgroup (GL (Fin 2) ℝ)} [Δ.HasDetOne] [Γ.HasDetOne]
    (h : Δ ≤ Γ) : Δ.detOnePSLImage ≤ Γ.detOnePSLImage := fun _ hp ↦ by
  obtain ⟨g, hg, rfl⟩ := mem_detOnePSLImage_iff.mp hp
  exact mem_detOnePSLImage_iff.mpr ⟨g, h hg, rfl⟩

private theorem glPosToPSL_mapGL_eq_sl2zToPSL2R (a : SL(2, ℤ))
    (hpos : Matrix.SpecialLinearGroup.mapGL ℝ a ∈ GL(2, ℝ)⁺) :
    Matrix.GLPos.toPSL ⟨Matrix.SpecialLinearGroup.mapGL ℝ a, hpos⟩ = sl2zToPSL2R a := by
  apply eq_of_smul_eq_smul (α := ℍ)
  intro z
  rw [Matrix.GLPos.toPSL_smul, UpperHalfPlane.sl2zToPSL2R_smul]
  rfl

/-- The `detOnePSLImage` of the image of `H ≤ SL(2, ℤ)` in `GL(2, ℝ)` agrees with
`H.map sl2zToPSL2R`. -/
@[simp] theorem detOnePSLImage_map_mapGL (H : Subgroup SL(2, ℤ)) :
    (H.map (Matrix.SpecialLinearGroup.mapGL ℝ)).detOnePSLImage = H.map sl2zToPSL2R := by
  ext p
  rw [mem_detOnePSLImage_iff, Subgroup.mem_map]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a, ha, (glPosToPSL_mapGL_eq_sl2zToPSL2R a _).symm⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨Matrix.SpecialLinearGroup.mapGL ℝ a, Subgroup.mem_map_of_mem _ ha,
      glPosToPSL_mapGL_eq_sl2zToPSL2R a _⟩

/-- If the real matrix image of `H ≤ SL(2, ℤ)` lies in `Γ`, then `H.map sl2zToPSL2R` lies in
`Γ.detOnePSLImage`. -/
theorem map_sl2zToPSL2R_le_detOnePSLImage {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne]
    {H : Subgroup SL(2, ℤ)} (h : H.map (Matrix.SpecialLinearGroup.mapGL ℝ) ≤ Γ) :
    H.map sl2zToPSL2R ≤ Γ.detOnePSLImage :=
  detOnePSLImage_map_mapGL H ▸ detOnePSLImage_mono h

/-- Every element of `Γ.detOnePSLImage` acts on the upper half-plane as an element of `Γ`. -/
theorem detOnePSLImage_smul_eq {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne]
    (p : Γ.detOnePSLImage) (z : ℍ) : ∃ g ∈ Γ, p • z = g • z := by
  obtain ⟨g, hg, hp⟩ := mem_detOnePSLImage_iff.mp p.property
  exact ⟨g, hg, by rw [Subgroup.smul_def, ← hp, Matrix.GLPos.toPSL_smul]; rfl⟩

/-- Two points of `ℍ` lie in the same `Γ.detOnePSLImage`-orbit if and only if an element of `Γ`
carries one to the other. -/
@[simp] theorem orbitRel_detOnePSLImage_iff {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne]
    {z w : ℍ} : MulAction.orbitRel Γ.detOnePSLImage ℍ z w ↔ ∃ g ∈ Γ, g • w = z := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  refine ⟨fun ⟨p, hp⟩ ↦ ?_, fun ⟨g, hg, hgw⟩ ↦ ?_⟩
  · obtain ⟨g, hg, hgz⟩ := detOnePSLImage_smul_eq p w
    exact ⟨g, hg, hgz.symm.trans hp⟩
  · refine ⟨⟨Matrix.GLPos.toPSL ⟨g, HasDetOne.le_glPos Γ hg⟩,
      mem_detOnePSLImage_iff.mpr ⟨g, hg, rfl⟩⟩, ?_⟩
    rw [Subgroup.smul_def, Matrix.GLPos.toPSL_smul]
    exact hgw

/-- Projective images of determinant-one subgroups of `GL(2, ℝ)` preserve finite relative index
(in particular for any pair of arithmetic determinant-one subgroups). -/
@[instance] theorem finiteRelIndex_detOnePSLImage (Δ Γ : Subgroup (GL (Fin 2) ℝ))
    [Δ.HasDetOne] [Γ.HasDetOne] [Δ.IsFiniteRelIndex Γ] :
    Δ.detOnePSLImage.IsFiniteRelIndex Γ.detOnePSLImage := by
  have hfin : (Δ.subgroupOf Γ).FiniteIndex := IsFiniteRelIndex.to_finiteIndex_subgroupOf
  let φ : Γ →* Γ.detOnePSLImage :=
    (Matrix.GLPos.toPSL.comp (Subgroup.inclusion (HasDetOne.le_glPos Γ))).rangeRestrict
  let ψ : Γ ⧸ Δ.subgroupOf Γ →
      Γ.detOnePSLImage ⧸ Δ.detOnePSLImage.subgroupOf Γ.detOnePSLImage :=
    Quotient.lift (fun g ↦ QuotientGroup.mk (φ g)) fun a b hab ↦ by
      have hab' : (a⁻¹ * b : Γ).val ∈ Δ := mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp hab)
      apply Quotient.sound
      refine QuotientGroup.leftRel_apply.mpr ?_
      rw [mem_subgroupOf, ← map_inv, ← map_mul]
      exact mem_detOnePSLImage_iff.mpr ⟨(a⁻¹ * b : Γ).val, hab', rfl⟩
  have hsurj : Surjective ψ := fun q ↦ by
    induction q using QuotientGroup.induction_on with
    | H p =>
      obtain ⟨g, hg, hp⟩ := mem_detOnePSLImage_iff.mp p.property
      exact ⟨QuotientGroup.mk ⟨g, hg⟩, congrArg QuotientGroup.mk (Subtype.ext hp)⟩
  have hqfin : Finite (Γ ⧸ Δ.subgroupOf Γ) := Subgroup.finite_quotient_of_finiteIndex
  have htarget : Finite (Γ.detOnePSLImage ⧸ Δ.detOnePSLImage.subgroupOf Γ.detOnePSLImage) :=
    Finite.of_surjective ψ hsurj
  have hsub : (Δ.detOnePSLImage.subgroupOf Γ.detOnePSLImage).FiniteIndex :=
    Subgroup.finiteIndex_of_finite_quotient
  exact Subgroup.isFiniteRelIndex_iff_finiteIndex.mpr hsub

private theorem detOnePSLImage_inf_SL2Z_eq (Γ : Subgroup (GL (Fin 2) ℝ)) :
    (Γ ⊓ 𝒮ℒ).detOnePSLImage = (Γ.comap (Matrix.SpecialLinearGroup.mapGL ℝ)).map sl2zToPSL2R := by
  let H : Subgroup SL(2, ℤ) := Γ.comap (Matrix.SpecialLinearGroup.mapGL ℝ)
  have hHL : ∀ g, g ∈ Γ ⊓ 𝒮ℒ ↔ g ∈ H.map (Matrix.SpecialLinearGroup.mapGL ℝ) := fun g ↦ by
    simp only [H, Subgroup.mem_inf, MonoidHom.mem_range, Subgroup.mem_map, Subgroup.mem_comap]
    exact ⟨fun ⟨hg, a, hga⟩ ↦ ⟨a, hga.symm ▸ hg, hga⟩, fun ⟨a, ha, hga⟩ ↦ ⟨hga ▸ ha, a, hga⟩⟩
  rw [← detOnePSLImage_map_mapGL H]
  ext p
  simp only [mem_detOnePSLImage_iff, hHL]

/-- The projective image of an arithmetic determinant-one subgroup of `GL(2, ℝ)` is discrete in
`PSL(2, ℝ)`. -/
@[instance] theorem discreteTopology_detOnePSLImage (Γ : Subgroup (GL (Fin 2) ℝ))
    [Γ.HasDetOne] [Γ.IsArithmetic] : DiscreteTopology Γ.detOnePSLImage := by
  have hdiscL : DiscreteTopology (Γ ⊓ 𝒮ℒ).detOnePSLImage := by
    rw [detOnePSLImage_inf_SL2Z_eq Γ]; infer_instance
  exact (Subgroup.discreteTopology_iff_of_isFiniteRelIndex
    (detOnePSLImage_mono (inf_le_left : Γ ⊓ 𝒮ℒ ≤ Γ))).mp hdiscL

/-- The projective image of an arithmetic determinant-one subgroup of `GL(2, ℝ)` is a cofinite
Fuchsian group. -/
theorem isCofinite_detOnePSLImage (Γ : Subgroup (GL (Fin 2) ℝ))
    [Γ.HasDetOne] [Γ.IsArithmetic] : Γ.detOnePSLImage.IsCofinite := by
  have hL : (Γ ⊓ 𝒮ℒ).detOnePSLImage.IsCofinite := by
    rw [detOnePSLImage_inf_SL2Z_eq Γ]
    exact (Γ.comap (Matrix.SpecialLinearGroup.mapGL ℝ)).isCofinite_map_sl2zToPSL2R
  exact ((Subgroup.isCofinite_iff_isCofinite_and_finiteIndex
    (detOnePSLImage_mono (inf_le_left : Γ ⊓ 𝒮ℒ ≤ Γ))).mp hL).1

/-- The compactified modular curve `Γ.detOnePSLImage.CompactifiedQuotient` of an arithmetic
determinant-one subgroup `Γ ≤ GL(2, ℝ)` is compact. -/
@[instance] theorem compactSpace_compactifiedQuotient_detOnePSLImage (Γ : Subgroup (GL (Fin 2) ℝ))
    [Γ.HasDetOne] [Γ.IsArithmetic] : CompactSpace Γ.detOnePSLImage.CompactifiedQuotient :=
  (isCofinite_detOnePSLImage Γ).compactSpace_compactifiedQuotient

/-- A projective translation `upperRightHom x ∈ PSL(2, ℝ)` belongs to `Γ.detOnePSLImage` if and
only if `x ∈ Γ.periods` (`±[1, x; 0, 1] ∈ Γ`). -/
theorem mem_detOnePSLImage_upperRightHom_iff {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne]
    {x : ℝ} :
    Matrix.ProjectiveSpecialLinearGroup.upperRightHom x ∈ Γ.detOnePSLImage ↔ x ∈ Γ.periods := by
  let u : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.upperRightHom x
  have hu_det : u.det = 1 :=
    Units.ext (by simp [u, Matrix.GeneralLinearGroup.upperRightHom_apply, Matrix.det_fin_two])
  have hu_pos : u ∈ GL(2, ℝ)⁺ := (Matrix.mem_glpos u).mpr (by rw [hu_det]; exact zero_lt_one)
  have hu_psl : Matrix.GLPos.toPSL ⟨u, hu_pos⟩ =
      Matrix.ProjectiveSpecialLinearGroup.upperRightHom x := by
    apply eq_of_smul_eq_smul (α := ℍ); intro z
    rw [Matrix.GLPos.toPSL_smul, TauCeti.UpperHalfPlane.upperRightHom_smul]
    apply UpperHalfPlane.ext
    have hpos : 0 < u.det.val := by rw [hu_det]; exact zero_lt_one
    rw [Subgroup.smul_def, UpperHalfPlane.coe_smul_of_det_pos hpos, UpperHalfPlane.coe_vadd]
    simp [u, Matrix.GeneralLinearGroup.upperRightHom_apply, UpperHalfPlane.num,
      UpperHalfPlane.denom, add_comm]
  rw [mem_detOnePSLImage_iff, Subgroup.periods, mem_strictPeriods_iff, mem_adjoinNegOne_iff]
  constructor
  · rintro ⟨g, hg, hgp⟩
    have hcenter : g⁻¹ * u ∈ Subgroup.center (GL (Fin 2) ℝ) := by
      refine UpperHalfPlane.forall_smul_eq_self_iff_mem_center.mp fun z ↦ ?_
      rw [mul_smul, inv_smul_eq_iff]
      have h1 : Matrix.GLPos.toPSL ⟨g, HasDetOne.le_glPos Γ hg⟩ • z = g • z :=
        Matrix.GLPos.toPSL_smul ⟨g, HasDetOne.le_glPos Γ hg⟩ z
      have h2 : Matrix.GLPos.toPSL ⟨u, hu_pos⟩ • z = u • z :=
        Matrix.GLPos.toPSL_smul ⟨u, hu_pos⟩ z
      rw [← h1, hgp, ← hu_psl, h2]
    obtain ⟨c, hcs⟩ := Matrix.GeneralLinearGroup.center_eq_range_scalar.le hcenter
    have hc2 : (c : ℝ) ^ 2 = 1 := by
      simpa [HasDetOne.det_eq hg, hu_det, sq] using
        congrArg (fun m : GL (Fin 2) ℝ ↦ (m.det : ℝ)) hcs
    rcases sq_eq_one_iff.mp hc2 with hc1 | hc1
    · left
      have hscalar : Matrix.GeneralLinearGroup.scalar (Fin 2) c = 1 := by
        apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [hc1]
      have heq : g = u := inv_mul_eq_one.mp (hcs.symm.trans hscalar)
      change u ∈ Γ; rwa [← heq]
    · right
      have hscalar : Matrix.GeneralLinearGroup.scalar (Fin 2) c = -1 := by
        apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [hc1]
      have heq : g⁻¹ * u = -1 := hcs.symm.trans hscalar
      have hneg : -u = g := by
        calc -u = g * (g⁻¹ * (-u)) := by group
          _ = g * (-(g⁻¹ * u)) := by simp [mul_neg]
          _ = g := by rw [heq, neg_neg, mul_one]
      rwa [hneg]
  · rintro (hu | hnu)
    · exact ⟨u, hu, hu_psl⟩
    · refine ⟨-u, hnu, eq_of_smul_eq_smul (α := ℍ) fun z ↦ ?_⟩
      rw [Matrix.GLPos.toPSL_smul, ← hu_psl, Matrix.GLPos.toPSL_smul]
      exact UpperHalfPlane.neg_smul u z

/-- For a subgroup `Γ ≤ 𝒮ℒ` with `Γ.strictPeriods = AddSubgroup.zmultiples 1`, its full period
subgroup `Γ.periods` also equals `AddSubgroup.zmultiples 1`. -/
theorem periods_eq_zmultiples_one_of_strictPeriods_of_le {Γ : Subgroup (GL (Fin 2) ℝ)}
    (hle : Γ ≤ 𝒮ℒ) (hsp : Γ.strictPeriods = AddSubgroup.zmultiples (1 : ℝ)) :
    Γ.periods = AddSubgroup.zmultiples (1 : ℝ) := by
  refine le_antisymm ?_ (hsp ▸ Γ.strictPeriods_le_periods)
  have hneg : (-1 : GL (Fin 2) ℝ) ∈ (𝒮ℒ : Subgroup (GL (Fin 2) ℝ)) := ⟨-1, by simp⟩
  calc Γ.periods = Γ.adjoinNegOne.strictPeriods := rfl
    _ ≤ (𝒮ℒ : Subgroup (GL (Fin 2) ℝ)).adjoinNegOne.strictPeriods :=
      fun _ hx ↦ Subgroup.adjoinNegOne_mono hle hx
    _ = (𝒮ℒ : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
      rw [Subgroup.adjoinNegOne_eq_self_iff.mpr hneg]
    _ = AddSubgroup.zmultiples (1 : ℝ) := Subgroup.strictPeriods_SL2Z

/-- When `Γ` is regular at `∞` (in particular when `-1 ∈ Γ`) and
`Γ.strictPeriods = AddSubgroup.zmultiples 1`, its full period subgroup `Γ.periods` equals
`AddSubgroup.zmultiples 1`. -/
theorem periods_eq_zmultiples_one_of_isRegularAtInfty {Γ : Subgroup (GL (Fin 2) ℝ)}
    (hreg : Γ.IsRegularAtInfty) (hsp : Γ.strictPeriods = AddSubgroup.zmultiples (1 : ℝ)) :
    Γ.periods = AddSubgroup.zmultiples (1 : ℝ) :=
  hreg.eq.symm.trans hsp

/-- Explicit normalized cusp datum at `∞` for `Γ.detOnePSLImage` when `Γ.periods =
AddSubgroup.zmultiples (1 : ℝ)`: `cusp = ∞`, `scaling = 1`, `width = 1`, and `generator` equal to
`sl2zToPSL2R ModularGroup.T`. -/
def cuspDatumInftyDetOnePSLImage (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.HasDetOne]
    (hper : Γ.periods = AddSubgroup.zmultiples (1 : ℝ)) :
    Γ.detOnePSLImage.CuspDatum := by
  have hT_eq : sl2zToPSL2R ModularGroup.T =
      Matrix.ProjectiveSpecialLinearGroup.upperRightHom 1 := by
    rw [← psl2zToPSL2R_mk, TauCeti.UpperHalfPlane.psl2zToPSL2R_T]
  have hT_mem : sl2zToPSL2R ModularGroup.T ∈ Γ.detOnePSLImage := by
    rw [hT_eq, mem_detOnePSLImage_upperRightHom_iff, hper]
    exact AddSubgroup.mem_zmultiples (1 : ℝ)
  let γ₀ : Γ.detOnePSLImage := ⟨sl2zToPSL2R ModularGroup.T, hT_mem⟩
  refine ⟨∞, 1, γ₀, 1, zero_lt_one, le_antisymm ?_ ?_, by simp [γ₀, hT_eq]⟩
  · rw [zpowers_le, mem_stabilizer_iff, Subgroup.smul_def]
    change sl2zToPSL2R ModularGroup.T • (∞ : OnePoint ℝ) = ∞
    rw [hT_eq]
    exact Matrix.ProjectiveSpecialLinearGroup.upperRightHom_smul_infty 1
  · intro g hg
    obtain ⟨t, ht, hconj⟩ :=
      Matrix.ProjectiveSpecialLinearGroup.exists_conj_upperRightHom_of_smul_infty
        (mem_stabilizer_iff.mp hg)
    have hmul : t ^ 2 ∈ AddSubgroup.zmultiples (1 : ℝ) := by
      rw [← hper, ← mem_detOnePSLImage_upperRightHom_iff]
      have h1 := hconj 1; rw [mul_one] at h1; rw [← h1]
      exact Γ.detOnePSLImage.mul_mem (Γ.detOnePSLImage.mul_mem g.property (hT_eq ▸ hT_mem))
        (Γ.detOnePSLImage.inv_mem g.property)
    have hinv : (t ^ 2)⁻¹ ∈ AddSubgroup.zmultiples (1 : ℝ) := by
      rw [← hper, ← mem_detOnePSLImage_upperRightHom_iff]
      have h1 := hconj (t ^ 2)⁻¹
      rw [mul_inv_cancel₀ (pow_ne_zero 2 ht)] at h1
      have h1' : Matrix.ProjectiveSpecialLinearGroup.upperRightHom (t ^ 2)⁻¹ =
          (g : PSL(2, ℝ))⁻¹ * Matrix.ProjectiveSpecialLinearGroup.upperRightHom 1 *
            (g : PSL(2, ℝ)) := by rw [← h1]; group
      rw [h1']
      exact Γ.detOnePSLImage.mul_mem
        (Γ.detOnePSLImage.mul_mem (Γ.detOnePSLImage.inv_mem g.property) (hT_eq ▸ hT_mem)) g.property
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp hmul
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hinv
    rw [zsmul_eq_mul, mul_one] at hm hk
    have hmk : m * k = 1 := by
      exact_mod_cast (by rw [hm, hk, mul_inv_cancel₀ (pow_ne_zero 2 ht)] : (m : ℝ) * k = 1)
    have hm1 : m = 1 := Int.eq_one_of_mul_eq_one_right
      (by exact_mod_cast (hm ▸ sq_nonneg t : (0 : ℝ) ≤ m)) hmk
    have hcomm : Commute (g : PSL(2, ℝ)) (Matrix.ProjectiveSpecialLinearGroup.upperRightHom 1) := by
      have hc := hconj 1
      rwa [mul_one, ← hm, hm1, Int.cast_one, mul_inv_eq_iff_eq_mul] at hc
    obtain ⟨y, hy⟩ :=
      Matrix.ProjectiveSpecialLinearGroup.exists_eq_upperRightHom_of_commute one_ne_zero hcomm
    have hy_mem : y ∈ AddSubgroup.zmultiples (1 : ℝ) := by
      rw [← hper, ← mem_detOnePSLImage_upperRightHom_iff, ← hy]; exact g.property
    obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hy_mem
    rw [zsmul_eq_mul, mul_one] at hy
    refine mem_zpowers_iff.mpr ⟨n, Subtype.ext ?_⟩
    rw [Subgroup.coe_zpow, hy, ← TauCeti.UpperHalfPlane.sl2zToPSL2R_T_zpow, map_zpow]

@[simp, grind =] theorem cuspDatumInftyDetOnePSLImage_cusp (Γ : Subgroup (GL (Fin 2) ℝ))
    [Γ.HasDetOne] (hper : Γ.periods = AddSubgroup.zmultiples (1 : ℝ)) :
    (Γ.cuspDatumInftyDetOnePSLImage hper).cusp = (∞ : OnePoint ℝ) := by rfl

@[simp, grind =] theorem cuspDatumInftyDetOnePSLImage_scaling (Γ : Subgroup (GL (Fin 2) ℝ))
    [Γ.HasDetOne] (hper : Γ.periods = AddSubgroup.zmultiples (1 : ℝ)) :
    (Γ.cuspDatumInftyDetOnePSLImage hper).scaling = 1 := by rfl

@[simp, grind =] theorem cuspDatumInftyDetOnePSLImage_width (Γ : Subgroup (GL (Fin 2) ℝ))
    [Γ.HasDetOne] (hper : Γ.periods = AddSubgroup.zmultiples (1 : ℝ)) :
    (Γ.cuspDatumInftyDetOnePSLImage hper).width = 1 := by rfl

@[simp, grind =] theorem cuspDatumInftyDetOnePSLImage_generator (Γ : Subgroup (GL (Fin 2) ℝ))
    [Γ.HasDetOne] (hper : Γ.periods = AddSubgroup.zmultiples (1 : ℝ)) :
    ((Γ.cuspDatumInftyDetOnePSLImage hper).generator : PSL(2, ℝ)) =
      sl2zToPSL2R ModularGroup.T := by rfl

end Subgroup

namespace CongruenceSubgroup

/-- The full period subgroup of `Γ₀(N)` at `∞` is `ℤ`. -/
theorem periods_Gamma0 (N : ℕ) :
    (Gamma0 N : Subgroup (GL (Fin 2) ℝ)).periods = AddSubgroup.zmultiples (1 : ℝ) :=
  Subgroup.periods_eq_zmultiples_one_of_strictPeriods_of_le
    ((Gamma0 N).map_le_range (Matrix.SpecialLinearGroup.mapGL ℝ)) (strictPeriods_Gamma0 N)

/-- The full period subgroup of `Γ₁(N)` at `∞` is `ℤ`. -/
theorem periods_Gamma1 (N : ℕ) :
    (Gamma1 N : Subgroup (GL (Fin 2) ℝ)).periods = AddSubgroup.zmultiples (1 : ℝ) :=
  Subgroup.periods_eq_zmultiples_one_of_strictPeriods_of_le
    ((Gamma1 N).map_le_range (Matrix.SpecialLinearGroup.mapGL ℝ)) (strictPeriods_Gamma1 N)

end CongruenceSubgroup

/-! ### Modular Quotient Descent, Orders, `q`-Expansions, and Cusp-Zero Degree Counting -/

namespace Subgroup

namespace CompactifiedQuotient

section OrderAndQExpansion

variable {ΓP : Subgroup PSL(2, ℝ)} [DiscreteTopology ΓP]
  {G : TauCeti.RiemannSurface.MeromorphicFunction ΓP.CompactifiedQuotient} {f : ℍ → ℂ}

/-- If `G` agrees with `f` on punctured neighborhoods in `ℍ`, then `G` takes the value `f z` at
every point `z : ℍ` where `f` is continuous. -/
theorem apply_ofQuotient_mk_of_continuousAt
    (hGf : ∀ z₀ : ℍ, ∀ᶠ z : ℍ in 𝓝[≠] z₀, G (ofQuotient (Quotient.mk _ z)) = (f z : OnePoint ℂ))
    {z : ℍ} (hcz : ContinuousAt f z) :
    G (ofQuotient (Quotient.mk _ z)) = (f z : OnePoint ℂ) := by
  have hGcont : ContinuousAt (fun w : ℍ ↦ G (ofQuotient (Quotient.mk _ w))) z :=
    (G.continuous.comp (continuous_ofQuotient.comp continuous_quotient_mk')).continuousAt
  exact tendsto_nhds_unique_of_eventuallyEq (hGcont.tendsto.mono_left nhdsWithin_le_nhds)
    ((OnePoint.continuous_coe.continuousAt.comp hcz).tendsto.mono_left nhdsWithin_le_nhds) (hGf z)

private theorem meromorphicOrderAt_pullback_eq
    (hGf : ∀ z₀ : ℍ, ∀ᶠ z : ℍ in 𝓝[≠] z₀, G (ofQuotient (Quotient.mk _ z)) = (f z : OnePoint ℂ))
    (τ₀ : ℍ) :
    Nat.card (stabilizer ΓP τ₀) *
        TauCeti.RiemannSurface.MeromorphicFunction.order (ofQuotient (Quotient.mk _ τ₀)) G =
      meromorphicOrderAt (f ∘ ofComplex) (τ₀ : ℂ) := by
  have hfin_ev : (G.finitePart ∘ ofQuotient ∘ Quotient.mk _) =ᶠ[𝓝[≠] τ₀] f :=
    (hGf τ₀).mono fun _ hz ↦ TauCeti.RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe hz
  have htend : Tendsto ofComplex (𝓝[≠] (τ₀ : ℂ)) (𝓝[≠] τ₀) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [ofComplex_apply] using
        (mdifferentiableAt_ofComplex τ₀.im_pos).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds τ₀.im_pos),
        self_mem_nhdsWithin] with w hw hne heq
      exact hne (by simpa [ofComplex_apply_of_im_pos hw] using congrArg UpperHalfPlane.coe heq)
  rw [TauCeti.RiemannSurface.MeromorphicFunction.order_apply,
    ← meromorphicOrderAt_comp_ofQuotient_mk,
    TauCeti.UpperHalfPlane.meromorphicOrderAt_eq_meromorphicOrderAt_comp_ofComplex,
    meromorphicOrderAt_congr (hfin_ev.comp_tendsto htend)]

/-- **Interior elliptic order formula.** For `G ≠ 0` descending `f` on `ΓP.CompactifiedQuotient`,
the order of `G` at the orbit of `τ₀ ∈ ℍ` equals `orderOfVanishingAt f τ₀` divided by the
stabilizer order `Nat.card (stabilizer ΓP τ₀)`. -/
theorem order_ofQuotient_mk_eq_div
    (hGf : ∀ z₀ : ℍ, ∀ᶠ z : ℍ in 𝓝[≠] z₀, G (ofQuotient (Quotient.mk _ z)) = (f z : OnePoint ℂ))
    (hG : G ≠ 0) (τ₀ : ℍ) :
    TauCeti.RiemannSurface.MeromorphicFunction.order (ofQuotient (Quotient.mk _ τ₀)) G =
      ((TauCeti.orderOfVanishingAt f τ₀ / (Nat.card (stabilizer ΓP τ₀) : ℤ) : ℤ) : WithTop ℤ) := by
  have hfin_stab : Finite (stabilizer ΓP τ₀) :=
    (ProperlyDiscontinuousSMul.finite_stabilizer τ₀).to_subtype
  have hm_ne : (Nat.card (stabilizer ΓP τ₀) : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp
    ((TauCeti.RiemannSurface.MeromorphicFunction.order _).ne_top_iff.mpr hG)
  have hmul := meromorphicOrderAt_pullback_eq hGf τ₀
  rw [← ha] at hmul ⊢
  change ((Nat.card (stabilizer ΓP τ₀) : ℤ) : WithTop ℤ) * (a : WithTop ℤ) = _ at hmul
  rw [← WithTop.coe_mul] at hmul
  rw [TauCeti.orderOfVanishingAt_def, ← hmul, WithTop.untop₀_coe, Int.mul_ediv_cancel_left a hm_ne]

/-- **Unconditional interior order lower bound.** For any `G` descending `f` (including `G = 0`),
`orderOfVanishingAt f τ₀ / Nat.card (stabilizer ΓP τ₀)` bounds `order (ofQuotient ⟦τ₀⟧) G` below. -/
theorem div_le_order_ofQuotient_mk
    (hGf : ∀ z₀ : ℍ, ∀ᶠ z : ℍ in 𝓝[≠] z₀, G (ofQuotient (Quotient.mk _ z)) = (f z : OnePoint ℂ))
    (τ₀ : ℍ) :
    ((TauCeti.orderOfVanishingAt f τ₀ / (Nat.card (stabilizer ΓP τ₀) : ℤ) : ℤ) : WithTop ℤ) ≤
      TauCeti.RiemannSurface.MeromorphicFunction.order (ofQuotient (Quotient.mk _ τ₀)) G := by
  rcases eq_or_ne G 0 with rfl | hG
  · simp
  · exact (order_ofQuotient_mk_eq_div hGf hG τ₀).ge

/-- **Cusp order formula.** If `G` agrees with `f` eventually at large normalized heights for a
cusp datum `D`, then `order (ofCusp D.cuspOrbit) G` equals `meromorphicOrderAt` at `0` of the
normalized cusp function of `f`. -/
theorem order_ofCusp_eq_meromorphicOrderAt_cuspFunction (D : ΓP.CuspDatum)
    (hGf : ∀ᶠ z : ℍ in atImInfty,
      G (ofQuotient (Quotient.mk _ (D.scaling⁻¹ • z))) = (f (D.scaling⁻¹ • z) : OnePoint ℂ)) :
    TauCeti.RiemannSurface.MeromorphicFunction.order (ofCusp D.cuspOrbit) G =
      meromorphicOrderAt (UpperHalfPlane.cuspFunction D.width fun z ↦ f (D.scaling⁻¹ • z)) 0 := by
  have hfin : (fun z : ℍ ↦ G.finitePart (ofQuotient (Quotient.mk _ (D.scaling⁻¹ • z))))
      =ᶠ[atImInfty] fun z : ℍ ↦ f (D.scaling⁻¹ • z) :=
    hGf.mono fun _ hz ↦ TauCeti.RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe hz
  rw [← orderTop_laurentQExpansion D G, laurentQExpansion_apply,
    TauCeti.UpperHalfPlane.laurentQExpansion_eq_of_eventuallyEq D.width_pos hfin]
  have hcusp : UpperHalfPlane.cuspFunction D.width
      (fun z ↦ G.finitePart (ofQuotient (Quotient.mk _ (D.scaling⁻¹ • z)))) =ᶠ[𝓝[≠] 0]
      UpperHalfPlane.cuspFunction D.width (fun z ↦ f (D.scaling⁻¹ • z)) := by
    filter_upwards [self_mem_nhdsWithin,
      (tendsto_comap_im_ofComplex.comp (Periodic.invQParam_tendsto D.width_pos)).eventually hfin]
      with q hq hq'
    rw [UpperHalfPlane.cuspFunction, Function.Periodic.cuspFunction_eq_of_ne_zero _ _ hq,
      UpperHalfPlane.cuspFunction, Function.Periodic.cuspFunction_eq_of_ne_zero _ _ hq]
    exact hq'
  exact TauCeti.UpperHalfPlane.orderTop_laurentQExpansion
    ((meromorphicAt_cuspFunction_finitePart D G).congr hcusp)

/-- **Analytic cusp order formula.** When the normalized cusp function of `f` at `D` is analytic at
`q = 0`, `order (ofCusp D.cuspOrbit) G` equals `(analyticOrderAt ... 0).map Nat.cast`. -/
theorem order_ofCusp_eq_analyticOrderAt (D : ΓP.CuspDatum)
    (hGf : ∀ᶠ z : ℍ in atImInfty,
      G (ofQuotient (Quotient.mk _ (D.scaling⁻¹ • z))) = (f (D.scaling⁻¹ • z) : OnePoint ℂ))
    (han : AnalyticAt ℂ (UpperHalfPlane.cuspFunction D.width fun z ↦ f (D.scaling⁻¹ • z)) 0) :
    TauCeti.RiemannSurface.MeromorphicFunction.order (ofCusp D.cuspOrbit) G =
      (analyticOrderAt (UpperHalfPlane.cuspFunction D.width fun z ↦ f (D.scaling⁻¹ • z)) 0).map
        Nat.cast := by
  rw [order_ofCusp_eq_meromorphicOrderAt_cuspFunction D hGf, han.meromorphicOrderAt_eq]

/-- **Comparison of `laurentQExpansion` with `UpperHalfPlane.qExpansion` at `∞`.** For a cusp datum
`D` with `D.scaling = 1` and `D.width = 1`, if `G` agrees with `f` sufficiently high on `ℍ` and
`cuspFunction 1 f` is analytic at `0`, then `laurentQExpansion D G` is the coercion of
`UpperHalfPlane.qExpansion 1 f` to `LaurentSeries ℂ`. -/
theorem laurentQExpansion_eq_qExpansion_of_analyticAt (D : ΓP.CuspDatum)
    (hσ : D.scaling = 1) (hw : D.width = 1)
    (hGf : ∀ᶠ z : ℍ in atImInfty, G (ofQuotient (Quotient.mk _ z)) = (f z : OnePoint ℂ))
    (han : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 f) 0) :
    laurentQExpansion D G = (UpperHalfPlane.qExpansion 1 f : LaurentSeries ℂ) := by
  have hfin : (fun z : ℍ ↦ G.finitePart (ofQuotient (Quotient.mk _ (D.scaling⁻¹ • z))))
      =ᶠ[atImInfty] f := hGf.mono fun z hz ↦ by
    dsimp only; rw [hσ, inv_one, one_smul]
    exact TauCeti.RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe hz
  rw [laurentQExpansion_apply,
    TauCeti.UpperHalfPlane.laurentQExpansion_eq_of_eventuallyEq D.width_pos hfin, hw,
    TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt han]

end OrderAndQExpansion

section CuspZeroDegree

variable {ΔP : Subgroup PSL(2, ℝ)} [DiscreteTopology ΔP] [CompactSpace ΔP.CompactifiedQuotient]

/-- **Cusp-zero degree sum formula.** If a meromorphic function `t` on `ΔP.CompactifiedQuotient`
vanishes nowhere on `ℍ` and vanishes at every cusp `C : ΔP.CuspOrbit`, then its degree equals the
sum of its local multiplicities across all cusps. -/
theorem degree_eq_finsum_cusps_of_zeros_at_cusps
    {t : TauCeti.RiemannSurface.MeromorphicFunction ΔP.CompactifiedQuotient}
    (hH : ∀ z : ℍ, t (ofQuotient (Quotient.mk _ z)) ≠ ((0 : ℂ) : OnePoint ℂ))
    (hcusp : ∀ C : ΔP.CuspOrbit, t (ofCusp C) = ((0 : ℂ) : OnePoint ℂ)) :
    TauCeti.RiemannSurface.degree (t : ΔP.CompactifiedQuotient → OnePoint ℂ) =
      ∑ᶠ C : ΔP.CuspOrbit,
        TauCeti.RiemannSurface.localMultiplicity
          (t : ΔP.CompactifiedQuotient → OnePoint ℂ) (ofCusp C) := by
  have hfin_cusp : Finite ΔP.CuspOrbit := finite_cuspOrbit
  rcases isEmpty_or_nonempty ΔP.CuspOrbit with hemp | hne_cusp
  · have hno_zero : ∀ x : ΔP.CompactifiedQuotient, t x ≠ ((0 : ℂ) : OnePoint ℂ) := fun x ↦ by
      cases x with
      | ofQuotient p => exact Quotient.inductionOn p hH
      | ofCusp C => exact hemp.elim C
    have hconst : ∀ x₁ x₂ : ΔP.CompactifiedQuotient, t x₁ = t x₂ := by
      by_contra! hne
      let φ := TauCeti.RiemannSurface.FiniteHolomorphicMap.ofMDifferentiable t.mdifferentiable hne
      obtain ⟨x, hx⟩ := φ.surjective ((0 : ℂ) : OnePoint ℂ)
      rw [TauCeti.RiemannSurface.FiniteHolomorphicMap.coe_ofMDifferentiable] at hx
      exact hno_zero x hx
    have heq : (t : ΔP.CompactifiedQuotient → OnePoint ℂ) =
        fun _ ↦ t (ofQuotient (Quotient.mk _ UpperHalfPlane.I)) := funext fun x ↦ hconst x _
    rw [TauCeti.RiemannSurface.degree_def, finsum_of_isEmpty]
    have hfib (y : OnePoint ℂ) : TauCeti.RiemannSurface.fiberMultiplicitySum
        (t : ΔP.CompactifiedQuotient → OnePoint ℂ) y = 0 := by
      rw [TauCeti.RiemannSurface.fiberMultiplicitySum_def, heq]
      exact finsum_mem_eq_zero_of_forall_eq_zero fun x _ ↦
        TauCeti.RiemannSurface.localMultiplicity_const _ x
    simp only [hfib, ciSup_const]
  · obtain ⟨C₀⟩ := hne_cusp
    have hne : ∃ x₁ x₂ : ΔP.CompactifiedQuotient, t x₁ ≠ t x₂ :=
      ⟨ofCusp C₀, ofQuotient (Quotient.mk _ UpperHalfPlane.I),
        fun h ↦ hH UpperHalfPlane.I (h.symm.trans (hcusp C₀))⟩
    let φ := TauCeti.RiemannSurface.FiniteHolomorphicMap.ofMDifferentiable t.mdifferentiable hne
    have hφ_coe : ⇑φ = ⇑t :=
      TauCeti.RiemannSurface.FiniteHolomorphicMap.coe_ofMDifferentiable _ _
    have hdeg := TauCeti.RiemannSurface.fiberMultiplicitySum_eq_degree φ.holomorphic
      φ.not_eventuallyConst ((0 : ℂ) : OnePoint ℂ)
    rw [hφ_coe] at hdeg
    have hpre : (t : ΔP.CompactifiedQuotient → OnePoint ℂ) ⁻¹' {((0 : ℂ) : OnePoint ℂ)} =
        Set.range (ofCusp : ΔP.CuspOrbit → ΔP.CompactifiedQuotient) := by
      ext x; cases x with
      | ofQuotient p =>
        induction p using Quotient.inductionOn with
        | h z =>
          simp only [mem_preimage, mem_singleton_iff, mem_range]
          exact ⟨fun hz ↦ (hH z hz).elim, fun ⟨_, hC⟩ ↦ by cases hC⟩
      | ofCusp C =>
        simp only [mem_preimage, mem_singleton_iff, mem_range, hcusp C, true_iff]
        exact ⟨C, rfl⟩
    rw [← hdeg, TauCeti.RiemannSurface.fiberMultiplicitySum_def, hpre,
      finsum_mem_range fun _ _ h ↦ ofCusp.inj h]

/-- **Cusp-zero degree counting for simple cusp zeros.** If `t : MeromorphicFunction
ΔP.CompactifiedQuotient` vanishes nowhere on `ℍ` and has a simple zero (`t (ofCusp C) = 0` and
`localMultiplicity t (ofCusp C) = 1`) at every cusp `C : ΔP.CuspOrbit`, then `degree t =
Nat.card ΔP.CuspOrbit`. -/
theorem degree_eq_card_cusps_of_zeros_at_cusps
    {t : TauCeti.RiemannSurface.MeromorphicFunction ΔP.CompactifiedQuotient}
    (hH : ∀ z : ℍ, t (ofQuotient (Quotient.mk _ z)) ≠ ((0 : ℂ) : OnePoint ℂ))
    (hcusp : ∀ C : ΔP.CuspOrbit, t (ofCusp C) = ((0 : ℂ) : OnePoint ℂ))
    (hmult : ∀ C : ΔP.CuspOrbit,
      TauCeti.RiemannSurface.localMultiplicity
        (t : ΔP.CompactifiedQuotient → OnePoint ℂ) (ofCusp C) = 1) :
    TauCeti.RiemannSurface.degree (t : ΔP.CompactifiedQuotient → OnePoint ℂ) =
      Nat.card ΔP.CuspOrbit := by
  have hfin_cusp : Finite ΔP.CuspOrbit := finite_cuspOrbit
  let hft : Fintype ΔP.CuspOrbit := Fintype.ofFinite ΔP.CuspOrbit
  rw [degree_eq_finsum_cusps_of_zeros_at_cusps hH hcusp]
  simp only [hmult, finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_one, Nat.card_eq_fintype_card]

/-- Variant of `degree_eq_card_cusps_of_zeros_at_cusps` phrased directly in terms of
`MeromorphicFunction.order (ofCusp C) t = 1` at every cusp `C : ΔP.CuspOrbit`. -/
theorem degree_eq_card_cusps_of_order_eq_one_at_cusps
    {t : TauCeti.RiemannSurface.MeromorphicFunction ΔP.CompactifiedQuotient}
    (hH : ∀ z : ℍ, t (ofQuotient (Quotient.mk _ z)) ≠ ((0 : ℂ) : OnePoint ℂ))
    (hord : ∀ C : ΔP.CuspOrbit,
      TauCeti.RiemannSurface.MeromorphicFunction.order (ofCusp C) t = 1) :
    TauCeti.RiemannSurface.degree (t : ΔP.CompactifiedQuotient → OnePoint ℂ) =
      Nat.card ΔP.CuspOrbit := by
  have ht_ne : t ≠ 0 := fun h0 ↦ by
    have hI := hH UpperHalfPlane.I
    rw [h0, TauCeti.RiemannSurface.MeromorphicFunction.coe_zero] at hI
    exact hI rfl
  have hcusp : ∀ C : ΔP.CuspOrbit, t (ofCusp C) = ((0 : ℂ) : OnePoint ℂ) := fun C ↦
    TauCeti.RiemannSurface.MeromorphicFunction.order_pos_iff.mp (by rw [hord C]; exact zero_lt_one)
  refine degree_eq_card_cusps_of_zeros_at_cusps hH hcusp fun C ↦ ?_
  have heq := TauCeti.RiemannSurface.MeromorphicFunction.order_eq_localMultiplicity_of_eq_zero
    ht_ne (hcusp C)
  rw [hord C, ← WithTop.coe_one] at heq
  exact Int.ofNat.inj (WithTop.coe_injective heq.symm)

end CuspZeroDegree

end CompactifiedQuotient

/-- **Meromorphic modular quotient descent.** Let `Γ ≤ GL(2, ℝ)` be an arithmetic determinant-one
subgroup, and let `f : ℍ → ℂ` be `Γ`-invariant, meromorphic on `ℍ`, and eventually holomorphic with
at most exponential growth in a normalized cusp coordinate at each cusp orbit of
`Γ.detOnePSLImage`. Then `f` descends to a meromorphic function `G` on the compactified modular
curve `Γ.detOnePSLImage.CompactifiedQuotient` agreeing with `f` on every punctured neighborhood on
`ℍ` and at every point of `ℍ` where `f` is continuous. -/
theorem exists_meromorphicFunction_of_modular_quotient {Γ : Subgroup (GL (Fin 2) ℝ)}
    [Γ.HasDetOne] [Γ.IsArithmetic] {f : ℍ → ℂ}
    (hinv : ∀ γ ∈ Γ, ∀ z : ℍ, f (γ • z) = f z)
    (hmero : ∀ z : ℍ, TauCeti.RiemannSurface.MeromorphicAt f z)
    (hgrowth : ∀ C : Γ.detOnePSLImage.CuspOrbit,
      ∃ (D : Γ.detOnePSLImage.CuspDatum) (K : ℤ), D.cuspOrbit = C ∧
        (∀ᶠ z in atImInfty, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f (D.scaling⁻¹ • z)) ∧
        (fun z : ℍ ↦ f (D.scaling⁻¹ • z)) =O[atImInfty]
          fun z ↦ Real.exp (2 * Real.pi * K * z.im / D.width)) :
    ∃ G : TauCeti.RiemannSurface.MeromorphicFunction Γ.detOnePSLImage.CompactifiedQuotient,
      (∀ z₀ : ℍ, ∀ᶠ z : ℍ in 𝓝[≠] z₀,
        G (.ofQuotient (Quotient.mk _ z)) = (f z : OnePoint ℂ)) ∧
      (∀ z : ℍ, ContinuousAt f z →
        G (.ofQuotient (Quotient.mk _ z)) = (f z : OnePoint ℂ)) := by
  have hinvP : ∀ (p : Γ.detOnePSLImage) (z : ℍ), f (p • z) = f z := fun p z ↦ by
    obtain ⟨γ, hγ, hpz⟩ := detOnePSLImage_smul_eq p z
    rw [hpz, hinv γ hγ z]
  obtain ⟨F, hF, hpull⟩ :=
    TauCeti.Fuchsian.exists_meromorphicAt_comp_ofQuotient hinvP hmero hgrowth
  let G := TauCeti.RiemannSurface.MeromorphicFunction.ofMeromorphic hF
  have hGf : ∀ z₀ : ℍ, ∀ᶠ z : ℍ in 𝓝[≠] z₀,
      G (.ofQuotient (Quotient.mk _ z)) = (f z : OnePoint ℂ) := fun z₀ ↦ by
    let π : ℍ → Γ.detOnePSLImage.CompactifiedQuotient :=
      CompactifiedQuotient.ofQuotient ∘ Quotient.mk _
    have hπcont : Continuous π :=
      CompactifiedQuotient.continuous_ofQuotient.comp continuous_quotient_mk'
    obtain ⟨U, hU, -, -, -, hUx, -⟩ :=
      TauCeti.RiemannSurface.exists_nhds_localMultiplicity_fiber_sum
        (.of_forall (mdifferentiable_quotientMk Γ.detOnePSLImage))
        (Γ.detOnePSLImage.not_eventuallyConst_quotientMk z₀) univ_mem
    have hπne : ∀ᶠ z : ℍ in 𝓝[≠] z₀, π z ≠ π z₀ := by
      filter_upwards [nhdsWithin_le_nhds hU, self_mem_nhdsWithin] with z hzU hzne hπeq
      have hmem : z ∈ Quotient.mk _ ⁻¹' {Quotient.mk (orbitRel Γ.detOnePSLImage ℍ) z₀} ∩ U :=
        ⟨CompactifiedQuotient.ofQuotient_injective hπeq, hzU⟩
      rw [hUx, mem_singleton_iff] at hmem
      exact hzne hmem
    have hπtend : Tendsto π (𝓝[≠] z₀) (𝓝[≠] (π z₀)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hπcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, hπne⟩
    filter_upwards [hπtend.eventually (TauCeti.RiemannSurface.eventually_sphereMap_eq (hF (π z₀)))]
      with z hz
    rw [TauCeti.RiemannSurface.MeromorphicFunction.coe_ofMeromorphic]
    exact hz.trans (congrArg OnePoint.some (congrFun hpull z))
  exact ⟨G, hGf, fun _ ↦ CompactifiedQuotient.apply_ofQuotient_mk_of_continuousAt hGf⟩

end Subgroup

/-! ### Descent of Equal-Weight Modular Form Quotients -/

namespace ModularForm

private theorem exists_cuspDatum_growth_div {Γ : Subgroup (GL (Fin 2) ℝ)}
    [Γ.HasDetOne] [Γ.IsArithmetic] {k : ℤ} (F Z : ModularForm Γ k)
    (hinv : ∀ γ ∈ Γ, ∀ z : ℍ, F (γ • z) / Z (γ • z) = F z / Z z)
    (C : Γ.detOnePSLImage.CuspOrbit) :
    ∃ (D : Γ.detOnePSLImage.CuspDatum) (K : ℤ), D.cuspOrbit = C ∧
      (∀ᶠ z in atImInfty,
        MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun w ↦ F w / Z w) (D.scaling⁻¹ • z)) ∧
      (fun z : ℍ ↦ F (D.scaling⁻¹ • z) / Z (D.scaling⁻¹ • z)) =O[atImInfty]
        fun z ↦ Real.exp (2 * Real.pi * K * z.im / D.width) := by
  let f : ℍ → ℂ := fun z ↦ F z / Z z
  obtain ⟨c, rfl⟩ := Subgroup.cuspOrbitMk_surjective C
  let H : Subgroup SL(2, ℤ) := Γ.comap (Matrix.SpecialLinearGroup.mapGL ℝ)
  have hrel : (H.map sl2zToPSL2R).IsFiniteRelIndex Γ.detOnePSLImage := by
    rw [← Subgroup.detOnePSLImage_inf_SL2Z_eq Γ]; infer_instance
  have hleH : H.map sl2zToPSL2R ≤ Γ.detOnePSLImage :=
    Subgroup.map_sl2zToPSL2R_le_detOnePSLImage
      (Subgroup.map_comap_le (Matrix.SpecialLinearGroup.mapGL ℝ) Γ)
  have hcH : (H.map sl2zToPSL2R).IsCuspPoint (c : OnePoint ℝ) :=
    (Subgroup.isCuspPoint_iff_of_isFiniteRelIndex hleH).mpr (Subgroup.mem_cuspPoints.mp c.property)
  obtain ⟨p, hp⟩ := mem_orbit_iff.mp
    ((H.isCuspPoint_map_sl2zToPSL2R_iff_orbit_infty (c : OnePoint ℝ)).mp hcH)
  obtain ⟨q, hq⟩ := p.property
  induction q using QuotientGroup.induction_on with
  | H a =>
    have hsc : sl2zToPSL2R a⁻¹ • (c : OnePoint ℝ) = ∞ := by
      rw [map_inv, inv_smul_eq_iff, ← psl2zToPSL2R_mk, hq]; exact hp.symm
    obtain ⟨D, hDc, hDσ⟩ := (Subgroup.mem_cuspPoints.mp c.property).exists_cuspDatum hsc
    have hDO : D.cuspOrbit = Γ.detOnePSLImage.cuspOrbitMk c := Subtype.ext (by simp [hDc])
    let aℚ : GL (Fin 2) ℚ := Matrix.SpecialLinearGroup.mapGL ℚ a
    let gₐ : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.mapGL ℝ a
    have hgₐ_eq : gₐ = Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) aℚ :=
      Units.ext <| Matrix.ext fun i j ↦ by simp [gₐ, aℚ]
    have harith' : (ConjAct.toConjAct gₐ⁻¹ • Γ).IsArithmetic := by
      rw [hgₐ_eq, ← map_inv]; exact Subgroup.IsArithmetic.conj Γ aℚ⁻¹
    let F' : ModularForm (ConjAct.toConjAct gₐ⁻¹ • Γ) k := ModularForm.translate F gₐ
    let Z' : ModularForm (ConjAct.toConjAct gₐ⁻¹ • Γ) k := ModularForm.translate Z gₐ
    have hdet_gₐ : 0 < (gₐ.det : ℝ) := by simp [gₐ]
    have hfeq : (fun z : ℍ ↦ f (D.scaling⁻¹ • z)) = fun z : ℍ ↦ F' z / Z' z := funext fun z ↦ by
      have hsmul : D.scaling⁻¹ • z = gₐ • z := by
        rw [hDσ, map_inv, inv_inv, UpperHalfPlane.sl2zToPSL2R_smul]; rfl
      have hden : denom gₐ z ^ (-k) ≠ 0 := zpow_ne_zero (-k) (denom_ne_zero gₐ z)
      change f (D.scaling⁻¹ • z) = ((F : ℍ → ℂ) ∣[k] gₐ) z / ((Z : ℍ → ℂ) ∣[k] gₐ) z
      rw [hsmul, ModularForm.slash_apply_of_det_pos k hdet_gₐ,
        ModularForm.slash_apply_of_det_pos k hdet_gₐ]
      have hd1 : (gₐ.det : ℝ) = 1 := by simp [gₐ]
      simp only [hd1, abs_one, Complex.ofReal_one, one_zpow, mul_one, f]
      rw [mul_div_mul_right _ _ hden]
    have hw_per : D.width ∈ (ConjAct.toConjAct gₐ⁻¹ • Γ).periods := by
      rw [← Subgroup.mem_detOnePSLImage_upperRightHom_iff, ← D.scaling_mul_generator_mul_inv]
      obtain ⟨γ, hγ, hγp⟩ := Subgroup.mem_detOnePSLImage_iff.mp D.generator.property
      have hmem' : gₐ⁻¹ * γ * gₐ ∈ ConjAct.toConjAct gₐ⁻¹ • Γ := by
        rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, map_inv, inv_inv, ConjAct.toConjAct_smul]
        simpa [mul_assoc] using hγ
      refine Subgroup.mem_detOnePSLImage_iff.mpr ⟨gₐ⁻¹ * γ * gₐ, hmem',
        eq_of_smul_eq_smul (α := ℍ) fun z ↦ ?_⟩
      rw [Matrix.GLPos.toPSL_smul, Subgroup.smul_def, mul_smul, mul_smul, hDσ,
        map_inv, inv_inv, ← hγp, mul_smul, mul_smul, ← map_inv, ← map_inv,
        UpperHalfPlane.sl2zToPSL2R_smul, Matrix.GLPos.toPSL_smul,
        UpperHalfPlane.sl2zToPSL2R_smul]
      rfl
    have h2w : 2 * D.width ∈ (ConjAct.toConjAct gₐ⁻¹ • Γ).strictPeriods := by
      rw [Subgroup.periods, Subgroup.mem_strictPeriods_iff, Subgroup.mem_adjoinNegOne_iff] at hw_per
      rw [Subgroup.mem_strictPeriods_iff, show (2 : ℝ) * D.width = D.width + D.width by ring,
        AddChar.map_add_eq_mul]
      rcases hw_per with hw1 | hw1
      · exact mul_mem hw1 hw1
      · simpa only [neg_mul_neg] using mul_mem hw1 hw1
    have h2w_pos : 0 < 2 * D.width := by linarith [D.width_pos]
    have hmero2 : MeromorphicAt (cuspFunction (2 * D.width) (fun z ↦ F' z / Z' z)) 0 :=
      TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_div
        (ModularFormClass.analyticAt_cuspFunction_zero F' h2w_pos h2w).meromorphicAt
        (ModularFormClass.analyticAt_cuspFunction_zero Z' h2w_pos h2w).meromorphicAt
    have hstab_inv : ∀ (g : stabilizer Γ.detOnePSLImage D.cusp) (z : ℍ), f (g • z) = f z :=
      fun g z ↦ by
        obtain ⟨γ, hγ, hgz⟩ := Subgroup.detOnePSLImage_smul_eq g.val z
        exact (congrArg f hgz).trans (hinv γ hγ z)
    have hmeroD : MeromorphicAt (TauCeti.Subgroup.CuspDatum.cuspExtension D f) 0 := by
      rw [TauCeti.Subgroup.CuspDatum.cuspExtension_def]
      have hperD : Periodic ((fun z : ℍ ↦ f (D.scaling⁻¹ • z)) ∘ ofComplex) D.width :=
        TauCeti.Subgroup.CuspDatum.periodic_comp_ofComplex_inv_smul D f hstab_inv
      have hpow2 : (fun u : ℂ ↦
          cuspFunction D.width (fun z ↦ f (D.scaling⁻¹ • z)) (u ^ 2)) =ᶠ[𝓝[≠] 0]
          cuspFunction (2 * D.width) (fun z ↦ F' z / Z' z) := by
        rw [← hfeq]
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with u hu0 hub
        let τ : ℍ := ⟨Periodic.invQParam (2 * D.width) u,
          Periodic.im_invQParam_pos_of_norm_lt_one h2w_pos (mem_ball_zero_iff.mp hub) hu0⟩
        have hqτ : Periodic.qParam (2 * D.width) τ = u :=
          Periodic.qParam_right_inv h2w_pos.ne' hu0
        have hqτ2 : Periodic.qParam D.width τ = u ^ 2 := by
          rw [← hqτ, ← TauCeti.Periodic.qParam_nat_mul_pow (by decide : (2 : ℕ) ≠ 0)]; simp
        have hper2 : Periodic ((fun z : ℍ ↦ f (D.scaling⁻¹ • z)) ∘ ofComplex)
            ((2 * D.width : ℝ) : ℂ) := fun w ↦ by
          rw [Complex.ofReal_mul, Complex.ofReal_ofNat, two_mul, ← add_assoc, hperD, hperD]
        have heq1 := UpperHalfPlane.eq_cuspFunction τ D.width_pos.ne' hperD
        have heq2 := UpperHalfPlane.eq_cuspFunction τ h2w_pos.ne' hper2
        rw [hqτ2] at heq1; rw [hqτ] at heq2
        exact heq1.trans heq2.symm
      have hm2 : NeZero (2 : ℕ) := ⟨by decide⟩
      have hd := TauCeti.meromorphicAt_descendPow (m := 2) (hmero2.congr hpow2.symm)
        (.of_forall fun u ζ ↦ congrArg _ (rootsOfUnity.smul_pow ζ u))
      rwa [TauCeti.descendPow_comp_pow] at hd
    obtain ⟨hholD, K, hKD⟩ :=
      (TauCeti.Subgroup.CuspDatum.meromorphicAt_cuspExtension_zero_iff D f hstab_inv).mp hmeroD
    exact ⟨D, K, hDO, hholD, hKD⟩

/-- **Meromorphic descent of a ratio of equal-weight modular forms.** For an arithmetic
determinant-one subgroup `Γ ≤ GL(2, ℝ)`, the pointwise ratio `F / Z` of any two modular forms
`F Z : ModularForm Γ k` of weight `k` descends to a meromorphic function `G` on
`Γ.detOnePSLImage.CompactifiedQuotient` agreeing with `F / Z` on every punctured neighborhood on
`ℍ` and at every point `z ∈ ℍ` where `Z z ≠ 0`. -/
theorem exists_meromorphicFunction_div {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne] [Γ.IsArithmetic]
    {k : ℤ} (F Z : ModularForm Γ k) :
    ∃ G : TauCeti.RiemannSurface.MeromorphicFunction Γ.detOnePSLImage.CompactifiedQuotient,
      (∀ z₀ : ℍ, ∀ᶠ z : ℍ in 𝓝[≠] z₀,
        G (.ofQuotient (Quotient.mk _ z)) = ((F z / Z z : ℂ) : OnePoint ℂ)) ∧
      (∀ z : ℍ, Z z ≠ 0 →
        G (.ofQuotient (Quotient.mk _ z)) = ((F z / Z z : ℂ) : OnePoint ℂ)) := by
  have hinv : ∀ γ ∈ Γ, ∀ z : ℍ, F (γ • z) / Z (γ • z) = F z / Z z := fun γ hγ z ↦ by
    have hdet : 0 < (γ.det : ℝ) := by rw [Subgroup.HasDetOne.det_eq hγ]; exact zero_lt_one
    have hFγ := congrFun (SlashInvariantFormClass.slash_action_eq F γ hγ) z
    have hZγ := congrFun (SlashInvariantFormClass.slash_action_eq Z γ hγ) z
    rw [ModularForm.slash_apply_of_det_pos k hdet, Subgroup.HasDetOne.det_eq hγ] at hFγ hZγ
    simp only [Units.val_one, abs_one, Complex.ofReal_one, one_zpow, mul_one] at hFγ hZγ
    rw [← hFγ, ← hZγ, mul_div_mul_right _ _ (zpow_ne_zero (-k) (denom_ne_zero γ z))]
  have hmero : ∀ z : ℍ, TauCeti.RiemannSurface.MeromorphicAt (fun w ↦ F w / Z w) z := fun z ↦ by
    rw [TauCeti.UpperHalfPlane.meromorphicAt_iff_meromorphicAt_comp_ofComplex]
    exact (TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex F.holo' z.im_pos).meromorphicAt.div
      (TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex Z.holo' z.im_pos).meromorphicAt
  obtain ⟨G, hGf, hGcont⟩ := Subgroup.exists_meromorphicFunction_of_modular_quotient hinv hmero
    (exists_cuspDatum_growth_div F Z hinv)
  exact ⟨G, hGf, fun z hZz ↦
    hGcont z (F.holo'.continuous.continuousAt.div Z.holo'.continuous.continuousAt hZz)⟩

private theorem eventually_comp_ofComplex_ne_zero {g : ℍ → ℂ} (hg : MDiff g) (hg0 : g ≠ 0)
    (z : ℍ) : ∀ᶠ w : ℂ in 𝓝[≠] (z : ℂ), (g ∘ ofComplex) w ≠ 0 := by
  by_contra hnot
  have hfreq : ∃ᶠ w : ℂ in 𝓝[≠] (z : ℂ), (g ∘ ofComplex) w = 0 := by
    simpa only [not_eventually, not_not] using hnot
  have hacc : AccPt (z : ℂ) (Filter.principal {w : ℂ | 0 < w.im ∧ (g ∘ ofComplex) w = 0}) :=
    accPt_iff_frequently_nhdsNE.mpr <|
      (hfreq.and_eventually
        (nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos))).mono
        fun _ hw ↦ ⟨hw.2, hw.1⟩
  exact TauCeti.UpperHalfPlane.not_accPt_zeros_comp_ofComplex hg hg0 z.im_pos hacc

private theorem meromorphicOrderAt_comp_ofComplex_ne_top {g : ℍ → ℂ} (hg : MDiff g)
    (hg0 : g ≠ 0) (z : ℍ) : meromorphicOrderAt (g ∘ ofComplex) (z : ℂ) ≠ ⊤ := fun ht ↦ by
  obtain ⟨w₀, hw₀⟩ :=
    ((meromorphicOrderAt_eq_top_iff.mp ht).and (eventually_comp_ofComplex_ne_zero hg hg0 z)).exists
  exact hw₀.2 hw₀.1

/-- **Interior order formula for a ratio of nonzero equal-weight modular forms.** For `F ≠ 0` and
`Z ≠ 0` in `ModularForm Γ k`, any meromorphic function `G` descending `F / Z` satisfies
`order (ofQuotient ⟦τ₀⟧) G = (orderOfVanishingAt F τ₀ - orderOfVanishingAt Z τ₀) / |Stab(τ₀)|`. -/
theorem order_ofQuotient_mk_div {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne] [Γ.IsArithmetic]
    {k : ℤ} {F Z : ModularForm Γ k} (hF : F ≠ 0) (hZ : Z ≠ 0)
    {G : TauCeti.RiemannSurface.MeromorphicFunction Γ.detOnePSLImage.CompactifiedQuotient}
    (hG : ∀ z₀ : ℍ, ∀ᶠ z : ℍ in 𝓝[≠] z₀,
      G (.ofQuotient (Quotient.mk _ z)) = ((F z / Z z : ℂ) : OnePoint ℂ)) (τ₀ : ℍ) :
    TauCeti.RiemannSurface.MeromorphicFunction.order (.ofQuotient (Quotient.mk _ τ₀)) G =
      (((TauCeti.orderOfVanishingAt F τ₀ - TauCeti.orderOfVanishingAt Z τ₀) /
        (Nat.card (stabilizer Γ.detOnePSLImage τ₀) : ℤ) : ℤ) : WithTop ℤ) := by
  have hFne : (F : ℍ → ℂ) ≠ 0 := DFunLike.coe_injective.ne hF
  have hZne : (Z : ℍ → ℂ) ≠ 0 := DFunLike.coe_injective.ne hZ
  obtain ⟨z₁, hz₁⟩ := Function.ne_iff.mp hFne
  have hF_ev : ∀ᶠ w : ℂ in 𝓝[≠] (z₁ : ℂ), (F ∘ ofComplex) w ≠ 0 :=
    nhdsWithin_le_nhds <|
      (TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex F.holo'
        z₁.im_pos).continuousAt.eventually_ne (by simpa [ofComplex_apply] using hz₁)
  have him_ev : ∀ᶠ w : ℂ in 𝓝[≠] (z₁ : ℂ), 0 < w.im :=
    eventually_nhdsWithin_of_eventually_nhds (isOpen_upperHalfPlaneSet.mem_nhds z₁.im_pos)
  obtain ⟨w, hw_im, hwZ, hwF⟩ :=
    (him_ev.and ((eventually_comp_ofComplex_ne_zero Z.holo' hZne z₁).and hF_ev)).exists
  let z₂ : ℍ := ⟨w, hw_im⟩
  have hFz₂ : F z₂ ≠ 0 := by simpa [z₂, ofComplex_apply_of_im_pos hw_im] using hwF
  have hZz₂ : Z z₂ ≠ 0 := by simpa [z₂, ofComplex_apply_of_im_pos hw_im] using hwZ
  have hGz₂ : G (.ofQuotient (Quotient.mk _ z₂)) = ((F z₂ / Z z₂ : ℂ) : OnePoint ℂ) :=
    Subgroup.CompactifiedQuotient.apply_ofQuotient_mk_of_continuousAt hG
      (F.holo'.continuous.continuousAt.div Z.holo'.continuous.continuousAt hZz₂)
  have hG_ne : G ≠ 0 := fun h0 ↦ by
    rw [h0, TauCeti.RiemannSurface.MeromorphicFunction.coe_zero] at hGz₂
    exact div_ne_zero hFz₂ hZz₂ (OnePoint.coe_injective hGz₂).symm
  rw [Subgroup.CompactifiedQuotient.order_ofQuotient_mk_eq_div hG hG_ne τ₀]
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp
    (meromorphicOrderAt_comp_ofComplex_ne_top (ModularFormClass.holo F) hFne τ₀)
  obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp
    (meromorphicOrderAt_comp_ofComplex_ne_top (ModularFormClass.holo Z) hZne τ₀)
  have hdiv : ((fun z : ℍ ↦ F z / Z z) ∘ ofComplex) = (F ∘ ofComplex) * (Z ∘ ofComplex)⁻¹ := by
    funext w; simp [div_eq_mul_inv]
  have hord_div : TauCeti.orderOfVanishingAt (fun z ↦ F z / Z z) τ₀ =
      TauCeti.orderOfVanishingAt F τ₀ - TauCeti.orderOfVanishingAt Z τ₀ := by
    rw [TauCeti.orderOfVanishingAt_def, TauCeti.orderOfVanishingAt_def,
      TauCeti.orderOfVanishingAt_def, hdiv,
      meromorphicOrderAt_mul
        (TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex
          (ModularFormClass.holo F) τ₀.im_pos).meromorphicAt
        (TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex
          (ModularFormClass.holo Z) τ₀.im_pos).meromorphicAt.inv,
      meromorphicOrderAt_inv, ← ha, ← hb, ← WithTop.LinearOrderedAddCommGroup.coe_neg,
      ← WithTop.coe_add, WithTop.untop₀_coe, WithTop.untop₀_coe, WithTop.untop₀_coe,
      sub_eq_add_neg]
  rw [hord_div]

end ModularForm
