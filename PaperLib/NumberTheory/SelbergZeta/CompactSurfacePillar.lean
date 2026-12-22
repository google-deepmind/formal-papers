module

public import PaperLib.Analysis.SpecialFunctions.MultipleSine.Basic
public import PaperLib.NumberTheory.SelbergZeta.Defs

import PaperLib.NumberTheory.LSeries.SelbergZeta.AnalyticContinuation
import PaperLib.NumberTheory.LSeries.SelbergZeta.GaussBonnet
import PaperLib.NumberTheory.LSeries.SelbergZeta.OrbitCounting

/-!
# Selberg's Analytic Continuation and Functional Equation for Compact Hyperbolic Surfaces

This module proves Selberg's compact-surface theorem for cocompact torsion-free Fuchsian groups
`Γ ≤ PSL(2, ℝ)` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), derives
its consequences for the Selberg zeta function `selbergZeta Γ` and the simple (Ruelle-type)
Selberg zeta ratio `simpleSelbergZeta Γ`, and records base-case and hypothesis-sharpness results.

## Main results

Inside `namespace PaperLib.NumberTheory.SelbergZeta`:

- **Base case and hypothesis-sharpness results**:
  `selbergZeta_bot_fails_simple_zero`,
  `selbergZeta_hyperbolicSurfaceGroup_genus_two_covolume`,
  `not_isCocompactTorsionFree_ellipticRotationGroup_and_cyclicHyperbolicGroup`.
- **Main theorem**:
  `selberg_compactSurface_analyticContinuation`.
- **Corollaries**:
  `two_le_surfaceGenus`, `covolume_eq_surfaceGenus`,
  `summable_primitiveGeodesic_norm_rpow_neg`, `differentiable_selbergZeta`,
  `selbergZeta_eq_selbergEulerProduct`, `selbergZeta_ne_zero_of_one_lt_re`,
  `analyticOrderAt_selbergZeta_one`, `selbergZeta_one`,
  `selbergZeta_one_sub_eq_exp_phase`, `meromorphic_simpleSelbergZeta`,
  `simpleSelbergZeta_eq_simpleEulerProduct`, `analyticAt_simpleSelbergZeta_of_one_lt_re`,
  `simpleSelbergZeta_ne_zero_of_one_lt_re`, `meromorphicOrderAt_simpleSelbergZeta_one`,
  `meromorphicOrderAt_simpleSelbergZeta_of_one_lt_re`,
  `meromorphicOrderAt_selbergZeta_ne_top`, `meromorphicOrderAt_simpleSelbergZeta_ne_top`.

## References

- A. Selberg, *Harmonic analysis and discontinuous groups in weakly symmetric Riemannian spaces
  with applications to Dirichlet series*, J. Indian Math. Soc. **20** (1956), 47–87,
  DOI `10.18311/jims/1956/16985`.
- H. P. McKean, *Selberg's trace formula as applied to a compact Riemann surface*, Comm. Pure Appl.
  Math. **25** (1972), 225–246, DOI `10.1002/cpa.3160250302`.
- D. A. Hejhal, *The Selberg Trace Formula for $\mathrm{PSL}(2, \mathbb{R})$, Vol. 1*,
  Lecture Notes in Mathematics **548**, Springer (1976), Chapter 2, Theorems 4.11–4.12.
- H. Iwaniec, *Spectral Methods of Automorphic Forms*, Graduate Studies in Mathematics **53**,
  AMS (2002), DOI `10.1090/gsm/053`.
- P. Buser, *Geometry and Spectra of Compact Riemann Surfaces*, Birkhäuser (2010),
  DOI `10.1007/978-0-8176-4992-0`.
* Shin-ya Koyama, Nobushige Kurokawa, *Functional equations for Selberg zeta functions with Tate
  motives*, arXiv:2011.08429 (2020) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory TauCeti.Fuchsian UpperHalfPlane
open scoped MatrixGroups

namespace PaperLib.NumberTheory.SelbergZeta

/-! ### 1. Base Case and Hypothesis-Sharpness Witnesses (under standard Lean axioms) -/

section BaseCasesAndSharpness

/-- **Sharpness (dropping cocompactness).** The trivial subgroup `⊥ ≤ PSL(2, ℝ)` is not cocompact
torsion-free; its canonical Selberg zeta function is entire and agrees with `selbergEulerProduct ⊥`
on `{Re(s) > 1}`, yet fails to have a simple zero at `s = 1`. -/
theorem selbergZeta_bot_fails_simple_zero :
    ¬ IsCocompactTorsionFree (⊥ : Subgroup PSL(2, ℝ)) ∧
    Differentiable ℂ (selbergZeta (⊥ : Subgroup PSL(2, ℝ))) ∧
    (∀ s : ℂ, 1 < s.re →
      selbergZeta (⊥ : Subgroup PSL(2, ℝ)) s = selbergEulerProduct (⊥ : Subgroup PSL(2, ℝ)) s) ∧
    analyticOrderAt (selbergZeta (⊥ : Subgroup PSL(2, ℝ))) 1 ≠ 1 := by
  refine ⟨not_isCocompactTorsionFree_bot, ?_, fun s _ ↦ ?_,
    analyticOrderAt_selbergZeta_bot_one_ne_one⟩
  · rw [selbergZeta_bot]
    exact differentiable_const 1
  · rw [selbergZeta_bot, selbergEulerProduct_bot]
    rfl

/-- **Concrete genus-`2` base case.** The explicit regular-octagon hyperbolic surface group
`TauCeti.UpperHalfPlane.hyperbolicSurfaceGroup (g := 2) le_rfl` is cocompact and torsion-free, has
canonical genus `2`, has hyperbolic covolume `4π`, and admits a primitive closed geodesic. -/
theorem selbergZeta_hyperbolicSurfaceGroup_genus_two_covolume :
    IsCocompactTorsionFree (TauCeti.UpperHalfPlane.hyperbolicSurfaceGroup (g := 2) le_rfl) ∧
    surfaceGenus (TauCeti.UpperHalfPlane.hyperbolicSurfaceGroup (g := 2) le_rfl) = 2 ∧
    MeasureTheory.covolume (TauCeti.UpperHalfPlane.hyperbolicSurfaceGroup (g := 2) le_rfl) ℍ =
      ENNReal.ofReal (4 * Real.pi) ∧
    Nonempty
      (PrimitiveGeodesic (TauCeti.UpperHalfPlane.hyperbolicSurfaceGroup (g := 2) le_rfl)) := by
  refine ⟨inferInstance, surfaceGenus_hyperbolicSurfaceGroup (g := 2) le_rfl, ?_,
    nonempty_primitiveGeodesic_hyperbolicSurfaceGroup (g := 2) le_rfl⟩
  rw [TauCeti.UpperHalfPlane.covolume_hyperbolicSurfaceGroup (g := 2) le_rfl]
  norm_num

/-- **Sharpness (necessity of both torsion-freeness and cocompactness).** The discrete subgroup
`ellipticRotationGroup` fails torsion-freeness on `ℍ`, while the discrete freely-acting subgroup
`cyclicHyperbolicGroup` admits primitive closed geodesics yet fails cocompactness; neither
satisfies `IsCocompactTorsionFree`. -/
theorem not_isCocompactTorsionFree_ellipticRotationGroup_and_cyclicHyperbolicGroup :
    (DiscreteTopology ellipticRotationGroup ∧
      ¬ IsCancelSMul ellipticRotationGroup ℍ ∧
      ¬ IsCocompactTorsionFree ellipticRotationGroup) ∧
    (DiscreteTopology cyclicHyperbolicGroup ∧
      IsCancelSMul cyclicHyperbolicGroup ℍ ∧
      Nonempty (PrimitiveGeodesic cyclicHyperbolicGroup) ∧
      ¬ IsCocompactTorsionFree cyclicHyperbolicGroup) :=
  ⟨⟨inferInstance, not_isCancelSMul_ellipticRotationGroup,
      not_isCocompactTorsionFree_ellipticRotationGroup⟩,
   ⟨inferInstance, inferInstance, nonempty_primitiveGeodesic_cyclicHyperbolicGroup,
      not_isCocompactTorsionFree_cyclicHyperbolicGroup⟩⟩

end BaseCasesAndSharpness

/-! ### 2. Selberg's Compact-Surface Theorem -/

section SelbergPillar

/-- **Selberg's Analytic Continuation and Functional Equation for Compact Hyperbolic Surfaces**
(Selberg 1956; Hejhal Vol. 1 Ch. 2 Thms. 4.11–4.12): for every cocompact torsion-free Fuchsian
group `Γ ≤ PSL(2, ℝ)`, the quotient surface `Γ \ ℍ` has genus `g = surfaceGenus Γ ≥ 2` and
Gauss–Bonnet hyperbolic area `4π(g - 1)`, the prime geodesic Dirichlet series `∑_P N(P)^{-σ}`
converges for every real `σ > 1`, the canonical Selberg zeta function `selbergZeta Γ` is entire,
agrees with `selbergEulerProduct Γ` on `{Re(s) > 1}`, has a simple zero at `s = 1`, and satisfies
Selberg's phase-integral functional equation
`Z_Γ(1 - s) = Z_Γ(s) * exp((4 - 4g) * selbergPhaseIntegral s)` on the open critical strip
`0 < Re(s) < 1`. -/
theorem selberg_compactSurface_analyticContinuation
    (Γ : Subgroup PSL(2, ℝ)) [IsCocompactTorsionFree Γ] :
    2 ≤ surfaceGenus Γ ∧
    MeasureTheory.covolume Γ ℍ =
      ENNReal.ofReal (4 * Real.pi * ((surfaceGenus Γ : ℝ) - 1)) ∧
    (∀ σ : ℝ, 1 < σ → Summable fun P : PrimitiveGeodesic Γ ↦ P.norm ^ (-σ)) ∧
    Differentiable ℂ (selbergZeta Γ) ∧
    (∀ s : ℂ, 1 < s.re → selbergZeta Γ s = selbergEulerProduct Γ s) ∧
    analyticOrderAt (selbergZeta Γ) 1 = 1 ∧
    (∀ s : ℂ, 0 < s.re → s.re < 1 →
      selbergZeta Γ (1 - s) =
        selbergZeta Γ s *
          Complex.exp ((4 - 4 * (surfaceGenus Γ : ℂ)) * Complex.selbergPhaseIntegral s)) := by
  refine ⟨two_le_surfaceGenus_of_isCocompactTorsionFree Γ,
    covolume_eq_four_pi_mul_surfaceGenus_sub_one Γ,
    fun _ hσ ↦ summable_primitiveGeodesic_norm_rpow_neg_of_isCocompactTorsionFree Γ hσ, ?_⟩
  exact selbergZeta_entire_continuation_and_functionalEquation Γ

end SelbergPillar

/-! ### 3. Corollaries for the Selberg Zeta Function and Simple Selberg Zeta Ratio -/

section Corollaries

/-- Every cocompact torsion-free Fuchsian group has canonical surface genus at least `2`. -/
theorem two_le_surfaceGenus (Γ : Subgroup PSL(2, ℝ)) [IsCocompactTorsionFree Γ] :
    2 ≤ surfaceGenus Γ :=
  (selberg_compactSurface_analyticContinuation Γ).1

/-- Gauss–Bonnet covolume formula for a cocompact torsion-free Fuchsian group `Γ ≤ PSL(2, ℝ)`:
`covolume Γ ℍ = ENNReal.ofReal (4 * π * (surfaceGenus Γ - 1))`. -/
theorem covolume_eq_surfaceGenus (Γ : Subgroup PSL(2, ℝ)) [IsCocompactTorsionFree Γ] :
    MeasureTheory.covolume Γ ℍ =
      ENNReal.ofReal (4 * Real.pi * ((surfaceGenus Γ : ℝ) - 1)) :=
  (selberg_compactSurface_analyticContinuation Γ).2.1

/-- For every cocompact torsion-free Fuchsian group `Γ ≤ PSL(2, ℝ)` and every real `σ > 1`, the
prime geodesic Dirichlet sum `∑_P N(P)^{-σ}` is summable. -/
theorem summable_primitiveGeodesic_norm_rpow_neg (Γ : Subgroup PSL(2, ℝ))
    [IsCocompactTorsionFree Γ] {σ : ℝ} (hσ : 1 < σ) :
    Summable fun P : PrimitiveGeodesic Γ ↦ P.norm ^ (-σ) :=
  (selberg_compactSurface_analyticContinuation Γ).2.2.1 σ hσ

/-- The canonical Selberg zeta function `selbergZeta Γ` of a cocompact torsion-free Fuchsian group
is entire on `ℂ`. -/
theorem differentiable_selbergZeta (Γ : Subgroup PSL(2, ℝ)) [IsCocompactTorsionFree Γ] :
    Differentiable ℂ (selbergZeta Γ) :=
  (selberg_compactSurface_analyticContinuation Γ).2.2.2.1

/-- On `{Re(s) > 1}`, the canonical Selberg zeta function of a cocompact torsion-free Fuchsian
group agrees with its Selberg Euler product. -/
theorem selbergZeta_eq_selbergEulerProduct (Γ : Subgroup PSL(2, ℝ)) [IsCocompactTorsionFree Γ]
    {s : ℂ} (hs : 1 < s.re) :
    selbergZeta Γ s = selbergEulerProduct Γ s :=
  (selberg_compactSurface_analyticContinuation Γ).2.2.2.2.1 s hs

/-- The canonical Selberg zeta function of a cocompact torsion-free Fuchsian group is nonvanishing
on the half-plane `{Re(s) > 1}`. -/
theorem selbergZeta_ne_zero_of_one_lt_re (Γ : Subgroup PSL(2, ℝ)) [IsCocompactTorsionFree Γ]
    {s : ℂ} (hs : 1 < s.re) :
    selbergZeta Γ s ≠ 0 := by
  rw [selbergZeta_eq_selbergEulerProduct Γ hs]
  exact selbergEulerProduct_ne_zero (fun _ hσ ↦ summable_primitiveGeodesic_norm_rpow_neg Γ hσ) hs

/-- The canonical Selberg zeta function of a cocompact torsion-free Fuchsian group has a simple
zero at `s = 1`. -/
theorem analyticOrderAt_selbergZeta_one (Γ : Subgroup PSL(2, ℝ)) [IsCocompactTorsionFree Γ] :
    analyticOrderAt (selbergZeta Γ) 1 = 1 :=
  (selberg_compactSurface_analyticContinuation Γ).2.2.2.2.2.1

/-- The canonical Selberg zeta function of a cocompact torsion-free Fuchsian group vanishes at
`s = 1`. -/
theorem selbergZeta_one (Γ : Subgroup PSL(2, ℝ)) [IsCocompactTorsionFree Γ] :
    selbergZeta Γ 1 = 0 := by
  have han : AnalyticAt ℂ (selbergZeta Γ) 1 := (differentiable_selbergZeta Γ).analyticAt 1
  by_contra hne
  have h0 : analyticOrderAt (selbergZeta Γ) 1 = 0 := han.analyticOrderAt_eq_zero.2 hne
  rw [analyticOrderAt_selbergZeta_one Γ] at h0
  exact one_ne_zero h0

/-- Selberg's phase-integral functional equation on the open critical strip `0 < Re(s) < 1`:
`Z_Γ(1 - s) = Z_Γ(s) * exp((4 - 4g) * selbergPhaseIntegral s)`. -/
theorem selbergZeta_one_sub_eq_exp_phase (Γ : Subgroup PSL(2, ℝ)) [IsCocompactTorsionFree Γ]
    {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    selbergZeta Γ (1 - s) =
      selbergZeta Γ s *
        Complex.exp ((4 - 4 * (surfaceGenus Γ : ℂ)) * Complex.selbergPhaseIntegral s) :=
  (selberg_compactSurface_analyticContinuation Γ).2.2.2.2.2.2 s h0 h1

/-- The simple (Ruelle-type) Selberg zeta ratio `simpleSelbergZeta Γ` is meromorphic on `ℂ`. -/
theorem meromorphic_simpleSelbergZeta (Γ : Subgroup PSL(2, ℝ)) [IsCocompactTorsionFree Γ] :
    Meromorphic (simpleSelbergZeta Γ) := by
  have heq : simpleSelbergZeta Γ = fun s : ℂ ↦ selbergZeta Γ (s + 1) / selbergZeta Γ s :=
    funext (simpleSelbergZeta_def Γ)
  rw [heq]
  intro s
  have h1 : AnalyticAt ℂ (fun z : ℂ ↦ selbergZeta Γ (z + 1)) s :=
    ((differentiable_selbergZeta Γ).comp (differentiable_id.add_const 1)).analyticAt s
  have h2 : AnalyticAt ℂ (selbergZeta Γ) s := (differentiable_selbergZeta Γ).analyticAt s
  exact h1.meromorphicAt.div h2.meromorphicAt

/-- On `{Re(s) > 1}`, the simple Selberg zeta ratio `simpleSelbergZeta Γ` agrees with the simple
geodesic Euler product `simpleEulerProduct Γ`. -/
theorem simpleSelbergZeta_eq_simpleEulerProduct (Γ : Subgroup PSL(2, ℝ)) [IsCocompactTorsionFree Γ]
    {s : ℂ} (hs : 1 < s.re) :
    simpleSelbergZeta Γ s = simpleEulerProduct Γ s := by
  have hs1 : 1 < (s + 1).re := by simp; linarith
  rw [simpleSelbergZeta_def, selbergZeta_eq_selbergEulerProduct Γ hs1,
    selbergZeta_eq_selbergEulerProduct Γ hs]
  exact selbergEulerProduct_add_one_div
    (fun _ hσ ↦ summable_primitiveGeodesic_norm_rpow_neg Γ hσ) s hs

/-- On `{Re(s) > 1}`, the simple Selberg zeta ratio `simpleSelbergZeta Γ` is complex-analytic. -/
theorem analyticAt_simpleSelbergZeta_of_one_lt_re (Γ : Subgroup PSL(2, ℝ))
    [IsCocompactTorsionFree Γ] {s : ℂ} (hs : 1 < s.re) :
    AnalyticAt ℂ (simpleSelbergZeta Γ) s := by
  have heq : simpleSelbergZeta Γ = fun z : ℂ ↦ selbergZeta Γ (z + 1) / selbergZeta Γ z :=
    funext (simpleSelbergZeta_def Γ)
  rw [heq]
  have h1 : AnalyticAt ℂ (fun z : ℂ ↦ selbergZeta Γ (z + 1)) s :=
    ((differentiable_selbergZeta Γ).comp (differentiable_id.add_const 1)).analyticAt s
  have h2 : AnalyticAt ℂ (selbergZeta Γ) s := (differentiable_selbergZeta Γ).analyticAt s
  exact h1.div h2 (selbergZeta_ne_zero_of_one_lt_re Γ hs)

/-- On `{Re(s) > 1}`, the simple Selberg zeta ratio `simpleSelbergZeta Γ` is nonvanishing. -/
theorem simpleSelbergZeta_ne_zero_of_one_lt_re (Γ : Subgroup PSL(2, ℝ)) [IsCocompactTorsionFree Γ]
    {s : ℂ} (hs : 1 < s.re) :
    simpleSelbergZeta Γ s ≠ 0 := by
  rw [simpleSelbergZeta_eq_simpleEulerProduct Γ hs]
  exact simpleEulerProduct_ne_zero (fun _ hσ ↦ summable_primitiveGeodesic_norm_rpow_neg Γ hσ) hs

/-- The simple Selberg zeta ratio `simpleSelbergZeta Γ` has a simple pole at `s = 1`. -/
theorem meromorphicOrderAt_simpleSelbergZeta_one (Γ : Subgroup PSL(2, ℝ))
    [IsCocompactTorsionFree Γ] :
    meromorphicOrderAt (simpleSelbergZeta Γ) 1 = (-1 : ℤ) := by
  have heq : simpleSelbergZeta Γ = fun z : ℂ ↦ selbergZeta Γ (z + 1) / selbergZeta Γ z :=
    funext (simpleSelbergZeta_def Γ)
  rw [heq]
  have h1 : AnalyticAt ℂ (fun z : ℂ ↦ selbergZeta Γ (z + 1)) 1 :=
    ((differentiable_selbergZeta Γ).comp (differentiable_id.add_const 1)).analyticAt 1
  have h2 : AnalyticAt ℂ (selbergZeta Γ) 1 := (differentiable_selbergZeta Γ).analyticAt 1
  rw [show (fun z : ℂ ↦ selbergZeta Γ (z + 1) / selbergZeta Γ z) =
        (fun z : ℂ ↦ selbergZeta Γ (z + 1)) / selbergZeta Γ from rfl,
    meromorphicOrderAt_div h1.meromorphicAt h2.meromorphicAt,
    h1.meromorphicOrderAt_eq, h2.meromorphicOrderAt_eq]
  have h2_ne : selbergZeta Γ ((1 : ℂ) + 1) ≠ 0 :=
    selbergZeta_ne_zero_of_one_lt_re Γ (by norm_num)
  have hord1 : analyticOrderAt (fun z : ℂ ↦ selbergZeta Γ (z + 1)) 1 = 0 :=
    h1.analyticOrderAt_eq_zero.2 h2_ne
  rw [hord1, analyticOrderAt_selbergZeta_one Γ]
  simp

/-- At every point `s ∈ ℂ` with `Re(s) > 1`, the simple Selberg zeta ratio `simpleSelbergZeta Γ`
has meromorphic order `0`. -/
theorem meromorphicOrderAt_simpleSelbergZeta_of_one_lt_re (Γ : Subgroup PSL(2, ℝ))
    [IsCocompactTorsionFree Γ] {s : ℂ} (hs : 1 < s.re) :
    meromorphicOrderAt (simpleSelbergZeta Γ) s = (0 : ℤ) := by
  have han : AnalyticAt ℂ (simpleSelbergZeta Γ) s :=
    analyticAt_simpleSelbergZeta_of_one_lt_re Γ hs
  rw [han.meromorphicOrderAt_eq,
    han.analyticOrderAt_eq_zero.2 (simpleSelbergZeta_ne_zero_of_one_lt_re Γ hs)]
  simp

/-- The canonical Selberg zeta function `selbergZeta Γ` is not locally identically zero at any
point of `ℂ`. -/
theorem meromorphicOrderAt_selbergZeta_ne_top (Γ : Subgroup PSL(2, ℝ)) [IsCocompactTorsionFree Γ]
    (s : ℂ) :
    meromorphicOrderAt (selbergZeta Γ) s ≠ ⊤ := by
  have hm : MeromorphicOn (selbergZeta Γ) Set.univ :=
    fun z _ ↦ ((differentiable_selbergZeta Γ).analyticAt z).meromorphicAt
  have h2 : meromorphicOrderAt (selbergZeta Γ) 2 ≠ ⊤ := by
    have han : AnalyticAt ℂ (selbergZeta Γ) 2 := (differentiable_selbergZeta Γ).analyticAt 2
    rw [han.meromorphicOrderAt_eq,
      han.analyticOrderAt_eq_zero.2 (selbergZeta_ne_zero_of_one_lt_re Γ (by norm_num))]
    simp
  exact hm.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ (Set.mem_univ 2)
    (Set.mem_univ s) h2

/-- The simple Selberg zeta ratio `simpleSelbergZeta Γ` is not locally identically zero at any
point of `ℂ`. -/
theorem meromorphicOrderAt_simpleSelbergZeta_ne_top (Γ : Subgroup PSL(2, ℝ))
    [IsCocompactTorsionFree Γ] (s : ℂ) :
    meromorphicOrderAt (simpleSelbergZeta Γ) s ≠ ⊤ := by
  have h2 : meromorphicOrderAt (simpleSelbergZeta Γ) 2 ≠ ⊤ := by
    rw [meromorphicOrderAt_simpleSelbergZeta_of_one_lt_re Γ (by norm_num)]
    simp
  exact (meromorphic_simpleSelbergZeta Γ).meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
    isPreconnected_univ (Set.mem_univ 2) (Set.mem_univ s) h2

end Corollaries

end PaperLib.NumberTheory.SelbergZeta
