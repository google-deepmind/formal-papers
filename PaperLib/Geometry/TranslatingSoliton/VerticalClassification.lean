module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Geometry.TranslatingSoliton.Entropy
public import PaperLib.Geometry.TranslatingSoliton.Examples

import PaperLib.Analysis.ODE.RadialBowlProfile
import PaperLib.Geometry.GeometricFlow.BowlSolitonEntropy
import PaperLib.Geometry.GeometricFlow.BowlSolitonExistence
import PaperLib.Geometry.GeometricFlow.HIMWClassification
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Vertical Graphical Translating Solitons in `ℝ³`: Classification, Convexity, and Obstructions

Canonical definitions, standard-axiom geometric/ODE/entropy theorems, and corollaries derived from
the Hoffman–Ilmanen–Martín–White (2019) complete classification of vertical graphical translating
solitons in `ℝ³` (`PaperLib.Geometry.GeometricFlow.HIMWClassification`,
`namespace TranslatingSoliton`):

1. **Canonical definitions (standard Lean axioms)**:
   - `IsStandardBowlSoliton2D`: entire smooth upward-translating (`T = e₃`), radially symmetric,
     strictly convex height function `b : ℝ² → ℝ` normalized by `b(0) = 0` with quadratic lower
     growth `b(x) ≥ c ‖x‖² - C` (`c > 0`).
   - `IsBowlSoliton2DAlong`: rigid Euclidean motion `p ↦ O p + p₀` of the standard 2D bowl soliton
     translating along a unit direction `T = O e₃`.
   - `IsOpenSlab2D`: open slab `{x ∈ ℝ² | a < ⟪x, e⟫ < b}` (`‖e‖ = 1`, `a < b`), together with
     openness, convexity, non-entireness, explicit grim reaper slab witnesses, and non-slabness of
     open Euclidean balls.
2. **Pure geometric, ODE, and entropy theorems (standard Lean axioms)**:
   - `convexOn_of_posSemidef_graphHessianMatrix`: `C²` functions with positive semidefinite
     `graphHessianMatrix` on an open convex domain are convex, witnessed on `grimReaperFun`.
   - `not_entire_graph_of_convex_slab_over_transversal` and
     `not_entire_graph_of_bowl_soliton_over_transversal`: no rotated entire graph in `ℝ³` equals
     the graph of a `C¹` convex function over an open slab, and no entire graph over `ℝ²` equals a
     bowl soliton translating along a non-vertical unit direction.
   - `exists_linearIsometryEquiv_map_eq_single_last` and
     `exists_vertical_translator_of_pos_meanCurvature`: rotating a strictly mean-convex entire
     graphical translator so that its velocity aligns with `e_{n+1}` produces a smooth closed
     (hence intrinsically complete) connected vertical graphical translator over an open domain.
   - `existsUnique_isStandardBowlSoliton2D` (Altschuler–Wu 1994; Clutterbuck–Schnürer–Schulze
     2007), proved unconditionally via `PaperLib.Analysis.ODE.RadialBowlProfile` and
     `PaperLib.Geometry.GeometricFlow.BowlSolitonExistence`.
   - `hypersurfaceEntropy_isStandardBowlSoliton2D` and
     `hypersurfaceEntropy_isStandardBowlSoliton2D_lt_two` (Hershkovits 2020), proved
     unconditionally via Huisken monotonicity and cylindrical asymptotics
     (`PaperLib.Geometry.GeometricFlow.BowlSolitonEntropy`).
3. **Convexity and classification corollaries (`@[megatheorem_corollary]`)**:
   - `spruck_xiao_convexity_vertical_translator_2d` (Spruck–Xiao 2020), deduced from
     `PaperLib.TranslatingSoliton.hoffman_ilmanen_martin_white_complete_vertical_translator_2d`
     via convexity of all three HIMW families and positive semidefiniteness of `C²` convex
     Hessians.
   - `shahriyari_wang_himw_vertical_translator_2d` (Shahriyari 2015; Wang 2011;
     Hoffman–Ilmanen–Martín–White 2019), deduced from
     `PaperLib.TranslatingSoliton.hoffman_ilmanen_martin_white_complete_vertical_translator_2d`.
4. **Corollaries and sharpness counterexample**:
   - `isBowlSoliton2DAlong_of_entire_vertical_translator_2d` (`@[megatheorem_corollary]`).
   - `exists_incomplete_vertical_translator_on_ball_not_univ_not_slab` (standard Lean axioms):
     restricting the grim reaper cylinder to an open ball of radius `1/2` shows that completeness is
     essential in the vertical classification theorem.

## Main declarations
- `TranslatingSoliton.IsStandardBowlSoliton2D`, `TranslatingSoliton.IsBowlSoliton2DAlong`,
  `TranslatingSoliton.IsOpenSlab2D`, `TranslatingSoliton.isOpenSlab2D_grimReaperSlab_one`,
  `TranslatingSoliton.isOpenSlab2D_tiltedGrimReaperSlab_zero`,
  `TranslatingSoliton.not_isOpenSlab2D_ball`.
- `TranslatingSoliton.convexOn_of_posSemidef_graphHessianMatrix`,
  `TranslatingSoliton.posSemidef_graphHessianMatrix_grimReaperFun`.
- `TranslatingSoliton.not_entire_graph_of_convex_slab_over_transversal`,
  `TranslatingSoliton.not_entire_graph_of_bowl_soliton_over_transversal`,
  `TranslatingSoliton.exists_linearIsometryEquiv_map_eq_single_last`,
  `TranslatingSoliton.exists_vertical_translator_of_pos_meanCurvature`.
- `TranslatingSoliton.existsUnique_isStandardBowlSoliton2D`,
  `TranslatingSoliton.hypersurfaceEntropy_isStandardBowlSoliton2D`,
  `TranslatingSoliton.spruck_xiao_convexity_vertical_translator_2d`,
  `TranslatingSoliton.shahriyari_wang_himw_vertical_translator_2d`.
- `TranslatingSoliton.isBowlSoliton2DAlong_of_entire_vertical_translator_2d`,
  `TranslatingSoliton.hypersurfaceEntropy_isStandardBowlSoliton2D_lt_two`,
  `TranslatingSoliton.exists_incomplete_vertical_translator_on_ball_not_univ_not_slab`.

## References

* John Man Shun Ma, Yuan Shyong Ooi, Juncheol Pyo, *Rigidity results for mean curvature flow
  graphical translators moving in non-graphical direction*, arXiv:2210.03707 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Function InnerProductSpace Metric Module Set TauCeti TopologicalSpace Topology
open scoped ContDiff ENNReal Gradient Matrix NNReal RealInnerProductSpace

namespace TranslatingSoliton

/-! ### Part 1: Canonical bowl soliton and open slab definitions -/

section CanonicalDefs

/-- A function `b : ℝ² → ℝ` is a **standard 2D bowl soliton** if it defines an entire smooth
vertical graphical translating soliton with velocity `e₃`, satisfies `b 0 = 0`, is radially
symmetric, is strictly convex on `ℝ²`, and has quadratic lower growth `c ‖x‖² - C ≤ b x` for some
`c > 0` and `C ∈ ℝ`. -/
def IsStandardBowlSoliton2D (b : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  IsEntireGraphicalTranslator (EuclideanSpace.single (Fin.last 2) (1 : ℝ)) b ∧
    b 0 = 0 ∧
    (∀ x y : EuclideanSpace ℝ (Fin 2), ‖x‖ = ‖y‖ → b x = b y) ∧
    StrictConvexOn ℝ Set.univ b ∧
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2), c * ‖x‖ ^ 2 - C ≤ b x

@[simp, grind =]
theorem isStandardBowlSoliton2D_iff {b : EuclideanSpace ℝ (Fin 2) → ℝ} :
    IsStandardBowlSoliton2D b ↔
      IsEntireGraphicalTranslator (EuclideanSpace.single (Fin.last 2) (1 : ℝ)) b ∧
        b 0 = 0 ∧
        (∀ x y : EuclideanSpace ℝ (Fin 2), ‖x‖ = ‖y‖ → b x = b y) ∧
        StrictConvexOn ℝ Set.univ b ∧
        ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2), c * ‖x‖ ^ 2 - C ≤ b x :=
  Iff.rfl

/-- A subset `S ⊆ ℝ³` is a **2D bowl soliton translating along `T`** if `‖T‖ = 1` and `S` is a
rigid Euclidean image `(fun q ↦ O q + p₀) '' Set.range (graphImmersion b)` of a standard 2D bowl
soliton `b` by a linear isometry `O` mapping `e₃` to `T`. -/
def IsBowlSoliton2DAlong (T : EuclideanSpace ℝ (Fin 3))
    (S : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ‖T‖ = 1 ∧
    ∃ (O : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
      (p₀ : EuclideanSpace ℝ (Fin 3)) (b : EuclideanSpace ℝ (Fin 2) → ℝ),
      O (EuclideanSpace.single (Fin.last 2) (1 : ℝ)) = T ∧
        IsStandardBowlSoliton2D b ∧
        S = (fun q ↦ O q + p₀) '' Set.range (graphImmersion b)

@[simp, grind =]
theorem isBowlSoliton2DAlong_iff {T : EuclideanSpace ℝ (Fin 3)}
    {S : Set (EuclideanSpace ℝ (Fin 3))} :
    IsBowlSoliton2DAlong T S ↔
      ‖T‖ = 1 ∧
        ∃ (O : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
          (p₀ : EuclideanSpace ℝ (Fin 3)) (b : EuclideanSpace ℝ (Fin 2) → ℝ),
          O (EuclideanSpace.single (Fin.last 2) (1 : ℝ)) = T ∧
            IsStandardBowlSoliton2D b ∧
            S = (fun q ↦ O q + p₀) '' Set.range (graphImmersion b) :=
  Iff.rfl

/-- A subset `Ω ⊆ ℝ²` is an **open 2D slab** (or open strip) if it is the region strictly between
two parallel lines `{x | a < ⟪x, e⟫_ℝ ∧ ⟪x, e⟫_ℝ < b}` for a unit vector `e ∈ ℝ²` and `a < b`. -/
def IsOpenSlab2D (Ω : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ (e : EuclideanSpace ℝ (Fin 2)) (a b : ℝ),
    ‖e‖ = 1 ∧ a < b ∧ Ω = {x | a < ⟪x, e⟫_ℝ ∧ ⟪x, e⟫_ℝ < b}

@[simp, grind =]
theorem isOpenSlab2D_iff {Ω : Set (EuclideanSpace ℝ (Fin 2))} :
    IsOpenSlab2D Ω ↔
      ∃ (e : EuclideanSpace ℝ (Fin 2)) (a b : ℝ),
        ‖e‖ = 1 ∧ a < b ∧ Ω = {x | a < ⟪x, e⟫_ℝ ∧ ⟪x, e⟫_ℝ < b} :=
  Iff.rfl

/-- Every open 2D slab is an open subset of `ℝ²`. -/
theorem IsOpenSlab2D.isOpen {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpenSlab2D Ω) :
    IsOpen Ω := by
  rcases hΩ with ⟨e, a, b, -, -, rfl⟩
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪x, e⟫_ℝ) :=
    continuous_id.inner continuous_const
  exact (isOpen_lt continuous_const hcont).inter (isOpen_lt hcont continuous_const)

/-- Every open 2D slab is a convex subset of `ℝ²`. -/
theorem IsOpenSlab2D.convex {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpenSlab2D Ω) :
    Convex ℝ Ω := by
  rcases hΩ with ⟨e, a, b, -, -, rfl⟩
  intro x hx y hy c d hc hd hcd
  change a < ⟪c • x + d • y, e⟫_ℝ ∧ ⟪c • x + d • y, e⟫_ℝ < b
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  rcases hx with ⟨hxa, hxb⟩
  rcases hy with ⟨hya, hyb⟩
  constructor
  · have h1 : c * a + d * a = a := by rw [← add_mul, hcd, one_mul]
    rcases hc.eq_or_lt with rfl | hc'
    · have hd1 : d = 1 := by linarith
      subst hd1; linarith
    · rcases hd.eq_or_lt with rfl | hd'
      · have hc1 : c = 1 := by linarith
        subst hc1; linarith
      · nlinarith
  · have h1 : c * b + d * b = b := by rw [← add_mul, hcd, one_mul]
    rcases hc.eq_or_lt with rfl | hc'
    · have hd1 : d = 1 := by linarith
      subst hd1; linarith
    · rcases hd.eq_or_lt with rfl | hd'
      · have hc1 : c = 1 := by linarith
        subst hc1; linarith
      · nlinarith

/-- The entire plane `ℝ²` is not an open 2D slab. -/
theorem not_isOpenSlab2D_univ :
    ¬ IsOpenSlab2D (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) := by
  rintro ⟨e, a, b, he, -, huniv⟩
  have hmem : (b • e) ∈ ({x : EuclideanSpace ℝ (Fin 2) | a < ⟪x, e⟫_ℝ ∧ ⟪x, e⟫_ℝ < b}) := by
    rw [← huniv]; trivial
  have hlt : ⟪b • e, e⟫_ℝ < b := hmem.2
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, he] at hlt
  linarith

/-- Base-case witness: the 2D grim reaper slab `(-π/2, π/2) × ℝ` is an open 2D slab. -/
theorem isOpenSlab2D_grimReaperSlab_one : IsOpenSlab2D (grimReaperSlab 1) := by
  refine ⟨EuclideanSpace.single (0 : Fin 2) (1 : ℝ), -Real.pi / 2, Real.pi / 2, ?_, ?_, ?_⟩
  · simp
  · linarith [Real.pi_pos]
  · ext x
    rw [mem_grimReaperSlab_iff]
    have hinner : ⟪x, EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫_ℝ = x 0 := by
      rw [real_inner_comm, EuclideanSpace.inner_single_left]; simp
    simp [hinner]

/-- Base-case witness: for every `θ ∈ (-π/2, π/2)`, the 2D tilted grim reaper slab is an open 2D
slab. -/
theorem isOpenSlab2D_tiltedGrimReaperSlab_zero {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :
    IsOpenSlab2D (tiltedGrimReaperSlab 0 θ) := by
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2⟩
  have hpos : 0 < Real.pi / (2 * Real.cos θ) := div_pos Real.pi_pos (by positivity)
  refine ⟨EuclideanSpace.single (0 : Fin 2) (1 : ℝ), -(Real.pi / (2 * Real.cos θ)),
    Real.pi / (2 * Real.cos θ), ?_, ?_, ?_⟩
  · simp
  · linarith
  · ext x
    rw [mem_tiltedGrimReaperSlab_iff]
    have hinner : ⟪x, EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫_ℝ = x 0 := by
      rw [real_inner_comm, EuclideanSpace.inner_single_left]; simp
    simp [hinner, abs_lt]

/-- Sharpness witness: no open ball `Metric.ball 0 r` (`r > 0`) in `ℝ²` is an open 2D slab. -/
theorem not_isOpenSlab2D_ball {r : ℝ} (hr : 0 < r) :
    ¬ IsOpenSlab2D (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r) := by
  rintro ⟨e, a, b, he, -, hball⟩
  have h0mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      {x : EuclideanSpace ℝ (Fin 2) | a < ⟪x, e⟫_ℝ ∧ ⟪x, e⟫_ℝ < b} := by
    rw [← hball]; exact Metric.mem_ball_self hr
  have ha0 : a < 0 := by simpa using h0mem.1
  have h0b : 0 < b := by simpa using h0mem.2
  let e' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-e 1, e 0]
  have horth : ⟪e', e⟫_ℝ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [e', RCLike.inner_apply]; ring
  have hnorm_e' : ‖e'‖ = 1 := by
    have hsq : ‖e'‖ ^ 2 = ‖e‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp [e']; ring
    rw [he, one_pow] at hsq
    nlinarith [norm_nonneg e']
  have hmem : (r • e') ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r := by
    rw [hball]
    change a < ⟪r • e', e⟫_ℝ ∧ ⟪r • e', e⟫_ℝ < b
    rw [real_inner_smul_left, horth, mul_zero]
    exact ⟨ha0, h0b⟩
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.le, hnorm_e',
    mul_one] at hmem
  exact lt_irrefl r hmem

end CanonicalDefs

/-! ### Part 2: Convexity from positive semidefinite Hessian and grim reaper witness -/

section HessianConvexity

private lemma fderiv_fderiv_eq_sum_graphHessianMatrix {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x v w : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ u) x v w =
      ∑ i : Fin n, ∑ j : Fin n, v i * graphHessianMatrix u x i j * w j := by
  have hv : v = ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext k; simp [Pi.single_apply]
  have hw : w = ∑ j : Fin n, w j • EuclideanSpace.single j (1 : ℝ) := by
    ext k; simp [Pi.single_apply]
  conv_lhs => rw [hv, hw]
  simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, graphHessianMatrix_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- A `C²` function on an open convex set `Ω ⊆ ℝⁿ` whose Hessian matrix `graphHessianMatrix u x`
is positive semidefinite at every `x ∈ Ω` is convex on `Ω`. -/
theorem convexOn_of_posSemidef_graphHessianMatrix {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ 2 u Ω)
    (hH : ∀ x ∈ Ω, (graphHessianMatrix u x).PosSemidef) :
    ConvexOn ℝ Ω u := by
  refine ⟨hΩ_conv, fun x hx y hy a b ha hb hab ↦ ?_⟩
  let v : EuclideanSpace ℝ (Fin n) := y - x
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x + t • v
  let g : ℝ → ℝ := u ∘ γ
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Ω := by
    intro t ht
    have hlin : γ t = (1 - t) • x + t • y := by
      simp only [γ, v, smul_sub, sub_smul, one_smul]; abel
    rw [hlin]
    exact hΩ_conv hx hy (by linarith [ht.2]) ht.1 (by ring)
  have hγ_hasDeriv : ∀ t : ℝ, HasDerivAt γ v t := fun t ↦ by
    simpa only [γ, one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
  have hγ_open : IsOpen (γ ⁻¹' Ω) := hΩ_open.preimage (by fun_prop)
  have hg_hasDeriv : ∀ t ∈ γ ⁻¹' Ω, HasDerivAt g (fderiv ℝ u (γ t) v) t := by
    intro t ht
    have hu_at : ContDiffAt ℝ 2 u (γ t) := hu.contDiffAt (hΩ_open.mem_nhds ht)
    have hu_fd : HasFDerivAt u (fderiv ℝ u (γ t)) (γ t) :=
      (hu_at.differentiableAt (by norm_num)).hasFDerivAt
    exact hu_fd.comp_hasDerivAt t (hγ_hasDeriv t)
  have hg_deriv_eq : Set.EqOn (deriv g) (fun t ↦ fderiv ℝ u (γ t) v) (γ ⁻¹' Ω) :=
    fun t ht ↦ (hg_hasDeriv t ht).deriv
  have hg_hasDeriv2 : ∀ t ∈ γ ⁻¹' Ω,
      HasDerivAt (deriv g) (fderiv ℝ (fderiv ℝ u) (γ t) v v) t := by
    intro t ht
    have hu_at : ContDiffAt ℝ 2 u (γ t) := hu.contDiffAt (hΩ_open.mem_nhds ht)
    have hfd_at : DifferentiableAt ℝ (fderiv ℝ u) (γ t) :=
      (hu_at.fderiv_right (m := (1 : ℕ∞ω)) (by norm_num)).differentiableAt one_ne_zero
    have hev : HasDerivAt (fun s ↦ fderiv ℝ u (γ s) v) (fderiv ℝ (fderiv ℝ u) (γ t) v v) t := by
      have h1 : HasDerivAt (fun s ↦ fderiv ℝ u (γ s)) (fderiv ℝ (fderiv ℝ u) (γ t) v) t :=
        hfd_at.hasFDerivAt.comp_hasDerivAt t (hγ_hasDeriv t)
      exact (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt t h1
    exact hev.congr_of_eventuallyEq (hg_deriv_eq.eventuallyEq_of_mem (hγ_open.mem_nhds ht))
  have hg_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) g := by
    refine convexOn_of_deriv2_nonneg' (convex_Icc 0 1)
      (fun t ht ↦ (hg_hasDeriv t (hγ_mem t ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (hg_hasDeriv2 t (hγ_mem t ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have hmem : γ t ∈ Ω := hγ_mem t ht
    change 0 ≤ deriv (deriv g) t
    rw [(hg_hasDeriv2 t hmem).deriv, fderiv_fderiv_eq_sum_graphHessianMatrix]
    have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hH (γ t) hmem)).2 v.ofLp
    have hquad : star v.ofLp ⬝ᵥ (graphHessianMatrix u (γ t) *ᵥ v.ofLp) =
        ∑ i : Fin n, ∑ j : Fin n, v i * graphHessianMatrix u (γ t) i j * v j := by
      simp only [dotProduct, Matrix.mulVec, star_trivial]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    linarith
  have hcomb := hg_conv.2 (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    ha hb hab
  have harg : a • (0 : ℝ) + b • (1 : ℝ) = b := by simp
  have hpt : γ b = a • x + b • y := by
    have ha' : a = 1 - b := by linarith
    rw [ha']
    simp only [γ, v, smul_sub, sub_smul, one_smul]
    abel
  have hg0 : g 0 = u x := by simp [g, γ]
  have hg1 : g 1 = u y := by simp [g, γ, v]
  rw [harg, hg0, hg1] at hcomb
  simpa [g, hpt, smul_eq_mul] using hcomb

/-- Base-case witness: the Hessian matrix of `grimReaperFun` is positive semidefinite at every
point of `grimReaperSlab n`. -/
theorem posSemidef_graphHessianMatrix_grimReaperFun {n : ℕ}
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ grimReaperSlab n) :
    (graphHessianMatrix (grimReaperFun (n := n)) x).PosSemidef := by
  have hx' := mem_grimReaperSlab_iff.mp hx
  have hcos : 0 < Real.cos (x 0) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hx'.1], hx'.2⟩
  have hfd_eq : ∀ y ∈ grimReaperSlab n,
      fderiv ℝ (grimReaperFun (n := n)) y =
        Real.tan (y 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))) := by
    intro y hy
    have hy' := mem_grimReaperSlab_iff.mp hy
    have hcosy : 0 < Real.cos (y 0) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hy'.1], hy'.2⟩
    have h1 : HasDerivAt (fun s ↦ -Real.log (Real.cos s)) (Real.tan (y 0)) (y 0) := by
      have h := (HasDerivAt.log (Real.hasDerivAt_cos (y 0)) hcosy.ne').neg
      rwa [neg_div, neg_neg, ← Real.tan_eq_sin_div_cos] at h
    have h2 : HasFDerivAt (grimReaperFun (n := n))
        (Real.tan (y 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1)))) y := by
      rw [grimReaperFun_def]
      convert h1.comp_hasFDerivAt y
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).hasFDerivAt using 1
      ext v; simp
    exact h2.fderiv
  have hfd2 : HasFDerivAt (fderiv ℝ (grimReaperFun (n := n)))
      (((1 / (Real.cos (x 0)) ^ 2) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1)))).smulRight
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1)))) x := by
    have htan : HasDerivAt Real.tan (1 / (Real.cos (x 0)) ^ 2) (x 0) :=
      Real.hasDerivAt_tan hcos.ne'
    have hcomp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ Real.tan (y 0))
        ((1 / (Real.cos (x 0)) ^ 2) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1)))) x := by
      convert htan.comp_hasFDerivAt x
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).hasFDerivAt using 1
      ext v; simp
    have hsmul : HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦
          Real.tan (y 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))))
        (((1 / (Real.cos (x 0)) ^ 2) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1)))).smulRight
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1)))) x :=
      hcomp.smul_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1)))
    exact hsmul.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem ((isOpen_grimReaperSlab n).mem_nhds hx) hfd_eq)
  have hentry : ∀ i j : Fin (n + 1),
      graphHessianMatrix (grimReaperFun (n := n)) x i j =
        if i = 0 ∧ j = 0 then 1 / (Real.cos (x 0)) ^ 2 else 0 := by
    intro i j
    rw [graphHessianMatrix_apply, hfd2.fderiv]
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, hentry]
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj]
  · have hquad : star v ⬝ᵥ (graphHessianMatrix (grimReaperFun (n := n)) x *ᵥ v) =
        (v 0) ^ 2 / (Real.cos (x 0)) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, hentry]
      rw [Finset.sum_eq_single (0 : Fin (n + 1))]
      · rw [Finset.sum_eq_single (0 : Fin (n + 1))]
        · simp [sq]; ring
        · intro j _ hj; simp [hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro i _ hi
        have hzero : (∑ j : Fin (n + 1),
            (if i = 0 ∧ j = 0 then 1 / (Real.cos (x 0)) ^ 2 else 0) * v j) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by simp [hi]
        rw [hzero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hquad]
    positivity

end HessianConvexity

/-! ### Part 3: Geometric obstructions to entire graphicality over transversal directions -/

section GeometricObstructions

private lemma exists_mem_image_graphImmersion_inner_eq {n : ℕ}
    (O : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) {W : EuclideanSpace ℝ (Fin (n + 1))}
    (hW : W ≠ 0) (horth : ⟪W, O (EuclideanSpace.single (Fin.last n) (1 : ℝ))⟫_ℝ = 0)
    (t : ℝ) :
    ∃ p ∈ O '' Set.range (graphImmersion u), ⟪p, W⟫_ℝ = t := by
  let Z : EuclideanSpace ℝ (Fin (n + 1)) := O.symm W
  have hZ_ne : Z ≠ 0 := by
    intro h0
    apply hW
    simpa [Z] using congrArg O h0
  have hZ_last : Z (Fin.last n) = 0 := by
    have h1 : ⟪Z, EuclideanSpace.single (Fin.last n) (1 : ℝ)⟫_ℝ = 0 := by
      rw [← O.inner_map_map, LinearIsometryEquiv.apply_symm_apply]
      exact horth
    rw [real_inner_comm, EuclideanSpace.inner_single_left] at h1
    simpa using h1
  have hZ_horiz_ne : horizontalProj Z ≠ 0 := by
    intro h0
    apply hZ_ne
    have hsq := norm_sq_eq_norm_sq_horizontalProj_add_sq_last Z
    rw [h0, hZ_last] at hsq
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      sq_eq_zero_iff, norm_eq_zero] at hsq
    exact hsq
  have hnorm_pos : 0 < ‖horizontalProj Z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hZ_horiz_ne)
  let x : EuclideanSpace ℝ (Fin n) := (t / ‖horizontalProj Z‖ ^ 2) • horizontalProj Z
  refine ⟨O (graphImmersion u x), ⟨graphImmersion u x, ⟨x, rfl⟩, rfl⟩, ?_⟩
  rw [← O.symm.inner_map_map, LinearIsometryEquiv.symm_apply_apply]
  change ⟪graphImmersion u x, Z⟫_ℝ = t
  rw [PiLp.inner_apply, Fin.sum_univ_castSucc]
  simp only [graphImmersion_castSucc, graphImmersion_last, hZ_last, RCLike.inner_apply,
    conj_trivial, zero_mul, add_zero]
  have hsum : (∑ i : Fin n, Z i.castSucc * x i) = ⟪x, horizontalProj Z⟫_ℝ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [RCLike.inner_apply]
  rw [hsum, real_inner_smul_left, real_inner_self_eq_norm_sq]
  field_simp [hnorm_pos.ne']

private lemma convexOn_subgradient_le {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_open : IsOpen Ω) {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_cd : ContDiffOn ℝ 1 w Ω) (hw_conv : ConvexOn ℝ Ω w)
    {y₀ y : EuclideanSpace ℝ (Fin n)} (hy₀ : y₀ ∈ Ω) (hy : y ∈ Ω) :
    w y₀ + ⟪∇ w y₀, y - y₀⟫_ℝ ≤ w y := by
  let v : EuclideanSpace ℝ (Fin n) := y - y₀
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ y₀ + t • v
  let g : ℝ → ℝ := w ∘ γ
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Ω := by
    intro t ht
    have hlin : γ t = (1 - t) • y₀ + t • y := by
      simp only [γ, v, smul_sub, sub_smul, one_smul]; abel
    rw [hlin]
    exact hw_conv.1 hy₀ hy (by linarith [ht.2]) ht.1 (by ring)
  have hg_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) g := by
    refine ⟨convex_Icc 0 1, fun s hs t ht a b ha hb hab ↦ ?_⟩
    have hcomb : γ (a • s + b • t) = a • γ s + b • γ t := by
      simp only [γ, smul_eq_mul, add_smul, smul_add, mul_smul]
      have h1 : a • y₀ + b • y₀ = y₀ := by rw [← add_smul, hab, one_smul]
      calc y₀ + (a • s • v + b • t • v)
          = (a • y₀ + b • y₀) + (a • s • v + b • t • v) := by rw [h1]
        _ = (a • y₀ + a • s • v) + (b • y₀ + b • t • v) := by abel
    change w (γ (a • s + b • t)) ≤ a • w (γ s) + b • w (γ t)
    rw [hcomb]
    exact hw_conv.2 (hγ_mem s hs) (hγ_mem t ht) ha hb hab
  have hw_fd : HasFDerivAt w (fderiv ℝ w y₀) (γ 0) := by
    have h0 : γ 0 = y₀ := by simp [γ]
    rw [h0]
    exact ((hw_cd.contDiffAt (hΩ_open.mem_nhds hy₀)).differentiableAt one_ne_zero).hasFDerivAt
  have hγ_d : HasDerivAt γ v 0 := by
    simpa only [γ, one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add y₀
  have hg_d0 : HasDerivAt g (fderiv ℝ w y₀ v) 0 := hw_fd.comp_hasDerivAt 0 hγ_d
  have hslope := hg_conv.deriv_le_slope (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one) zero_lt_one hg_d0.differentiableAt
  rw [hg_d0.deriv, slope_def_field] at hslope
  have hg0 : g 0 = w y₀ := by simp [g, γ]
  have hg1 : g 1 = w y := by simp [g, γ, v]
  rw [hg0, hg1, sub_zero, div_one] at hslope
  have hgrad : fderiv ℝ w y₀ v = ⟪∇ w y₀, v⟫_ℝ := by
    have hv : v = ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) := by
      ext k; simp [Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, ← gradient_euclidean_apply]
    simp [RCLike.inner_apply]
  linarith

/-- **No rotated entire graph over a convex slab**: for any linear isometry `O` of `ℝ³`, any open
2D slab `Ω' ⊆ ℝ²`, and any `C¹` convex function `w : ℝ² → ℝ` on `Ω'`, there is no entire function
`u : ℝ² → ℝ` whose rotated graph `O '' Set.range (graphImmersion u)` coincides with
`graphImmersion w '' Ω'`. -/
theorem not_entire_graph_of_convex_slab_over_transversal
    (O : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    {Ω' : Set (EuclideanSpace ℝ (Fin 2))} (hΩ' : IsOpenSlab2D Ω')
    {w : EuclideanSpace ℝ (Fin 2) → ℝ} (hw_cd : ContDiffOn ℝ 1 w Ω')
    (hw_conv : ConvexOn ℝ Ω' w) (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    O '' Set.range (graphImmersion u) ≠ graphImmersion w '' Ω' := by
  intro heq
  have hΩ'_open : IsOpen Ω' := hΩ'.isOpen
  rcases hΩ' with ⟨e, a, b, he_norm, hab, rfl⟩
  let e₃ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (Fin.last 2) (1 : ℝ)
  let v : EuclideanSpace ℝ (Fin 3) := O e₃
  let E : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (Fin.snoc e.ofLp (0 : ℝ))
  have hE_ne : E ≠ 0 := by
    intro h0
    have he0 : e = 0 := by
      ext i
      have hi := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z i.castSucc) h0
      simpa [E, Fin.snoc_castSucc] using hi
    rw [he0, norm_zero] at he_norm
    norm_num at he_norm
  have hE_inner : ∀ y : EuclideanSpace ℝ (Fin 2), ⟪graphImmersion w y, E⟫_ℝ = ⟪y, e⟫_ℝ := by
    intro y
    rw [PiLp.inner_apply, Fin.sum_univ_castSucc, PiLp.inner_apply]
    have hElast : E (Fin.last 2) = 0 := Fin.snoc_last (α := fun _ ↦ ℝ) (0 : ℝ) e.ofLp
    have hEcs : ∀ i : Fin 2, E i.castSucc = e i := fun i ↦
      Fin.snoc_castSucc (α := fun _ ↦ ℝ) (0 : ℝ) e.ofLp i
    simp only [graphImmersion_castSucc, graphImmersion_last, hElast, hEcs, RCLike.inner_apply,
      conj_trivial, zero_mul, add_zero]
  by_cases hβ : ⟪v, E⟫_ℝ = 0
  · have horth : ⟪E, O e₃⟫_ℝ = 0 := by rw [real_inner_comm]; exact hβ
    rcases exists_mem_image_graphImmersion_inner_eq O u hE_ne horth b with ⟨p, hp, hpb⟩
    rw [heq] at hp
    rcases hp with ⟨y, hy, rfl⟩
    rw [hE_inner] at hpb
    linarith [hy.2]
  · let y₀ : EuclideanSpace ℝ (Fin 2) := ((a + b) / 2) • e
    have hy₀ : y₀ ∈ {x : EuclideanSpace ℝ (Fin 2) | a < ⟪x, e⟫_ℝ ∧ ⟪x, e⟫_ℝ < b} := by
      change a < ⟪((a + b) / 2) • e, e⟫_ℝ ∧ ⟪((a + b) / 2) • e, e⟫_ℝ < b
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, he_norm, one_pow, mul_one]
      exact ⟨by linarith, by linarith⟩
    let N₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (Fin.snoc (-(∇ w y₀)).ofLp (1 : ℝ))
    have hN₀_inner : ∀ y : EuclideanSpace ℝ (Fin 2),
        ⟪graphImmersion w y, N₀⟫_ℝ = w y - ⟪∇ w y₀, y⟫_ℝ := by
      intro y
      rw [PiLp.inner_apply, Fin.sum_univ_castSucc, PiLp.inner_apply]
      have hNlast : N₀ (Fin.last 2) = 1 :=
        Fin.snoc_last (α := fun _ ↦ ℝ) (1 : ℝ) (-(∇ w y₀)).ofLp
      simp only [graphImmersion_castSucc, graphImmersion_last, hNlast, RCLike.inner_apply,
        conj_trivial, one_mul]
      have hsum : (∑ i : Fin 2, N₀ i.castSucc * y i) = -(∑ i : Fin 2, y i * (∇ w y₀) i) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi : N₀ i.castSucc = -(∇ w y₀) i :=
          Fin.snoc_castSucc (α := fun _ ↦ ℝ) (1 : ℝ) (-(∇ w y₀)).ofLp i
        rw [hi]; ring
      linarith
    have hN₀_lb : ∀ y ∈ {x : EuclideanSpace ℝ (Fin 2) | a < ⟪x, e⟫_ℝ ∧ ⟪x, e⟫_ℝ < b},
        w y₀ - ⟪∇ w y₀, y₀⟫_ℝ ≤ ⟪graphImmersion w y, N₀⟫_ℝ := by
      intro y hy
      have hsub := convexOn_subgradient_le hΩ'_open hw_cd hw_conv hy₀ hy
      rw [inner_sub_right] at hsub
      rw [hN₀_inner]
      linarith
    let β : ℝ := ⟪v, E⟫_ℝ
    let α : ℝ := ⟪v, N₀⟫_ℝ
    let c₀ : ℝ := w y₀ - ⟪∇ w y₀, y₀⟫_ℝ
    let M : ℝ := max |a| |b|
    have hE_abs : ∀ y ∈ {x : EuclideanSpace ℝ (Fin 2) | a < ⟪x, e⟫_ℝ ∧ ⟪x, e⟫_ℝ < b},
        |⟪graphImmersion w y, E⟫_ℝ| ≤ M := by
      intro y hy
      rw [hE_inner]
      exact abs_le.mpr ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hy.1],
        by linarith [le_abs_self b, le_max_right |a| |b|, hy.2]⟩
    let W : EuclideanSpace ℝ (Fin 3) := β • N₀ - α • E
    have hW_orth : ⟪W, O e₃⟫_ℝ = 0 := by
      change ⟪β • N₀ - α • E, v⟫_ℝ = 0
      rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm v N₀,
        real_inner_comm v E]
      change β * α - α * β = 0
      ring
    have hW_ne : W ≠ 0 := by
      intro h0
      have hlast := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z (Fin.last 2)) h0
      have hNlast : N₀ (Fin.last 2) = 1 :=
        Fin.snoc_last (α := fun _ ↦ ℝ) (1 : ℝ) (-(∇ w y₀)).ofLp
      have hElast : E (Fin.last 2) = 0 :=
        Fin.snoc_last (α := fun _ ↦ ℝ) (0 : ℝ) e.ofLp
      simp only [W, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hNlast, hElast,
        mul_one, mul_zero, sub_zero, PiLp.zero_apply] at hlast
      exact hβ hlast
    rcases lt_or_gt_of_ne hβ with hβ_neg | hβ_pos
    · rcases exists_mem_image_graphImmersion_inner_eq O u hW_ne hW_orth
          (β * c₀ + |α| * M + 1) with ⟨p, hp, hpt⟩
      rw [heq] at hp
      rcases hp with ⟨y, hy, rfl⟩
      have h1 : ⟪graphImmersion w y, W⟫_ℝ =
          β * ⟪graphImmersion w y, N₀⟫_ℝ - α * ⟪graphImmersion w y, E⟫_ℝ := by
        simp [W, inner_sub_right, real_inner_smul_right]
      have h2 : β * ⟪graphImmersion w y, N₀⟫_ℝ ≤ β * c₀ :=
        mul_le_mul_of_nonpos_left (hN₀_lb y hy) hβ_neg.le
      have h3 : -(α * ⟪graphImmersion w y, E⟫_ℝ) ≤ |α| * M := by
        calc -(α * ⟪graphImmersion w y, E⟫_ℝ)
            ≤ |-(α * ⟪graphImmersion w y, E⟫_ℝ)| := le_abs_self _
          _ = |α| * |⟪graphImmersion w y, E⟫_ℝ| := by rw [abs_neg, abs_mul]
          _ ≤ |α| * M := mul_le_mul_of_nonneg_left (hE_abs y hy) (abs_nonneg α)
      linarith
    · rcases exists_mem_image_graphImmersion_inner_eq O u hW_ne hW_orth
          (β * c₀ - |α| * M - 1) with ⟨p, hp, hpt⟩
      rw [heq] at hp
      rcases hp with ⟨y, hy, rfl⟩
      have h1 : ⟪graphImmersion w y, W⟫_ℝ =
          β * ⟪graphImmersion w y, N₀⟫_ℝ - α * ⟪graphImmersion w y, E⟫_ℝ := by
        simp [W, inner_sub_right, real_inner_smul_right]
      have h2 : β * c₀ ≤ β * ⟪graphImmersion w y, N₀⟫_ℝ :=
        mul_le_mul_of_nonneg_left (hN₀_lb y hy) hβ_pos.le
      have h3 : α * ⟪graphImmersion w y, E⟫_ℝ ≤ |α| * M := by
        calc α * ⟪graphImmersion w y, E⟫_ℝ
            ≤ |α * ⟪graphImmersion w y, E⟫_ℝ| := le_abs_self _
          _ = |α| * |⟪graphImmersion w y, E⟫_ℝ| := abs_mul _ _
          _ ≤ |α| * M := mul_le_mul_of_nonneg_left (hE_abs y hy) (abs_nonneg α)
      linarith

/-- **No entire graph over a non-vertical bowl soliton**: if `T ∈ ℝ³` is a non-vertical unit
direction and `S ⊆ ℝ³` is a 2D bowl soliton translating along `T`, then `S` cannot be written as an
entire graph `Set.range (graphImmersion u)` over `ℝ²`. -/
theorem not_entire_graph_of_bowl_soliton_over_transversal
    {T : EuclideanSpace ℝ (Fin 3)} (hT_nv : IsNonVerticalDirection T)
    {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : IsBowlSoliton2DAlong T S)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    Set.range (graphImmersion u) ≠ S := by
  intro heq
  rcases hS with ⟨hT_norm, O, p₀, b, hOT, hb, hS_eq⟩
  rcases hb.2.2.2.2 with ⟨c, hc_pos, C, hb_lb⟩
  let e₃ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (Fin.last 2) (1 : ℝ)
  let v : EuclideanSpace ℝ (Fin 3) := O.symm e₃
  have he₃_norm : ‖e₃‖ = 1 := by simp [e₃]
  have hv_norm : ‖v‖ = 1 := by simp [v, he₃_norm]
  have hve₃ : ⟪v, e₃⟫_ℝ = T (Fin.last 2) := by
    calc ⟪O.symm e₃, e₃⟫_ℝ = ⟪e₃, O e₃⟫_ℝ := by
          rw [← O.inner_map_map, LinearIsometryEquiv.apply_symm_apply]
      _ = ⟪e₃, T⟫_ℝ := by rw [hOT]
      _ = T (Fin.last 2) := by simp [e₃, EuclideanSpace.inner_single_left]
  let wP : EuclideanSpace ℝ (Fin 3) := e₃ - ⟪v, e₃⟫_ℝ • v
  have hwP_orth : ⟪wP, O.symm e₃⟫_ℝ = 0 := by
    change ⟪e₃ - ⟪v, e₃⟫_ℝ • v, v⟫_ℝ = 0
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv_norm, one_pow,
      mul_one, real_inner_comm e₃ v, sub_self]
  have hd_pos : 0 < wP (Fin.last 2) := by
    have hcoord : wP (Fin.last 2) = 1 - (T (Fin.last 2)) ^ 2 := by
      have h1 : ⟪wP, e₃⟫_ℝ = wP (Fin.last 2) := by
        rw [real_inner_comm, EuclideanSpace.inner_single_left]; simp
      rw [← h1, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he₃_norm,
        one_pow, hve₃, sq]
    rw [hcoord]
    have hsq := norm_sq_eq_norm_sq_horizontalProj_add_sq_last T
    rw [hT_norm, one_pow] at hsq
    have hhoriz_ne : horizontalProj T ≠ 0 :=
      isNonVerticalDirection_iff_horizontalProj_ne_zero.mp hT_nv
    have hhoriz_pos : 0 < ‖horizontalProj T‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr hhoriz_ne)
    linarith
  have hwP_ne : wP ≠ 0 := by
    intro h0
    rw [h0, PiLp.zero_apply] at hd_pos
    exact lt_irrefl 0 hd_pos
  let d : ℝ := wP (Fin.last 2)
  let k : EuclideanSpace ℝ (Fin 2) := horizontalProj wP
  let L : ℝ := -(‖k‖ ^ 2 / (4 * d * c)) - d * C + ⟪O.symm p₀, wP⟫_ℝ
  rcases exists_mem_image_graphImmersion_inner_eq O.symm u hwP_ne hwP_orth (L - 1) with
    ⟨q, hq, hq_inner⟩
  rcases hq with ⟨p, hp, rfl⟩
  rw [heq, hS_eq] at hp
  rcases hp with ⟨_, ⟨y, rfl⟩, rfl⟩
  have hsymm_pt : O.symm (O (graphImmersion b y) + p₀) = graphImmersion b y + O.symm p₀ := by
    rw [map_add, LinearIsometryEquiv.symm_apply_apply]
  rw [hsymm_pt, inner_add_left] at hq_inner
  have hgraph_inner : ⟪graphImmersion b y, wP⟫_ℝ = ⟪y, k⟫_ℝ + d * b y := by
    rw [PiLp.inner_apply, Fin.sum_univ_castSucc, PiLp.inner_apply]
    simp only [graphImmersion_castSucc, graphImmersion_last, RCLike.inner_apply, conj_trivial]
    have hsum : (∑ i : Fin 2, wP i.castSucc * y i) = ∑ i : Fin 2, k i * y i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [k]
    rw [hsum]
  have hcs : -(‖k‖ * ‖y‖) ≤ ⟪y, k⟫_ℝ := by
    have h1 := abs_real_inner_le_norm y k
    have h2 := neg_le_of_abs_le h1
    linarith [mul_comm ‖y‖ ‖k‖]
  have hquad : -(‖k‖ ^ 2 / (4 * d * c)) ≤ d * c * ‖y‖ ^ 2 - ‖k‖ * ‖y‖ := by
    have hd_ne : d ≠ 0 := hd_pos.ne'
    have hdc : 0 < d * c := mul_pos hd_pos hc_pos
    have hsq : 0 ≤ d * c * (‖y‖ - ‖k‖ / (2 * d * c)) ^ 2 := by positivity
    have hid : d * c * (‖y‖ - ‖k‖ / (2 * d * c)) ^ 2 =
        d * c * ‖y‖ ^ 2 - ‖k‖ * ‖y‖ + ‖k‖ ^ 2 / (4 * d * c) := by
      field_simp [hd_ne, hc_pos.ne']; ring
    linarith
  have hby : d * (c * ‖y‖ ^ 2 - C) ≤ d * b y := mul_le_mul_of_nonneg_left (hb_lb y) hd_pos.le
  linarith

end GeometricObstructions

/-! ### Part 4: Rotation of a strictly mean-convex entire translator to a vertical graph -/

section VerticalRotation

/-- Every unit vector `T ∈ ℝ^{n+1}` is mapped to the last coordinate basis vector `e_{n+1}` by a
linear isometry equivalence `O` of `ℝ^{n+1}` (via Householder reflection when `T ≠ e_{n+1}`). -/
theorem exists_linearIsometryEquiv_map_eq_single_last {n : ℕ}
    {T : EuclideanSpace ℝ (Fin (n + 1))} (hT : ‖T‖ = 1) :
    ∃ O : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)),
      O T = EuclideanSpace.single (Fin.last n) (1 : ℝ) := by
  let e : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single (Fin.last n) (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  by_cases hTe : T = e
  · exact ⟨LinearIsometryEquiv.refl ℝ _, by simpa [e] using hTe⟩
  · let w : EuclideanSpace ℝ (Fin (n + 1)) := T - e
    have hw_ne : w ≠ 0 := sub_ne_zero.mpr hTe
    have hw_sq : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
    let f : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
      { toFun := fun x ↦ x - (2 * ⟪w, x⟫_ℝ / ‖w‖ ^ 2) • w
        map_add' := fun x y ↦ by
          rw [inner_add_right]
          have hsc : 2 * (⟪w, x⟫_ℝ + ⟪w, y⟫_ℝ) / ‖w‖ ^ 2 =
              2 * ⟪w, x⟫_ℝ / ‖w‖ ^ 2 + 2 * ⟪w, y⟫_ℝ / ‖w‖ ^ 2 := by ring
          rw [hsc, add_smul]; abel
        map_smul' := fun r x ↦ by
          rw [real_inner_smul_right, RingHom.id_apply]
          have hsc : 2 * (r * ⟪w, x⟫_ℝ) / ‖w‖ ^ 2 = r * (2 * ⟪w, x⟫_ℝ / ‖w‖ ^ 2) := by ring
          rw [hsc, mul_smul, ← smul_sub] }
    have hf_inv : ∀ x, f (f x) = x := fun x ↦ by
      simp only [f, LinearMap.coe_mk, AddHom.coe_mk, inner_sub_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
      have hsc : 2 * (⟪w, x⟫_ℝ - 2 * ⟪w, x⟫_ℝ / ‖w‖ ^ 2 * ‖w‖ ^ 2) / ‖w‖ ^ 2 =
          -(2 * ⟪w, x⟫_ℝ / ‖w‖ ^ 2) := by
        field_simp [hw_sq.ne']; ring
      rw [hsc, neg_smul, sub_neg_eq_add, sub_add_cancel]
    have hf_norm : ∀ x, ‖f x‖ = ‖x‖ := fun x ↦ by
      have hsq : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
        simp only [f, LinearMap.coe_mk, AddHom.coe_mk]
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, real_inner_smul_right,
          real_inner_comm x w, mul_pow, sq_abs]
        field_simp [hw_sq.ne']; ring
      nlinarith [norm_nonneg (f x), norm_nonneg x]
    let O : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
      { toLinearEquiv := LinearEquiv.ofInvolutive f hf_inv
        norm_map' := hf_norm }
    refine ⟨O, ?_⟩
    change T - (2 * ⟪w, T⟫_ℝ / ‖w‖ ^ 2) • w = e
    have hinner : 2 * ⟪w, T⟫_ℝ = ‖w‖ ^ 2 := by
      have h1 : ⟪w, T⟫_ℝ = 1 - ⟪e, T⟫_ℝ := by
        simp only [w, inner_sub_left, real_inner_self_eq_norm_sq, hT, one_pow]
      have h2 : ‖w‖ ^ 2 = 2 - 2 * ⟪e, T⟫_ℝ := by
        simp only [w, norm_sub_sq_real, hT, he, one_pow, real_inner_comm T e]; ring
      linarith
    rw [hinner, div_self hw_sq.ne', one_smul]
    simp [w]

private lemma secondFundamentalForm_comp_linearIsometryEquiv {n : ℕ}
    (O : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (i : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (x v w : EuclideanSpace ℝ (Fin n)) :
    secondFundamentalForm ℝ (O ∘ i) x v w = O (secondFundamentalForm ℝ i x v w) := by
  have hfd : ∀ y, fderiv ℝ (O ∘ i) y =
      (O.toContinuousLinearEquiv : _ →L[ℝ] _).comp (fderiv ℝ i y) :=
    fun _ ↦ O.toContinuousLinearEquiv.comp_fderiv
  have hf2 : fderiv ℝ (fderiv ℝ (O ∘ i)) x v w = O (fderiv ℝ (fderiv ℝ i) x v w) := by
    let Ψ : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) ≃L[ℝ]
        (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :=
      ContinuousLinearEquiv.ofContinuousLinearMap
        (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
          (EuclideanSpace ℝ (Fin (n + 1))) (EuclideanSpace ℝ (Fin (n + 1)))
          (O.toContinuousLinearEquiv : _ →L[ℝ] _))
        (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
          (EuclideanSpace ℝ (Fin (n + 1))) (EuclideanSpace ℝ (Fin (n + 1)))
          (O.symm.toContinuousLinearEquiv : _ →L[ℝ] _))
        (by ext L u; simp) (by ext L u; simp)
    rw [funext hfd,
      (show (fun y ↦ (O.toContinuousLinearEquiv : _ →L[ℝ] _).comp (fderiv ℝ i y)) =
        Ψ ∘ fderiv ℝ i from rfl), Ψ.comp_fderiv]
    rfl
  set z := fderiv ℝ (fderiv ℝ i) x v w
  have hzN : O (secondFundamentalForm ℝ i x v w) ∈ (fderiv ℝ (O ∘ i) x).rangeᗮ := by
    rw [Submodule.mem_orthogonal']; rintro _ ⟨u, rfl⟩
    have hu_eq : (fderiv ℝ (O ∘ i) x : _ →ₗ[ℝ] _) u = O (fderiv ℝ i x u) := by simp [hfd x]
    rw [hu_eq, O.inner_map_map]
    exact (Submodule.mem_orthogonal' _ _).mp
      (secondFundamentalForm_apply_mem_orthogonal i x v w) _ ⟨u, rfl⟩
  have hzT : O z - O (secondFundamentalForm ℝ i x v w) ∈ (fderiv ℝ (O ∘ i) x).range := by
    rw [← map_sub, secondFundamentalForm_apply, Submodule.starProjection_orthogonal_val,
      sub_sub_cancel]
    rcases Submodule.starProjection_apply_mem (fderiv ℝ i x).range z with ⟨u, hu⟩
    exact ⟨u, by simp only [ContinuousLinearMap.coe_coe, hfd x]; exact congrArg O hu⟩
  rw [secondFundamentalForm_apply, hf2,
    show O z = (O z - O (secondFundamentalForm ℝ i x v w)) + O (secondFundamentalForm ℝ i x v w)
      from (sub_add_cancel _ _).symm,
    map_add, Submodule.starProjection_eq_self_iff.mpr hzN,
    (Submodule.starProjection_apply_eq_zero_iff _).mpr (Submodule.le_orthogonal_orthogonal _ hzT),
    zero_add]

private lemma meanCurvatureVector_comp_linearIsometryEquiv {n : ℕ}
    (O : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (i : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (x : EuclideanSpace ℝ (Fin n)) :
    meanCurvatureVector (O ∘ i) x = O (meanCurvatureVector i x) := by
  have hshape : ∀ ν, shapeOperator (O ∘ i) x ν = shapeOperator i x (O.symm ν) := fun ν ↦ by
    have hfd : fderiv ℝ (O ∘ i) x =
        (O.toContinuousLinearEquiv : _ →L[ℝ] _).comp (fderiv ℝ i x) :=
      O.toContinuousLinearEquiv.comp_fderiv
    have hinj_iff : Injective (fderiv ℝ (O ∘ i) x) ↔ Injective (fderiv ℝ i x) := by
      rw [hfd, ContinuousLinearMap.coe_comp]; exact O.injective.of_comp_iff (fderiv ℝ i x)
    by_cases h : Injective (fderiv ℝ i x)
    · refine ((eq_shapeOperator_iff (hinj_iff.mpr h)).mpr fun v w ↦ ?_).symm
      have happ (u : EuclideanSpace ℝ (Fin n)) : fderiv ℝ (O ∘ i) x u = O (fderiv ℝ i x u) := by
        simp [hfd]
      rw [happ, happ, O.inner_map_map, inner_fderiv_shapeOperator_apply h,
        secondFundamentalForm_comp_linearIsometryEquiv, ← O.inner_map_map,
        LinearIsometryEquiv.apply_symm_apply]
    · rw [shapeOperator_of_not_injective (fun hc ↦ h (hinj_iff.mp hc)),
        shapeOperator_of_not_injective h]
  refine (eq_meanCurvatureVector_iff.mpr fun ν ↦ ?_).symm
  rw [real_inner_comm, O.inner_map_eq_flip, real_inner_comm, inner_meanCurvatureVector, hshape]

private lemma meanCurvatureVector_comp_diffeo {n : ℕ}
    {i : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hi : ContDiffAt ℝ 2 i (φ x)) (hφ : ContDiffAt ℝ 2 φ x)
    (hinj_i : Injective (fderiv ℝ i (φ x))) (hbij_φ : Bijective (fderiv ℝ φ x)) :
    meanCurvatureVector (i ∘ φ) x = meanCurvatureVector i (φ x) := by
  have hfd_comp : fderiv ℝ (i ∘ φ) x = (fderiv ℝ i (φ x)).comp (fderiv ℝ φ x) :=
    fderiv_comp x (hi.differentiableAt (by norm_num)) (hφ.differentiableAt (by norm_num))
  have hinj_comp : Injective (fderiv ℝ (i ∘ φ) x) := by
    rw [hfd_comp, ContinuousLinearMap.coe_comp]; exact hinj_i.comp hbij_φ.1
  have hrange : (fderiv ℝ (i ∘ φ) x).range = (fderiv ℝ i (φ x)).range := by
    ext z
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, hfd_comp,
      ContinuousLinearMap.comp_apply]
    refine ⟨fun ⟨v, hv⟩ ↦ ⟨fderiv ℝ φ x v, hv⟩, fun ⟨w, hw⟩ ↦ ?_⟩
    rcases hbij_φ.2 w with ⟨v, rfl⟩
    exact ⟨v, hw⟩
  let b := stdOrthonormalBasis ℝ (fderiv ℝ (i ∘ φ) x).range
  let b' := b.map (LinearIsometryEquiv.ofEq _ _ hrange)
  let e : Fin (Module.finrank ℝ (fderiv ℝ (i ∘ φ) x).range) → EuclideanSpace ℝ (Fin n) :=
    fun k ↦ (LinearEquiv.ofInjective (fderiv ℝ (i ∘ φ) x).toLinearMap hinj_comp).symm (b k)
  have he : ∀ k, fderiv ℝ (i ∘ φ) x (e k) = b k := fun k ↦ by
    have h := (LinearEquiv.ofInjective (fderiv ℝ (i ∘ φ) x).toLinearMap hinj_comp).apply_symm_apply
      (b k)
    exact congrArg Subtype.val h
  let e' : Fin (Module.finrank ℝ (fderiv ℝ (i ∘ φ) x).range) → EuclideanSpace ℝ (Fin n) :=
    fun k ↦ fderiv ℝ φ x (e k)
  have he' : ∀ k, fderiv ℝ i (φ x) (e' k) = b' k := fun k ↦ by
    have h1 : fderiv ℝ i (φ x) (e' k) = fderiv ℝ (i ∘ φ) x (e k) := by
      change fderiv ℝ i (φ x) (fderiv ℝ φ x (e k)) = fderiv ℝ (i ∘ φ) x (e k)
      rw [hfd_comp]; rfl
    rw [h1, he k]; rfl
  rw [meanCurvatureVector_eq_sum hinj_comp b he, meanCurvatureVector_eq_sum hinj_i b' he']
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact hi.secondFundamentalForm_comp hφ hbij_φ.2 (e k) (e k)

/-- **Rotation to a vertical graphical translator**: if `u : ℝⁿ → ℝ` defines an entire graphical
translating soliton with velocity `T` and strictly positive mean curvature `H_u > 0` everywhere,
then for any linear isometry `O` of `ℝ^{n+1}` with `O T = e_{n+1}`, the rotated hypersurface
`O '' Set.range (graphImmersion u)` is the closed (hence intrinsically complete) vertical graph
`graphImmersion w '' Ω'.1` of a smooth vertical graphical translating soliton `w` over a nonempty
open connected domain `Ω'`. -/
theorem exists_vertical_translator_of_pos_meanCurvature {n : ℕ}
    {T : EuclideanSpace ℝ (Fin (n + 1))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsEntireGraphicalTranslator T u)
    (hHpos : ∀ x : EuclideanSpace ℝ (Fin n), 0 < graphMeanCurvature u x)
    (O : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (hOT : O T = EuclideanSpace.single (Fin.last n) (1 : ℝ)) :
    ∃ (Ω' : Opens (EuclideanSpace ℝ (Fin n))) (w : EuclideanSpace ℝ (Fin n) → ℝ),
      Ω'.carrier.Nonempty ∧ IsConnected Ω'.carrier ∧
        IsGraphicalTranslatorOn Ω'.carrier (EuclideanSpace.single (Fin.last n) (1 : ℝ)) w ∧
        O '' Set.range (graphImmersion u) = graphImmersion w '' Ω'.carrier ∧
        IsClosed (graphImmersion w '' Ω'.carrier) := by
  have hu' := isEntireGraphicalTranslator_iff.mp hu
  have hu_cd : ContDiff ℝ (∞ : ℕ∞ω) u := hu'.2.1
  have hu_pde : ∀ x, graphMeanCurvature u x = ⟪graphUpwardNormal u x, T⟫_ℝ := hu'.2.2
  have hXu_cd : ContDiff ℝ (∞ : ℕ∞ω) (graphImmersion u) := by
    have hfun : graphImmersion u = fun x ↦
        (WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).symm (Fin.snoc x.ofLp (u x)) := by
      ext x k; simp [graphImmersion_def]
    rw [hfun]
    refine (WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp ?_
    refine contDiff_pi.mpr fun k ↦ Fin.lastCases ?_ (fun i ↦ ?_) k
    · simpa [Fin.snoc_last] using hu_cd
    · simpa [Fin.snoc_castSucc] using (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  let φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ horizontalProj (O (graphImmersion u x))
  have hφ_cd : ContDiff ℝ (∞ : ℕ∞ω) φ :=
    horizontalProj.contDiff.comp (O.toContinuousLinearEquiv.contDiff.comp hXu_cd)
  have hφ_inj : Injective φ := by
    intro x₁ x₂ hφeq
    have hdiff_h : horizontalProj (O (graphImmersion u x₂) - O (graphImmersion u x₁)) = 0 := by
      rw [map_sub, sub_eq_zero]; exact hφeq.symm
    let s : ℝ := (O (graphImmersion u x₂) - O (graphImmersion u x₁)) (Fin.last n)
    have hdiff_e : O (graphImmersion u x₂) - O (graphImmersion u x₁) =
        s • EuclideanSpace.single (Fin.last n) (1 : ℝ) := by
      ext k
      refine Fin.lastCases (by simp [s]) (fun i ↦ ?_) k
      have hi := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) hdiff_h
      simp only [horizontalProj_apply_coord, PiLp.zero_apply] at hi
      simp [hi, Fin.castSucc_ne_last]
    have hdiff_T : graphImmersion u x₂ - graphImmersion u x₁ = s • T := by
      apply O.injective
      rw [map_sub, map_smul, hOT, hdiff_e]
    have hx₂ : x₂ = x₁ + s • horizontalProj T := by
      have hh := congrArg horizontalProj hdiff_T
      simp only [map_sub, map_smul, horizontalProj_graphImmersion] at hh
      exact eq_add_of_sub_eq' hh
    have hu₂ : u x₂ = u x₁ + s * T (Fin.last n) := by
      have hl := congrArg (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ z (Fin.last n)) hdiff_T
      simp only [PiLp.sub_apply, graphImmersion_last, PiLp.smul_apply, smul_eq_mul] at hl
      linarith
    let g : ℝ → ℝ := fun t ↦ u (x₁ + t • horizontalProj T) - (u x₁ + t * T (Fin.last n))
    have hg_deriv : ∀ t : ℝ, HasDerivAt g
        (-(graphAreaElement u (x₁ + t • horizontalProj T) *
          graphMeanCurvature u (x₁ + t • horizontalProj T))) t := fun t ↦ by
      have hγ : HasDerivAt (fun r : ℝ ↦ x₁ + r • horizontalProj T) (horizontalProj T) t := by
        simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (horizontalProj T)).const_add x₁
      have hu_at : HasFDerivAt u (fderiv ℝ u (x₁ + t • horizontalProj T))
          (x₁ + t • horizontalProj T) :=
        (hu_cd.differentiable (by simp) _).hasFDerivAt
      have h1 : HasDerivAt (fun r ↦ u (x₁ + r • horizontalProj T))
          (fderiv ℝ u (x₁ + t • horizontalProj T) (horizontalProj T)) t :=
        hu_at.comp_hasDerivAt t hγ
      have h2 : HasDerivAt (fun r ↦ u x₁ + r * T (Fin.last n)) (T (Fin.last n)) t := by
        simpa only [one_mul] using ((hasDerivAt_id' t).mul_const (T (Fin.last n))).const_add (u x₁)
      have h3 := h1.sub h2
      have hval : fderiv ℝ u (x₁ + t • horizontalProj T) (horizontalProj T) - T (Fin.last n) =
          -(graphAreaElement u (x₁ + t • horizontalProj T) *
            graphMeanCurvature u (x₁ + t • horizontalProj T)) := by
        generalize hx' : x₁ + t • horizontalProj T = x'
        have hgrad : fderiv ℝ u x' (horizontalProj T) = ⟪∇ u x', horizontalProj T⟫_ℝ := by
          have hT' : horizontalProj T =
              ∑ i : Fin n, (horizontalProj T) i • EuclideanSpace.single i (1 : ℝ) := by
            ext k; simp [Pi.single_apply]
          conv_lhs => rw [hT']
          rw [map_sum, PiLp.inner_apply]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_smul, smul_eq_mul, ← gradient_euclidean_apply]
          simp [RCLike.inner_apply]
        rw [hgrad, hu_pde, inner_graphUpwardNormal_eq_div_graphAreaElement]
        have hv_ne : graphAreaElement u x' ≠ 0 := graphAreaElement_ne_zero u x'
        field_simp [hv_ne]; ring
      rwa [hval] at h3
    have hg_anti : StrictAnti g := strictAnti_of_deriv_neg fun t ↦ by
      rw [(hg_deriv t).deriv]
      exact neg_lt_zero.mpr (mul_pos (graphAreaElement_pos u _) (hHpos _))
    have hg0 : g 0 = 0 := by simp [g]
    have hgs : g s = 0 := by simp [g, ← hx₂, hu₂]
    have hs0 : s = 0 := hg_anti.injective (hgs.trans hg0.symm)
    rw [hx₂, hs0, zero_smul, add_zero]
  have hφ_fd_inj : ∀ x, Injective (fderiv ℝ φ x) := fun x ↦ by
    let L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      horizontalProj.comp (O.toContinuousLinearEquiv : _ →L[ℝ] _)
    have hfd_φ : fderiv ℝ φ x = L.comp (fderiv ℝ (graphImmersion u) x) :=
      (L.hasFDerivAt.comp x (hXu_cd.differentiable (by simp) x).hasFDerivAt).fderiv
    refine (injective_iff_map_eq_zero _).mpr fun v hv ↦ ?_
    have hv' : horizontalProj (O (fderiv ℝ (graphImmersion u) x v)) = 0 := by
      simpa [hfd_φ, L] using hv
    let c : ℝ := (O (fderiv ℝ (graphImmersion u) x v)) (Fin.last n)
    have hO_eq : O (fderiv ℝ (graphImmersion u) x v) =
        c • EuclideanSpace.single (Fin.last n) (1 : ℝ) := by
      ext k
      refine Fin.lastCases (by simp [c]) (fun i ↦ ?_) k
      have hi := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) hv'
      simp only [horizontalProj_apply_coord, PiLp.zero_apply] at hi
      simp [hi, Fin.castSucc_ne_last]
    have hT_eq : fderiv ℝ (graphImmersion u) x v = c • T := by
      apply O.injective
      rw [map_smul, hOT, hO_eq]
    have horth : ⟪graphUpwardNormal u x, fderiv ℝ (graphImmersion u) x v⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal' _ _).mp
        (graphUpwardNormal_mem_orthogonal (hu_cd.differentiable (by simp) x)) _ ⟨v, rfl⟩
    rw [hT_eq, real_inner_smul_right, ← hu_pde x] at horth
    have hc0 : c = 0 := (mul_eq_zero.mp horth).resolve_right (hHpos x).ne'
    rw [hc0, zero_smul] at hT_eq
    exact injective_fderiv_graphImmersion (hu_cd.differentiable (by simp) x)
      (by rwa [map_zero])
  have hφ_fd_bij : ∀ x, Bijective (fderiv ℝ φ x) := fun x ↦
    ⟨hφ_fd_inj x, LinearMap.injective_iff_surjective.mp (hφ_fd_inj x)⟩
  let f'Equiv : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) := fun x ↦
    (LinearEquiv.ofBijective (fderiv ℝ φ x).toLinearMap (hφ_fd_bij x)).toContinuousLinearEquiv
  have hf'Equiv_coe : ∀ x, (f'Equiv x : _ →L[ℝ] _) = fderiv ℝ φ x := fun x ↦ by
    ext v; rfl
  have hφ_hasFD : ∀ x, HasFDerivAt φ (f'Equiv x : _ →L[ℝ] _) x := fun x ↦ by
    rw [hf'Equiv_coe]
    exact (hφ_cd.differentiable (by simp) x).hasFDerivAt
  have hΩ'_open : IsOpen (Set.range φ) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x, rfl⟩
    let e := (hφ_cd.contDiffAt (x := x)).toOpenPartialHomeomorph φ (hφ_hasFD x) (by simp)
    refine Filter.mem_of_superset (e.open_target.mem_nhds
      ((hφ_cd.contDiffAt (x := x)).image_mem_toOpenPartialHomeomorph_target (hφ_hasFD x)
        (by simp))) fun y hy ↦ ?_
    exact ⟨e.symm y, by
      have h1 := e.right_inv hy
      simpa [e, ContDiffAt.toOpenPartialHomeomorph_coe] using h1⟩
  let Ω' : Opens (EuclideanSpace ℝ (Fin n)) := ⟨Set.range φ, hΩ'_open⟩
  have hΩ'_ne : Ω'.carrier.Nonempty := ⟨φ 0, ⟨0, rfl⟩⟩
  have hΩ'_conn : IsConnected Ω'.carrier := by
    have hrange : Ω'.carrier = φ '' Set.univ := by simp [Ω']
    rw [hrange]
    exact isConnected_univ.image φ hφ_cd.continuous.continuousOn
  let ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := Function.invFun φ
  have hψ_left : ∀ x, ψ (φ x) = x := Function.leftInverse_invFun hφ_inj
  have hψ_right : ∀ y ∈ Ω'.carrier, φ (ψ y) = y := by
    rintro y ⟨x, rfl⟩
    rw [hψ_left]
  have hψ_cd : ContDiffOn ℝ (∞ : ℕ∞ω) ψ Ω'.carrier := by
    rintro _ ⟨x, rfl⟩
    have hf : ContDiffAt ℝ (∞ : ℕ∞ω) φ x := hφ_cd.contDiffAt
    have hloc_cd := hf.to_localInverse (hφ_hasFD x) (by simp)
    have hstrict := hf.hasStrictFDerivAt (hφ_hasFD x) (by simp)
    have hev : ψ =ᶠ[𝓝 (φ x)] hf.localInverse (hφ_hasFD x) (by simp) := by
      filter_upwards [hstrict.eventually_right_inverse] with y hy
      have h1 : φ (hf.localInverse (hφ_hasFD x) (by simp) y) = y := hy
      conv_lhs => rw [← h1]
      exact hψ_left _
    exact (hloc_cd.congr_of_eventuallyEq hev).contDiffWithinAt
  let w : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ (O (graphImmersion u (ψ y))) (Fin.last n)
  have hw_cd : ContDiffOn ℝ (∞ : ℕ∞ω) w Ω'.carrier :=
    (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n)).contDiff.contDiffOn.comp
      (O.toContinuousLinearEquiv.contDiff.contDiffOn.comp
        (hXu_cd.contDiffOn.comp hψ_cd (Set.mapsTo_univ _ _)) (Set.mapsTo_univ _ _))
      (Set.mapsTo_univ _ _)
  have hcomp_imm : ∀ x, O (graphImmersion u x) = graphImmersion w (φ x) := fun x ↦ by
    ext k
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · simp [w, graphImmersion_last, hψ_left]
    · simp [φ, graphImmersion_castSucc]
  have himg : O '' Set.range (graphImmersion u) = graphImmersion w '' Ω'.carrier := by
    ext p
    simp only [Set.mem_image, Set.mem_range, Ω']
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨φ x, ⟨x, rfl⟩, (hcomp_imm x).symm⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨graphImmersion u x, ⟨x, rfl⟩, hcomp_imm x⟩
  have hclosed : IsClosed (graphImmersion w '' Ω'.carrier) := by
    rw [← himg]
    exact O.toHomeomorph.isClosed_image.mpr (isClosed_range_graphImmersion hu_cd.continuous)
  have hw_pde : ∀ y ∈ Ω'.carrier,
      graphMeanCurvature w y =
        ⟪graphUpwardNormal w y, EuclideanSpace.single (Fin.last n) (1 : ℝ)⟫_ℝ := by
    rintro _ ⟨x, rfl⟩
    have hfun : O ∘ graphImmersion u = graphImmersion w ∘ φ := funext hcomp_imm
    have hw_cd_at : ContDiffAt ℝ (∞ : ℕ∞ω) w (φ x) :=
      hw_cd.contDiffAt (hΩ'_open.mem_nhds ⟨x, rfl⟩)
    have hXw_cd_at : ContDiffAt ℝ 2 (graphImmersion w) (φ x) := by
      have hfunw : graphImmersion w = fun y ↦
          (WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).symm (Fin.snoc y.ofLp (w y)) := by
        ext y k; simp [graphImmersion_def]
      rw [hfunw]
      refine (WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).symm.toContinuousLinearEquiv.contDiff
        |>.contDiffAt.comp (φ x) ?_
      refine contDiffAt_pi.mpr fun k ↦ Fin.lastCases ?_ (fun i ↦ ?_) k
      · simpa [Fin.snoc_last] using hw_cd_at.of_le (by simp)
      · simpa [Fin.snoc_castSucc] using (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt
    have hw_diff : DifferentiableAt ℝ w (φ x) := hw_cd_at.differentiableAt (by simp)
    have hHvec : meanCurvatureVector (graphImmersion w) (φ x) =
        O (meanCurvatureVector (graphImmersion u) x) := by
      calc meanCurvatureVector (graphImmersion w) (φ x)
          = meanCurvatureVector (graphImmersion w ∘ φ) x :=
            (meanCurvatureVector_comp_diffeo hXw_cd_at (hφ_cd.contDiffAt.of_le (by simp))
              (injective_fderiv_graphImmersion hw_diff) (hφ_fd_bij x)).symm
        _ = meanCurvatureVector (O ∘ graphImmersion u) x := by rw [← hfun]
        _ = O (meanCurvatureVector (graphImmersion u) x) :=
            meanCurvatureVector_comp_linearIsometryEquiv O (graphImmersion u) x
    have hν_orth : O (graphUpwardNormal u x) ∈ (fderiv ℝ (graphImmersion w) (φ x)).rangeᗮ := by
      rw [Submodule.mem_orthogonal']
      rintro _ ⟨v', rfl⟩
      rcases (hφ_fd_bij x).2 v' with ⟨v, rfl⟩
      have hchain : fderiv ℝ (graphImmersion w) (φ x) (fderiv ℝ φ x v) =
          O (fderiv ℝ (graphImmersion u) x v) := by
        have h1 : fderiv ℝ (graphImmersion w ∘ φ) x =
            (fderiv ℝ (graphImmersion w) (φ x)).comp (fderiv ℝ φ x) :=
          fderiv_comp x (hXw_cd_at.differentiableAt (by norm_num))
            (hφ_cd.differentiable (by simp) x)
        have h2 : fderiv ℝ (O ∘ graphImmersion u) x =
            (O.toContinuousLinearEquiv : _ →L[ℝ] _).comp (fderiv ℝ (graphImmersion u) x) :=
          O.toContinuousLinearEquiv.comp_fderiv
        have h3 : (fderiv ℝ (graphImmersion w) (φ x)).comp (fderiv ℝ φ x) =
            (O.toContinuousLinearEquiv : _ →L[ℝ] _).comp (fderiv ℝ (graphImmersion u) x) := by
          rw [← h1, ← hfun, h2]
        simpa using congrArg (fun L ↦ L v) h3
      change ⟪O (graphUpwardNormal u x), fderiv ℝ (graphImmersion w) (φ x) (fderiv ℝ φ x v)⟫_ℝ = 0
      rw [hchain, O.inner_map_map]
      exact (Submodule.mem_orthogonal' _ _).mp
        (graphUpwardNormal_mem_orthogonal (hu_cd.differentiable (by simp) x)) _ ⟨v, rfl⟩
    have hν_eq : O (graphUpwardNormal u x) = graphUpwardNormal w (φ x) := by
      have hsc := (mem_orthogonal_fderiv_graphImmersion_iff hw_diff).mp hν_orth
      set c := ⟪graphUpwardNormal w (φ x), O (graphUpwardNormal u x)⟫_ℝ
      have hc_abs : |c| = 1 := by
        have hnorm := congrArg norm hsc
        rw [O.norm_map, norm_graphUpwardNormal_eq_one, norm_smul, Real.norm_eq_abs,
          norm_graphUpwardNormal_eq_one, mul_one] at hnorm
        exact hnorm.symm
      have hc_pos : 0 < c := by
        have hlhs : 0 < ⟪O (graphUpwardNormal u x),
            EuclideanSpace.single (Fin.last n) (1 : ℝ)⟫_ℝ := by
          rw [← hOT, O.inner_map_map, ← hu_pde x]
          exact hHpos x
        have hrhs : 0 < ⟪graphUpwardNormal w (φ x),
            EuclideanSpace.single (Fin.last n) (1 : ℝ)⟫_ℝ := by
          rw [real_inner_comm, EuclideanSpace.inner_single_left]
          simpa [graphUpwardNormal_last] using inv_pos.mpr (graphAreaElement_pos w (φ x))
        rw [hsc, real_inner_smul_left] at hlhs
        exact pos_of_mul_pos_left hlhs hrhs.le
      have hc1 : c = 1 := by rwa [abs_of_pos hc_pos] at hc_abs
      rw [hsc, hc1, one_smul]
    calc graphMeanCurvature w (φ x)
        = ⟪graphUpwardNormal w (φ x), meanCurvatureVector (graphImmersion w) (φ x)⟫_ℝ :=
          graphMeanCurvature_def w (φ x)
      _ = ⟪O (graphUpwardNormal u x), O (meanCurvatureVector (graphImmersion u) x)⟫_ℝ := by
          rw [← hν_eq, hHvec]
      _ = ⟪graphUpwardNormal u x, meanCurvatureVector (graphImmersion u) x⟫_ℝ :=
          O.inner_map_map _ _
      _ = graphMeanCurvature u x := (graphMeanCurvature_def u x).symm
      _ = ⟪graphUpwardNormal u x, T⟫_ℝ := hu_pde x
      _ = ⟪O (graphUpwardNormal u x), O T⟫_ℝ := (O.inner_map_map _ _).symm
      _ = ⟪graphUpwardNormal w (φ x), EuclideanSpace.single (Fin.last n) (1 : ℝ)⟫_ℝ := by
          rw [hν_eq, hOT]
  refine ⟨Ω', w, hΩ'_ne, hΩ'_conn, ?_, himg, hclosed⟩
  exact isGraphicalTranslatorOn_iff.mpr ⟨hΩ'_ne, hΩ'_open, by simp, hw_cd, hw_pde⟩

end VerticalRotation

/-! ### Part 5: Bowl soliton existence, uniqueness, entropy, and classification pillars -/

section BowlAndClassificationPillars

/-- **Existence and uniqueness of the standard 2D bowl soliton**
(Altschuler–Wu 1994, *Calc. Var. Partial Differential Equations* 2(1), 101–111;
Clutterbuck–Schnürer–Schulze 2007, *Calc. Var. Partial Differential Equations* 29(3), 281–293),
proved unconditionally under standard Lean axioms: there is a unique entire smooth, radially
symmetric, strictly convex vertical graphical translating soliton `b : ℝ² → ℝ` with `b 0 = 0`
and quadratic lower growth. -/
theorem existsUnique_isStandardBowlSoliton2D :
    ∃! b : EuclideanSpace ℝ (Fin 2) → ℝ, IsStandardBowlSoliton2D b := by
  refine ⟨PaperLib.GeometricFlow.radialBowlGraph,
    ⟨PaperLib.GeometricFlow.isEntireGraphicalTranslator_radialBowlGraph,
      PaperLib.GeometricFlow.radialBowlGraph_zero,
      fun _ _ h ↦ PaperLib.GeometricFlow.radialBowlGraph_eq_of_norm_eq h,
      PaperLib.GeometricFlow.strictConvexOn_radialBowlGraph,
      1 / 4, by norm_num, 0, fun x ↦ by
        linarith [PaperLib.GeometricFlow.radialBowlGraph_lower_quad x]⟩,
    fun b hb ↦ PaperLib.GeometricFlow.eq_radialBowlGraph_of_radial_translator
      hb.1 hb.2.1 hb.2.2.1⟩

/-- **Entropy of the 2D bowl soliton**
(Hershkovits 2020, *J. Reine Angew. Math.* 766, 61–71, Theorem 1.2), proved unconditionally under
standard Lean axioms: the Colding–Minicozzi entropy of the standard 2D bowl soliton equals the
round circle entropy `MeasureTheory.sphereEntropy 1 = √(2π/e)`. -/
theorem hypersurfaceEntropy_isStandardBowlSoliton2D
    {b : EuclideanSpace ℝ (Fin 2) → ℝ} (hb : IsStandardBowlSoliton2D b) :
    hypersurfaceEntropy (Set.range (graphImmersion b)) =
      ENNReal.ofReal (MeasureTheory.sphereEntropy 1) := by
  have hb_eq : b = PaperLib.GeometricFlow.radialBowlGraph :=
    PaperLib.GeometricFlow.eq_radialBowlGraph_of_radial_translator hb.1 hb.2.1 hb.2.2.1
  subst hb_eq
  exact PaperLib.GeometricFlow.hypersurfaceEntropy_radialTranslatorGraph_eq_sphereEntropy_one
    PaperLib.GeometricFlow.isEntireGraphicalTranslator_radialBowlGraph
    PaperLib.GeometricFlow.radialBowlGraph_eq_radialBowlHeight
    PaperLib.ODE.radialBowlHeight_zero
    (fun {r} _ ↦ PaperLib.ODE.hasDerivAt_radialBowlHeight r)
    (fun {r} hr ↦
      ⟨PaperLib.ODE.radialBowlSlope_gt_half_mul hr, PaperLib.ODE.radialBowlSlope_lt_self hr⟩)
    PaperLib.ODE.radialBowlHeight_asymptotic_lower

/-- **Convexity of complete vertical graphical translators in `ℝ³`**
(Spruck–Xiao 2020, *Amer. J. Math.* 142(3), 993–1015, Theorem 1.1):
every intrinsically complete vertical graphical translating soliton over a nonempty open connected
domain `Ω ⊆ ℝ²` has positive semidefinite Hessian matrix everywhere on `Ω`.
Deduced as a corollary of the Hoffman–Ilmanen–Martín–White (2019) complete classification
(`PaperLib.TranslatingSoliton.hoffman_ilmanen_martin_white_complete_vertical_translator_2d`)
together with convexity of the bowl, tilted grim reaper, and Δ-wing families. -/
@[megatheorem_corollary]
theorem spruck_xiao_convexity_vertical_translator_2d
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (hΩ_ne : Ω.carrier.Nonempty)
    (hΩ_conn : IsConnected Ω.carrier) {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : IsGraphicalTranslatorOn Ω.carrier (EuclideanSpace.single (Fin.last 2) (1 : ℝ)) u)
    (hcomp : IsIntrinsicCompleteGraphOn Ω u (isGraphicalTranslatorOn_iff.mp hu).2.2.2.1) :
    ∀ x ∈ Ω.carrier, (graphHessianMatrix u x).PosSemidef := by
  have hu_cd : ContDiffOn ℝ 2 u Ω.carrier :=
    (isGraphicalTranslatorOn_iff.mp hu).2.2.2.1.of_le (by simp)
  have hconv : ConvexOn ℝ Ω.carrier u := by
    rcases PaperLib.TranslatingSoliton.hoffman_ilmanen_martin_white_complete_vertical_translator_2d
        hΩ_ne hΩ_conn hu hcomp with ⟨hΩ_univ, hbowl⟩ | hgr | hdw
    · rw [hΩ_univ]
      exact PaperLib.TranslatingSoliton.convexOn_of_isRigidRadialBowlGraph2D hbowl
    · exact PaperLib.TranslatingSoliton.convexOn_of_isRigidTiltedGrimReaper2D hgr
    · exact PaperLib.TranslatingSoliton.convexOn_of_isDeltaWingGraph2D hdw
  intro x hx
  exact PaperLib.TranslatingSoliton.posSemidef_graphHessianMatrix_of_convexOn Ω.is_open' hu_cd hconv
    hx

/-- **Classification of complete vertical graphical translators in `ℝ³`**
(Shahriyari 2015, *Geom. Dedicata* 175, 57–64, Corollary 4.3;
Wang 2011, *Ann. of Math.* 173(3), 1185–1239;
Hoffman–Ilmanen–Martín–White 2019, *Calc. Var. Partial Differential Equations* 58(4),
Paper No. 117, Theorems 6.7 & 7.1):
every intrinsically complete vertical graphical translating soliton over a nonempty open connected
domain `Ω ⊆ ℝ²` is either an entire 2D bowl soliton (`Ω = ℝ²`) or a graph over an open 2D slab.
Deduced as a corollary of
`PaperLib.TranslatingSoliton.hoffman_ilmanen_martin_white_complete_vertical_translator_2d`. -/
@[megatheorem_corollary]
theorem shahriyari_wang_himw_vertical_translator_2d
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (hΩ_ne : Ω.carrier.Nonempty)
    (hΩ_conn : IsConnected Ω.carrier) {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : IsGraphicalTranslatorOn Ω.carrier (EuclideanSpace.single (Fin.last 2) (1 : ℝ)) u)
    (hcomp : IsIntrinsicCompleteGraphOn Ω u (isGraphicalTranslatorOn_iff.mp hu).2.2.2.1) :
    (Ω.carrier = Set.univ ∧
        IsBowlSoliton2DAlong (EuclideanSpace.single (Fin.last 2) (1 : ℝ))
          (Set.range (graphImmersion u))) ∨
      IsOpenSlab2D Ω.carrier := by
  rcases PaperLib.TranslatingSoliton.hoffman_ilmanen_martin_white_complete_vertical_translator_2d
      hΩ_ne hΩ_conn hu hcomp with ⟨hΩ_univ, hbowl⟩ | hgr | hdw
  · left
    refine ⟨hΩ_univ, ?_⟩
    rcases PaperLib.TranslatingSoliton.isRigidRadialBowlGraph2D_iff.mp hbowl with ⟨x₀, c, hEq⟩
    have hstd : IsStandardBowlSoliton2D PaperLib.GeometricFlow.radialBowlGraph :=
      ⟨PaperLib.GeometricFlow.isEntireGraphicalTranslator_radialBowlGraph,
        PaperLib.GeometricFlow.radialBowlGraph_zero,
        fun _ _ h ↦ PaperLib.GeometricFlow.radialBowlGraph_eq_of_norm_eq h,
        PaperLib.GeometricFlow.strictConvexOn_radialBowlGraph,
        1 / 4, by norm_num, 0, fun x ↦ by
          linarith [PaperLib.GeometricFlow.radialBowlGraph_lower_quad x]⟩
    let p₀ : EuclideanSpace ℝ (Fin 3) :=
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm (Fin.snoc (α := fun _ ↦ ℝ) x₀.ofLp c)
    have hp₀_last : p₀ (Fin.last 2) = c := Fin.snoc_last (α := fun _ ↦ ℝ) c x₀.ofLp
    have hp₀_cast (i : Fin 2) : p₀ i.castSucc = x₀ i :=
      Fin.snoc_castSucc (α := fun _ ↦ ℝ) c x₀.ofLp i
    refine ⟨by simp, LinearIsometryEquiv.refl ℝ _, p₀, PaperLib.GeometricFlow.radialBowlGraph,
      rfl, hstd, ?_⟩
    ext q
    simp only [Set.mem_range, Set.mem_image, LinearIsometryEquiv.coe_refl, id_eq]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨graphImmersion PaperLib.GeometricFlow.radialBowlGraph (x - x₀),
        ⟨x - x₀, rfl⟩, ?_⟩
      ext k
      refine Fin.lastCases ?_ (fun i ↦ ?_) k
      · rw [PiLp.add_apply, graphImmersion_last, graphImmersion_last, hp₀_last, hEq x]
      · rw [PiLp.add_apply, graphImmersion_castSucc, graphImmersion_castSucc, hp₀_cast]
        simp
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      refine ⟨y + x₀, ?_⟩
      ext k
      refine Fin.lastCases ?_ (fun i ↦ ?_) k
      · rw [PiLp.add_apply, graphImmersion_last, graphImmersion_last, hp₀_last, hEq (y + x₀),
          add_sub_cancel_right]
      · rw [PiLp.add_apply, graphImmersion_castSucc, graphImmersion_castSucc, hp₀_cast]
        simp
  · exact Or.inr (PaperLib.TranslatingSoliton.exists_slab_of_isRigidTiltedGrimReaper2D hgr)
  · exact Or.inr (PaperLib.TranslatingSoliton.exists_slab_of_isDeltaWingGraph2D hdw)

end BowlAndClassificationPillars

/-! ### Part 6: Corollaries and completeness sharpness counterexample -/

section CorollariesAndSharpness

/-- Every entire vertical graphical translating soliton on `ℝ²` is a 2D bowl soliton translating
along `e₃`. -/
@[megatheorem_corollary]
theorem isBowlSoliton2DAlong_of_entire_vertical_translator_2d
    {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : IsEntireGraphicalTranslator (EuclideanSpace.single (Fin.last 2) (1 : ℝ)) u) :
    IsBowlSoliton2DAlong (EuclideanSpace.single (Fin.last 2) (1 : ℝ))
      (Set.range (graphImmersion u)) := by
  have hu_on : IsGraphicalTranslatorOn (⊤ : Opens (EuclideanSpace ℝ (Fin 2))).carrier
      (EuclideanSpace.single (Fin.last 2) (1 : ℝ)) u :=
    isEntireGraphicalTranslator_iff_on_univ.mp hu
  have hclass := shahriyari_wang_himw_vertical_translator_2d
    (Ω := (⊤ : Opens (EuclideanSpace ℝ (Fin 2))))
    Set.univ_nonempty isConnected_univ hu_on
    (isIntrinsicCompleteGraphOn_univ (isGraphicalTranslatorOn_iff.mp hu_on).2.2.2.1)
  rcases hclass with ⟨-, hbowl⟩ | hslab
  · exact hbowl
  · exact absurd hslab not_isOpenSlab2D_univ

/-- The Colding–Minicozzi entropy of the standard 2D bowl soliton is strictly less than `2`
(proved under standard Lean axioms). -/
theorem hypersurfaceEntropy_isStandardBowlSoliton2D_lt_two
    {b : EuclideanSpace ℝ (Fin 2) → ℝ} (hb : IsStandardBowlSoliton2D b) :
    hypersurfaceEntropy (Set.range (graphImmersion b)) < 2 := by
  rw [hypersurfaceEntropy_isStandardBowlSoliton2D hb,
    show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by norm_num]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr MeasureTheory.sphereEntropy_one_lt_two

/-- Sharpness counterexample (standard Lean axioms): restricting the 2D grim reaper cylinder to
the open ball `Metric.ball 0 (1 / 2)` yields a nonempty open connected vertical graphical
translating soliton whose domain is neither `Set.univ` nor an open 2D slab, showing that
completeness cannot be omitted from `shahriyari_wang_himw_vertical_translator_2d`. -/
theorem exists_incomplete_vertical_translator_on_ball_not_univ_not_slab :
    ∃ (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (u : EuclideanSpace ℝ (Fin 2) → ℝ),
      Ω.carrier.Nonempty ∧ IsConnected Ω.carrier ∧
        IsGraphicalTranslatorOn Ω.carrier (EuclideanSpace.single (Fin.last 2) (1 : ℝ)) u ∧
        Ω.carrier ≠ Set.univ ∧ ¬ IsOpenSlab2D Ω.carrier := by
  let Ω : Opens (EuclideanSpace ℝ (Fin 2)) :=
    ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2), Metric.isOpen_ball⟩
  have hr : (0 : ℝ) < 1 / 2 := by norm_num
  have hne : Ω.carrier.Nonempty := ⟨0, Metric.mem_ball_self hr⟩
  have hconn : IsConnected Ω.carrier :=
    (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)).isConnected hne
  have hsub : Ω.carrier ⊆ grimReaperSlab 1 := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hcoord : |x 0| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (0 : Fin 2)
    have hpi : (1 : ℝ) / 2 < Real.pi / 2 := by linarith [Real.two_le_pi]
    rw [mem_grimReaperSlab_iff]
    rcases abs_lt.mp (lt_of_le_of_lt hcoord (lt_trans hx hpi)) with ⟨h1, h2⟩
    exact ⟨by linarith, h2⟩
  have htr : IsGraphicalTranslatorOn Ω.carrier (EuclideanSpace.single (Fin.last 2) (1 : ℝ))
      (grimReaperFun (n := 1)) :=
    (isGraphicalTranslatorOn_grimReaperFun 1).mono hsub hne Ω.is_open'
  have hnot_univ : Ω.carrier ≠ Set.univ := by
    intro huniv
    have hmem : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ Ω.carrier := by rw [huniv]; trivial
    rw [Metric.mem_ball, dist_zero_right] at hmem
    have hnorm : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by simp
    rw [hnorm] at hmem
    norm_num at hmem
  exact ⟨Ω, grimReaperFun (n := 1), hne, hconn, htr, hnot_univ, not_isOpenSlab2D_ball hr⟩

end CorollariesAndSharpness

end TranslatingSoliton
