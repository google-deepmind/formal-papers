module

public import PaperLib.Geometry.Contact.CompatibleMetric
public import PaperLib.Geometry.MetricLieGroup.Milnor
public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import Mathlib.Algebra.Lie.Derivation.Basic

/-!
# Algebraic Bott Connection, Star-Ricci Curvature, and Solitons on Metric Lie Algebras

Algebraic pseudo-Riemannian Levi-Civita and Bott connections on finite-dimensional real Lie
algebras, general algebraic connection curvature, star-Ricci contractions and metric operators for
pointwise almost contact structures, algebraic and symmetric affine star-Ricci soliton equations,
left-invariant exterior differentials and contact/Reeb criteria, universal 3D Lorentzian
adapted-basis formulas (including universal steadiness of Bott affine star-Ricci solitons), and
nontrivial positive and negative witnesses on `LieAlgebra.Milnor3`.

## Main declarations

* `LieAlgebra.pseudoLeviCivita`, `apply_pseudoLeviCivita`, `two_mul_apply_pseudoLeviCivita`,
  `eq_pseudoLeviCivita_iff`, `pseudoLeviCivita_sub_swap`, `apply_pseudoLeviCivita_add`,
  `eq_pseudoLeviCivita_of_torsionFree_of_metricCompatible`.
* `LieAlgebra.bottConn`, `bottConn_horiz_horiz`, `bottConn_vert_horiz`, `bottConn_horiz_vert`,
  `bottConn_vert_vert`, `almostContactBottConn`, `η_almostContactBottConn_ξ`.
* `LieAlgebra.connCurvature`, `starRicci`, `starRicci_eq_sum_pseudoOrthonormal`, `starRicciOp`,
  `starRicciOp_selfAdjoint_iff`, `symmBilin`, `connLieDeriv`, `IsAlgStarRicciSoliton`,
  `isAlgStarRicciSoliton_iff_derivation`, `IsSelfAdjointAlgStarRicciSoliton`,
  `IsSymmAffineStarRicciSoliton`, `chevalleyExtDeriv`, `etaWedgeDEta`, `IsReebVector`,
  `IsLorentzianContactMetric`.
* `LieAlgebra.IsLorentzianAdaptedBasis`, `starRicciTau`, `leibniz_iff_basis3`,
  `isSymmAffineStarRicciSoliton_iff_basis_le`, `isSymmAffineStarRicciSoliton_iff_basis3`,
  `IsLorentzianAdaptedBasis.{starRicci_basis_eq,starRicciOp_basis_zero,starRicciOp_basis_one,
  starRicciOp_basis_two,starRicci_isSymm_iff,η_almostContactBottConn_e2,
  eq_zero_of_isSymmAffineStarRicciSoliton_bott,etaWedgeDEta_basis,isReebVector_iff}`.
* Witnesses on `LieAlgebra.Milnor3`: `milnor3LorentzBilin`, `milnor3AlmostContact`,
  `isLorentzianAdaptedBasis_milnor3`, `not_isLorentzianAdaptedBasis_neg_milnor3`,
  `isSymmAffineStarRicciSoliton_abelian_zero`, `not_isSymmAffineStarRicciSoliton_abelian_one`,
  `etaWedgeDEta_heisenberg`, `isReebVector_heisenberg`, `not_isReebVector_heisenberg_perturbed`,
  `isLorentzianContactMetric_heisenberg_one`, `not_isLorentzianContactMetric_heisenberg_zero`,
  `isSelfAdjointAlgStarRicciSoliton_heisenberg_bott_zero`,
  `not_isAlgStarRicciSoliton_heisenberg_bott_one`, `starRicci_heisenberg_leviCivita_zero_zero`.
-/

@[expose] public section

noncomputable section

namespace LieAlgebra

/-! ### 1. Pseudo-Riemannian Algebraic Levi-Civita Connection -/

section PseudoLeviCivita

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]

/-- The algebraic Levi-Civita connection `L →ₗ[ℝ] L →ₗ[ℝ] L` of a finite-dimensional real Lie
algebra equipped with a nondegenerate bilinear form `g`, defined via `g.metricSharp hnd` on the
Koszul functional `Z ↦ (1 / 2) * (g ⁅X, Y⁆ Z - g ⁅Y, Z⁆ X + g ⁅Z, X⁆ Y)`. -/
def pseudoLeviCivita (g : LinearMap.BilinForm ℝ L) (hnd : g.Nondegenerate) :
    L →ₗ[ℝ] L →ₗ[ℝ] L :=
  LinearMap.mk₂ ℝ
    (fun X Y ↦ g.metricSharp hnd
      { toFun := fun Z ↦ (1 / 2 : ℝ) * (g ⁅X, Y⁆ Z - g ⁅Y, Z⁆ X + g ⁅Z, X⁆ Y)
        map_add' := fun _ _ ↦ by
          simp only [map_add, lie_add, add_lie, LinearMap.add_apply]; ring
        map_smul' := fun _ _ ↦ by
          simp only [map_smul, lie_smul, smul_lie, LinearMap.smul_apply, smul_eq_mul,
            RingHom.id_apply]; ring })
    (fun _ _ _ ↦ by
      rw [← map_add]; congr 1; ext Z
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, add_lie, lie_add,
        map_add]; ring)
    (fun _ _ _ ↦ by
      rw [← map_smul]; congr 1; ext Z
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_lie, lie_smul,
        map_smul, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by
      rw [← map_add]; congr 1; ext Z
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, add_lie, lie_add,
        map_add]; ring)
    (fun _ _ _ ↦ by
      rw [← map_smul]; congr 1; ext Z
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_lie, lie_smul,
        map_smul, smul_eq_mul]; ring)

/-- Definitional unfolding of `LieAlgebra.pseudoLeviCivita`. -/
theorem pseudoLeviCivita_def (g : LinearMap.BilinForm ℝ L) (hnd : g.Nondegenerate) (X Y : L) :
    pseudoLeviCivita g hnd X Y = g.metricSharp hnd
      { toFun := fun Z ↦ (1 / 2 : ℝ) * (g ⁅X, Y⁆ Z - g ⁅Y, Z⁆ X + g ⁅Z, X⁆ Y)
        map_add' := fun _ _ ↦ by
          simp only [map_add, lie_add, add_lie, LinearMap.add_apply]; ring
        map_smul' := fun _ _ ↦ by
          simp only [map_smul, lie_smul, smul_lie, LinearMap.smul_apply, smul_eq_mul,
            RingHom.id_apply]; ring } := rfl

section Eval
variable (g : LinearMap.BilinForm ℝ L) (hnd : g.Nondegenerate)

/-- The pseudo-Riemannian algebraic Koszul formula:
`g (pseudoLeviCivita g hnd X Y) Z = (1 / 2) * (g ⁅X, Y⁆ Z - g ⁅Y, Z⁆ X + g ⁅Z, X⁆ Y)`. -/
@[simp, grind =] theorem apply_pseudoLeviCivita (X Y Z : L) :
    g (pseudoLeviCivita g hnd X Y) Z =
      (1 / 2 : ℝ) * (g ⁅X, Y⁆ Z - g ⁅Y, Z⁆ X + g ⁅Z, X⁆ Y) := by
  rw [pseudoLeviCivita_def, g.apply_metricSharp_apply hnd]; rfl

/-- Cleared-denominator pseudo-Riemannian algebraic Koszul formula. -/
theorem two_mul_apply_pseudoLeviCivita (X Y Z : L) :
    2 * g (pseudoLeviCivita g hnd X Y) Z = g ⁅X, Y⁆ Z - g ⁅Y, Z⁆ X + g ⁅Z, X⁆ Y := by
  rw [apply_pseudoLeviCivita]; ring

/-- Characterization of `pseudoLeviCivita g hnd X Y` by pairing against all vectors. -/
theorem eq_pseudoLeviCivita_iff (X Y W : L) :
    W = pseudoLeviCivita g hnd X Y ↔
      ∀ Z : L, 2 * g W Z = g ⁅X, Y⁆ Z - g ⁅Y, Z⁆ X + g ⁅Z, X⁆ Y := by
  refine ⟨fun h Z ↦ h ▸ two_mul_apply_pseudoLeviCivita g hnd X Y Z, fun h ↦ ?_⟩
  refine sub_eq_zero.mp (hnd.1 (W - pseudoLeviCivita g hnd X Y) fun Z ↦ ?_)
  rw [map_sub, LinearMap.sub_apply]
  linarith [h Z, two_mul_apply_pseudoLeviCivita g hnd X Y Z]

/-- Torsion-freeness of `pseudoLeviCivita`: `∇_X Y - ∇_Y X = ⁅X, Y⁆`. -/
theorem pseudoLeviCivita_sub_swap (X Y : L) :
    pseudoLeviCivita g hnd X Y - pseudoLeviCivita g hnd Y X = ⁅X, Y⁆ := by
  refine sub_eq_zero.mp (hnd.1 _ fun Z ↦ ?_)
  simp only [map_sub, LinearMap.sub_apply, apply_pseudoLeviCivita]
  rw [← lie_skew X Y, ← lie_skew X Z, ← lie_skew Y Z]
  simp only [map_neg, LinearMap.neg_apply]; ring
end Eval

/-- Metric compatibility of `pseudoLeviCivita` for a symmetric nondegenerate bilinear form `g`. -/
theorem apply_pseudoLeviCivita_add {g : LinearMap.BilinForm ℝ L} (hg : g.IsSymm)
    (hnd : g.Nondegenerate) (X Y Z : L) :
    g (pseudoLeviCivita g hnd X Y) Z + g Y (pseudoLeviCivita g hnd X Z) = 0 := by
  rw [hg.eq Y (pseudoLeviCivita g hnd X Z), apply_pseudoLeviCivita, apply_pseudoLeviCivita,
    ← lie_skew X Z, ← lie_skew Y Z, ← lie_skew X Y]
  simp only [map_neg, LinearMap.neg_apply]; ring

/-- For a symmetric nondegenerate bilinear form `g`, `g (∇_X X) X = 0`. -/
@[grind =] theorem apply_pseudoLeviCivita_self_self {g : LinearMap.BilinForm ℝ L} (hg : g.IsSymm)
    (hnd : g.Nondegenerate) (X : L) :
    g (pseudoLeviCivita g hnd X X) X = 0 := by
  have h := apply_pseudoLeviCivita_add hg hnd X X X
  rw [hg.eq X (pseudoLeviCivita g hnd X X)] at h; linarith

/-- Uniqueness of `pseudoLeviCivita` from torsion-freeness and metric compatibility. -/
theorem eq_pseudoLeviCivita_of_torsionFree_of_metricCompatible {g : LinearMap.BilinForm ℝ L}
    (hg : g.IsSymm) (hnd : g.Nondegenerate) (U : L → L → L)
    (htor : ∀ X Y, U X Y - U Y X = ⁅X, Y⁆)
    (hmet : ∀ X Y Z, g (U X Y) Z + g Y (U X Z) = 0) (X Y : L) :
    U X Y = pseudoLeviCivita g hnd X Y := by
  rw [eq_pseudoLeviCivita_iff]; intro Z
  have h1 := hmet X Y Z; have h2 := hmet Y Z X; have h3 := hmet Z X Y
  have t1 : g (U X Y) Z - g (U Y X) Z = g ⁅X, Y⁆ Z := by
    rw [← LinearMap.sub_apply, ← map_sub, htor]
  have t2 : g (U Y Z) X - g (U Z Y) X = g ⁅Y, Z⁆ X := by
    rw [← LinearMap.sub_apply, ← map_sub, htor]
  have t3 : g (U Z X) Y - g (U X Z) Y = g ⁅Z, X⁆ Y := by
    rw [← LinearMap.sub_apply, ← map_sub, htor]
  rw [hg.eq Y (U X Z)] at h1; rw [hg.eq Z (U Y X)] at h2; rw [hg.eq X (U Z Y)] at h3; linarith

end PseudoLeviCivita

/-! ### 2. General Algebraic Bott Connection and Almost Contact Bott Connection -/

section BottConnection

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

private theorem horizProj_comp_self (S : TauCeti.AlmostContactStructure L) :
    ((LinearMap.id : L →ₗ[ℝ] L) - S.η.smulRight S.ξ).comp
        ((LinearMap.id : L →ₗ[ℝ] L) - S.η.smulRight S.ξ) =
      (LinearMap.id : L →ₗ[ℝ] L) - S.η.smulRight S.ξ := by ext v; simp [S.η_ξ]

private theorem horizProj_apply_of_η_eq_zero (S : TauCeti.AlmostContactStructure L)
    {X : L} (hX : S.η X = 0) : ((LinearMap.id : L →ₗ[ℝ] L) - S.η.smulRight S.ξ) X = X := by
  simp [hX]

private theorem horizProj_ξ (S : TauCeti.AlmostContactStructure L) :
    ((LinearMap.id : L →ₗ[ℝ] L) - S.η.smulRight S.ξ) S.ξ = 0 := by simp [S.η_ξ]

section BottOps
variable [FiniteDimensional ℝ L] (g : LinearMap.BilinForm ℝ L) (hnd : g.Nondegenerate)

/-- The **algebraic Bott connection** associated to a nondegenerate bilinear form `g` and a
horizontal projection `πH : L →ₗ[ℝ] L` (with complementary vertical projection `πV = id - πH`),
defined by
`∇^B_X Y = πH (∇^L_{πH X} (πH Y)) + πH ⁅πV X, πH Y⁆ + πV ⁅πH X, πV Y⁆ + πV (∇^L_{πV X} (πV Y))`. -/
def bottConn (πH : L →ₗ[ℝ] L) : L →ₗ[ℝ] L →ₗ[ℝ] L :=
  let πV : L →ₗ[ℝ] L := (LinearMap.id : L →ₗ[ℝ] L) - πH
  let lc := pseudoLeviCivita g hnd
  LinearMap.mk₂ ℝ
    (fun X Y ↦ πH (lc (πH X) (πH Y)) + πH ⁅πV X, πH Y⁆ +
      πV ⁅πH X, πV Y⁆ + πV (lc (πV X) (πV Y)))
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply, add_lie]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_lie, smul_add])
    (fun _ _ _ ↦ by simp only [map_add, lie_add]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, lie_smul, smul_add])

/-- Definitional unfolding of `LieAlgebra.bottConn`. -/
theorem bottConn_def (πH : L →ₗ[ℝ] L) (X Y : L) :
    bottConn g hnd πH X Y =
      πH (pseudoLeviCivita g hnd (πH X) (πH Y)) +
      πH ⁅((LinearMap.id : L →ₗ[ℝ] L) - πH) X, πH Y⁆ +
      ((LinearMap.id : L →ₗ[ℝ] L) - πH) ⁅πH X, ((LinearMap.id : L →ₗ[ℝ] L) - πH) Y⁆ +
      ((LinearMap.id : L →ₗ[ℝ] L) - πH) (pseudoLeviCivita g hnd
        (((LinearMap.id : L →ₗ[ℝ] L) - πH) X) (((LinearMap.id : L →ₗ[ℝ] L) - πH) Y)) := rfl

@[simp, grind =] theorem bottConn_apply (πH : L →ₗ[ℝ] L) (X Y : L) :
    bottConn g hnd πH X Y =
      πH (pseudoLeviCivita g hnd (πH X) (πH Y)) +
      πH ⁅((LinearMap.id : L →ₗ[ℝ] L) - πH) X, πH Y⁆ +
      ((LinearMap.id : L →ₗ[ℝ] L) - πH) ⁅πH X, ((LinearMap.id : L →ₗ[ℝ] L) - πH) Y⁆ +
      ((LinearMap.id : L →ₗ[ℝ] L) - πH) (pseudoLeviCivita g hnd
        (((LinearMap.id : L →ₗ[ℝ] L) - πH) X) (((LinearMap.id : L →ₗ[ℝ] L) - πH) Y)) := rfl

/-- Horizontal-horizontal rule for `bottConn`: `∇^B_X Y = πH (∇^L_X Y)`. -/
theorem bottConn_horiz_horiz (πH : L →ₗ[ℝ] L) {X Y : L} (hX : πH X = X) (hY : πH Y = Y) :
    bottConn g hnd πH X Y = πH (pseudoLeviCivita g hnd X Y) := by
  have hVX : ((LinearMap.id : L →ₗ[ℝ] L) - πH) X = 0 := by simp [hX]
  have hVY : ((LinearMap.id : L →ₗ[ℝ] L) - πH) Y = 0 := by simp [hY]
  rw [bottConn_apply, hX, hY, hVX, hVY]; simp

/-- Vertical-horizontal rule for `bottConn`: `∇^B_X Y = πH ⁅X, Y⁆`. -/
theorem bottConn_vert_horiz (πH : L →ₗ[ℝ] L) {X Y : L} (hX : πH X = 0) (hY : πH Y = Y) :
    bottConn g hnd πH X Y = πH ⁅X, Y⁆ := by
  have hVX : ((LinearMap.id : L →ₗ[ℝ] L) - πH) X = X := by simp [hX]
  have hVY : ((LinearMap.id : L →ₗ[ℝ] L) - πH) Y = 0 := by simp [hY]
  rw [bottConn_apply, hX, hY, hVX, hVY]; simp

/-- Horizontal-vertical rule for `bottConn`: `∇^B_X Y = (id - πH) ⁅X, Y⁆`. -/
theorem bottConn_horiz_vert (πH : L →ₗ[ℝ] L) {X Y : L} (hX : πH X = X) (hY : πH Y = 0) :
    bottConn g hnd πH X Y = ((LinearMap.id : L →ₗ[ℝ] L) - πH) ⁅X, Y⁆ := by
  have hVX : ((LinearMap.id : L →ₗ[ℝ] L) - πH) X = 0 := by simp [hX]
  have hVY : ((LinearMap.id : L →ₗ[ℝ] L) - πH) Y = Y := by simp [hY]
  rw [bottConn_apply, hX, hY, hVX, hVY]; simp

/-- Vertical-vertical rule for `bottConn`: `∇^B_X Y = (id - πH) (∇^L_X Y)`. -/
theorem bottConn_vert_vert (πH : L →ₗ[ℝ] L) {X Y : L} (hX : πH X = 0) (hY : πH Y = 0) :
    bottConn g hnd πH X Y =
      ((LinearMap.id : L →ₗ[ℝ] L) - πH) (pseudoLeviCivita g hnd X Y) := by
  have hVX : ((LinearMap.id : L →ₗ[ℝ] L) - πH) X = X := by simp [hX]
  have hVY : ((LinearMap.id : L →ₗ[ℝ] L) - πH) Y = Y := by simp [hY]
  rw [bottConn_apply, hX, hY, hVX, hVY]; simp

/-- When `πH` is idempotent, the horizontal distribution `{Y | πH Y = Y}` is parallel. -/
theorem bottConn_mem_horiz {πH : L →ₗ[ℝ] L} (hproj : πH.comp πH = πH) (X : L) {Y : L}
    (hY : πH Y = Y) : πH (bottConn g hnd πH X Y) = bottConn g hnd πH X Y := by
  have hVY : ((LinearMap.id : L →ₗ[ℝ] L) - πH) Y = 0 := by simp [hY]
  have hid (v : L) : πH (πH v) = πH v := DFunLike.congr_fun hproj v
  rw [bottConn_apply, hVY, hY]; simp [hid]

/-- When `πH` is idempotent, the vertical distribution `{Y | πH Y = 0}` is parallel. -/
theorem bottConn_mem_vert {πH : L →ₗ[ℝ] L} (hproj : πH.comp πH = πH) (X : L) {Y : L}
    (hY : πH Y = 0) : πH (bottConn g hnd πH X Y) = 0 := by
  have hVY : ((LinearMap.id : L →ₗ[ℝ] L) - πH) Y = Y := by simp [hY]
  have hid (v : L) : πH (πH v) = πH v := DFunLike.congr_fun hproj v
  rw [bottConn_apply, hVY, hY]; simp [hid]

/-- The **almost contact Bott connection** associated to a nondegenerate bilinear form `g` and a
pointwise almost contact structure `S = (φ, ξ, η)`, obtained from `bottConn` with horizontal
projection `πH = id - η ⊗ ξ` onto `ker η`. -/
def almostContactBottConn (S : TauCeti.AlmostContactStructure L) : L →ₗ[ℝ] L →ₗ[ℝ] L :=
  bottConn g hnd ((LinearMap.id : L →ₗ[ℝ] L) - S.η.smulRight S.ξ)

/-- Definitional unfolding of `LieAlgebra.almostContactBottConn`. -/
theorem almostContactBottConn_def (S : TauCeti.AlmostContactStructure L) :
    almostContactBottConn g hnd S =
      bottConn g hnd ((LinearMap.id : L →ₗ[ℝ] L) - S.η.smulRight S.ξ) := rfl

/-- Horizontal-horizontal evaluation of `almostContactBottConn` on `ker S.η`. -/
theorem almostContactBottConn_horiz_horiz (S : TauCeti.AlmostContactStructure L) {X Y : L}
    (hX : S.η X = 0) (hY : S.η Y = 0) :
    almostContactBottConn g hnd S X Y =
      pseudoLeviCivita g hnd X Y - S.η (pseudoLeviCivita g hnd X Y) • S.ξ := by
  rw [almostContactBottConn_def, bottConn_horiz_horiz g hnd _
    (horizProj_apply_of_η_eq_zero S hX) (horizProj_apply_of_η_eq_zero S hY)]; simp

/-- Characteristic-horizontal evaluation of `almostContactBottConn`:
`∇^B_ξ Y = ⁅ξ, Y⁆ - η(⁅ξ, Y⁆) • ξ` for `Y ∈ ker η`. -/
theorem almostContactBottConn_ξ_horiz (S : TauCeti.AlmostContactStructure L) {Y : L}
    (hY : S.η Y = 0) :
    almostContactBottConn g hnd S S.ξ Y = ⁅S.ξ, Y⁆ - S.η ⁅S.ξ, Y⁆ • S.ξ := by
  rw [almostContactBottConn_def, bottConn_vert_horiz g hnd _
    (horizProj_ξ S) (horizProj_apply_of_η_eq_zero S hY)]; simp

/-- Horizontal-characteristic evaluation of `almostContactBottConn`:
`∇^B_X ξ = η(⁅X, ξ⁆) • ξ` for `X ∈ ker η`. -/
theorem almostContactBottConn_horiz_ξ (S : TauCeti.AlmostContactStructure L) {X : L}
    (hX : S.η X = 0) :
    almostContactBottConn g hnd S X S.ξ = S.η ⁅X, S.ξ⁆ • S.ξ := by
  rw [almostContactBottConn_def, bottConn_horiz_vert g hnd _
    (horizProj_apply_of_η_eq_zero S hX) (horizProj_ξ S)]; simp

/-- Characteristic-characteristic evaluation of `almostContactBottConn`:
`∇^B_ξ ξ = η(∇^L_ξ ξ) • ξ`. -/
theorem almostContactBottConn_ξ_ξ (S : TauCeti.AlmostContactStructure L) :
    almostContactBottConn g hnd S S.ξ S.ξ = S.η (pseudoLeviCivita g hnd S.ξ S.ξ) • S.ξ := by
  rw [almostContactBottConn_def, bottConn_vert_vert g hnd _ (horizProj_ξ S) (horizProj_ξ S)]; simp

/-- The contact hyperplane `ker S.η` is parallel for `almostContactBottConn`. -/
theorem η_almostContactBottConn_of_η_eq_zero (S : TauCeti.AlmostContactStructure L) (X : L)
    {Y : L} (hY : S.η Y = 0) : S.η (almostContactBottConn g hnd S X Y) = 0 := by
  have h := bottConn_mem_horiz g hnd (horizProj_comp_self S) X (horizProj_apply_of_η_eq_zero S hY)
  rw [← almostContactBottConn_def] at h
  have hsub : S.η (almostContactBottConn g hnd S X Y) • S.ξ = 0 := by
    simpa using congrArg (fun v ↦ almostContactBottConn g hnd S X Y - v) h
  simpa [S.η_ξ] using congrArg S.η hsub

/-- Vertical component of `∇^B_ξ V` for an arbitrary vector `V : L`. -/
theorem η_almostContactBottConn_ξ (S : TauCeti.AlmostContactStructure L) (V : L) :
    S.η (almostContactBottConn g hnd S S.ξ V) =
      S.η V * S.η (pseudoLeviCivita g hnd S.ξ S.ξ) := by
  have hV : V = (V - S.η V • S.ξ) + S.η V • S.ξ := by abel
  have hker : S.η (V - S.η V • S.ξ) = 0 := by simp [S.η_ξ]
  conv_lhs => rw [hV]
  rw [map_add, map_smul, map_add, map_smul,
    η_almostContactBottConn_of_η_eq_zero g hnd S S.ξ hker, zero_add,
    almostContactBottConn_ξ_ξ, map_smul, S.η_ξ, smul_eq_mul, smul_eq_mul, mul_one]

end BottOps
end BottConnection

/-! ### 3. General Algebraic Curvature, Star-Ricci Tensor, Solitons, and Contact Forms -/

section BilinearHelpers

variable {L : Type*} [AddCommGroup L] [Module ℝ L]

/-- A bilinear form diagonal in a finite basis is symmetric. -/
theorem isSymm_of_pseudoOrthonormal {ι : Type*} [Finite ι] [DecidableEq ι]
    {g : LinearMap.BilinForm ℝ L} (e : Module.Basis ι ℝ L) (ε : ι → ℝ)
    (hb : ∀ i j, g (e i) (e j) = if i = j then ε i else 0) : g.IsSymm := by
  have := Fintype.ofFinite ι
  refine ⟨fun u v ↦ ?_⟩
  conv_lhs => rw [← e.sum_repr u, ← e.sum_repr v]
  conv_rhs => rw [← e.sum_repr u, ← e.sum_repr v]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hb,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- A bilinear form diagonal with `±1` entries in a finite basis is nondegenerate. -/
theorem nondegenerate_of_pseudoOrthonormal {ι : Type*} [Finite ι] [DecidableEq ι]
    {g : LinearMap.BilinForm ℝ L} (e : Module.Basis ι ℝ L) (ε : ι → ℝ)
    (hε : ∀ i, ε i ^ 2 = 1) (hb : ∀ i j, g (e i) (e j) = if i = j then ε i else 0) :
    g.Nondegenerate := by
  have := Fintype.ofFinite ι
  have hne (i : ι) : ε i ≠ 0 := fun h0 ↦ by have := hε i; rw [h0] at this; norm_num at this
  have hsymm := isSymm_of_pseudoOrthonormal e ε hb
  have hleft : g.SeparatingLeft := fun v hv ↦ by
    rw [← e.sum_repr v]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi := hv (e i); rw [← e.sum_repr v] at hi
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hb,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hi
    rw [(mul_eq_zero.mp hi).resolve_right (hne i), zero_smul]
  exact ⟨hleft, fun v hv ↦ hleft v fun w ↦ by rw [hsymm.eq]; exact hv w⟩

/-- The symmetrized bilinear form `(1 / 2) • (B + B.flip)` of a bilinear form `B`. -/
def symmBilin (B : LinearMap.BilinForm ℝ L) : LinearMap.BilinForm ℝ L :=
  (1 / 2 : ℝ) • (B + B.flip)

theorem symmBilin_def (B : LinearMap.BilinForm ℝ L) :
    symmBilin B = (1 / 2 : ℝ) • (B + B.flip) := rfl

@[simp, grind =] theorem symmBilin_apply (B : LinearMap.BilinForm ℝ L) (X Y : L) :
    symmBilin B X Y = (1 / 2 : ℝ) * (B X Y + B Y X) := rfl

/-- `symmBilin B` is always symmetric. -/
theorem symmBilin_isSymm (B : LinearMap.BilinForm ℝ L) : (symmBilin B).IsSymm :=
  ⟨fun _ _ ↦ by simp only [symmBilin_apply]; ring⟩

/-- A bilinear form equals its symmetrization if and only if it is symmetric. -/
theorem symmBilin_eq_self_iff (B : LinearMap.BilinForm ℝ L) : symmBilin B = B ↔ B.IsSymm := by
  refine ⟨fun h ↦ h ▸ symmBilin_isSymm B, fun h ↦ ?_⟩
  ext X Y; simp only [symmBilin_apply, h.eq Y X]; ring

/-- The algebraic affine metric deformation `(X, Y) ↦ g (conn X V) Y + g X (conn Y V)` induced by
a connection `conn` and vector `V`. -/
def connLieDeriv (g : LinearMap.BilinForm ℝ L) (conn : L →ₗ[ℝ] L →ₗ[ℝ] L) (V : L) :
    LinearMap.BilinForm ℝ L :=
  g.compLeft (conn.flip V) + g.compRight (conn.flip V)

theorem connLieDeriv_def (g : LinearMap.BilinForm ℝ L) (conn : L →ₗ[ℝ] L →ₗ[ℝ] L) (V : L) :
    connLieDeriv g conn V = g.compLeft (conn.flip V) + g.compRight (conn.flip V) := rfl

@[simp, grind =] theorem connLieDeriv_apply (g : LinearMap.BilinForm ℝ L)
    (conn : L →ₗ[ℝ] L →ₗ[ℝ] L) (V X Y : L) :
    connLieDeriv g conn V X Y = g (conn X V) Y + g X (conn Y V) := rfl

/-- For symmetric `g`, `connLieDeriv g conn V` is symmetric. -/
theorem connLieDeriv_isSymm {g : LinearMap.BilinForm ℝ L} (hg : g.IsSymm)
    (conn : L →ₗ[ℝ] L →ₗ[ℝ] L) (V : L) : (connLieDeriv g conn V).IsSymm :=
  ⟨fun X Y ↦ by simp only [connLieDeriv_apply, hg.eq Y (conn X V), hg.eq X (conn Y V)]; ring⟩

end BilinearHelpers

section CurvatureAndSolitons

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

section ConnCurv
variable (conn : L →ₗ[ℝ] L →ₗ[ℝ] L)

/-- The algebraic curvature endomorphism `R(X, Y) = [conn_X, conn_Y] - conn_{[X, Y]}` of a
bilinear algebraic connection `conn : L →ₗ[ℝ] L →ₗ[ℝ] L`. -/
def connCurvature (X Y : L) : L →ₗ[ℝ] L :=
  (conn X).comp (conn Y) - (conn Y).comp (conn X) - conn ⁅X, Y⁆

theorem connCurvature_def (X Y : L) :
    connCurvature conn X Y = (conn X).comp (conn Y) - (conn Y).comp (conn X) - conn ⁅X, Y⁆ := rfl

@[simp, grind =] theorem connCurvature_apply (X Y Z : L) :
    connCurvature conn X Y Z = conn X (conn Y Z) - conn Y (conn X Z) - conn ⁅X, Y⁆ Z := rfl

theorem connCurvature_skew (X Y : L) : connCurvature conn X Y = -connCurvature conn Y X := by
  ext Z; simp only [connCurvature_apply, LinearMap.neg_apply, ← lie_skew X Y, map_neg]; abel

@[simp, grind =] theorem connCurvature_self (X : L) : connCurvature conn X X = 0 := by ext Z; simp

theorem connCurvature_add_left (X₁ X₂ Y : L) :
    connCurvature conn (X₁ + X₂) Y = connCurvature conn X₁ Y + connCurvature conn X₂ Y := by
  ext Z; simp only [connCurvature_apply, LinearMap.add_apply, map_add, add_lie]; abel

theorem connCurvature_add_right (X Y₁ Y₂ : L) :
    connCurvature conn X (Y₁ + Y₂) = connCurvature conn X Y₁ + connCurvature conn X Y₂ := by
  ext Z; simp only [connCurvature_apply, LinearMap.add_apply, map_add, lie_add]; abel

theorem connCurvature_smul_left (c : ℝ) (X Y : L) :
    connCurvature conn (c • X) Y = c • connCurvature conn X Y := by
  ext Z; simp only [connCurvature_apply, LinearMap.smul_apply, map_smul, smul_lie, smul_sub]

theorem connCurvature_smul_right (c : ℝ) (X Y : L) :
    connCurvature conn X (c • Y) = c • connCurvature conn X Y := by
  ext Z; simp only [connCurvature_apply, LinearMap.smul_apply, map_smul, lie_smul, smul_sub]

@[simp] theorem connCurvature_zero_left (Y : L) : connCurvature conn 0 Y = 0 := by ext Z; simp

@[simp] theorem connCurvature_zero_right (X : L) : connCurvature conn X 0 = 0 := by ext Z; simp
end ConnCurv

/-- The **star-Ricci bilinear form** `Ric*(X, Y) = (1 / 2) * tr(Z ↦ R(X, φ Y)(φ Z))` of an
almost contact structure `S` and algebraic connection `conn`. -/
def starRicci (S : TauCeti.AlmostContactStructure L) (conn : L →ₗ[ℝ] L →ₗ[ℝ] L) :
    LinearMap.BilinForm ℝ L :=
  LinearMap.mk₂ ℝ
    (fun X Y ↦ (1 / 2 : ℝ) * LinearMap.trace ℝ L ((connCurvature conn X (S.φ Y)).comp S.φ))
    (fun _ _ _ ↦ by rw [connCurvature_add_left, LinearMap.add_comp, map_add]; ring)
    (fun _ _ _ ↦ by rw [connCurvature_smul_left, LinearMap.smul_comp, map_smul, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by rw [map_add, connCurvature_add_right, LinearMap.add_comp, map_add]; ring)
    (fun _ _ _ ↦ by
      rw [map_smul, connCurvature_smul_right, LinearMap.smul_comp, map_smul, smul_eq_mul]; ring)

theorem starRicci_def (S : TauCeti.AlmostContactStructure L) (conn : L →ₗ[ℝ] L →ₗ[ℝ] L)
    (X Y : L) :
    starRicci S conn X Y =
      (1 / 2 : ℝ) * LinearMap.trace ℝ L ((connCurvature conn X (S.φ Y)).comp S.φ) := rfl

@[simp, grind =] theorem starRicci_apply (S : TauCeti.AlmostContactStructure L)
    (conn : L →ₗ[ℝ] L →ₗ[ℝ] L) (X Y : L) :
    starRicci S conn X Y =
      (1 / 2 : ℝ) * LinearMap.trace ℝ L ((connCurvature conn X (S.φ Y)).comp S.φ) := rfl

/-- **Signed pseudo-orthonormal contraction formula for `starRicci`**: in any finite basis `e`
with `g (e i) (e j) = if i = j then ε i else 0` and `ε i ^ 2 = 1`,
`starRicci S conn X Y = (1 / 2) * ∑ i, ε i * g (R(X, φ Y)(φ (e i))) (e i)`. -/
theorem starRicci_eq_sum_pseudoOrthonormal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : LinearMap.BilinForm ℝ L) (S : TauCeti.AlmostContactStructure L)
    (conn : L →ₗ[ℝ] L →ₗ[ℝ] L) (e : Module.Basis ι ℝ L) (ε : ι → ℝ)
    (hε : ∀ i, ε i ^ 2 = 1) (hb : ∀ i j, g (e i) (e j) = if i = j then ε i else 0) (X Y : L) :
    starRicci S conn X Y =
      (1 / 2 : ℝ) * ∑ i, ε i * g (connCurvature conn X (S.φ Y) (S.φ (e i))) (e i) := by
  have : FiniteDimensional ℝ L := Module.Finite.of_basis e
  have hnd : g.Nondegenerate := nondegenerate_of_pseudoOrthonormal e ε hε hb
  rw [starRicci_apply, ← g.metricTrace_compLeft hnd ((connCurvature conn X (S.φ Y)).comp S.φ),
    g.metricTrace_eq_sum_pseudoOrthonormal hnd _ e ε hε hb]
  rfl

/-- `(g, S, conn)` is a **symmetric affine star-Ricci soliton** with potential vector `V : L` and
soliton constant `lam : ℝ` if
`connLieDeriv g conn V X Y + 2 * symmBilin (starRicci S conn) X Y = 2 * lam * g X Y`
for all `X, Y : L`. -/
def IsSymmAffineStarRicciSoliton (g : LinearMap.BilinForm ℝ L)
    (S : TauCeti.AlmostContactStructure L) (conn : L →ₗ[ℝ] L →ₗ[ℝ] L) (V : L) (lam : ℝ) : Prop :=
  ∀ X Y : L, connLieDeriv g conn V X Y + 2 * symmBilin (starRicci S conn) X Y = 2 * lam * g X Y

theorem isSymmAffineStarRicciSoliton_def (g : LinearMap.BilinForm ℝ L)
    (S : TauCeti.AlmostContactStructure L) (conn : L →ₗ[ℝ] L →ₗ[ℝ] L) (V : L) (lam : ℝ) :
    IsSymmAffineStarRicciSoliton g S conn V lam ↔
      ∀ X Y : L, connLieDeriv g conn V X Y + 2 * symmBilin (starRicci S conn) X Y =
        2 * lam * g X Y := Iff.rfl

@[simp, grind =] theorem isSymmAffineStarRicciSoliton_iff (g : LinearMap.BilinForm ℝ L)
    (S : TauCeti.AlmostContactStructure L) (conn : L →ₗ[ℝ] L →ₗ[ℝ] L) (V : L) (lam : ℝ) :
    IsSymmAffineStarRicciSoliton g S conn V lam ↔
      ∀ X Y : L, connLieDeriv g conn V X Y + 2 * symmBilin (starRicci S conn) X Y =
        2 * lam * g X Y := Iff.rfl

/-- **Upper-triangular basis reduction for symmetric affine star-Ricci solitons**: when `g` is
symmetric, the soliton equation holds on all pairs `(X, Y)` if and only if it holds on all
upper-triangular basis pairs `(e i, e j)` with `i ≤ j`. -/
theorem isSymmAffineStarRicciSoliton_iff_basis_le {ι : Type*} [Finite ι] [LinearOrder ι]
    {g : LinearMap.BilinForm ℝ L} (hg : g.IsSymm) (S : TauCeti.AlmostContactStructure L)
    (conn : L →ₗ[ℝ] L →ₗ[ℝ] L) (V : L) (lam : ℝ) (e : Module.Basis ι ℝ L) :
    IsSymmAffineStarRicciSoliton g S conn V lam ↔
      ∀ i j : ι, i ≤ j →
        connLieDeriv g conn V (e i) (e j) + 2 * symmBilin (starRicci S conn) (e i) (e j) =
          2 * lam * g (e i) (e j) := by
  have := Fintype.ofFinite ι
  refine ⟨fun h i j _ ↦ h (e i) (e j), fun h X Y ↦ ?_⟩
  let E : LinearMap.BilinForm ℝ L :=
    connLieDeriv g conn V + (2 : ℝ) • symmBilin (starRicci S conn) - (2 * lam) • g
  have hEsymm : E.IsSymm :=
    ((connLieDeriv_isSymm hg conn V).add ((symmBilin_isSymm _).smul (2 : ℝ))).sub
      (hg.smul (2 * lam))
  have hEbasis (i j : ι) : E (e i) (e j) = 0 := by
    rcases le_total i j with hij | hji
    · have := h i j hij
      change connLieDeriv g conn V (e i) (e j) + 2 * symmBilin (starRicci S conn) (e i) (e j) -
        2 * lam * g (e i) (e j) = 0; linarith
    · rw [hEsymm.eq (e i) (e j)]; have := h j i hji
      change connLieDeriv g conn V (e j) (e i) + 2 * symmBilin (starRicci S conn) (e j) (e i) -
        2 * lam * g (e j) (e i) = 0; linarith
  have hEXY : E X Y = 0 := by
    rw [← e.sum_repr X, ← e.sum_repr Y]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      hEbasis, mul_zero, Finset.sum_const_zero]
  change connLieDeriv g conn V X Y + 2 * symmBilin (starRicci S conn) X Y - 2 * lam * g X Y = 0
    at hEXY
  linarith

/-- The left-invariant Chevalley–Eilenberg exterior derivative `dη(X, Y) = -η ⁅X, Y⁆` of a dual
covector `η : Module.Dual ℝ L`. -/
def chevalleyExtDeriv (η : Module.Dual ℝ L) : LinearMap.BilinForm ℝ L :=
  LinearMap.mk₂ ℝ (fun X Y ↦ -η ⁅X, Y⁆)
    (fun _ _ _ ↦ by simp only [add_lie, map_add]; ring)
    (fun _ _ _ ↦ by simp only [smul_lie, map_smul, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [lie_add, map_add]; ring)
    (fun _ _ _ ↦ by simp only [lie_smul, map_smul, smul_eq_mul]; ring)

theorem chevalleyExtDeriv_def (η : Module.Dual ℝ L) (X Y : L) :
    chevalleyExtDeriv η X Y = -η ⁅X, Y⁆ := rfl

@[simp, grind =] theorem chevalleyExtDeriv_apply (η : Module.Dual ℝ L) (X Y : L) :
    chevalleyExtDeriv η X Y = -η ⁅X, Y⁆ := rfl

/-- `chevalleyExtDeriv η` is an alternating bilinear form. -/
theorem chevalleyExtDeriv_isAlt (η : Module.Dual ℝ L) : (chevalleyExtDeriv η).IsAlt :=
  fun _ ↦ by simp

theorem chevalleyExtDeriv_skew (η : Module.Dual ℝ L) (X Y : L) :
    chevalleyExtDeriv η X Y = -chevalleyExtDeriv η Y X := by
  rw [chevalleyExtDeriv_apply, chevalleyExtDeriv_apply, ← lie_skew X Y, map_neg, neg_neg]

/-- The wedge evaluation `(η ∧ dη)(X, Y, Z)` for a left-invariant 1-form `η`. -/
def etaWedgeDEta (η : Module.Dual ℝ L) (X Y Z : L) : ℝ :=
  η X * chevalleyExtDeriv η Y Z + η Y * chevalleyExtDeriv η Z X +
    η Z * chevalleyExtDeriv η X Y

theorem etaWedgeDEta_def (η : Module.Dual ℝ L) (X Y Z : L) :
    etaWedgeDEta η X Y Z =
      η X * chevalleyExtDeriv η Y Z + η Y * chevalleyExtDeriv η Z X +
        η Z * chevalleyExtDeriv η X Y := rfl

/-- `ξ` is a **Reeb vector** for `η` if `η ξ = 1` and `dη(ξ, X) = 0` for all `X : L`. -/
def IsReebVector (η : Module.Dual ℝ L) (ξ : L) : Prop :=
  η ξ = 1 ∧ ∀ X : L, chevalleyExtDeriv η ξ X = 0

theorem isReebVector_def (η : Module.Dual ℝ L) (ξ : L) :
    IsReebVector η ξ ↔ η ξ = 1 ∧ ∀ X : L, chevalleyExtDeriv η ξ X = 0 := Iff.rfl

@[simp, grind =] theorem isReebVector_iff (η : Module.Dual ℝ L) (ξ : L) :
    IsReebVector η ξ ↔ η ξ = 1 ∧ ∀ X : L, chevalleyExtDeriv η ξ X = 0 := Iff.rfl

/-- `(g, S)` satisfies the **Lorentzian contact metric condition** with scale `k : ℝ` if
`dη(X, Y) = k * g X (S.φ Y)` for all `X, Y : L`. -/
def IsLorentzianContactMetric (g : LinearMap.BilinForm ℝ L)
    (S : TauCeti.AlmostContactStructure L) (k : ℝ) : Prop :=
  ∀ X Y : L, chevalleyExtDeriv S.η X Y = k * g X (S.φ Y)

theorem isLorentzianContactMetric_def (g : LinearMap.BilinForm ℝ L)
    (S : TauCeti.AlmostContactStructure L) (k : ℝ) :
    IsLorentzianContactMetric g S k ↔
      ∀ X Y : L, chevalleyExtDeriv S.η X Y = k * g X (S.φ Y) := Iff.rfl

@[simp, grind =] theorem isLorentzianContactMetric_iff (g : LinearMap.BilinForm ℝ L)
    (S : TauCeti.AlmostContactStructure L) (k : ℝ) :
    IsLorentzianContactMetric g S k ↔
      ∀ X Y : L, chevalleyExtDeriv S.η X Y = k * g X (S.φ Y) := Iff.rfl

section FiniteDim
variable [FiniteDimensional ℝ L] (g : LinearMap.BilinForm ℝ L) (hnd : g.Nondegenerate)
  (S : TauCeti.AlmostContactStructure L) (conn : L →ₗ[ℝ] L →ₗ[ℝ] L)

/-- The **star-Ricci metric operator** `Q* : L →ₗ[ℝ] L` raising the right index of
`starRicci S conn` via a nondegenerate bilinear form `g`. -/
def starRicciOp : L →ₗ[ℝ] L := g.metricOp hnd (starRicci S conn)

theorem starRicciOp_def : starRicciOp g hnd S conn = g.metricOp hnd (starRicci S conn) := rfl

@[simp, grind =] theorem apply_starRicciOp_apply (X Y : L) :
    g (starRicciOp g hnd S conn X) Y = starRicci S conn X Y :=
  g.apply_metricOp_apply hnd (starRicci S conn) X Y

theorem eq_starRicciOp_iff (T : L →ₗ[ℝ] L) :
    T = starRicciOp g hnd S conn ↔ ∀ X Y, g (T X) Y = starRicci S conn X Y :=
  g.eq_metricOp_iff hnd (starRicci S conn) T

/-- `(g, S, conn)` is an **algebraic star-Ricci soliton** with constant `c : ℝ` if there exists a
Lie derivation `D` of `L` such that `starRicciOp g hnd S conn = c • id + D`. -/
def IsAlgStarRicciSoliton (c : ℝ) : Prop :=
  ∃ D : LieDerivation ℝ L L,
    starRicciOp g hnd S conn = c • (LinearMap.id : L →ₗ[ℝ] L) + D.toLinearMap

theorem isAlgStarRicciSoliton_def (c : ℝ) :
    IsAlgStarRicciSoliton g hnd S conn c ↔
      ∃ D : LieDerivation ℝ L L,
        starRicciOp g hnd S conn = c • (LinearMap.id : L →ₗ[ℝ] L) + D.toLinearMap := Iff.rfl

@[simp, grind =] theorem isAlgStarRicciSoliton_iff (c : ℝ) :
    IsAlgStarRicciSoliton g hnd S conn c ↔
      ∃ D : LieDerivation ℝ L L,
        starRicciOp g hnd S conn = c • (LinearMap.id : L →ₗ[ℝ] L) + D.toLinearMap := Iff.rfl

/-- Equivalent derivation characterization of `IsAlgStarRicciSoliton`: `Q* = c • id + D` for some
Lie derivation `D` if and only if `Q* - c • id` satisfies the Leibniz rule on all pairs. -/
theorem isAlgStarRicciSoliton_iff_derivation (c : ℝ) :
    IsAlgStarRicciSoliton g hnd S conn c ↔
      ∀ X Y : L,
        (starRicciOp g hnd S conn - c • (LinearMap.id : L →ₗ[ℝ] L)) ⁅X, Y⁆ =
          ⁅(starRicciOp g hnd S conn - c • (LinearMap.id : L →ₗ[ℝ] L)) X, Y⁆ +
          ⁅X, (starRicciOp g hnd S conn - c • (LinearMap.id : L →ₗ[ℝ] L)) Y⁆ := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨D, hD⟩ X Y
    have hsub : starRicciOp g hnd S conn - c • (LinearMap.id : L →ₗ[ℝ] L) = D.toLinearMap := by
      rw [hD, add_sub_cancel_left]
    rw [hsub, LieDerivation.coeFn_coe, D.apply_lie_eq_add X Y, add_comm]
  · refine ⟨⟨starRicciOp g hnd S conn - c • (LinearMap.id : L →ₗ[ℝ] L), fun X Y ↦ ?_⟩, ?_⟩
    · rw [h X Y, ← lie_skew Y, sub_neg_eq_add, add_comm]
    · simp only [add_sub_cancel]

/-- `(g, S, conn)` is a **self-adjoint algebraic star-Ricci soliton** with constant `c : ℝ` if
`starRicci S conn` is symmetric and `IsAlgStarRicciSoliton g hnd S conn c` holds. -/
def IsSelfAdjointAlgStarRicciSoliton (c : ℝ) : Prop :=
  (starRicci S conn).IsSymm ∧ IsAlgStarRicciSoliton g hnd S conn c

theorem isSelfAdjointAlgStarRicciSoliton_def (c : ℝ) :
    IsSelfAdjointAlgStarRicciSoliton g hnd S conn c ↔
      (starRicci S conn).IsSymm ∧ IsAlgStarRicciSoliton g hnd S conn c := Iff.rfl

@[simp, grind =] theorem isSelfAdjointAlgStarRicciSoliton_iff (c : ℝ) :
    IsSelfAdjointAlgStarRicciSoliton g hnd S conn c ↔
      (starRicci S conn).IsSymm ∧ IsAlgStarRicciSoliton g hnd S conn c := Iff.rfl
end FiniteDim

/-- For symmetric nondegenerate `g`, `starRicciOp` is `g`-self-adjoint if and only if
`starRicci S conn` is symmetric. -/
theorem starRicciOp_selfAdjoint_iff [FiniteDimensional ℝ L] {g : LinearMap.BilinForm ℝ L}
    (hg : g.IsSymm) (hnd : g.Nondegenerate) (S : TauCeti.AlmostContactStructure L)
    (conn : L →ₗ[ℝ] L →ₗ[ℝ] L) :
    (∀ X Y, g (starRicciOp g hnd S conn X) Y = g X (starRicciOp g hnd S conn Y)) ↔
      (starRicci S conn).IsSymm := by
  rw [LinearMap.BilinForm.isSymm_def]
  refine ⟨fun h X Y ↦ ?_, fun h X Y ↦ ?_⟩
  · simpa only [apply_starRicciOp_apply, hg.eq X (starRicciOp g hnd S conn Y)] using h X Y
  · rw [apply_starRicciOp_apply, hg.eq X (starRicciOp g hnd S conn Y), apply_starRicciOp_apply, h]

end CurvatureAndSolitons

/-! ### 4. Universal 3D Lorentzian Adapted-Basis Theory -/

section LorentzianAdaptedBasis3D

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- **3-pair basis criterion for Lie derivations in dimension 3**: a linear endomorphism `D` of
a 3-dimensional real Lie algebra satisfies the Leibniz rule on all pairs if and only if it
satisfies the Leibniz rule on `(e 0, e 1)`, `(e 0, e 2)`, and `(e 1, e 2)`. -/
theorem leibniz_iff_basis3 (D : L →ₗ[ℝ] L) (e : Module.Basis (Fin 3) ℝ L) :
    (∀ X Y : L, D ⁅X, Y⁆ = ⁅D X, Y⁆ + ⁅X, D Y⁆) ↔
      (D ⁅e 0, e 1⁆ = ⁅D (e 0), e 1⁆ + ⁅e 0, D (e 1)⁆ ∧
       D ⁅e 0, e 2⁆ = ⁅D (e 0), e 2⁆ + ⁅e 0, D (e 2)⁆ ∧
       D ⁅e 1, e 2⁆ = ⁅D (e 1), e 2⁆ + ⁅e 1, D (e 2)⁆) := by
  refine ⟨fun h ↦ ⟨h (e 0) (e 1), h (e 0) (e 2), h (e 1) (e 2)⟩, ?_⟩
  rintro ⟨h01, h02, h12⟩ X Y
  have hswap (u v : L) (h : D ⁅u, v⁆ = ⁅D u, v⁆ + ⁅u, D v⁆) :
      D ⁅v, u⁆ = ⁅D v, u⁆ + ⁅v, D u⁆ := by
    rw [← lie_skew v u, map_neg, h, ← lie_skew (D v) u, ← lie_skew v (D u)]; abel
  have hself (u : L) : D ⁅u, u⁆ = ⁅D u, u⁆ + ⁅u, D u⁆ := by
    rw [lie_self, map_zero, ← lie_skew u (D u), add_neg_cancel]
  have h10 := hswap (e 0) (e 1) h01; have h20 := hswap (e 0) (e 2) h02
  have h21 := hswap (e 1) (e 2) h12
  conv_lhs => rw [← e.sum_repr X, ← e.sum_repr Y, Fin.sum_univ_three, Fin.sum_univ_three]
  conv_rhs => rw [← e.sum_repr X, ← e.sum_repr Y, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [add_lie, lie_add, smul_lie, lie_smul, map_add, map_smul,
    hself, h01, h02, h12, h10, h20, h21, smul_add]; abel

/-- **6-pair upper-triangular basis criterion for 3D symmetric affine star-Ricci solitons**. -/
theorem isSymmAffineStarRicciSoliton_iff_basis3 {g : LinearMap.BilinForm ℝ L} (hg : g.IsSymm)
    (S : TauCeti.AlmostContactStructure L) (conn : L →ₗ[ℝ] L →ₗ[ℝ] L) (V : L) (lam : ℝ)
    (e : Module.Basis (Fin 3) ℝ L) :
    IsSymmAffineStarRicciSoliton g S conn V lam ↔
      (connLieDeriv g conn V (e 0) (e 0) + 2 * symmBilin (starRicci S conn) (e 0) (e 0) =
          2 * lam * g (e 0) (e 0) ∧
       connLieDeriv g conn V (e 0) (e 1) + 2 * symmBilin (starRicci S conn) (e 0) (e 1) =
          2 * lam * g (e 0) (e 1) ∧
       connLieDeriv g conn V (e 0) (e 2) + 2 * symmBilin (starRicci S conn) (e 0) (e 2) =
          2 * lam * g (e 0) (e 2) ∧
       connLieDeriv g conn V (e 1) (e 1) + 2 * symmBilin (starRicci S conn) (e 1) (e 1) =
          2 * lam * g (e 1) (e 1) ∧
       connLieDeriv g conn V (e 1) (e 2) + 2 * symmBilin (starRicci S conn) (e 1) (e 2) =
          2 * lam * g (e 1) (e 2) ∧
       connLieDeriv g conn V (e 2) (e 2) + 2 * symmBilin (starRicci S conn) (e 2) (e 2) =
          2 * lam * g (e 2) (e 2)) := by
  rw [isSymmAffineStarRicciSoliton_iff_basis_le hg S conn V lam e]
  refine ⟨fun h ↦ ⟨h 0 0 le_rfl, h 0 1 (by decide), h 0 2 (by decide), h 1 1 le_rfl,
      h 1 2 (by decide), h 2 2 le_rfl⟩, ?_⟩
  rintro ⟨h00, h01, h02, h11, h12, h22⟩ i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- A basis `e : Module.Basis (Fin 3) ℝ L` is a **Lorentzian adapted basis** for `(g, S)` if
`g` has diagonal signature `(+, +, -)` in `e`, `S.φ (e 0) = e 1`, `S.φ (e 1) = -e 0`,
`S.φ (e 2) = 0`, `S.ξ = e 2`, and `S.η X = -g X (e 2)` for all `X : L`. -/
def IsLorentzianAdaptedBasis (g : LinearMap.BilinForm ℝ L)
    (S : TauCeti.AlmostContactStructure L) (e : Module.Basis (Fin 3) ℝ L) : Prop :=
  (∀ i j : Fin 3, g (e i) (e j) = if i = j then (if i = 2 then -1 else 1) else 0) ∧
    S.φ (e 0) = e 1 ∧ S.φ (e 1) = -e 0 ∧ S.φ (e 2) = 0 ∧ S.ξ = e 2 ∧
    ∀ X : L, S.η X = -g X (e 2)

theorem isLorentzianAdaptedBasis_def (g : LinearMap.BilinForm ℝ L)
    (S : TauCeti.AlmostContactStructure L) (e : Module.Basis (Fin 3) ℝ L) :
    IsLorentzianAdaptedBasis g S e ↔
      (∀ i j : Fin 3, g (e i) (e j) = if i = j then (if i = 2 then -1 else 1) else 0) ∧
        S.φ (e 0) = e 1 ∧ S.φ (e 1) = -e 0 ∧ S.φ (e 2) = 0 ∧ S.ξ = e 2 ∧
        ∀ X : L, S.η X = -g X (e 2) := Iff.rfl

@[simp, grind =] theorem isLorentzianAdaptedBasis_iff (g : LinearMap.BilinForm ℝ L)
    (S : TauCeti.AlmostContactStructure L) (e : Module.Basis (Fin 3) ℝ L) :
    IsLorentzianAdaptedBasis g S e ↔
      (∀ i j : Fin 3, g (e i) (e j) = if i = j then (if i = 2 then -1 else 1) else 0) ∧
        S.φ (e 0) = e 1 ∧ S.φ (e 1) = -e 0 ∧ S.φ (e 2) = 0 ∧ S.ξ = e 2 ∧
        ∀ X : L, S.η X = -g X (e 2) := Iff.rfl

/-- The skew-symmetric horizontal curvature pairing
`τ(i, j) = (1 / 2) * (g (R(e i, e j) (e 1)) (e 0) - g (R(e i, e j) (e 0)) (e 1))`
governing the 3D star-Ricci tensor in an adapted basis `e`. -/
def starRicciTau (g : LinearMap.BilinForm ℝ L) (conn : L →ₗ[ℝ] L →ₗ[ℝ] L)
    (e : Module.Basis (Fin 3) ℝ L) (i j : Fin 3) : ℝ :=
  (1 / 2 : ℝ) * (g (connCurvature conn (e i) (e j) (e 1)) (e 0) -
    g (connCurvature conn (e i) (e j) (e 0)) (e 1))

theorem starRicciTau_def (g : LinearMap.BilinForm ℝ L) (conn : L →ₗ[ℝ] L →ₗ[ℝ] L)
    (e : Module.Basis (Fin 3) ℝ L) (i j : Fin 3) :
    starRicciTau g conn e i j =
      (1 / 2 : ℝ) * (g (connCurvature conn (e i) (e j) (e 1)) (e 0) -
        g (connCurvature conn (e i) (e j) (e 0)) (e 1)) := rfl

theorem starRicciTau_skew (g : LinearMap.BilinForm ℝ L) (conn : L →ₗ[ℝ] L →ₗ[ℝ] L)
    (e : Module.Basis (Fin 3) ℝ L) (i j : Fin 3) :
    starRicciTau g conn e j i = -starRicciTau g conn e i j := by
  simp only [starRicciTau_def, connCurvature_skew conn (e j) (e i), LinearMap.neg_apply, map_neg]
  ring

@[simp, grind =] theorem starRicciTau_self (g : LinearMap.BilinForm ℝ L)
    (conn : L →ₗ[ℝ] L →ₗ[ℝ] L) (e : Module.Basis (Fin 3) ℝ L) (i : Fin 3) :
    starRicciTau g conn e i i = 0 := by simp [starRicciTau_def]

namespace IsLorentzianAdaptedBasis

variable {g : LinearMap.BilinForm ℝ L} {S : TauCeti.AlmostContactStructure L}
  {e : Module.Basis (Fin 3) ℝ L}

theorem g_basis (h : IsLorentzianAdaptedBasis g S e) (i j : Fin 3) :
    g (e i) (e j) = if i = j then (if i = 2 then -1 else 1) else 0 := h.1 i j

theorem φ_zero (h : IsLorentzianAdaptedBasis g S e) : S.φ (e 0) = e 1 := h.2.1

theorem φ_one (h : IsLorentzianAdaptedBasis g S e) : S.φ (e 1) = -e 0 := h.2.2.1

theorem φ_two (h : IsLorentzianAdaptedBasis g S e) : S.φ (e 2) = 0 := h.2.2.2.1

theorem ξ_eq (h : IsLorentzianAdaptedBasis g S e) : S.ξ = e 2 := h.2.2.2.2.1

theorem η_apply (h : IsLorentzianAdaptedBasis g S e) (X : L) : S.η X = -g X (e 2) := h.2.2.2.2.2 X

/-- Any bilinear form admitting a Lorentzian adapted basis is symmetric. -/
theorem isSymm (h : IsLorentzianAdaptedBasis g S e) : g.IsSymm :=
  isSymm_of_pseudoOrthonormal e (fun i ↦ if i = 2 then -1 else 1) h.1

/-- Any bilinear form admitting a Lorentzian adapted basis is nondegenerate. -/
theorem nondegenerate (h : IsLorentzianAdaptedBasis g S e) : g.Nondegenerate :=
  nondegenerate_of_pseudoOrthonormal e (fun i ↦ if i = 2 then -1 else 1)
    (fun i ↦ by fin_cases i <;> norm_num) h.1

/-- In a Lorentzian adapted basis, `S.η X` equals the `e 2`-coordinate `e.repr X 2`. -/
theorem η_eq_repr_two (h : IsLorentzianAdaptedBasis g S e) (X : L) : S.η X = e.repr X 2 := by
  rw [h.η_apply, ← e.sum_repr X, Fin.sum_univ_three]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h.g_basis]
  norm_num

/-- Coordinate expansion of any vector `v` in a Lorentzian adapted basis via `g`-pairings. -/
theorem eq_sum_g_basis (h : IsLorentzianAdaptedBasis g S e) (v : L) :
    v = g v (e 0) • e 0 + g v (e 1) • e 1 - g v (e 2) • e 2 := by
  conv_lhs => rw [← e.sum_repr v, Fin.sum_univ_three]
  have hc (k : Fin 3) : g v (e k) = e.repr v k * (if k = 2 then -1 else 1) := by
    conv_lhs => rw [← e.sum_repr v]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      h.g_basis, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h0 : g v (e 0) = e.repr v 0 := by simpa using hc 0
  have h1 : g v (e 1) = e.repr v 1 := by simpa using hc 1
  have h2 : g v (e 2) = -e.repr v 2 := by simpa using hc 2
  rw [h0, h1, h2, neg_smul, sub_neg_eq_add]

/-- **Universal 3D star-Ricci matrix formula**: in any Lorentzian adapted basis `e`,
`starRicci S conn (e i) (e j)` is given by
`![![K, 0, 0], ![0, K, 0], ![U, W, 0]] i j`, where `K = starRicciTau g conn e 0 1`,
`U = -starRicciTau g conn e 1 2`, and `W = starRicciTau g conn e 0 2`. -/
theorem starRicci_basis_eq (h : IsLorentzianAdaptedBasis g S e)
    (conn : L →ₗ[ℝ] L →ₗ[ℝ] L) (i j : Fin 3) :
    starRicci S conn (e i) (e j) =
      ![![starRicciTau g conn e 0 1, 0, 0],
        ![0, starRicciTau g conn e 0 1, 0],
        ![-starRicciTau g conn e 1 2, starRicciTau g conn e 0 2, 0]] i j := by
  rw [starRicci_eq_sum_pseudoOrthonormal g S conn e (fun k ↦ if k = 2 then -1 else 1)
    (fun k ↦ by fin_cases k <;> norm_num) h.1, Fin.sum_univ_three]
  have hsimp (X Y : L) :
      (1 / 2 : ℝ) *
        ((if (0 : Fin 3) = 2 then (-1 : ℝ) else 1) *
            g (connCurvature conn X (S.φ Y) (S.φ (e 0))) (e 0) +
          (if (1 : Fin 3) = 2 then (-1 : ℝ) else 1) *
            g (connCurvature conn X (S.φ Y) (S.φ (e 1))) (e 1) +
          (if (2 : Fin 3) = 2 then (-1 : ℝ) else 1) *
            g (connCurvature conn X (S.φ Y) (S.φ (e 2))) (e 2)) =
        (1 / 2 : ℝ) * (g (connCurvature conn X (S.φ Y) (e 1)) (e 0) -
          g (connCurvature conn X (S.φ Y) (e 0)) (e 1)) := by
    rw [h.φ_zero, h.φ_one, h.φ_two]
    simp only [map_neg, map_zero, LinearMap.neg_apply, LinearMap.zero_apply]; norm_num; ring
  have hneg (A B : L) : connCurvature conn A (-B) = connCurvature conn B A := by
    rw [show (-B : L) = (-1 : ℝ) • B by simp, connCurvature_smul_right,
      connCurvature_skew conn A B, neg_one_smul, neg_neg]
  rw [hsimp]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h.φ_zero, h.φ_one, h.φ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, connCurvature_zero_right, LinearMap.zero_apply, map_zero, sub_self,
      mul_zero, connCurvature_self, hneg, starRicciTau_def]
  rw [connCurvature_skew conn (e 2) (e 1)]; simp only [LinearMap.neg_apply, map_neg]; ring

/-- First basis evaluation of `starRicciOp`: `Q* (e 0) = K • e 0`. -/
theorem starRicciOp_basis_zero [FiniteDimensional ℝ L] (h : IsLorentzianAdaptedBasis g S e)
    (hnd : g.Nondegenerate) (conn : L →ₗ[ℝ] L →ₗ[ℝ] L) :
    starRicciOp g hnd S conn (e 0) = starRicciTau g conn e 0 1 • e 0 := by
  rw [h.eq_sum_g_basis (starRicciOp g hnd S conn (e 0))]
  simp [apply_starRicciOp_apply, h.starRicci_basis_eq]

/-- Second basis evaluation of `starRicciOp`: `Q* (e 1) = K • e 1`. -/
theorem starRicciOp_basis_one [FiniteDimensional ℝ L] (h : IsLorentzianAdaptedBasis g S e)
    (hnd : g.Nondegenerate) (conn : L →ₗ[ℝ] L →ₗ[ℝ] L) :
    starRicciOp g hnd S conn (e 1) = starRicciTau g conn e 0 1 • e 1 := by
  rw [h.eq_sum_g_basis (starRicciOp g hnd S conn (e 1))]
  simp [apply_starRicciOp_apply, h.starRicci_basis_eq]

/-- Third basis evaluation of `starRicciOp`: `Q* (e 2) = U • e 0 + W • e 1`. -/
theorem starRicciOp_basis_two [FiniteDimensional ℝ L] (h : IsLorentzianAdaptedBasis g S e)
    (hnd : g.Nondegenerate) (conn : L →ₗ[ℝ] L →ₗ[ℝ] L) :
    starRicciOp g hnd S conn (e 2) =
      (-starRicciTau g conn e 1 2) • e 0 + starRicciTau g conn e 0 2 • e 1 := by
  rw [h.eq_sum_g_basis (starRicciOp g hnd S conn (e 2))]
  simp [apply_starRicciOp_apply, h.starRicci_basis_eq]

/-- Symmetry of the 3D star-Ricci bilinear form is equivalent to vanishing of its vertical
components `U = -starRicciTau g conn e 1 2` and `W = starRicciTau g conn e 0 2`. -/
theorem starRicci_isSymm_iff (h : IsLorentzianAdaptedBasis g S e) (conn : L →ₗ[ℝ] L →ₗ[ℝ] L) :
    (starRicci S conn).IsSymm ↔ -starRicciTau g conn e 1 2 = 0 ∧ starRicciTau g conn e 0 2 = 0 := by
  rw [LinearMap.BilinForm.isSymm_def]
  refine ⟨fun hsym ↦ ⟨by simpa [h.starRicci_basis_eq] using hsym (e 2) (e 0),
      by simpa [h.starRicci_basis_eq] using hsym (e 2) (e 1)⟩, ?_⟩
  rintro ⟨hU, hW⟩ X Y
  have hbasis (i j : Fin 3) : starRicci S conn (e i) (e j) = starRicci S conn (e j) (e i) := by
    fin_cases i <;> fin_cases j <;> simp [h.starRicci_basis_eq, hU, hW]
  conv_lhs => rw [← e.sum_repr X, ← e.sum_repr Y]
  conv_rhs => rw [← e.sum_repr X, ← e.sum_repr Y]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hbasis i j]; ring

/-- For the almost contact Bott connection of a Lorentzian adapted basis, `∇^B_{e 2} V` always
lies in the horizontal distribution `ker S.η`. -/
theorem η_almostContactBottConn_e2 [FiniteDimensional ℝ L] (h : IsLorentzianAdaptedBasis g S e)
    (hnd : g.Nondegenerate) (V : L) :
    S.η (almostContactBottConn g hnd S (e 2) V) = 0 := by
  rw [← h.ξ_eq, η_almostContactBottConn_ξ, h.ξ_eq,
    h.η_apply (pseudoLeviCivita g hnd (e 2) (e 2)),
    apply_pseudoLeviCivita_self_self h.isSymm hnd (e 2), neg_zero, mul_zero]

/-- **Universal steadiness of Bott affine star-Ricci solitons**: every symmetric affine star-Ricci
soliton for the almost contact Bott connection in a 3D Lorentzian adapted basis is steady
(`lam = 0`). -/
theorem eq_zero_of_isSymmAffineStarRicciSoliton_bott [FiniteDimensional ℝ L]
    (h : IsLorentzianAdaptedBasis g S e) (hnd : g.Nondegenerate) (V : L) (lam : ℝ)
    (hsol : IsSymmAffineStarRicciSoliton g S (almostContactBottConn g hnd S) V lam) :
    lam = 0 := by
  have h22 := hsol (e 2) (e 2)
  have hconn : connLieDeriv g (almostContactBottConn g hnd S) V (e 2) (e 2) = 0 := by
    rw [connLieDeriv_apply, h.isSymm.eq (e 2)]
    have hη := h.η_almostContactBottConn_e2 hnd V; rw [h.η_apply] at hη; linarith
  have hric : symmBilin (starRicci S (almostContactBottConn g hnd S)) (e 2) (e 2) = 0 := by
    simp [symmBilin_apply, h.starRicci_basis_eq]
  have hg22 : g (e 2) (e 2) = -1 := by simp [h.g_basis]
  rw [hconn, hric, hg22] at h22; linarith

/-- **3D contact-form formula**: `(η ∧ dη)(e 0, e 1, e 2) = -C_{01}^2`. -/
theorem etaWedgeDEta_basis (h : IsLorentzianAdaptedBasis g S e) :
    etaWedgeDEta S.η (e 0) (e 1) (e 2) = -(e.repr ⁅e 0, e 1⁆ 2) := by
  simp only [etaWedgeDEta_def, chevalleyExtDeriv_apply, h.η_eq_repr_two]; simp

/-- **3D Reeb-vector criterion**: `S.ξ` is a Reeb vector for `S.η` if and only if `⁅e 0, e 2⁆`
and `⁅e 1, e 2⁆` have vanishing `e 2`-component. -/
theorem isReebVector_iff (h : IsLorentzianAdaptedBasis g S e) :
    IsReebVector S.η S.ξ ↔ e.repr ⁅e 0, e 2⁆ 2 = 0 ∧ e.repr ⁅e 1, e 2⁆ 2 = 0 := by
  rw [LieAlgebra.isReebVector_iff]
  refine ⟨fun ⟨_, hX⟩ ↦ ⟨?_, ?_⟩, fun ⟨h0, h1⟩ ↦ ⟨S.η_ξ, fun X ↦ ?_⟩⟩
  · have := hX (e 0)
    rw [chevalleyExtDeriv_apply, h.ξ_eq, ← lie_skew (e 2) (e 0), map_neg, neg_neg,
      h.η_eq_repr_two] at this; exact this
  · have := hX (e 1)
    rw [chevalleyExtDeriv_apply, h.ξ_eq, ← lie_skew (e 2) (e 1), map_neg, neg_neg,
      h.η_eq_repr_two] at this; exact this
  · rw [chevalleyExtDeriv_apply, h.ξ_eq, ← e.sum_repr X, Fin.sum_univ_three]
    simp only [lie_add, lie_smul, lie_self, map_add, map_smul, smul_zero, add_zero, smul_eq_mul]
    rw [← lie_skew (e 2) (e 0), ← lie_skew (e 2) (e 1), map_neg, map_neg,
      h.η_eq_repr_two, h.η_eq_repr_two, h0, h1]; ring

end IsLorentzianAdaptedBasis

end LorentzianAdaptedBasis3D

/-! ### 5. Nontrivial Positive and Negative Witnesses on `Milnor3` -/

section Witnesses

private theorem milnor3_toEuclidean_zero {l₁ l₂ l₃ : ℝ} (i : Fin 3) :
    (0 : Milnor3 l₁ l₂ l₃).toEuclidean i = 0 := rfl

private theorem milnor3_toEuclidean_add {l₁ l₂ l₃ : ℝ} (u v : Milnor3 l₁ l₂ l₃) (i : Fin 3) :
    (u + v).toEuclidean i = u.toEuclidean i + v.toEuclidean i := rfl

private theorem milnor3_toEuclidean_neg {l₁ l₂ l₃ : ℝ} (u : Milnor3 l₁ l₂ l₃) (i : Fin 3) :
    (-u).toEuclidean i = -(u.toEuclidean i) := rfl

private theorem milnor3_toEuclidean_sub {l₁ l₂ l₃ : ℝ} (u v : Milnor3 l₁ l₂ l₃) (i : Fin 3) :
    (u - v).toEuclidean i = u.toEuclidean i - v.toEuclidean i := rfl

private theorem milnor3_toEuclidean_ofEuclidean {l₁ l₂ l₃ : ℝ}
    (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    (Milnor3.ofEuclidean (l₁ := l₁) (l₂ := l₂) (l₃ := l₃) x).toEuclidean i = x i := rfl

/-- The canonical Lorentzian bilinear form of signature `(+, +, -)` on `Milnor3 l₁ l₂ l₃`:
`g(u, v) = u₀ v₀ + u₁ v₁ - u₂ v₂`. -/
def milnor3LorentzBilin (l₁ l₂ l₃ : ℝ) : LinearMap.BilinForm ℝ (Milnor3 l₁ l₂ l₃) :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ u.toEuclidean 0 * v.toEuclidean 0 + u.toEuclidean 1 * v.toEuclidean 1 -
      u.toEuclidean 2 * v.toEuclidean 2)
    (fun _ _ _ ↦ by simp only [milnor3_toEuclidean_add]; ring)
    (fun _ _ _ ↦ by simp only [Milnor3.toEuclidean_smul, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [milnor3_toEuclidean_add]; ring)
    (fun _ _ _ ↦ by simp only [Milnor3.toEuclidean_smul, smul_eq_mul]; ring)

theorem milnor3LorentzBilin_def (l₁ l₂ l₃ : ℝ) (u v : Milnor3 l₁ l₂ l₃) :
    milnor3LorentzBilin l₁ l₂ l₃ u v =
      u.toEuclidean 0 * v.toEuclidean 0 + u.toEuclidean 1 * v.toEuclidean 1 -
        u.toEuclidean 2 * v.toEuclidean 2 := rfl

@[simp, grind =] theorem milnor3LorentzBilin_apply (l₁ l₂ l₃ : ℝ) (u v : Milnor3 l₁ l₂ l₃) :
    milnor3LorentzBilin l₁ l₂ l₃ u v =
      u.toEuclidean 0 * v.toEuclidean 0 + u.toEuclidean 1 * v.toEuclidean 1 -
        u.toEuclidean 2 * v.toEuclidean 2 := rfl

/-- The canonical pointwise almost contact structure `(φ, ξ, η)` on `Milnor3 l₁ l₂ l₃` adapted to
its standard basis: `φ(u₀, u₁, u₂) = (-u₁, u₀, 0)`, `ξ = e₂`, `η(u) = u₂`. -/
def milnor3AlmostContact (l₁ l₂ l₃ : ℝ) :
    TauCeti.AlmostContactStructure (Milnor3 l₁ l₂ l₃) where
  φ :=
    { toFun := fun u ↦
        Milnor3.ofEuclidean (WithLp.toLp 2 ![-u.toEuclidean 1, u.toEuclidean 0, 0])
      map_add' := fun u v ↦ Milnor3.ext fun i ↦ by
        simp only [milnor3_toEuclidean_add, milnor3_toEuclidean_ofEuclidean]
        fin_cases i <;> simp [add_comm]
      map_smul' := fun c u ↦ Milnor3.ext fun i ↦ by
        simp only [Milnor3.toEuclidean_smul, milnor3_toEuclidean_ofEuclidean, RingHom.id_apply]
        fin_cases i <;> simp }
  ξ := Milnor3.orthonormalBasis l₁ l₂ l₃ 2
  η := { toFun := fun u ↦ u.toEuclidean 2, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  η_ξ := by
    change (Milnor3.orthonormalBasis l₁ l₂ l₃ 2).toEuclidean 2 = 1
    simp [Milnor3.toEuclidean_orthonormalBasis]
  φ_apply_φ u := Milnor3.ext fun i ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, milnor3_toEuclidean_add, milnor3_toEuclidean_neg,
      Milnor3.toEuclidean_smul, milnor3_toEuclidean_ofEuclidean,
      Milnor3.toEuclidean_orthonormalBasis]
    fin_cases i
    · simp
    · simp
    · change (0 : ℝ) = -u.toEuclidean 2 + u.toEuclidean 2 * 1; ring

@[simp, grind =] theorem milnor3AlmostContact_ξ (l₁ l₂ l₃ : ℝ) :
    (milnor3AlmostContact l₁ l₂ l₃).ξ = Milnor3.orthonormalBasis l₁ l₂ l₃ 2 := rfl

@[simp, grind =] theorem milnor3AlmostContact_η_apply (l₁ l₂ l₃ : ℝ) (u : Milnor3 l₁ l₂ l₃) :
    (milnor3AlmostContact l₁ l₂ l₃).η u = u.toEuclidean 2 := rfl

@[simp, grind =] theorem milnor3AlmostContact_φ_apply (l₁ l₂ l₃ : ℝ) (u : Milnor3 l₁ l₂ l₃) :
    (milnor3AlmostContact l₁ l₂ l₃).φ u =
      Milnor3.ofEuclidean (WithLp.toLp 2 ![-u.toEuclidean 1, u.toEuclidean 0, 0]) := rfl

/-- Positive witness for `IsLorentzianAdaptedBasis` on every nontrivial 3D `Milnor3 l₁ l₂ l₃`. -/
theorem isLorentzianAdaptedBasis_milnor3 (l₁ l₂ l₃ : ℝ) :
    IsLorentzianAdaptedBasis (milnor3LorentzBilin l₁ l₂ l₃) (milnor3AlmostContact l₁ l₂ l₃)
      (Milnor3.orthonormalBasis l₁ l₂ l₃).toBasis := by
  refine ⟨fun i j ↦ ?_, ?_, ?_, ?_, rfl, fun X ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [Milnor3.toEuclidean_orthonormalBasis]
  · refine Milnor3.ext fun i ↦ ?_
    simp only [OrthonormalBasis.coe_toBasis, milnor3AlmostContact_φ_apply,
      milnor3_toEuclidean_ofEuclidean, Milnor3.toEuclidean_orthonormalBasis]
    fin_cases i <;> simp
  · refine Milnor3.ext fun i ↦ ?_
    simp only [OrthonormalBasis.coe_toBasis, milnor3AlmostContact_φ_apply,
      milnor3_toEuclidean_ofEuclidean, milnor3_toEuclidean_neg,
      Milnor3.toEuclidean_orthonormalBasis]
    fin_cases i <;> simp
  · refine Milnor3.ext fun i ↦ ?_
    simp only [OrthonormalBasis.coe_toBasis, milnor3AlmostContact_φ_apply,
      milnor3_toEuclidean_ofEuclidean, milnor3_toEuclidean_zero,
      Milnor3.toEuclidean_orthonormalBasis]
    fin_cases i <;> simp
  · simp [Milnor3.toEuclidean_orthonormalBasis]

/-- Negative witness for `IsLorentzianAdaptedBasis`: negating the metric violates `(+, +, -)`. -/
theorem not_isLorentzianAdaptedBasis_neg_milnor3 :
    ¬ IsLorentzianAdaptedBasis (-(milnor3LorentzBilin 0 0 0)) (milnor3AlmostContact 0 0 0)
      (Milnor3.orthonormalBasis 0 0 0).toBasis := by
  intro h; have h00 := h.g_basis 0 0
  simp [Milnor3.toEuclidean_orthonormalBasis] at h00; norm_num at h00

private theorem abelian_lie_eq_zero (u v : Milnor3 0 0 0) : (⁅u, v⁆ : Milnor3 0 0 0) = 0 :=
  Milnor3.ext fun i ↦ by fin_cases i <;> simp [milnor3_toEuclidean_zero]

private theorem abelian_bottConn_eq_zero :
    almostContactBottConn (milnor3LorentzBilin 0 0 0)
      (isLorentzianAdaptedBasis_milnor3 0 0 0).nondegenerate (milnor3AlmostContact 0 0 0) = 0 := by
  have hlc : pseudoLeviCivita (milnor3LorentzBilin 0 0 0)
      (isLorentzianAdaptedBasis_milnor3 0 0 0).nondegenerate = 0 :=
    LinearMap.ext fun X ↦ LinearMap.ext fun Y ↦
      ((eq_pseudoLeviCivita_iff _ _ X Y 0).2 fun Z ↦ by simp [abelian_lie_eq_zero]).symm
  exact LinearMap.ext fun X ↦ LinearMap.ext fun Y ↦ by
    simp [almostContactBottConn_def, hlc, abelian_lie_eq_zero]

/-- Positive witness for `IsSymmAffineStarRicciSoliton`: abelian `Milnor3 0 0 0` with its Bott
connection is a steady symmetric affine star-Ricci soliton at `V = 0`, `lam = 0`. -/
theorem isSymmAffineStarRicciSoliton_abelian_zero :
    IsSymmAffineStarRicciSoliton (milnor3LorentzBilin 0 0 0) (milnor3AlmostContact 0 0 0)
      (almostContactBottConn (milnor3LorentzBilin 0 0 0)
        (isLorentzianAdaptedBasis_milnor3 0 0 0).nondegenerate (milnor3AlmostContact 0 0 0))
      0 0 := fun X Y ↦ by
  simp [abelian_bottConn_eq_zero, connCurvature_def, milnor3_toEuclidean_zero]

/-- Negative witness for `IsSymmAffineStarRicciSoliton`: by universal steadiness, `Milnor3 0 0 0`
admits no Bott symmetric affine star-Ricci soliton with `lam = 1`. -/
theorem not_isSymmAffineStarRicciSoliton_abelian_one :
    ¬ IsSymmAffineStarRicciSoliton (milnor3LorentzBilin 0 0 0) (milnor3AlmostContact 0 0 0)
      (almostContactBottConn (milnor3LorentzBilin 0 0 0)
        (isLorentzianAdaptedBasis_milnor3 0 0 0).nondegenerate (milnor3AlmostContact 0 0 0))
      0 1 := fun hsol ↦ by
  have := (isLorentzianAdaptedBasis_milnor3 0 0 0).eq_zero_of_isSymmAffineStarRicciSoliton_bott
    (isLorentzianAdaptedBasis_milnor3 0 0 0).nondegenerate 0 1 hsol
  norm_num at this

/-- Contact witness on Heisenberg `Milnor3 0 0 1`: `(η ∧ dη)(e 0, e 1, e 2) = -1 ≠ 0`. -/
theorem etaWedgeDEta_heisenberg :
    etaWedgeDEta (milnor3AlmostContact 0 0 1).η
      (Milnor3.orthonormalBasis 0 0 1 0) (Milnor3.orthonormalBasis 0 0 1 1)
      (Milnor3.orthonormalBasis 0 0 1 2) = -1 := by
  have h := (isLorentzianAdaptedBasis_milnor3 0 0 1).etaWedgeDEta_basis
  have h01 : ⁅Milnor3.orthonormalBasis 0 0 1 0, Milnor3.orthonormalBasis 0 0 1 1⁆ =
      Milnor3.orthonormalBasis 0 0 1 2 := by
    simpa using (Milnor3.isMilnorBasis 0 0 1).lie_zero_one
  simp only [OrthonormalBasis.coe_toBasis] at h; rw [h, h01]; simp

/-- Positive witness for `IsReebVector`: `ξ = e 2` is a Reeb vector on `Milnor3 0 0 1`. -/
theorem isReebVector_heisenberg :
    IsReebVector (milnor3AlmostContact 0 0 1).η (milnor3AlmostContact 0 0 1).ξ := by
  rw [(isLorentzianAdaptedBasis_milnor3 0 0 1).isReebVector_iff]
  have h02 : ⁅Milnor3.orthonormalBasis 0 0 1 0, Milnor3.orthonormalBasis 0 0 1 2⁆ = 0 := by
    simpa using (Milnor3.isMilnorBasis 0 0 1).lie_zero_two
  have h12 : ⁅Milnor3.orthonormalBasis 0 0 1 1, Milnor3.orthonormalBasis 0 0 1 2⁆ = 0 := by
    simpa using (Milnor3.isMilnorBasis 0 0 1).lie_one_two
  simp only [OrthonormalBasis.coe_toBasis, h02, h12, map_zero, zero_apply, and_self]

/-- Negative witness for `IsReebVector`: `e 0 + e 2` fails `dη(e 0 + e 2, e 1) = 0`. -/
theorem not_isReebVector_heisenberg_perturbed :
    ¬ IsReebVector (milnor3AlmostContact 0 0 1).η
      (Milnor3.orthonormalBasis 0 0 1 0 + Milnor3.orthonormalBasis 0 0 1 2) := by
  rintro ⟨_, h⟩
  have h1 := h (Milnor3.orthonormalBasis 0 0 1 1)
  simp [Milnor3.toEuclidean_orthonormalBasis] at h1

/-- Positive witness for `IsLorentzianContactMetric`: `Milnor3 0 0 1` satisfies `k = 1`. -/
theorem isLorentzianContactMetric_heisenberg_one :
    IsLorentzianContactMetric (milnor3LorentzBilin 0 0 1) (milnor3AlmostContact 0 0 1) 1 := by
  intro X Y
  simp only [chevalleyExtDeriv_apply, milnor3AlmostContact_η_apply, Milnor3.toEuclidean_lie_two,
    milnor3LorentzBilin_apply, milnor3AlmostContact_φ_apply, milnor3_toEuclidean_ofEuclidean]
  change -(1 * (X.toEuclidean 0 * Y.toEuclidean 1 - X.toEuclidean 1 * Y.toEuclidean 0)) =
    1 * (X.toEuclidean 0 * (-Y.toEuclidean 1) + X.toEuclidean 1 * Y.toEuclidean 0 -
      X.toEuclidean 2 * 0)
  ring

/-- Negative witness for `IsLorentzianContactMetric`: `Milnor3 0 0 1` fails `k = 0`. -/
theorem not_isLorentzianContactMetric_heisenberg_zero :
    ¬ IsLorentzianContactMetric (milnor3LorentzBilin 0 0 1) (milnor3AlmostContact 0 0 1) 0 := by
  intro h
  have h01 := h (Milnor3.orthonormalBasis 0 0 1 0) (Milnor3.orthonormalBasis 0 0 1 1)
  simp [Milnor3.toEuclidean_orthonormalBasis] at h01

private theorem heisenberg_lc_eq (a b : Fin 3) :
    pseudoLeviCivita (milnor3LorentzBilin 0 0 1)
        (isLorentzianAdaptedBasis_milnor3 0 0 1).nondegenerate
        (Milnor3.orthonormalBasis 0 0 1 a) (Milnor3.orthonormalBasis 0 0 1 b) =
      ![![0, (1 / 2 : ℝ) • Milnor3.orthonormalBasis 0 0 1 2,
            (1 / 2 : ℝ) • Milnor3.orthonormalBasis 0 0 1 1],
        ![(-(1 / 2 : ℝ)) • Milnor3.orthonormalBasis 0 0 1 2, 0,
            (-(1 / 2 : ℝ)) • Milnor3.orthonormalBasis 0 0 1 0],
        ![(1 / 2 : ℝ) • Milnor3.orthonormalBasis 0 0 1 1,
            (-(1 / 2 : ℝ)) • Milnor3.orthonormalBasis 0 0 1 0, 0]] a b := by
  have hlc (X Y : Milnor3 0 0 1) :
      pseudoLeviCivita (milnor3LorentzBilin 0 0 1)
          (isLorentzianAdaptedBasis_milnor3 0 0 1).nondegenerate X Y =
        Milnor3.ofEuclidean (WithLp.toLp 2
          ![-(1 / 2 : ℝ) * (X.toEuclidean 1 * Y.toEuclidean 2 + X.toEuclidean 2 * Y.toEuclidean 1),
            (1 / 2 : ℝ) * (X.toEuclidean 0 * Y.toEuclidean 2 + X.toEuclidean 2 * Y.toEuclidean 0),
            (1 / 2 : ℝ) *
              (X.toEuclidean 0 * Y.toEuclidean 1 - X.toEuclidean 1 * Y.toEuclidean 0)]) := by
    refine ((eq_pseudoLeviCivita_iff _ _ X Y _).2 fun Z ↦ ?_).symm
    simp only [milnor3LorentzBilin_apply, milnor3_toEuclidean_ofEuclidean,
      Milnor3.toEuclidean_lie_zero, Milnor3.toEuclidean_lie_one, Milnor3.toEuclidean_lie_two]
    change 2 * ((-(1 / 2 : ℝ) * _ * _) + ((1 / 2 : ℝ) * _ * _) - ((1 / 2 : ℝ) * _ * _)) = _; ring
  fin_cases a <;> fin_cases b <;>
    · refine Milnor3.ext fun i ↦ ?_
      rw [hlc, milnor3_toEuclidean_ofEuclidean]
      fin_cases i <;> simp [milnor3_toEuclidean_zero, milnor3_toEuclidean_neg,
        Milnor3.toEuclidean_smul, Milnor3.toEuclidean_orthonormalBasis]

private theorem heisenberg_bottConn_eq_zero :
    almostContactBottConn (milnor3LorentzBilin 0 0 1)
      (isLorentzianAdaptedBasis_milnor3 0 0 1).nondegenerate (milnor3AlmostContact 0 0 1) = 0 := by
  let b := (Milnor3.orthonormalBasis 0 0 1).toBasis
  have hη0 : (milnor3AlmostContact 0 0 1).η (b 0) = 0 := by
    simp [b, Milnor3.toEuclidean_orthonormalBasis]
  have hη1 : (milnor3AlmostContact 0 0 1).η (b 1) = 0 := by
    simp [b, Milnor3.toEuclidean_orthonormalBasis]
  have hξ : (milnor3AlmostContact 0 0 1).ξ = b 2 := rfl
  have hbasis (i j : Fin 3) :
      almostContactBottConn (milnor3LorentzBilin 0 0 1)
        (isLorentzianAdaptedBasis_milnor3 0 0 1).nondegenerate
        (milnor3AlmostContact 0 0 1) (b i) (b j) = 0 := by
    have h02 : ⁅b 0, b 2⁆ = 0 := by simpa [b] using (Milnor3.isMilnorBasis 0 0 1).lie_zero_two
    have h12 : ⁅b 1, b 2⁆ = 0 := by simpa [b] using (Milnor3.isMilnorBasis 0 0 1).lie_one_two
    have h20 : ⁅b 2, b 0⁆ = 0 := by simpa [b] using (Milnor3.isMilnorBasis 0 0 1).lie_two_zero
    have h21 : ⁅b 2, b 1⁆ = 0 := by simpa [b] using (Milnor3.isMilnorBasis 0 0 1).lie_two_one
    fin_cases i <;> fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · rw [almostContactBottConn_horiz_horiz _ _ _ hη0 hη0]
      simp [b, heisenberg_lc_eq 0 0, milnor3_toEuclidean_zero]
    · rw [almostContactBottConn_horiz_horiz _ _ _ hη0 hη1]
      simp [b, heisenberg_lc_eq 0 1, Milnor3.toEuclidean_orthonormalBasis]
    · rw [← hξ, almostContactBottConn_horiz_ξ _ _ _ hη0, hξ, h02]; simp [milnor3_toEuclidean_zero]
    · rw [almostContactBottConn_horiz_horiz _ _ _ hη1 hη0]
      simp [b, heisenberg_lc_eq 1 0, milnor3_toEuclidean_neg, Milnor3.toEuclidean_orthonormalBasis]
    · rw [almostContactBottConn_horiz_horiz _ _ _ hη1 hη1]
      simp [b, heisenberg_lc_eq 1 1, milnor3_toEuclidean_zero]
    · rw [← hξ, almostContactBottConn_horiz_ξ _ _ _ hη1, hξ, h12]; simp [milnor3_toEuclidean_zero]
    · rw [← hξ, almostContactBottConn_ξ_horiz _ _ _ hη0, hξ, h20]; simp [milnor3_toEuclidean_zero]
    · rw [← hξ, almostContactBottConn_ξ_horiz _ _ _ hη1, hξ, h21]; simp [milnor3_toEuclidean_zero]
    · rw [← hξ, almostContactBottConn_ξ_ξ]; simp [heisenberg_lc_eq 2 2, milnor3_toEuclidean_zero]
  refine LinearMap.ext fun X ↦ LinearMap.ext fun Y ↦ ?_
  rw [← b.sum_repr X, ← b.sum_repr Y]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hbasis, smul_zero,
    Finset.sum_const_zero, LinearMap.zero_apply]

/-- Positive witness for `IsSelfAdjointAlgStarRicciSoliton` (and `IsAlgStarRicciSoliton`): on
Heisenberg `Milnor3 0 0 1`, the Bott connection vanishes and is a soliton at `c = 0`. -/
theorem isSelfAdjointAlgStarRicciSoliton_heisenberg_bott_zero :
    IsSelfAdjointAlgStarRicciSoliton (milnor3LorentzBilin 0 0 1)
      (isLorentzianAdaptedBasis_milnor3 0 0 1).nondegenerate (milnor3AlmostContact 0 0 1)
      (almostContactBottConn (milnor3LorentzBilin 0 0 1)
        (isLorentzianAdaptedBasis_milnor3 0 0 1).nondegenerate (milnor3AlmostContact 0 0 1)) 0 := by
  have hric : starRicci (milnor3AlmostContact 0 0 1)
      (almostContactBottConn (milnor3LorentzBilin 0 0 1)
        (isLorentzianAdaptedBasis_milnor3 0 0 1).nondegenerate (milnor3AlmostContact 0 0 1)) = 0 :=
    LinearMap.ext fun X ↦ LinearMap.ext fun Y ↦ by
      simp [heisenberg_bottConn_eq_zero, connCurvature_def]
  refine ⟨⟨fun _ _ ↦ by simp [hric]⟩, 0, ?_⟩; simp [starRicciOp_def, hric]

/-- Negative witness for `IsAlgStarRicciSoliton` (and `IsSelfAdjointAlgStarRicciSoliton`): on
Heisenberg `Milnor3 0 0 1`, the Bott connection is not a soliton at `c = 1`. -/
theorem not_isAlgStarRicciSoliton_heisenberg_bott_one :
    ¬ IsAlgStarRicciSoliton (milnor3LorentzBilin 0 0 1)
      (isLorentzianAdaptedBasis_milnor3 0 0 1).nondegenerate (milnor3AlmostContact 0 0 1)
      (almostContactBottConn (milnor3LorentzBilin 0 0 1)
        (isLorentzianAdaptedBasis_milnor3 0 0 1).nondegenerate (milnor3AlmostContact 0 0 1)) 1 := by
  rw [isAlgStarRicciSoliton_iff_derivation]; intro h
  have hric : starRicci (milnor3AlmostContact 0 0 1)
      (almostContactBottConn (milnor3LorentzBilin 0 0 1)
        (isLorentzianAdaptedBasis_milnor3 0 0 1).nondegenerate (milnor3AlmostContact 0 0 1)) = 0 :=
    LinearMap.ext fun X ↦ LinearMap.ext fun Y ↦ by
      simp [heisenberg_bottConn_eq_zero, connCurvature_def]
  have h01 := h (Milnor3.orthonormalBasis 0 0 1 0) (Milnor3.orthonormalBasis 0 0 1 1)
  simp only [starRicciOp_def, hric, LinearMap.BilinForm.metricOp_zero, zero_sub, one_smul,
    LinearMap.neg_apply, LinearMap.id_apply, neg_lie, lie_neg] at h01
  have h2 := congrArg (fun u : Milnor3 0 0 1 ↦ u.toEuclidean 2) h01
  simp [milnor3_toEuclidean_add, Milnor3.toEuclidean_orthonormalBasis] at h2

/-- Nontrivial nonvanishing witness for `starRicci`: on Heisenberg `Milnor3 0 0 1` with its
Lorentzian Levi-Civita connection, `starRicci S ∇^L (e 0) (e 0) = 3 / 4 ≠ 0`. -/
theorem starRicci_heisenberg_leviCivita_zero_zero :
    starRicci (milnor3AlmostContact 0 0 1)
      (pseudoLeviCivita (milnor3LorentzBilin 0 0 1)
        (isLorentzianAdaptedBasis_milnor3 0 0 1).nondegenerate)
      (Milnor3.orthonormalBasis 0 0 1 0) (Milnor3.orthonormalBasis 0 0 1 0) = 3 / 4 := by
  have hlie : ⁅Milnor3.orthonormalBasis 0 0 1 0, Milnor3.orthonormalBasis 0 0 1 1⁆ =
      Milnor3.orthonormalBasis 0 0 1 2 := by
    simpa using (Milnor3.isMilnorBasis 0 0 1).lie_zero_one
  have h := (isLorentzianAdaptedBasis_milnor3 0 0 1).starRicci_basis_eq
    (pseudoLeviCivita (milnor3LorentzBilin 0 0 1)
      (isLorentzianAdaptedBasis_milnor3 0 0 1).nondegenerate) 0 0
  simp only [OrthonormalBasis.coe_toBasis, Matrix.cons_val_zero, starRicciTau_def,
    connCurvature_apply] at h
  rw [h, heisenberg_lc_eq 0 0, heisenberg_lc_eq 1 1, heisenberg_lc_eq 0 1, heisenberg_lc_eq 1 0,
    hlie]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, map_zero, map_smul, heisenberg_lc_eq 0 2, heisenberg_lc_eq 1 2,
    heisenberg_lc_eq 2 0, heisenberg_lc_eq 2 1, milnor3LorentzBilin_apply, milnor3_toEuclidean_sub,
    milnor3_toEuclidean_zero, Milnor3.toEuclidean_smul, Milnor3.toEuclidean_orthonormalBasis]
  norm_num

end Witnesses

end LieAlgebra
