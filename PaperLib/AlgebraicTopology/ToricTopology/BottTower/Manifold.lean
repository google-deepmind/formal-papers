module

public import PaperLib.AlgebraicTopology.ToricTopology.BottTower.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import TauCeti.Geometry.Manifold.Diffeomorph.RestrictScalars
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Basic
public import TauCeti.Geometry.Manifold.IsManifold.Pi

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Topology.Algebra.Group.Pointwise
import TauCeti.Analysis.Calculus.ContDiffZPow
import TauCeti.Geometry.Manifold.ContMDiff.Pi

/-!
# Generalized Bott Manifolds, Complex Atlas, and Equivariant Diffeomorphisms

This module constructs the smooth complex manifold `GeneralizedBottManifold B` associated to a
generalized Bott tower `B : GeneralizedBottTower h` as the compact torus quotient
$(\prod_{i=0}^{h-1} S^{2 n_i + 1}) / (S^1)^h$, equips it with its standard holomorphic atlas of
$(\mathbb{C}^\times)^h$-invariant affine charts, defines the canonical torus actions on
`TauCeti.ComplexProjectiveSpace n` and `GeneralizedBottManifold B`, and establishes weakly
equivariant biholomorphisms (and real $C^\infty$ diffeomorphisms) for trivial towers and
admissible stage permutations.

## Main declarations

- `PaperLib.AlgebraicTopology.BottSphereSpace`, `PaperLib.AlgebraicTopology.BottGaugeTorus`,
  `PaperLib.AlgebraicTopology.BottModelSpace`,
  `PaperLib.AlgebraicTopology.GeneralizedBottManifold`,
  `PaperLib.AlgebraicTopology.GeneralizedBottManifold.mk`: sphere-quotient model, compact Hausdorff
  topology, and quotient projection.
- `PaperLib.AlgebraicTopology.GeneralizedBottManifold.bottAffineOpen`,
  `PaperLib.AlgebraicTopology.GeneralizedBottManifold.bottAffineChart`,
  `PaperLib.AlgebraicTopology.GeneralizedBottManifold.instChartedSpace`,
  `PaperLib.AlgebraicTopology.GeneralizedBottManifold.instIsManifold`: holomorphic affine charts
  and complex manifold structure at every regularity order $r : \mathbb{N}\infty\omega$.
- `PaperLib.AlgebraicTopology.ProjectiveTorus`, `PaperLib.AlgebraicTopology.BottTorus`,
  `PaperLib.AlgebraicTopology.WeakEquivariantHomeomorph`,
  `PaperLib.AlgebraicTopology.WeakEquivariantDiffeomorph`: canonical torus actions and weakly
  equivariant homeomorphisms / diffeomorphisms.
- `PaperLib.AlgebraicTopology.trivialBottWeakEquivariantDiffeomorph`,
  `PaperLib.AlgebraicTopology.permuteWeakEquivariantDiffeomorph`: canonical weakly equivariant
  biholomorphisms for trivial towers and admissible stage permutations.
-/

public section

open Metric Set Topology
open scoped ContDiff Manifold

namespace PaperLib.AlgebraicTopology

/-! ### Sphere-quotient model of `GeneralizedBottManifold` -/

/-- Effective twisting exponent on all $n_i + 1$ homogeneous coordinates of stage $i$. -/
def GeneralizedBottTower.effExponent {h : ℕ} (B : GeneralizedBottTower h) (i : Fin h)
    (j : Fin (B.fiberDim i + 1)) (k : Fin h) : ℤ := Fin.cases 0 (fun r ↦ B.exponent i r k) j

@[simp, grind =] lemma GeneralizedBottTower.effExponent_zero {h : ℕ} (B : GeneralizedBottTower h)
    (i k : Fin h) : B.effExponent i 0 k = 0 := by rfl

@[simp, grind =] lemma GeneralizedBottTower.effExponent_succ {h : ℕ} (B : GeneralizedBottTower h)
    (i : Fin h) (r : Fin (B.fiberDim i)) (k : Fin h) :
    B.effExponent i r.succ k = B.exponent i r k := by rfl

lemma GeneralizedBottTower.effExponent_eq_zero_of_ge {h : ℕ} (B : GeneralizedBottTower h)
    (i : Fin h) (j : Fin (B.fiberDim i + 1)) (k : Fin h) (hik : i ≤ k) :
    B.effExponent i j k = 0 := Fin.cases rfl (fun r ↦ B.exponent_eq_zero_of_ge i r k hik) j

/-- Unit-sphere product $\prod_{i=0}^{h-1} S^{2 n_i + 1}$ covering `GeneralizedBottManifold B`. -/
abbrev BottSphereSpace {h : ℕ} (B : GeneralizedBottTower h) : Type :=
  ∀ i : Fin h, sphere (0 : EuclideanSpace ℂ (Fin (B.fiberDim i + 1))) 1

/-- Complex model space $\prod_{i=0}^{h-1} \mathbb{C}^{n_i}$ of a generalized Bott manifold. -/
abbrev BottModelSpace {h : ℕ} (B : GeneralizedBottTower h) : Type :=
  ∀ i : Fin h, Fin (B.fiberDim i) → ℂ

/-- Compact $h$-torus $(S^1)^h$ acting as the gauge group on `BottSphereSpace B`. -/
abbrev BottGaugeTorus (h : ℕ) : Type := Fin h → Circle

/-- Circle multiplier acting on homogeneous coordinate `(i, j)` of `BottSphereSpace B`. -/
noncomputable def GeneralizedBottTower.gaugeFactor {h : ℕ} (B : GeneralizedBottTower h)
    (c : BottGaugeTorus h) (i : Fin h) (j : Fin (B.fiberDim i + 1)) : Circle :=
  c i * ∏ k : Fin h, c k ^ B.effExponent i j k

lemma GeneralizedBottTower.gaugeFactor_def {h : ℕ} (B : GeneralizedBottTower h)
    (c : BottGaugeTorus h) (i : Fin h) (j : Fin (B.fiberDim i + 1)) :
    B.gaugeFactor c i j = c i * ∏ k : Fin h, c k ^ B.effExponent i j k := by rfl

@[simp, grind =] lemma GeneralizedBottTower.gaugeFactor_zero {h : ℕ} (B : GeneralizedBottTower h)
    (c : BottGaugeTorus h) (i : Fin h) : B.gaugeFactor c i 0 = c i := by simp [gaugeFactor_def]

@[simp, grind =] lemma GeneralizedBottTower.gaugeFactor_succ {h : ℕ} (B : GeneralizedBottTower h)
    (c : BottGaugeTorus h) (i : Fin h) (r : Fin (B.fiberDim i)) :
    B.gaugeFactor c i r.succ = c i * ∏ k : Fin h, c k ^ B.exponent i r k := by rfl

@[simp] lemma GeneralizedBottTower.gaugeFactor_one {h : ℕ} (B : GeneralizedBottTower h) (i : Fin h)
    (j : Fin (B.fiberDim i + 1)) : B.gaugeFactor 1 i j = 1 := by simp [gaugeFactor_def]

@[simp] lemma GeneralizedBottTower.gaugeFactor_mul {h : ℕ} (B : GeneralizedBottTower h)
    (c₁ c₂ : BottGaugeTorus h) (i : Fin h) (j : Fin (B.fiberDim i + 1)) :
    B.gaugeFactor (c₁ * c₂) i j = B.gaugeFactor c₁ i j * B.gaugeFactor c₂ i j := by
  simp only [gaugeFactor_def, Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib]; ac_rfl

lemma GeneralizedBottTower.coe_gaugeFactor {h : ℕ} (B : GeneralizedBottTower h)
    (c : BottGaugeTorus h) (i : Fin h) (j : Fin (B.fiberDim i + 1)) :
    (B.gaugeFactor c i j : ℂ) = (c i : ℂ) * ∏ k : Fin h, (c k : ℂ) ^ B.effExponent i j k := by
  change Circle.coeHom (B.gaugeFactor c i j) = _
  rw [gaugeFactor_def, map_mul, map_prod]; rfl

private lemma continuous_gaugeFactor {h : ℕ} (B : GeneralizedBottTower h) (i : Fin h)
    (j : Fin (B.fiberDim i + 1)) : Continuous fun c : BottGaugeTorus h ↦ B.gaugeFactor c i j :=
  (continuous_apply i).mul
    (continuous_finsetProd _ fun k _ ↦ (continuous_zpow _).comp (continuous_apply k))

/-- Gauge action of `BottGaugeTorus h` on `BottSphereSpace B`. -/
noncomputable instance instSMulBottGaugeTorusSphere {h : ℕ} {B : GeneralizedBottTower h} :
    SMul (BottGaugeTorus h) (BottSphereSpace B) where
  smul c v i :=
    ⟨WithLp.toLp 2 fun j ↦ (B.gaugeFactor c i j : ℂ) * (v i).val j, by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
      have hv := mem_sphere_zero_iff_norm.mp (v i).property
      rw [EuclideanSpace.norm_eq] at hv; simpa [norm_mul, Circle.norm_coe] using hv⟩

@[simp, grind =] lemma gaugeSmul_apply {h : ℕ} {B : GeneralizedBottTower h} (c : BottGaugeTorus h)
    (v : BottSphereSpace B) (i : Fin h) (j : Fin (B.fiberDim i + 1)) :
    ((c • v) i).val j = (B.gaugeFactor c i j : ℂ) * (v i).val j := by rfl

noncomputable instance instMulActionBottGaugeTorusSphere {h : ℕ} {B : GeneralizedBottTower h} :
    MulAction (BottGaugeTorus h) (BottSphereSpace B) where
  one_smul v := funext fun i ↦ Subtype.ext <| by ext j; simp
  mul_smul c₁ c₂ v := funext fun i ↦ Subtype.ext <| by ext j; simp [mul_assoc]

instance instContinuousSMulBottGaugeTorusSphere {h : ℕ} {B : GeneralizedBottTower h} :
    ContinuousSMul (BottGaugeTorus h) (BottSphereSpace B) where
  continuous_smul := continuous_pi fun i ↦ Continuous.subtype_mk
    ((PiLp.continuous_toLp 2 (fun _ : Fin (B.fiberDim i + 1) ↦ ℂ)).comp
      (continuous_pi fun j ↦
        (continuous_subtypeVal.comp ((continuous_gaugeFactor B i j).comp continuous_fst)).mul
          (((PiLp.continuous_apply 2 (fun _ : Fin (B.fiberDim i + 1) ↦ ℂ) j).comp
            continuous_subtypeVal).comp ((continuous_apply i).comp continuous_snd)))) _

/-- The generalized Bott manifold $M(B_h) = (\prod_{i=0}^{h-1} S^{2 n_i + 1}) / (S^1)^h$. -/
def GeneralizedBottManifold {h : ℕ} (B : GeneralizedBottTower h) : Type :=
  Quotient (MulAction.orbitRel (BottGaugeTorus h) (BottSphereSpace B))

namespace GeneralizedBottManifold
noncomputable section
variable {h : ℕ} {B : GeneralizedBottTower h}

instance instTopologicalSpace : TopologicalSpace (GeneralizedBottManifold B) :=
  inferInstanceAs (TopologicalSpace
    (Quotient (MulAction.orbitRel (BottGaugeTorus h) (BottSphereSpace B))))

instance instCompactSpace : CompactSpace (GeneralizedBottManifold B) :=
  inferInstanceAs (CompactSpace
    (Quotient (MulAction.orbitRel (BottGaugeTorus h) (BottSphereSpace B))))

instance instT2Space : T2Space (GeneralizedBottManifold B) :=
  have := TauCeti.properSMul_of_compactSpace (BottGaugeTorus h) (BottSphereSpace B)
  inferInstanceAs (T2Space
    (Quotient (MulAction.orbitRel (BottGaugeTorus h) (BottSphereSpace B))))

/-- Canonical quotient projection $\prod_i S^{2 n_i + 1} \twoheadrightarrow M(B_h)$. -/
def mk (v : BottSphereSpace B) : GeneralizedBottManifold B := Quotient.mk _ v

theorem mk_surjective : Function.Surjective (mk (B := B)) := Quotient.mk_surjective

@[elab_as_elim] protected theorem inductionOn {motive : GeneralizedBottManifold B → Prop}
    (p : GeneralizedBottManifold B) (h : ∀ v : BottSphereSpace B, motive (mk v)) : motive p :=
  Quotient.inductionOn p h

theorem mk_eq_mk_iff (v w : BottSphereSpace B) :
    mk v = mk w ↔ ∃ c : BottGaugeTorus h, c • w = v := by
  unfold mk GeneralizedBottManifold
  rw [Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]

@[simp] theorem mk_smul (c : BottGaugeTorus h) (v : BottSphereSpace B) : mk (c • v) = mk v :=
  (mk_eq_mk_iff _ _).mpr ⟨c, rfl⟩

/-- A gauge-invariant function on `BottSphereSpace B` descends to `GeneralizedBottManifold B`. -/
protected def lift {α : Sort*} (f : BottSphereSpace B → α)
    (hf : ∀ (c : BottGaugeTorus h) (v : BottSphereSpace B), f (c • v) = f v) :
    GeneralizedBottManifold B → α :=
  Quotient.lift f fun _ _ hxy ↦ by
    obtain ⟨c, rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hxy); exact hf c _

@[simp, grind =] protected theorem lift_mk {α : Sort*} (f : BottSphereSpace B → α)
    (hf : ∀ (c : BottGaugeTorus h) (v : BottSphereSpace B), f (c • v) = f v)
    (v : BottSphereSpace B) : GeneralizedBottManifold.lift f hf (mk v) = f v := by rfl

theorem isOpenQuotientMap_mk : IsOpenQuotientMap (mk (B := B)) :=
  MulAction.isOpenQuotientMap_quotientMk

@[fun_prop] theorem continuous_mk : Continuous (mk (B := B)) := isOpenQuotientMap_mk.continuous

theorem continuousAt_lift {α : Type*} [TopologicalSpace α] {f : BottSphereSpace B → α}
    (hf : ∀ (c : BottGaugeTorus h) (v : BottSphereSpace B), f (c • v) = f v)
    {v : BottSphereSpace B} (hcont : ContinuousAt f v) :
    ContinuousAt (GeneralizedBottManifold.lift f hf) (mk v) :=
  isOpenQuotientMap_mk.continuousAt_comp_iff.mp hcont

instance instNonempty : Nonempty (GeneralizedBottManifold B) :=
  ⟨mk fun _ ↦ ⟨EuclideanSpace.single 0 1, by simp⟩⟩

/-! ### Algebraic $(\mathbb{C}^\times)^h$-action, affine charts, and complex manifold atlas -/

/-- Algebraic $(\mathbb{C}^\times)^h$-action on raw coordinates $\prod_i \mathbb{C}^{n_i+1}$. -/
def torusActionRaw (B : GeneralizedBottTower h) (g : Fin h → ℂ)
    (w : ∀ i : Fin h, Fin (B.fiberDim i + 1) → ℂ) (i : Fin h)
    (j : Fin (B.fiberDim i + 1)) : ℂ :=
  g i * (∏ l : Fin h, g l ^ B.effExponent i j l) * w i j

lemma torusActionRaw_def (B : GeneralizedBottTower h) (g : Fin h → ℂ)
    (w : ∀ i : Fin h, Fin (B.fiberDim i + 1) → ℂ) (i : Fin h)
    (j : Fin (B.fiberDim i + 1)) :
    torusActionRaw B g w i j = g i * (∏ l : Fin h, g l ^ B.effExponent i j l) * w i j := by rfl

lemma torusActionRaw_one (B : GeneralizedBottTower h)
    (w : ∀ i : Fin h, Fin (B.fiberDim i + 1) → ℂ) : torusActionRaw B (fun _ ↦ 1) w = w := by
  ext i j; simp [torusActionRaw_def]

lemma torusActionRaw_mul (B : GeneralizedBottTower h) (g₁ g₂ : Fin h → ℂ)
    (w : ∀ i : Fin h, Fin (B.fiberDim i + 1) → ℂ) :
    torusActionRaw B g₁ (torusActionRaw B g₂ w) = torusActionRaw B (fun l ↦ g₁ l * g₂ l) w := by
  ext i j; simp only [torusActionRaw_def, mul_zpow, Finset.prod_mul_distrib]; ring

private lemma prod_effExponent_eq_prod_lt (B : GeneralizedBottTower h) (g : Fin h → ℂ)
    (m : ℕ) (hm : m < h) (j : Fin (B.fiberDim ⟨m, hm⟩ + 1)) :
    ∏ l : Fin h, g l ^ B.effExponent ⟨m, hm⟩ j l =
      ∏ l : Fin m, g ⟨l.val, lt_trans l.isLt hm⟩ ^
        B.effExponent ⟨m, hm⟩ j ⟨l.val, lt_trans l.isLt hm⟩ := by
  rw [← Finset.prod_filter_mul_prod_filter_not (s := Finset.univ)
    (p := fun l : Fin h ↦ l.val < m)]
  have hge : ∏ l ∈ Finset.univ.filter (fun l : Fin h ↦ ¬ l.val < m),
      g l ^ B.effExponent ⟨m, hm⟩ j l = 1 :=
    Finset.prod_eq_one fun l hl ↦ by
      rw [B.effExponent_eq_zero_of_ge ⟨m, hm⟩ j l (not_lt.mp (Finset.mem_filter.mp hl).2),
        zpow_zero]
  rw [hge, mul_one]; symm
  exact Finset.prod_bij (fun (l : Fin m) _ ↦ ⟨l.val, lt_trans l.isLt hm⟩)
    (fun l _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.isLt⟩)
    (fun _ _ _ _ hab ↦ Fin.ext (by simpa using congr_arg Fin.val hab))
    (fun l hl ↦ ⟨⟨l.val, (Finset.mem_filter.mp hl).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

private def gaugeCoeffAux (B : GeneralizedBottTower h)
    (k : ∀ i : Fin h, Fin (B.fiberDim i + 1))
    (w : ∀ i : Fin h, Fin (B.fiberDim i + 1) → ℂ) : (m : ℕ) → m < h → ℂ
  | m, hm =>
      (w ⟨m, hm⟩ (k ⟨m, hm⟩) *
        ∏ l : Fin m, gaugeCoeffAux B k w l.val (lt_trans l.isLt hm) ^
          B.effExponent ⟨m, hm⟩ (k ⟨m, hm⟩) ⟨l.val, lt_trans l.isLt hm⟩)⁻¹

/-- The unique algebraic gauge scaling every normalizing coordinate `k i` of `w` to `1`. -/
def gaugeCoeff (B : GeneralizedBottTower h) (k : ∀ i : Fin h, Fin (B.fiberDim i + 1))
    (w : ∀ i : Fin h, Fin (B.fiberDim i + 1) → ℂ) (i : Fin h) : ℂ :=
  gaugeCoeffAux B k w i.val i.isLt

lemma gaugeCoeff_unfold (B : GeneralizedBottTower h) (k : ∀ i : Fin h, Fin (B.fiberDim i + 1))
    (w : ∀ i : Fin h, Fin (B.fiberDim i + 1) → ℂ) (i : Fin h) :
    gaugeCoeff B k w i =
      (w i (k i) * ∏ l : Fin h, gaugeCoeff B k w l ^ B.effExponent i (k i) l)⁻¹ := by
  rcases i with ⟨m, hm⟩
  rw [gaugeCoeff, gaugeCoeffAux, prod_effExponent_eq_prod_lt B (gaugeCoeff B k w) m hm]; rfl

lemma gaugeCoeff_ne_zero (B : GeneralizedBottTower h) (k : ∀ i : Fin h, Fin (B.fiberDim i + 1))
    {w : ∀ i : Fin h, Fin (B.fiberDim i + 1) → ℂ} (hw : ∀ i, w i (k i) ≠ 0) :
    ∀ i : Fin h, gaugeCoeff B k w i ≠ 0 := by
  have haux : ∀ (m : ℕ) (hm : m < h), gaugeCoeffAux B k w m hm ≠ 0 := fun m ↦ by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm; rw [gaugeCoeffAux]
      exact inv_ne_zero (mul_ne_zero (hw ⟨m, hm⟩) (Finset.prod_ne_zero_iff.mpr fun l _ ↦
        zpow_ne_zero _ (ih l.val l.isLt (lt_trans l.isLt hm))))
  exact fun i ↦ haux i.val i.isLt

lemma torusActionRaw_gaugeCoeff_self (B : GeneralizedBottTower h)
    (k : ∀ i : Fin h, Fin (B.fiberDim i + 1))
    {w : ∀ i : Fin h, Fin (B.fiberDim i + 1) → ℂ} (hw : ∀ i, w i (k i) ≠ 0) (i : Fin h) :
    torusActionRaw B (gaugeCoeff B k w) w i (k i) = 1 := by
  rw [torusActionRaw_def, gaugeCoeff_unfold B k w i]
  set p := ∏ l : Fin h, gaugeCoeff B k w l ^ B.effExponent i (k i) l
  have hne : w i (k i) * p ≠ 0 := mul_ne_zero (hw i)
    (Finset.prod_ne_zero_iff.mpr fun l _ ↦ zpow_ne_zero _ (gaugeCoeff_ne_zero B k hw l))
  calc (w i (k i) * p)⁻¹ * p * w i (k i) = (w i (k i) * p)⁻¹ * (w i (k i) * p) := by ring
    _ = 1 := inv_mul_cancel₀ hne

lemma gaugeCoeff_torusActionRaw (B : GeneralizedBottTower h)
    (k : ∀ i : Fin h, Fin (B.fiberDim i + 1)) {g : Fin h → ℂ} (hg : ∀ i, g i ≠ 0)
    (w : ∀ i : Fin h, Fin (B.fiberDim i + 1) → ℂ) :
    ∀ i : Fin h, gaugeCoeff B k (torusActionRaw B g w) i = (g i)⁻¹ * gaugeCoeff B k w i := by
  have haux : ∀ (m : ℕ) (hm : m < h),
      gaugeCoeff B k (torusActionRaw B g w) ⟨m, hm⟩ =
        (g ⟨m, hm⟩)⁻¹ * gaugeCoeff B k w ⟨m, hm⟩ := fun m ↦ by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm; let i : Fin h := ⟨m, hm⟩
      let e : Fin m → ℤ := fun l ↦ B.effExponent i (k i) ⟨l.val, lt_trans l.isLt hm⟩
      rw [gaugeCoeff_unfold B k (torusActionRaw B g w) i, gaugeCoeff_unfold B k w i,
        prod_effExponent_eq_prod_lt B _ m hm, prod_effExponent_eq_prod_lt B _ m hm,
        torusActionRaw_def, prod_effExponent_eq_prod_lt B g m hm]
      have hprod : ∏ l : Fin m,
          gaugeCoeff B k (torusActionRaw B g w) ⟨l.val, lt_trans l.isLt hm⟩ ^ e l =
          (∏ l : Fin m, (g ⟨l.val, lt_trans l.isLt hm⟩)⁻¹ ^ e l) *
            ∏ l : Fin m, gaugeCoeff B k w ⟨l.val, lt_trans l.isLt hm⟩ ^ e l := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun l _ ↦ by rw [ih l.val l.isLt (lt_trans l.isLt hm), mul_zpow]
      have hcancel : (∏ l : Fin m, g ⟨l.val, lt_trans l.isLt hm⟩ ^ e l) *
          (∏ l : Fin m, (g ⟨l.val, lt_trans l.isLt hm⟩)⁻¹ ^ e l) = 1 := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one fun l _ ↦ by rw [← mul_zpow, mul_inv_cancel₀ (hg _), one_zpow]
      change (g i * (∏ l : Fin m, g ⟨l.val, lt_trans l.isLt hm⟩ ^ e l) * w i (k i) *
          ∏ l : Fin m, gaugeCoeff B k (torusActionRaw B g w) ⟨l.val, lt_trans l.isLt hm⟩ ^ e l)⁻¹ =
        (g i)⁻¹ * (w i (k i) * ∏ l : Fin m, gaugeCoeff B k w ⟨l.val, lt_trans l.isLt hm⟩ ^ e l)⁻¹
      rw [hprod]
      set p₁ := ∏ l : Fin m, g ⟨l.val, lt_trans l.isLt hm⟩ ^ e l
      set p₂ := ∏ l : Fin m, (g ⟨l.val, lt_trans l.isLt hm⟩)⁻¹ ^ e l
      set p₃ := ∏ l : Fin m, gaugeCoeff B k w ⟨l.val, lt_trans l.isLt hm⟩ ^ e l
      have heq : g i * p₁ * w i (k i) * (p₂ * p₃) = g i * (w i (k i) * p₃) := by
        calc g i * p₁ * w i (k i) * (p₂ * p₃) = g i * (p₁ * p₂) * (w i (k i) * p₃) := by ring
          _ = g i * (w i (k i) * p₃) := by rw [hcancel, mul_one]
      rw [heq, mul_inv]
  exact fun i ↦ haux i.val i.isLt

lemma gaugeCoeff_eq_one_of_eq_one (B : GeneralizedBottTower h)
    (k : ∀ i : Fin h, Fin (B.fiberDim i + 1))
    {w : ∀ i : Fin h, Fin (B.fiberDim i + 1) → ℂ} (hw : ∀ i, w i (k i) = 1) :
    ∀ i : Fin h, gaugeCoeff B k w i = 1 := by
  have haux : ∀ (m : ℕ) (hm : m < h), gaugeCoeff B k w ⟨m, hm⟩ = 1 := fun m ↦ by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      rw [gaugeCoeff_unfold B k w ⟨m, hm⟩, hw ⟨m, hm⟩, one_mul,
        prod_effExponent_eq_prod_lt B _ m hm]
      have h1 : ∏ l : Fin m, gaugeCoeff B k w ⟨l.val, lt_trans l.isLt hm⟩ ^
          B.effExponent ⟨m, hm⟩ (k ⟨m, hm⟩) ⟨l.val, lt_trans l.isLt hm⟩ = 1 :=
        Finset.prod_eq_one fun l _ ↦ by rw [ih l.val l.isLt (lt_trans l.isLt hm), one_zpow]
      rw [h1, inv_one]
  exact fun i ↦ haux i.val i.isLt

/-- Raw $(\mathbb{C}^\times)^h$-invariant affine coordinates associated to chart index `k`. -/
def bottAffineCoordRaw (B : GeneralizedBottTower h) (k : ∀ i : Fin h, Fin (B.fiberDim i + 1))
    (w : ∀ i : Fin h, Fin (B.fiberDim i + 1) → ℂ) : BottModelSpace B :=
  fun i j ↦ torusActionRaw B (gaugeCoeff B k w) w i ((k i).succAbove j)

lemma bottAffineCoordRaw_def (B : GeneralizedBottTower h) (k : ∀ i : Fin h, Fin (B.fiberDim i + 1))
    (w : ∀ i : Fin h, Fin (B.fiberDim i + 1) → ℂ) (i : Fin h) (j : Fin (B.fiberDim i)) :
    bottAffineCoordRaw B k w i j = torusActionRaw B (gaugeCoeff B k w) w i ((k i).succAbove j) := by
  rfl

lemma bottAffineCoordRaw_torusActionRaw (B : GeneralizedBottTower h)
    (k : ∀ i : Fin h, Fin (B.fiberDim i + 1)) {g : Fin h → ℂ} (hg : ∀ i, g i ≠ 0)
    (w : ∀ i : Fin h, Fin (B.fiberDim i + 1) → ℂ) :
    bottAffineCoordRaw B k (torusActionRaw B g w) = bottAffineCoordRaw B k w := by
  ext i j; simp only [bottAffineCoordRaw, torusActionRaw_mul]
  have hmul : (fun l ↦ gaugeCoeff B k (torusActionRaw B g w) l * g l) = gaugeCoeff B k w := by
    ext l; rw [gaugeCoeff_torusActionRaw B k hg w l, mul_comm, ← mul_assoc,
      mul_inv_cancel₀ (hg l), one_mul]
  rw [hmul]

/-- Insert `1` at coordinate `k i` in each stage of an affine coordinate tuple `z`. -/
def insertRaw (B : GeneralizedBottTower h) (k : ∀ i : Fin h, Fin (B.fiberDim i + 1))
    (z : BottModelSpace B) (i : Fin h) : Fin (B.fiberDim i + 1) → ℂ :=
  Fin.insertNth (α := fun _ ↦ ℂ) (k i) 1 (z i)

lemma insertRaw_def (B : GeneralizedBottTower h) (k : ∀ i : Fin h, Fin (B.fiberDim i + 1))
    (z : BottModelSpace B) (i : Fin h) :
    insertRaw B k z i = Fin.insertNth (α := fun _ ↦ ℂ) (k i) 1 (z i) := by rfl

@[simp] lemma insertRaw_self (B : GeneralizedBottTower h) (k : ∀ i : Fin h, Fin (B.fiberDim i + 1))
    (z : BottModelSpace B) (i : Fin h) : insertRaw B k z i (k i) = 1 :=
  Fin.insertNth_apply_same (α := fun _ ↦ ℂ) (k i) 1 (z i)

@[simp] lemma insertRaw_succAbove (B : GeneralizedBottTower h)
    (k : ∀ i : Fin h, Fin (B.fiberDim i + 1)) (z : BottModelSpace B) (i : Fin h)
    (j : Fin (B.fiberDim i)) : insertRaw B k z i ((k i).succAbove j) = z i j :=
  Fin.insertNth_apply_succAbove (α := fun _ ↦ ℂ) (k i) 1 (z i) j

/-- Affine chart domain `bottAffineOpen B k` where coordinate `k i` is nonzero in every stage. -/
def bottAffineOpen (B : GeneralizedBottTower h)
    (k : ∀ i : Fin h, Fin (B.fiberDim i + 1)) : Set (GeneralizedBottManifold B) :=
  {p | GeneralizedBottManifold.lift (fun v : BottSphereSpace B ↦ ∀ i, (v i).val (k i) ≠ 0)
    (fun c v ↦ propext <| forall_congr' fun i ↦ by
      simp [gaugeSmul_apply, Circle.coe_ne_zero]) p}

theorem mk_mem_bottAffineOpen_iff (k : ∀ i : Fin h, Fin (B.fiberDim i + 1))
    (v : BottSphereSpace B) : mk v ∈ bottAffineOpen B k ↔ ∀ i : Fin h, (v i).val (k i) ≠ 0 := by rfl

theorem isOpen_bottAffineOpen (k : ∀ i : Fin h, Fin (B.fiberDim i + 1)) :
    IsOpen (bottAffineOpen B k) := by
  rw [← isOpenQuotientMap_mk.isQuotientMap.isOpen_preimage]
  have hpre : mk ⁻¹' bottAffineOpen B k =
      ⋂ i : Fin h, {v : BottSphereSpace B | (v i).val (k i) ≠ 0} := by
    ext v; simp [mk_mem_bottAffineOpen_iff]
  rw [hpre]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_ne_fun
    (((PiLp.continuous_apply 2 (fun _ : Fin (B.fiberDim i + 1) ↦ ℂ) (k i)).comp
      continuous_subtypeVal).comp (continuous_apply i)) continuous_const

theorem exists_mem_bottAffineOpen (p : GeneralizedBottManifold B) :
    ∃ k : ∀ i : Fin h, Fin (B.fiberDim i + 1), p ∈ bottAffineOpen B k := by
  induction p using GeneralizedBottManifold.inductionOn with
  | h v =>
    have hstage : ∀ i : Fin h, ∃ j : Fin (B.fiberDim i + 1), (v i).val j ≠ 0 := fun i ↦ by
      by_contra hall; push Not at hall
      have hv0 : (v i).val = 0 := by ext j; exact hall j
      simpa [hv0] using (v i).property
    choose k hk using hstage; exact ⟨k, hk⟩

lemma continuousAt_gaugeCoeff {α : Type*} [TopologicalSpace α]
    (B : GeneralizedBottTower h) (k : ∀ i : Fin h, Fin (B.fiberDim i + 1))
    {w : α → ∀ i : Fin h, Fin (B.fiberDim i + 1) → ℂ} {a : α}
    (hcont : ∀ i j, ContinuousAt (fun x ↦ w x i j) a) (hw : ∀ i, w a i (k i) ≠ 0) :
    ∀ i : Fin h, ContinuousAt (fun x ↦ gaugeCoeff B k (w x) i) a := by
  have haux : ∀ (m : ℕ) (hm : m < h),
      ContinuousAt (fun x ↦ gaugeCoeff B k (w x) ⟨m, hm⟩) a := fun m ↦ by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm; let i : Fin h := ⟨m, hm⟩
      have heq : (fun x ↦ gaugeCoeff B k (w x) i) =
          fun x ↦ (w x i (k i) * ∏ l : Fin m,
            gaugeCoeff B k (w x) ⟨l.val, lt_trans l.isLt hm⟩ ^
              B.effExponent i (k i) ⟨l.val, lt_trans l.isLt hm⟩)⁻¹ :=
        funext fun x ↦ by rw [gaugeCoeff_unfold B k (w x) i, prod_effExponent_eq_prod_lt B _ m hm]
      rw [heq]
      refine ContinuousAt.inv₀ ((hcont i (k i)).mul (tendsto_finsetProd _ fun l _ ↦
        (ih l.val l.isLt (lt_trans l.isLt hm)).zpow₀ _
          (Or.inl (gaugeCoeff_ne_zero B k hw _)))) ?_
      exact mul_ne_zero (hw i) (Finset.prod_ne_zero_iff.mpr fun l _ ↦
        zpow_ne_zero _ (gaugeCoeff_ne_zero B k hw _))
  exact fun i ↦ haux i.val i.isLt

lemma contDiffOn_gaugeCoeff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (B : GeneralizedBottTower h) (k : ∀ i : Fin h, Fin (B.fiberDim i + 1))
    {w : E → ∀ i : Fin h, Fin (B.fiberDim i + 1) → ℂ} {s : Set E} {r : ℕ∞ω}
    (hdiff : ∀ i j, ContDiffOn ℂ r (fun x ↦ w x i j) s) (hw : ∀ x ∈ s, ∀ i, w x i (k i) ≠ 0) :
    ∀ i : Fin h, ContDiffOn ℂ r (fun x ↦ gaugeCoeff B k (w x) i) s := by
  have haux : ∀ (m : ℕ) (hm : m < h),
      ContDiffOn ℂ r (fun x ↦ gaugeCoeff B k (w x) ⟨m, hm⟩) s := fun m ↦ by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm; let i : Fin h := ⟨m, hm⟩
      have heq : (fun x ↦ gaugeCoeff B k (w x) i) =
          fun x ↦ (w x i (k i) * ∏ l : Fin m,
            gaugeCoeff B k (w x) ⟨l.val, lt_trans l.isLt hm⟩ ^
              B.effExponent i (k i) ⟨l.val, lt_trans l.isLt hm⟩)⁻¹ :=
        funext fun x ↦ by rw [gaugeCoeff_unfold B k (w x) i, prod_effExponent_eq_prod_lt B _ m hm]
      rw [heq]
      refine ContDiffOn.inv ((hdiff i (k i)).mul (contDiffOn_prod fun l _ ↦
        (ih l.val l.isLt (lt_trans l.isLt hm)).zpow
          (Or.inl fun x hx ↦ gaugeCoeff_ne_zero B k (hw x hx) _))) fun x hx ↦ ?_
      exact mul_ne_zero (hw x hx i) (Finset.prod_ne_zero_iff.mpr fun l _ ↦
        zpow_ne_zero _ (gaugeCoeff_ne_zero B k (hw x hx) _))
  exact fun i ↦ haux i.val i.isLt

private def bottAffineToFun (B : GeneralizedBottTower h)
    (k : ∀ i : Fin h, Fin (B.fiberDim i + 1)) : GeneralizedBottManifold B → BottModelSpace B := by
  classical
  refine GeneralizedBottManifold.lift
    (fun v ↦ if ∀ i, (v i).val (k i) ≠ 0 then bottAffineCoordRaw B k (fun i j ↦ (v i).val j) else 0)
    fun c v ↦ ?_
  have hiff : (∀ i, ((c • v) i).val (k i) ≠ 0) ↔ (∀ i, (v i).val (k i) ≠ 0) :=
    forall_congr' fun i ↦ by simp [gaugeSmul_apply, Circle.coe_ne_zero]
  split_ifs with h1 h2 h3
  · have hraw : (fun i j ↦ ((c • v) i).val j) =
        torusActionRaw B (fun l ↦ (c l : ℂ)) (fun i j ↦ (v i).val j) := by
      ext i j; simp [torusActionRaw_def, GeneralizedBottTower.coe_gaugeFactor]
    rw [hraw]; exact bottAffineCoordRaw_torusActionRaw B k (fun l ↦ Circle.coe_ne_zero (c l)) _
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h3) h1
  · rfl

private lemma bottAffineToFun_mk (k : ∀ i : Fin h, Fin (B.fiberDim i + 1))
    {v : BottSphereSpace B} (hv : ∀ i, (v i).val (k i) ≠ 0) :
    bottAffineToFun B k (mk v) = bottAffineCoordRaw B k (fun i j ↦ (v i).val j) := by
  unfold bottAffineToFun; rw [GeneralizedBottManifold.lift_mk]; split_ifs
  rfl

private def normScaleAux (B : GeneralizedBottTower h)
    (w : ∀ i : Fin h, Fin (B.fiberDim i + 1) → ℂ) : (m : ℕ) → m < h → ℝ
  | m, hm =>
      ‖WithLp.toLp 2 (fun j : Fin (B.fiberDim ⟨m, hm⟩ + 1) ↦
        (∏ l : Fin m, (normScaleAux B w l.val (lt_trans l.isLt hm) : ℂ) ^
          B.effExponent ⟨m, hm⟩ j ⟨l.val, lt_trans l.isLt hm⟩) * w ⟨m, hm⟩ j)‖⁻¹

/-- Positive real stage-rescaling factors normalizing raw coordinates to the unit sphere product. -/
def normScale (B : GeneralizedBottTower h)
    (w : ∀ i : Fin h, Fin (B.fiberDim i + 1) → ℂ) (i : Fin h) : ℝ :=
  normScaleAux B w i.val i.isLt

lemma normScale_unfold (B : GeneralizedBottTower h)
    (w : ∀ i : Fin h, Fin (B.fiberDim i + 1) → ℂ) (i : Fin h) :
    normScale B w i =
      ‖WithLp.toLp 2 (fun j : Fin (B.fiberDim i + 1) ↦
        (∏ l : Fin h, (normScale B w l : ℂ) ^ B.effExponent i j l) * w i j)‖⁻¹ := by
  rcases i with ⟨m, hm⟩; rw [normScale, normScaleAux]; congr 2; ext j
  change (∏ l : Fin m, (normScale B w ⟨l.val, lt_trans l.isLt hm⟩ : ℂ) ^
      B.effExponent ⟨m, hm⟩ j ⟨l.val, lt_trans l.isLt hm⟩) * w ⟨m, hm⟩ j =
    (∏ l : Fin h, (normScale B w l : ℂ) ^ B.effExponent ⟨m, hm⟩ j l) * w ⟨m, hm⟩ j
  rw [prod_effExponent_eq_prod_lt B (fun l ↦ (normScale B w l : ℂ)) m hm j]

lemma normScale_pos (B : GeneralizedBottTower h)
    {w : ∀ i : Fin h, Fin (B.fiberDim i + 1) → ℂ} (hw : ∀ i, ∃ j, w i j ≠ 0) :
    ∀ i : Fin h, 0 < normScale B w i := by
  have haux : ∀ (m : ℕ) (hm : m < h), 0 < normScale B w ⟨m, hm⟩ := fun m ↦ by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm; rw [normScale_unfold, inv_pos, norm_pos_iff]
      obtain ⟨j, hj⟩ := hw ⟨m, hm⟩; intro h0
      have hcoord := congr_arg (fun u : EuclideanSpace ℂ (Fin (B.fiberDim ⟨m, hm⟩ + 1)) ↦ u j) h0
      simp only [PiLp.zero_apply] at hcoord; rw [prod_effExponent_eq_prod_lt B _ m hm j] at hcoord
      have hprod : ∏ l : Fin m, (normScale B w ⟨l.val, lt_trans l.isLt hm⟩ : ℂ) ^
          B.effExponent ⟨m, hm⟩ j ⟨l.val, lt_trans l.isLt hm⟩ ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun l _ ↦ zpow_ne_zero _ <|
          Complex.ofReal_ne_zero.mpr (ne_of_gt (ih l.val l.isLt (lt_trans l.isLt hm)))
      exact mul_ne_zero hprod hj hcoord
  exact fun i ↦ haux i.val i.isLt

/-- Normalize a stage-wise nonzero raw coordinate tuple into `BottSphereSpace B`. -/
def normalizeRaw (B : GeneralizedBottTower h)
    (w : ∀ i : Fin h, Fin (B.fiberDim i + 1) → ℂ) (hw : ∀ i, ∃ j, w i j ≠ 0) :
    BottSphereSpace B := fun i ↦
  ⟨WithLp.toLp 2 (torusActionRaw B (fun l ↦ (normScale B w l : ℂ)) w i), by
    rw [mem_sphere_zero_iff_norm]
    let u : EuclideanSpace ℂ (Fin (B.fiberDim i + 1)) := WithLp.toLp 2 fun j ↦
      (∏ l : Fin h, (normScale B w l : ℂ) ^ B.effExponent i j l) * w i j
    have hpos : 0 < normScale B w i := normScale_pos B hw i
    have hnorm : normScale B w i = ‖u‖⁻¹ := normScale_unfold B w i
    have hu : ‖u‖ ≠ 0 := fun h0 ↦ by rw [h0, inv_zero] at hnorm; linarith
    have heq : WithLp.toLp 2 (torusActionRaw B (fun l ↦ (normScale B w l : ℂ)) w i) =
        (normScale B w i : ℂ) • u := by ext j; simp [u, torusActionRaw_def, mul_assoc]
    rw [heq, norm_smul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hpos), hnorm,
      inv_mul_cancel₀ hu]⟩

@[simp]
lemma normalizeRaw_apply (B : GeneralizedBottTower h)
    (w : ∀ i : Fin h, Fin (B.fiberDim i + 1) → ℂ) (hw : ∀ i, ∃ j, w i j ≠ 0)
    (i : Fin h) (j : Fin (B.fiberDim i + 1)) :
    (normalizeRaw B w hw i).val j =
      torusActionRaw B (fun l ↦ (normScale B w l : ℂ)) w i j := by rfl

lemma continuous_normScale {α : Type*} [TopologicalSpace α]
    (B : GeneralizedBottTower h) {w : α → ∀ i : Fin h, Fin (B.fiberDim i + 1) → ℂ}
    (hcont : ∀ i j, Continuous fun x ↦ w x i j) (hw : ∀ x i, ∃ j, w x i j ≠ 0) :
    ∀ i : Fin h, Continuous fun x ↦ normScale B (w x) i := by
  have haux : ∀ (m : ℕ) (hm : m < h), Continuous fun x ↦ normScale B (w x) ⟨m, hm⟩ := fun m ↦ by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      have heq : (fun x ↦ normScale B (w x) ⟨m, hm⟩) = fun x ↦
          ‖WithLp.toLp 2 (fun j : Fin (B.fiberDim ⟨m, hm⟩ + 1) ↦
            (∏ l : Fin m, (normScale B (w x) ⟨l.val, lt_trans l.isLt hm⟩ : ℂ) ^
              B.effExponent ⟨m, hm⟩ j ⟨l.val, lt_trans l.isLt hm⟩) * w x ⟨m, hm⟩ j)‖⁻¹ :=
        funext fun x ↦ by
          rw [normScale_unfold]; congr 2; ext j
          change (∏ l : Fin h, (normScale B (w x) l : ℂ) ^ B.effExponent ⟨m, hm⟩ j l) *
              w x ⟨m, hm⟩ j =
            (∏ l : Fin m, (normScale B (w x) ⟨l.val, lt_trans l.isLt hm⟩ : ℂ) ^
              B.effExponent ⟨m, hm⟩ j ⟨l.val, lt_trans l.isLt hm⟩) * w x ⟨m, hm⟩ j
          rw [prod_effExponent_eq_prod_lt B _ m hm j]
      rw [heq]
      refine Continuous.inv₀ (Continuous.norm ?_) fun x ↦ ?_
      · refine (PiLp.continuous_toLp 2 (fun _ ↦ ℂ)).comp (continuous_pi fun j ↦ ?_)
        refine (continuous_finsetProd _ fun l _ ↦ ?_).mul (hcont ⟨m, hm⟩ j)
        exact Continuous.zpow₀ (Complex.continuous_ofReal.comp
          (ih l.val l.isLt (lt_trans l.isLt hm))) _ fun x ↦ Or.inl
            (Complex.ofReal_ne_zero.mpr (ne_of_gt (normScale_pos B (hw x) _)))
      · have hpos := normScale_pos B (hw x) ⟨m, hm⟩
        rw [congr_fun heq x] at hpos; exact ne_of_gt (inv_pos.mp hpos)
  exact fun i ↦ haux i.val i.isLt

/-- Affine parametrization inserting `1` at `k i` in each stage and normalizing to the sphere. -/
def bottAffineParam (B : GeneralizedBottTower h) (k : ∀ i : Fin h, Fin (B.fiberDim i + 1))
    (z : BottModelSpace B) : GeneralizedBottManifold B :=
  mk (normalizeRaw B (insertRaw B k z) fun i ↦ ⟨k i, by simp⟩)

@[fun_prop]
theorem continuous_bottAffineParam (k : ∀ i : Fin h, Fin (B.fiberDim i + 1)) :
    Continuous (bottAffineParam B k) := by
  refine continuous_mk.comp (continuous_pi fun i ↦ Continuous.subtype_mk ?_ _)
  have hins : ∀ i j, Continuous fun z : BottModelSpace B ↦ insertRaw B k z i j := fun i j ↦
    (continuous_apply j).comp ((continuous_const.finInsertNth (k i) continuous_id).comp
      (continuous_apply i))
  have hns := continuous_normScale B hins fun _ i ↦ ⟨k i, by simp⟩
  refine (PiLp.continuous_toLp 2 (fun _ ↦ ℂ)).comp (continuous_pi fun j ↦ ?_)
  refine ((Complex.continuous_ofReal.comp (hns i)).mul
    (continuous_finsetProd _ fun l _ ↦
      (Complex.continuous_ofReal.comp (hns l)).zpow₀ _ fun _ ↦ Or.inl
        (Complex.ofReal_ne_zero.mpr (ne_of_gt (normScale_pos B
          (fun m ↦ ⟨k m, by simp⟩) l))))).mul (hins i j)

/-- Standard holomorphic affine chart on `GeneralizedBottManifold B` indexed by `k`. -/
def bottAffineChart (B : GeneralizedBottTower h) (k : ∀ i : Fin h, Fin (B.fiberDim i + 1)) :
    OpenPartialHomeomorph (GeneralizedBottManifold B) (BottModelSpace B) where
  toFun := bottAffineToFun B k
  invFun := bottAffineParam B k
  source := bottAffineOpen B k
  target := univ
  map_source' _ _ := mem_univ _
  map_target' z _ := by
    rw [bottAffineParam, mk_mem_bottAffineOpen_iff]; intro i
    change torusActionRaw B (fun l ↦ (normScale B (insertRaw B k z) l : ℂ))
      (insertRaw B k z) i (k i) ≠ 0
    have hns : ∀ l, (normScale B (insertRaw B k z) l : ℂ) ≠ 0 := fun l ↦
      Complex.ofReal_ne_zero.mpr (ne_of_gt (normScale_pos B (fun m ↦ ⟨k m, by simp⟩) l))
    rw [torusActionRaw_def]
    exact mul_ne_zero (mul_ne_zero (hns i)
      (Finset.prod_ne_zero_iff.mpr fun l _ ↦ zpow_ne_zero _ (hns l))) (by simp)
  left_inv' p hp := by
    induction p using GeneralizedBottManifold.inductionOn with
    | h v =>
      have hv : ∀ i, (v i).val (k i) ≠ 0 := (mk_mem_bottAffineOpen_iff k v).mp hp
      let z := bottAffineCoordRaw B k (fun i j ↦ (v i).val j)
      rw [bottAffineToFun_mk k hv, bottAffineParam]
      let g : Fin h → ℂ := gaugeCoeff B k (fun i j ↦ (v i).val j)
      have hins : insertRaw B k z = torusActionRaw B g (fun i j ↦ (v i).val j) := by
        ext i j; induction j using (k i).succAboveCases with
        | x => simp only [insertRaw_self]; exact (torusActionRaw_gaugeCoeff_self B k hv i).symm
        | p j => simp [z, bottAffineCoordRaw, g]
      let w := normalizeRaw B (insertRaw B k z) fun i ↦ ⟨k i, by simp⟩
      let ρ : Fin h → ℂ := fun l ↦ (normScale B (insertRaw B k z) l : ℂ) * g l
      have hw_eq : ∀ i j, (w i).val j = torusActionRaw B ρ (fun m n ↦ (v m).val n) i j :=
        fun i j ↦ by
        calc (w i).val j = torusActionRaw B (fun l ↦ (normScale B (insertRaw B k z) l : ℂ))
              (insertRaw B k z) i j := rfl
          _ = torusActionRaw B (fun l ↦ (normScale B (insertRaw B k z) l : ℂ))
              (torusActionRaw B g (fun m n ↦ (v m).val n)) i j := by rw [hins]
          _ = torusActionRaw B ρ (fun m n ↦ (v m).val n) i j := by rw [torusActionRaw_mul]
      have hρ_norm : ∀ i : Fin h, ‖ρ i‖ = 1 := by
        have haux : ∀ (m : ℕ) (hm : m < h), ‖ρ ⟨m, hm⟩‖ = 1 := fun m ↦ by
          induction m using Nat.strong_induction_on with
          | ind m ih =>
            intro hm; let i : Fin h := ⟨m, hm⟩
            have hprod_norm : ∀ j : Fin (B.fiberDim i + 1),
                ‖∏ l : Fin h, ρ l ^ B.effExponent i j l‖ = 1 := fun j ↦ by
              rw [prod_effExponent_eq_prod_lt B ρ m hm j, norm_prod]
              exact Finset.prod_eq_one fun l _ ↦ by
                rw [norm_zpow, ih l.val l.isLt (lt_trans l.isLt hm), one_zpow]
            have hnorm_eq : ‖(w i).val‖ = ‖ρ i‖ * ‖(v i).val‖ := by
              rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
                ← Real.sqrt_sq (norm_nonneg (ρ i)), ← Real.sqrt_mul (sq_nonneg _), Finset.mul_sum]
              congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [hw_eq i j, torusActionRaw_def, norm_mul, norm_mul, hprod_norm j, mul_one, mul_pow]
            have h1 : ‖(w i).val‖ = 1 := mem_sphere_zero_iff_norm.mp (w i).property
            have h2 : ‖(v i).val‖ = 1 := mem_sphere_zero_iff_norm.mp (v i).property
            rw [h1, h2, mul_one] at hnorm_eq; exact hnorm_eq.symm
        exact fun i ↦ haux i.val i.isLt
      let c : BottGaugeTorus h := fun i ↦ ⟨ρ i, mem_sphere_zero_iff_norm.mpr (hρ_norm i)⟩
      refine (mk_eq_mk_iff w v).mpr ⟨c, funext fun i ↦ Subtype.ext ?_⟩
      ext j; rw [gaugeSmul_apply, hw_eq i j, torusActionRaw_def,
        GeneralizedBottTower.coe_gaugeFactor]
  right_inv' z _ := by
    let w := normalizeRaw B (insertRaw B k z) fun i ↦ ⟨k i, by simp⟩
    have hns : ∀ l, (normScale B (insertRaw B k z) l : ℂ) ≠ 0 := fun l ↦
      Complex.ofReal_ne_zero.mpr (ne_of_gt (normScale_pos B (fun m ↦ ⟨k m, by simp⟩) l))
    have hw_nz : ∀ i, (w i).val (k i) ≠ 0 := fun i ↦ by
      change torusActionRaw B (fun l ↦ (normScale B (insertRaw B k z) l : ℂ))
        (insertRaw B k z) i (k i) ≠ 0
      rw [torusActionRaw_def]
      exact mul_ne_zero (mul_ne_zero (hns i)
        (Finset.prod_ne_zero_iff.mpr fun l _ ↦ zpow_ne_zero _ (hns l))) (by simp)
    rw [bottAffineParam, bottAffineToFun_mk k hw_nz]
    have hraw : (fun i j ↦ (w i).val j) =
        torusActionRaw B (fun l ↦ (normScale B (insertRaw B k z) l : ℂ)) (insertRaw B k z) := rfl
    rw [hraw, bottAffineCoordRaw_torusActionRaw B k hns]
    have hgc : gaugeCoeff B k (insertRaw B k z) = fun _ ↦ 1 :=
      funext (gaugeCoeff_eq_one_of_eq_one B k fun m ↦ insertRaw_self B k z m)
    ext i j
    simp only [bottAffineCoordRaw, hgc, torusActionRaw_one, insertRaw_succAbove]
  open_source := isOpen_bottAffineOpen k
  open_target := isOpen_univ
  continuousOn_toFun := by
    intro p hp; induction p using GeneralizedBottManifold.inductionOn with
    | h v =>
      have hv : ∀ i, (v i).val (k i) ≠ 0 := (mk_mem_bottAffineOpen_iff k v).mp hp
      refine ContinuousAt.continuousWithinAt (continuousAt_lift _ ?_)
      have hev : ∀ᶠ u in 𝓝 v, ∀ i, (u i).val (k i) ≠ 0 :=
        ((isOpen_bottAffineOpen k).preimage continuous_mk).mem_nhds hp
      have hcoord_cont : ContinuousAt
          (fun u : BottSphereSpace B ↦ bottAffineCoordRaw B k (fun i j ↦ (u i).val j)) v := by
        refine continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦ ?_
        have hcomp : ∀ m n, ContinuousAt (fun u : BottSphereSpace B ↦ (u m).val n) v := fun m n ↦
          (((PiLp.continuous_apply 2 (fun _ ↦ ℂ) n).comp continuous_subtypeVal).comp
            (continuous_apply m)).continuousAt
        have hgc := continuousAt_gaugeCoeff B k hcomp hv
        exact ((hgc i).mul (tendsto_finsetProd _ fun l _ ↦
          (hgc l).zpow₀ _ (Or.inl (gaugeCoeff_ne_zero B k hv l)))).mul (hcomp i _)
      exact hcoord_cont.congr <| hev.mono fun u hu ↦ by simp [hu]
  continuousOn_invFun := (continuous_bottAffineParam k).continuousOn

@[simp, grind =] theorem bottAffineChart_source (k : ∀ i : Fin h, Fin (B.fiberDim i + 1)) :
    (bottAffineChart B k).source = bottAffineOpen B k := by rfl

@[simp, grind =] theorem bottAffineChart_target (k : ∀ i : Fin h, Fin (B.fiberDim i + 1)) :
    (bottAffineChart B k).target = univ := by rfl

@[simp, grind =] theorem bottAffineChart_symm_apply (k : ∀ i : Fin h, Fin (B.fiberDim i + 1))
    (z : BottModelSpace B) : (bottAffineChart B k).symm z = bottAffineParam B k z := by rfl

theorem bottAffineChart_apply_mk (k : ∀ i : Fin h, Fin (B.fiberDim i + 1))
    {v : BottSphereSpace B} (hv : ∀ i, (v i).val (k i) ≠ 0) :
    bottAffineChart B k (mk v) = bottAffineCoordRaw B k (fun i j ↦ (v i).val j) :=
  bottAffineToFun_mk k hv

theorem bottAffineParam_mem_bottAffineOpen_iff (k l : ∀ i : Fin h, Fin (B.fiberDim i + 1))
    (z : BottModelSpace B) :
    bottAffineParam B k z ∈ bottAffineOpen B l ↔ ∀ i, insertRaw B k z i (l i) ≠ 0 := by
  rw [bottAffineParam, mk_mem_bottAffineOpen_iff]; refine forall_congr' fun i ↦ ?_
  change torusActionRaw B (fun m ↦ (normScale B (insertRaw B k z) m : ℂ))
      (insertRaw B k z) i (l i) ≠ 0 ↔ _
  have hns : ∀ m, (normScale B (insertRaw B k z) m : ℂ) ≠ 0 := fun m ↦
    Complex.ofReal_ne_zero.mpr (ne_of_gt (normScale_pos B (fun r ↦ ⟨k r, by simp⟩) m))
  have hmul_ne : (normScale B (insertRaw B k z) i : ℂ) *
      (∏ m : Fin h, (normScale B (insertRaw B k z) m : ℂ) ^ B.effExponent i (l i) m) ≠ 0 :=
    mul_ne_zero (hns i) (Finset.prod_ne_zero_iff.mpr fun m _ ↦ zpow_ne_zero _ (hns m))
  rw [torusActionRaw_def]; exact mul_ne_zero_iff_left hmul_ne

theorem bottAffineChart_transition (k l : ∀ i : Fin h, Fin (B.fiberDim i + 1))
    {z : BottModelSpace B} (hz : ∀ i, insertRaw B k z i (l i) ≠ 0) :
    bottAffineChart B l ((bottAffineChart B k).symm z) =
      bottAffineCoordRaw B l (insertRaw B k z) := by
  rw [bottAffineChart_symm_apply, bottAffineParam]
  have hmem := (bottAffineParam_mem_bottAffineOpen_iff k l z).mpr hz
  rw [bottAffineChart_apply_mk l ((mk_mem_bottAffineOpen_iff l _).mp hmem)]
  have hns : ∀ m, (normScale B (insertRaw B k z) m : ℂ) ≠ 0 := fun m ↦
    Complex.ofReal_ne_zero.mpr (ne_of_gt (normScale_pos B (fun r ↦ ⟨k r, by simp⟩) m))
  exact bottAffineCoordRaw_torusActionRaw B l hns _

/-- The standard holomorphic atlas on `GeneralizedBottManifold B`. -/
instance instChartedSpace : ChartedSpace (BottModelSpace B) (GeneralizedBottManifold B) where
  atlas := range (bottAffineChart B)
  chartAt p := bottAffineChart B (exists_mem_bottAffineOpen p).choose
  mem_chart_source p := by
    simpa only [bottAffineChart_source] using (exists_mem_bottAffineOpen p).choose_spec
  chart_mem_atlas _ := mem_range_self _

theorem mem_atlas_iff
    (e : OpenPartialHomeomorph (GeneralizedBottManifold B) (BottModelSpace B)) :
    e ∈ atlas (BottModelSpace B) (GeneralizedBottManifold B) ↔ ∃ k, bottAffineChart B k = e :=
  Iff.rfl

theorem contDiffOn_bottAffineChart_transition (k l : ∀ i : Fin h, Fin (B.fiberDim i + 1))
    (r : ℕ∞ω) : ContDiffOn ℂ r ((bottAffineChart B k).symm.trans (bottAffineChart B l))
      ((bottAffineChart B k).symm.trans (bottAffineChart B l)).source := by
  let s : Set (BottModelSpace B) := ((bottAffineChart B k).symm.trans (bottAffineChart B l)).source
  have hs : ∀ z ∈ s, ∀ i, insertRaw B k z i (l i) ≠ 0 := fun z hz ↦
    (bottAffineParam_mem_bottAffineOpen_iff k l z).mp <| by
      simpa only [s, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
        OpenPartialHomeomorph.symm_symm, bottAffineChart_target, univ_inter, mem_preimage,
        bottAffineChart_symm_apply, bottAffineChart_source] using hz
  have hins : ∀ i j, ContDiffOn ℂ r (fun z : BottModelSpace B ↦ insertRaw B k z i j) s :=
    fun i j ↦ ((contDiff_apply ℂ (fun _ : Fin (B.fiberDim i + 1) ↦ ℂ) j).comp
      ((contDiff_const.finInsertNth (F := fun _ ↦ ℂ) (k i) contDiff_id).comp
        (contDiff_apply ℂ _ i))).contDiffOn
  have hgc := contDiffOn_gaugeCoeff B l hins hs
  have hcoord : ContDiffOn ℂ r (fun z : BottModelSpace B ↦
      bottAffineCoordRaw B l (insertRaw B k z)) s :=
    contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr fun j ↦
      ((hgc i).mul (contDiffOn_prod fun m _ ↦
        (hgc m).zpow (Or.inl fun z hz ↦ gaugeCoeff_ne_zero B l (hs z hz) m))).mul
        (hins i ((l i).succAbove j))
  exact hcoord.congr fun z hz ↦ bottAffineChart_transition k l (hs z hz)

instance instIsManifold (r : ℕ∞ω) :
    IsManifold 𝓘(ℂ, BottModelSpace B) r (GeneralizedBottManifold B) := by
  apply isManifold_of_contDiffOn; intro e e' he he'
  obtain ⟨k, rfl⟩ := (mem_atlas_iff e).mp he; obtain ⟨l, rfl⟩ := (mem_atlas_iff e').mp he'
  simpa using contDiffOn_bottAffineChart_transition k l r

theorem contMDiffOn_bottAffineChart (k : ∀ i : Fin h, Fin (B.fiberDim i + 1)) (r : ℕ∞ω) :
    ContMDiffOn 𝓘(ℂ, BottModelSpace B) 𝓘(ℂ, BottModelSpace B) r
      (bottAffineChart B k) (bottAffineOpen B k) := by
  rw [← bottAffineChart_source k]
  exact contMDiffOn_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas ((mem_atlas_iff _).mpr ⟨k, rfl⟩))

theorem contMDiff_bottAffineChart_symm (k : ∀ i : Fin h, Fin (B.fiberDim i + 1)) (r : ℕ∞ω) :
    ContMDiff 𝓘(ℂ, BottModelSpace B) 𝓘(ℂ, BottModelSpace B) r (bottAffineChart B k).symm := by
  rw [← contMDiffOn_univ, ← bottAffineChart_target k]
  exact contMDiffOn_symm_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas ((mem_atlas_iff _).mpr ⟨k, rfl⟩))

end
end GeneralizedBottManifold

/-! ### Canonical torus actions on projective spaces and generalized Bott manifolds -/

/-- The standard $n$-torus $(S^1)^n$ acting on `TauCeti.ComplexProjectiveSpace n`. -/
abbrev ProjectiveTorus (n : ℕ) : Type := Fin n → Circle

/-- Sphere-level torus action fixing coordinate `0` and multiplying coordinate `r.succ` by `u r`. -/
noncomputable def projTorusSmulSphere {n : ℕ} (u : ProjectiveTorus n)
    (v : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 :=
  ⟨WithLp.toLp 2 (Fin.cases (v.val 0) fun r ↦ (u r : ℂ) * v.val r.succ), by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    have hv := mem_sphere_zero_iff_norm.mp v.property
    rw [EuclideanSpace.norm_eq] at hv; refine Eq.trans ?_ hv; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ Fin.cases (by simp) (fun r ↦ by simp [Circle.norm_coe]) j⟩

@[simp, grind =] lemma projTorusSmulSphere_apply_zero {n : ℕ} (u : ProjectiveTorus n)
    (v : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    (projTorusSmulSphere u v).val 0 = v.val 0 := by rfl

@[simp, grind =] lemma projTorusSmulSphere_apply_succ {n : ℕ} (u : ProjectiveTorus n)
    (v : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) (r : Fin n) :
    (projTorusSmulSphere u v).val r.succ = (u r : ℂ) * v.val r.succ := by rfl

private lemma projTorusSmulSphere_smul_comm {n : ℕ} (u : ProjectiveTorus n) (c : sphere (0 : ℂ) 1)
    (v : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    projTorusSmulSphere u (c • v) = c • projTorusSmulSphere u v := by
  apply Subtype.ext; ext j; refine Fin.cases rfl (fun r ↦ ?_) j
  change (u r : ℂ) * ((c : ℂ) * v.val r.succ) = (c : ℂ) * ((u r : ℂ) * v.val r.succ); ring

noncomputable instance instSMulProjectiveTorus {n : ℕ} :
    SMul (ProjectiveTorus n) (TauCeti.ComplexProjectiveSpace n) where
  smul u := TauCeti.ComplexProjectiveSpace.lift n
    (fun v ↦ TauCeti.ComplexProjectiveSpace.mk n (projTorusSmulSphere u v))
    fun c v ↦ by rw [projTorusSmulSphere_smul_comm, TauCeti.ComplexProjectiveSpace.mk_smul]

@[simp, grind =]
lemma projectiveTorus_smul_mk {n : ℕ} (u : ProjectiveTorus n)
    (v : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    u • TauCeti.ComplexProjectiveSpace.mk n v =
      TauCeti.ComplexProjectiveSpace.mk n (projTorusSmulSphere u v) :=
  TauCeti.ComplexProjectiveSpace.lift_mk n _ _ v

noncomputable instance instMulActionProjectiveTorus {n : ℕ} :
    MulAction (ProjectiveTorus n) (TauCeti.ComplexProjectiveSpace n) where
  one_smul p := by
    induction p using TauCeti.ComplexProjectiveSpace.inductionOn with
    | h v =>
      rw [projectiveTorus_smul_mk]; congr 1; apply Subtype.ext; ext j
      exact Fin.cases rfl (fun r ↦ by simp) j
  mul_smul u₁ u₂ p := by
    induction p using TauCeti.ComplexProjectiveSpace.inductionOn with
    | h v =>
      simp only [projectiveTorus_smul_mk]; congr 1; apply Subtype.ext; ext j
      exact Fin.cases rfl (fun r ↦ by simp [mul_assoc]) j

instance instContinuousSMulProjectiveTorus {n : ℕ} :
    ContinuousSMul (ProjectiveTorus n) (TauCeti.ComplexProjectiveSpace n) where
  continuous_smul := by
    have hq : IsQuotientMap (Prod.map (id : ProjectiveTorus n → _)
        (TauCeti.ComplexProjectiveSpace.mk n)) :=
      (IsOpenQuotientMap.id.prodMap
        (TauCeti.ComplexProjectiveSpace.isOpenQuotientMap_mk n)).isQuotientMap
    refine hq.continuous_iff.mpr ?_
    have hcomp : (fun p : ProjectiveTorus n × TauCeti.ComplexProjectiveSpace n ↦ p.1 • p.2) ∘
        Prod.map id (TauCeti.ComplexProjectiveSpace.mk n) =
        fun p ↦ TauCeti.ComplexProjectiveSpace.mk n (projTorusSmulSphere p.1 p.2) :=
      funext fun p ↦ projectiveTorus_smul_mk p.1 p.2
    rw [hcomp]
    refine (TauCeti.ComplexProjectiveSpace.continuous_mk n).comp (Continuous.subtype_mk ?_ _)
    refine (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) ↦ ℂ)).comp (continuous_pi fun j ↦ ?_)
    refine Fin.cases ?_ (fun r ↦ ?_) j
    · exact ((PiLp.continuous_apply 2 (fun _ ↦ ℂ) 0).comp
        continuous_subtypeVal).comp continuous_snd
    · exact (continuous_subtypeVal.comp ((continuous_apply r).comp continuous_fst)).mul
        (((PiLp.continuous_apply 2 (fun _ ↦ ℂ) r.succ).comp continuous_subtypeVal).comp
          continuous_snd)

/-- The canonical half-dimensional torus $\prod_{i=0}^{h-1} (S^1)^{n_i}$. -/
abbrev BottTorus {h : ℕ} (B : GeneralizedBottTower h) : Type :=
  ∀ i : Fin h, Fin (B.fiberDim i) → Circle

noncomputable instance instSMulBottTorus {h : ℕ} {B : GeneralizedBottTower h} :
    SMul (BottTorus B) (GeneralizedBottManifold B) where
  smul u := GeneralizedBottManifold.lift
    (fun v ↦ GeneralizedBottManifold.mk fun i ↦ projTorusSmulSphere (u i) (v i))
    fun c v ↦ by
      have hcomm : (fun i ↦ projTorusSmulSphere (u i) ((c • v) i)) =
          c • (fun i ↦ projTorusSmulSphere (u i) (v i)) := by
        funext i; apply Subtype.ext; ext j; refine Fin.cases rfl (fun r ↦ ?_) j
        change (u i r : ℂ) * ((B.gaugeFactor c i r.succ : ℂ) * (v i).val r.succ) =
          (B.gaugeFactor c i r.succ : ℂ) * ((u i r : ℂ) * (v i).val r.succ); ring
      rw [hcomm, GeneralizedBottManifold.mk_smul]

@[simp, grind =]
lemma bottTorus_smul_mk {h : ℕ} {B : GeneralizedBottTower h} (u : BottTorus B)
    (v : BottSphereSpace B) :
    u • GeneralizedBottManifold.mk v =
      GeneralizedBottManifold.mk (fun i ↦ projTorusSmulSphere (u i) (v i)) := by rfl

noncomputable instance instMulActionBottTorus {h : ℕ} {B : GeneralizedBottTower h} :
    MulAction (BottTorus B) (GeneralizedBottManifold B) where
  one_smul p := by
    induction p using GeneralizedBottManifold.inductionOn with
    | h v =>
      rw [bottTorus_smul_mk]; congr 1; funext i; apply Subtype.ext; ext j
      exact Fin.cases rfl (fun r ↦ by simp) j
  mul_smul u₁ u₂ p := by
    induction p using GeneralizedBottManifold.inductionOn with
    | h v =>
      simp only [bottTorus_smul_mk]; congr 1; funext i; apply Subtype.ext; ext j
      exact Fin.cases rfl (fun r ↦ by simp [mul_assoc]) j

instance instContinuousSMulBottTorus {h : ℕ} {B : GeneralizedBottTower h} :
    ContinuousSMul (BottTorus B) (GeneralizedBottManifold B) where
  continuous_smul := by
    have hq : IsQuotientMap (Prod.map (id : BottTorus B → _)
        (GeneralizedBottManifold.mk (B := B))) :=
      (IsOpenQuotientMap.id.prodMap GeneralizedBottManifold.isOpenQuotientMap_mk).isQuotientMap
    refine hq.continuous_iff.mpr ?_
    have hcomp : (fun p : BottTorus B × GeneralizedBottManifold B ↦ p.1 • p.2) ∘
        Prod.map id GeneralizedBottManifold.mk =
        fun p ↦ GeneralizedBottManifold.mk fun i ↦ projTorusSmulSphere (p.1 i) (p.2 i) := rfl
    rw [hcomp]
    refine GeneralizedBottManifold.continuous_mk.comp (continuous_pi fun i ↦
      Continuous.subtype_mk ?_ _)
    refine (PiLp.continuous_toLp 2 (fun _ ↦ ℂ)).comp (continuous_pi fun j ↦ ?_)
    refine Fin.cases ?_ (fun r ↦ ?_) j
    · exact ((PiLp.continuous_apply 2 (fun _ ↦ ℂ) 0).comp continuous_subtypeVal).comp
        ((continuous_apply i).comp continuous_snd)
    · exact (continuous_subtypeVal.comp ((continuous_apply r).comp
        ((continuous_apply i).comp continuous_fst))).mul
        (((PiLp.continuous_apply 2 (fun _ ↦ ℂ) r.succ).comp continuous_subtypeVal).comp
          ((continuous_apply i).comp continuous_snd))

noncomputable instance instPiProjectiveTorusSMul {ι : Type*} {n : ι → ℕ} :
    SMul (∀ i : ι, ProjectiveTorus (n i)) (∀ i : ι, TauCeti.ComplexProjectiveSpace (n i)) where
  smul g x i := g i • x i

@[simp, grind =] lemma piProjectiveTorusSmul_apply {ι : Type*} {n : ι → ℕ}
    (g : ∀ i : ι, ProjectiveTorus (n i)) (x : ∀ i : ι, TauCeti.ComplexProjectiveSpace (n i))
    (i : ι) : (g • x) i = g i • x i := by rfl

noncomputable instance instPiProjectiveTorusMulAction {ι : Type*} {n : ι → ℕ} :
    MulAction (∀ i : ι, ProjectiveTorus (n i))
      (∀ i : ι, TauCeti.ComplexProjectiveSpace (n i)) where
  one_smul x := funext fun i ↦ one_smul (ProjectiveTorus (n i)) (x i)
  mul_smul g₁ g₂ x := funext fun i ↦ mul_smul (g₁ i) (g₂ i) (x i)

instance instPiProjectiveTorusContinuousSMul {ι : Type*} {n : ι → ℕ} :
    ContinuousSMul (∀ i : ι, ProjectiveTorus (n i))
      (∀ i : ι, TauCeti.ComplexProjectiveSpace (n i)) where
  continuous_smul := continuous_pi fun i ↦
    ((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd)

/-! ### Weakly equivariant homeomorphisms and diffeomorphisms -/

/-- A weakly equivariant homeomorphism between spaces equipped with group actions. -/
structure WeakEquivariantHomeomorph (G H X Y : Type*) [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction G X] [MulAction H Y] where
  /-- The underlying homeomorphism between the topological spaces. -/
  toHomeomorph : X ≃ₜ Y
  /-- The intertwining continuous group isomorphism between the acting groups. -/
  groupEquiv : G ≃ₜ* H
  map_smul' : ∀ (g : G) (x : X), toHomeomorph (g • x) = groupEquiv g • toHomeomorph x

namespace WeakEquivariantHomeomorph
variable {G H K X Y Z : Type*} [Group G] [Group H] [Group K]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace K]
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [MulAction G X] [MulAction H Y] [MulAction K Z]

instance : CoeFun (WeakEquivariantHomeomorph G H X Y) (fun _ ↦ X → Y) := ⟨fun Φ ↦ Φ.toHomeomorph⟩

@[simp, grind =]
lemma map_smul (Φ : WeakEquivariantHomeomorph G H X Y) (g : G) (x : X) :
    Φ (g • x) = Φ.groupEquiv g • Φ x := Φ.map_smul' g x

variable (G X) in
/-- The identity weakly equivariant homeomorphism. -/
def refl : WeakEquivariantHomeomorph G G X X :=
  ⟨Homeomorph.refl X, ContinuousMulEquiv.refl G, fun _ _ ↦ rfl⟩

/-- The inverse of a weakly equivariant homeomorphism. -/
def symm (Φ : WeakEquivariantHomeomorph G H X Y) : WeakEquivariantHomeomorph H G Y X :=
  ⟨Φ.toHomeomorph.symm, Φ.groupEquiv.symm, fun h y ↦ Φ.toHomeomorph.injective <| by
    rw [Homeomorph.apply_symm_apply, Φ.map_smul', ContinuousMulEquiv.apply_symm_apply,
      Homeomorph.apply_symm_apply]⟩

/-- Composition of two weakly equivariant homeomorphisms. -/
def trans (Φ : WeakEquivariantHomeomorph G H X Y) (Ψ : WeakEquivariantHomeomorph H K Y Z) :
    WeakEquivariantHomeomorph G K X Z :=
  ⟨Φ.toHomeomorph.trans Ψ.toHomeomorph, Φ.groupEquiv.trans Ψ.groupEquiv, fun g x ↦ by
    simp only [Homeomorph.trans_apply, ContinuousMulEquiv.trans_apply, Φ.map_smul', Ψ.map_smul']⟩
end WeakEquivariantHomeomorph

/-- A weakly equivariant $C^\infty$ diffeomorphism (or biholomorphism when `𝕜 = ℂ`). -/
structure WeakEquivariantDiffeomorph (G H : Type*) [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E F H₁ H₂ : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace H₁] [TopologicalSpace H₂]
    (I : ModelWithCorners 𝕜 E H₁) (J : ModelWithCorners 𝕜 F H₂)
    (M N : Type*) [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace H₁ M] [ChartedSpace H₂ N] [MulAction G M] [MulAction H N] where
  /-- The underlying $C^\infty$ diffeomorphism (or biholomorphism) between the manifolds. -/
  toDiffeomorph : M ≃ₘ⟮I, J⟯ N
  /-- The intertwining continuous group isomorphism between the acting groups. -/
  groupEquiv : G ≃ₜ* H
  map_smul' : ∀ (g : G) (x : M), toDiffeomorph (g • x) = groupEquiv g • toDiffeomorph x

namespace WeakEquivariantDiffeomorph
variable {G H K : Type*} [Group G] [Group H] [Group K]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace K]
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F E' H₁ H₂ H₃ : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [TopologicalSpace H₁] [TopologicalSpace H₂] [TopologicalSpace H₃]
  {I : ModelWithCorners 𝕜 E H₁} {J : ModelWithCorners 𝕜 F H₂} {L : ModelWithCorners 𝕜 E' H₃}
  {M N P : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
  [ChartedSpace H₁ M] [ChartedSpace H₂ N] [ChartedSpace H₃ P]
  [MulAction G M] [MulAction H N] [MulAction K P]

instance : CoeFun (WeakEquivariantDiffeomorph G H I J M N) (fun _ ↦ M → N) :=
  ⟨fun Φ ↦ Φ.toDiffeomorph⟩

@[simp, grind =] lemma map_smul (Φ : WeakEquivariantDiffeomorph G H I J M N) (g : G) (x : M) :
    Φ (g • x) = Φ.groupEquiv g • Φ x := Φ.map_smul' g x

/-- Forget the smooth structure to obtain the underlying weakly equivariant homeomorphism. -/
def toWeakEquivariantHomeomorph (Φ : WeakEquivariantDiffeomorph G H I J M N) :
    WeakEquivariantHomeomorph G H M N := ⟨Φ.toDiffeomorph.toHomeomorph, Φ.groupEquiv, Φ.map_smul'⟩

variable (G I M) in
/-- The identity weakly equivariant diffeomorphism. -/
def refl : WeakEquivariantDiffeomorph G G I I M M :=
  ⟨Diffeomorph.refl I M ∞, ContinuousMulEquiv.refl G, fun _ _ ↦ rfl⟩

/-- The inverse of a weakly equivariant diffeomorphism. -/
def symm (Φ : WeakEquivariantDiffeomorph G H I J M N) :
    WeakEquivariantDiffeomorph H G J I N M :=
  ⟨Φ.toDiffeomorph.symm, Φ.groupEquiv.symm, fun h y ↦ Φ.toDiffeomorph.injective <| by
    change Φ.toDiffeomorph (Φ.toDiffeomorph.symm (h • y)) =
      Φ.toDiffeomorph (Φ.groupEquiv.symm h • Φ.toDiffeomorph.symm y)
    rw [Φ.toDiffeomorph.apply_symm_apply, Φ.map_smul', ContinuousMulEquiv.apply_symm_apply,
      Φ.toDiffeomorph.apply_symm_apply]⟩

/-- Composition of two weakly equivariant diffeomorphisms. -/
def trans (Φ : WeakEquivariantDiffeomorph G H I J M N)
    (Ψ : WeakEquivariantDiffeomorph H K J L N P) :
    WeakEquivariantDiffeomorph G K I L M P :=
  ⟨Φ.toDiffeomorph.trans Ψ.toDiffeomorph, Φ.groupEquiv.trans Ψ.groupEquiv, fun g x ↦ by
    simp only [Diffeomorph.coe_trans, Function.comp_apply, ContinuousMulEquiv.trans_apply,
      Φ.map_smul', Ψ.map_smul']⟩

/-- Restricting scalars of a weakly equivariant biholomorphism yields a weakly equivariant real
$C^\infty$ diffeomorphism. -/
def restrictScalars (𝕜₀ : Type*) [NontriviallyNormedField 𝕜₀] [NormedAlgebra 𝕜₀ 𝕜]
    [NormedSpace 𝕜₀ E] [IsScalarTower 𝕜₀ 𝕜 E] [NormedSpace 𝕜₀ F] [IsScalarTower 𝕜₀ 𝕜 F]
    [I.Boundaryless] [J.Boundaryless] (Φ : WeakEquivariantDiffeomorph G H I J M N) :
    WeakEquivariantDiffeomorph G H (I.restrictScalars 𝕜₀) (J.restrictScalars 𝕜₀) M N :=
  ⟨Φ.toDiffeomorph.restrictScalars 𝕜₀, Φ.groupEquiv, fun g x ↦ by
    simpa only [Diffeomorph.coe_restrictScalars] using Φ.map_smul' g x⟩
end WeakEquivariantDiffeomorph

/-! ### Trivial-tower and stage-permutation weakly equivariant biholomorphisms -/

section CanonicalDiffeomorphisms
variable {h : ℕ}

private lemma effExponent_trivial {n : Fin h → ℕ} {hn : ∀ i, 0 < n i} (i : Fin h)
    (j : Fin ((GeneralizedBottTower.trivialGeneralizedBottTower n hn).fiberDim i + 1))
    (l : Fin h) : (GeneralizedBottTower.trivialGeneralizedBottTower n hn).effExponent i j l = 0 :=
  Fin.cases rfl (fun _ ↦ rfl) j

private lemma gaugeFactor_trivial {n : Fin h → ℕ} {hn : ∀ i, 0 < n i} (c : BottGaugeTorus h)
    (i : Fin h) (j : Fin ((GeneralizedBottTower.trivialGeneralizedBottTower n hn).fiberDim i + 1)) :
    (GeneralizedBottTower.trivialGeneralizedBottTower n hn).gaugeFactor c i j = c i := by
  simp [GeneralizedBottTower.gaugeFactor_def, effExponent_trivial]

private lemma gaugeCoeff_trivial {n : Fin h → ℕ} {hn : ∀ i, 0 < n i}
    (k : ∀ i : Fin h, Fin ((GeneralizedBottTower.trivialGeneralizedBottTower n hn).fiberDim i + 1))
    (w : ∀ i : Fin h,
      Fin ((GeneralizedBottTower.trivialGeneralizedBottTower n hn).fiberDim i + 1) → ℂ)
    (i : Fin h) : GeneralizedBottManifold.gaugeCoeff
      (GeneralizedBottTower.trivialGeneralizedBottTower n hn) k w i = (w i (k i))⁻¹ := by
  rw [GeneralizedBottManifold.gaugeCoeff_unfold]; simp [effExponent_trivial]

private lemma trivialBott_equiv_spec {n : Fin h → ℕ} (hn : ∀ i, 0 < n i) :
    ∃ e : GeneralizedBottManifold (GeneralizedBottTower.trivialGeneralizedBottTower n hn) ≃
      (∀ i : Fin h, TauCeti.ComplexProjectiveSpace (n i)),
      (∀ v i, e (GeneralizedBottManifold.mk v) i = TauCeti.ComplexProjectiveSpace.mk (n i) (v i)) ∧
      (∀ (k : ∀ i : Fin h,
          Fin ((GeneralizedBottTower.trivialGeneralizedBottTower n hn).fiberDim i + 1)) (p),
        p ∈ GeneralizedBottManifold.bottAffineOpen _ k → ∀ (i : Fin h),
        e p i ∈ TauCeti.ComplexProjectiveSpace.affineOpen (k i) ∧
        TauCeti.ComplexProjectiveSpace.affineChart (k i) (e p i) =
          GeneralizedBottManifold.bottAffineChart _ k p i) := by
  let B₀ := GeneralizedBottTower.trivialGeneralizedBottTower n hn
  let toFun : GeneralizedBottManifold B₀ → ∀ i : Fin h, TauCeti.ComplexProjectiveSpace (n i) :=
    GeneralizedBottManifold.lift (fun v i ↦ TauCeti.ComplexProjectiveSpace.mk (n i) (v i))
      fun c v ↦ funext fun i ↦ by
        refine (TauCeti.ComplexProjectiveSpace.mk_eq_mk_iff (n i) _ _).mpr
          ⟨⟨(c i : ℂ), mem_sphere_zero_iff_norm.mpr (Circle.norm_coe (c i))⟩, Subtype.ext ?_⟩
        ext j; change (c i : ℂ) * (v i).val j = (B₀.gaugeFactor c i j : ℂ) * (v i).val j
        exact congr_arg (· * (v i).val j)
          (congr_arg (fun z : Circle ↦ (z : ℂ)) (gaugeFactor_trivial (hn := hn) c i j).symm)
  let invFun : (∀ i : Fin h, TauCeti.ComplexProjectiveSpace (n i)) → GeneralizedBottManifold B₀ :=
    fun q ↦ GeneralizedBottManifold.mk fun i ↦
      (TauCeti.ComplexProjectiveSpace.mk_surjective (n i) (q i)).choose
  have hleft : Function.LeftInverse invFun toFun := fun p ↦ by
    induction p using GeneralizedBottManifold.inductionOn with
    | h v =>
      have hspec : ∀ i, ∃ c : Circle,
          (⟨(c : ℂ), mem_sphere_zero_iff_norm.mpr (Circle.norm_coe c)⟩ : sphere (0 : ℂ) 1) •
            (v i : sphere (0 : EuclideanSpace ℂ (Fin (n i + 1))) 1) =
          (TauCeti.ComplexProjectiveSpace.mk_surjective (n i)
            (toFun (GeneralizedBottManifold.mk v) i)).choose := fun i ↦ by
        let u : sphere (0 : EuclideanSpace ℂ (Fin (n i + 1))) 1 :=
          (TauCeti.ComplexProjectiveSpace.mk_surjective (n i)
            (toFun (GeneralizedBottManifold.mk v) i)).choose
        have heq : TauCeti.ComplexProjectiveSpace.mk (n i) u =
            toFun (GeneralizedBottManifold.mk v) i :=
          (TauCeti.ComplexProjectiveSpace.mk_surjective (n i)
            (toFun (GeneralizedBottManifold.mk v) i)).choose_spec
        obtain ⟨c, hc⟩ := (TauCeti.ComplexProjectiveSpace.mk_eq_mk_iff (n i) _ _).mp heq.symm
        let c' : Circle := ⟨(c⁻¹ : sphere (0 : ℂ) 1).val, (c⁻¹ : sphere (0 : ℂ) 1).property⟩
        refine ⟨c', ?_⟩
        have hce : (⟨(c' : ℂ), mem_sphere_zero_iff_norm.mpr (Circle.norm_coe c')⟩ :
            sphere (0 : ℂ) 1) = c⁻¹ := Subtype.ext rfl
        have h1 : (⟨(c' : ℂ), mem_sphere_zero_iff_norm.mpr (Circle.norm_coe c')⟩ :
            sphere (0 : ℂ) 1) •
            (v i : sphere (0 : EuclideanSpace ℂ (Fin (n i + 1))) 1) = c⁻¹ • (c • u) := by
          rw [hce, ← hc]; rfl
        exact h1.trans (inv_smul_smul c u)
      choose c hc using hspec
      refine (GeneralizedBottManifold.mk_eq_mk_iff _ _).mpr ⟨c, funext fun i ↦ ?_⟩
      change (c • v) i = _; rw [← hc i]; apply Subtype.ext; ext j
      change (B₀.gaugeFactor c i j : ℂ) * (v i).val j = (c i : ℂ) * (v i).val j
      exact congr_arg (· * (v i).val j)
        (congr_arg (fun z : Circle ↦ (z : ℂ)) (gaugeFactor_trivial (hn := hn) c i j))
  have hright : Function.RightInverse invFun toFun := fun q ↦ funext fun i ↦
    (TauCeti.ComplexProjectiveSpace.mk_surjective (n i) (q i)).choose_spec
  refine ⟨⟨toFun, invFun, hleft, hright⟩, fun _ _ ↦ rfl, fun k p hp i ↦ ?_⟩
  induction p using GeneralizedBottManifold.inductionOn with
  | h v =>
    have hv := (GeneralizedBottManifold.mk_mem_bottAffineOpen_iff k v).mp hp
    refine ⟨(TauCeti.ComplexProjectiveSpace.mk_mem_affineOpen_iff (k i) (v i)).mpr (hv i), ?_⟩
    ext j; rw [GeneralizedBottManifold.bottAffineChart_apply_mk k hv]
    let ki : Fin (n i + 1) := k i
    let ji : Fin (n i) := j
    let vi : sphere (0 : EuclideanSpace ℂ (Fin (n i + 1))) 1 := v i
    have hch_lhs : TauCeti.ComplexProjectiveSpace.affineChart ki
        (TauCeti.ComplexProjectiveSpace.mk (n i) vi) ji = vi.val (ki.succAbove ji) / vi.val ki := by
      rw [TauCeti.ComplexProjectiveSpace.affineChart_apply,
        TauCeti.ComplexProjectiveSpace.ratio_mk]
    change TauCeti.ComplexProjectiveSpace.affineChart ki
        (TauCeti.ComplexProjectiveSpace.mk (n i) vi) ji = _
    rw [hch_lhs, GeneralizedBottManifold.bottAffineCoordRaw,
      GeneralizedBottManifold.torusActionRaw_def, gaugeCoeff_trivial]
    have hprod : ∏ l : Fin h, GeneralizedBottManifold.gaugeCoeff B₀ k (fun m t ↦ (v m).val t) l ^
        B₀.effExponent i ((k i).succAbove j) l = 1 :=
      Finset.prod_eq_one fun l _ ↦ by rw [effExponent_trivial, zpow_zero]
    rw [hprod, mul_one, div_eq_inv_mul]; rfl

/-- Canonical weakly equivariant biholomorphism between `GeneralizedBottManifold` of the trivial
tower and $\prod_{i=0}^{h-1} \mathbb{C}P^{n_i}$. -/
noncomputable def trivialBottWeakEquivariantDiffeomorph (n : Fin h → ℕ) (hn : ∀ i, 0 < n i) :
    WeakEquivariantDiffeomorph
      (BottTorus (GeneralizedBottTower.trivialGeneralizedBottTower n hn))
      (∀ i : Fin h, ProjectiveTorus (n i))
      𝓘(ℂ, BottModelSpace (GeneralizedBottTower.trivialGeneralizedBottTower n hn))
      (ModelWithCorners.pi fun i : Fin h ↦ 𝓘(ℂ, Fin (n i) → ℂ))
      (GeneralizedBottManifold (GeneralizedBottTower.trivialGeneralizedBottTower n hn))
      (∀ i : Fin h, TauCeti.ComplexProjectiveSpace (n i)) := by
  let B₀ := GeneralizedBottTower.trivialGeneralizedBottTower n hn
  let e := (trivialBott_equiv_spec hn).choose
  have he_mk := (trivialBott_equiv_spec hn).choose_spec.1
  have he_chart := (trivialBott_equiv_spec hn).choose_spec.2
  have hto_diff : ContMDiff 𝓘(ℂ, BottModelSpace B₀)
      (ModelWithCorners.pi fun i : Fin h ↦ 𝓘(ℂ, Fin (n i) → ℂ)) ∞ e := by
    rw [contMDiff_pi_iff]; intro i p
    obtain ⟨k, hk⟩ := GeneralizedBottManifold.exists_mem_bottAffineOpen p
    have hU := (GeneralizedBottManifold.isOpen_bottAffineOpen k).mem_nhds hk
    have heq : EqOn (fun q ↦ e q i)
        ((TauCeti.ComplexProjectiveSpace.affineChart (k i)).symm ∘
          (fun z : BottModelSpace B₀ ↦ z i) ∘
          GeneralizedBottManifold.bottAffineChart B₀ k)
        (GeneralizedBottManifold.bottAffineOpen B₀ k) := fun q hq ↦ by
      obtain ⟨hmem, hch⟩ := he_chart k q hq i
      rw [← TauCeti.ComplexProjectiveSpace.affineChart_source (k i)] at hmem
      change e q i = (TauCeti.ComplexProjectiveSpace.affineChart (k i)).symm
        (GeneralizedBottManifold.bottAffineChart B₀ k q i)
      rw [← hch, (TauCeti.ComplexProjectiveSpace.affineChart (k i)).left_inv hmem]
    have hcomp :=
      (TauCeti.ComplexProjectiveSpace.contMDiff_affineChart_symm (k i) ∞).comp_contMDiffOn <|
        (contDiff_apply ℂ _ i).contMDiff.comp_contMDiffOn
          (GeneralizedBottManifold.contMDiffOn_bottAffineChart k ∞)
    exact (hcomp.congr heq).contMDiffAt hU
  have hinv_diff : ContMDiff (ModelWithCorners.pi fun i : Fin h ↦ 𝓘(ℂ, Fin (n i) → ℂ))
      𝓘(ℂ, BottModelSpace B₀) ∞ e.symm := by
    intro q
    choose k hk using fun i ↦ TauCeti.ComplexProjectiveSpace.exists_mem_affineOpen (q i)
    let k' : ∀ i : Fin h, Fin (B₀.fiberDim i + 1) := k
    let V : Set (∀ i : Fin h, TauCeti.ComplexProjectiveSpace (n i)) :=
      Set.univ.pi fun i ↦ TauCeti.ComplexProjectiveSpace.affineOpen (k i)
    have hV : V ∈ 𝓝 q := (isOpen_set_pi finite_univ fun i _ ↦
      TauCeti.ComplexProjectiveSpace.isOpen_affineOpen (k i)).mem_nhds fun i _ ↦ hk i
    let toChart : (∀ i : Fin h, TauCeti.ComplexProjectiveSpace (n i)) → BottModelSpace B₀ :=
      fun y i ↦ TauCeti.ComplexProjectiveSpace.affineChart (k i) (y i)
    have heq : EqOn e.symm ((GeneralizedBottManifold.bottAffineChart B₀ k').symm ∘ toChart) V :=
      fun y hy ↦ by
        let z : BottModelSpace B₀ := toChart y
        apply e.injective; rw [Equiv.apply_symm_apply]; ext i
        have hsrc := (GeneralizedBottManifold.bottAffineChart B₀ k').map_target (mem_univ z)
        obtain ⟨hmem, hch⟩ := he_chart k' _ hsrc i
        rw [(GeneralizedBottManifold.bottAffineChart B₀ k').right_inv (mem_univ z)] at hch
        have hmem' : e ((GeneralizedBottManifold.bottAffineChart B₀ k').symm z) i ∈
            (TauCeti.ComplexProjectiveSpace.affineChart (k i)).source := by
          rwa [TauCeti.ComplexProjectiveSpace.affineChart_source]
        have hy' : y i ∈ (TauCeti.ComplexProjectiveSpace.affineChart (k i)).source := by
          rw [TauCeti.ComplexProjectiveSpace.affineChart_source]; exact hy i (mem_univ i)
        have hch' : TauCeti.ComplexProjectiveSpace.affineChart (k i)
            (e ((GeneralizedBottManifold.bottAffineChart B₀ k').symm z) i) =
            TauCeti.ComplexProjectiveSpace.affineChart (k i) (y i) := hch
        have hleft₁ := (TauCeti.ComplexProjectiveSpace.affineChart (k i)).left_inv hmem'
        have hleft₂ := (TauCeti.ComplexProjectiveSpace.affineChart (k i)).left_inv hy'
        change y i = e ((GeneralizedBottManifold.bottAffineChart B₀ k').symm z) i
        rw [← hleft₁, hch', hleft₂]
    have hcomp : ContMDiffOn (ModelWithCorners.pi fun i : Fin h ↦ 𝓘(ℂ, Fin (n i) → ℂ))
        𝓘(ℂ, BottModelSpace B₀) ∞
        ((GeneralizedBottManifold.bottAffineChart B₀ k').symm ∘ toChart) V :=
      (GeneralizedBottManifold.contMDiff_bottAffineChart_symm k' ∞).comp_contMDiffOn <|
        contMDiffOn_pi_module_iff.mpr fun i ↦
          (TauCeti.ComplexProjectiveSpace.contMDiffOn_affineChart (k i) ∞).comp
            (contMDiff_apply (Ii := fun j ↦ 𝓘(ℂ, Fin (n j) → ℂ)) (i := i)).contMDiffOn
            fun y hy ↦ hy i (mem_univ i)
    exact (hcomp.congr heq).contMDiffAt hV
  exact
    { toDiffeomorph := ⟨e, hto_diff, hinv_diff⟩
      groupEquiv := ContinuousMulEquiv.refl _
      map_smul' := fun u p ↦ by
        induction p using GeneralizedBottManifold.inductionOn with
        | h v =>
          ext i
          let u' : ∀ j : Fin h, ProjectiveTorus (n j) := u
          change e (u • GeneralizedBottManifold.mk v) i =
            u' i • e (GeneralizedBottManifold.mk v) i
          rw [bottTorus_smul_mk, he_mk, he_mk]
          exact (projectiveTorus_smul_mk (n := n i) (u' i) (v i)).symm }

private noncomputable def castSphereStage {m n : ℕ} (heq : m = n)
    (v : sphere (0 : EuclideanSpace ℂ (Fin (m + 1))) 1) :
    sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 :=
  ⟨WithLp.toLp 2 (fun j : Fin (n + 1) ↦ v.val (j.cast (congr_arg (· + 1) heq.symm))), by
    subst heq; simp⟩

private lemma apply_cast_eq {ι : Type*} {d : ι → ℕ} {α : Type*} (f : ∀ i, Fin (d i) → α)
    {i j : ι} (hij : i = j) (r : Fin (d i)) : f j (r.cast (congr_arg d hij)) = f i r := by
  subst hij; rfl

private lemma castSphereStage_eq {ι : Type*} {d : ι → ℕ}
    (v : ∀ i, sphere (0 : EuclideanSpace ℂ (Fin (d i + 1))) 1) {i j : ι} (hij : i = j) :
    castSphereStage (congr_arg d hij) (v i) = v j := by subst hij; apply Subtype.ext; ext k; rfl

private noncomputable def permuteSphereEquiv (B : GeneralizedBottTower h)
    (σ : Equiv.Perm (Fin h)) (hσ : B.IsAdmissibleStagePerm σ) :
    BottSphereSpace (B.permute σ hσ) ≃ BottSphereSpace B where
  toFun v i := castSphereStage (congr_arg B.fiberDim (Equiv.apply_symm_apply σ i)) (v (σ.symm i))
  invFun v i := v (σ i)
  left_inv v := funext fun i ↦ by
    change castSphereStage _ (v (σ.symm (σ i))) = v i
    exact castSphereStage_eq (d := fun m ↦ B.fiberDim (σ m)) v (Equiv.symm_apply_apply σ i)
  right_inv v := funext fun i ↦ castSphereStage_eq (d := B.fiberDim) v (Equiv.apply_symm_apply σ i)

private def permuteTorusEquiv (B : GeneralizedBottTower h) (σ : Equiv.Perm (Fin h))
    (hσ : B.IsAdmissibleStagePerm σ) : BottTorus (B.permute σ hσ) ≃ₜ* BottTorus B where
  toFun u i r := u (σ.symm i) (r.cast (congr_arg B.fiberDim (Equiv.apply_symm_apply σ i).symm))
  invFun u i := u (σ i)
  left_inv u := funext fun i ↦ funext fun r ↦
    apply_cast_eq (d := fun m ↦ B.fiberDim (σ m)) u (Equiv.symm_apply_apply σ i).symm r
  right_inv u := funext fun i ↦ funext fun r ↦
    apply_cast_eq (d := B.fiberDim) u (Equiv.apply_symm_apply σ i).symm r
  map_mul' _ _ := funext fun _ ↦ funext fun _ ↦ rfl
  continuous_toFun := continuous_pi fun i ↦ continuous_pi fun _ ↦
    (continuous_apply _).comp (continuous_apply (σ.symm i))
  continuous_invFun := continuous_pi fun i ↦ continuous_apply (σ i)

/-- An admissible stage permutation $\sigma$ induces a canonical weakly equivariant biholomorphism
$M(B^\sigma) \simeqₘ M(B)$ intertwining the torus actions via $\sigma$. -/
noncomputable def permuteWeakEquivariantDiffeomorph (B : GeneralizedBottTower h)
    (σ : Equiv.Perm (Fin h)) (hσ : B.IsAdmissibleStagePerm σ) :
    WeakEquivariantDiffeomorph (BottTorus (B.permute σ hσ)) (BottTorus B)
      𝓘(ℂ, BottModelSpace (B.permute σ hσ)) 𝓘(ℂ, BottModelSpace B)
      (GeneralizedBottManifold (B.permute σ hσ)) (GeneralizedBottManifold B) := by
  let B' := B.permute σ hσ
  have heff_perm : ∀ i (j : Fin (B'.fiberDim i + 1)) l,
      B'.effExponent i j l = B.effExponent (σ i) j (σ l) :=
    fun _ j _ ↦ Fin.cases rfl (fun _ ↦ rfl) j
  have hgauge_perm : ∀ (c : BottGaugeTorus h) (i : Fin h) (j : Fin (B'.fiberDim i + 1)),
      B'.gaugeFactor (fun k ↦ c (σ k)) i j = B.gaugeFactor c (σ i) j := fun c i j ↦ by
    unfold GeneralizedBottTower.gaugeFactor; congr 1
    exact (Finset.prod_congr rfl fun k _ ↦ by rw [heff_perm]).trans
      (Equiv.prod_comp σ fun k ↦ c k ^ B.effExponent (σ i) j k)
  let toB : GeneralizedBottManifold B' → GeneralizedBottManifold B :=
    GeneralizedBottManifold.lift
      (fun v ↦ GeneralizedBottManifold.mk (permuteSphereEquiv B σ hσ v))
      fun c v ↦ by
        refine (GeneralizedBottManifold.mk_eq_mk_iff _ _).mpr ⟨fun i ↦ c (σ.symm i), ?_⟩
        funext i; apply Subtype.ext; ext j
        let jc : Fin (B'.fiberDim (σ.symm i) + 1) :=
          j.cast (congr_arg (· + 1) (congr_arg B.fiberDim (Equiv.apply_symm_apply σ i).symm))
        change (B.gaugeFactor (fun m ↦ c (σ.symm m)) i j : ℂ) * (v (σ.symm i)).val jc =
          ((c • v) (σ.symm i)).val jc
        rw [gaugeSmul_apply]
        refine congr_arg (· * _) (congr_arg (fun z : Circle ↦ (z : ℂ)) ?_)
        have hcomp : (fun m ↦ c (σ.symm (σ m))) = c := funext fun m ↦ by simp
        have hgi := hgauge_perm (fun m ↦ c (σ.symm m)) (σ.symm i) jc
        rw [hcomp] at hgi
        exact (apply_cast_eq (d := fun m ↦ B.fiberDim m + 1)
          (fun m j' ↦ B.gaugeFactor (fun r ↦ c (σ.symm r)) m j')
          (Equiv.apply_symm_apply σ i).symm j).symm.trans hgi.symm
  let fromB : GeneralizedBottManifold B → GeneralizedBottManifold B' :=
    GeneralizedBottManifold.lift
      (fun v ↦ GeneralizedBottManifold.mk ((permuteSphereEquiv B σ hσ).symm v))
      fun c v ↦ by
        refine (GeneralizedBottManifold.mk_eq_mk_iff _ _).mpr ⟨fun i ↦ c (σ i), ?_⟩
        funext i; apply Subtype.ext; ext j
        change (B'.gaugeFactor (fun m ↦ c (σ m)) i j : ℂ) * (v (σ i)).val j =
          (B.gaugeFactor c (σ i) j : ℂ) * (v (σ i)).val j
        rw [hgauge_perm]
  let e : GeneralizedBottManifold B' ≃ GeneralizedBottManifold B :=
    { toFun := toB, invFun := fromB
      left_inv := fun p ↦ by
        induction p using GeneralizedBottManifold.inductionOn with
        | h v =>
          change GeneralizedBottManifold.mk
            ((permuteSphereEquiv B σ hσ).symm (permuteSphereEquiv B σ hσ v)) = _
          rw [Equiv.symm_apply_apply]
      right_inv := fun p ↦ by
        induction p using GeneralizedBottManifold.inductionOn with
        | h v =>
          change GeneralizedBottManifold.mk
            (permuteSphereEquiv B σ hσ ((permuteSphereEquiv B σ hσ).symm v)) = _
          rw [Equiv.apply_symm_apply] }
  have hgc_perm : ∀ (k : ∀ i : Fin h, Fin (B.fiberDim i + 1))
      (w : ∀ i : Fin h, Fin (B.fiberDim i + 1) → ℂ) (i : Fin h),
      GeneralizedBottManifold.gaugeCoeff B'
        (show ∀ m : Fin h, Fin (B'.fiberDim m + 1) from fun m ↦ k (σ m))
        (show ∀ m : Fin h, Fin (B'.fiberDim m + 1) → ℂ from fun m ↦ w (σ m)) i =
        GeneralizedBottManifold.gaugeCoeff B k w (σ i) := by
    intro k w
    let k' : ∀ m : Fin h, Fin (B'.fiberDim m + 1) := fun m ↦ k (σ m)
    let w' : ∀ m : Fin h, Fin (B'.fiberDim m + 1) → ℂ := fun m ↦ w (σ m)
    have haux : ∀ (m : ℕ) (hm : m < h),
        GeneralizedBottManifold.gaugeCoeff B' k' w' ⟨m, hm⟩ =
          GeneralizedBottManifold.gaugeCoeff B k w (σ ⟨m, hm⟩) := fun m ↦ by
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro hm; let i : Fin h := ⟨m, hm⟩
        rw [GeneralizedBottManifold.gaugeCoeff_unfold B' k' w' i,
          GeneralizedBottManifold.gaugeCoeff_unfold B k w (σ i)]
        congr 2
        refine (Finset.prod_congr rfl fun l _ ↦ ?_).trans
          (Equiv.prod_comp σ fun l ↦
            GeneralizedBottManifold.gaugeCoeff B k w l ^ B.effExponent (σ i) (k (σ i)) l)
        by_cases hlt : l.val < m
        · rw [heff_perm, ih l.val hlt l.isLt]
        · have h0 : B'.effExponent i (k' i) l = 0 :=
            B'.effExponent_eq_zero_of_ge i _ l (not_lt.mp hlt)
          have h0' : B.effExponent (σ i) (k (σ i)) (σ l) = 0 := (heff_perm i (k' i) l).symm.trans h0
          rw [h0, h0', zpow_zero, zpow_zero]
    exact fun i ↦ haux i.val i.isLt
  have hchart_from : ∀ (k : ∀ i : Fin h, Fin (B.fiberDim i + 1))
      (p : GeneralizedBottManifold B), p ∈ GeneralizedBottManifold.bottAffineOpen B k →
      let k' : ∀ m : Fin h, Fin (B'.fiberDim m + 1) := fun m ↦ k (σ m)
      e.symm p ∈ GeneralizedBottManifold.bottAffineOpen B' k' ∧
      ∀ i : Fin h, GeneralizedBottManifold.bottAffineChart B' k' (e.symm p) i =
        GeneralizedBottManifold.bottAffineChart B k p (σ i) := by
    intro k p hp; dsimp only
    let k' : ∀ m : Fin h, Fin (B'.fiberDim m + 1) := fun m ↦ k (σ m)
    induction p using GeneralizedBottManifold.inductionOn with
    | h v =>
      have hv := (GeneralizedBottManifold.mk_mem_bottAffineOpen_iff k v).mp hp
      have hv' : ∀ m, (((permuteSphereEquiv B σ hσ).symm v) m).val (k' m) ≠ 0 := fun m ↦ hv (σ m)
      refine ⟨(GeneralizedBottManifold.mk_mem_bottAffineOpen_iff k' _).mpr hv', fun i ↦ ?_⟩
      ext j
      change GeneralizedBottManifold.bottAffineChart B' k'
        (GeneralizedBottManifold.mk ((permuteSphereEquiv B σ hσ).symm v)) i j = _
      rw [GeneralizedBottManifold.bottAffineChart_apply_mk k' hv',
        GeneralizedBottManifold.bottAffineChart_apply_mk k hv]
      simp only [GeneralizedBottManifold.bottAffineCoordRaw,
        GeneralizedBottManifold.torusActionRaw_def]
      change GeneralizedBottManifold.gaugeCoeff B' k' (fun m ↦ (v (σ m)).val) i *
          (∏ l : Fin h, GeneralizedBottManifold.gaugeCoeff B' k' (fun m ↦ (v (σ m)).val) l ^
            B'.effExponent i ((k' i).succAbove j) l) * (v (σ i)).val ((k' i).succAbove j) = _
      have hprod : (∏ l : Fin h,
        GeneralizedBottManifold.gaugeCoeff B' k' (fun m ↦ (v (σ m)).val) l ^
            B'.effExponent i ((k' i).succAbove j) l) =
          ∏ l : Fin h, GeneralizedBottManifold.gaugeCoeff B k (fun m ↦ (v m).val) l ^
            B.effExponent (σ i) ((k (σ i)).succAbove j) l :=
        (Finset.prod_congr rfl fun l _ ↦ by
          rw [hgc_perm k (fun m ↦ (v m).val) l, heff_perm]; rfl).trans
          (Equiv.prod_comp σ fun l ↦
            GeneralizedBottManifold.gaugeCoeff B k (fun m ↦ (v m).val) l ^
              B.effExponent (σ i) ((k (σ i)).succAbove j) l)
      rw [hgc_perm k (fun m ↦ (v m).val) i, hprod]; rfl
  let pullModel : BottModelSpace B → BottModelSpace B' := fun z m ↦ z (σ m)
  have hinv_diff : ContMDiff 𝓘(ℂ, BottModelSpace B) 𝓘(ℂ, BottModelSpace B') ∞ e.symm := by
    intro p; obtain ⟨k, hk⟩ := GeneralizedBottManifold.exists_mem_bottAffineOpen p
    let k' : ∀ m : Fin h, Fin (B'.fiberDim m + 1) := fun m ↦ k (σ m)
    have hU := (GeneralizedBottManifold.isOpen_bottAffineOpen k).mem_nhds hk
    have heq : EqOn e.symm ((GeneralizedBottManifold.bottAffineChart B' k').symm ∘ pullModel ∘
        GeneralizedBottManifold.bottAffineChart B k) (GeneralizedBottManifold.bottAffineOpen B k) :=
      fun q hq ↦ by
        obtain ⟨hmem, hch⟩ := hchart_from k q hq
        have hfn : pullModel (GeneralizedBottManifold.bottAffineChart B k q) =
            GeneralizedBottManifold.bottAffineChart B' k' (e.symm q) := funext fun m ↦ (hch m).symm
        change e.symm q = (GeneralizedBottManifold.bottAffineChart B' k').symm
          (pullModel (GeneralizedBottManifold.bottAffineChart B k q))
        rw [hfn, (GeneralizedBottManifold.bottAffineChart B' k').left_inv hmem]
    have hlin : ContDiff ℂ ∞ pullModel := contDiff_pi.mpr fun m ↦ contDiff_apply ℂ _ (σ m)
    have hcomp :=
      (GeneralizedBottManifold.contMDiff_bottAffineChart_symm (B := B') k' ∞).comp_contMDiffOn <|
        hlin.contMDiff.comp_contMDiffOn (GeneralizedBottManifold.contMDiffOn_bottAffineChart k ∞)
    exact (hcomp.congr heq).contMDiffAt hU
  let permModel : BottModelSpace B' → BottModelSpace B := fun z i j ↦
    z (σ.symm i) (j.cast (congr_arg B.fiberDim (Equiv.apply_symm_apply σ i).symm))
  have hto_diff : ContMDiff 𝓘(ℂ, BottModelSpace B') 𝓘(ℂ, BottModelSpace B) ∞ e := by
    intro p; obtain ⟨k, hk⟩ := GeneralizedBottManifold.exists_mem_bottAffineOpen (e p)
    let k' : ∀ m : Fin h, Fin (B'.fiberDim m + 1) := fun m ↦ k (σ m)
    have hp_mem : p ∈ GeneralizedBottManifold.bottAffineOpen B' k' := by
      have := (hchart_from k (e p) hk).1; rwa [Equiv.symm_apply_apply] at this
    have hU' := (GeneralizedBottManifold.isOpen_bottAffineOpen k').mem_nhds hp_mem
    have heq : EqOn e ((GeneralizedBottManifold.bottAffineChart B k).symm ∘ permModel ∘
        GeneralizedBottManifold.bottAffineChart B' k')
        (GeneralizedBottManifold.bottAffineOpen B' k') := fun q hq ↦ by
      have heq_mem : e q ∈ GeneralizedBottManifold.bottAffineOpen B k := by
        induction q using GeneralizedBottManifold.inductionOn with
        | h v =>
          have hv' := (GeneralizedBottManifold.mk_mem_bottAffineOpen_iff k' v).mp hq
          change GeneralizedBottManifold.mk (permuteSphereEquiv B σ hσ v) ∈ _
          rw [GeneralizedBottManifold.mk_mem_bottAffineOpen_iff]; intro i
          let w : sphere (0 : EuclideanSpace ℂ (Fin (B.fiberDim (σ (σ.symm i)) + 1))) 1 :=
            v (σ.symm i)
          change w.val ((k i).cast (congr_arg (· + 1)
            (congr_arg B.fiberDim (Equiv.apply_symm_apply σ i).symm))) ≠ 0
          have hk_eq : ∀ {a b : Fin h} (hab : a = b),
              (k b).cast (congr_arg (· + 1) (congr_arg B.fiberDim hab.symm)) = k a := by
            rintro a _ rfl; rfl
          rw [hk_eq (Equiv.apply_symm_apply σ i)]; exact hv' (σ.symm i)
      obtain ⟨_, hch⟩ := hchart_from k (e q) heq_mem
      simp only [Function.comp_apply, Equiv.symm_apply_apply] at hch ⊢
      have hcoord : permModel (GeneralizedBottManifold.bottAffineChart B' k' q) =
          GeneralizedBottManifold.bottAffineChart B k (e q) := funext fun i ↦ funext fun j ↦ by
        simp only [permModel]
        rw [congr_fun (hch (σ.symm i))
          (j.cast (congr_arg B.fiberDim (Equiv.apply_symm_apply σ i).symm))]
        exact apply_cast_eq (d := B.fiberDim) (GeneralizedBottManifold.bottAffineChart B k (e q))
          (Equiv.apply_symm_apply σ i).symm j
      rw [hcoord, (GeneralizedBottManifold.bottAffineChart B k).left_inv heq_mem]
    have hlin : ContDiff ℂ ∞ permModel := contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun _ ↦
      (contDiff_apply ℂ _ _).comp (contDiff_apply ℂ _ (σ.symm i))
    have hcomp :=
      (GeneralizedBottManifold.contMDiff_bottAffineChart_symm (B := B) k ∞).comp_contMDiffOn <|
        hlin.contMDiff.comp_contMDiffOn
          (GeneralizedBottManifold.contMDiffOn_bottAffineChart (B := B') k' ∞)
    exact (hcomp.congr heq).contMDiffAt hU'
  exact
    { toDiffeomorph := ⟨e, hto_diff, hinv_diff⟩, groupEquiv := permuteTorusEquiv B σ hσ
      map_smul' := fun u p ↦ by
        induction p using GeneralizedBottManifold.inductionOn with
        | h v =>
          change toB (u • GeneralizedBottManifold.mk v) =
            permuteTorusEquiv B σ hσ u • toB (GeneralizedBottManifold.mk v)
          rw [bottTorus_smul_mk]; change GeneralizedBottManifold.mk _ = GeneralizedBottManifold.mk _
          congr 1; funext i; apply Subtype.ext; ext j
          change (projTorusSmulSphere (u (σ.symm i)) (v (σ.symm i))).val (j.cast (congr_arg (· + 1)
              (congr_arg B.fiberDim (Equiv.apply_symm_apply σ i).symm))) =
            (projTorusSmulSphere (permuteTorusEquiv B σ hσ u i)
              (castSphereStage (congr_arg B.fiberDim (Equiv.apply_symm_apply σ i))
                (v (σ.symm i)))).val j
          exact Fin.cases rfl (fun _ ↦ rfl) j }

end CanonicalDiffeomorphisms

/-! ### Non-vacuity witnesses -/

/-- The $2$-stage generalized Bott manifold `twoStageBottTower 1 1` is nontrivial. -/
theorem nontrivial_generalizedBottManifold_twoStage :
    Nontrivial (GeneralizedBottManifold
      (GeneralizedBottTower.twoStageBottTower 1 1 Nat.one_pos Nat.one_pos (fun _ ↦ 1))) := by
  let B := GeneralizedBottTower.twoStageBottTower 1 1 Nat.one_pos Nat.one_pos (fun _ ↦ 1)
  let v₀ : BottSphereSpace B := fun _ ↦ ⟨EuclideanSpace.single 0 1, by simp⟩
  let v₁ : BottSphereSpace B := fun i ↦
    ⟨EuclideanSpace.single ⟨1, by fin_cases i <;> decide⟩ 1, by simp⟩
  refine ⟨GeneralizedBottManifold.mk v₀, GeneralizedBottManifold.mk v₁, fun heq ↦ ?_⟩
  obtain ⟨c, hc⟩ := (GeneralizedBottManifold.mk_eq_mk_iff v₀ v₁).mp heq
  have h0 := congr_arg (fun u : BottSphereSpace B ↦ (u 0).val 0) hc; simp [v₀, v₁] at h0

end PaperLib.AlgebraicTopology
