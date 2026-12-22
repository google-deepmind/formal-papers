module

public import PaperLib.Analysis.CompletelyMonotone.Schoenberg
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import TauCeti.GroupTheory.HaagerupProperty.Basic
public import TauCeti.GroupTheory.PropertyT.Basic

import TauCeti.GroupTheory.PropertyT.KazhdanPair
import TauCeti.RepresentationTheory.Continuous.Unitary.PositiveDefinite

/-!
# Spaces with Walls with Betwixting, the Haagerup Property, and Kazhdan Rigidity

Haglund–Paulin–Robertson–Steger–Arzhantseva–Osajda spaces with walls with betwixting, open-halfspace
$\ell^2$-feature embeddings and $1$-cocycles, Schoenberg's Gaussian kernel criterion for
`TauCeti.HasHaagerupProperty`, Serre's Property $(\mathrm{FH})$ (with the Bruhat–Tits circumcenter
equivalence), and subgroup rigidity against Property $(\mathrm{FH})$ and Kazhdan's Property
$(\mathrm{T})$.

## Main declarations

* `Group.IsLinearIsometricCocycle`, `Group.IsProperCocycle`,
  `Group.hasHaagerupProperty_of_proper_cocycle`, `MulEquiv.hasHaagerupProperty_iff`,
  `Group.HasPropertyFH`, `Group.exists_fixedPoint_iff_isBounded_range`,
  `Group.hasPropertyFH_iff_isBounded_range`,
  `Group.finite_subgroup_of_proper_cocycle_of_hasPropertyFH`,
  `Group.finite_subgroup_of_hasHaagerupProperty_of_relativePropertyT_top`.
* `Wallspace.HalfspacePair`, `Wallspace.HalfspacePair.IsWall`,
  `Wallspace.HalfspacePair.IsGenuinePartition`, `Wallspace.HalfspacePair.openLeft`,
  `Wallspace.HalfspacePair.openRight`, `Wallspace.HalfspacePair.SeparatesPoints`,
  `Wallspace.HalfspacePair.BetwixtsPoint`, `Wallspace.IndexedWallspace`,
  `Wallspace.IndexedWallspace.IsWallspace`, `Wallspace.wallSeparationCount`,
  `Wallspace.wallOpenHalfspace`, `Wallspace.wallHalfspaceInd`, `Wallspace.wallDiffFun`,
  `Wallspace.finite_support_wallDiffFun`, `Wallspace.memℓp_wallDiffFun`, `Wallspace.wallFeatureVec`,
  `Wallspace.two_mul_wallSeparationCount_le_norm_sub_wallFeatureVec_sq`,
  `Wallspace.norm_sub_wallFeatureVec_sq_le`,
  `Wallspace.norm_sub_wallFeatureVec_sq_eq_of_not_betwixtsPoint`,
  `Wallspace.isConditionallyNegDef_wallSeparationCount`.
* `Wallspace.IsEquivariantWallspaceAction`, `Wallspace.wallLpRep`, `Wallspace.wallCocycle`,
  `Wallspace.isLinearIsometricCocycle_wallCocycle`, `Wallspace.IsWallProperAt`,
  `Wallspace.IsWallProperAction`, `Wallspace.isProperCocycle_wallCocycle`,
  `Wallspace.hasHaagerupProperty_of_wallProperAt`,
  `Wallspace.IsWallProperAction.hasHaagerupProperty`, `Wallspace.intCutWallspace`,
  `Wallspace.wallSeparationCount_intCutWallspace`,
  `Wallspace.isEquivariantWallspaceAction_multiplicative_int_intCutWallspace`,
  `Wallspace.isWallProperAction_multiplicative_int_intCutWallspace`,
  `Wallspace.norm_wallCocycle_intCutWallspace_sq`,
  `Wallspace.not_isWallProperAt_trivial_intCutWallspace`,
  `Wallspace.not_isWallProperAction_trivial_intCutWallspace`,
  `Wallspace.not_isEquivariantWallspaceAction_shift_trivIdx_intCutWallspace`,
  `Group.not_isLinearIsometricCocycle_sq_int`, `Group.not_isProperCocycle_zero_int`,
  `Wallspace.not_isWall_omittingZero_int`, `Wallspace.not_isGenuinePartition_overlapping_int`,
  `Wallspace.not_isWallspace_const_intCutWall`.
-/

@[expose] public section
open Filter Set Topology
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace Pointwise RealInnerProductSpace
/-! ### Linear-Isometric 1-Cocycles, Metric Properness, and Schoenberg's Haagerup Criterion -/

namespace Group
section LinearIsometricCocycle
variable {Γ E : Type*} [Group Γ] [SeminormedAddCommGroup E] [Module ℝ E]
/-- A map `c : Γ → E` is a **$1$-cocycle** for `π : Γ →* (E ≃ₗᵢ[ℝ] E)` if
`c (g * h) = π g (c h) + c g` for all `g, h : Γ`. -/
def IsLinearIsometricCocycle (π : Γ →* (E ≃ₗᵢ[ℝ] E)) (c : Γ → E) : Prop :=
  ∀ g h : Γ, c (g * h) = π g (c h) + c g

/-- Definitional unfolding of `Group.IsLinearIsometricCocycle`. -/
theorem isLinearIsometricCocycle_def (π : Γ →* (E ≃ₗᵢ[ℝ] E)) (c : Γ → E) :
    IsLinearIsometricCocycle π c = ∀ g h : Γ, c (g * h) = π g (c h) + c g := rfl

/-- Unfolding characterization of `Group.IsLinearIsometricCocycle`. -/
@[simp, grind =] theorem isLinearIsometricCocycle_iff {π : Γ →* (E ≃ₗᵢ[ℝ] E)} {c : Γ → E} :
    IsLinearIsometricCocycle π c ↔ ∀ g h : Γ, c (g * h) = π g (c h) + c g := Iff.rfl

/-- Every linear-isometric $1$-cocycle vanishes at `1`: `c 1 = 0`. -/
theorem IsLinearIsometricCocycle.map_one {π : Γ →* (E ≃ₗᵢ[ℝ] E)} {c : Γ → E}
    (hc : IsLinearIsometricCocycle π c) : c 1 = 0 := by
  have h := hc 1 1; rw [mul_one, show π 1 (c 1) = c 1 by rw [MonoidHom.map_one]; rfl] at h
  exact left_eq_add.mp h

/-- Relative displacement formula `c (g⁻¹ * h) = π g⁻¹ (c h - c g)` for a $1$-cocycle. -/
theorem IsLinearIsometricCocycle.apply_inv_mul {π : Γ →* (E ≃ₗᵢ[ℝ] E)} {c : Γ → E}
    (hc : IsLinearIsometricCocycle π c) (g h : Γ) : c (g⁻¹ * h) = π g⁻¹ (c h - c g) := by
  have h1 := hc g (g⁻¹ * h); rw [mul_inv_cancel_left] at h1
  have hcancel : π g⁻¹ (π g (c (g⁻¹ * h))) = c (g⁻¹ * h) := by
    change (π g⁻¹ * π g) (c (g⁻¹ * h)) = c (g⁻¹ * h)
    rw [← map_mul, inv_mul_cancel, MonoidHom.map_one]; rfl
  rw [← hcancel, eq_sub_of_add_eq h1.symm]

/-- Norm identity `‖c (g⁻¹ * h)‖ = ‖c g - c h‖` for a linear-isometric $1$-cocycle. -/
theorem IsLinearIsometricCocycle.norm_inv_mul {π : Γ →* (E ≃ₗᵢ[ℝ] E)} {c : Γ → E}
    (hc : IsLinearIsometricCocycle π c) (g h : Γ) : ‖c (g⁻¹ * h)‖ = ‖c g - c h‖ := by
  rw [hc.apply_inv_mul, LinearIsometryEquiv.norm_map, norm_sub_rev]

/-- Restriction of a linear-isometric $1$-cocycle along `f : H →* Γ`. -/
theorem IsLinearIsometricCocycle.comp_hom {H : Type*} [Group H] {π : Γ →* (E ≃ₗᵢ[ℝ] E)}
    {c : Γ → E} (hc : IsLinearIsometricCocycle π c) (f : H →* Γ) :
    IsLinearIsometricCocycle (π.comp f) (c ∘ f) := fun g h ↦ by
  simpa only [Function.comp_apply, map_mul, MonoidHom.comp_apply] using hc (f g) (f h)

/-- Every coboundary `g ↦ v - π g v` (`v : E`) is a linear-isometric $1$-cocycle. -/
theorem isLinearIsometricCocycle_sub_apply (π : Γ →* (E ≃ₗᵢ[ℝ] E)) (v : E) :
    IsLinearIsometricCocycle π (fun g ↦ v - π g v) := fun g h ↦ by
  dsimp only; have hmul : π (g * h) v = π g (π h v) := by rw [map_mul]; rfl
  rw [hmul, map_sub]; abel
end LinearIsometricCocycle
section ProperCocycle
/-- A map `c : Γ → E` is **metrically proper** if `{g : Γ | ‖c g‖ ≤ R}` is finite for all `R`. -/
def IsProperCocycle {Γ E : Type*} [SeminormedAddCommGroup E] (c : Γ → E) : Prop :=
  ∀ R : ℝ, {g : Γ | ‖c g‖ ≤ R}.Finite

/-- Definitional unfolding of `Group.IsProperCocycle`. -/
theorem isProperCocycle_def {Γ E : Type*} [SeminormedAddCommGroup E] (c : Γ → E) :
    IsProperCocycle c = ∀ R : ℝ, {g : Γ | ‖c g‖ ≤ R}.Finite := rfl

/-- Unfolding characterization of `Group.IsProperCocycle`. -/
@[simp, grind =] theorem isProperCocycle_iff {Γ E : Type*} [SeminormedAddCommGroup E] {c : Γ → E} :
    IsProperCocycle c ↔ ∀ R : ℝ, {g : Γ | ‖c g‖ ≤ R}.Finite := Iff.rfl

/-- Metric properness pulls back along any injective map `f : H → Γ`. -/
theorem IsProperCocycle.comp_injective {Γ H E : Type*} [SeminormedAddCommGroup E] {c : Γ → E}
    (hc : IsProperCocycle c) {f : H → Γ} (hf : Function.Injective f) :
    IsProperCocycle (c ∘ f) := fun R ↦ (hc R).preimage hf.injOn

/-- `[Nontrivial]` negative witness for `Group.IsLinearIsometricCocycle`: on `Multiplicative ℤ`
with the trivial representation on `ℝ`, `g ↦ (Multiplicative.toAdd g : ℝ) ^ 2` vanishes at `1` yet
fails the $1$-cocycle identity. -/
theorem not_isLinearIsometricCocycle_sq_int :
    ¬ IsLinearIsometricCocycle (1 : Multiplicative ℤ →* (ℝ ≃ₗᵢ[ℝ] ℝ))
      (fun g ↦ ((Multiplicative.toAdd g : ℤ) : ℝ) ^ 2) := by
  intro hc
  have h11 := hc (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
  change (((1 : ℤ) + 1 : ℤ) : ℝ) ^ 2 = ((1 : ℤ) : ℝ) ^ 2 + ((1 : ℤ) : ℝ) ^ 2 at h11
  norm_num at h11

/-- `[Nontrivial]` negative witness for `Group.IsProperCocycle`: the zero map on `Multiplicative ℤ`
into `ℝ` fails metric properness. -/
theorem not_isProperCocycle_zero_int :
    ¬ IsProperCocycle (fun _ : Multiplicative ℤ ↦ (0 : ℝ)) := by
  intro hprop
  have huniv : {g : Multiplicative ℤ | ‖(0 : ℝ)‖ ≤ (0 : ℝ)} = Set.univ := by ext g; simp
  exact Set.infinite_univ (huniv ▸ hprop 0)

/-- **Schoenberg's Theorem for Proper Cocycles**: if `Γ` admits a metrically proper $1$-cocycle into
a real inner product space `E`, then `Γ` has `TauCeti.HasHaagerupProperty`. -/
theorem hasHaagerupProperty_of_proper_cocycle {Γ E : Type*} [Group Γ] [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {π : Γ →* (E ≃ₗᵢ[ℝ] E)} {c : Γ → E}
    (hc : IsLinearIsometricCocycle π c) (hprop : IsProperCocycle c) :
    TauCeti.HasHaagerupProperty Γ := TauCeti.hasHaagerupProperty_iff.mpr fun F ε hε ↦ by
  have hnear : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ g ∈ F,
      ‖((Real.exp (-(t * ‖c g‖ ^ 2)) : ℝ) : ℂ) - 1‖ < ε := by
    refine (eventually_all_finset F).mpr fun g _ ↦ ?_
    have hc0 : Continuous (fun t : ℝ ↦ ((Real.exp (-(t * ‖c g‖ ^ 2)) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_neg.comp (continuous_id.mul continuous_const)))
    have hcont : Tendsto (fun t : ℝ ↦ ((Real.exp (-(t * ‖c g‖ ^ 2)) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 1) :=
      (hc0.tendsto' 0 1 (by simp)).mono_left nhdsWithin_le_nhds
    filter_upwards [hcont (Metric.ball_mem_nhds 1 hε)] with t ht
    rwa [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at ht
  obtain ⟨t, htF, ht_pos⟩ := (hnear.and eventually_mem_nhdsWithin).exists
  replace ht_pos : 0 < t := mem_Ioi.mp ht_pos
  refine ⟨fun g ↦ ((Real.exp (-(t * ‖c g‖ ^ 2)) : ℝ) : ℂ), ?_, by simp [hc.map_one], ?_, htF⟩
  · have hexp := (TauCeti.isConditionallyNegDef_norm_sub_sq.comp c).posSemidef_exp_of_pos ht_pos
    have heq : (Matrix.of fun g h : Γ ↦ ((Real.exp (-(t * ‖c (g⁻¹ * h)‖ ^ 2)) : ℝ) : ℂ)) =
        fun g h : Γ ↦ (Real.exp (-(t * ‖c g - c h‖ ^ 2)) : ℂ) := by
      ext g h; simp only [Matrix.of_apply, hc.norm_inv_mul]
    exact heq ▸ hexp
  · have hnorm_atTop : Tendsto (fun g : Γ ↦ t * ‖c g‖ ^ 2) cofinite atTop := by
      refine tendsto_atTop.mpr fun B ↦ eventually_cofinite.mpr ?_; by_cases hB : B ≤ 0
      · exact Set.finite_empty.subset fun g hg ↦ by
          linarith [mul_nonneg ht_pos.le (sq_nonneg ‖c g‖), Set.mem_ofPred.mp hg]
      · push Not at hB; refine (hprop (Real.sqrt (B / t))).subset fun g hg ↦ ?_
        have hlt : t * ‖c g‖ ^ 2 < B := not_le.mp (Set.mem_ofPred.mp hg)
        exact Real.le_sqrt_of_sq_le ((le_div_iff₀ ht_pos).mpr (by linarith))
    exact ((Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).comp
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)).comp hnorm_atTop
end ProperCocycle
end Group
/-- Cross-universe group-isomorphism invariance of `TauCeti.HasHaagerupProperty`. -/
theorem MulEquiv.hasHaagerupProperty_iff {Γ₁ Γ₂ : Type*} [Group Γ₁] [Group Γ₂] (e : Γ₁ ≃* Γ₂) :
    TauCeti.HasHaagerupProperty Γ₁ ↔ TauCeti.HasHaagerupProperty Γ₂ :=
  ⟨fun h₁ ↦ h₁.of_injective e.symm.toMonoidHom e.symm.injective,
   fun h₂ ↦ h₂.of_injective e.toMonoidHom e.injective⟩
/-! ### Spaces with Walls with Betwixting and Open-Halfspace Feature Embeddings -/

namespace Wallspace
section HalfspaceAndWalls
variable {X ι : Type*}
/-- An ordered pair `h = (left, right)` of subsets of `X` representing a candidate wall. -/
@[ext] structure HalfspacePair (X : Type*) where
  /-- The left closed halfspace $L \subseteq X$. -/
  left : Set X
  /-- The right closed halfspace $R \subseteq X$. -/
  right : Set X
namespace HalfspacePair
/-- Pointwise scalar action on both halfspaces of a `HalfspacePair`. -/
instance instSMul {Γ : Type*} [SMul Γ (Set X)] : SMul Γ (HalfspacePair X) where
  smul g h := ⟨g • h.left, g • h.right⟩

/-- Left halfspace of a scalar-translated `HalfspacePair`. -/
@[simp, grind =] theorem smul_left {Γ : Type*} [SMul Γ (Set X)] (g : Γ) (h : HalfspacePair X) :
    (g • h).left = g • h.left := rfl

/-- Right halfspace of a scalar-translated `HalfspacePair`. -/
@[simp, grind =] theorem smul_right {Γ : Type*} [SMul Γ (Set X)] (g : Γ) (h : HalfspacePair X) :
    (g • h).right = g • h.right := rfl

/-- Pointwise multiplicative action on `HalfspacePair`. -/
instance instMulAction {Γ : Type*} [Monoid Γ] [MulAction Γ (Set X)] : MulAction Γ (HalfspacePair X)
    where one_smul h := by ext <;> simp
          mul_smul g₁ g₂ h := by ext <;> simp [mul_smul]

/-- The open left halfspace $L^\circ = X \setminus R$ of a `HalfspacePair`. -/
def openLeft (h : HalfspacePair X) : Set X := h.rightᶜ

/-- Definitional unfolding of `Wallspace.HalfspacePair.openLeft`. -/
theorem openLeft_def (h : HalfspacePair X) : h.openLeft = h.rightᶜ := rfl

/-- Membership characterization for `Wallspace.HalfspacePair.openLeft`. -/
@[simp, grind =] theorem mem_openLeft_iff {h : HalfspacePair X} {x : X} :
    x ∈ h.openLeft ↔ x ∉ h.right := Iff.rfl

/-- The open right halfspace $R^\circ = X \setminus L$ of a `HalfspacePair`. -/
def openRight (h : HalfspacePair X) : Set X := h.leftᶜ

/-- Definitional unfolding of `Wallspace.HalfspacePair.openRight`. -/
theorem openRight_def (h : HalfspacePair X) : h.openRight = h.leftᶜ := rfl

/-- Membership characterization for `Wallspace.HalfspacePair.openRight`. -/
@[simp, grind =] theorem mem_openRight_iff {h : HalfspacePair X} {x : X} :
    x ∈ h.openRight ↔ x ∉ h.left := Iff.rfl

/-- Group action equivariance of `Wallspace.HalfspacePair.openLeft`. -/
@[simp] theorem smul_openLeft {Γ : Type*} [Group Γ] [MulAction Γ X] (g : Γ) (h : HalfspacePair X) :
    (g • h).openLeft = g • h.openLeft := by ext; simp [openLeft_def, mem_smul_set_iff_inv_smul_mem]

/-- Group action equivariance of `Wallspace.HalfspacePair.openRight`. -/
@[simp] theorem smul_openRight {Γ : Type*} [Group Γ] [MulAction Γ X] (g : Γ) (h : HalfspacePair X) :
    (g • h).openRight = g • h.openRight := by
  ext; simp [openRight_def, mem_smul_set_iff_inv_smul_mem]

/-- A halfspace pair `h = (L, R)` is a **wall** (allowing betwixting) if $L \cup R = X$. -/
def IsWall (h : HalfspacePair X) : Prop := h.left ∪ h.right = Set.univ

/-- Definitional unfolding of `Wallspace.HalfspacePair.IsWall`. -/
theorem isWall_def (h : HalfspacePair X) : h.IsWall = (h.left ∪ h.right = Set.univ) := rfl

/-- Unfolding characterization of `Wallspace.HalfspacePair.IsWall`. -/
@[simp, grind =] theorem isWall_iff {h : HalfspacePair X} :
    h.IsWall ↔ h.left ∪ h.right = Set.univ := Iff.rfl

/-- In a wall, every point of `X` belongs to `left` or `right`. -/
theorem IsWall.mem_left_or_right {h : HalfspacePair X} (hw : h.IsWall) (x : X) :
    x ∈ h.left ∨ x ∈ h.right := (Set.mem_union _ _ _).mp (hw.symm ▸ Set.mem_univ x)

/-- `h = (L, R)` is a **genuine partition** if $L \cup R = X$ and $L \cap R = \emptyset$. -/
def IsGenuinePartition (h : HalfspacePair X) : Prop :=
  h.left ∪ h.right = Set.univ ∧ Disjoint h.left h.right

/-- Definitional unfolding of `Wallspace.HalfspacePair.IsGenuinePartition`. -/
theorem isGenuinePartition_def (h : HalfspacePair X) :
    h.IsGenuinePartition = (h.left ∪ h.right = Set.univ ∧ Disjoint h.left h.right) := rfl

/-- Unfolding characterization of `Wallspace.HalfspacePair.IsGenuinePartition`. -/
@[simp, grind =] theorem isGenuinePartition_iff {h : HalfspacePair X} :
    h.IsGenuinePartition ↔ h.left ∪ h.right = Set.univ ∧ Disjoint h.left h.right := Iff.rfl

/-- Every genuine partition is a wall. -/
theorem IsGenuinePartition.isWall {h : HalfspacePair X} (hp : h.IsGenuinePartition) : h.IsWall :=
  hp.1

/-- `h` **separates** `x` and `y` if one lies in `openLeft` and the other in `openRight`. -/
def SeparatesPoints (h : HalfspacePair X) (x y : X) : Prop :=
  (x ∈ h.openLeft ∧ y ∈ h.openRight) ∨ (x ∈ h.openRight ∧ y ∈ h.openLeft)

/-- Definitional unfolding of `Wallspace.HalfspacePair.SeparatesPoints`. -/
theorem separatesPoints_def (h : HalfspacePair X) (x y : X) : h.SeparatesPoints x y =
    ((x ∈ h.openLeft ∧ y ∈ h.openRight) ∨ (x ∈ h.openRight ∧ y ∈ h.openLeft)) := rfl

/-- Unfolding characterization of `Wallspace.HalfspacePair.SeparatesPoints`. -/
@[simp, grind =] theorem separatesPoints_iff {h : HalfspacePair X} {x y : X} :
    h.SeparatesPoints x y ↔
      (x ∈ h.openLeft ∧ y ∈ h.openRight) ∨ (x ∈ h.openRight ∧ y ∈ h.openLeft) := Iff.rfl

/-- Symmetry of `HalfspacePair.SeparatesPoints`. -/
theorem SeparatesPoints.symm {h : HalfspacePair X} {x y : X} (hs : h.SeparatesPoints x y) :
    h.SeparatesPoints y x :=
  hs.elim (fun ⟨hx, hy⟩ ↦ Or.inr ⟨hy, hx⟩) (fun ⟨hx, hy⟩ ↦ Or.inl ⟨hy, hx⟩)

/-- No wall separates a point from itself. -/
theorem IsWall.not_separatesPoints_self {h : HalfspacePair X} (hw : h.IsWall) (x : X) :
    ¬ h.SeparatesPoints x x := by
  rintro (⟨hxL, hxR⟩ | ⟨hxR, hxL⟩) <;> exact (hw.mem_left_or_right x).elim hxR hxL

/-- A halfspace pair `h` **betwixts** `x` if `x ∈ h.left` and `x ∈ h.right`. -/
def BetwixtsPoint (h : HalfspacePair X) (x : X) : Prop := x ∈ h.left ∧ x ∈ h.right

/-- Definitional unfolding of `Wallspace.HalfspacePair.BetwixtsPoint`. -/
theorem betwixtsPoint_def (h : HalfspacePair X) (x : X) :
    h.BetwixtsPoint x = (x ∈ h.left ∧ x ∈ h.right) := rfl

/-- Unfolding characterization of `Wallspace.HalfspacePair.BetwixtsPoint`. -/
@[simp, grind =] theorem betwixtsPoint_iff {h : HalfspacePair X} {x : X} :
    h.BetwixtsPoint x ↔ x ∈ h.left ∧ x ∈ h.right := Iff.rfl

/-- A genuine partition never betwixts any point. -/
theorem IsGenuinePartition.not_betwixtsPoint {h : HalfspacePair X} (hp : h.IsGenuinePartition)
    (x : X) : ¬ h.BetwixtsPoint x := fun ⟨hxL, hxR⟩ ↦ Set.disjoint_left.mp hp.2 hxL hxR
end HalfspacePair
/-- An indexed family `wall : ι → HalfspacePair X` of candidate walls on `X`. -/
@[ext] structure IndexedWallspace (X ι : Type*) where
  /-- The halfspace pair assigned to each wall index `i : ι`. -/
  wall : ι → HalfspacePair X
namespace IndexedWallspace
/-- `W : IndexedWallspace X ι` is a **wallspace with betwixting** if every `W.wall i` is a wall,
finitely many walls separate any `x, y : X`, and finitely many walls betwixt any `x : X`. -/
def IsWallspace (W : IndexedWallspace X ι) : Prop :=
  (∀ i : ι, (W.wall i).IsWall) ∧ (∀ x y : X, {i : ι | (W.wall i).SeparatesPoints x y}.Finite) ∧
    (∀ x : X, {i : ι | (W.wall i).BetwixtsPoint x}.Finite)

/-- Definitional unfolding of `Wallspace.IndexedWallspace.IsWallspace`. -/
theorem isWallspace_def (W : IndexedWallspace X ι) : W.IsWallspace =
    ((∀ i : ι, (W.wall i).IsWall) ∧ (∀ x y : X, {i : ι | (W.wall i).SeparatesPoints x y}.Finite) ∧
      (∀ x : X, {i : ι | (W.wall i).BetwixtsPoint x}.Finite)) := rfl

/-- Unfolding characterization of `Wallspace.IndexedWallspace.IsWallspace`. -/
@[simp, grind =] theorem isWallspace_iff {W : IndexedWallspace X ι} : W.IsWallspace ↔
    (∀ i : ι, (W.wall i).IsWall) ∧ (∀ x y : X, {i : ι | (W.wall i).SeparatesPoints x y}.Finite) ∧
      (∀ x : X, {i : ι | (W.wall i).BetwixtsPoint x}.Finite) := Iff.rfl

/-- Every indexed pair in a wallspace with betwixting is a wall. -/
theorem IsWallspace.isWall {W : IndexedWallspace X ι} (hW : W.IsWallspace) (i : ι) :
    (W.wall i).IsWall := hW.1 i

/-- Finiteness of separating walls in a wallspace with betwixting. -/
theorem IsWallspace.finite_separatesPoints {W : IndexedWallspace X ι} (hW : W.IsWallspace)
    (x y : X) : {i : ι | (W.wall i).SeparatesPoints x y}.Finite := hW.2.1 x y

/-- Finiteness of betwixting walls in a wallspace with betwixting. -/
theorem IsWallspace.finite_betwixtsPoint {W : IndexedWallspace X ι} (hW : W.IsWallspace) (x : X) :
    {i : ι | (W.wall i).BetwixtsPoint x}.Finite := hW.2.2 x
end IndexedWallspace
/-- Number $\#_W(x, y) \in \mathbb{N}$ of walls in `W` separating `x` and `y`. -/
noncomputable def wallSeparationCount (W : IndexedWallspace X ι) (x y : X) : ℕ :=
  {i : ι | (W.wall i).SeparatesPoints x y}.ncard

/-- Definitional unfolding of `Wallspace.wallSeparationCount`. -/
theorem wallSeparationCount_def (W : IndexedWallspace X ι) (x y : X) :
    wallSeparationCount W x y = {i : ι | (W.wall i).SeparatesPoints x y}.ncard := rfl

/-- Symmetry $\#_W(x, y) = \#_W(y, x)$ of the wall separation count. -/
theorem wallSeparationCount_comm (W : IndexedWallspace X ι) (x y : X) :
    wallSeparationCount W x y = wallSeparationCount W y x := by
  have heq : {i : ι | (W.wall i).SeparatesPoints x y} =
      {i : ι | (W.wall i).SeparatesPoints y x} :=
    Set.ext fun _ ↦ ⟨HalfspacePair.SeparatesPoints.symm, HalfspacePair.SeparatesPoints.symm⟩
  rw [wallSeparationCount_def, wallSeparationCount_def, heq]

/-- Vanishing $\#_W(x, x) = 0$ on the diagonal in any wallspace with betwixting. -/
theorem wallSeparationCount_self {W : IndexedWallspace X ι} (hW : W.IsWallspace) (x : X) :
    wallSeparationCount W x x = 0 := by
  have hemp : {i : ι | (W.wall i).SeparatesPoints x x} = ∅ :=
    Set.eq_empty_of_forall_notMem fun i ↦ (hW.isWall i).not_separatesPoints_self x
  rw [wallSeparationCount_def, hemp, Set.ncard_empty]

/-- Oriented open halfspace $U_W(i, b) \subseteq X$ associated to `p = (i, b) : ι × Bool`. -/
def wallOpenHalfspace (W : IndexedWallspace X ι) (p : ι × Bool) : Set X :=
  if p.2 then (W.wall p.1).openLeft else (W.wall p.1).openRight

/-- Definitional unfolding of `Wallspace.wallOpenHalfspace`. -/
theorem wallOpenHalfspace_def (W : IndexedWallspace X ι) : wallOpenHalfspace W =
    fun p ↦ if p.2 then (W.wall p.1).openLeft else (W.wall p.1).openRight := rfl

/-- Evaluation of `Wallspace.wallOpenHalfspace` on an oriented wall index `p`. -/
@[simp, grind =] theorem wallOpenHalfspace_apply (W : IndexedWallspace X ι) (p : ι × Bool) :
    wallOpenHalfspace W p = if p.2 then (W.wall p.1).openLeft else (W.wall p.1).openRight := rfl

/-- Real-valued open-halfspace indicator $\mathbf{1}_{U_W(p)}(x) \in \{0, 1\}$. -/
noncomputable def wallHalfspaceInd (W : IndexedWallspace X ι) (p : ι × Bool) (x : X) : ℝ :=
  (wallOpenHalfspace W p).indicator (fun _ ↦ 1) x

/-- Definitional unfolding of `Wallspace.wallHalfspaceInd`. -/
theorem wallHalfspaceInd_def (W : IndexedWallspace X ι) :
    wallHalfspaceInd W = fun p x ↦ (wallOpenHalfspace W p).indicator (fun _ ↦ 1) x := rfl

/-- Evaluation of `Wallspace.wallHalfspaceInd` on an oriented wall index `p` and point `x`. -/
@[simp, grind =] theorem wallHalfspaceInd_apply (W : IndexedWallspace X ι) (p : ι × Bool) (x : X) :
    wallHalfspaceInd W p x = (wallOpenHalfspace W p).indicator (fun _ ↦ 1) x := rfl

/-- Difference profile $p \mapsto \mathbf{1}_{U_W(p)}(x) - \mathbf{1}_{U_W(p)}(x_0)$ at `x₀`. -/
noncomputable def wallDiffFun (W : IndexedWallspace X ι) (x₀ x : X) (p : ι × Bool) : ℝ :=
  wallHalfspaceInd W p x - wallHalfspaceInd W p x₀

/-- Definitional unfolding of `Wallspace.wallDiffFun`. -/
theorem wallDiffFun_def (W : IndexedWallspace X ι) (x₀ x : X) :
    wallDiffFun W x₀ x = fun p ↦ wallHalfspaceInd W p x - wallHalfspaceInd W p x₀ := rfl

/-- Evaluation of `Wallspace.wallDiffFun` at an oriented wall index `p`. -/
@[simp, grind =] theorem wallDiffFun_apply (W : IndexedWallspace X ι) (x₀ x : X) (p : ι × Bool) :
    wallDiffFun W x₀ x p = wallHalfspaceInd W p x - wallHalfspaceInd W p x₀ := rfl

private noncomputable def wallFiberSqSum (W : IndexedWallspace X ι) (x y : X) (i : ι) : ℝ :=
  (wallHalfspaceInd W (i, true) x - wallHalfspaceInd W (i, true) y) ^ 2 +
    (wallHalfspaceInd W (i, false) x - wallHalfspaceInd W (i, false) y) ^ 2

private lemma wallFiberSqSum_props {W : IndexedWallspace X ι} {i : ι} (hw : (W.wall i).IsWall)
    (x y : X) : 0 ≤ wallFiberSqSum W x y i ∧ ((W.wall i).SeparatesPoints x y →
      ¬ (W.wall i).BetwixtsPoint x ∧ ¬ (W.wall i).BetwixtsPoint y ∧ wallFiberSqSum W x y i = 2) ∧
    (¬ (W.wall i).SeparatesPoints x y → wallFiberSqSum W x y i ≤ 1) ∧
    (¬ (W.wall i).SeparatesPoints x y → ¬ (W.wall i).BetwixtsPoint x →
      ¬ (W.wall i).BetwixtsPoint y → ∀ b : Bool,
        wallHalfspaceInd W (i, b) x - wallHalfspaceInd W (i, b) y = 0) := by
  classical
  have hx := hw.mem_left_or_right x; have hy := hw.mem_left_or_right y
  dsimp only [wallFiberSqSum, wallHalfspaceInd_apply, wallOpenHalfspace_apply,
    HalfspacePair.separatesPoints_iff, HalfspacePair.betwixtsPoint_iff,
    HalfspacePair.mem_openLeft_iff, HalfspacePair.mem_openRight_iff, Set.indicator_apply]
  by_cases hxL : x ∈ (W.wall i).left <;> by_cases hxR : x ∈ (W.wall i).right <;>
  by_cases hyL : y ∈ (W.wall i).left <;> by_cases hyR : y ∈ (W.wall i).right <;>
    simp_all [Bool.forall_bool, one_add_one_eq_two]

/-- In a wallspace with betwixting, `Wallspace.wallDiffFun` has finite support in `ι × Bool`. -/
theorem finite_support_wallDiffFun {W : IndexedWallspace X ι} (hW : W.IsWallspace) (x₀ x : X) :
    (Function.support (wallDiffFun W x₀ x)).Finite := by
  refine (((hW.finite_separatesPoints x x₀).union
      ((hW.finite_betwixtsPoint x).union (hW.finite_betwixtsPoint x₀))).prod
      finite_univ).subset fun ⟨i, b⟩ hp ↦ ⟨?_, trivial⟩
  by_contra hnot; simp only [Set.mem_union, Set.mem_ofPred, not_or] at hnot
  exact hp ((wallFiberSqSum_props (hW.isWall i) x x₀).2.2.2 hnot.1 hnot.2.1 hnot.2.2 b)

/-- In a wallspace with betwixting, `Wallspace.wallDiffFun` satisfies `Memℓp · 2`. -/
theorem memℓp_wallDiffFun {W : IndexedWallspace X ι} (hW : W.IsWallspace) (x₀ x : X) :
    Memℓp (wallDiffFun W x₀ x) 2 := by
  classical
  refine memℓp_gen (summable_of_ne_finset_zero (s := (finite_support_wallDiffFun hW x₀ x).toFinset)
    fun p hp ↦ ?_)
  rw [show wallDiffFun W x₀ x p = 0 by
    by_contra h; exact hp ((finite_support_wallDiffFun hW x₀ x).mem_toFinset.mpr h),
    norm_zero, Real.zero_rpow (by norm_num)]

/-- Open-halfspace feature vector
$\Phi_{W, x_0}(x) \in \ell^2(\iota \times \mathrm{Bool}; \mathbb{R})$. -/
noncomputable def wallFeatureVec {W : IndexedWallspace X ι} (hW : W.IsWallspace) (x₀ x : X) :
    lp (fun _ : ι × Bool ↦ ℝ) 2 := ⟨wallDiffFun W x₀ x, memℓp_wallDiffFun hW x₀ x⟩

/-- Definitional unfolding of `Wallspace.wallFeatureVec`. -/
theorem wallFeatureVec_def {W : IndexedWallspace X ι} (hW : W.IsWallspace) (x₀ x : X) :
    wallFeatureVec hW x₀ x = ⟨wallDiffFun W x₀ x, memℓp_wallDiffFun hW x₀ x⟩ := rfl

/-- Coordinate evaluation of `Wallspace.wallFeatureVec` at an oriented wall index `p`. -/
@[simp, grind =] theorem wallFeatureVec_apply {W : IndexedWallspace X ι} (hW : W.IsWallspace)
    (x₀ x : X) (p : ι × Bool) : (wallFeatureVec hW x₀ x : ι × Bool → ℝ) p = wallDiffFun W x₀ x p :=
  rfl

/-- The feature vector anchored at `x₀` vanishes at `x₀`. -/
@[simp, grind =] theorem wallFeatureVec_self {W : IndexedWallspace X ι} (hW : W.IsWallspace)
    (x₀ : X) : wallFeatureVec hW x₀ x₀ = 0 := by ext p; simp

private lemma norm_sub_wallFeatureVec_sq_eq_sum {W : IndexedWallspace X ι} [DecidableEq ι]
    (hW : W.IsWallspace) (x₀ x y : X) : ‖wallFeatureVec hW x₀ x - wallFeatureVec hW x₀ y‖ ^ 2 =
      ∑ i ∈ (hW.finite_separatesPoints x y).toFinset ∪
          ((hW.finite_betwixtsPoint x).toFinset ∪ (hW.finite_betwixtsPoint y).toFinset),
        wallFiberSqSum W x y i := by
  let F : Finset ι := (hW.finite_separatesPoints x y).toFinset ∪
    ((hW.finite_betwixtsPoint x).toFinset ∪ (hW.finite_betwixtsPoint y).toFinset)
  let u := wallFeatureVec hW x₀ x - wallFeatureVec hW x₀ y
  have hu (p : ι × Bool) : (u : ι × Bool → ℝ) p = wallHalfspaceInd W p x - wallHalfspaceInd W p y :=
    by change wallDiffFun W x₀ x p - wallDiffFun W x₀ y p = _; simp only [wallDiffFun_apply]; ring
  have hnorm_sq : ‖u‖ ^ 2 = ∑' p : ι × Bool, ((u : ι × Bool → ℝ) p) ^ 2 := by
    have hrpow := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) u
    rw [(by norm_num : (2 : ℝ≥0∞).toReal = 2), Real.rpow_two] at hrpow
    exact hrpow.trans (tsum_congr fun p ↦ by rw [Real.rpow_two, Real.norm_eq_abs, sq_abs])
  have hzero_out : ∀ p : ι × Bool, p ∉ F ×ˢ (Finset.univ : Finset Bool) →
      ((u : ι × Bool → ℝ) p) ^ 2 = 0 := by
    rintro ⟨i, b⟩ hp
    have hiF : i ∉ F := fun hi ↦ hp (Finset.mem_product.mpr ⟨hi, Finset.mem_univ b⟩)
    simp only [F, Finset.mem_union, Set.Finite.mem_toFinset, not_or] at hiF
    rw [hu, (wallFiberSqSum_props (hW.isWall i) x y).2.2.2 hiF.1 hiF.2.1 hiF.2.2 b,
      zero_pow two_ne_zero]
  rw [hnorm_sq, tsum_eq_sum hzero_out, Finset.sum_product]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Fintype.sum_bool, hu, hu]; rfl

/-- Lower $\ell^2$-norm bound $2 \, \#_W(x, y) \le \|\Phi_{W, x_0}(x) - \Phi_{W, x_0}(y)\|^2$. -/
theorem two_mul_wallSeparationCount_le_norm_sub_wallFeatureVec_sq {W : IndexedWallspace X ι}
    (hW : W.IsWallspace) (x₀ x y : X) :
    2 * (wallSeparationCount W x y : ℝ) ≤
      ‖wallFeatureVec hW x₀ x - wallFeatureVec hW x₀ y‖ ^ 2 := by
  classical
  rw [norm_sub_wallFeatureVec_sq_eq_sum hW x₀ x y]
  let S := (hW.finite_separatesPoints x y).toFinset
  have hS_val (i : ι) (hi : i ∈ S) : wallFiberSqSum W x y i = 2 :=
    ((wallFiberSqSum_props (hW.isWall i) x y).2.1
      ((hW.finite_separatesPoints x y).mem_toFinset.mp hi)).2.2
  have hcard : S.card = wallSeparationCount W x y :=
    (Set.ncard_eq_toFinset_card _ (hW.finite_separatesPoints x y)).symm
  calc 2 * (wallSeparationCount W x y : ℝ) = ∑ _i ∈ S, (2 : ℝ) := by
          rw [← hcard, Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ = ∑ i ∈ S, wallFiberSqSum W x y i := (Finset.sum_congr rfl hS_val).symm
    _ ≤ ∑ i ∈ S ∪ ((hW.finite_betwixtsPoint x).toFinset ∪ (hW.finite_betwixtsPoint y).toFinset),
          wallFiberSqSum W x y i := Finset.sum_le_sum_of_subset_of_nonneg
            Finset.subset_union_left fun i _ _ ↦ (wallFiberSqSum_props (hW.isWall i) x y).1

/-- Upper $\ell^2$-norm bound
$\|\Phi_{W, x_0}(x) - \Phi_{W, x_0}(y)\|^2 \le 2 \, \#_W(x, y) + |B_W(x)| + |B_W(y)|$. -/
theorem norm_sub_wallFeatureVec_sq_le {W : IndexedWallspace X ι}
    (hW : W.IsWallspace) (x₀ x y : X) : ‖wallFeatureVec hW x₀ x - wallFeatureVec hW x₀ y‖ ^ 2 ≤
      2 * (wallSeparationCount W x y : ℝ) + ({i : ι | (W.wall i).BetwixtsPoint x}.ncard : ℝ) +
        ({i : ι | (W.wall i).BetwixtsPoint y}.ncard : ℝ) := by
  classical
  rw [norm_sub_wallFeatureVec_sq_eq_sum hW x₀ x y]
  let S := (hW.finite_separatesPoints x y).toFinset; let Bx := (hW.finite_betwixtsPoint x).toFinset
  let By := (hW.finite_betwixtsPoint y).toFinset
  have hdisj : Disjoint S (Bx ∪ By) := Finset.disjoint_left.mpr fun i hiS hiB ↦ by
    obtain ⟨hnbx, hnby, -⟩ := (wallFiberSqSum_props (hW.isWall i) x y).2.1
      ((hW.finite_separatesPoints x y).mem_toFinset.mp hiS)
    exact (Finset.mem_union.mp hiB).elim
      (fun hbx ↦ hnbx ((hW.finite_betwixtsPoint x).mem_toFinset.mp hbx))
      (fun hby ↦ hnby ((hW.finite_betwixtsPoint y).mem_toFinset.mp hby))
  have hS_le : ∑ i ∈ S, wallFiberSqSum W x y i ≤ 2 * (wallSeparationCount W x y : ℝ) := by
    have hcard : S.card = wallSeparationCount W x y :=
      (Set.ncard_eq_toFinset_card _ (hW.finite_separatesPoints x y)).symm
    refine (Finset.sum_le_sum (g := fun _ ↦ (2 : ℝ)) fun i hi ↦ ?_).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_comm])
    exact (((wallFiberSqSum_props (hW.isWall i) x y).2.1
      ((hW.finite_separatesPoints x y).mem_toFinset.mp hi)).2.2).le
  have hB_le : ∑ i ∈ Bx ∪ By, wallFiberSqSum W x y i ≤ (Bx.card : ℝ) + (By.card : ℝ) := by
    refine (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun i hi ↦ ?_).trans ?_
    · exact (wallFiberSqSum_props (hW.isWall i) x y).2.2.1 fun hsep ↦
        Finset.disjoint_left.mp hdisj ((hW.finite_separatesPoints x y).mem_toFinset.mpr hsep) hi
    · rw [Finset.sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast Finset.card_union_le Bx By
  have hBx : ({i : ι | (W.wall i).BetwixtsPoint x}.ncard : ℝ) = Bx.card := mod_cast
    Set.ncard_eq_toFinset_card _ (hW.finite_betwixtsPoint x)
  have hBy : ({i : ι | (W.wall i).BetwixtsPoint y}.ncard : ℝ) = By.card := mod_cast
    Set.ncard_eq_toFinset_card _ (hW.finite_betwixtsPoint y)
  rw [Finset.sum_union hdisj, hBx, hBy]; linarith

/-- Exact $\ell^2$-isometry identity $\|\Phi_{W, x_0}(x) - \Phi_{W, x_0}(y)\|^2 = 2 \, \#_W(x, y)$
whenever no wall of `W` betwixts `x` or `y`. -/
theorem norm_sub_wallFeatureVec_sq_eq_of_not_betwixtsPoint {W : IndexedWallspace X ι}
    (hW : W.IsWallspace) (x₀ x y : X)
    (hx : ∀ i : ι, ¬ (W.wall i).BetwixtsPoint x) (hy : ∀ i : ι, ¬ (W.wall i).BetwixtsPoint y) :
    ‖wallFeatureVec hW x₀ x - wallFeatureVec hW x₀ y‖ ^ 2 =
      2 * (wallSeparationCount W x y : ℝ) := by
  have hup := norm_sub_wallFeatureVec_sq_le hW x₀ x y
  rw [show {i : ι | (W.wall i).BetwixtsPoint x} = ∅ from Set.eq_empty_of_forall_notMem hx,
    show {i : ι | (W.wall i).BetwixtsPoint y} = ∅ from Set.eq_empty_of_forall_notMem hy,
    Set.ncard_empty, Nat.cast_zero, add_zero, add_zero] at hup
  exact le_antisymm hup (two_mul_wallSeparationCount_le_norm_sub_wallFeatureVec_sq hW x₀ x y)

/-- **Robertson–Steger / Chatterji–Niblo Kernel Theorem**: on any wallspace `W` whose walls are
genuine partitions, $(x, y) \mapsto (\#_W(x, y) : \mathbb{R})$ satisfies
`TauCeti.IsConditionallyNegDef`. -/
theorem isConditionallyNegDef_wallSeparationCount {W : IndexedWallspace X ι}
    (hW : W.IsWallspace) (hpart : ∀ i : ι, (W.wall i).IsGenuinePartition) :
    TauCeti.IsConditionallyNegDef (fun x y : X ↦ (wallSeparationCount W x y : ℝ)) := by
  by_cases hX : Nonempty X
  · obtain ⟨x₀⟩ := hX; have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
    have hnb (z : X) (i : ι) : ¬ (W.wall i).BetwixtsPoint z := (hpart i).not_betwixtsPoint z
    let f : X → lp (fun _ : ι × Bool ↦ ℝ) 2 :=
      fun x ↦ (1 / Real.sqrt 2) • wallFeatureVec hW x₀ x
    refine (TauCeti.isConditionallyNegDef_norm_sub_sq.comp f).congr fun x y ↦ ?_
    dsimp only [f]
    rw [← smul_sub, norm_smul, mul_pow, Real.norm_of_nonneg (by positivity),
      norm_sub_wallFeatureVec_sq_eq_of_not_betwixtsPoint hW x₀ x y (hnb x) (hnb y),
      div_pow, one_pow, Real.sq_sqrt zero_le_two]; ring
  · have : IsEmpty X := not_nonempty_iff.mp hX
    refine TauCeti.isConditionallyNegDef_iff.mpr ⟨fun x ↦ isEmptyElim x, fun n x _ _ ↦ ?_⟩
    cases n with | zero => simp | succ m => exact isEmptyElim (x 0)
end HalfspaceAndWalls
/-! ### Equivariant Wallspace Actions, Proper Cocycles, and Wallspace-to-Haagerup -/

section EquivariantWallspaceAction
/-- Precomposition of an $\ell^2$-vector with a bijection preserves `Memℓp · 2`. -/
theorem memℓp_two_comp_equiv {α : Type*} (τ : α ≃ α) (u : lp (fun _ : α ↦ ℝ) 2) :
    Memℓp (fun a : α ↦ (u : α → ℝ) (τ a)) 2 :=
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  memℓp_gen ((τ.summable_iff (f := fun a ↦ ‖(u : α → ℝ) a‖ ^ (2 : ℝ≥0∞).toReal)).mpr
    ((memℓp_gen_iff hp).mp u.memℓp))

/-- Surjective $\mathbb{R}$-linear isometry of `lp (fun _ : α ↦ ℝ) 2` induced by `σ.symm`. -/
noncomputable def lpPermLinearIsometryEquiv {α : Type*} (σ : α ≃ α) :
    lp (fun _ : α ↦ ℝ) 2 ≃ₗᵢ[ℝ] lp (fun _ : α ↦ ℝ) 2 where
  toFun u := ⟨fun a ↦ (u : α → ℝ) (σ.symm a), memℓp_two_comp_equiv σ.symm u⟩
  invFun u := ⟨fun a ↦ (u : α → ℝ) (σ a), memℓp_two_comp_equiv σ u⟩
  map_add' _ _ := lp.ext rfl
  map_smul' _ _ := lp.ext rfl
  left_inv u := by ext a; exact congrArg (u : α → ℝ) (σ.symm_apply_apply a)
  right_inv u := by ext a; exact congrArg (u : α → ℝ) (σ.apply_symm_apply a)
  norm_map' u := by
    let v : lp (fun _ : α ↦ ℝ) 2 := ⟨fun a ↦ (u : α → ℝ) (σ.symm a), memℓp_two_comp_equiv σ.symm u⟩
    change ‖v‖ = ‖u‖; rw [← sq_eq_sq₀ (norm_nonneg v) (norm_nonneg u)]
    have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    have hv := lp.norm_rpow_eq_tsum hp v; have hu := lp.norm_rpow_eq_tsum hp u
    rw [(by norm_num : (2 : ℝ≥0∞).toReal = 2), Real.rpow_two] at hv hu
    exact (hv.trans (σ.symm.tsum_eq (fun a ↦ ‖(u : α → ℝ) a‖ ^ (2 : ℝ)))).trans hu.symm

/-- Definitional unfolding of `Wallspace.lpPermLinearIsometryEquiv`. -/
theorem lpPermLinearIsometryEquiv_def {α : Type*} (σ : α ≃ α) (u : lp (fun _ : α ↦ ℝ) 2) :
    lpPermLinearIsometryEquiv σ u =
      ⟨fun a ↦ (u : α → ℝ) (σ.symm a), memℓp_two_comp_equiv σ.symm u⟩ := rfl

/-- Coordinate evaluation of `Wallspace.lpPermLinearIsometryEquiv`. -/
@[simp, grind =] theorem lpPermLinearIsometryEquiv_apply {α : Type*} (σ : α ≃ α)
    (u : lp (fun _ : α ↦ ℝ) 2) (a : α) :
    (lpPermLinearIsometryEquiv σ u : α → ℝ) a = (u : α → ℝ) (σ.symm a) := rfl

/-- Orthogonal permutation representation $\pi_W$ on
$\ell^2(\iota \times \mathrm{Bool}; \mathbb{R})$. -/
noncomputable def wallLpRep (Γ ι : Type*) [Group Γ] [MulAction Γ (ι × Bool)] :
    Γ →* (lp (fun _ : ι × Bool ↦ ℝ) 2 ≃ₗᵢ[ℝ] lp (fun _ : ι × Bool ↦ ℝ) 2) :=
  { toFun g := lpPermLinearIsometryEquiv (MulAction.toPerm g), map_one' := by ext u p; simp
    map_mul' g₁ g₂ := by ext u p; simp [mul_inv_rev, mul_smul] }

/-- Definitional unfolding of `Wallspace.wallLpRep`. -/
theorem wallLpRep_def (Γ ι : Type*) [Group Γ] [MulAction Γ (ι × Bool)] (g : Γ) :
    wallLpRep Γ ι g = lpPermLinearIsometryEquiv (MulAction.toPerm g) := rfl

/-- Coordinate evaluation of `Wallspace.wallLpRep`. -/
@[simp, grind =] theorem wallLpRep_apply (Γ ι : Type*) [Group Γ] [MulAction Γ (ι × Bool)] (g : Γ)
    (u : lp (fun _ : ι × Bool ↦ ℝ) 2) (p : ι × Bool) :
    (wallLpRep Γ ι g u : ι × Bool → ℝ) p = (u : ι × Bool → ℝ) (g⁻¹ • p) := rfl

/-- Scalar action of `Γ` on `ι × Bool` fixing the `Bool` orientation coordinate. -/
@[instance_reducible] def wallIndexMulAction (Γ ι : Type*) [Monoid Γ] [MulAction Γ ι] :
    MulAction Γ (ι × Bool) := { smul g p := (g • p.1, p.2)
                                one_smul p := Prod.ext (one_smul Γ p.1) rfl
                                mul_smul g₁ g₂ p := Prod.ext (mul_smul g₁ g₂ p.1) rfl }

/-- Scalar multiplication formula for `Wallspace.wallIndexMulAction`. -/
@[simp, grind =] theorem wallIndexMulAction_smul {Γ ι : Type*} [Monoid Γ] [MulAction Γ ι]
    (g : Γ) (p : ι × Bool) :
    @SMul.smul Γ (ι × Bool) (wallIndexMulAction Γ ι).toSMul g p = (g • p.1, p.2) := rfl

/-- An action of `Γ` on `X` and on `ι × Bool` is **wallspace-equivariant** on `W` if
`g • x ∈ wallOpenHalfspace W (g • p) ↔ x ∈ wallOpenHalfspace W p` for all `g, p, x`. -/
def IsEquivariantWallspaceAction (Γ : Type*) {X ι : Type*} [SMul Γ X] [SMul Γ (ι × Bool)]
    (W : IndexedWallspace X ι) : Prop :=
  ∀ (g : Γ) (p : ι × Bool) (x : X),
    g • x ∈ wallOpenHalfspace W (g • p) ↔ x ∈ wallOpenHalfspace W p

/-- Definitional unfolding of `Wallspace.IsEquivariantWallspaceAction`. -/
theorem isEquivariantWallspaceAction_def (Γ : Type*) {X ι : Type*} [SMul Γ X] [SMul Γ (ι × Bool)]
    (W : IndexedWallspace X ι) : IsEquivariantWallspaceAction Γ W =
      ∀ (g : Γ) (p : ι × Bool) (x : X),
        g • x ∈ wallOpenHalfspace W (g • p) ↔ x ∈ wallOpenHalfspace W p := rfl

/-- Unfolding characterization of `Wallspace.IsEquivariantWallspaceAction`. -/
@[simp, grind =] theorem isEquivariantWallspaceAction_iff {Γ X ι : Type*} [SMul Γ X]
    [SMul Γ (ι × Bool)] {W : IndexedWallspace X ι} : IsEquivariantWallspaceAction Γ W ↔
      ∀ (g : Γ) (p : ι × Bool) (x : X),
        g • x ∈ wallOpenHalfspace W (g • p) ↔ x ∈ wallOpenHalfspace W p := Iff.rfl

/-- Any group action satisfying `g • W.wall i = W.wall (g • i)` induces a wallspace-equivariant
action under `Wallspace.wallIndexMulAction`. -/
theorem isEquivariantWallspaceAction_of_smul_wall {Γ X ι : Type*} [Group Γ] [MulAction Γ X]
    [MulAction Γ ι] {W : IndexedWallspace X ι}
    (hsmul : ∀ (g : Γ) (i : ι), g • W.wall i = W.wall (g • i)) :
    @IsEquivariantWallspaceAction Γ X ι _ (wallIndexMulAction Γ ι).toSMul W := by
  rintro g ⟨i, b⟩ x
  change g • x ∈ wallOpenHalfspace W (g • i, b) ↔ x ∈ wallOpenHalfspace W (i, b)
  cases b <;> simp only [wallOpenHalfspace_apply, Bool.false_eq_true, ↓reduceIte,
    ← hsmul g i, HalfspacePair.smul_openRight, HalfspacePair.smul_openLeft,
    Set.smul_mem_smul_set_iff]

/-- Open-halfspace $1$-cocycle $c_{W, x_0}(g) = \Phi_{W, x_0}(g \cdot x_0)$ anchored at `x₀ : X`. -/
noncomputable def wallCocycle (Γ : Type*) {X ι : Type*} [SMul Γ X] {W : IndexedWallspace X ι}
    (hW : W.IsWallspace) (x₀ : X) (g : Γ) : lp (fun _ : ι × Bool ↦ ℝ) 2 :=
  wallFeatureVec hW x₀ (g • x₀)

/-- Definitional unfolding of `Wallspace.wallCocycle`. -/
theorem wallCocycle_def (Γ : Type*) {X ι : Type*} [SMul Γ X] {W : IndexedWallspace X ι}
    (hW : W.IsWallspace) (x₀ : X) : wallCocycle Γ hW x₀ = fun g ↦ wallFeatureVec hW x₀ (g • x₀) :=
  rfl

/-- Evaluation of `Wallspace.wallCocycle`. -/
@[simp, grind =] theorem wallCocycle_apply (Γ : Type*) {X ι : Type*} [SMul Γ X]
    {W : IndexedWallspace X ι} (hW : W.IsWallspace) (x₀ : X) (g : Γ) :
    wallCocycle Γ hW x₀ g = wallFeatureVec hW x₀ (g • x₀) := rfl

private lemma wallHalfspaceInd_smul_inv {Γ X ι : Type*} [Group Γ] [MulAction Γ X]
    [MulAction Γ (ι × Bool)] {W : IndexedWallspace X ι}
    (heq : IsEquivariantWallspaceAction Γ W) (g : Γ) (p : ι × Bool) (z : X) :
    wallHalfspaceInd W (g⁻¹ • p) z = wallHalfspaceInd W p (g • z) := by
  have hmem : z ∈ wallOpenHalfspace W (g⁻¹ • p) ↔ g • z ∈ wallOpenHalfspace W p := by
    simpa [smul_inv_smul] using (heq g (g⁻¹ • p) z).symm
  by_cases hz : z ∈ wallOpenHalfspace W (g⁻¹ • p)
  · rw [wallHalfspaceInd_apply, wallHalfspaceInd_apply, Set.indicator_of_mem hz,
      Set.indicator_of_mem (hmem.mp hz)]
  · rw [wallHalfspaceInd_apply, wallHalfspaceInd_apply, Set.indicator_of_notMem hz,
      Set.indicator_of_notMem (mt hmem.mpr hz)]

/-- Equivariant translation identity
$\pi_W(g)\Phi_{W, x_0}(x) + c_{W, x_0}(g) = \Phi_{W, x_0}(g \cdot x)$. -/
theorem wallLpRep_wallFeatureVec_add_wallCocycle {Γ X ι : Type*} [Group Γ] [MulAction Γ X]
    [MulAction Γ (ι × Bool)] {W : IndexedWallspace X ι}
    (heq : IsEquivariantWallspaceAction Γ W) (hW : W.IsWallspace) (x₀ : X) (g : Γ) (x : X) :
    wallLpRep Γ ι g (wallFeatureVec hW x₀ x) + wallCocycle Γ hW x₀ g =
      wallFeatureVec hW x₀ (g • x) := by
  ext p
  change (wallLpRep Γ ι g (wallFeatureVec hW x₀ x) : ι × Bool → ℝ) p +
      (wallCocycle Γ hW x₀ g : ι × Bool → ℝ) p = (wallFeatureVec hW x₀ (g • x) : ι × Bool → ℝ) p
  rw [wallLpRep_apply, wallCocycle_apply, wallFeatureVec_apply, wallFeatureVec_apply,
    wallFeatureVec_apply, wallDiffFun_apply, wallDiffFun_apply, wallDiffFun_apply,
    wallHalfspaceInd_smul_inv heq g p x, wallHalfspaceInd_smul_inv heq g p x₀]; ring

/-- `Wallspace.wallCocycle` is a linear-isometric $1$-cocycle for `Wallspace.wallLpRep`. -/
theorem isLinearIsometricCocycle_wallCocycle {Γ X ι : Type*} [Group Γ] [MulAction Γ X]
    [MulAction Γ (ι × Bool)] {W : IndexedWallspace X ι}
    (heq : IsEquivariantWallspaceAction Γ W) (hW : W.IsWallspace) (x₀ : X) :
    Group.IsLinearIsometricCocycle (wallLpRep Γ ι) (wallCocycle Γ hW x₀) := fun g₁ g₂ ↦ by
  rw [wallCocycle_apply, mul_smul,
    ← wallLpRep_wallFeatureVec_add_wallCocycle heq hW x₀ g₁ (g₂ • x₀),
    wallCocycle_apply, wallCocycle_apply]

/-- An action of `Γ` on `X` is **wall-proper at `x₀ : X`** if
`{g : Γ | wallSeparationCount W (g • x₀) x₀ ≤ N}` is finite for all `N : ℕ`. -/
def IsWallProperAt (Γ : Type*) {X ι : Type*} [SMul Γ X] (W : IndexedWallspace X ι) (x₀ : X) :
    Prop := ∀ N : ℕ, {g : Γ | wallSeparationCount W (g • x₀) x₀ ≤ N}.Finite

/-- Definitional unfolding of `Wallspace.IsWallProperAt`. -/
theorem isWallProperAt_def (Γ : Type*) {X ι : Type*} [SMul Γ X] (W : IndexedWallspace X ι)
    (x₀ : X) :
    IsWallProperAt Γ W x₀ = ∀ N : ℕ, {g : Γ | wallSeparationCount W (g • x₀) x₀ ≤ N}.Finite := rfl

/-- Unfolding characterization of `Wallspace.IsWallProperAt`. -/
@[simp, grind =] theorem isWallProperAt_iff {Γ X ι : Type*} [SMul Γ X] {W : IndexedWallspace X ι}
    {x₀ : X} :
    IsWallProperAt Γ W x₀ ↔ ∀ N : ℕ, {g : Γ | wallSeparationCount W (g • x₀) x₀ ≤ N}.Finite :=
  Iff.rfl

/-- An action of `Γ` on `X` is **wall-proper** on `(X, W)` if `X` is nonempty and the action is
wall-proper at every `x₀ : X`. -/
def IsWallProperAction (Γ : Type*) {X ι : Type*} [SMul Γ X] (W : IndexedWallspace X ι) : Prop :=
  Nonempty X ∧ ∀ x₀ : X, IsWallProperAt Γ W x₀

/-- Definitional unfolding of `Wallspace.IsWallProperAction`. -/
theorem isWallProperAction_def (Γ : Type*) {X ι : Type*} [SMul Γ X] (W : IndexedWallspace X ι) :
    IsWallProperAction Γ W = (Nonempty X ∧ ∀ x₀ : X, IsWallProperAt Γ W x₀) := rfl

/-- Unfolding characterization of `Wallspace.IsWallProperAction`. -/
@[simp, grind =] theorem isWallProperAction_iff {Γ X ι : Type*} [SMul Γ X]
    {W : IndexedWallspace X ι} :
    IsWallProperAction Γ W ↔ Nonempty X ∧ ∀ x₀ : X, IsWallProperAt Γ W x₀ := Iff.rfl

/-- **Haglund–Paulin–Arzhantseva–Osajda $\ell^2$-Cocycle Properness**: wall-properness at `x₀`
implies `Group.IsProperCocycle` of `Wallspace.wallCocycle`. -/
theorem isProperCocycle_wallCocycle {Γ X ι : Type*} [SMul Γ X] {W : IndexedWallspace X ι}
    (hW : W.IsWallspace) {x₀ : X} (hprop : IsWallProperAt Γ W x₀) :
    Group.IsProperCocycle (wallCocycle Γ hW x₀) := fun R ↦ by
  let M : ℝ := max R 0; refine (hprop (Nat.ceil (M ^ 2))).subset fun g hg ↦ ?_
  have hnorm_le : ‖wallFeatureVec hW x₀ (g • x₀)‖ ≤ M :=
    (Set.mem_ofPred.mp hg).trans (le_max_left R 0)
  have hsq_le : ‖wallFeatureVec hW x₀ (g • x₀) - wallFeatureVec hW x₀ x₀‖ ^ 2 ≤ M ^ 2 := by
    rw [wallFeatureVec_self, sub_zero]
    exact (sq_le_sq₀ (norm_nonneg _) (le_max_right R 0)).mpr hnorm_le
  have hlow := two_mul_wallSeparationCount_le_norm_sub_wallFeatureVec_sq hW x₀ (g • x₀) x₀
  exact Nat.cast_le.mp ((by
    nlinarith [Nat.cast_nonneg (α := ℝ) (wallSeparationCount W (g • x₀) x₀)]
    : (wallSeparationCount W (g • x₀) x₀ : ℝ) ≤ M ^ 2).trans (Nat.le_ceil (M ^ 2)))

/-- **Haglund–Paulin–Robertson–Steger–Arzhantseva–Osajda Wallspace-to-Haagerup Theorem**: any group
`Γ` admitting a wallspace-equivariant action on `W` that is wall-proper at some `x₀ : X` has
`TauCeti.HasHaagerupProperty`. -/
theorem hasHaagerupProperty_of_wallProperAt {Γ X ι : Type*} [Group Γ] [MulAction Γ X]
    [MulAction Γ (ι × Bool)] {W : IndexedWallspace X ι}
    (heq : IsEquivariantWallspaceAction Γ W) (hW : W.IsWallspace) {x₀ : X}
    (hprop : IsWallProperAt Γ W x₀) : TauCeti.HasHaagerupProperty Γ := by
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  exact Group.hasHaagerupProperty_of_proper_cocycle
    (isLinearIsometricCocycle_wallCocycle heq hW x₀) (isProperCocycle_wallCocycle hW hprop)

/-- Corollary under `Wallspace.IsWallProperAction`: any group acting equivariantly and wall-properly
on a wallspace with betwixting has `TauCeti.HasHaagerupProperty`. -/
theorem IsWallProperAction.hasHaagerupProperty {Γ X ι : Type*} [Group Γ] [MulAction Γ X]
    [MulAction Γ (ι × Bool)] {W : IndexedWallspace X ι}
    (hprop : IsWallProperAction Γ W) (heq : IsEquivariantWallspaceAction Γ W)
    (hW : W.IsWallspace) : TauCeti.HasHaagerupProperty Γ :=
  let ⟨⟨x₀⟩, hall⟩ := hprop; hasHaagerupProperty_of_wallProperAt heq hW (hall x₀)
end EquivariantWallspaceAction
end Wallspace
/-! ### Serre's Property (FH), Bruhat–Tits Circumcenter, and Haagerup–Kazhdan Subgroup Rigidity -/

namespace Group
section PropertyFHAndRigidity
/-- A group `G : Type u` has **Serre's Property $(\mathrm{FH})$** (in universe `u`) if every
linear-isometric $1$-cocycle into a complete real Hilbert space in `Type u` fixes a vector under
`v ↦ π g v + c g`. -/
def HasPropertyFH.{u} (G : Type u) [Group G] : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (π : G →* (H ≃ₗᵢ[ℝ] H)) (c : G → H),
    IsLinearIsometricCocycle π c → ∃ v : H, ∀ g : G, π g v + c g = v

/-- Definitional unfolding of `Group.HasPropertyFH`. -/
theorem hasPropertyFH_def.{u} (G : Type u) [Group G] : HasPropertyFH.{u} G =
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (π : G →* (H ≃ₗᵢ[ℝ] H)) (c : G → H),
      IsLinearIsometricCocycle π c → ∃ v : H, ∀ g : G, π g v + c g = v := rfl

/-- Unfolding characterization of `Group.HasPropertyFH`. -/
@[simp, grind =] theorem hasPropertyFH_iff.{u} {G : Type u} [Group G] : HasPropertyFH.{u} G ↔
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (π : G →* (H ≃ₗᵢ[ℝ] H)) (c : G → H),
      IsLinearIsometricCocycle π c → ∃ v : H, ∀ g : G, π g v + c g = v := Iff.rfl

private lemma exists_unique_circumcenter {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {S : Set H} (hne : S.Nonempty)
    (hbdd : Bornology.IsBounded S) :
    ∃! z : H, ∀ y : H, sSup ((fun s ↦ ‖s - z‖) '' S) ≤ sSup ((fun s ↦ ‖s - y‖) '' S) := by
  let r : H → ℝ := fun y ↦ sSup ((fun s ↦ ‖s - y‖) '' S)
  obtain ⟨s₀, hs₀⟩ := hne; obtain ⟨M, hM⟩ := hbdd.subset_closedBall s₀
  have hbddAbove (y : H) : BddAbove ((fun s ↦ ‖s - y‖) '' S) := ⟨M + ‖s₀ - y‖, by
    rintro _ ⟨s, hs, rfl⟩
    have hsM : ‖s - s₀‖ ≤ M := by simpa [Metric.mem_closedBall, dist_eq_norm] using hM hs
    have htri := norm_add_le (s - s₀) (s₀ - y); rw [sub_add_sub_cancel] at htri; linarith⟩
  have hr_nn (y : H) : 0 ≤ r y := (norm_nonneg _).trans (le_csSup (hbddAbove y) ⟨s₀, hs₀, rfl⟩)
  have hle_r (y : H) {s : H} (hs : s ∈ S) : ‖s - y‖ ≤ r y := le_csSup (hbddAbove y) ⟨s, hs, rfl⟩
  let R : ℝ := sInf (Set.range r)
  have hR_bdd : BddBelow (Set.range r) := ⟨0, by rintro _ ⟨y, rfl⟩; exact hr_nn y⟩
  have hR_nn : 0 ≤ R := le_csInf (Set.range_nonempty r) (by rintro _ ⟨y, rfl⟩; exact hr_nn y)
  have hpara (x y s : H) : ‖s - (2 : ℝ)⁻¹ • (x + y)‖ ^ 2 + ‖(2 : ℝ)⁻¹ • (x - y)‖ ^ 2 =
      (‖s - x‖ ^ 2 + ‖s - y‖ ^ 2) / 2 := by
    have hp := parallelogram_law_with_norm ℝ ((2 : ℝ)⁻¹ • (2 • s - (x + y))) ((2 : ℝ)⁻¹ • (x - y))
    have h1 : (2 : ℝ)⁻¹ • (2 • s - (x + y)) + (2 : ℝ)⁻¹ • (x - y) = s - y := by module
    have h2 : (2 : ℝ)⁻¹ • (2 • s - (x + y)) - (2 : ℝ)⁻¹ • (x - y) = s - x := by module
    have h3 : (2 : ℝ)⁻¹ • (2 • s - (x + y)) = s - (2 : ℝ)⁻¹ • (x + y) := by module
    rw [h1, h2, h3] at hp; linarith
  have hmid_sq (x y : H) : ‖x - y‖ ^ 2 ≤ 2 * r x ^ 2 + 2 * r y ^ 2 - 4 * R ^ 2 := by
    let mid : H := (2 : ℝ)⁻¹ • (x + y)
    have hsq_mid (s : H) (hs : s ∈ S) :
        ‖s - mid‖ ^ 2 ≤ (r x ^ 2 + r y ^ 2) / 2 - ‖(2 : ℝ)⁻¹ • (x - y)‖ ^ 2 := by
      dsimp only [mid]; linarith [hpara x y s, (sq_le_sq₀ (norm_nonneg _) (hr_nn x)).mpr
        (hle_r x hs), (sq_le_sq₀ (norm_nonneg _) (hr_nn y)).mpr (hle_r y hs)]
    have hrm : r mid ≤ Real.sqrt ((r x ^ 2 + r y ^ 2) / 2 - ‖(2 : ℝ)⁻¹ • (x - y)‖ ^ 2) :=
      csSup_le ⟨_, ⟨s₀, hs₀, rfl⟩⟩ fun _ ⟨s, hs, h⟩ ↦ h ▸ Real.le_sqrt_of_sq_le (hsq_mid s hs)
    have hr_mid := ((sq_le_sq₀ (hr_nn mid) (Real.sqrt_nonneg _)).mpr hrm).trans_eq
      (Real.sq_sqrt ((sq_nonneg _).trans (hsq_mid s₀ hs₀)))
    have hR_sq := (sq_le_sq₀ hR_nn (hr_nn mid)).mpr (csInf_le hR_bdd ⟨mid, rfl⟩)
    linarith [show ‖(2 : ℝ)⁻¹ • (x - y)‖ ^ 2 = ‖x - y‖ ^ 2 / 4 by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; ring]
  have hlim_R : Tendsto (fun n : ℕ ↦ R + 1 / ((n : ℝ) + 1)) atTop (𝓝 R) := by
    have h0 := (tendsto_const_nhds (x := R)).add tendsto_one_div_add_atTop_nhds_zero_nat
    rwa [add_zero] at h0
  choose u hu using fun n : ℕ ↦
    let ⟨_, ⟨x, rfl⟩, hx⟩ := exists_lt_of_csInf_lt (Set.range_nonempty r)
      (lt_add_of_pos_right R (Nat.one_div_pos_of_nat (n := n)))
    (⟨x, hx⟩ : ∃ x : H, r x < R + 1 / ((n : ℝ) + 1))
  have hcauchy : CauchySeq u := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    have hlim : Tendsto (fun n : ℕ ↦ 4 * (R + 1 / ((n : ℝ) + 1)) ^ 2 - 4 * R ^ 2) atTop (𝓝 0) :=
      sub_self (4 * R ^ 2) ▸ ((hlim_R.pow 2).const_mul 4).sub_const (4 * R ^ 2)
    obtain ⟨N, hN⟩ := (hlim.eventually (gt_mem_nhds (sq_pos_of_pos hε))).exists_forall_of_atTop
    refine ⟨N, fun m hm k hk ↦ ?_⟩; rw [dist_eq_norm]
    have hrm := (sq_le_sq₀ (hr_nn _) (by positivity)).mpr (hu m).le
    have hrk := (sq_le_sq₀ (hr_nn _) (by positivity)).mpr (hu k).le
    exact lt_of_pow_lt_pow_left₀ 2 hε.le (by nlinarith [hmid_sq (u m) (u k), hN m hm, hN k hk])
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hrz : r z = R := le_antisymm (csSup_le ⟨_, ⟨s₀, hs₀, rfl⟩⟩ fun _ ⟨s, hs, h⟩ ↦ h ▸
    le_of_tendsto_of_tendsto (((continuous_const.sub continuous_id).norm.tendsto z).comp hz)
      hlim_R (Eventually.of_forall fun n ↦ (hle_r (u n) hs).trans (hu n).le))
    (csInf_le hR_bdd ⟨z, rfl⟩)
  refine ⟨z, fun y ↦ hrz.trans_le (csInf_le hR_bdd ⟨y, rfl⟩), fun w hw ↦ ?_⟩
  have hrw : r w = R := le_antisymm ((hw z).trans_eq hrz) (csInf_le hR_bdd ⟨w, rfl⟩)
  have h0 : ‖w - z‖ ^ 2 ≤ 0 := by have h := hmid_sq w z; rw [hrw, hrz] at h; linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _))))

/-- **Bruhat–Tits Circumcenter Equivalence for Hilbert $1$-Cocycles**: on a complete real Hilbert
space `H`, `c : Γ → H` admits `π g v + c g = v` iff `Set.range c` is metrically bounded. -/
theorem exists_fixedPoint_iff_isBounded_range {Γ H : Type*} [Group Γ] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {π : Γ →* (H ≃ₗᵢ[ℝ] H)} {c : Γ → H}
    (hc : IsLinearIsometricCocycle π c) :
    (∃ v : H, ∀ g : Γ, π g v + c g = v) ↔ Bornology.IsBounded (Set.range c) := by
  constructor
  · rintro ⟨v, hv⟩; refine isBounded_iff_forall_norm_le.mpr ⟨2 * ‖v‖, fun _ ⟨g, h⟩ ↦ h ▸ ?_⟩
    calc ‖c g‖ = ‖v - π g v‖ := by rw [eq_sub_of_add_eq' (hv g)]
      _ ≤ ‖v‖ + ‖π g v‖ := norm_sub_le _ _
      _ = 2 * ‖v‖ := by rw [LinearIsometryEquiv.norm_map]; ring
  · intro hbdd
    obtain ⟨v, hv_min, hv_uniq⟩ := exists_unique_circumcenter (Set.range_nonempty c) hbdd
    refine ⟨v, fun g ↦ hv_uniq (π g v + c g) fun y ↦ ?_⟩
    have haff (k : Γ) (x w : H) : ‖(π k x + c k) - (π k w + c k)‖ = ‖x - w‖ := by
      have hsub : (π k x + c k) - (π k w + c k) = π k (x - w) := by rw [map_sub]; abel
      rw [hsub, LinearIsometryEquiv.norm_map]
    suffices (fun s ↦ ‖s - (π g v + c g)‖) '' Set.range c = (fun s ↦ ‖s - v‖) '' Set.range c by
      rw [this]; exact hv_min y
    ext d; refine ⟨?_, ?_⟩ <;> rintro ⟨_, ⟨h, rfl⟩, rfl⟩
    · exact ⟨c (g⁻¹ * h), ⟨g⁻¹ * h, rfl⟩, by
        dsimp only; rw [← haff g (c (g⁻¹ * h)) v, ← hc g (g⁻¹ * h), mul_inv_cancel_left]⟩
    · exact ⟨c (g * h), ⟨g * h, rfl⟩, by dsimp only; rw [hc g h, haff g (c h) v]⟩

/-- Characterization of `Group.HasPropertyFH` via boundedness of every linear-isometric Hilbert
$1$-cocycle. -/
theorem hasPropertyFH_iff_isBounded_range.{u} {G : Type u} [Group G] : HasPropertyFH.{u} G ↔
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (π : G →* (H ≃ₗᵢ[ℝ] H)) (c : G → H),
      IsLinearIsometricCocycle π c → Bornology.IsBounded (Set.range c) :=
  forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    forall_congr' fun _ ↦ forall_congr' fun _ ↦
      imp_congr_right exists_fixedPoint_iff_isBounded_range

/-- Every finite group has Serre's Property $(\mathrm{FH})$. -/
theorem hasPropertyFH_of_finite.{u} {G : Type u} [Group G] [Finite G] : HasPropertyFH.{u} G :=
  hasPropertyFH_iff_isBounded_range.mpr fun _ _ _ _ _ c _ ↦ (Set.finite_range c).isBounded

/-- **Proper Cocycle vs Property $(\mathrm{FH})$ Subgroup Rigidity**: if `Γ : Type u` admits a
metrically proper linear-isometric $1$-cocycle into a complete real Hilbert space `E : Type u`, then
every subgroup `H : Subgroup Γ` with `HasPropertyFH.{u} H` is finite. -/
theorem finite_subgroup_of_proper_cocycle_of_hasPropertyFH.{u}
    {Γ E : Type u} [Group Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {π : Γ →* (E ≃ₗᵢ[ℝ] E)} {c : Γ → E}
    (hc : IsLinearIsometricCocycle π c) (hprop : IsProperCocycle c)
    (H : Subgroup Γ) (hFH : HasPropertyFH.{u} H) : Finite H := by
  obtain ⟨v, hv⟩ := hFH E (π.comp H.subtype) (c ∘ H.subtype) (hc.comp_hom H.subtype)
  have huniv : {h : H | ‖(c ∘ H.subtype) h‖ ≤ 2 * ‖v‖} = Set.univ := Set.eq_univ_of_forall fun h ↦
    calc ‖(c ∘ H.subtype) h‖ = ‖v - (π.comp H.subtype) h v‖ := by rw [eq_sub_of_add_eq' (hv h)]
      _ ≤ ‖v‖ + ‖(π.comp H.subtype) h v‖ := norm_sub_le _ _
      _ = 2 * ‖v‖ := by rw [LinearIsometryEquiv.norm_map]; ring
  exact Set.finite_univ_iff.mp (huniv ▸ (hprop.comp_injective H.subtype_injective) (2 * ‖v‖))

/-- No infinite subgroup `H : Subgroup Γ` of a group `Γ : Type u` admitting a proper Hilbert
$1$-cocycle in `Type u` has `HasPropertyFH.{u} H`. -/
theorem not_hasPropertyFH_of_infinite_subgroup_of_proper_cocycle.{u}
    {Γ E : Type u} [Group Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {π : Γ →* (E ≃ₗᵢ[ℝ] E)} {c : Γ → E}
    (hc : IsLinearIsometricCocycle π c) (hprop : IsProperCocycle c)
    (H : Subgroup Γ) [Infinite H] : ¬ HasPropertyFH.{u} H := fun hFH ↦ by
  have : Finite H := finite_subgroup_of_proper_cocycle_of_hasPropertyFH hc hprop H hFH
  exact _root_.not_finite H

/-- **Haagerup vs Kazhdan Property $(\mathrm{T})$ Subgroup Rigidity**: if `Γ : Type u` has
`TauCeti.HasHaagerupProperty`, then every subgroup `H : Subgroup Γ` with
`(⊤ : Subgroup H).RelativePropertyT.{u}` is finite. -/
theorem finite_subgroup_of_hasHaagerupProperty_of_relativePropertyT_top.{u}
    {Γ : Type u} [Group Γ] (hΓ : TauCeti.HasHaagerupProperty Γ) (H : Subgroup Γ)
    (hT : (⊤ : Subgroup H).RelativePropertyT.{u}) : Finite H := by
  classical
  obtain ⟨F, δ, hδ, hKP⟩ := (Subgroup.relativePropertyT_iff_exists_isKazhdanPair
    (⊤ : Subgroup H)).mp (hT : (⊤ : Subgroup H).RelativePropertyT.{max u u})
  obtain ⟨φ, hφ, hφ1, hφ_lim, hφF⟩ := TauCeti.hasHaagerupProperty_iff.mp (hΓ.subgroup H) F
    (δ ^ 2 / 2) (by positivity)
  have hξ_norm : ‖hφ.gnsVector (1 : H)‖ = 1 := by
    nlinarith [norm_nonneg (hφ.gnsVector (1 : H)), show ‖hφ.gnsVector (1 : H)‖ ^ 2 = 1 by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hφ.inner_gnsVector, inv_one, one_mul, hφ1]; simp]
  have hξ_move : ∀ g ∈ F, ‖hφ.gnsRepresentation g (hφ.gnsVector 1) - hφ.gnsVector 1‖ < δ := by
    intro g hg; rw [hφ.gnsRepresentation_gnsVector_one]
    have hsymm : star (φ g⁻¹) = φ g := by simpa [Matrix.of_apply] using hφ.isHermitian.apply 1 g
    have hre_g : RCLike.re (φ g⁻¹) = RCLike.re (φ g) := by rw [← hsymm]; simp
    have hle : 1 - RCLike.re (φ g) ≤ ‖φ g - 1‖ := by
      rw [(by simp : 1 - RCLike.re (φ g) = RCLike.re (1 - φ g)), norm_sub_rev]
      exact RCLike.re_le_norm (1 - φ g)
    refine lt_of_pow_lt_pow_left₀ 2 hδ.le ?_
    rw [hφ.norm_gnsVector_sub_sq, hφ1, RCLike.one_re, mul_one]; linarith [hφF g hg]
  obtain ⟨v₀, hv₀_ne, hv₀_inv⟩ := (Subgroup.isKazhdanPair_def (⊤ : Subgroup H) F δ).mp hKP
    hφ.gnsSpace hφ.gnsRepresentation hφ.isUnitary_gnsRepresentation
    ⟨hφ.gnsVector 1, hξ_norm, hξ_move⟩
  let v : hφ.gnsSpace := ‖v₀‖⁻¹ • v₀
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv₀_ne)]
  have hv_fixed (g : H) : hφ.gnsRepresentation g v = v := by
    dsimp only [v]; rw [ContinuousLinearMap.map_smul_of_tower, show hφ.gnsRepresentation g v₀ = v₀
      from hv₀_inv ⟨g, Subgroup.mem_top g⟩]
  have hdense : Dense (Submodule.span ℂ (Set.range hφ.gnsVector) : Set hφ.gnsSpace) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr hφ.gnsVector_dense
  obtain ⟨w, hw_mem, hvw⟩ := Metric.mem_closure_iff.mp (hdense v) (1 / 3) (by norm_num)
  rw [dist_eq_norm] at hvw
  have hw_norm : ‖w‖ ≤ 4 / 3 := by
    linarith [hv_norm, hvw.le, show ‖w‖ ≤ ‖v‖ + ‖v - w‖ by simpa using norm_sub_le v (v - w)]
  have hcoeff_lb (g : H) : 2 / 9 ≤ ‖⟪w, hφ.gnsRepresentation g w⟫_ℂ‖ := by
    have hvv : ⟪v, hφ.gnsRepresentation g v⟫_ℂ = 1 := by
      rw [hv_fixed g, inner_self_eq_norm_sq_to_K, hv_norm]; simp
    have hdiff_norm :
        ‖⟪v, hφ.gnsRepresentation g v⟫_ℂ - ⟪w, hφ.gnsRepresentation g w⟫_ℂ‖ ≤ 7 / 9 := by
      rw [(by rw [inner_sub_left, map_sub, inner_sub_right]; ring :
        ⟪v, hφ.gnsRepresentation g v⟫_ℂ - ⟪w, hφ.gnsRepresentation g w⟫_ℂ =
          ⟪v - w, hφ.gnsRepresentation g v⟫_ℂ + ⟪w, hφ.gnsRepresentation g (v - w)⟫_ℂ)]
      calc ‖⟪v - w, hφ.gnsRepresentation g v⟫_ℂ + ⟪w, hφ.gnsRepresentation g (v - w)⟫_ℂ‖
          ≤ ‖v - w‖ * ‖hφ.gnsRepresentation g v‖ + ‖w‖ * ‖hφ.gnsRepresentation g (v - w)‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
        _ = ‖v - w‖ * ‖v‖ + ‖w‖ * ‖v - w‖ := by
            rw [hφ.isUnitary_gnsRepresentation.norm_map, hφ.isUnitary_gnsRepresentation.norm_map]
        _ ≤ 7 / 9 := by nlinarith [hvw.le, hv_norm, hw_norm, norm_nonneg w, norm_nonneg (v - w)]
    have htri := norm_sub_norm_le (1 : ℂ) ⟪w, hφ.gnsRepresentation g w⟫_ℂ
    rw [norm_one] at htri; rw [hvv] at hdiff_norm; linarith
  have hw_lim : ∀ u ∈ Submodule.span ℂ (Set.range hφ.gnsVector),
      ∀ z ∈ Submodule.span ℂ (Set.range hφ.gnsVector),
      Tendsto (fun g : H ↦ ⟪u, hφ.gnsRepresentation g z⟫_ℂ) cofinite (𝓝 0) := fun u hu ↦ by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨x, rfl⟩ z hz; refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨y, rfl⟩
        have heq : (fun g : H ↦ ⟪hφ.gnsVector x, hφ.gnsRepresentation g (hφ.gnsVector y)⟫_ℂ) =
            fun g : H ↦ φ (x⁻¹ * (g * y)) :=
          funext fun g ↦ by rw [hφ.gnsRepresentation_gnsVector, hφ.inner_gnsVector]
        have hinj : Function.Injective (fun g : H ↦ x⁻¹ * (g * y)) :=
          fun _ _ h ↦ mul_right_cancel (mul_left_cancel h)
        rw [heq]; exact hφ_lim.comp hinj.tendsto_cofinite
      · simpa using (tendsto_const_nhds : Tendsto (fun _ : H ↦ (0 : ℂ)) cofinite (𝓝 0))
      · intro _ _ _ _ ih₁ ih₂; simpa only [map_add, inner_add_right, add_zero] using ih₁.add ih₂
      · intro c _ _ ih; simpa only [map_smul, inner_smul_right, mul_zero] using ih.const_mul c
    · intro _ _; simpa using (tendsto_const_nhds : Tendsto (fun _ : H ↦ (0 : ℂ)) cofinite (𝓝 0))
    · intro _ _ _ _ ih₁ ih₂ z hz
      simpa only [inner_add_left, add_zero] using (ih₁ z hz).add (ih₂ z hz)
    · intro c _ _ ih z hz
      simpa only [inner_smul_left, mul_zero] using (ih z hz).const_mul (starRingEnd ℂ c)
  have hzero := (hw_lim w hw_mem w hw_mem).norm; rw [norm_zero] at hzero
  by_contra hinf; have : Infinite H := not_finite_iff_infinite.mp hinf
  obtain ⟨g, hg⟩ := (hzero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 9))).exists
  linarith [hcoeff_lb g, Set.mem_ofPred.mp hg]

/-- No infinite subgroup `H : Subgroup Γ` of a group `Γ : Type u` with `TauCeti.HasHaagerupProperty`
satisfies `(⊤ : Subgroup H).RelativePropertyT.{u}`. -/
theorem not_relativePropertyT_top_of_infinite_subgroup_of_hasHaagerupProperty.{u}
    {Γ : Type u} [Group Γ] (hΓ : TauCeti.HasHaagerupProperty Γ) (H : Subgroup Γ) [Infinite H] :
    ¬ (⊤ : Subgroup H).RelativePropertyT.{u} := fun hT ↦ by
  exact @not_finite _ _ (finite_subgroup_of_hasHaagerupProperty_of_relativePropertyT_top hΓ H hT)
end PropertyFHAndRigidity
end Group
/-! ### Concrete `[Nontrivial]` Witnesses on the Integer Cut Wallspace -/

namespace Wallspace
section IntCutWitnesses
/-- The `n`-th integer cut wall `({z : ℤ | z ≤ n}, {z : ℤ | n < z})` on `ℤ`. -/
def intCutWall (n : ℤ) : HalfspacePair ℤ := ⟨{z : ℤ | z ≤ n}, {z : ℤ | n < z}⟩

/-- Left halfspace of `Wallspace.intCutWall`. -/
@[simp, grind =] theorem intCutWall_left (n : ℤ) : (intCutWall n).left = {z : ℤ | z ≤ n} := rfl

/-- Right halfspace of `Wallspace.intCutWall`. -/
@[simp, grind =] theorem intCutWall_right (n : ℤ) : (intCutWall n).right = {z : ℤ | n < z} := rfl

/-- Every `Wallspace.intCutWall n` is a genuine partition of `ℤ`. -/
theorem isGenuinePartition_intCutWall (n : ℤ) : (intCutWall n).IsGenuinePartition :=
  ⟨Set.eq_univ_of_forall fun z ↦ le_or_gt z n,
    Set.disjoint_left.mpr fun _ hzL hzR ↦ not_lt_of_ge (Set.mem_ofPred.mp hzL)
      (Set.mem_ofPred.mp hzR)⟩

/-- `[Nontrivial]` negative witness for `Wallspace.HalfspacePair.IsWall` on `ℤ`: omitting `0`
fails the covering condition `left ∪ right = Set.univ`. -/
theorem not_isWall_omittingZero_int :
    ¬ (⟨{z : ℤ | z < 0}, {z : ℤ | 0 < z}⟩ : HalfspacePair ℤ).IsWall := fun h ↦ by
  have hmem : (0 : ℤ) ∈ ({z : ℤ | z < 0} ∪ {z : ℤ | 0 < z}) := by rw [h]; trivial
  rcases hmem with hlt | hgt <;> exact lt_irrefl (0 : ℤ) ‹_›

/-- `[Nontrivial]` negative witness for `Wallspace.HalfspacePair.IsGenuinePartition` on `ℤ`:
overlapping closed halfspaces containing `0` fail disjointness. -/
theorem not_isGenuinePartition_overlapping_int :
    ¬ (⟨{z : ℤ | z ≤ 0}, {z : ℤ | 0 ≤ z}⟩ : HalfspacePair ℤ).IsGenuinePartition := fun h ↦
  Set.disjoint_left.mp h.2 (show (0 : ℤ) ≤ 0 from le_rfl) (show (0 : ℤ) ≤ 0 from le_rfl)

/-- The integer cut wallspace `n ↦ intCutWall n` on `ℤ` indexed by `ℤ`. -/
def intCutWallspace : IndexedWallspace ℤ ℤ := ⟨intCutWall⟩

/-- Wall projection of `Wallspace.intCutWallspace`. -/
@[simp, grind =] theorem intCutWallspace_wall (n : ℤ) : intCutWallspace.wall n = intCutWall n := rfl

private lemma separatesPoints_intCutWall_eq_Ico (x y : ℤ) :
    {n : ℤ | (intCutWallspace.wall n).SeparatesPoints x y} = Set.Ico (min x y) (max x y) := by
  ext n; simp only [Set.mem_Ico, HalfspacePair.separatesPoints_iff, HalfspacePair.mem_openLeft_iff,
    HalfspacePair.mem_openRight_iff, intCutWallspace_wall, intCutWall_left, intCutWall_right,
    Set.mem_ofPred, not_lt, not_le]; omega

/-- `Wallspace.intCutWallspace` is a wallspace with betwixting on `ℤ`. -/
theorem isWallspace_intCutWallspace : intCutWallspace.IsWallspace := by
  refine ⟨fun n ↦ (isGenuinePartition_intCutWall n).isWall, fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [separatesPoints_intCutWall_eq_Ico]; exact Set.finite_Ico _ _
  · rw [show {n : ℤ | (intCutWallspace.wall n).BetwixtsPoint x} = ∅ from
      Set.eq_empty_of_forall_notMem fun n ↦ (isGenuinePartition_intCutWall n).not_betwixtsPoint x]
    exact Set.finite_empty

/-- `[Nontrivial]` negative witness for `Wallspace.IndexedWallspace.IsWallspace` on `ℤ`: repeating
`intCutWall 0` over every index in `ℤ` separates `0` and `1` by infinitely many walls. -/
theorem not_isWallspace_const_intCutWall :
    ¬ (⟨fun _ : ℤ ↦ intCutWall 0⟩ : IndexedWallspace ℤ ℤ).IsWallspace := fun h ↦ by
  have hfin := h.2.1 0 1
  have huniv :
      {i : ℤ | ((⟨fun _ : ℤ ↦ intCutWall 0⟩ : IndexedWallspace ℤ ℤ).wall i).SeparatesPoints 0 1} =
        Set.univ := by
    ext i
    simp [HalfspacePair.separatesPoints_iff, HalfspacePair.mem_openLeft_iff,
      HalfspacePair.mem_openRight_iff, intCutWall_left, intCutWall_right]
  exact @not_finite _ _ (Set.finite_univ_iff.mp (huniv ▸ hfin))

/-- Exact wall separation count $\#_{W_{\mathbb{Z}}}(x, y) = |x - y|$ on
`Wallspace.intCutWallspace`. -/
theorem wallSeparationCount_intCutWallspace (x y : ℤ) :
    wallSeparationCount intCutWallspace x y = (x - y).natAbs := by
  rw [wallSeparationCount_def, separatesPoints_intCutWall_eq_Ico, ← Finset.coe_Ico,
    Set.ncard_coe_finset, Int.card_Ico]; omega

/-- Additive translation action `g • z = Multiplicative.toAdd g + z` on `ℤ`. -/
@[instance_reducible] def multiplicativeIntTransAction : MulAction (Multiplicative ℤ) ℤ where
  smul g z := Multiplicative.toAdd g + z
  one_smul z := zero_add z
  mul_smul g₁ g₂ z := add_assoc (Multiplicative.toAdd g₁) (Multiplicative.toAdd g₂) z

/-- Scalar multiplication formula for `Wallspace.multiplicativeIntTransAction`. -/
@[simp, grind =] theorem multiplicativeIntTransAction_smul (g : Multiplicative ℤ) (z : ℤ) :
    @SMul.smul (Multiplicative ℤ) ℤ multiplicativeIntTransAction.toSMul g z =
      Multiplicative.toAdd g + z := rfl

/-- Trivial multiplicative action `g • x = x` of a monoid `Γ` on `α`. -/
@[instance_reducible] def trivialMulAction (Γ α : Type*) [Monoid Γ] : MulAction Γ α :=
  { smul _ x := x, one_smul _ := rfl, mul_smul _ _ _ := rfl }

/-- Scalar multiplication formula for `Wallspace.trivialMulAction`. -/
@[simp, grind =] theorem trivialMulAction_smul {Γ α : Type*} [Monoid Γ] (g : Γ) (x : α) :
    @SMul.smul Γ α (trivialMulAction Γ α).toSMul g x = x := rfl

/-- Equivariance of `Wallspace.intCutWallspace` under integer translation by `Multiplicative ℤ`. -/
theorem isEquivariantWallspaceAction_multiplicative_int_intCutWallspace :
    @IsEquivariantWallspaceAction (Multiplicative ℤ) ℤ ℤ multiplicativeIntTransAction.toSMul
      (@wallIndexMulAction (Multiplicative ℤ) ℤ _ multiplicativeIntTransAction).toSMul
      intCutWallspace := by
  let _ : MulAction (Multiplicative ℤ) ℤ := multiplicativeIntTransAction
  refine isEquivariantWallspaceAction_of_smul_wall fun g n ↦ ?_
  ext z
  · simp only [HalfspacePair.smul_left, Set.mem_smul_set_iff_inv_smul_mem,
      intCutWallspace_wall, intCutWall_left, Set.mem_ofPred]
    change Multiplicative.toAdd g⁻¹ + z ≤ n ↔ z ≤ Multiplicative.toAdd g + n; rw [toAdd_inv]; omega
  · simp only [HalfspacePair.smul_right, Set.mem_smul_set_iff_inv_smul_mem,
      intCutWallspace_wall, intCutWall_right, Set.mem_ofPred]
    change n < Multiplicative.toAdd g⁻¹ + z ↔ Multiplicative.toAdd g + n < z; rw [toAdd_inv]; omega

/-- Non-vacuity witness: integer translation on `Wallspace.intCutWallspace` is wall-proper. -/
theorem isWallProperAction_multiplicative_int_intCutWallspace :
    @IsWallProperAction (Multiplicative ℤ) ℤ ℤ multiplicativeIntTransAction.toSMul
      intCutWallspace := by
  refine ⟨⟨0⟩, fun x₀ N ↦ ((Finset.Icc (-(N : ℤ)) (N : ℤ)).map
      Multiplicative.ofAdd.toEmbedding).finite_toSet.subset fun g hg ↦ ?_⟩
  have hdist : (Multiplicative.toAdd g).natAbs ≤ N := by
    have hg' : wallSeparationCount intCutWallspace (Multiplicative.toAdd g + x₀) x₀ ≤ N := hg
    rwa [wallSeparationCount_intCutWallspace, add_sub_cancel_right] at hg'
  exact Finset.mem_coe.mpr (Finset.mem_map.mpr
    ⟨Multiplicative.toAdd g, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ofAdd_toAdd g⟩)

/-- Exact squared $\ell^2$-cocycle norm $\|c_{W_{\mathbb{Z}}, 0}(g)\|_{\ell^2}^2 = 2 |g|$ on
`Wallspace.intCutWallspace`. -/
theorem norm_wallCocycle_intCutWallspace_sq (g : Multiplicative ℤ) :
    ‖@wallCocycle (Multiplicative ℤ) ℤ ℤ multiplicativeIntTransAction.toSMul
      intCutWallspace isWallspace_intCutWallspace 0 g‖ ^ 2 =
      2 * ((Multiplicative.toAdd g).natAbs : ℝ) := by
  have hnb (z n : ℤ) : ¬ (intCutWallspace.wall n).BetwixtsPoint z :=
    (isGenuinePartition_intCutWall n).not_betwixtsPoint z
  have hnorm := norm_sub_wallFeatureVec_sq_eq_of_not_betwixtsPoint isWallspace_intCutWallspace 0
    (Multiplicative.toAdd g) 0 (hnb _) (hnb 0)
  rw [wallFeatureVec_self, sub_zero, wallSeparationCount_intCutWallspace, sub_zero] at hnorm
  rw [wallCocycle_apply]; change ‖wallFeatureVec isWallspace_intCutWallspace 0 (_ + 0)‖ ^ 2 = _
  rwa [add_zero]

/-- Non-tautology witness: the trivial action of `Multiplicative ℤ` on `Wallspace.intCutWallspace`
fails `Wallspace.IsWallProperAt` at `0`. -/
theorem not_isWallProperAt_trivial_intCutWallspace :
    ¬ @IsWallProperAt (Multiplicative ℤ) ℤ ℤ (trivialMulAction (Multiplicative ℤ) ℤ).toSMul
      intCutWallspace 0 := by
  intro hprop; have hfin := hprop 0
  have huniv : {g : Multiplicative ℤ |
      wallSeparationCount intCutWallspace
        (@SMul.smul _ _ (trivialMulAction (Multiplicative ℤ) ℤ).toSMul g 0) 0 ≤ 0} = Set.univ := by
    ext g; simp [wallSeparationCount_intCutWallspace]
  exact @not_finite _ _ (Set.finite_univ_iff.mp (huniv ▸ hfin))

/-- Non-tautology witness: the trivial action of `Multiplicative ℤ` on `Wallspace.intCutWallspace`
fails `Wallspace.IsWallProperAction`. -/
theorem not_isWallProperAction_trivial_intCutWallspace :
    ¬ @IsWallProperAction (Multiplicative ℤ) ℤ ℤ (trivialMulAction (Multiplicative ℤ) ℤ).toSMul
      intCutWallspace := fun ⟨_, hall⟩ ↦ not_isWallProperAt_trivial_intCutWallspace (hall 0)

/-- Non-tautology witness: translating `ℤ` while fixing wall indices in `ℤ × Bool` fails
`Wallspace.IsEquivariantWallspaceAction`. -/
theorem not_isEquivariantWallspaceAction_shift_trivIdx_intCutWallspace :
    ¬ @IsEquivariantWallspaceAction (Multiplicative ℤ) ℤ ℤ multiplicativeIntTransAction.toSMul
      (trivialMulAction (Multiplicative ℤ) (ℤ × Bool)).toSMul intCutWallspace := by
  intro heq; have h0 := heq (Multiplicative.ofAdd 1) (0, true) 0
  change (1 : ℤ) + 0 ∈ wallOpenHalfspace _ (0, true) ↔ 0 ∈ wallOpenHalfspace _ (0, true) at h0
  simp at h0
end IntCutWitnesses
end Wallspace
