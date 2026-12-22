/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CStarAlgebra.EtaleGroupoid.PositiveDefiniteMultiplier
public import TauCeti.GroupTheory.Amenable.Basic

import Mathlib.Topology.UrysohnsLemma
import TauCeti.GroupTheory.Amenable.DiscreteFoelner
import TauCeti.GroupTheory.Amenable.FreeGroup

/-!
# Topological Amenability of Étale Groupoids and Open-Support Approximation

Given a locally compact Hausdorff étale groupoid `G`, this module formalizes topological
amenability via compactly supported range-fiber $\ell^2$-approximate identities and proves its
fundamental permanence, group-specialization, and $C^*$-algebraic approximation properties:

1. **Symmetric range-fiber convolution and topological amenability (`groupoidConvSymm`,
   `IsTopologicallyAmenable`)**:
   for $\xi \in C_c(G, \mathbb{R}_{\ge 0})$ satisfying $\sum_{\eta \in G^x} \xi(\eta)^2 \le 1$,
   the symmetric convolution $k_\xi(\gamma) = \sum_{\eta \in G^{r(\gamma)}} \xi(\eta)\,
   \xi(\gamma^{-1}\eta)$ is continuous, compactly supported, positive-definite, and contractive
   (`continuous_groupoidConvSymm`, `hasCompactSupport_groupoidConvSymm`,
   `isGroupoidPositiveDefinite_groupoidConvSymm`, `norm_groupoidConvSymm_le_one`).
2. **Compact groupoids and discrete groups (`isTopologicallyAmenable_of_compactSpace`,
   `isTopologicallyAmenable_singleObj_iff`,
   `not_isTopologicallyAmenable_singleObj_freeGroup`,
   `not_isTopologicallyAmenable_singleObj_freeGroup_finTwo`)**:
   every compact Hausdorff étale groupoid is topologically amenable, a discrete group $\Gamma$ has
   topologically amenable one-object groupoid `SingleObj Γ` if and only if `TauCeti.Amenable Γ`,
   and the one-object étale groupoid of a non-abelian free group (in particular `FreeGroup (Fin 2)`)
   is not topologically amenable.
3. **Open-support approximation in twisted reduced groupoid $C^*$-algebras
   (`mem_closure_sectionsSupportedIn_of_isTopologicallyAmenable`)**:
   if `G` is topologically amenable, then for every twist `E : Twist G` and every
   $a \in C_r^*(\Sigma; G)$ with open support $U = \mathrm{supp}(a)$, one has
   $a \in \overline{C_c(\Sigma|_U; U)}^{\|\cdot\|_r}$.

## Main declarations

* `CStarAlgebra.EtaleGroupoid.groupoidConvSymm`,
  `CStarAlgebra.EtaleGroupoid.IsTopologicallyAmenable`
* `CStarAlgebra.EtaleGroupoid.continuous_groupoidConvSymm`,
  `CStarAlgebra.EtaleGroupoid.hasCompactSupport_groupoidConvSymm`,
  `CStarAlgebra.EtaleGroupoid.isGroupoidPositiveDefinite_groupoidConvSymm`,
  `CStarAlgebra.EtaleGroupoid.norm_groupoidConvSymm_le_one`
* `CStarAlgebra.EtaleGroupoid.isTopologicallyAmenable_of_compactSpace`,
  `CStarAlgebra.EtaleGroupoid.isTopologicallyAmenable_singleObj_iff`,
  `CStarAlgebra.EtaleGroupoid.not_isTopologicallyAmenable_singleObj_freeGroup`,
  `CStarAlgebra.EtaleGroupoid.not_isTopologicallyAmenable_singleObj_freeGroup_finTwo`
* `CStarAlgebra.EtaleGroupoid.mem_closure_sectionsSupportedIn_of_isTopologicallyAmenable`

## References

* C. Anantharaman-Delaroche and J. Renault, *Amenable Groupoids*, Monographies de L'Enseignement
  Mathématique 36, Genève, 2000, Chapter 2.
* A. Sims, G. Szabó, and D. Williams, *Operator Algebras and Dynamics: Groupoids, Crossed Products,
  and Rokhlin Dimension*, Advanced Courses in Mathematics — CRM Barcelona, Birkhäuser, 2020,
  Section 9.2.
* J. H. Brown, R. Exel, A. H. Fuller, D. R. Pitts, and S. A. Reznikoff, *Intermediate
  $C^*$-algebras of Cartan embeddings*, Proc. Amer. Math. Soc. Ser. B 8 (2021), 27–41, and
  *Corrigendum*, Proc. Amer. Math. Soc. Ser. B 11 (2024), 100–104.
* Adam H. Fuller, Pradyut Karmakar, *Fourier coefficients and rapid decay in reduced groupoid
  C*-algebras*, arXiv:2412.05410 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped Topology ComplexOrder
open Filter CategoryTheory Matrix

namespace CStarAlgebra.EtaleGroupoid

/-! ### Symmetric Range-Fiber Convolution and Topological Amenability -/

/-- Symmetric range-fiber convolution
$k_\xi(\gamma) = \sum_{\eta \in G^{r(\gamma)}} \xi(\eta)\,\xi(\gamma^{-1}\eta)$ of a real-valued
function $\xi \colon G \to \mathbb{R}$ on a groupoid $G$. -/
noncomputable def groupoidConvSymm {G : Type*} [Category G] [IsGroupoid G]
    (ξ : Quiver.Total G → ℝ) (γ : Quiver.Total G) : ℝ :=
  ∑' η : RangeFiber G γ.right,
    ξ η.val * ξ (gmul (ginv γ) η.val (by rw [ginv_left, η.property]))

/-- Unapplied definitional formula for `groupoidConvSymm`. -/
theorem groupoidConvSymm_def {G : Type*} [Category G] [IsGroupoid G]
    (ξ : Quiver.Total G → ℝ) :
    groupoidConvSymm ξ = fun γ ↦ ∑' η : RangeFiber G γ.right,
      ξ η.val * ξ (gmul (ginv γ) η.val (by rw [ginv_left, η.property])) := by rfl

/-- Pointwise evaluation formula for `groupoidConvSymm`. -/
@[simp] theorem groupoidConvSymm_apply {G : Type*} [Category G] [IsGroupoid G]
    (ξ : Quiver.Total G → ℝ) (γ : Quiver.Total G) :
    groupoidConvSymm ξ γ = ∑' η : RangeFiber G γ.right,
      ξ η.val * ξ (gmul (ginv γ) η.val (by rw [ginv_left, η.property])) := by rfl

/-- Evaluating `groupoidConvSymm ξ` at a unit `gunit x` yields the range-fiber $\ell^2$-square sum
$\sum_{\eta \in G^x} \xi(\eta)^2$. -/
theorem groupoidConvSymm_gunit {G : Type*} [Category G] [IsGroupoid G]
    (ξ : Quiver.Total G → ℝ) (x : G) :
    groupoidConvSymm ξ (gunit x) = ∑' η : RangeFiber G x, ξ η.val ^ 2 := by
  rw [groupoidConvSymm_apply]
  change (∑' η : RangeFiber G x,
      ξ η.val * ξ (gmul (ginv (gunit x)) η.val (by rw [ginv_left, gunit_right, η.property]))) =
    ∑' η : RangeFiber G x, ξ η.val ^ 2
  refine tsum_congr fun η ↦ ?_
  have hmul : gmul (ginv (gunit x)) η.val (by rw [ginv_left, gunit_right, η.property]) = η.val :=
    (gmul_congr (ginv_gunit x) rfl _ η.property.symm).trans (gunit_gmul η.val η.property.symm)
  rw [hmul, sq]

/-- *Topological amenability* for a topological groupoid $G$ (Anantharaman-Delaroche–Renault,
Definition 2.2.8; Sims–Szabó–Williams, Definition 9.2.1 / Lemma 9.2.4): for every compact subset
$K \subseteq G$ and every $\varepsilon > 0$, there exists a continuous compactly supported
non-negative function $\xi \colon G \to \mathbb{R}$ with $\sum_{\eta \in G^x} \xi(\eta)^2 \le 1$
for all $x \in G^{(0)}$ and $|k_\xi(\gamma) - 1| < \varepsilon$ for all $\gamma \in K$. -/
def IsTopologicallyAmenable (G : Type*) [Category G] [IsGroupoid G]
    [TopologicalSpace (Quiver.Total G)] : Prop :=
  ∀ (K : Set (Quiver.Total G)), IsCompact K → ∀ ε : ℝ, 0 < ε →
    ∃ ξ : Quiver.Total G → ℝ,
      Continuous ξ ∧ HasCompactSupport ξ ∧ (∀ γ : Quiver.Total G, 0 ≤ ξ γ) ∧
      (∀ x : G, ∑' η : RangeFiber G x, ξ η.val ^ 2 ≤ 1) ∧
      ∀ γ ∈ K, |groupoidConvSymm ξ γ - 1| < ε

/-- Definitional formula for `IsTopologicallyAmenable`. -/
theorem isTopologicallyAmenable_def (G : Type*) [Category G] [IsGroupoid G]
    [TopologicalSpace (Quiver.Total G)] :
    IsTopologicallyAmenable G ↔
      ∀ (K : Set (Quiver.Total G)), IsCompact K → ∀ ε : ℝ, 0 < ε →
        ∃ ξ : Quiver.Total G → ℝ,
          Continuous ξ ∧ HasCompactSupport ξ ∧ (∀ γ : Quiver.Total G, 0 ≤ ξ γ) ∧
          (∀ x : G, ∑' η : RangeFiber G x, ξ η.val ^ 2 ≤ 1) ∧
          ∀ γ ∈ K, |groupoidConvSymm ξ γ - 1| < ε := by rfl

/-- Characterization of `IsTopologicallyAmenable`. -/
@[simp] theorem isTopologicallyAmenable_iff (G : Type*) [Category G] [IsGroupoid G]
    [TopologicalSpace (Quiver.Total G)] :
    IsTopologicallyAmenable G ↔
      ∀ (K : Set (Quiver.Total G)), IsCompact K → ∀ ε : ℝ, 0 < ε →
        ∃ ξ : Quiver.Total G → ℝ,
          Continuous ξ ∧ HasCompactSupport ξ ∧ (∀ γ : Quiver.Total G, 0 ≤ ξ γ) ∧
          (∀ x : G, ∑' η : RangeFiber G x, ξ η.val ^ 2 ≤ 1) ∧
          ∀ γ ∈ K, |groupoidConvSymm ξ γ - 1| < ε := by rfl

/-! ### Multiplier Properties of `groupoidConvSymm` -/

section MultiplierProperties

variable {G : Type*} [Category G] [IsGroupoid G] [TopologicalSpace G]
  [TopologicalSpace (Quiver.Total G)] [IsEtaleGroupoid G]

private noncomputable def trivialLift [T2Space (Quiver.Total G)]
    [LocallyCompactSpace (Quiver.Total G)] (γ : Quiver.Total G) :
    (Twist.trivial G).Fiber γ :=
  ⟨(1, γ), rfl⟩

private noncomputable def trivialRealSection [T2Space (Quiver.Total G)]
    [LocallyCompactSpace (Quiver.Total G)] (ξ : Quiver.Total G → ℝ)
    (hξ_cont : Continuous ξ) (hξ_supp : HasCompactSupport ξ) :
    CompactlySupportedSection (Twist.trivial G) where
  toFun γ := LineFiber.mk (ξ γ : ℂ) (trivialLift γ)
  continuous_toFun B S _ hS hproj := by
    have heq : (fun δ : B ↦ LineFiber.coord ⟨S δ, hproj δ⟩
        (LineFiber.mk (ξ δ.val : ℂ) (trivialLift δ.val))) =
        fun δ : B ↦ star (((S δ).1 : Circle) : ℂ) * (ξ δ.val : ℂ) := by
      ext δ
      have hS_eq : (⟨S δ, hproj δ⟩ : (Twist.trivial G).Fiber δ.val) =
          ⟨(Twist.trivial G).smulCircle (S δ).1 (trivialLift δ.val).val,
            ((Twist.trivial G).proj_smulCircle (S δ).1 _).trans (trivialLift δ.val).property⟩ :=
        Subtype.ext (Prod.ext (mul_one (S δ).1).symm (hproj δ))
      rw [hS_eq, LineFiber.coord_smulCircle, LineFiber.coord_mk]
    rw [heq]
    exact (continuous_star.comp (continuous_subtypeVal.comp (continuous_fst.comp hS))).mul
      (Complex.continuous_ofReal.comp (hξ_cont.comp continuous_subtypeVal))
  hasCompactSupport_toFun := by
    rw [sectionSupport_eq_tsupport_norm]
    have hts : tsupport (fun γ ↦ ‖LineFiber.mk (ξ γ : ℂ) (trivialLift γ)‖) = tsupport ξ := by
      simp only [tsupport, Function.support, LineFiber.norm_mk, Complex.norm_real,
        Real.norm_eq_abs, ne_eq, abs_eq_zero]
    rwa [hts]

private lemma trivialLift_sum_mk [T2Space (Quiver.Total G)] [LocallyCompactSpace (Quiver.Total G)]
    {ι : Type*} (s : Finset ι) (c : ι → ℂ) (γ : Quiver.Total G) :
    (∑ i ∈ s, LineFiber.mk (c i) (trivialLift γ)) =
      LineFiber.mk (∑ i ∈ s, c i) (trivialLift γ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, LineFiber.mk_add_mk]

private lemma trivialRealSection_mul_star_apply [T2Space (Quiver.Total G)]
    [LocallyCompactSpace (Quiver.Total G)] (ξ : Quiver.Total G → ℝ)
    (hξ_cont : Continuous ξ) (hξ_supp : HasCompactSupport ξ) (γ : Quiver.Total G) :
    (let f := trivialRealSection ξ hξ_cont hξ_supp; (f * star f) γ) =
      LineFiber.mk (groupoidConvSymm ξ γ : ℂ) (trivialLift γ) := by
  let f := trivialRealSection ξ hξ_cont hξ_supp
  change CompactlySupportedSection.convFun f (star f) γ = _
  rw [CompactlySupportedSection.convFun_eq_sum_range_of_subset Set.Subset.rfl]
  have hterm : ∀ α : RangeFiber G γ.right,
      CompactlySupportedSection.convRangeTerm f (star f) γ α =
        LineFiber.mk ((ξ α.val * ξ (gmul (ginv γ) α.val (by rw [ginv_left, α.property])) : ℝ) : ℂ)
          (trivialLift γ) := fun α ↦ by
    let β := gmul (ginv α.val) γ (by rw [ginv_left]; exact α.property)
    have hginv_β : ginv β = gmul (ginv γ) α.val (by rw [ginv_left, α.property]) :=
      (ginv_gmul (ginv α.val) γ _).trans (gmul_congr rfl (ginv_ginv α.val) _ _)
    have hstar_β : (star f) β = LineFiber.mk (ξ (ginv β) : ℂ) (trivialLift β) := by
      rw [CompactlySupportedSection.star_apply]
      change LineFiber.fiberCast (ginv_ginv β)
        (LineFiber.fiberStar (LineFiber.mk (ξ (ginv β) : ℂ) (trivialLift (ginv β)))) = _
      rw [LineFiber.fiberStar_mk, LineFiber.fiberCast_mk]
      congr 1
      · simp
      · exact Subtype.ext (Prod.ext inv_one (ginv_ginv β))
    rw [CompactlySupportedSection.convRangeTerm_def]
    change LineFiber.fiberCast (gmul_gmul_ginv_left α.property)
      (LineFiber.fiberMul _ (LineFiber.mk (ξ α.val : ℂ) (trivialLift α.val)) ((star f) β)) = _
    rw [hstar_β, LineFiber.fiberMul_mk, LineFiber.fiberCast_mk, hginv_β]
    congr 1
    · simp
    · exact Subtype.ext (Prod.ext (mul_one 1) (gmul_gmul_ginv_left α.property))
  simp_rw [hterm]
  rw [trivialLift_sum_mk]
  congr 1
  rw [groupoidConvSymm_apply,
    tsum_eq_sum (s := CompactlySupportedSection.rangeSupportFinset f γ.right)]
  · simp
  · intro α hα
    have hf0 : f α.val = 0 := by
      by_contra hne
      exact hα (CompactlySupportedSection.mem_rangeSupportFinset_of_apply_ne_zero hne)
    have hξ0 : ξ α.val = 0 := by
      have := congrArg Norm.norm hf0
      simpa [f, trivialRealSection] using this
    simp [hξ0]

/-- For any continuous compactly supported function $\xi \colon G \to \mathbb{R}$ on a locally
compact Hausdorff étale groupoid, the symmetric range-fiber convolution `groupoidConvSymm ξ` is
continuous. -/
theorem continuous_groupoidConvSymm [T2Space (Quiver.Total G)]
    [LocallyCompactSpace (Quiver.Total G)] {ξ : Quiver.Total G → ℝ}
    (hξ_cont : Continuous ξ) (hξ_supp : HasCompactSupport ξ) :
    Continuous (groupoidConvSymm ξ) := by
  let f := trivialRealSection ξ hξ_cont hξ_supp
  let g := f * star f
  rw [continuous_iff_continuousAt]
  intro γ₀
  obtain ⟨B, hB, hγ₀B, _⟩ := exists_isOpenBisection_mem_subset isOpen_univ (Set.mem_univ γ₀)
  have hS_cont : Continuous (fun δ : B ↦ ((1 : Circle), δ.val)) :=
    continuous_const.prodMk continuous_subtypeVal
  have hcoord := g.continuous_toFun B (fun δ ↦ (1, δ.val)) hB hS_cont (fun _ ↦ rfl)
  have heq : (fun δ : B ↦ groupoidConvSymm ξ δ.val) =
      fun δ : B ↦ (LineFiber.coord (trivialLift δ.val) (g δ.val)).re := by
    ext δ
    have hg : g δ.val = LineFiber.mk (groupoidConvSymm ξ δ.val : ℂ) (trivialLift δ.val) :=
      trivialRealSection_mul_star_apply ξ hξ_cont hξ_supp δ.val
    rw [hg, LineFiber.coord_mk, Complex.ofReal_re]
  have hsub : ContinuousAt ((groupoidConvSymm ξ) ∘ Subtype.val) (⟨γ₀, hγ₀B⟩ : B) := by
    change ContinuousAt (fun δ : B ↦ groupoidConvSymm ξ δ.val) ⟨γ₀, hγ₀B⟩
    rw [heq]
    exact (Complex.continuous_re.comp hcoord).continuousAt
  exact hB.isOpen.isOpenEmbedding_subtypeVal.continuousAt_iff.mp hsub

/-- For any continuous compactly supported function $\xi \colon G \to \mathbb{R}$ on a locally
compact Hausdorff étale groupoid, `groupoidConvSymm ξ` has compact support. -/
theorem hasCompactSupport_groupoidConvSymm [T2Space (Quiver.Total G)]
    [LocallyCompactSpace (Quiver.Total G)] {ξ : Quiver.Total G → ℝ}
    (hξ_cont : Continuous ξ) (hξ_supp : HasCompactSupport ξ) :
    HasCompactSupport (groupoidConvSymm ξ) := by
  let f := trivialRealSection ξ hξ_cont hξ_supp
  let g := f * star f
  have hcomp := g.hasCompactSupport_toFun
  rw [sectionSupport_eq_tsupport_norm] at hcomp
  have hts : tsupport (fun γ ↦ ‖g γ‖) = tsupport (groupoidConvSymm ξ) := by
    have hnorm : (fun γ ↦ ‖g γ‖) = fun γ ↦ |groupoidConvSymm ξ γ| := by
      ext γ
      have hg : g γ = LineFiber.mk (groupoidConvSymm ξ γ : ℂ) (trivialLift γ) :=
        trivialRealSection_mul_star_apply ξ hξ_cont hξ_supp γ
      rw [hg, LineFiber.norm_mk, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm]
    simp only [tsupport, Function.support, ne_eq, abs_eq_zero]
  rwa [HasCompactSupport, ← hts]

omit [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] [IsEtaleGroupoid G] in
private noncomputable def rangeFiberEquivOfSourceFiber {x : G} (δ : SourceFiber G x) :
    RangeFiber G x ≃ RangeFiber G δ.val.right where
  toFun ζ := ⟨gmul δ.val ζ.val (δ.property.trans ζ.property.symm), gmul_right _ _ _⟩
  invFun η := ⟨gmul (ginv δ.val) η.val (by rw [ginv_left, η.property]),
    (gmul_right _ _ _).trans (by rw [ginv_right, δ.property])⟩
  left_inv ζ := Subtype.ext (ginv_gmul_gmul_left (δ.property.trans ζ.property.symm))
  right_inv η := Subtype.ext (gmul_gmul_ginv_left η.property.symm)

omit [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] [IsEtaleGroupoid G] in
private lemma gmul_ginv_pair_gmul {x : G} (δ₁ δ₂ : SourceFiber G x) (ζ : RangeFiber G x) :
    gmul (ginv (gmul δ₁.val (ginv δ₂.val) (by rw [ginv_right, δ₁.property, δ₂.property])))
      (gmul δ₁.val ζ.val (δ₁.property.trans ζ.property.symm)) (by simp) =
      gmul δ₂.val ζ.val (δ₂.property.trans ζ.property.symm) := by
  obtain ⟨⟨a₁, b₁, f₁⟩, h₁⟩ := δ₁
  obtain ⟨⟨a₂, b₂, f₂⟩, h₂⟩ := δ₂
  obtain ⟨⟨c, d, g⟩, h₃⟩ := ζ
  dsimp only at h₁ h₂ h₃
  subst h₁ h₂ h₃
  simp [ginv_def]

/-- For every compactly supported function $\xi \colon G \to \mathbb{R}$ on an étale groupoid, the
complexified symmetric convolution `γ ↦ (groupoidConvSymm ξ γ : ℂ)` is positive-definite on `G`. -/
theorem isGroupoidPositiveDefinite_groupoidConvSymm {ξ : Quiver.Total G → ℝ}
    (hξ_supp : HasCompactSupport ξ) :
    IsGroupoidPositiveDefinite (fun γ : Quiver.Total G ↦ (groupoidConvSymm ξ γ : ℂ)) := by
  classical
  rw [isGroupoidPositiveDefinite_iff]
  intro x n γ
  let suppRange : ∀ y : G, Finset (RangeFiber G y) := fun y ↦
    ((IsCompact.finite_inter_rangeFiber hξ_supp y).toFinset).preimage Subtype.val
      Subtype.val_injective.injOn
  let F : Finset (RangeFiber G x) := Finset.univ.biUnion fun i : Fin n ↦
    (suppRange (γ i).val.right).map (rangeFiberEquivOfSourceFiber (γ i)).symm.toEmbedding
  have hentry : ∀ i j : Fin n,
      groupoidConvSymm ξ (gmul (γ i).val (ginv (γ j).val) (by rw [ginv_right, (γ i).property,
          (γ j).property])) =
        ∑ ζ ∈ F, ξ ((rangeFiberEquivOfSourceFiber (γ i) ζ).val) *
          ξ ((rangeFiberEquivOfSourceFiber (γ j) ζ).val) := fun i j ↦ by
    let α := gmul (γ i).val (ginv (γ j).val) (by rw [ginv_right, (γ i).property, (γ j).property])
    have hα_r : α.right = (γ i).val.right := gmul_right _ _ _
    let e : RangeFiber G x ≃ RangeFiber G α.right :=
      (rangeFiberEquivOfSourceFiber (γ i)).trans
        { toFun := fun η ↦ ⟨η.val, η.property.trans hα_r.symm⟩
          invFun := fun η ↦ ⟨η.val, η.property.trans hα_r⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [groupoidConvSymm_apply, ← Equiv.tsum_eq e]
    have hcongr : ∀ ζ : RangeFiber G x,
        ξ (e ζ).val * ξ (gmul (ginv α) (e ζ).val (by rw [ginv_left, (e ζ).property])) =
          ξ ((rangeFiberEquivOfSourceFiber (γ i) ζ).val) *
            ξ ((rangeFiberEquivOfSourceFiber (γ j) ζ).val) := fun ζ ↦ by
      congr 2
      dsimp only [e, rangeFiberEquivOfSourceFiber, Equiv.trans_apply]
      exact gmul_ginv_pair_gmul (γ i) (γ j) ζ
    rw [tsum_congr hcongr]
    refine tsum_eq_sum fun ζ hζF ↦ ?_
    have hnot : rangeFiberEquivOfSourceFiber (γ i) ζ ∉ suppRange (γ i).val.right := fun hmem ↦
      hζF (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        Finset.mem_map.mpr ⟨_, hmem, (rangeFiberEquivOfSourceFiber (γ i)).symm_apply_apply ζ⟩⟩)
    have hξ0 : ξ ((rangeFiberEquivOfSourceFiber (γ i) ζ).val) = 0 := by
      by_contra hne
      apply hnot
      simp only [suppRange, Finset.mem_preimage, Set.Finite.mem_toFinset, Set.mem_inter_iff]
      exact ⟨subset_tsupport ξ hne, (rangeFiberEquivOfSourceFiber (γ i) ζ).property⟩
    rw [hξ0, zero_mul]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, hentry]
    simp [mul_comm]
  · have hquad : star v ⬝ᵥ (Matrix.of fun i j : Fin n ↦
        (groupoidConvSymm ξ (gmul (γ i).val (ginv (γ j).val)
          (by rw [ginv_right, (γ i).property, (γ j).property])) : ℂ)) *ᵥ v =
        ∑ ζ ∈ F, star (∑ j : Fin n, v j * (ξ ((rangeFiberEquivOfSourceFiber (γ j) ζ).val) : ℂ)) *
          (∑ j : Fin n, v j * (ξ ((rangeFiberEquivOfSourceFiber (γ j) ζ).val) : ℂ)) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, hentry, Pi.star_apply,
        Complex.ofReal_sum, Complex.ofReal_mul, star_sum, Finset.mul_sum, Finset.sum_mul]
      trans ∑ i : Fin n, ∑ ζ ∈ F, ∑ j : Fin n,
          star (v i) * ((ξ ((rangeFiberEquivOfSourceFiber (γ i) ζ).val) : ℂ) *
            (ξ ((rangeFiberEquivOfSourceFiber (γ j) ζ).val) : ℂ) * v j)
      · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ζ _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
        ring
    rw [hquad]
    refine Finset.sum_nonneg fun ζ _ ↦ ?_
    set z := ∑ j : Fin n, v j * (ξ ((rangeFiberEquivOfSourceFiber (γ j) ζ).val) : ℂ)
    rw [RCLike.star_def, mul_comm, Complex.mul_conj]
    exact Complex.zero_le_real.mpr (Complex.normSq_nonneg z)

/-- If $\xi \colon G \to \mathbb{R}$ has compact support and satisfies
$\sum_{\eta \in G^x} \xi(\eta)^2 \le 1$ for all $x \in G^{(0)}$, then
$\|(k_\xi(\gamma) : \mathbb{C})\| \le 1$ for every $\gamma \in G$. -/
theorem norm_groupoidConvSymm_le_one {ξ : Quiver.Total G → ℝ}
    (hξ_supp : HasCompactSupport ξ)
    (hξ_norm : ∀ x : G, ∑' η : RangeFiber G x, ξ η.val ^ 2 ≤ 1)
    (γ : Quiver.Total G) :
    ‖(groupoidConvSymm ξ γ : ℂ)‖ ≤ 1 := by
  refine (isGroupoidPositiveDefinite_groupoidConvSymm hξ_supp).norm_le_of_forall_unit_le
    (fun x ↦ ?_) γ
  rw [groupoidConvSymm_gunit, Complex.norm_real,
    Real.norm_of_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _)]
  exact hξ_norm x

end MultiplierProperties

/-! ### Compact Étale Groupoids -/

section CompactGroupoid

variable {G : Type*} [Category G] [IsGroupoid G] [TopologicalSpace G]
  [TopologicalSpace (Quiver.Total G)] [IsEtaleGroupoid G] [T2Space (Quiver.Total G)]

omit [T2Space (Quiver.Total G)] in
private lemma finite_rangeFiber_of_compactSpace [CompactSpace (Quiver.Total G)] (x : G) :
    (rangeFiber G x).Finite := by
  simpa using IsCompact.finite_inter_rangeFiber isCompact_univ x

omit [T2Space (Quiver.Total G)] in
private lemma one_le_ncard_rangeFiber_of_compactSpace [CompactSpace (Quiver.Total G)] (x : G) :
    1 ≤ (rangeFiber G x).ncard :=
  Nat.one_le_iff_ne_zero.mpr
    (((Set.ncard_pos (finite_rangeFiber_of_compactSpace x)).mpr ⟨gunit x, rfl⟩).ne')

omit [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] [IsEtaleGroupoid G]
  [T2Space (Quiver.Total G)] in
private lemma ncard_rangeFiber_left_eq_right (γ : Quiver.Total G) :
    (rangeFiber G γ.left).ncard = (rangeFiber G γ.right).ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (rangeFiberEquivOfArrow γ)

private lemma eventuallyEq_ncard_rangeFiber [CompactSpace (Quiver.Total G)] (x₀ : G) :
    ∀ᶠ y in 𝓝 x₀, (rangeFiber G y).ncard = (rangeFiber G x₀).ncard := by
  classical
  have : T2Space G := t2Space_obj
  let S : Finset (Quiver.Total G) := (finite_rangeFiber_of_compactSpace x₀).toFinset
  have hmemS : ∀ η : Quiver.Total G, η ∈ S ↔ η ∈ rangeFiber G x₀ := fun η ↦
    Set.Finite.mem_toFinset _
  have hsep : ∀ α β : Quiver.Total G, ∃ U V : Set (Quiver.Total G),
      IsOpen U ∧ IsOpen V ∧ α ∈ U ∧ β ∈ V ∧ (α ≠ β → Disjoint U V) := fun α β ↦ by
    by_cases h : α = β
    · subst h; exact ⟨Set.univ, Set.univ, isOpen_univ, isOpen_univ, trivial, trivial,
        fun hne ↦ (hne rfl).elim⟩
    · obtain ⟨U, V, hUo, hVo, hαU, hβV, hdisj⟩ := t2_separation h
      exact ⟨U, V, hUo, hVo, hαU, hβV, fun _ ↦ hdisj⟩
  choose Usep Vsep hUo hVo hαU hβV hdisj using hsep
  let W : Quiver.Total G → Set (Quiver.Total G) := fun γ ↦
    (⋂ δ ∈ S.erase γ, Usep γ δ) ∩ (⋂ δ ∈ S.erase γ, Vsep δ γ)
  have hWo : ∀ γ, IsOpen (W γ) := fun γ ↦
    (isOpen_biInter_finset fun δ _ ↦ hUo γ δ).inter
      (isOpen_biInter_finset fun δ _ ↦ hVo δ γ)
  have hγW : ∀ γ, γ ∈ W γ := fun γ ↦
    ⟨Set.mem_iInter₂.mpr fun δ _ ↦ hαU γ δ, Set.mem_iInter₂.mpr fun δ _ ↦ hβV δ γ⟩
  choose B hB_bis hγB hBW using fun γ ↦ exists_isOpenBisection_mem_subset (hWo γ) (hγW γ)
  have hB_disj : ∀ {γ₁ γ₂ : Quiver.Total G}, γ₁ ∈ S → γ₂ ∈ S → γ₁ ≠ γ₂ →
      Disjoint (B γ₁) (B γ₂) := fun {γ₁ γ₂} h₁ h₂ hne ↦ by
    refine (hdisj γ₁ γ₂ hne).mono ((hBW γ₁).trans ?_) ((hBW γ₂).trans ?_)
    · exact Set.inter_subset_left.trans
        (Set.iInter₂_subset γ₂ (Finset.mem_erase.mpr ⟨hne.symm, h₂⟩))
    · exact Set.inter_subset_right.trans
        (Set.iInter₂_subset γ₁ (Finset.mem_erase.mpr ⟨hne, h₁⟩))
  let C : Set (Quiver.Total G) := (⋃ γ ∈ S, B γ)ᶜ
  have hC_closed : IsClosed C := (isOpen_biUnion fun γ _ ↦ (hB_bis γ).isOpen).isClosed_compl
  have hF_closed : IsClosed (Quiver.Total.right '' C) :=
    (hC_closed.isCompact.image continuous_target).isClosed
  have hx₀_not_F : x₀ ∉ Quiver.Total.right '' C := by
    rintro ⟨η, hηC, hηr⟩
    exact hηC (Set.mem_iUnion₂.mpr ⟨η, (hmemS η).mpr hηr, hγB η⟩)
  let V : Set G := (Quiver.Total.right '' C)ᶜ ∩ ⋂ γ ∈ S, (Quiver.Total.right '' B γ)
  have hVo_G : IsOpen V :=
    hF_closed.isOpen_compl.inter (isOpen_biInter_finset fun γ _ ↦ (hB_bis γ).image_right_isOpen)
  have hx₀V : x₀ ∈ V := ⟨hx₀_not_F, Set.mem_iInter₂.mpr fun γ hγS ↦ ⟨γ, hγB γ, (hmemS γ).mp hγS⟩⟩
  filter_upwards [hVo_G.mem_nhds hx₀V] with y hyV
  have hex : ∀ γ : S, ∃ η : Quiver.Total G, η ∈ B γ.val ∧ η.right = y := fun γ ↦
    Set.mem_iInter₂.mp hyV.2 γ.val γ.property
  choose φ hφB hφr using hex
  let f : S → RangeFiber G y := fun γ ↦ ⟨φ γ, hφr γ⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun γ₁ γ₂ hfeq ↦ ?_, fun η ↦ ?_⟩
    · by_contra hne
      have hne_val : γ₁.val ≠ γ₂.val := fun hv ↦ hne (Subtype.ext hv)
      have hφeq : φ γ₁ = φ γ₂ := congrArg Subtype.val hfeq
      exact Set.disjoint_left.mp (hB_disj γ₁.property γ₂.property hne_val) (hφB γ₁)
          (hφeq.symm ▸ hφB γ₂)
    · have hη_not_C : η.val ∉ C := fun hC ↦ hyV.1 ⟨η.val, hC, η.property⟩
      rw [Set.notMem_compl_iff] at hη_not_C
      obtain ⟨γ, hγS, hηB⟩ := Set.mem_iUnion₂.mp hη_not_C
      refine ⟨⟨γ, hγS⟩, Subtype.ext ?_⟩
      exact (hB_bis γ).injOn_right (hφB ⟨γ, hγS⟩) hηB ((hφr ⟨γ, hγS⟩).trans η.property.symm)
  calc (rangeFiber G y).ncard
      = Nat.card (RangeFiber G y) := (Nat.card_coe_set_eq _).symm
    _ = Nat.card S := (Nat.card_congr (Equiv.ofBijective f hbij)).symm
    _ = S.card := by simp
    _ = (rangeFiber G x₀).ncard := (Set.ncard_eq_toFinset_card _ _).symm

/-- Every compact Hausdorff étale groupoid is topologically amenable. -/
theorem isTopologicallyAmenable_of_compactSpace [CompactSpace (Quiver.Total G)] :
    IsTopologicallyAmenable G := by
  intro K _ ε hε
  let ξ : Quiver.Total G → ℝ := fun γ ↦ Real.sqrt (((rangeFiber G γ.right).ncard : ℝ)⁻¹)
  have hncard_cont : Continuous (fun x : G ↦ ((rangeFiber G x).ncard : ℝ)) := by
    rw [continuous_iff_continuousAt]
    intro x₀
    refine (continuousAt_const :
      ContinuousAt (fun _ : G ↦ ((rangeFiber G x₀).ncard : ℝ)) x₀).congr ?_
    filter_upwards [eventuallyEq_ncard_rangeFiber x₀] with y hy
    exact congrArg Nat.cast hy.symm
  have hξ_cont : Continuous ξ :=
    Real.continuous_sqrt.comp ((hncard_cont.comp continuous_target).inv₀ fun γ ↦
      Nat.cast_ne_zero.mpr
        (Nat.pos_of_ne_zero
          (Nat.one_le_iff_ne_zero.mp (one_le_ncard_rangeFiber_of_compactSpace γ.right))).ne')
  refine ⟨ξ, hξ_cont, HasCompactSupport.of_compactSpace ξ, fun _ ↦ Real.sqrt_nonneg _,
    fun x ↦ ?_, fun γ _ ↦ ?_⟩
  · have hfin : Finite (RangeFiber G x) := (finite_rangeFiber_of_compactSpace x).to_subtype
    let _ := Fintype.ofFinite (RangeFiber G x)
    have hpos : (0 : ℝ) < (rangeFiber G x).ncard :=
      Nat.cast_pos.mpr (one_le_ncard_rangeFiber_of_compactSpace x)
    rw [tsum_fintype]
    have hsq : ∀ η : RangeFiber G x, ξ η.val ^ 2 = ((rangeFiber G x).ncard : ℝ)⁻¹ := fun η ↦ by
      dsimp only [ξ]
      rw [η.property, Real.sq_sqrt (inv_nonneg.mpr hpos.le)]
    simp_rw [hsq]
    have hcard_eq : Nat.card (RangeFiber G x) = (rangeFiber G x).ncard :=
      Nat.card_coe_set_eq (rangeFiber G x)
    rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, hcard_eq,
      nsmul_eq_mul, mul_inv_cancel₀ hpos.ne']
  · have hfin : Finite (RangeFiber G γ.right) :=
      (finite_rangeFiber_of_compactSpace γ.right).to_subtype
    let _ := Fintype.ofFinite (RangeFiber G γ.right)
    have hpos : (0 : ℝ) < (rangeFiber G γ.right).ncard :=
      Nat.cast_pos.mpr (one_le_ncard_rangeFiber_of_compactSpace γ.right)
    have hconv_one : groupoidConvSymm ξ γ = 1 := by
      rw [groupoidConvSymm_apply, tsum_fintype]
      have hterm : ∀ η : RangeFiber G γ.right,
          ξ η.val * ξ (gmul (ginv γ) η.val (by rw [ginv_left, η.property])) =
            ((rangeFiber G γ.right).ncard : ℝ)⁻¹ := fun η ↦ by
        have h1 : ξ η.val = Real.sqrt (((rangeFiber G γ.right).ncard : ℝ)⁻¹) := by
          dsimp only [ξ]; rw [η.property]
        have h2 : ξ (gmul (ginv γ) η.val (by rw [ginv_left, η.property])) =
            Real.sqrt (((rangeFiber G γ.right).ncard : ℝ)⁻¹) := by
          dsimp only [ξ]; rw [gmul_right, ginv_right, ncard_rangeFiber_left_eq_right γ]
        rw [h1, h2, Real.mul_self_sqrt (inv_nonneg.mpr hpos.le)]
      simp_rw [hterm]
      have hcard_eq : Nat.card (RangeFiber G γ.right) = (rangeFiber G γ.right).ncard :=
        Nat.card_coe_set_eq (rangeFiber G γ.right)
      rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, hcard_eq,
        nsmul_eq_mul, mul_inv_cancel₀ hpos.ne']
    rw [hconv_one, sub_self, abs_zero]
    exact hε

end CompactGroupoid

/-! ### Equivalence with Group Amenability on `SingleObj Γ` -/

section DiscreteGroups

private def singleObj_rangeFiber_equiv (Γ : Type*) [Group Γ] (x : SingleObj Γ) :
    RangeFiber (SingleObj Γ) x ≃ Γ where
  toFun η := η.val.hom
  invFun g := ⟨⟨SingleObj.star Γ, SingleObj.star Γ, g⟩, Subsingleton.elim _ _⟩
  left_inv := by rintro ⟨⟨a, b, g⟩, _⟩; cases a; cases b; rfl
  right_inv _ := rfl

private lemma singleObj_rangeFiber_equiv_symm_val (Γ : Type*) [Group Γ] (x : SingleObj Γ)
    (g : Γ) :
    ((singleObj_rangeFiber_equiv Γ x).symm g).val = ⟨SingleObj.star Γ, SingleObj.star Γ, g⟩ := rfl

private lemma singleObj_groupoidConvSymm_eq (Γ : Type*) [Group Γ] [TopologicalSpace Γ]
    (ξ : Quiver.Total (SingleObj Γ) → ℝ) (g : Γ) :
    groupoidConvSymm ξ ((TauCeti.OneObjectGroupoid.arrowHomeomorph Γ).symm g) =
      ∑' y : Γ, ξ ((TauCeti.OneObjectGroupoid.arrowHomeomorph Γ).symm y) *
        ξ ((TauCeti.OneObjectGroupoid.arrowHomeomorph Γ).symm (g⁻¹ * y)) := by
  let e := singleObj_rangeFiber_equiv Γ (SingleObj.star Γ)
  rw [groupoidConvSymm_apply]
  change (∑' η : RangeFiber (SingleObj Γ) (SingleObj.star Γ), _) = _
  rw [← Equiv.tsum_eq e.symm]
  refine tsum_congr fun y ↦ ?_
  have he_y : (e.symm y).val = (TauCeti.OneObjectGroupoid.arrowHomeomorph Γ).symm y := by
    rw [singleObj_rangeFiber_equiv_symm_val,
      TauCeti.OneObjectGroupoid.arrowHomeomorph_symm_apply]
  have hmul : gmul (ginv ((TauCeti.OneObjectGroupoid.arrowHomeomorph Γ).symm g))
      (e.symm y).val rfl = (TauCeti.OneObjectGroupoid.arrowHomeomorph Γ).symm (g⁻¹ * y) := by
    apply (TauCeti.OneObjectGroupoid.arrowHomeomorph Γ).injective
    rw [gmul_def, ginv_def, TauCeti.OneObjectGroupoid.arrowHomeomorph_comp,
      TauCeti.OneObjectGroupoid.arrowHomeomorph_inverse, he_y,
      (TauCeti.OneObjectGroupoid.arrowHomeomorph Γ).apply_symm_apply,
      (TauCeti.OneObjectGroupoid.arrowHomeomorph Γ).apply_symm_apply,
      (TauCeti.OneObjectGroupoid.arrowHomeomorph Γ).apply_symm_apply]
  rw [hmul, he_y]

private lemma sq_sub_sqrt_le_abs {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Real.sqrt a - Real.sqrt b) ^ 2 ≤ |a - b| := by
  rcases le_total b a with hle | hle
  · have hsq : Real.sqrt b ≤ Real.sqrt a := Real.sqrt_le_sqrt hle
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]
  · have hsq : Real.sqrt a ≤ Real.sqrt b := Real.sqrt_le_sqrt hle
    rw [abs_of_nonpos (sub_nonpos.mpr hle)]
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]

/-- For any discrete topological group $\Gamma$, the one-object étale groupoid `SingleObj Γ` is
topologically amenable if and only if $\Gamma$ is amenable (`TauCeti.Amenable Γ`). -/
theorem isTopologicallyAmenable_singleObj_iff (Γ : Type*) [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] [DiscreteTopology Γ] :
    IsTopologicallyAmenable (SingleObj Γ) ↔ TauCeti.Amenable Γ := by
  classical
  have hdisc_arr : DiscreteTopology (Quiver.Total (SingleObj Γ)) :=
    (TauCeti.OneObjectGroupoid.arrowHomeomorph Γ).discreteTopology_iff.mpr inferInstance
  constructor
  · intro hamen
    rw [TauCeti.amenable_iff_exists_sum_tsum_abs_sub_lt]
    intro K ε hε
    by_cases hKne : K.Nonempty
    · have hKcard_pos : (0 : ℝ) < K.card := Nat.cast_pos.mpr hKne.card_pos
      let r : ℝ := ε / (16 * (K.card : ℝ))
      have hr_pos : 0 < r := by positivity
      let δ : ℝ := min (1 / 2) (r * ε / (8 * (K.card : ℝ)))
      have hδ_pos : 0 < δ := by positivity
      let C : Set (Quiver.Total (SingleObj Γ)) :=
        (TauCeti.OneObjectGroupoid.arrowHomeomorph Γ).symm '' ((insert 1 K : Finset Γ) : Set Γ)
      have hCc : IsCompact C :=
        ((insert 1 K).finite_toSet.image
          (TauCeti.OneObjectGroupoid.arrowHomeomorph Γ).symm).isCompact
      obtain ⟨ξ, _, hξ_supp, hξ_nonneg, hξ_norm, hξ_approx⟩ := hamen C hCc δ hδ_pos
      let φ : Γ → ℝ := fun x ↦ ξ ((TauCeti.OneObjectGroupoid.arrowHomeomorph Γ).symm x)
      have hφ_fin : φ.HasFiniteSupport := by
        have hcomp_Γ : IsCompact (TauCeti.OneObjectGroupoid.arrowHomeomorph Γ '' tsupport ξ) :=
          hξ_supp.image (TauCeti.OneObjectGroupoid.arrowHomeomorph Γ).continuous
        refine (hcomp_Γ.finite ⟨inferInstance⟩).subset fun x hx ↦ ?_
        exact ⟨(TauCeti.OneObjectGroupoid.arrowHomeomorph Γ).symm x, subset_tsupport ξ hx,
          (TauCeti.OneObjectGroupoid.arrowHomeomorph Γ).apply_symm_apply x⟩
      let F₀ : Finset Γ := hφ_fin.toFinset
      have hφ_zero : ∀ x : Γ, x ∉ F₀ → φ x = 0 := fun x hx ↦ by
        by_contra hne
        exact hx (Set.Finite.mem_toFinset hφ_fin |>.mpr hne)
      let S₀ : ℝ := ∑' x : Γ, φ x ^ 2
      have hS₀_sum : S₀ = ∑ x ∈ F₀, φ x ^ 2 :=
        tsum_eq_sum fun x hx ↦ by simp [hφ_zero x hx]
      have hS₀_le1 : S₀ ≤ 1 := by
        have h1 := hξ_norm (SingleObj.star Γ)
        rw [← Equiv.tsum_eq (singleObj_rangeFiber_equiv Γ (SingleObj.star Γ)).symm] at h1
        have heq_s : (fun c : Γ ↦
            ξ ((singleObj_rangeFiber_equiv Γ (SingleObj.star Γ)).symm c).val ^ 2) =
            fun c : Γ ↦ φ c ^ 2 := by
          ext c; dsimp only [φ]
          rw [singleObj_rangeFiber_equiv_symm_val,
            TauCeti.OneObjectGroupoid.arrowHomeomorph_symm_apply]
        rwa [heq_s] at h1
      have hS₀_gt_half : 1 / 2 < S₀ := by
        have hmem1 : (TauCeti.OneObjectGroupoid.arrowHomeomorph Γ).symm 1 ∈ C :=
          ⟨1, Finset.mem_coe.mpr (Finset.mem_insert_self 1 K), rfl⟩
        have happ1 := hξ_approx _ hmem1
        rw [singleObj_groupoidConvSymm_eq] at happ1
        have heq1 : (∑' y : Γ, φ y * φ (1⁻¹ * y)) = S₀ := by
          simp only [inv_one, one_mul, ← sq]; rfl
        rw [heq1] at happ1
        have hδ_le : δ ≤ 1 / 2 := min_le_left _ _
        linarith [(abs_lt.mp happ1).1]
      have hS₀_pos : 0 < S₀ := by linarith
      let p : Γ → ℝ := fun x ↦ φ x ^ 2 / S₀
      have hp_fin : p.HasFiniteSupport :=
        hφ_fin.subset fun x hx ↦ fun h0 ↦ hx (by simp [p, h0])
      have hp_tsum : ∑' x : Γ, p x = 1 := by
        dsimp only [p]
        rw [tsum_div_const, div_self hS₀_pos.ne']
      refine ⟨p, fun x ↦ div_nonneg (sq_nonneg _) hS₀_pos.le, hp_fin, hp_tsum, ?_⟩
      have hterm_lt : ∀ g ∈ K, ∑' x : Γ, |p (g⁻¹ * x) - p x| < ε / (2 * (K.card : ℝ)) :=
        fun g hgK ↦ by
          let T : Finset Γ := F₀ ∪ F₀.image (g * ·)
          have hφ_shift_zero : ∀ x : Γ, x ∉ T → φ (g⁻¹ * x) = 0 := fun x hxT ↦
            hφ_zero (g⁻¹ * x) fun hmem ↦ hxT (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨g⁻¹ * x, hmem, mul_inv_cancel_left g x⟩))
          have hφ_T_zero : ∀ x : Γ, x ∉ T → φ x = 0 := fun x hxT ↦
            hφ_zero x fun hmem ↦ hxT (Finset.mem_union_left _ hmem)
          have htsum_p : (∑' x : Γ, |p (g⁻¹ * x) - p x|) =
              S₀⁻¹ * ∑ x ∈ T, |φ (g⁻¹ * x) - φ x| * (φ (g⁻¹ * x) + φ x) := by
            rw [tsum_eq_sum (s := T) fun x hxT ↦ by
              simp [p, hφ_shift_zero x hxT, hφ_T_zero x hxT]]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            have hsub : p (g⁻¹ * x) - p x = S₀⁻¹ * (φ (g⁻¹ * x) ^ 2 - φ x ^ 2) := by
              dsimp only [p]; ring
            have hfac : φ (g⁻¹ * x) ^ 2 - φ x ^ 2 =
                (φ (g⁻¹ * x) - φ x) * (φ (g⁻¹ * x) + φ x) := by ring
            have hadd_nn : 0 ≤ φ (g⁻¹ * x) + φ x := add_nonneg (hξ_nonneg _) (hξ_nonneg _)
            rw [hsub, hfac, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hS₀_pos),
              abs_of_nonneg hadd_nn]
          have hsum_sq1 : ∑ x ∈ T, φ x ^ 2 = S₀ := by
            rw [hS₀_sum]
            exact (Finset.sum_subset Finset.subset_union_left fun x _ hx ↦ by
              simp [hφ_zero x hx]).symm
          have hsum_sq2 : ∑ x ∈ T, φ (g⁻¹ * x) ^ 2 = S₀ := by
            calc ∑ x ∈ T, φ (g⁻¹ * x) ^ 2
                = ∑' x : Γ, φ (g⁻¹ * x) ^ 2 :=
                  (tsum_eq_sum fun x hxT ↦ by simp [hφ_shift_zero x hxT]).symm
              _ = ∑' y : Γ, φ y ^ 2 :=
                  Equiv.tsum_eq (Equiv.mulLeft g⁻¹) (fun y : Γ ↦ φ y ^ 2)
          have hsum_prod : ∑ x ∈ T, φ x * φ (g⁻¹ * x) =
              groupoidConvSymm ξ ((TauCeti.OneObjectGroupoid.arrowHomeomorph Γ).symm g) := by
            rw [singleObj_groupoidConvSymm_eq]
            exact (tsum_eq_sum fun x hxT ↦ by simp [hφ_T_zero x hxT]).symm
          have hmem_g : (TauCeti.OneObjectGroupoid.arrowHomeomorph Γ).symm g ∈ C :=
            ⟨g, Finset.mem_coe.mpr (Finset.mem_insert_of_mem hgK), rfl⟩
          have happ_g := (abs_lt.mp (hξ_approx _ hmem_g)).1
          have hdiff_sq : ∑ x ∈ T, (φ (g⁻¹ * x) - φ x) ^ 2 < 2 * δ := by
            have hid : (∑ x ∈ T, (φ (g⁻¹ * x) - φ x) ^ 2) =
                ∑ x ∈ T, φ (g⁻¹ * x) ^ 2 + ∑ x ∈ T, φ x ^ 2 -
                  2 * ∑ x ∈ T, φ x * φ (g⁻¹ * x) := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun x _ ↦ by ring
            rw [hid, hsum_sq2, hsum_sq1, hsum_prod]
            linarith
          have hadd_sq : ∑ x ∈ T, (φ (g⁻¹ * x) + φ x) ^ 2 ≤ 4 := by
            have hid : ∑ x ∈ T, (φ (g⁻¹ * x) + φ x) ^ 2 ≤
                2 * ∑ x ∈ T, φ (g⁻¹ * x) ^ 2 + 2 * ∑ x ∈ T, φ x ^ 2 := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              exact Finset.sum_le_sum fun x _ ↦ by nlinarith [sq_nonneg (φ (g⁻¹ * x) - φ x)]
            linarith [hsum_sq1, hsum_sq2, hS₀_le1]
          have hamgm : 2 * r * (∑ x ∈ T, |φ (g⁻¹ * x) - φ x| * (φ (g⁻¹ * x) + φ x)) ≤
              ∑ x ∈ T, (φ (g⁻¹ * x) - φ x) ^ 2 + r ^ 2 * ∑ x ∈ T, (φ (g⁻¹ * x) + φ x) ^ 2 := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun x _ ↦ ?_
            have habs_sq : |φ (g⁻¹ * x) - φ x| ^ 2 = (φ (g⁻¹ * x) - φ x) ^ 2 := sq_abs _
            nlinarith [sq_nonneg (|φ (g⁻¹ * x) - φ x| - r * (φ (g⁻¹ * x) + φ x)), habs_sq]
          have hprod_lt : ∑ x ∈ T, |φ (g⁻¹ * x) - φ x| * (φ (g⁻¹ * x) + φ x) <
              ε / (4 * (K.card : ℝ)) := by
            have hδ_le : δ ≤ r * ε / (8 * (K.card : ℝ)) := min_le_right _ _
            have h1 : 2 * r * (∑ x ∈ T, |φ (g⁻¹ * x) - φ x| * (φ (g⁻¹ * x) + φ x)) <
                2 * (r * ε / (8 * (K.card : ℝ))) + r ^ 2 * 4 := by
              nlinarith [hr_pos]
            have h2 : 2 * (r * ε / (8 * (K.card : ℝ))) + r ^ 2 * 4 =
                2 * r * (ε / (4 * (K.card : ℝ))) := by
              dsimp only [r]; field_simp; ring
            rw [h2] at h1
            exact lt_of_mul_lt_mul_left h1 (by positivity)
          rw [htsum_p]
          have hinv_lt : S₀⁻¹ < 2 := by
            rw [inv_lt_iff_one_lt_mul₀ hS₀_pos]; linarith
          have hnonneg_sum : 0 ≤ ∑ x ∈ T, |φ (g⁻¹ * x) - φ x| * (φ (g⁻¹ * x) + φ x) :=
            Finset.sum_nonneg fun x _ ↦
              mul_nonneg (abs_nonneg _) (add_nonneg (hξ_nonneg _) (hξ_nonneg _))
          calc S₀⁻¹ * ∑ x ∈ T, |φ (g⁻¹ * x) - φ x| * (φ (g⁻¹ * x) + φ x)
              ≤ 2 * ∑ x ∈ T, |φ (g⁻¹ * x) - φ x| * (φ (g⁻¹ * x) + φ x) :=
                mul_le_mul_of_nonneg_right hinv_lt.le hnonneg_sum
            _ < 2 * (ε / (4 * (K.card : ℝ))) := mul_lt_mul_of_pos_left hprod_lt zero_lt_two
            _ = ε / (2 * (K.card : ℝ)) := by field_simp; ring
      calc ∑ g ∈ K, ∑' x : Γ, |p (g⁻¹ * x) - p x|
          < ∑ _ ∈ K, ε / (2 * (K.card : ℝ)) :=
            Finset.sum_lt_sum_of_nonempty hKne hterm_lt
        _ = (K.card : ℝ) * (ε / (2 * (K.card : ℝ))) := by simp
        _ = ε / 2 := by field_simp
        _ < ε := half_lt_self hε
    · rw [Finset.not_nonempty_iff_eq_empty] at hKne
      subst hKne
      refine ⟨fun x ↦ if x = 1 then 1 else 0,
        fun x ↦ by dsimp only [Pi.zero_apply]; split_ifs <;> norm_num,
        (Set.finite_singleton (1 : Γ)).subset fun x hx ↦ by
          by_contra hne
          rw [Set.mem_singleton_iff] at hne
          exact hx (ite_eq_right_iff.mpr fun h ↦ (hne h).elim),
        by rw [tsum_eq_single 1 (fun x hx ↦ by simp [hx])]; simp, by simp [hε]⟩
  · intro hamen K hKc ε hε
    have hfin_K : (TauCeti.OneObjectGroupoid.arrowHomeomorph Γ '' K).Finite :=
      (hKc.image (TauCeti.OneObjectGroupoid.arrowHomeomorph Γ).continuous).finite ⟨inferInstance⟩
    let F : Finset Γ := hfin_K.toFinset
    obtain ⟨p, hp_nonneg, hp_fin, hp_sum, hp_inv⟩ :=
      TauCeti.Amenable.exists_sum_tsum_abs_sub_lt F hε
    let S : Finset Γ := hp_fin.toFinset
    have hp_zero : ∀ x : Γ, x ∉ S → p x = 0 := fun x hx ↦ by
      by_contra hne
      exact hx (Set.Finite.mem_toFinset hp_fin |>.mpr hne)
    let ξ : Quiver.Total (SingleObj Γ) → ℝ :=
      fun γ ↦ Real.sqrt (p (TauCeti.OneObjectGroupoid.arrowHomeomorph Γ γ))
    have hξ_symm : ∀ y : Γ, ξ ((TauCeti.OneObjectGroupoid.arrowHomeomorph Γ).symm y) =
        Real.sqrt (p y) := fun y ↦ by
      dsimp only [ξ]
      rw [(TauCeti.OneObjectGroupoid.arrowHomeomorph Γ).apply_symm_apply]
    have hξ_supp : HasCompactSupport ξ := by
      have hsub : Function.support ξ ⊆
          (TauCeti.OneObjectGroupoid.arrowHomeomorph Γ).symm '' (S : Set Γ) := fun γ hγ ↦ by
        refine ⟨TauCeti.OneObjectGroupoid.arrowHomeomorph Γ γ, ?_,
          (TauCeti.OneObjectGroupoid.arrowHomeomorph Γ).symm_apply_apply γ⟩
        by_contra hnotS
        apply hγ
        dsimp only [ξ]
        rw [hp_zero _ hnotS, Real.sqrt_zero]
      have hfin_img : ((TauCeti.OneObjectGroupoid.arrowHomeomorph Γ).symm '' (S : Set Γ)).Finite :=
        S.finite_toSet.image _
      exact hfin_img.isCompact.of_isClosed_subset isClosed_closure
        (closure_minimal hsub (isClosed_discrete _))
    refine ⟨ξ, continuous_of_discreteTopology, hξ_supp, fun _ ↦ Real.sqrt_nonneg _,
      fun x ↦ ?_, fun γ hγK ↦ ?_⟩
    · rw [← Equiv.tsum_eq (singleObj_rangeFiber_equiv Γ x).symm]
      have hsq : (fun y : Γ ↦ ξ ((singleObj_rangeFiber_equiv Γ x).symm y).val ^ 2) = p := by
        ext y
        dsimp only [ξ]
        rw [singleObj_rangeFiber_equiv_symm_val, TauCeti.OneObjectGroupoid.arrowHomeomorph_apply,
          Real.sq_sqrt (hp_nonneg y)]
      rw [hsq, hp_sum]
    · let g := TauCeti.OneObjectGroupoid.arrowHomeomorph Γ γ
      have hgF : g ∈ F := Set.Finite.mem_toFinset hfin_K |>.mpr ⟨γ, hγK, rfl⟩
      have hγ_eq : γ = (TauCeti.OneObjectGroupoid.arrowHomeomorph Γ).symm g :=
        ((TauCeti.OneObjectGroupoid.arrowHomeomorph Γ).symm_apply_apply γ).symm
      rw [hγ_eq, singleObj_groupoidConvSymm_eq]
      let T : Finset Γ := S ∪ S.image (g * ·)
      have hp_T : ∀ x : Γ, x ∉ T → p x = 0 := fun x hxT ↦
        hp_zero x fun hmem ↦ hxT (Finset.mem_union_left _ hmem)
      have hp_shift_T : ∀ x : Γ, x ∉ T → p (g⁻¹ * x) = 0 := fun x hxT ↦
        hp_zero (g⁻¹ * x) fun hmem ↦ hxT (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨g⁻¹ * x, hmem, mul_inv_cancel_left g x⟩))
      have hsum_p1 : ∑ x ∈ T, p x = 1 := by
        rw [← hp_sum]
        exact (tsum_eq_sum fun x hxT ↦ hp_T x hxT).symm
      have hsum_p2 : ∑ x ∈ T, p (g⁻¹ * x) = 1 := by
        calc ∑ x ∈ T, p (g⁻¹ * x)
            = ∑' x : Γ, p (g⁻¹ * x) := (tsum_eq_sum fun x hxT ↦ hp_shift_T x hxT).symm
          _ = ∑' y : Γ, p y := Equiv.tsum_eq (Equiv.mulLeft g⁻¹) p
          _ = 1 := hp_sum
      have hconv_sum : (∑' y : Γ, ξ ((TauCeti.OneObjectGroupoid.arrowHomeomorph Γ).symm y) *
          ξ ((TauCeti.OneObjectGroupoid.arrowHomeomorph Γ).symm (g⁻¹ * y))) =
          ∑ x ∈ T, Real.sqrt (p x) * Real.sqrt (p (g⁻¹ * x)) := by
        simp_rw [hξ_symm]
        exact tsum_eq_sum fun x hxT ↦ by simp [hp_T x hxT]
      rw [hconv_sum]
      have hid : 2 * (1 - ∑ x ∈ T, Real.sqrt (p x) * Real.sqrt (p (g⁻¹ * x))) =
          ∑ x ∈ T, (Real.sqrt (p (g⁻¹ * x)) - Real.sqrt (p x)) ^ 2 := by
        have hsq1 : ∑ x ∈ T, Real.sqrt (p x) ^ 2 = 1 := by
          simp_rw [Real.sq_sqrt (hp_nonneg _)]; exact hsum_p1
        have hsq2 : ∑ x ∈ T, Real.sqrt (p (g⁻¹ * x)) ^ 2 = 1 := by
          simp_rw [Real.sq_sqrt (hp_nonneg _)]; exact hsum_p2
        calc 2 * (1 - ∑ x ∈ T, Real.sqrt (p x) * Real.sqrt (p (g⁻¹ * x)))
            = ∑ x ∈ T, Real.sqrt (p (g⁻¹ * x)) ^ 2 + ∑ x ∈ T, Real.sqrt (p x) ^ 2 -
                2 * ∑ x ∈ T, Real.sqrt (p x) * Real.sqrt (p (g⁻¹ * x)) := by
              rw [hsq1, hsq2]; ring
          _ = ∑ x ∈ T, (Real.sqrt (p (g⁻¹ * x)) - Real.sqrt (p x)) ^ 2 := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun x _ ↦ by ring
      have hnonneg_sq : 0 ≤ ∑ x ∈ T, (Real.sqrt (p (g⁻¹ * x)) - Real.sqrt (p x)) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hle_abs : ∑ x ∈ T, (Real.sqrt (p (g⁻¹ * x)) - Real.sqrt (p x)) ^ 2 ≤
          ∑' x : Γ, |p (g⁻¹ * x) - p x| := by
        calc ∑ x ∈ T, (Real.sqrt (p (g⁻¹ * x)) - Real.sqrt (p x)) ^ 2
            ≤ ∑ x ∈ T, |p (g⁻¹ * x) - p x| :=
              Finset.sum_le_sum fun x _ ↦ sq_sub_sqrt_le_abs (hp_nonneg _) (hp_nonneg _)
          _ = ∑' x : Γ, |p (g⁻¹ * x) - p x| :=
              (tsum_eq_sum fun x hxT ↦ by simp [hp_shift_T x hxT, hp_T x hxT]).symm
      have hg_lt : ∑' x : Γ, |p (g⁻¹ * x) - p x| < ε :=
        (Finset.single_le_sum (fun h _ ↦ tsum_nonneg fun _ ↦ abs_nonneg _) hgF).trans_lt hp_inv
      have hle1 : ∑ x ∈ T, Real.sqrt (p x) * Real.sqrt (p (g⁻¹ * x)) ≤ 1 := by linarith
      rw [abs_of_nonpos (sub_nonpos.mpr hle1), neg_sub]
      linarith

/-- For any nontrivial generating set `α`, the one-object étale groupoid of `FreeGroup α` (with
the discrete topology) is not topologically amenable. -/
theorem not_isTopologicallyAmenable_singleObj_freeGroup (α : Type*) [Nontrivial α]
    [TopologicalSpace (FreeGroup α)] [IsTopologicalGroup (FreeGroup α)]
    [DiscreteTopology (FreeGroup α)] :
    ¬ IsTopologicallyAmenable (SingleObj (FreeGroup α)) := by
  rw [isTopologicallyAmenable_singleObj_iff]
  exact TauCeti.not_amenable_freeGroup

/-- The one-object groupoid of `FreeGroup (Fin 2)` equipped with the discrete topology is a
locally compact Hausdorff étale groupoid that is not topologically amenable. -/
theorem not_isTopologicallyAmenable_singleObj_freeGroup_finTwo :
    ∃ (_ : TopologicalSpace (FreeGroup (Fin 2)))
      (_ : IsTopologicalGroup (FreeGroup (Fin 2)))
      (_ : DiscreteTopology (FreeGroup (Fin 2))),
      IsEtaleGroupoid (SingleObj (FreeGroup (Fin 2))) ∧
        T2Space (Quiver.Total (SingleObj (FreeGroup (Fin 2)))) ∧
        LocallyCompactSpace (Quiver.Total (SingleObj (FreeGroup (Fin 2)))) ∧
        ¬ IsTopologicallyAmenable (SingleObj (FreeGroup (Fin 2))) := by
  obtain ⟨t, htop, hdisc, hetale, ht2, hlc, _⟩ := freeGroupFinTwo_singleObj_isEtaleGroupoid
  exact ⟨t, htop, hdisc, hetale, ht2, hlc, not_isTopologicallyAmenable_singleObj_freeGroup (Fin 2)⟩

end DiscreteGroups

/-! ### Open-Support Approximation for Twisted Reduced Groupoid $C^*$-Algebras -/

section OpenSupportApproximation

variable {G : Type*} [Category G] [IsGroupoid G] [TopologicalSpace G]
  [TopologicalSpace (Quiver.Total G)] [IsEtaleGroupoid G]
  [T2Space (Quiver.Total G)] [LocallyCompactSpace (Quiver.Total G)]

omit [T2Space (Quiver.Total G)] [LocallyCompactSpace (Quiver.Total G)] in
private lemma iNorm_le_of_forall_fiber_le {E : Twist G} (d : CompactlySupportedSection E)
    {C : ℝ} (hC : 0 ≤ C) (hs : ∀ x : G, d.sourceL1Norm x ≤ C)
    (hr : ∀ x : G, d.rangeL1Norm x ≤ C) : d.iNorm ≤ C := by
  by_cases hG : Nonempty G
  · rw [CompactlySupportedSection.iNorm_def]
    exact max_le (ciSup_le hs) (ciSup_le hr)
  · simp [CompactlySupportedSection.iNorm_def, not_nonempty_iff.mp hG, hC]

omit [T2Space (Quiver.Total G)] [LocallyCompactSpace (Quiver.Total G)] in
private lemma card_sourceSupportFinset_le_of_subset {E : Twist G}
    (d : CompactlySupportedSection E) {K : Set (Quiver.Total G)}
    (hdK : sectionSupport E d.toFun ⊆ K) {N : ℕ}
    (hN : ∀ x : G, (K ∩ sourceFiber G x).Finite ∧ (K ∩ sourceFiber G x).ncard ≤ N) (x : G) :
    (CompactlySupportedSection.sourceSupportFinset d x).card ≤ N := by
  have : Finite ↑(K ∩ sourceFiber G x) := (hN x).1.to_subtype
  let incl : CompactlySupportedSection.sourceSupportFinset d x → ↑(K ∩ sourceFiber G x) :=
    fun η ↦ ⟨η.val.val, ⟨hdK
        (CompactlySupportedSection.mem_sourceSupportFinset_iff.mp η.property), η.val.property⟩⟩
  have hinj : Function.Injective incl := fun η₁ η₂ h ↦
    Subtype.ext (Subtype.ext (congrArg (Subtype.val : ↑(K ∩ _) → Quiver.Total G) h))
  have hle := Nat.card_le_card_of_injective incl hinj
  simp only [Nat.card_eq_fintype_card, Fintype.card_coe] at hle
  rw [Nat.card_coe_set_eq] at hle
  exact hle.trans (hN x).2

omit [T2Space (Quiver.Total G)] [LocallyCompactSpace (Quiver.Total G)] in
private lemma card_rangeSupportFinset_le_of_subset {E : Twist G}
    (d : CompactlySupportedSection E) {K : Set (Quiver.Total G)}
    (hdK : sectionSupport E d.toFun ⊆ K) {N : ℕ}
    (hN : ∀ x : G, (K ∩ rangeFiber G x).Finite ∧ (K ∩ rangeFiber G x).ncard ≤ N) (x : G) :
    (CompactlySupportedSection.rangeSupportFinset d x).card ≤ N := by
  have : Finite ↑(K ∩ rangeFiber G x) := (hN x).1.to_subtype
  let incl : CompactlySupportedSection.rangeSupportFinset d x → ↑(K ∩ rangeFiber G x) :=
    fun α ↦ ⟨α.val.val, ⟨hdK
        (CompactlySupportedSection.mem_rangeSupportFinset_iff.mp α.property), α.val.property⟩⟩
  have hinj : Function.Injective incl := fun α₁ α₂ h ↦
    Subtype.ext (Subtype.ext (congrArg (Subtype.val : ↑(K ∩ _) → Quiver.Total G) h))
  have hle := Nat.card_le_card_of_injective incl hinj
  simp only [Nat.card_eq_fintype_card, Fintype.card_coe] at hle
  rw [Nat.card_coe_set_eq] at hle
  exact hle.trans (hN x).2

/-- **Open-support approximation under topological amenability** (Brown–Exel–Fuller–Pitts–Reznikoff
2021, Theorem 4.2 and 2024 Corrigendum): if $G$ is a topologically amenable locally compact
Hausdorff étale groupoid, `E : Twist G`, and $a \in C_r^*(\Sigma; G)$ has open support
$U = \mathrm{supp}(a)$, then $a$ lies in the reduced-norm closure of
`sectionsSupportedIn E (openSupport a)`. -/
theorem mem_closure_sectionsSupportedIn_of_isTopologicallyAmenable
    (hamen : IsTopologicallyAmenable G) (E : Twist G) (a : ReducedGroupoidCStar E) :
    a ∈ closure (sectionsSupportedIn E (openSupport a)) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨f, hf_dist⟩ :=
    Metric.denseRange_iff.mp (denseRange_toReducedGroupoidCStar E) a (ε / 4) (by positivity)
  rw [dist_eq_norm] at hf_dist
  have hiNorm_pos : 0 < f.iNorm + 1 := by linarith [f.iNorm_nonneg]
  let δ₁ : ℝ := ε / (4 * (f.iNorm + 1))
  have hδ₁_pos : 0 < δ₁ := by positivity
  obtain ⟨ξ, hξ_cont, hξ_supp, _, hξ_norm, hξ_approx⟩ :=
    hamen (sectionSupport E f.toFun) f.hasCompactSupport_toFun δ₁ hδ₁_pos
  let k : Quiver.Total G → ℂ := fun γ ↦ (groupoidConvSymm ξ γ : ℂ)
  have hkpd : IsGroupoidPositiveDefinite k := isGroupoidPositiveDefinite_groupoidConvSymm hξ_supp
  have hkcont : Continuous k :=
    Complex.continuous_ofReal.comp (continuous_groupoidConvSymm hξ_cont hξ_supp)
  have hksupp : HasCompactSupport k := by
    have hcomp := hasCompactSupport_groupoidConvSymm hξ_cont hξ_supp
    have hts : tsupport k = tsupport (groupoidConvSymm ξ) := by
      simp only [k, tsupport, Function.support, ne_eq, Complex.ofReal_eq_zero]
    rwa [HasCompactSupport, hts]
  have hkbdd : ∀ γ : Quiver.Total G, ‖k γ‖ ≤ 1 := norm_groupoidConvSymm_le_one hξ_supp hξ_norm
  let M_k := schurMultiplier E k hkpd hkcont ⟨1, hkbdd⟩
  have hMk_norm : ‖M_k‖ ≤ 1 :=
    norm_schurMultiplier_le E k hkpd hkcont ⟨1, hkbdd⟩ zero_le_one fun x ↦ hkbdd (gunit x)
  have hMk_diff_f : ‖M_k (toReducedGroupoidCStar E f) - toReducedGroupoidCStar E f‖ < ε / 4 := by
    rw [schurMultiplier_toReducedGroupoidCStar, ← map_sub (toReducedGroupoidCStar E),
      ← CompactlySupportedSection.reducedNorm_def]
    let d := f.smulFun k hkcont - f
    have hd_apply : ∀ γ : Quiver.Total G, d γ = (k γ - 1) • f γ := fun γ ↦ by
      change (f.smulFun k hkcont - f) γ = (k γ - 1) • f γ
      rw [CompactlySupportedSection.sub_apply, CompactlySupportedSection.smulFun_apply,
        sub_smul, one_smul]
    have hd_point : ∀ γ : Quiver.Total G, ‖d γ‖ ≤ δ₁ * ‖f γ‖ := fun γ ↦ by
      by_cases hf0 : f γ = 0
      · rw [hd_apply, hf0, smul_zero, norm_zero, mul_zero]
      · have hγK : γ ∈ sectionSupport E f.toFun := subset_closure hf0
        rw [hd_apply, norm_smul]
        have hnorm_sub : ‖k γ - 1‖ ≤ δ₁ := by
          have hk_sub : k γ - 1 = ((groupoidConvSymm ξ γ - 1 : ℝ) : ℂ) := by simp [k]
          rw [hk_sub, Complex.norm_real, Real.norm_eq_abs]
          exact (hξ_approx γ hγK).le
        exact mul_le_mul_of_nonneg_right hnorm_sub (norm_nonneg _)
    have hd_supp : sectionSupport E d.toFun ⊆ sectionSupport E f.toFun :=
      closure_mono fun γ hγ ↦ fun hf0 ↦
        hγ (by rw [hd_apply, hf0, smul_zero])
    have hd_iNorm : d.iNorm ≤ δ₁ * f.iNorm := by
      refine iNorm_le_of_forall_fiber_le d (mul_nonneg hδ₁_pos.le f.iNorm_nonneg)
        (fun x ↦ ?_) (fun x ↦ ?_)
      · have hsub : CompactlySupportedSection.sourceSupportFinset d x ⊆
            CompactlySupportedSection.sourceSupportFinset f x := fun η hη ↦ by
          rw [CompactlySupportedSection.mem_sourceSupportFinset_iff] at hη ⊢
          exact hd_supp hη
        rw [CompactlySupportedSection.sourceL1Norm_eq_sum_of_subset d x hsub]
        calc ∑ η ∈ CompactlySupportedSection.sourceSupportFinset f x, ‖d η.val‖
            ≤ ∑ η ∈ CompactlySupportedSection.sourceSupportFinset f x, δ₁ * ‖f η.val‖ :=
              Finset.sum_le_sum fun η _ ↦ hd_point η.val
          _ = δ₁ * f.sourceL1Norm x := (Finset.mul_sum _ _ _).symm
          _ ≤ δ₁ * f.iNorm := mul_le_mul_of_nonneg_left (f.sourceL1Norm_le_iNorm x) hδ₁_pos.le
      · have hsub : CompactlySupportedSection.rangeSupportFinset d x ⊆
            CompactlySupportedSection.rangeSupportFinset f x := fun α hα ↦ by
          rw [CompactlySupportedSection.mem_rangeSupportFinset_iff] at hα ⊢
          exact hd_supp hα
        rw [CompactlySupportedSection.rangeL1Norm_eq_sum_of_subset d x hsub]
        calc ∑ α ∈ CompactlySupportedSection.rangeSupportFinset f x, ‖d α.val‖
            ≤ ∑ α ∈ CompactlySupportedSection.rangeSupportFinset f x, δ₁ * ‖f α.val‖ :=
              Finset.sum_le_sum fun α _ ↦ hd_point α.val
          _ = δ₁ * f.rangeL1Norm x := (Finset.mul_sum _ _ _).symm
          _ ≤ δ₁ * f.iNorm := mul_le_mul_of_nonneg_left (f.rangeL1Norm_le_iNorm x) hδ₁_pos.le
    calc d.reducedNorm ≤ d.iNorm := d.reducedNorm_le_iNorm
      _ ≤ δ₁ * f.iNorm := hd_iNorm
      _ < δ₁ * (f.iNorm + 1) := mul_lt_mul_of_pos_left (lt_add_one f.iNorm) hδ₁_pos
      _ = ε / 4 := by dsimp only [δ₁]; field_simp
  have hMk_dist : ‖a - M_k a‖ < 3 * ε / 4 := by
    have h1 : ‖M_k (toReducedGroupoidCStar E f) - M_k a‖ < ε / 4 := by
      rw [← map_sub]
      calc ‖M_k (toReducedGroupoidCStar E f - a)‖
          ≤ ‖M_k‖ * ‖toReducedGroupoidCStar E f - a‖ := M_k.le_opNorm _
        _ ≤ 1 * ‖toReducedGroupoidCStar E f - a‖ :=
            mul_le_mul_of_nonneg_right hMk_norm (norm_nonneg _)
        _ = ‖a - toReducedGroupoidCStar E f‖ := by rw [one_mul, norm_sub_rev]
        _ < ε / 4 := hf_dist
    have htri : ‖a - M_k a‖ ≤ ‖a - toReducedGroupoidCStar E f‖ +
        ‖M_k (toReducedGroupoidCStar E f) - toReducedGroupoidCStar E f‖ +
        ‖M_k (toReducedGroupoidCStar E f) - M_k a‖ := by
      have heq : a - M_k a = (a - toReducedGroupoidCStar E f) +
          (toReducedGroupoidCStar E f - M_k (toReducedGroupoidCStar E f)) +
          (M_k (toReducedGroupoidCStar E f) - M_k a) := by abel
      rw [heq]
      have h2 := norm_add_le (a - toReducedGroupoidCStar E f)
        (toReducedGroupoidCStar E f - M_k (toReducedGroupoidCStar E f))
      rw [norm_sub_rev (toReducedGroupoidCStar E f)] at h2
      exact (norm_add_le _ _).trans (add_le_add h2 le_rfl)
    linarith
  let h : CompactlySupportedSection E := (fourierCoeff a).compactlySupportedSmul k hkcont hksupp
  have hMk_eq : M_k a = toReducedGroupoidCStar E h :=
    schurMultiplier_eq_toReducedGroupoidCStar_of_hasCompactSupport E k hkpd hkcont hksupp ⟨1, hkbdd⟩
      a
  let U := openSupport a
  have h_open_sub : sectionOpenSupport E h.toFun ⊆ U :=
    ((fourierCoeff a).sectionOpenSupport_compactlySupportedSmul_subset k hkcont hksupp).trans
      (openSupport_eq_sectionOpenSupport a).symm.subset
  obtain ⟨N, hN1, hN⟩ := exists_ncard_inter_fiber_le h.hasCompactSupport_toFun
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  let δ₂ : ℝ := ε / (6 * (N : ℝ))
  have hδ₂_pos : 0 < δ₂ := by positivity
  let C_δ : Set (Quiver.Total G) := {γ : Quiver.Total G | δ₂ ≤ ‖h γ‖}
  have hCδ_closed : IsClosed C_δ :=
    isClosed_le continuous_const h.continuous_toFun.continuous_norm
  have hCδ_sub_K : C_δ ⊆ sectionSupport E h.toFun := fun γ hγ ↦
    subset_closure fun h0 ↦ by
      have : δ₂ ≤ ‖h γ‖ := hγ
      rw [h0, norm_zero] at this
      linarith
  have hCδ_comp : IsCompact C_δ :=
    h.hasCompactSupport_toFun.of_isClosed_subset hCδ_closed hCδ_sub_K
  have hCδ_sub_U : C_δ ⊆ U := fun γ hγ ↦
    h_open_sub fun h0 ↦ by
      have : δ₂ ≤ ‖h γ‖ := hγ
      rw [h0, norm_zero] at this
      linarith
  obtain ⟨ψ, hψ1, _, hψU, hψ01⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hCδ_comp (isOpen_openSupport a) hCδ_sub_U
  let g := CompactlySupportedSection.smulRealContinuousMap ψ h
  have hg_mem : toReducedGroupoidCStar E g ∈ sectionsSupportedIn E U :=
    ⟨g, (CompactlySupportedSection.sectionSupport_smulRealContinuousMap_subset ψ h).trans
      (Set.inter_subset_left.trans hψU), rfl⟩
  let q := h - g
  have hq_eq : ∀ γ : Quiver.Total G, q γ = ((1 - ψ γ : ℝ) : ℂ) • h γ := fun γ ↦ by
    change (h - CompactlySupportedSection.smulRealContinuousMap ψ h) γ = _
    rw [CompactlySupportedSection.sub_apply,
      CompactlySupportedSection.smulRealContinuousMap_apply,
      Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
  have hq_supp : sectionSupport E q.toFun ⊆ sectionSupport E h.toFun :=
    closure_mono fun γ hγ ↦ fun hh0 ↦
      hγ (by rw [hq_eq, hh0, smul_zero])
  have hq_point : ∀ γ : Quiver.Total G, ‖q γ‖ ≤ δ₂ := fun γ ↦ by
    rw [hq_eq, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr (hψ01 γ).2)]
    by_cases hγC : γ ∈ C_δ
    · rw [hψ1 hγC, Pi.one_apply, sub_self, zero_mul]
      exact hδ₂_pos.le
    · have hlt : ‖h γ‖ < δ₂ := not_le.mp hγC
      have hle1 : 1 - ψ γ ≤ 1 := sub_le_self 1 (hψ01 γ).1
      calc (1 - ψ γ) * ‖h γ‖
          ≤ 1 * δ₂ := mul_le_mul hle1 hlt.le (norm_nonneg _) zero_le_one
        _ = δ₂ := one_mul δ₂
  have hq_iNorm : q.iNorm ≤ ε / 6 := by
    refine iNorm_le_of_forall_fiber_le q (by positivity) (fun x ↦ ?_) (fun x ↦ ?_)
    · have hcard := card_sourceSupportFinset_le_of_subset q hq_supp
        (fun y ↦ ⟨(hN y).1, (hN y).2.1⟩) x
      calc q.sourceL1Norm x
          ≤ ∑ _ ∈ CompactlySupportedSection.sourceSupportFinset q x, δ₂ :=
            Finset.sum_le_sum fun η _ ↦ hq_point η.val
        _ = ((CompactlySupportedSection.sourceSupportFinset q x).card : ℝ) * δ₂ := by simp
        _ ≤ (N : ℝ) * δ₂ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hδ₂_pos.le
        _ = ε / 6 := by dsimp only [δ₂]; field_simp
    · have hcard := card_rangeSupportFinset_le_of_subset q hq_supp
        (fun y ↦ (hN y).2.2) x
      calc q.rangeL1Norm x
          ≤ ∑ _ ∈ CompactlySupportedSection.rangeSupportFinset q x, δ₂ :=
            Finset.sum_le_sum fun α _ ↦ hq_point α.val
        _ = ((CompactlySupportedSection.rangeSupportFinset q x).card : ℝ) * δ₂ := by simp
        _ ≤ (N : ℝ) * δ₂ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hδ₂_pos.le
        _ = ε / 6 := by dsimp only [δ₂]; field_simp
  have hhg_dist : ‖toReducedGroupoidCStar E h - toReducedGroupoidCStar E g‖ ≤ ε / 6 := by
    rw [← map_sub (toReducedGroupoidCStar E), ← CompactlySupportedSection.reducedNorm_def]
    exact q.reducedNorm_le_iNorm.trans hq_iNorm
  refine ⟨toReducedGroupoidCStar E g, hg_mem, ?_⟩
  rw [dist_eq_norm]
  rw [hMk_eq] at hMk_dist
  have htri : ‖a - toReducedGroupoidCStar E g‖ ≤
      ‖a - toReducedGroupoidCStar E h‖ +
        ‖toReducedGroupoidCStar E h - toReducedGroupoidCStar E g‖ := by
    have heq : a - toReducedGroupoidCStar E g =
        (a - toReducedGroupoidCStar E h) +
          (toReducedGroupoidCStar E h - toReducedGroupoidCStar E g) := by abel
    rw [heq]
    exact norm_add_le _ _
  linarith

end OpenSupportApproximation

end CStarAlgebra.EtaleGroupoid
