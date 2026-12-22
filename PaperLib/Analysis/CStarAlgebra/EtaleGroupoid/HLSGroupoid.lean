/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CStarAlgebra.EtaleGroupoid.ReducedCStar
public import PaperLib.Analysis.CStarAlgebra.EtaleGroupoid.FreeGroup
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.NonUnital
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Topology.Compactification.OnePoint.Basic
import PaperLib.Analysis.InnerProductSpace.OperatorConvex.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# Higson--Lafforgue--Skandalis Groupoids and Failure of Open-Support Approximation

Given a discrete group $\Gamma$ and an antitone sequence $(K_n)_{n \in \mathbb{N}}$ of normal
subgroups with $\bigcap_{n \in \mathbb{N}} K_n = \{1\}$, this module constructs the
Higson--Lafforgue--Skandalis (HLS) locally compact Hausdorff étale groupoid
$G_{\mathrm{HLS}} = \bigsqcup_{x \in \mathbb{N} \cup \{\infty\}} \Gamma_x$ over the one-point
compactification $\mathbb{N} \cup \{\infty\}$ and proves under standard Lean axioms that
open-support approximation in $C_r^*(G_{\mathrm{HLS}})$ fails for $\Gamma = \mathbb{F}_2$:

1. **Construction of `HLSGroupoid`**:
   unit space `HLSGroupoid Γ K` modeled on `OnePoint ℕ`, fiber groups $\Gamma_n = \Gamma / K_n$
   for $n \in \mathbb{N}$ and $\Gamma_\infty = \Gamma$, the locally compact étale quotient
   topology on arrows induced by $(\mathbb{N} \cup \{\infty\}) \times \Gamma \to
   \bigsqcup_x \Gamma_x$, Hausdorffness under $\bigcap_n K_n = \{1\}$, clopen bisections
   `hlsClopenBisection`, and isolated clopen singletons at finite levels
   (`isClopen_singleton_of_some`).
2. **Open invariant subgroupoid `hlsOpenInvariantSubgroupoid`**:
   $G_{\mathbb{N}} = \bigsqcup_{n \in \mathbb{N}} \Gamma_n$ is open and invariant, and every
   compact subset $C \subseteq G_{\mathbb{N}}$ lies in $\bigsqcup_{n \le N_0} \Gamma_n$ for
   sufficiently large $N_0 \in \mathbb{N}$.
3. **Failure of open-support approximation on $G_{\mathrm{HLS}}(\mathbb{F}_2)$**:
   for $\Gamma = \mathbb{F}_2$ and its $2$-adic Sanov congruence subgroups, applying
   $\varphi(t) = \max\{0, t - 2\sqrt{3}\}$ via non-unital continuous functional calculus to the
   symmetric generator sum $f_0 \in C_c(G_{\mathrm{HLS}})$ produces an element
   $a_{\mathrm{HLS}} = \varphi(\Pi(f_0)) \in C_r^*(G_{\mathrm{HLS}})$ whose open support lies in
   $G_{\mathbb{N}}$ (by Kesten's spectral bound $\|\pi_\infty(\Pi(f_0))\| \le 2\sqrt{3}$), while
   $\|\pi_n(a_{\mathrm{HLS}})\| \ge 4 - 2\sqrt{3} > 0$ on every finite fiber $n \in \mathbb{N}$,
   so $a_{\mathrm{HLS}} \notin \overline{C_c(G_{\mathbb{N}})}^{\|\cdot\|_r}$.

## Main declarations

* `CStarAlgebra.EtaleGroupoid.HLSGroupoid`, `CStarAlgebra.EtaleGroupoid.HLSFiberGroup`,
  `CStarAlgebra.EtaleGroupoid.hlsQuotHom`, `CStarAlgebra.EtaleGroupoid.hlsProj`,
  `CStarAlgebra.EtaleGroupoid.instIsEtaleGroupoidHLSGroupoid`,
  `CStarAlgebra.EtaleGroupoid.instLocallyCompactSpaceTotalHLSGroupoid`,
  `CStarAlgebra.EtaleGroupoid.t2Space_total_hlsGroupoid`,
  `CStarAlgebra.EtaleGroupoid.isEtaleGroupoid_hlsGroupoid`.
* `CStarAlgebra.EtaleGroupoid.hlsClopenBisection`,
  `CStarAlgebra.EtaleGroupoid.isClopen_hlsClopenBisection`,
  `CStarAlgebra.EtaleGroupoid.isOpenBisection_hlsClopenBisection`,
  `CStarAlgebra.EtaleGroupoid.isClopen_singleton_of_some`,
  `CStarAlgebra.EtaleGroupoid.isOpenBisection_singleton_of_some`.
* `CStarAlgebra.EtaleGroupoid.hlsOpenInvariantSubgroupoid`,
  `CStarAlgebra.EtaleGroupoid.isOpen_hlsOpenInvariantSubgroupoid`,
  `CStarAlgebra.EtaleGroupoid.isInvariant_hlsOpenInvariantSubgroupoid`,
  `CStarAlgebra.EtaleGroupoid.exists_nat_bound_of_compact_subset_hlsOpenInvariantSubgroupoid`.
* `CStarAlgebra.EtaleGroupoid.HLSFreeGroupTwo`, `CStarAlgebra.EtaleGroupoid.hlsGeneratorSection`,
  `CStarAlgebra.EtaleGroupoid.hlsSymmetricSumSection`,
  `CStarAlgebra.EtaleGroupoid.hlsNonApproxElement`,
  `CStarAlgebra.EtaleGroupoid.fiberRepOfCStar_infty_hlsNonApproxElement`,
  `CStarAlgebra.EtaleGroupoid.fourierCoeff_hlsNonApproxElement_of_infty`,
  `CStarAlgebra.EtaleGroupoid.openSupport_hlsNonApproxElement`,
  `CStarAlgebra.EtaleGroupoid.norm_fiberRepOfCStar_hlsNonApproxElement_ge`,
  `CStarAlgebra.EtaleGroupoid.not_mem_closure_hlsNonApproxElement`,
  `CStarAlgebra.EtaleGroupoid.not_mem_closure_sectionsSupportedIn_hlsNonApproxElement`.

## References

* N. Higson, V. Lafforgue, and G. Skandalis, *Counterexamples to the Baum--Connes conjecture*,
  Geom. Funct. Anal. **12** (2002), no. 2, 330--354.
* R. Willett, *A non-amenable groupoid whose maximal and reduced $C^*$-algebras are the same*,
  Houston J. Math. **41** (2015), no. 3, 857--878.
* H. Kesten, *Symmetric random walks on groups*, Trans. Amer. Math. Soc. **92** (1959),
  336--354.
* J. Renault, *Cartan subalgebras in $C^*$-algebras*, Irish Math. Soc. Bull. **61** (2008),
  29--63.
* Adam H. Fuller, Pradyut Karmakar, *Fourier coefficients and rapid decay in reduced groupoid
  C*-algebras*, arXiv:2412.05410 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped Topology InnerProductSpace OnePoint ComplexStarModule
open Filter CategoryTheory

namespace CStarAlgebra.EtaleGroupoid

section HLSConstruction

/-- Unit space of the Higson--Lafforgue--Skandalis groupoid over $\mathbb{N} \cup \{\infty\}$. -/
@[ext]
structure HLSGroupoid (Γ : Type*) [Group Γ] (K : ℕ → Subgroup Γ) where
  /-- Underlying point in the one-point compactification $\mathbb{N} \cup \{\infty\}$. -/
  toOnePoint : OnePoint ℕ

variable (Γ : Type*) [Group Γ] (K : ℕ → Subgroup Γ)

/-- Fiber group $\Gamma_x$ over $x \in \mathbb{N} \cup \{\infty\}$: $\Gamma_n = \Gamma / K_n$
for $x = \mathrm{some}\, n$ and $\Gamma_\infty = \Gamma$ for $x = \infty$. -/
@[expose]
def HLSFiberGroup : OnePoint ℕ → Type _
  | OnePoint.some n => Γ ⧸ K n
  | OnePoint.infty => Γ

/-- Group structure on each fiber $\Gamma_x$ of the HLS bundle. -/
instance instGroupHLSFiberGroup [∀ n : ℕ, (K n).Normal] (x : OnePoint ℕ) :
    Group (HLSFiberGroup Γ K x) :=
  match x with
  | OnePoint.some n => QuotientGroup.Quotient.group (K n)
  | OnePoint.infty => ‹Group Γ›

/-- Canonical quotient homomorphism $\Gamma \to^* \Gamma_x$ for
$x \in \mathbb{N} \cup \{\infty\}$. -/
def hlsQuotHom [∀ n : ℕ, (K n).Normal] (x : OnePoint ℕ) : Γ →* HLSFiberGroup Γ K x :=
  match x with
  | OnePoint.some n => QuotientGroup.mk' (K n)
  | OnePoint.infty => MonoidHom.id Γ

/-- Evaluation of `hlsQuotHom` at a finite point `OnePoint.some n`. -/
@[simp, grind =]
theorem hlsQuotHom_some [∀ n : ℕ, (K n).Normal] (n : ℕ) (g : Γ) :
    hlsQuotHom Γ K (OnePoint.some n) g = QuotientGroup.mk' (K n) g := by rfl

/-- Evaluation of `hlsQuotHom` at `OnePoint.infty`. -/
@[simp, grind =]
theorem hlsQuotHom_infty [∀ n : ℕ, (K n).Normal] (g : Γ) :
    hlsQuotHom Γ K OnePoint.infty g = g := by rfl

/-- Surjectivity of the canonical fiber quotient map $\Gamma \to \Gamma_x$. -/
theorem surjective_hlsQuotHom [∀ n : ℕ, (K n).Normal] (x : OnePoint ℕ) :
    Function.Surjective (hlsQuotHom Γ K x) :=
  match x with
  | OnePoint.some n => QuotientGroup.mk'_surjective (K n)
  | OnePoint.infty => Function.surjective_id

/-- Topology on the unit space `HLSGroupoid Γ K` induced from `OnePoint ℕ`. -/
instance instTopologicalSpaceHLSGroupoid : TopologicalSpace (HLSGroupoid Γ K) :=
  TopologicalSpace.induced (HLSGroupoid.toOnePoint (Γ := Γ) (K := K)) inferInstance

/-- Compactness of the unit space `HLSGroupoid Γ K`. -/
instance instCompactSpaceHLSGroupoid : CompactSpace (HLSGroupoid Γ K) := by
  rw [← isCompact_univ_iff]
  have heq : (Set.univ : Set (HLSGroupoid Γ K)) =
      (HLSGroupoid.mk : OnePoint ℕ → HLSGroupoid Γ K) '' Set.univ := by ext ⟨x⟩; simp
  rw [heq]
  exact isCompact_univ.image (continuous_induced_rng.mpr continuous_id)

/-- Hausdorffness of the unit space `HLSGroupoid Γ K`. -/
instance instT2SpaceHLSGroupoid : T2Space (HLSGroupoid Γ K) := by
  refine ⟨fun ⟨x⟩ ⟨y⟩ hxy ↦ ?_⟩
  have hne : x ≠ y := fun h ↦ hxy (congrArg HLSGroupoid.mk h)
  obtain ⟨U, V, hUo, hVo, hxU, hyV, hUV⟩ := t2_separation hne
  exact ⟨HLSGroupoid.toOnePoint ⁻¹' U, HLSGroupoid.toOnePoint ⁻¹' V,
    isOpen_induced hUo, isOpen_induced hVo, hxU, hyV, hUV.preimage _⟩

/-- Category structure on the bundle of groups `HLSGroupoid Γ K`, following the `SingleObj`
composition convention `f ≫ g = g * f` so that geometric multiplication satisfies
`gmul α β = α * β`. -/
instance instCategoryHLSGroupoid [∀ n : ℕ, (K n).Normal] : Category (HLSGroupoid Γ K) where
  Hom x y := {g : HLSFiberGroup Γ K x.toOnePoint // x = y}
  id _ := ⟨1, rfl⟩
  comp f g := ⟨(f.property ▸ g.val) * f.val, f.property.trans g.property⟩
  id_comp f := by rcases f with ⟨g, rfl⟩; simp
  comp_id f := by rcases f with ⟨g, rfl⟩; simp
  assoc f g h := by
    rcases f with ⟨g₁, rfl⟩; rcases g with ⟨g₂, rfl⟩; rcases h with ⟨g₃, rfl⟩
    simp [mul_assoc]

/-- Groupoid structure on `HLSGroupoid Γ K`. -/
instance instIsGroupoidHLSGroupoid [∀ n : ℕ, (K n).Normal] : IsGroupoid (HLSGroupoid Γ K) where
  all_isIso f := ⟨⟨⟨f.property ▸ f.val⁻¹, f.property.symm⟩,
    by rcases f with ⟨g, rfl⟩; exact Subtype.ext (inv_mul_cancel g),
    by rcases f with ⟨g, rfl⟩; exact Subtype.ext (mul_inv_cancel g)⟩⟩

/-- Canonical surjection $(\mathbb{N} \cup \{\infty\}) \times \Gamma \to G_{\mathrm{HLS}}$
sending $(x, g)$ to the image of $g$ in the fiber $\Gamma_x$. -/
def hlsProj [∀ n : ℕ, (K n).Normal] (p : OnePoint ℕ × Γ) : Quiver.Total (HLSGroupoid Γ K) :=
  ⟨⟨p.1⟩, ⟨p.1⟩, ⟨hlsQuotHom Γ K p.1 p.2, rfl⟩⟩

/-- Definitional formula for `hlsProj`. -/
theorem hlsProj_def [∀ n : ℕ, (K n).Normal] (p : OnePoint ℕ × Γ) :
    hlsProj Γ K p = ⟨⟨p.1⟩, ⟨p.1⟩, ⟨hlsQuotHom Γ K p.1 p.2, rfl⟩⟩ := by rfl

/-- Source of `hlsProj Γ K p`. -/
@[simp, grind =]
theorem hlsProj_left [∀ n : ℕ, (K n).Normal] (p : OnePoint ℕ × Γ) :
    (hlsProj Γ K p).left = ⟨p.1⟩ := by rfl

/-- Target of `hlsProj Γ K p`. -/
@[simp, grind =]
theorem hlsProj_right [∀ n : ℕ, (K n).Normal] (p : OnePoint ℕ × Γ) :
    (hlsProj Γ K p).right = ⟨p.1⟩ := by rfl

/-- `hlsProj` sends the identity element `(x, 1)` to the unit arrow `gunit ⟨x⟩`. -/
@[simp, grind =]
theorem hlsProj_one [∀ n : ℕ, (K n).Normal] (x : OnePoint ℕ) :
    hlsProj Γ K (x, 1) = gunit ⟨x⟩ := by cases x <;> rfl

/-- `hlsProj` intertwines group multiplication in each fiber with geometric arrow multiplication
`gmul`. -/
@[simp, grind =]
theorem gmul_hlsProj [∀ n : ℕ, (K n).Normal] (x : OnePoint ℕ) (g₁ g₂ : Γ)
    (h : (hlsProj Γ K (x, g₁)).left = (hlsProj Γ K (x, g₂)).right) :
    gmul (hlsProj Γ K (x, g₁)) (hlsProj Γ K (x, g₂)) h = hlsProj Γ K (x, g₁ * g₂) := by
  rw [gmul_congr (hlsProj_def Γ K (x, g₁)) (hlsProj_def Γ K (x, g₂)) h rfl, hlsProj_def]
  simp only [gmul_mk]
  congr 1
  apply Subtype.ext
  exact (map_mul (hlsQuotHom Γ K x) g₁ g₂).symm

/-- `hlsProj` intertwines group inversion with groupoid inversion `ginv`. -/
@[simp, grind =]
theorem ginv_hlsProj [∀ n : ℕ, (K n).Normal] (x : OnePoint ℕ) (g : Γ) :
    ginv (hlsProj Γ K (x, g)) = hlsProj Γ K (x, g⁻¹) := by
  have hcancel :
      gmul (ginv (hlsProj Γ K (x, g))) (hlsProj Γ K (x, g)) rfl =
        gmul (hlsProj Γ K (x, g⁻¹)) (hlsProj Γ K (x, g)) (by simp) := by
    rw [ginv_gmul_cancel, gmul_hlsProj, inv_mul_cancel, hlsProj_one, hlsProj_left]
  exact gmul_right_cancel hcancel

private lemma hlsQuotHom_eq_of_hlsProj_eq [∀ n : ℕ, (K n).Normal] {x : OnePoint ℕ} {g₁ g₂ : Γ}
    (h : hlsProj Γ K (x, g₁) = hlsProj Γ K (x, g₂)) :
    hlsQuotHom Γ K x g₁ = hlsQuotHom Γ K x g₂ := by
  injection h with _ _ hhom
  exact congrArg Subtype.val hhom

/-- Surjectivity of `hlsProj`. -/
theorem surjective_hlsProj [∀ n : ℕ, (K n).Normal] :
    Function.Surjective (hlsProj Γ K) := by
  rintro ⟨⟨x⟩, ⟨y⟩, ⟨h, hxy⟩⟩
  have hy : x = y := congrArg HLSGroupoid.toOnePoint hxy
  subst hy
  obtain ⟨g, rfl⟩ := surjective_hlsQuotHom Γ K x h
  exact ⟨(x, g), rfl⟩

/-- The arrow space of `HLSGroupoid Γ K` carries the quotient topology induced by `hlsProj Γ K`
from `(OnePoint ℕ) × Γ` (with discrete topology on `Γ`). -/
instance instTopologicalSpaceTotalHLSGroupoid [∀ n : ℕ, (K n).Normal] :
    TopologicalSpace (Quiver.Total (HLSGroupoid Γ K)) :=
  TopologicalSpace.coinduced (hlsProj Γ K)
    (@instTopologicalSpaceProd (OnePoint ℕ) Γ inferInstance ⊥)

/-- Continuity of `hlsProj` when `Γ` carries the discrete topology. -/
theorem continuous_hlsProj [∀ n : ℕ, (K n).Normal]
    [TopologicalSpace Γ] [DiscreteTopology Γ] :
    Continuous (hlsProj Γ K) := by
  cases (DiscreteTopology.eq_bot : ‹TopologicalSpace Γ› = ⊥)
  exact continuous_coinduced_rng

private lemma isOpen_singleton_onePoint_some (n : ℕ) :
    IsOpen ({OnePoint.some n} : Set (OnePoint ℕ)) :=
  ⟨fun h ↦ False.elim (OnePoint.infty_ne_coe n h), isOpen_discrete _⟩

/-- Openness of `hlsProj` when `Γ` carries the discrete topology. -/
theorem isOpenMap_hlsProj [∀ n : ℕ, (K n).Normal]
    [TopologicalSpace Γ] [DiscreteTopology Γ] :
    IsOpenMap (hlsProj Γ K) := by
  cases (DiscreteTopology.eq_bot : ‹TopologicalSpace Γ› = ⊥)
  let _ : TopologicalSpace Γ := ⊥
  have : DiscreteTopology Γ := ⟨rfl⟩
  intro U hUo
  rw [isOpen_coinduced, isOpen_prod_iff]
  rintro x g ⟨⟨y, h⟩, hyhU, heq⟩
  have hxy : y = x := congrArg (fun γ : Quiver.Total (HLSGroupoid Γ K) ↦ γ.left.toOnePoint) heq
  subst y
  cases x with
  | coe n =>
    refine ⟨{OnePoint.some n}, {g}, isOpen_singleton_onePoint_some n,
      isOpen_discrete ({g} : Set Γ), rfl, rfl, ?_⟩
    rintro ⟨x', g'⟩ ⟨hx', hg'⟩
    simp only [Set.mem_singleton_iff] at hx' hg'
    subst x' g'
    exact ⟨(OnePoint.some n, h), hyhU, heq⟩
  | infty =>
    have hhg : h = g := by
      have h1 := hlsQuotHom_eq_of_hlsProj_eq Γ K heq
      rwa [hlsQuotHom_infty, hlsQuotHom_infty] at h1
    subst h
    obtain ⟨V, W, hVo, _, hnoneV, hgW, hVW⟩ := isOpen_prod_iff.mp hUo OnePoint.infty g hyhU
    refine ⟨V, {g}, hVo, isOpen_discrete ({g} : Set Γ), hnoneV, rfl, ?_⟩
    rintro ⟨x', g'⟩ ⟨hx'V, hg'⟩
    simp only [Set.mem_singleton_iff] at hg'
    subst g'
    exact ⟨(x', g), hVW ⟨hx'V, hgW⟩, rfl⟩

/-- `HLSGroupoid Γ K` is an étale groupoid for any sequence of normal subgroups `K`. -/
instance instIsEtaleGroupoidHLSGroupoid [∀ n : ℕ, (K n).Normal] :
    IsEtaleGroupoid (HLSGroupoid Γ K) := by
  let _ : TopologicalSpace Γ := ⊥
  have : DiscreteTopology Γ := ⟨rfl⟩
  have hopen_proj : IsOpenMap (hlsProj Γ K) := isOpenMap_hlsProj Γ K
  have hcont_proj : Continuous (hlsProj Γ K) := continuous_hlsProj Γ K
  have hsurj := surjective_hlsProj Γ K
  have hcont_left : Continuous
      (Quiver.Total.left : Quiver.Total (HLSGroupoid Γ K) → HLSGroupoid Γ K) :=
    continuous_coinduced_dom.mpr (continuous_induced_rng.mpr continuous_fst)
  have hcont_right : Continuous
      (Quiver.Total.right : Quiver.Total (HLSGroupoid Γ K) → HLSGroupoid Γ K) :=
    continuous_coinduced_dom.mpr (continuous_induced_rng.mpr continuous_fst)
  have hcont_gunit : Continuous
      (gunit : HLSGroupoid Γ K → Quiver.Total (HLSGroupoid Γ K)) := by
    have heq : (gunit : HLSGroupoid Γ K → Quiver.Total (HLSGroupoid Γ K)) =
        fun x ↦ hlsProj Γ K (x.toOnePoint, 1) := funext fun ⟨x⟩ ↦ (hlsProj_one Γ K x).symm
    rw [heq]
    exact hcont_proj.comp (continuous_induced_dom.prodMk continuous_const)
  have hcont_ginv : Continuous
      (ginv : Quiver.Total (HLSGroupoid Γ K) → Quiver.Total (HLSGroupoid Γ K)) := by
    rw [continuous_coinduced_dom]
    have hcomp :
        (ginv : Quiver.Total (HLSGroupoid Γ K) → Quiver.Total (HLSGroupoid Γ K)) ∘ hlsProj Γ K =
        hlsProj Γ K ∘ fun p : OnePoint ℕ × Γ ↦ (p.1, p.2⁻¹) :=
      funext fun ⟨x, g⟩ ↦ ginv_hlsProj Γ K x g
    rw [hcomp]
    exact hcont_proj.comp
      (continuous_fst.prodMk (continuous_of_discreteTopology.comp continuous_snd))
  have hcont_gmul : Continuous
      (fun p : {q : Quiver.Total (HLSGroupoid Γ K) × Quiver.Total (HLSGroupoid Γ K) //
        q.1.left = q.2.right} ↦ gmul p.val.1 p.val.2 p.property) := by
    rw [continuous_iff_continuousAt]
    rintro ⟨⟨γ₁, γ₂⟩, hcomp⟩
    obtain ⟨⟨x₁, g₁⟩, rfl⟩ := hsurj γ₁
    obtain ⟨⟨x₂, g₂⟩, rfl⟩ := hsurj γ₂
    cases congrArg HLSGroupoid.toOnePoint hcomp
    let U₁ : Set (Quiver.Total (HLSGroupoid Γ K)) := hlsProj Γ K '' (Set.univ ×ˢ {g₁})
    let U₂ : Set (Quiver.Total (HLSGroupoid Γ K)) := hlsProj Γ K '' (Set.univ ×ˢ {g₂})
    have hU₁o : IsOpen U₁ := hopen_proj _ (isOpen_univ.prod (isOpen_discrete _))
    have hU₂o : IsOpen U₂ := hopen_proj _ (isOpen_univ.prod (isOpen_discrete _))
    let W : Set {q : Quiver.Total (HLSGroupoid Γ K) × Quiver.Total (HLSGroupoid Γ K) //
        q.1.left = q.2.right} := Subtype.val ⁻¹' (U₁ ×ˢ U₂)
    have hWo : IsOpen W := (hU₁o.prod hU₂o).preimage continuous_subtypeVal
    have hmemW : (⟨(hlsProj Γ K (x₁, g₁), hlsProj Γ K (x₁, g₂)), hcomp⟩ :
        {q : Quiver.Total (HLSGroupoid Γ K) × Quiver.Total (HLSGroupoid Γ K) //
          q.1.left = q.2.right}) ∈ W :=
      ⟨⟨(x₁, g₁), ⟨trivial, rfl⟩, rfl⟩, ⟨(x₁, g₂), ⟨trivial, rfl⟩, rfl⟩⟩
    have hcontW : ContinuousOn
        (fun p : {q : Quiver.Total (HLSGroupoid Γ K) × Quiver.Total (HLSGroupoid Γ K) //
          q.1.left = q.2.right} ↦ gmul p.val.1 p.val.2 p.property) W := by
      have heq : Set.EqOn
          (fun p : {q : Quiver.Total (HLSGroupoid Γ K) × Quiver.Total (HLSGroupoid Γ K) //
            q.1.left = q.2.right} ↦ gmul p.val.1 p.val.2 p.property)
          (fun p ↦ hlsProj Γ K (p.val.1.left.toOnePoint, g₁ * g₂)) W := by
        rintro ⟨⟨η₁, η₂⟩, hη⟩ ⟨⟨⟨y₁, h₁⟩, ⟨_, hh₁⟩, rfl⟩, ⟨⟨y₂, h₂⟩, ⟨_, hh₂⟩, rfl⟩⟩
        simp only [Set.mem_singleton_iff] at hh₁ hh₂; subst h₁ h₂
        cases congrArg HLSGroupoid.toOnePoint hη
        exact gmul_hlsProj Γ K y₁ g₁ g₂ hη
      exact ((hcont_proj.comp ((continuous_induced_dom.comp
        (hcont_left.comp (continuous_fst.comp continuous_subtypeVal))).prodMk
          continuous_const)).continuousOn).congr heq
    exact hcontW.continuousAt (hWo.mem_nhds hmemW)
  have hlocal_homeo :
      IsLocalHomeomorph (Quiver.Total.left : Quiver.Total (HLSGroupoid Γ K) → HLSGroupoid Γ K) := by
    refine IsLocalHomeomorph.mk _ fun γ ↦ ?_
    obtain ⟨⟨x, g⟩, rfl⟩ := hsurj γ
    let B : Set (Quiver.Total (HLSGroupoid Γ K)) := hlsProj Γ K '' (Set.univ ×ˢ {g})
    have hBo : IsOpen B := hopen_proj _ (isOpen_univ.prod (isOpen_discrete _))
    let inv_map : HLSGroupoid Γ K → Quiver.Total (HLSGroupoid Γ K) :=
      fun y ↦ hlsProj Γ K (y.toOnePoint, g)
    have hinv_cont : Continuous inv_map :=
      hcont_proj.comp (continuous_induced_dom.prodMk continuous_const)
    refine ⟨{
      toFun := Quiver.Total.left, invFun := inv_map, source := B, target := Set.univ
      map_source' := fun _ _ ↦ Set.mem_univ _
      map_target' := fun y _ ↦ ⟨(y.toOnePoint, g), ⟨trivial, rfl⟩, rfl⟩
      left_inv' := by rintro _ ⟨⟨y, h⟩, ⟨_, rfl⟩, rfl⟩; rfl
      right_inv' := fun _ _ ↦ rfl
      open_source := hBo, open_target := isOpen_univ
      continuousOn_toFun := hcont_left.continuousOn, continuousOn_invFun := hinv_cont.continuousOn
    }, ⟨(x, g), ⟨trivial, rfl⟩, rfl⟩, fun _ _ ↦ rfl⟩
  exact isEtaleGroupoid_iff.mpr
    ⟨hcont_left, hcont_right, hcont_gunit, hcont_ginv, hcont_gmul, hlocal_homeo⟩

/-- Local compactness of the arrow space of `HLSGroupoid Γ K`. -/
instance instLocallyCompactSpaceTotalHLSGroupoid [∀ n : ℕ, (K n).Normal] :
    LocallyCompactSpace (Quiver.Total (HLSGroupoid Γ K)) := by
  let _ : TopologicalSpace Γ := ⊥
  have : DiscreteTopology Γ := ⟨rfl⟩
  have hopen_proj : IsOpenMap (hlsProj Γ K) := isOpenMap_hlsProj Γ K
  have hcont_proj : Continuous (hlsProj Γ K) := continuous_hlsProj Γ K
  refine ⟨fun γ U hU ↦ ?_⟩
  obtain ⟨⟨x, g⟩, rfl⟩ := surjective_hlsProj Γ K γ
  let f_g : OnePoint ℕ → Quiver.Total (HLSGroupoid Γ K) := fun y ↦ hlsProj Γ K (y, g)
  have hf_cont : Continuous f_g := hcont_proj.comp (continuous_id.prodMk continuous_const)
  obtain ⟨W, hWU, hWo, hγW⟩ := mem_nhds_iff.mp hU
  have hxW : f_g ⁻¹' W ∈ 𝓝 x := (hWo.preimage hf_cont).mem_nhds hγW
  obtain ⟨Kx, hKx_nhds, hKx_sub, hKxc⟩ := local_compact_nhds hxW
  obtain ⟨Vx, hVxK, hVxo, hxVx⟩ := mem_nhds_iff.mp hKx_nhds
  refine ⟨f_g '' Kx, ?_, ?_, hKxc.image hf_cont⟩
  · refine Filter.mem_of_superset
      ((hopen_proj _ (hVxo.prod (isOpen_discrete ({g} : Set Γ)))).mem_nhds
        ⟨(x, g), ⟨hxVx, rfl⟩, rfl⟩) ?_
    rintro _ ⟨⟨y, h⟩, ⟨hyV, hh⟩, rfl⟩
    simp only [Set.mem_singleton_iff] at hh
    subst h
    exact ⟨y, hVxK hyV, rfl⟩
  · rintro _ ⟨y, hyK, rfl⟩
    exact hWU (hKx_sub hyK)

/-- Hausdorffness of the arrow space of `HLSGroupoid Γ K` when $(K_n)$ is antitone with trivial
intersection $\bigcap_{n \in \mathbb{N}} K_n = \{1\}$. -/
theorem t2Space_total_hlsGroupoid [∀ n : ℕ, (K n).Normal]
    (hant : Antitone K) (hinter : (⋂ n : ℕ, (K n : Set Γ)) = {1}) :
    T2Space (Quiver.Total (HLSGroupoid Γ K)) := by
  let _ : TopologicalSpace Γ := ⊥
  have : DiscreteTopology Γ := ⟨rfl⟩
  have hopen_proj : IsOpenMap (hlsProj Γ K) := isOpenMap_hlsProj Γ K
  refine ⟨fun γ₁ γ₂ hne ↦ ?_⟩
  obtain ⟨⟨x₁, g₁⟩, rfl⟩ := surjective_hlsProj Γ K γ₁
  obtain ⟨⟨x₂, g₂⟩, rfl⟩ := surjective_hlsProj Γ K γ₂
  by_cases hx : x₁ = x₂
  · subst x₂
    cases x₁ with
    | coe n =>
      let U₁ : Set (Quiver.Total (HLSGroupoid Γ K)) :=
        hlsProj Γ K '' ({OnePoint.some n} ×ˢ {g₁})
      let U₂ : Set (Quiver.Total (HLSGroupoid Γ K)) :=
        hlsProj Γ K '' ({OnePoint.some n} ×ˢ {g₂})
      refine ⟨U₁, U₂,
        hopen_proj _ ((isOpen_singleton_onePoint_some n).prod (isOpen_discrete _)),
        hopen_proj _ ((isOpen_singleton_onePoint_some n).prod (isOpen_discrete _)),
        ⟨(OnePoint.some n, g₁), ⟨rfl, rfl⟩, rfl⟩,
        ⟨(OnePoint.some n, g₂), ⟨rfl, rfl⟩, rfl⟩, ?_⟩
      rw [Set.disjoint_left]
      rintro _ ⟨⟨y₁, h₁⟩, ⟨hy₁, hh₁⟩, rfl⟩ ⟨⟨y₂, h₂⟩, ⟨hy₂, hh₂⟩, heq⟩
      simp only [Set.mem_singleton_iff] at hy₁ hy₂ hh₁ hh₂
      subst y₁ y₂ h₁ h₂
      exact hne heq.symm
    | infty =>
      have hg_ne : g₁ ≠ g₂ := fun h ↦ hne (congrArg (fun g ↦ hlsProj Γ K (OnePoint.infty, g)) h)
      have hdiff_ne : g₁ * g₂⁻¹ ≠ 1 := fun h1 ↦ hg_ne (eq_of_mul_inv_eq_one h1)
      have hnot_inter : g₁ * g₂⁻¹ ∉ (⋂ n : ℕ, (K n : Set Γ)) := by
        rw [hinter, Set.mem_singleton_iff]
        exact hdiff_ne
      rw [Set.mem_iInter, not_forall] at hnot_inter
      obtain ⟨N, hN⟩ := hnot_inter
      let V : Set (OnePoint ℕ) := ({OnePoint.some n | n < N} : Set (OnePoint ℕ))ᶜ
      have hV_fin : ({OnePoint.some n | n < N} : Set (OnePoint ℕ)).Finite :=
        (Set.finite_lt_nat N).image OnePoint.some
      have hVo : IsOpen V := hV_fin.isClosed.isOpen_compl
      have hnoneV : OnePoint.infty ∈ V := by simp [V]
      let U₁ : Set (Quiver.Total (HLSGroupoid Γ K)) := hlsProj Γ K '' (V ×ˢ {g₁})
      let U₂ : Set (Quiver.Total (HLSGroupoid Γ K)) := hlsProj Γ K '' (V ×ˢ {g₂})
      refine ⟨U₁, U₂,
        hopen_proj _ (hVo.prod (isOpen_discrete _)),
        hopen_proj _ (hVo.prod (isOpen_discrete _)),
        ⟨(OnePoint.infty, g₁), ⟨hnoneV, rfl⟩, rfl⟩,
        ⟨(OnePoint.infty, g₂), ⟨hnoneV, rfl⟩, rfl⟩, ?_⟩
      rw [Set.disjoint_left]
      rintro _ ⟨⟨y₁, h₁⟩, ⟨hy₁V, hh₁⟩, rfl⟩ ⟨⟨y₂, h₂⟩, ⟨_, hh₂⟩, heq⟩
      simp only [Set.mem_singleton_iff] at hh₁ hh₂
      subst h₁ h₂
      have hy : y₁ = y₂ :=
        congrArg (fun γ : Quiver.Total (HLSGroupoid Γ K) ↦ γ.left.toOnePoint) heq.symm
      subst y₂
      cases y₁ with
      | infty => exact hne heq.symm
      | coe m =>
        have hm_ge : N ≤ m := by
          by_contra hlt
          exact hy₁V ⟨m, not_le.mp hlt, rfl⟩
        have hq_eq : (QuotientGroup.mk g₁ : Γ ⧸ K m) = QuotientGroup.mk g₂ := by
          have h1 := hlsQuotHom_eq_of_hlsProj_eq Γ K heq.symm
          rwa [hlsQuotHom_some, hlsQuotHom_some, QuotientGroup.mk'_apply,
            QuotientGroup.mk'_apply] at h1
        have hinv_eq : (QuotientGroup.mk g₁⁻¹ : Γ ⧸ K m) = QuotientGroup.mk g₂⁻¹ :=
          congrArg Inv.inv hq_eq
        have hinv_mem : g₁ * g₂⁻¹ ∈ K m := by
          have hmem := QuotientGroup.eq.mp hinv_eq
          rwa [inv_inv] at hmem
        exact hN (hant hm_ge hinv_mem)
  · obtain ⟨W₁, W₂, hW₁o, hW₂o, hx₁W₁, hx₂W₂, hW₁₂⟩ := t2_separation hx
    refine ⟨hlsProj Γ K '' (W₁ ×ˢ Set.univ), hlsProj Γ K '' (W₂ ×ˢ Set.univ),
      hopen_proj _ (hW₁o.prod isOpen_univ), hopen_proj _ (hW₂o.prod isOpen_univ),
      ⟨(x₁, g₁), ⟨hx₁W₁, trivial⟩, rfl⟩, ⟨(x₂, g₂), ⟨hx₂W₂, trivial⟩, rfl⟩, ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨⟨y₁, h₁⟩, ⟨hy₁W₁, _⟩, rfl⟩ ⟨⟨y₂, h₂⟩, ⟨hy₂W₂, _⟩, heq⟩
    have hy : y₁ = y₂ :=
      congrArg (fun γ : Quiver.Total (HLSGroupoid Γ K) ↦ γ.left.toOnePoint) heq.symm
    subst y₂
    exact Set.disjoint_left.mp hW₁₂ hy₁W₁ hy₂W₂

/-- The HLS groupoid is a locally compact Hausdorff étale groupoid whenever $(K_n)$ is antitone
with $\bigcap_{n \in \mathbb{N}} K_n = \{1\}$. -/
theorem isEtaleGroupoid_hlsGroupoid [∀ n : ℕ, (K n).Normal]
    (hant : Antitone K) (hinter : (⋂ n : ℕ, (K n : Set Γ)) = {1}) :
    IsEtaleGroupoid (HLSGroupoid Γ K) ∧
      T2Space (Quiver.Total (HLSGroupoid Γ K)) ∧
      LocallyCompactSpace (Quiver.Total (HLSGroupoid Γ K)) :=
  ⟨inferInstance, t2Space_total_hlsGroupoid Γ K hant hinter, inferInstance⟩

/-- Basic bisection $U_{V, g} = \mathrm{hlsProj}(V \times \{g\})$ in `HLSGroupoid Γ K` associated
with $V \subseteq \mathbb{N} \cup \{\infty\}$ and $g \in \Gamma$. -/
def hlsClopenBisection [∀ n : ℕ, (K n).Normal] (V : Set (OnePoint ℕ)) (g : Γ) :
    Set (Quiver.Total (HLSGroupoid Γ K)) :=
  hlsProj Γ K '' (V ×ˢ {g})

/-- Definitional formula for `hlsClopenBisection`. -/
theorem hlsClopenBisection_def [∀ n : ℕ, (K n).Normal] (V : Set (OnePoint ℕ)) (g : Γ) :
    hlsClopenBisection Γ K V g = hlsProj Γ K '' (V ×ˢ {g}) := by rfl

/-- Membership characterization for `hlsClopenBisection`. -/
@[simp, grind =]
theorem mem_hlsClopenBisection_iff [∀ n : ℕ, (K n).Normal] {V : Set (OnePoint ℕ)} {g : Γ}
    {γ : Quiver.Total (HLSGroupoid Γ K)} :
    γ ∈ hlsClopenBisection Γ K V g ↔ ∃ x ∈ V, hlsProj Γ K (x, g) = γ := by
  simp [hlsClopenBisection]

/-- Openness of `hlsClopenBisection Γ K V g` when `V` is open. -/
theorem isOpen_hlsClopenBisection [∀ n : ℕ, (K n).Normal] {V : Set (OnePoint ℕ)}
    (hVo : IsOpen V) (g : Γ) : IsOpen (hlsClopenBisection Γ K V g) := by
  let _ : TopologicalSpace Γ := ⊥
  have : DiscreteTopology Γ := ⟨rfl⟩
  exact isOpenMap_hlsProj Γ K _ (hVo.prod (isOpen_discrete _))

/-- Compactness of `hlsClopenBisection Γ K V g` when `V` is compact. -/
theorem isCompact_hlsClopenBisection [∀ n : ℕ, (K n).Normal] {V : Set (OnePoint ℕ)}
    (hVc : IsCompact V) (g : Γ) : IsCompact (hlsClopenBisection Γ K V g) := by
  let _ : TopologicalSpace Γ := ⊥
  have : DiscreteTopology Γ := ⟨rfl⟩
  exact (hVc.prod isCompact_singleton).image (continuous_hlsProj Γ K)

/-- `hlsClopenBisection Γ K V g` is clopen in a Hausdorff HLS groupoid whenever `V` is clopen in
`OnePoint ℕ`. -/
theorem isClopen_hlsClopenBisection [∀ n : ℕ, (K n).Normal]
    [T2Space (Quiver.Total (HLSGroupoid Γ K))] {V : Set (OnePoint ℕ)}
    (hV : IsClopen V) (g : Γ) : IsClopen (hlsClopenBisection Γ K V g) :=
  ⟨(isCompact_hlsClopenBisection Γ K hV.isClosed.isCompact g).isClosed,
    isOpen_hlsClopenBisection Γ K hV.isOpen g⟩

/-- `hlsClopenBisection Γ K V g` is an open bisection whenever `V` is open. -/
theorem isOpenBisection_hlsClopenBisection [∀ n : ℕ, (K n).Normal] {V : Set (OnePoint ℕ)}
    (hVo : IsOpen V) (g : Γ) : IsOpenBisection (hlsClopenBisection Γ K V g) := by
  rw [isOpenBisection_iff]
  refine ⟨isOpen_hlsClopenBisection Γ K hVo g, ?_, ?_⟩ <;>
    (rintro _ ⟨⟨x₁, h₁⟩, ⟨_, rfl⟩, rfl⟩ _ ⟨⟨x₂, h₂⟩, ⟨_, rfl⟩, rfl⟩ heq
     cases congrArg HLSGroupoid.toOnePoint heq
     rfl)

/-- Every single arrow `γ` over a finite level `OnePoint.some n` is an isolated clopen singleton in
`Quiver.Total (HLSGroupoid Γ K)`. -/
theorem isClopen_singleton_of_some [∀ n : ℕ, (K n).Normal]
    {γ : Quiver.Total (HLSGroupoid Γ K)} {n : ℕ}
    (hγ : γ.left.toOnePoint = OnePoint.some n) :
    IsClopen ({γ} : Set (Quiver.Total (HLSGroupoid Γ K))) := by
  let _ : TopologicalSpace Γ := ⊥
  have : DiscreteTopology Γ := ⟨rfl⟩
  obtain ⟨⟨x, g⟩, rfl⟩ := surjective_hlsProj Γ K γ
  simp only [hlsProj_left] at hγ
  subst x
  have hpre : (hlsProj Γ K) ⁻¹' {hlsProj Γ K (OnePoint.some n, g)} =
      ({OnePoint.some n} : Set (OnePoint ℕ)) ×ˢ
        {h : Γ | hlsQuotHom Γ K (OnePoint.some n) h = hlsQuotHom Γ K (OnePoint.some n) g} := by
    ext ⟨y, h⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod, Set.mem_ofPred_eq]
    constructor
    · intro heq
      have hy : y = OnePoint.some n :=
        congrArg (fun η : Quiver.Total (HLSGroupoid Γ K) ↦ η.left.toOnePoint) heq
      subst y
      exact ⟨rfl, hlsQuotHom_eq_of_hlsProj_eq Γ K heq⟩
    · rintro ⟨rfl, hq⟩
      simp [hlsProj_def, hq]
  have hopen :
      IsOpen ({hlsProj Γ K (OnePoint.some n, g)} : Set (Quiver.Total (HLSGroupoid Γ K))) := by
    change IsOpen ((hlsProj Γ K) ⁻¹' {hlsProj Γ K (OnePoint.some n, g)})
    rw [hpre]
    exact (isOpen_singleton_onePoint_some n).prod (isOpen_discrete _)
  have hclosed :
      IsClosed ({hlsProj Γ K (OnePoint.some n, g)} : Set (Quiver.Total (HLSGroupoid Γ K))) := by
    rw [← isOpen_compl_iff]
    change IsOpen ((hlsProj Γ K) ⁻¹' ({hlsProj Γ K (OnePoint.some n, g)}ᶜ))
    rw [Set.preimage_compl, hpre]
    exact (isClosed_singleton.prod (isClosed_discrete _)).isOpen_compl
  exact ⟨hclosed, hopen⟩

/-- Every singleton `{γ}` over a finite level `OnePoint.some n` is an open bisection in
`HLSGroupoid Γ K`. -/
theorem isOpenBisection_singleton_of_some [∀ n : ℕ, (K n).Normal]
    {γ : Quiver.Total (HLSGroupoid Γ K)} {n : ℕ}
    (hγ : γ.left.toOnePoint = OnePoint.some n) :
    IsOpenBisection ({γ} : Set (Quiver.Total (HLSGroupoid Γ K))) :=
  (isOpenBisection_iff _).mpr
    ⟨(isClopen_singleton_of_some Γ K hγ).isOpen, Set.injOn_singleton _ _, Set.injOn_singleton _ _⟩

/-- The open invariant subgroupoid arrow set
$G_{\mathbb{N}} = \bigsqcup_{n \in \mathbb{N}} \Gamma_n \subseteq G_{\mathrm{HLS}}$. -/
def hlsOpenInvariantSubgroupoid [∀ n : ℕ, (K n).Normal] :
    Set (Quiver.Total (HLSGroupoid Γ K)) :=
  {γ : Quiver.Total (HLSGroupoid Γ K) | γ.left.toOnePoint ≠ OnePoint.infty}

/-- Definitional formula for `hlsOpenInvariantSubgroupoid`. -/
theorem hlsOpenInvariantSubgroupoid_def [∀ n : ℕ, (K n).Normal] :
    hlsOpenInvariantSubgroupoid Γ K =
      {γ : Quiver.Total (HLSGroupoid Γ K) | γ.left.toOnePoint ≠ OnePoint.infty} := by
  rfl

/-- Membership characterization for `hlsOpenInvariantSubgroupoid`. -/
@[simp, grind =]
theorem mem_hlsOpenInvariantSubgroupoid_iff [∀ n : ℕ, (K n).Normal]
    {γ : Quiver.Total (HLSGroupoid Γ K)} :
    γ ∈ hlsOpenInvariantSubgroupoid Γ K ↔ γ.left.toOnePoint ≠ OnePoint.infty :=
  Iff.rfl

/-- Openness of $G_{\mathbb{N}}$ in `Quiver.Total (HLSGroupoid Γ K)`. -/
theorem isOpen_hlsOpenInvariantSubgroupoid [∀ n : ℕ, (K n).Normal] :
    IsOpen (hlsOpenInvariantSubgroupoid Γ K) := by
  let _ : TopologicalSpace Γ := ⊥
  have : DiscreteTopology Γ := ⟨rfl⟩
  change IsOpen ((hlsProj Γ K) ⁻¹' (hlsOpenInvariantSubgroupoid Γ K))
  have heq : (hlsProj Γ K) ⁻¹' (hlsOpenInvariantSubgroupoid Γ K) =
      ({OnePoint.infty}ᶜ : Set (OnePoint ℕ)) ×ˢ Set.univ := by
    ext ⟨x, g⟩
    simp [hlsOpenInvariantSubgroupoid, hlsProj]
  rw [heq]
  exact isClosed_singleton.isOpen_compl.prod isOpen_univ

/-- Invariance of the finite-level object subset $\mathbb{N} \subseteq \mathbb{N} \cup \{\infty\}$
under `HLSGroupoid Γ K`. -/
theorem isInvariant_hlsOpenInvariantSubgroupoid [∀ n : ℕ, (K n).Normal] :
    IsInvariant (G := HLSGroupoid Γ K) {x : HLSGroupoid Γ K | x.toOnePoint ≠ OnePoint.infty} := by
  rw [isInvariant_def]
  intro γ hγ
  rwa [γ.hom.property]

/-- Every compact subset $C \subseteq G_{\mathbb{N}}$ is contained in
$\bigsqcup_{n \le N_0} \Gamma_n$ for some $N_0 \in \mathbb{N}$; hence every
$g \in C_c(G_{\mathbb{N}})$ vanishes identically on all fibers $n > N_0$. -/
theorem exists_nat_bound_of_compact_subset_hlsOpenInvariantSubgroupoid
    [∀ n : ℕ, (K n).Normal] {C : Set (Quiver.Total (HLSGroupoid Γ K))}
    (hCc : IsCompact C) (hCsub : C ⊆ hlsOpenInvariantSubgroupoid Γ K) :
    ∃ N₀ : ℕ, ∀ γ ∈ C, ∀ n : ℕ, γ.left.toOnePoint = OnePoint.some n → n ≤ N₀ := by
  let _ : TopologicalSpace Γ := ⊥
  have : DiscreteTopology Γ := ⟨rfl⟩
  let U : ℕ → Set (Quiver.Total (HLSGroupoid Γ K)) := fun N ↦
    {γ | ∃ n ≤ N, γ.left.toOnePoint = OnePoint.some n}
  have hUo : ∀ N : ℕ, IsOpen (U N) := by
    intro N
    change IsOpen ((hlsProj Γ K) ⁻¹' (U N))
    have heq : (hlsProj Γ K) ⁻¹' (U N) =
        ({x : OnePoint ℕ | ∃ n ≤ N, x = OnePoint.some n}) ×ˢ Set.univ := by
      ext ⟨x, g⟩
      simp [U, hlsProj]
    rw [heq]
    have hopen_one : IsOpen {x : OnePoint ℕ | ∃ n ≤ N, x = OnePoint.some n} := by
      have heq_fin : {x : OnePoint ℕ | ∃ n ≤ N, x = OnePoint.some n} =
          ⋃ n ∈ Finset.range (N + 1), ({OnePoint.some n} : Set (OnePoint ℕ)) := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, Set.mem_singleton_iff]
        constructor
        · rintro ⟨n, hn, rfl⟩; exact ⟨n, Nat.lt_succ_of_le hn, rfl⟩
        · rintro ⟨n, hn, rfl⟩; exact ⟨n, Nat.le_of_lt_succ hn, rfl⟩
      rw [heq_fin]
      exact isOpen_biUnion fun n _ ↦ isOpen_singleton_onePoint_some n
    exact hopen_one.prod isOpen_univ
  have hcov : C ⊆ ⋃ N : ℕ, U N := by
    intro γ hγC
    have hne : γ.left.toOnePoint ≠ OnePoint.infty := hCsub hγC
    cases hx : γ.left.toOnePoint with
    | infty => exact False.elim (hne hx)
    | coe n => exact Set.mem_iUnion.mpr ⟨n, n, le_rfl, hx⟩
  obtain ⟨s, hs⟩ := hCc.elim_finite_subcover U hUo hcov
  refine ⟨s.sup id, fun γ hγC n hγn ↦ ?_⟩
  rcases Set.mem_iUnion₂.mp (hs hγC) with ⟨N, hNs, m, hmN, hγm⟩
  rw [hγn, OnePoint.some_eq_iff] at hγm
  subst m
  exact hmN.trans (Finset.le_sup (f := id) hNs)

end HLSConstruction

/-! ### Failure of Open-Support Approximation on the HLS Groupoid of $\mathbb{F}_2$ -/

section HLSFreeGroupCounterexample

/-- The HLS groupoid of $\mathbb{F}_2$ with respect to its $2$-adic Sanov congruence subgroups. -/
abbrev HLSFreeGroupTwo : Type :=
  HLSGroupoid (FreeGroup (Fin 2)) freeGroupFinTwoCongruence

/-- Hausdorffness of the arrow space of `HLSFreeGroupTwo`. -/
instance instT2SpaceTotalHLSFreeGroupTwo : T2Space (Quiver.Total HLSFreeGroupTwo) :=
  t2Space_total_hlsGroupoid (FreeGroup (Fin 2)) freeGroupFinTwoCongruence
    freeGroupFinTwoCongruence_antitone freeGroupFinTwoCongruence_iInter

noncomputable local instance instNontrivialHLSFiberL2 (x : HLSFreeGroupTwo) :
    Nontrivial (FiberL2 (Twist.trivial HLSFreeGroupTwo) x) := by
  let E := Twist.trivial HLSFreeGroupTwo
  let u₀ : SourceFiber HLSFreeGroupTwo x := ⟨gunit x, gunit_left x⟩
  let v₀ : FiberL2 E x := fiberSingle E u₀ (LineFiber.mk 1 ⟨((1 : Circle), u₀.val), rfl⟩)
  refine ⟨⟨v₀, 0, fun h0 ↦ ?_⟩⟩
  have hn : ‖v₀‖ = 1 := by simp [v₀, LineFiber.norm_mk]
  rw [h0, norm_zero] at hn
  exact zero_ne_one hn

noncomputable local instance instIsometricCFCFiberL2 (x : HLSFreeGroupTwo) :
    IsometricContinuousFunctionalCalculus ℝ
      (FiberL2 (Twist.trivial HLSFreeGroupTwo) x →L[ℂ]
        FiberL2 (Twist.trivial HLSFreeGroupTwo) x) IsSelfAdjoint :=
  IsSelfAdjoint.instIsometricContinuousFunctionalCalculus

noncomputable local instance instNonUnitalIsometricCFCFiberL2 (x : HLSFreeGroupTwo) :
    NonUnitalIsometricContinuousFunctionalCalculus ℝ
      (FiberL2 (Twist.trivial HLSFreeGroupTwo) x →L[ℂ]
        FiberL2 (Twist.trivial HLSFreeGroupTwo) x) IsSelfAdjoint :=
  IsSelfAdjoint.instNonUnitalIsometricContinuousFunctionalCalculus

private lemma lineFiber_mk_eq_mk_one {γ : Quiver.Total HLSFreeGroupTwo} (z : ℂ)
    (τ : (Twist.trivial HLSFreeGroupTwo).Fiber γ) :
    LineFiber.mk z τ = LineFiber.mk (z * (τ.val.1 : ℂ))
      (⟨((1 : Circle), γ), rfl⟩ : (Twist.trivial HLSFreeGroupTwo).Fiber γ) := by
  have hsc : star (τ.val.1 : ℂ) * (z * (τ.val.1 : ℂ)) = z := by
    rw [RCLike.star_def, ← Circle.coe_inv_eq_conj, mul_left_comm, ← Circle.coe_mul,
      inv_mul_cancel, Circle.coe_one, mul_one]
  have hσ : (⟨(Twist.trivial HLSFreeGroupTwo).smulCircle τ.val.1 ((1 : Circle), γ),
      ((Twist.trivial HLSFreeGroupTwo).proj_smulCircle τ.val.1 _).trans rfl⟩ :
      (Twist.trivial HLSFreeGroupTwo).Fiber γ) = τ :=
    Subtype.ext (Prod.ext (mul_one _) τ.property.symm)
  rw [← LineFiber.mk_smulCircle τ.val.1 (z * (τ.val.1 : ℂ))
      (⟨((1 : Circle), γ), rfl⟩ : (Twist.trivial HLSFreeGroupTwo).Fiber γ),
    hsc, hσ]

private abbrev hlsFullBisection (g : FreeGroup (Fin 2)) : Set (Quiver.Total HLSFreeGroupTwo) :=
  hlsClopenBisection (FreeGroup (Fin 2)) freeGroupFinTwoCongruence Set.univ g

private lemma isOpen_hlsFullBisection (g : FreeGroup (Fin 2)) : IsOpen (hlsFullBisection g) :=
  isOpen_hlsClopenBisection _ _ isOpen_univ g

private lemma isCompact_hlsFullBisection (g : FreeGroup (Fin 2)) :
    IsCompact (hlsFullBisection g) :=
  isCompact_hlsClopenBisection _ _ isCompact_univ g

private lemma isClosed_hlsFullBisection (g : FreeGroup (Fin 2)) : IsClosed (hlsFullBisection g) :=
  (isCompact_hlsFullBisection g).isClosed

/-- Compactly supported indicator section of the global clopen bisection determined by
`g : FreeGroup (Fin 2)` in $C_c(G_{\mathrm{HLS}}(\mathbb{F}_2))$. -/
noncomputable def hlsGeneratorSection (g : FreeGroup (Fin 2)) :
    CompactlySupportedSection (Twist.trivial HLSFreeGroupTwo) where
  toFun γ :=
    @ite _ (γ ∈ hlsFullBisection g) (Classical.propDecidable _)
      (LineFiber.mk 1 (⟨((1 : Circle), γ), rfl⟩ : (Twist.trivial HLSFreeGroupTwo).Fiber γ)) 0
  continuous_toFun B S _ hS hproj := by
    classical
    let W₁ : Set B := Subtype.val ⁻¹' hlsFullBisection g
    let W₂ : Set B := Subtype.val ⁻¹' (hlsFullBisection g)ᶜ
    have hW₁o : IsOpen W₁ := (isOpen_hlsFullBisection g).preimage continuous_subtypeVal
    have hW₂o : IsOpen W₂ :=
      (isClosed_hlsFullBisection g).isOpen_compl.preimage continuous_subtypeVal
    have hcont₁ : ContinuousOn (fun b : B ↦
        LineFiber.coord (⟨S b, hproj b⟩ : (Twist.trivial HLSFreeGroupTwo).Fiber b.val)
          (if b.val ∈ hlsFullBisection g then
            LineFiber.mk 1 (⟨((1 : Circle), b.val), rfl⟩ :
              (Twist.trivial HLSFreeGroupTwo).Fiber b.val) else 0)) W₁ := by
      have hconst : ContinuousOn (fun b : B ↦ star ((S b).1 : ℂ)) W₁ :=
        (continuous_star.comp (continuous_subtypeVal.comp
          (continuous_fst.comp hS))).continuousOn
      refine hconst.congr fun b hb ↦ ?_
      have hb' : b.val ∈ hlsFullBisection g := hb
      rw [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hb')]
      have h1 : LineFiber.mk (star ((S b).1 : ℂ))
          (⟨S b, hproj b⟩ : (Twist.trivial HLSFreeGroupTwo).Fiber b.val) =
          LineFiber.mk 1
            (⟨((1 : Circle), b.val), rfl⟩ : (Twist.trivial HLSFreeGroupTwo).Fiber b.val) := by
        rw [lineFiber_mk_eq_mk_one (star ((S b).1 : ℂ)) ⟨S b, hproj b⟩]
        congr 1
        rw [RCLike.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel,
          Circle.coe_one]
      rw [← h1, LineFiber.coord_mk]
    have hcont₂ : ContinuousOn (fun b : B ↦
        LineFiber.coord (⟨S b, hproj b⟩ : (Twist.trivial HLSFreeGroupTwo).Fiber b.val)
          (if b.val ∈ hlsFullBisection g then
            LineFiber.mk 1 (⟨((1 : Circle), b.val), rfl⟩ :
              (Twist.trivial HLSFreeGroupTwo).Fiber b.val) else 0)) W₂ := by
      refine continuousOn_const (c := 0).congr fun b hb ↦ ?_
      rw [ite_eq_right_iff.mpr fun hmem ↦ False.elim (hb hmem)]
      exact map_zero (LineFiber.equivOfLift ⟨S b, hproj b⟩).symm
    rw [continuous_iff_continuousAt]
    intro b
    by_cases hb : b.val ∈ hlsFullBisection g
    · exact hcont₁.continuousAt (hW₁o.mem_nhds hb)
    · exact hcont₂.continuousAt (hW₂o.mem_nhds hb)
  hasCompactSupport_toFun := by
    classical
    refine (isCompact_hlsFullBisection g).of_isClosed_subset isClosed_closure
      (closure_minimal ?_ (isClosed_hlsFullBisection g))
    intro γ hγ
    by_contra hγB
    exact hγ (ite_eq_right_iff.mpr fun hmem ↦ False.elim (hγB hmem))

/-- Sum $f_0 \in C_c(G_{\mathrm{HLS}}(\mathbb{F}_2))$ of the indicator sections of the four
standard symmetric generators $\{a, a^{-1}, b, b^{-1}\}$ of $\mathbb{F}_2$. -/
noncomputable def hlsSymmetricSumSection :
    CompactlySupportedSection (Twist.trivial HLSFreeGroupTwo) :=
  hlsGeneratorSection (FreeGroup.of 0) +
    hlsGeneratorSection (FreeGroup.of 0)⁻¹ +
    hlsGeneratorSection (FreeGroup.of 1) +
    hlsGeneratorSection (FreeGroup.of 1)⁻¹

/-- Definitional formula for `hlsSymmetricSumSection`. -/
theorem hlsSymmetricSumSection_def :
    hlsSymmetricSumSection =
      hlsGeneratorSection (FreeGroup.of 0) +
        hlsGeneratorSection (FreeGroup.of 0)⁻¹ +
        hlsGeneratorSection (FreeGroup.of 1) +
        hlsGeneratorSection (FreeGroup.of 1)⁻¹ := by rfl

private lemma star_hlsGeneratorSection (g : FreeGroup (Fin 2)) :
    star (hlsGeneratorSection g) = hlsGeneratorSection g⁻¹ := by
  classical
  ext γ
  simp only [CompactlySupportedSection.star_apply, hlsGeneratorSection]
  have hmem : ginv γ ∈ hlsFullBisection g ↔ γ ∈ hlsFullBisection g⁻¹ := by
    simp only [hlsFullBisection, mem_hlsClopenBisection_iff, Set.mem_univ, true_and]
    constructor
    · rintro ⟨x, heq⟩
      have h1 := congrArg ginv heq
      rw [ginv_ginv, ginv_hlsProj] at h1
      exact ⟨x, h1⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x, by rw [ginv_hlsProj, inv_inv]⟩
  by_cases h1 : ginv γ ∈ hlsFullBisection g
  · have h2 : γ ∈ hlsFullBisection g⁻¹ := hmem.mp h1
    rw [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot h1),
      ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot h2),
      LineFiber.fiberStar_mk, LineFiber.fiberCast_mk, star_one]
    exact congrArg (LineFiber.mk 1) (Subtype.ext (Prod.ext inv_one (ginv_ginv γ)))
  · have h2 : γ ∉ hlsFullBisection g⁻¹ := fun h ↦ h1 (hmem.mpr h)
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (h1 h),
      ite_eq_right_iff.mpr fun h ↦ False.elim (h2 h),
      LineFiber.fiberStar_zero,
      ← LineFiber.mk_zero (Classical.arbitrary ((Twist.trivial HLSFreeGroupTwo).Fiber _)),
      LineFiber.fiberCast_mk, LineFiber.mk_zero]

/-- Self-adjointness of $\Pi(f_0) \in C_r^*(G_{\mathrm{HLS}}(\mathbb{F}_2))$. -/
theorem isSelfAdjoint_hlsSymmetricSum :
    IsSelfAdjoint
      (toReducedGroupoidCStar (Twist.trivial HLSFreeGroupTwo) hlsSymmetricSumSection) := by
  change star (toReducedGroupoidCStar (Twist.trivial HLSFreeGroupTwo) hlsSymmetricSumSection) =
    toReducedGroupoidCStar (Twist.trivial HLSFreeGroupTwo) hlsSymmetricSumSection
  rw [← map_star, hlsSymmetricSumSection_def, star_add, star_add, star_add,
    star_hlsGeneratorSection, star_hlsGeneratorSection,
    star_hlsGeneratorSection, star_hlsGeneratorSection, inv_inv, inv_inv]
  exact congrArg _ (by abel)

/-- The explicit element
$a_{\mathrm{HLS}} = \varphi(\Pi(f_0)) \in C_r^*(G_{\mathrm{HLS}}(\mathbb{F}_2))$
with $\varphi(t) = \max\{0, t - 2\sqrt{3}\}$, whose open support lies inside $G_{\mathbb{N}}$ yet
which cannot be approximated in reduced norm by $C_c(G_{\mathbb{N}})$. -/
noncomputable def hlsNonApproxElement :
    ReducedGroupoidCStar (Twist.trivial HLSFreeGroupTwo) :=
  cfcₙ (fun t : ℝ ↦ max 0 (t - 2 * Real.sqrt 3))
    (toReducedGroupoidCStar (Twist.trivial HLSFreeGroupTwo) hlsSymmetricSumSection)

/-- Definitional formula for `hlsNonApproxElement`. -/
theorem hlsNonApproxElement_def :
    hlsNonApproxElement =
      cfcₙ (fun t : ℝ ↦ max 0 (t - 2 * Real.sqrt 3))
        (toReducedGroupoidCStar (Twist.trivial HLSFreeGroupTwo) hlsSymmetricSumSection) := by rfl

private def inftySourceEquiv :
    FreeGroup (Fin 2) ≃ SourceFiber HLSFreeGroupTwo ⟨OnePoint.infty⟩ where
  toFun g := ⟨hlsProj _ _ (OnePoint.infty, g), by simp⟩
  invFun η :=
    cast (congrArg (HLSFiberGroup (FreeGroup (Fin 2)) freeGroupFinTwoCongruence)
      (congrArg HLSGroupoid.toOnePoint η.property)) η.val.hom.val
  left_inv g := by
    have h1 : hlsProj (FreeGroup (Fin 2)) freeGroupFinTwoCongruence (OnePoint.infty, g) =
        ⟨⟨OnePoint.infty⟩, ⟨OnePoint.infty⟩, ⟨g, rfl⟩⟩ := by
      rw [hlsProj_def]
      dsimp only
      rw [hlsQuotHom_infty]
    dsimp only
    generalize_proofs hp
    revert hp
    rw [h1]
    intro _
    rfl
  right_inv η := by
    rcases η with ⟨⟨⟨x⟩, ⟨y⟩, ⟨h, hxy⟩⟩, hleft⟩
    have hx : x = OnePoint.infty := congrArg HLSGroupoid.toOnePoint hleft
    have hy : y = OnePoint.infty := (congrArg HLSGroupoid.toOnePoint hxy).symm.trans hx
    subst hx hy
    rfl

private noncomputable def inftyFiberToFreeGroupL2
    (ξ : FiberL2 (Twist.trivial HLSFreeGroupTwo) ⟨OnePoint.infty⟩) :
    lp (fun _ : FreeGroup (Fin 2) ↦ ℂ) 2 :=
  ⟨fun g ↦ LineFiber.coord
      (⟨((1 : Circle), (inftySourceEquiv g).val), rfl⟩ :
        (Twist.trivial HLSFreeGroupTwo).Fiber (inftySourceEquiv g).val)
      (ξ (inftySourceEquiv g)), by
    have hpos : 0 < (2 : ENNReal).toReal := by norm_num
    refine (memℓp_gen_iff (E := fun _ : FreeGroup (Fin 2) ↦ ℂ) hpos).mpr ?_
    have hsum : Summable (fun g : FreeGroup (Fin 2) ↦
        ‖ξ (inftySourceEquiv g)‖ ^ (2 : ENNReal).toReal) :=
      (inftySourceEquiv.summable_iff
        (f := fun η ↦ ‖ξ η‖ ^ (2 : ENNReal).toReal)).mpr ((lp.memℓp ξ).summable hpos)
    refine hsum.congr fun g ↦ ?_
    let σ : (Twist.trivial HLSFreeGroupTwo).Fiber (inftySourceEquiv g).val :=
      ⟨((1 : Circle), (inftySourceEquiv g).val), rfl⟩
    have hmk := LineFiber.mk_coord σ (ξ (inftySourceEquiv g))
    conv_lhs => rw [← hmk]
    rw [LineFiber.norm_mk]⟩

private noncomputable def inftyFiberEquivFreeGroupL2 :
    FiberL2 (Twist.trivial HLSFreeGroupTwo) ⟨OnePoint.infty⟩ ≃ₗᵢ[ℂ]
      lp (fun _ : FreeGroup (Fin 2) ↦ ℂ) 2 where
  toFun := inftyFiberToFreeGroupL2
  invFun v :=
    ⟨fun η ↦ LineFiber.mk (v (inftySourceEquiv.symm η))
        (⟨((1 : Circle), η.val), rfl⟩ : (Twist.trivial HLSFreeGroupTwo).Fiber η.val), by
      have hpos : 0 < (2 : ENNReal).toReal := by norm_num
      refine (memℓp_gen_iff
        (E := fun η : SourceFiber HLSFreeGroupTwo ⟨OnePoint.infty⟩ ↦
          LineFiber (Twist.trivial HLSFreeGroupTwo) η.val) hpos).mpr ?_
      have hsum : Summable (fun η : SourceFiber HLSFreeGroupTwo ⟨OnePoint.infty⟩ ↦
          ‖v (inftySourceEquiv.symm η)‖ ^ (2 : ENNReal).toReal) :=
        (inftySourceEquiv.symm.summable_iff
          (f := fun g ↦ ‖v g‖ ^ (2 : ENNReal).toReal)).mpr ((lp.memℓp v).summable hpos)
      refine hsum.congr fun η ↦ ?_
      simp [LineFiber.norm_mk]⟩
  left_inv ξ := by
    refine lp.ext (funext fun η ↦ ?_)
    have hkey : ∀ (η₁ η₂ : SourceFiber HLSFreeGroupTwo ⟨OnePoint.infty⟩), η₁ = η₂ →
        LineFiber.mk (LineFiber.coord
          (⟨((1 : Circle), η₁.val), rfl⟩ : (Twist.trivial HLSFreeGroupTwo).Fiber η₁.val) (ξ η₁))
          (⟨((1 : Circle), η₂.val), rfl⟩ : (Twist.trivial HLSFreeGroupTwo).Fiber η₂.val) =
              ξ η₂ := by
      rintro η₁ _ rfl
      exact LineFiber.mk_coord _ _
    exact hkey _ η (inftySourceEquiv.apply_symm_apply η)
  right_inv v := by
    refine lp.ext (funext fun g ↦ ?_)
    simp only [inftyFiberToFreeGroupL2, lp.coe_mk]
    rw [inftySourceEquiv.symm_apply_apply, LineFiber.coord_mk]
  map_add' ξ₁ ξ₂ := by
    refine lp.ext (funext fun g ↦ ?_)
    exact map_add (LineFiber.equivOfLift
      (⟨((1 : Circle), (inftySourceEquiv g).val), rfl⟩ :
        (Twist.trivial HLSFreeGroupTwo).Fiber (inftySourceEquiv g).val)).symm _ _
  map_smul' c ξ := by
    refine lp.ext (funext fun g ↦ ?_)
    exact map_smul (LineFiber.equivOfLift
      (⟨((1 : Circle), (inftySourceEquiv g).val), rfl⟩ :
        (Twist.trivial HLSFreeGroupTwo).Fiber (inftySourceEquiv g).val)).symm c _
  norm_map' ξ := by
    have hpos : 0 < (2 : ENNReal).toReal := by norm_num
    have h1 := lp.norm_rpow_eq_tsum hpos (inftyFiberToFreeGroupL2 ξ)
    have h2 := lp.norm_rpow_eq_tsum hpos ξ
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 h2
    have htsum : (∑' g : FreeGroup (Fin 2), ‖inftyFiberToFreeGroupL2 ξ g‖ ^ 2) =
        ∑' η : SourceFiber HLSFreeGroupTwo ⟨OnePoint.infty⟩, ‖ξ η‖ ^ 2 := by
      refine (tsum_congr fun g ↦ ?_).trans (inftySourceEquiv.tsum_eq fun η ↦ ‖ξ η‖ ^ 2)
      simp only [inftyFiberToFreeGroupL2, lp.coe_mk]
      let σ : (Twist.trivial HLSFreeGroupTwo).Fiber (inftySourceEquiv g).val :=
        ⟨((1 : Circle), (inftySourceEquiv g).val), rfl⟩
      have hmk := LineFiber.mk_coord σ (ξ (inftySourceEquiv g))
      conv_rhs => rw [← hmk]
      rw [LineFiber.norm_mk]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h1.trans (htsum.trans h2.symm))

@[simp]
private lemma inftyFiberEquivFreeGroupL2_apply
    (ξ : FiberL2 (Twist.trivial HLSFreeGroupTwo) ⟨OnePoint.infty⟩) (g : FreeGroup (Fin 2)) :
    inftyFiberEquivFreeGroupL2 ξ g =
      LineFiber.coord
        (⟨((1 : Circle), (inftySourceEquiv g).val), rfl⟩ :
          (Twist.trivial HLSFreeGroupTwo).Fiber (inftySourceEquiv g).val)
        (ξ (inftySourceEquiv g)) := rfl

private lemma fiberRep_infty_hlsSymmetricSum_eq
    (ξ : FiberL2 (Twist.trivial HLSFreeGroupTwo) ⟨OnePoint.infty⟩) :
    inftyFiberEquivFreeGroupL2
      (fiberRepOfCStar (Twist.trivial HLSFreeGroupTwo) ⟨OnePoint.infty⟩
        (toReducedGroupoidCStar (Twist.trivial HLSFreeGroupTwo) hlsSymmetricSumSection) ξ) =
      (4 : ℂ) • freeGroupFinTwoMarkov (inftyFiberEquivFreeGroupL2 ξ) := by
  classical
  rw [fiberRepOfCStar_toReducedGroupoidCStar, hlsSymmetricSumSection_def,
    fiberRepCLM_add, fiberRepCLM_add, fiberRepCLM_add,
    add_apply, add_apply, add_apply, map_add, map_add, map_add]
  refine lp.ext (funext fun g ↦ ?_)
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    freeGroupFinTwoMarkov_apply]
  have h1 : ((4 : ℂ) * ((1 / 4 : ℂ) *
      (inftyFiberEquivFreeGroupL2 ξ ((FreeGroup.of 0)⁻¹ * g) +
        inftyFiberEquivFreeGroupL2 ξ (FreeGroup.of 0 * g) +
        inftyFiberEquivFreeGroupL2 ξ ((FreeGroup.of 1)⁻¹ * g) +
        inftyFiberEquivFreeGroupL2 ξ (FreeGroup.of 1 * g)))) =
      inftyFiberEquivFreeGroupL2 ξ ((FreeGroup.of 0)⁻¹ * g) +
        inftyFiberEquivFreeGroupL2 ξ (FreeGroup.of 0 * g) +
        inftyFiberEquivFreeGroupL2 ξ ((FreeGroup.of 1)⁻¹ * g) +
        inftyFiberEquivFreeGroupL2 ξ (FreeGroup.of 1 * g) := by ring
  rw [h1]
  simp only [inftyFiberEquivFreeGroupL2_apply]
  have hgen : ∀ s : FreeGroup (Fin 2),
      LineFiber.coord
        (⟨((1 : Circle), (inftySourceEquiv g).val), rfl⟩ :
          (Twist.trivial HLSFreeGroupTwo).Fiber (inftySourceEquiv g).val)
        (fiberRepCLM (hlsGeneratorSection s) ⟨OnePoint.infty⟩ ξ (inftySourceEquiv g)) =
      LineFiber.coord
        (⟨((1 : Circle), (inftySourceEquiv (s⁻¹ * g)).val), rfl⟩ :
          (Twist.trivial HLSFreeGroupTwo).Fiber (inftySourceEquiv (s⁻¹ * g)).val)
        (ξ (inftySourceEquiv (s⁻¹ * g))) := by
    intro s
    rw [fiberRepCLM_apply]
    let α₀ : RangeFiber HLSFreeGroupTwo (inftySourceEquiv g).val.right :=
      ⟨hlsProj _ _ (OnePoint.infty, s), by simp [inftySourceEquiv]⟩
    rw [fiberRepFun_eq_sum_of_subset (hlsGeneratorSection s) ⟨OnePoint.infty⟩ ξ
      (inftySourceEquiv g) (Finset.subset_insert α₀ _),
      Finset.sum_eq_single α₀]
    · have hmem : α₀.val ∈ hlsFullBisection s := by simp [α₀, hlsFullBisection]
      simp only [hlsGeneratorSection, ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hmem)]
      have hstep : ∀ (η' : SourceFiber HLSFreeGroupTwo ⟨OnePoint.infty⟩)
          (hcomp : α₀.val.left = η'.val.right)
          (heq : gmul α₀.val η'.val hcomp = (inftySourceEquiv g).val),
          LineFiber.coord
            (⟨((1 : Circle), (inftySourceEquiv g).val), rfl⟩ :
              (Twist.trivial HLSFreeGroupTwo).Fiber (inftySourceEquiv g).val)
            (LineFiber.fiberCast heq
              (LineFiber.fiberMul hcomp
                (LineFiber.mk 1 (⟨((1 : Circle), α₀.val), rfl⟩ :
                  (Twist.trivial HLSFreeGroupTwo).Fiber α₀.val)) (ξ η'))) =
          LineFiber.coord
            (⟨((1 : Circle), η'.val), rfl⟩ : (Twist.trivial HLSFreeGroupTwo).Fiber η'.val)
                (ξ η') := by
        intro η' hcomp heq
        induction ξ η' using LineFiber.ind with
        | h z τ =>
          simp only [LineFiber.fiberMul_mk, LineFiber.fiberCast_mk, one_mul]
          rw [lineFiber_mk_eq_mk_one z _, lineFiber_mk_eq_mk_one z τ,
            LineFiber.coord_mk, LineFiber.coord_mk]
          change z * (((1 : Circle) * τ.val.1 : Circle) : ℂ) = z * (τ.val.1 : ℂ)
          rw [one_mul]
      let η₀ : SourceFiber HLSFreeGroupTwo ⟨OnePoint.infty⟩ :=
        ⟨gmul (ginv α₀.val) (inftySourceEquiv g).val (by simp [α₀.property]),
          by simp [(inftySourceEquiv g).property]⟩
      refine (hstep η₀ _ _).trans ?_
      have harg : η₀ = inftySourceEquiv (s⁻¹ * g) :=
        Subtype.ext (by simp [η₀, α₀, inftySourceEquiv])
      exact congrArg (fun η' : SourceFiber HLSFreeGroupTwo ⟨OnePoint.infty⟩ ↦
        LineFiber.coord
          (⟨((1 : Circle), η'.val), rfl⟩ : (Twist.trivial HLSFreeGroupTwo).Fiber η'.val)
              (ξ η')) harg
    · intro α _ hα0
      have hnot_mem : α.val ∉ hlsFullBisection s := by
        rw [hlsFullBisection, mem_hlsClopenBisection_iff]
        rintro ⟨x, _, heq⟩
        have hx : x = OnePoint.infty := by
          have h1 := congrArg (fun γ ↦ γ.right.toOnePoint) heq
          simpa [α.property, inftySourceEquiv] using h1
        subst x
        exact hα0 (Subtype.ext heq.symm)
      simp only [hlsGeneratorSection,
        ite_eq_right_iff.mpr fun hmem ↦ False.elim (hnot_mem hmem), LineFiber.zero_fiberMul]
      rw [← LineFiber.mk_zero (Classical.arbitrary ((Twist.trivial HLSFreeGroupTwo).Fiber _)),
        LineFiber.fiberCast_mk, LineFiber.mk_zero]
    · intro hmem
      exact False.elim (hmem (Finset.mem_insert_self _ _))
  rw [hgen (FreeGroup.of 0), hgen (FreeGroup.of 0)⁻¹, hgen (FreeGroup.of 1),
    hgen (FreeGroup.of 1)⁻¹, inv_inv, inv_inv]

private lemma fiberRepOfCStar_hlsNonApproxElement_eq_cfc (x : HLSFreeGroupTwo) :
    fiberRepOfCStar (Twist.trivial HLSFreeGroupTwo) x hlsNonApproxElement =
      cfc (fun t : ℝ ↦ max 0 (t - 2 * Real.sqrt 3))
        (fiberRepOfCStar (Twist.trivial HLSFreeGroupTwo) x
          (toReducedGroupoidCStar (Twist.trivial HLSFreeGroupTwo) hlsSymmetricSumSection)) := by
  let E := Twist.trivial HLSFreeGroupTwo
  let T₀ := toReducedGroupoidCStar E hlsSymmetricSumSection
  let φ : ℝ → ℝ := fun t ↦ max 0 (t - 2 * Real.sqrt 3)
  have hcont_hom : Continuous (fiberRepStarAlgHom E x) := by
    have heq : (fiberRepStarAlgHom E x :
        ReducedGroupoidCStar E → (FiberL2 E x →L[ℂ] FiberL2 E x)) = fiberRepOfCStar E x :=
      funext fun a ↦ fiberRepStarAlgHom_apply E x a
    rw [heq]
    exact (fiberRepOfCStar E x).continuous
  have hsa : IsSelfAdjoint T₀ := isSelfAdjoint_hlsSymmetricSum
  have hsa_x : IsSelfAdjoint (fiberRepStarAlgHom E x T₀) := hsa.map (fiberRepStarAlgHom E x)
  have hφ_cont : Continuous φ :=
    continuous_const.max (continuous_id.sub continuous_const)
  have hφ0 : φ 0 = 0 := by simp [φ]
  rw [hlsNonApproxElement_def, ← fiberRepStarAlgHom_apply E x,
    NonUnitalStarAlgHom.map_cfcₙ (fiberRepStarAlgHom E x) φ T₀ hφ_cont.continuousOn hφ0
      hcont_hom hsa hsa_x,
    cfcₙ_eq_cfc hφ_cont.continuousOn hφ0, fiberRepStarAlgHom_apply]

/-- The left regular representation at $\infty$ annihilates `hlsNonApproxElement` by Kesten's
spectral bound $\|\pi_\infty(\Pi(f_0))\| \le 2\sqrt{3}$. -/
theorem fiberRepOfCStar_infty_hlsNonApproxElement :
    fiberRepOfCStar (Twist.trivial HLSFreeGroupTwo) ⟨OnePoint.infty⟩ hlsNonApproxElement = 0 := by
  let E := Twist.trivial HLSFreeGroupTwo
  let T₀ := toReducedGroupoidCStar E hlsSymmetricSumSection
  let φ : ℝ → ℝ := fun t ↦ max 0 (t - 2 * Real.sqrt 3)
  let T_inf := fiberRepOfCStar E ⟨OnePoint.infty⟩ T₀
  have hnorm_inf : ‖T_inf‖ ≤ 2 * Real.sqrt 3 := by
    refine ContinuousLinearMap.opNorm_le_bound T_inf (by positivity) fun ξ ↦ ?_
    have hξ_eq : T_inf ξ =
        inftyFiberEquivFreeGroupL2.symm
          ((4 : ℂ) • freeGroupFinTwoMarkov (inftyFiberEquivFreeGroupL2 ξ)) := by
      dsimp only [T_inf]
      rw [← fiberRep_infty_hlsSymmetricSum_eq ξ, LinearIsometryEquiv.symm_apply_apply]
    rw [hξ_eq, LinearIsometryEquiv.norm_map, norm_smul, show ‖(4 : ℂ)‖ = 4 by norm_num]
    calc 4 * ‖freeGroupFinTwoMarkov (inftyFiberEquivFreeGroupL2 ξ)‖
        ≤ 4 * (‖freeGroupFinTwoMarkov‖ * ‖inftyFiberEquivFreeGroupL2 ξ‖) :=
          mul_le_mul_of_nonneg_left (freeGroupFinTwoMarkov.le_opNorm _) (by norm_num)
      _ ≤ 4 * ((Real.sqrt 3 / 2) * ‖ξ‖) := by
          rw [LinearIsometryEquiv.norm_map]
          gcongr
          exact norm_freeGroupFinTwoMarkov_le
      _ = 2 * Real.sqrt 3 * ‖ξ‖ := by ring
  rw [fiberRepOfCStar_hlsNonApproxElement_eq_cfc ⟨OnePoint.infty⟩]
  have hcongr : Set.EqOn φ 0 (spectrum ℝ T_inf) := by
    intro t ht
    have ht_norm : ‖t‖ ≤ ‖T_inf‖ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using
        spectrum.subset_closedBall_norm T_inf ht
    have ht_le : t ≤ 2 * Real.sqrt 3 :=
      (le_abs_self t).trans ((Real.norm_eq_abs t) ▸ ht_norm.trans hnorm_inf)
    simp [φ, sub_nonpos.mpr ht_le]
  rw [cfc_congr hcongr, cfc_zero ℝ T_inf]

private lemma norm_apply_le_norm_fiberRepCLM
    {E : Twist HLSFreeGroupTwo} (f : CompactlySupportedSection E)
    (γ : Quiver.Total HLSFreeGroupTwo) :
    ‖f γ‖ ≤ ‖fiberRepCLM f γ.left‖ := by
  let x := γ.left
  let η₁ : SourceFiber HLSFreeGroupTwo x := ⟨γ, rfl⟩
  let η₂ : SourceFiber HLSFreeGroupTwo x := ⟨gunit x, gunit_left x⟩
  let v₂ : LineFiber E η₂.val := LineFiber.mk 1 (Classical.arbitrary (E.Fiber η₂.val))
  have hv₂ : ‖v₂‖ = 1 := by simp [v₂, LineFiber.norm_mk]
  have hγ_eq : gmul η₁.val (ginv η₂.val) (by rw [ginv_right, η₁.property, η₂.property]) = γ := by
    dsimp only [η₁, η₂, x]
    rw [gmul_congr rfl (ginv_gunit γ.left) _ rfl]
    exact gmul_gunit γ rfl
  let w : LineFiber E η₁.val :=
    LineFiber.fiberCast (LineFiber.gmul_ginv_gmul_right (η₁.property.trans η₂.property.symm))
      (LineFiber.fiberMul (by simp)
        (f (gmul η₁.val (ginv η₂.val) (by rw [ginv_right, η₁.property, η₂.property]))) v₂)
  have hw_norm : ‖w‖ = ‖f γ‖ := by
    dsimp only [w]
    rw [LineFiber.norm_fiberCast, LineFiber.norm_fiberMul, hγ_eq, hv₂, mul_one]
  by_cases hw0 : ‖w‖ = 0
  · rw [← hw_norm, hw0]
    exact norm_nonneg _
  · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
    have hinner := inner_fiberRepCLM_single f x η₁ η₂ w v₂
    have hinner_self : ‖⟪w, w⟫_ℂ‖ = ‖w‖ * ‖w‖ := by
      rw [inner_self_eq_norm_sq_to_K, Complex.norm_pow]
      simp [sq]
    have hsq : ‖w‖ * ‖w‖ ≤ ‖w‖ * ‖fiberRepCLM f x‖ := by
      calc ‖w‖ * ‖w‖
          = ‖⟪w, w⟫_ℂ‖ := hinner_self.symm
        _ = ‖⟪fiberSingle E η₁ w, fiberRepCLM f x (fiberSingle E η₂ v₂)⟫_ℂ‖ := by rw [hinner]
        _ ≤ ‖fiberSingle E η₁ w‖ * ‖fiberRepCLM f x (fiberSingle E η₂ v₂)‖ :=
            norm_inner_le_norm _ _
        _ ≤ ‖fiberSingle E η₁ w‖ * (‖fiberRepCLM f x‖ * ‖fiberSingle E η₂ v₂‖) :=
            mul_le_mul_of_nonneg_left ((fiberRepCLM f x).le_opNorm _) (norm_nonneg _)
        _ = ‖w‖ * ‖fiberRepCLM f x‖ := by rw [norm_fiberSingle, norm_fiberSingle, hv₂, mul_one]
    linarith [le_of_mul_le_mul_left hsq hw_pos]

/-- Every Fourier coefficient of `hlsNonApproxElement` over $\infty$ vanishes. -/
theorem fourierCoeff_hlsNonApproxElement_of_infty {γ : Quiver.Total HLSFreeGroupTwo}
    (hγ : γ.left.toOnePoint = OnePoint.infty) :
    fourierCoeff hlsNonApproxElement γ = 0 := by
  let E := Twist.trivial HLSFreeGroupTwo
  have hleft : γ.left = ⟨OnePoint.infty⟩ := HLSGroupoid.ext hγ
  have hrep0 : fiberRepOfCStar E γ.left hlsNonApproxElement = 0 := by
    rw [hleft]
    exact fiberRepOfCStar_infty_hlsNonApproxElement
  rw [← norm_le_zero_iff]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  have hdense := denseRange_toReducedGroupoidCStar E hlsNonApproxElement
  rcases Metric.mem_closure_iff.mp hdense (ε / 2) (half_pos hε) with ⟨_, ⟨f, rfl⟩, hdist⟩
  rw [dist_eq_norm] at hdist
  have h1 : ‖fourierCoeff hlsNonApproxElement γ - f γ‖ ≤ ε / 2 := by
    have hfc : f γ = fourierCoeff (toReducedGroupoidCStar E f) γ := by
      rw [fourierCoeff_toReducedGroupoidCStar,
        CompactlySupportedSection.toVanishingAtInfinitySection_apply]
    rw [hfc, ← VanishingAtInfinitySection.sub_apply, ← map_sub]
    exact ((VanishingAtInfinitySection.norm_apply_le _ γ).trans
      (norm_fourierCoeff_le _)).trans hdist.le
  have h2 : ‖f γ‖ ≤ ε / 2 := by
    calc ‖f γ‖
        ≤ ‖fiberRepCLM f γ.left‖ := norm_apply_le_norm_fiberRepCLM f γ
      _ = ‖fiberRepOfCStar E γ.left (toReducedGroupoidCStar E f - hlsNonApproxElement)‖ := by
          rw [map_sub, fiberRepOfCStar_toReducedGroupoidCStar, hrep0, sub_zero]
      _ ≤ ‖toReducedGroupoidCStar E f - hlsNonApproxElement‖ :=
          norm_fiberRepOfCStar_le γ.left _
      _ = ‖hlsNonApproxElement - toReducedGroupoidCStar E f‖ := norm_sub_rev _ _
      _ ≤ ε / 2 := hdist.le
  calc ‖fourierCoeff hlsNonApproxElement γ‖
      = ‖(fourierCoeff hlsNonApproxElement γ - f γ) + f γ‖ := by rw [sub_add_cancel]
    _ ≤ ‖fourierCoeff hlsNonApproxElement γ - f γ‖ + ‖f γ‖ := norm_add_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add h1 h2
    _ = ε := add_halves ε

/-- The open support of
$a_{\mathrm{HLS}} = \varphi(\Pi(f_0)) \in C_r^*(G_{\mathrm{HLS}}(\mathbb{F}_2))$
lies inside the open invariant subgroupoid $G_{\mathbb{N}}$. -/
theorem openSupport_hlsNonApproxElement :
    openSupport hlsNonApproxElement ⊆
      hlsOpenInvariantSubgroupoid (FreeGroup (Fin 2)) freeGroupFinTwoCongruence := by
  intro γ hγ
  rw [mem_hlsOpenInvariantSubgroupoid_iff]
  intro hnone
  exact (mem_openSupport_iff hlsNonApproxElement γ).mp hγ
    (fourierCoeff_hlsNonApproxElement_of_infty hnone)

/-- Quantitative lower bound $\|\pi_n(a_{\mathrm{HLS}})\| \ge 4 - 2\sqrt{3}$ on every finite fiber
$n \in \mathbb{N}$ of `HLSFreeGroupTwo`. -/
theorem norm_fiberRepOfCStar_hlsNonApproxElement_ge (n : ℕ) :
    4 - 2 * Real.sqrt 3 ≤
      ‖fiberRepOfCStar (Twist.trivial HLSFreeGroupTwo) ⟨OnePoint.some n⟩
        hlsNonApproxElement‖ := by
  classical
  let E := Twist.trivial HLSFreeGroupTwo
  let T₀ := toReducedGroupoidCStar E hlsSymmetricSumSection
  let φ : ℝ → ℝ := fun t ↦ max 0 (t - 2 * Real.sqrt 3)
  have h4_gt : 0 < 4 - 2 * Real.sqrt 3 := by
    have hlt : 2 * Real.sqrt 3 < 4 := by
      nlinarith [Real.sqrt_nonneg 3, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    linarith
  have hfin : Finite (SourceFiber HLSFreeGroupTwo ⟨OnePoint.some n⟩) := by
    let e : FreeGroup (Fin 2) ⧸ freeGroupFinTwoCongruence n ≃
        SourceFiber HLSFreeGroupTwo ⟨OnePoint.some n⟩ :=
      { toFun := fun q ↦ ⟨⟨⟨OnePoint.some n⟩, ⟨OnePoint.some n⟩, ⟨q, rfl⟩⟩, rfl⟩
        invFun := fun η ↦
          cast (congrArg (HLSFiberGroup (FreeGroup (Fin 2)) freeGroupFinTwoCongruence)
            (congrArg HLSGroupoid.toOnePoint η.property)) η.val.hom.val
        left_inv := fun _ ↦ rfl
        right_inv := fun η ↦ by
          rcases η with ⟨⟨⟨x⟩, ⟨y⟩, ⟨h, hxy⟩⟩, hleft⟩
          have hx : x = OnePoint.some n := congrArg HLSGroupoid.toOnePoint hleft
          have hy : y = OnePoint.some n := (congrArg HLSGroupoid.toOnePoint hxy).symm.trans hx
          subst hx hy
          rfl }
    have := freeGroupFinTwoCongruence_finite_quotient n
    exact Finite.of_equiv _ e
  let ξ_n : FiberL2 E ⟨OnePoint.some n⟩ :=
    ⟨fun η ↦ LineFiber.mk 1 (⟨((1 : Circle), η.val), rfl⟩ : E.Fiber η.val),
      (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).mpr Summable.of_finite⟩
  have hξ_ne : ξ_n ≠ 0 := by
    intro h0
    let u₀ : SourceFiber HLSFreeGroupTwo ⟨OnePoint.some n⟩ :=
      ⟨gunit ⟨OnePoint.some n⟩, gunit_left _⟩
    have hval : ξ_n u₀ = (0 : FiberL2 E ⟨OnePoint.some n⟩) u₀ := by rw [h0]
    have hzero : (LineFiber.mk (1 : ℂ) (⟨((1 : Circle), u₀.val), rfl⟩ : E.Fiber u₀.val) :
        LineFiber E u₀.val) = 0 := by
      simpa [ξ_n] using hval
    have h10 : (1 : ℂ) = 0 := by
      rw [← LineFiber.coord_mk (⟨((1 : Circle), u₀.val), rfl⟩ : E.Fiber u₀.val) (1 : ℂ), hzero]
      exact map_zero (LineFiber.equivOfLift (⟨((1 : Circle), u₀.val), rfl⟩ : E.Fiber u₀.val)).symm
    exact one_ne_zero h10
  let T_n := fiberRepOfCStar E ⟨OnePoint.some n⟩ T₀
  have hsa_n : IsSelfAdjoint T_n := by
    change star (fiberRepOfCStar E ⟨OnePoint.some n⟩ T₀) = fiberRepOfCStar E ⟨OnePoint.some n⟩ T₀
    rw [← fiberRepOfCStar_star]
    exact congrArg (fiberRepOfCStar E ⟨OnePoint.some n⟩) isSelfAdjoint_hlsSymmetricSum
  have hTn_eig : T_n ξ_n = (4 : ℝ) • ξ_n := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    dsimp only [T_n, T₀]
    rw [fiberRepOfCStar_toReducedGroupoidCStar, hlsSymmetricSumSection_def,
      fiberRepCLM_add, fiberRepCLM_add, fiberRepCLM_add]
    refine lp.ext (funext fun η ↦ ?_)
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply]
    have hgen_n : ∀ s : FreeGroup (Fin 2),
        fiberRepCLM (hlsGeneratorSection s) ⟨OnePoint.some n⟩ ξ_n η = ξ_n η := by
      intro s
      rw [fiberRepCLM_apply]
      have hη_right : η.val.right = ⟨OnePoint.some n⟩ := by
        rw [← η.val.hom.property, η.property]
      let α₁ : RangeFiber HLSFreeGroupTwo η.val.right :=
        ⟨hlsProj _ _ (OnePoint.some n, s), (hlsProj_right _ _ _).trans hη_right.symm⟩
      rw [fiberRepFun_eq_sum_of_subset (hlsGeneratorSection s) ⟨OnePoint.some n⟩ ξ_n η
        (Finset.subset_insert α₁ _), Finset.sum_eq_single α₁]
      · have hmem : α₁.val ∈ hlsFullBisection s := by
          simp [α₁, hlsFullBisection]
        simp only [hlsGeneratorSection,
          ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hmem),
          ξ_n, lp.coe_mk, LineFiber.fiberMul_mk, LineFiber.fiberCast_mk, one_mul]
        congr 1
        apply Subtype.ext
        exact Prod.ext (one_mul 1) (gmul_gmul_ginv_left α₁.property)
      · intro α _ hα1
        have hnot_mem : α.val ∉ hlsFullBisection s := by
          rw [hlsFullBisection, mem_hlsClopenBisection_iff]
          rintro ⟨x, _, heq⟩
          have hx : x = OnePoint.some n := by
            have h1 := congrArg (fun γ ↦ γ.right.toOnePoint) heq
            simpa [α.property, hη_right] using h1
          subst x
          exact hα1 (Subtype.ext heq.symm)
        simp only [hlsGeneratorSection,
          ite_eq_right_iff.mpr fun hmem ↦ False.elim (hnot_mem hmem), LineFiber.zero_fiberMul]
        rw [← LineFiber.mk_zero (Classical.arbitrary (E.Fiber _)),
          LineFiber.fiberCast_mk, LineFiber.mk_zero]
      · intro hmem
        exact False.elim (hmem (Finset.mem_insert_self _ _))
    rw [hgen_n (FreeGroup.of 0), hgen_n (FreeGroup.of 0)⁻¹, hgen_n (FreeGroup.of 1),
      hgen_n (FreeGroup.of 1)⁻¹]
    push_cast
    have h4_eq : (4 : ℂ) = 1 + 1 + 1 + 1 := by norm_num
    rw [h4_eq, add_smul, add_smul, add_smul, one_smul]
  have hφ_cont : Continuous φ := continuous_const.max (continuous_id.sub continuous_const)
  have hvec_eq : fiberRepOfCStar E ⟨OnePoint.some n⟩ hlsNonApproxElement ξ_n =
      (4 - 2 * Real.sqrt 3 : ℝ) • ξ_n := by
    rw [fiberRepOfCStar_hlsNonApproxElement_eq_cfc ⟨OnePoint.some n⟩]
    change cfc φ T_n ξ_n = (4 - 2 * Real.sqrt 3 : ℝ) • ξ_n
    have heig : cfc φ T_n ξ_n = φ 4 • ξ_n :=
      PaperLib.ContinuousLinearMap.cfc_apply_eq_smul_of_apply_eq_smul
        hsa_n hφ_cont.continuousOn hTn_eig
    rw [heig, show φ 4 = 4 - 2 * Real.sqrt 3 by simp [φ, max_eq_right h4_gt.le]]
  have hnorm_vec : ‖fiberRepOfCStar E ⟨OnePoint.some n⟩ hlsNonApproxElement ξ_n‖ =
      (4 - 2 * Real.sqrt 3) * ‖ξ_n‖ := by
    rw [hvec_eq, norm_smul, Real.norm_eq_abs, abs_of_pos h4_gt]
  have hop_le : (4 - 2 * Real.sqrt 3) * ‖ξ_n‖ ≤
      ‖fiberRepOfCStar E ⟨OnePoint.some n⟩ hlsNonApproxElement‖ * ‖ξ_n‖ :=
    hnorm_vec ▸ (fiberRepOfCStar E ⟨OnePoint.some n⟩ hlsNonApproxElement).le_opNorm ξ_n
  exact le_of_mul_le_mul_right hop_le (norm_pos_iff.mpr hξ_ne)

/-- Non-approximability of $a_{\mathrm{HLS}}$ by compactly supported sections on $G_{\mathbb{N}}$:
$a_{\mathrm{HLS}} \notin \overline{C_c(G_{\mathbb{N}})}^{\|\cdot\|_r}$. -/
theorem not_mem_closure_hlsNonApproxElement :
    hlsNonApproxElement ∉
      closure {a : ReducedGroupoidCStar (Twist.trivial HLSFreeGroupTwo) |
        ∃ g : CompactlySupportedSection (Twist.trivial HLSFreeGroupTwo),
          sectionSupport (Twist.trivial HLSFreeGroupTwo) g.toFun ⊆
            hlsOpenInvariantSubgroupoid (FreeGroup (Fin 2)) freeGroupFinTwoCongruence ∧
          toReducedGroupoidCStar (Twist.trivial HLSFreeGroupTwo) g = a} := by
  let E := Twist.trivial HLSFreeGroupTwo
  have h4_gt : 0 < 4 - 2 * Real.sqrt 3 := by
    nlinarith [Real.sqrt_nonneg 3, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  rw [Metric.mem_closure_iff]
  intro hclos
  obtain ⟨_, ⟨g, hg_supp, rfl⟩, hy_dist⟩ := hclos ((4 - 2 * Real.sqrt 3) / 2) (by positivity)
  rw [dist_eq_norm] at hy_dist
  obtain ⟨N₀, hN₀⟩ := exists_nat_bound_of_compact_subset_hlsOpenInvariantSubgroupoid
    (FreeGroup (Fin 2)) freeGroupFinTwoCongruence g.hasCompactSupport_toFun hg_supp
  let n₀ := N₀ + 1
  have hrep_g0 : fiberRepOfCStar E ⟨OnePoint.some n₀⟩ (toReducedGroupoidCStar E g) = 0 := by
    rw [fiberRepOfCStar_toReducedGroupoidCStar]
    refine ContinuousLinearMap.ext fun ξ ↦ lp.ext (funext fun η ↦ ?_)
    rw [fiberRepCLM_apply, fiberRepFun_def]
    simp only [zero_apply]
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    have hα_left : α.val.left.toOnePoint = OnePoint.some n₀ := by
      rw [α.val.hom.property, α.property, ← η.val.hom.property, η.property]
    have hg0 : g α.val = 0 := by
      by_contra hne
      have hle := hN₀ α.val (subset_closure hne) n₀ hα_left
      omega
    rw [hg0, LineFiber.zero_fiberMul, ← LineFiber.mk_zero (Classical.arbitrary (E.Fiber _)),
      LineFiber.fiberCast_mk, LineFiber.mk_zero]
  have hdist_ge : 4 - 2 * Real.sqrt 3 ≤ ‖hlsNonApproxElement - toReducedGroupoidCStar E g‖ := by
    calc 4 - 2 * Real.sqrt 3
        ≤ ‖fiberRepOfCStar E ⟨OnePoint.some n₀⟩ hlsNonApproxElement‖ :=
          norm_fiberRepOfCStar_hlsNonApproxElement_ge n₀
      _ = ‖fiberRepOfCStar E ⟨OnePoint.some n₀⟩
            (hlsNonApproxElement - toReducedGroupoidCStar E g)‖ := by
          rw [map_sub, hrep_g0, sub_zero]
      _ ≤ ‖hlsNonApproxElement - toReducedGroupoidCStar E g‖ :=
          norm_fiberRepOfCStar_le (⟨OnePoint.some n₀⟩ : HLSFreeGroupTwo) _
  linarith

/-- Formulation of `not_mem_closure_hlsNonApproxElement` directly in terms of
`sectionsSupportedIn`. -/
theorem not_mem_closure_sectionsSupportedIn_hlsNonApproxElement :
    hlsNonApproxElement ∉
      closure (sectionsSupportedIn (Twist.trivial HLSFreeGroupTwo)
        (hlsOpenInvariantSubgroupoid (FreeGroup (Fin 2)) freeGroupFinTwoCongruence)) :=
  not_mem_closure_hlsNonApproxElement

end HLSFreeGroupCounterexample

end CStarAlgebra.EtaleGroupoid
