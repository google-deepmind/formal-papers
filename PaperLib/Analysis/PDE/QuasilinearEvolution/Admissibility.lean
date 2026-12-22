module

public import TauCeti.Analysis.Semigroups.Generator.Basic
public import TauCeti.Analysis.Semigroups.GrowthBound
public import TauCeti.Analysis.Semigroups.Similarity

import TauCeti.Analysis.Semigroups.CauchyProblem.Uniqueness
import TauCeti.Analysis.Semigroups.Generation.BoundedPerturbation
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Admissible Banach Subspaces and Pazy's Admissibility Theorem

This module formalizes the theory of $C_0$-semigroup admissibility along continuous injective linear
embeddings $\iota : Y \to X$ between real Banach spaces, together with operator parts in embedded
subspaces, similarity conjugation of unbounded operators along continuous linear equivalences
$Q : Y \simeq_L X$, Pazy's admissibility equivalence theorem, and bounded-commutator admissibility
criteria. All declarations in this module are proved under standard Lean axioms.

Given a strongly continuous semigroup $T$ on $X$ with infinitesimal generator $G$, a Banach space
$Y$ continuously injected into $X$ via $\iota : Y \to_L X$ is $T$-admissible
(`IsAdmissibleSubspace T ι`) when $T$ pulls back along $\iota$ to a strongly continuous semigroup
$T_Y$ on $Y$ satisfying $\iota (T_Y(t) y) = T(t) (\iota y)$ for all $t \ge 0$ and $y \in Y$. Pazy's
admissibility theorem characterizes admissibility via the similarity-conjugated part
`conjByEquiv Q (partInSubspace T.generator ι hι)` on $X$: $Y$ is $T$-admissible if and only if
$Q G_Y Q^{-1}$ generates a strongly continuous semigroup $T_1$ on $X$, in which case
$T_1 = T_Y.\mathrm{similar}\ Q$ and the generator of $T_Y$ is the part $G_Y$ of $G$ in $Y$.

## Main declarations

* `QuasilinearEvolution.partInSubspace`: the part $G_Y : Y \to_{\mathrm{l}.} Y$ of an unbounded
  operator $G : X \to_{\mathrm{l}.} X$ along an injective continuous linear map $\iota : Y \to_L X$.
* `QuasilinearEvolution.conjByEquiv`: the similarity-conjugated unbounded operator
  $Q G_Y Q^{-1} : X \to_{\mathrm{l}.} X$ along $Q : Y \simeq_L X$.
* `QuasilinearEvolution.similar_generator`: the generator of `T_Y.similar Q` equals
  `conjByEquiv Q T_Y.generator`.
* `QuasilinearEvolution.IsAdmissibleSubspace`, `QuasilinearEvolution.admissibleSemigroup`:
  $C_0$-semigroup admissibility of $(Y, \iota)$ for $T$ and the induced semigroup on $Y$.
* `QuasilinearEvolution.admissibleSemigroup_generator`: the generator of `admissibleSemigroup` is
  `partInSubspace T.generator ι hι`.
* `QuasilinearEvolution.isAdmissibleSubspace_iff_exists_generator_eq_conjByEquiv`: Pazy's
  admissibility equivalence theorem.
* `QuasilinearEvolution.isAdmissibleSubspace_of_conjByEquiv_eq_vadd`,
  `QuasilinearEvolution.isAdmissibleSubspace_of_generator_eq_neg_of_conjByEquiv_eq_vadd`:
  bounded-commutator admissibility corollaries (including quasi-contractive isometric transport).

## References

* Nilay Duruk Mutlubas, Igor Leite Freire, *Existence and uniqueness of periodic pseudospherical
  surfaces emanating from Cauchy problems*, arXiv:2309.06291 (2023) (source licensed under CC BY
  4.0).
-/

@[expose] public section

noncomputable section

open scoped Topology NNReal
open Filter Set MeasureTheory

namespace QuasilinearEvolution

open TauCeti.Semigroups

/-! ### 1. Operator parts in embedded subspaces and similarity conjugation -/

section OperatorPartAndConjugation

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The domain submodule of the part of an unbounded operator `G : X →ₗ.[ℝ] X` in `Y` along a
continuous linear map `ι : Y →L[ℝ] X`: those `y : Y` such that `ι y ∈ G.domain` and `G (ι y)` lies
in the range of `ι`. -/
def partInSubspaceDomain (G : X →ₗ.[ℝ] X) (ι : Y →L[ℝ] X) : Submodule ℝ Y where
  carrier := {y : Y | ∃ hy : ι y ∈ G.domain, ∃ z : Y, ι z = G ⟨ι y, hy⟩}
  zero_mem' := by
    have h0_mem : ι 0 ∈ G.domain := by rw [map_zero]; exact G.domain.zero_mem
    refine ⟨h0_mem, 0, ?_⟩
    have h0 : (⟨ι 0, h0_mem⟩ : G.domain) = 0 := Subtype.ext (map_zero ι)
    rw [h0, LinearPMap.map_zero, map_zero]
  add_mem' := by
    rintro y₁ y₂ ⟨hy₁, z₁, hz₁⟩ ⟨hy₂, z₂, hz₂⟩
    have hy₁₂ : ι (y₁ + y₂) ∈ G.domain := by
      rw [map_add]
      exact G.domain.add_mem hy₁ hy₂
    refine ⟨hy₁₂, z₁ + z₂, ?_⟩
    have hsub : (⟨ι (y₁ + y₂), hy₁₂⟩ : G.domain) = ⟨ι y₁, hy₁⟩ + ⟨ι y₂, hy₂⟩ :=
      Subtype.ext (map_add ι y₁ y₂)
    rw [map_add, hz₁, hz₂, hsub, G.map_add]
  smul_mem' := by
    rintro c y ⟨hy, z, hz⟩
    have hcy : ι (c • y) ∈ G.domain := by
      rw [map_smul]
      exact G.domain.smul_mem c hy
    refine ⟨hcy, c • z, ?_⟩
    have hsub : (⟨ι (c • y), hcy⟩ : G.domain) = c • ⟨ι y, hy⟩ :=
      Subtype.ext (map_smul ι c y)
    rw [map_smul, hz, hsub, G.map_smul]

@[simp, grind =]
lemma mem_partInSubspaceDomain_iff (G : X →ₗ.[ℝ] X) (ι : Y →L[ℝ] X) (y : Y) :
    y ∈ partInSubspaceDomain G ι ↔ ∃ hy : ι y ∈ G.domain, ∃ z : Y, ι z = G ⟨ι y, hy⟩ :=
  Iff.rfl

/-- The **part** of an unbounded operator `G : X →ₗ.[ℝ] X` in `Y` along an injective continuous
linear embedding `ι : Y →L[ℝ] X`, defined on `{y : Y | ∃ hy : ι y ∈ G.domain, ∃ z, ι z = G (ι y)}`
and sending `y` to the unique `z : Y` satisfying `ι z = G (ι y)`. -/
def partInSubspace (G : X →ₗ.[ℝ] X) (ι : Y →L[ℝ] X) (hι : Function.Injective ι) : Y →ₗ.[ℝ] Y where
  domain := partInSubspaceDomain G ι
  toFun :=
    { toFun := fun y ↦ y.property.choose_spec.choose
      map_add' := fun y₁ y₂ ↦ hι <| by
        have h₁ := y₁.property.choose_spec.choose_spec
        have h₂ := y₂.property.choose_spec.choose_spec
        have h₁₂ := (y₁ + y₂).property.choose_spec.choose_spec
        rw [map_add, h₁, h₂, h₁₂, ← G.map_add]
        congr 1
        ext
        exact map_add ι (y₁ : Y) (y₂ : Y)
      map_smul' := fun c y ↦ hι <| by
        have hy := y.property.choose_spec.choose_spec
        have hcy := (c • y).property.choose_spec.choose_spec
        simp only [RingHom.id_apply]
        rw [map_smul, hy, hcy, ← G.map_smul]
        congr 1
        ext
        exact map_smul ι c (y : Y) }

/-- Domain characterization for `partInSubspace`. -/
lemma partInSubspace_domain (G : X →ₗ.[ℝ] X) (ι : Y →L[ℝ] X) (hι : Function.Injective ι) :
    (partInSubspace G ι hι).domain = partInSubspaceDomain G ι :=
  rfl

/-- Membership in `(partInSubspace G ι hι).domain`. -/
@[simp, grind =]
lemma mem_partInSubspace_domain_iff (G : X →ₗ.[ℝ] X) (ι : Y →L[ℝ] X) (hι : Function.Injective ι)
    (y : Y) :
    y ∈ (partInSubspace G ι hι).domain ↔ ∃ hy : ι y ∈ G.domain, ∃ z : Y, ι z = G ⟨ι y, hy⟩ :=
  Iff.rfl

/-- Intertwining formula `ι (G_Y y) = G (ι y)` on the domain of `partInSubspace`. -/
@[simp, grind =]
lemma map_partInSubspace_apply (G : X →ₗ.[ℝ] X) (ι : Y →L[ℝ] X) (hι : Function.Injective ι)
    (y : (partInSubspace G ι hι).domain) :
    ι (partInSubspace G ι hι y) = G ⟨ι (y : Y), y.property.choose⟩ :=
  y.property.choose_spec.choose_spec

/-- Pointwise characterization of `partInSubspace G ι hι y = z`. -/
@[simp]
lemma partInSubspace_apply_eq_iff (G : X →ₗ.[ℝ] X) (ι : Y →L[ℝ] X) (hι : Function.Injective ι)
    (y : (partInSubspace G ι hι).domain) (z : Y) :
    partInSubspace G ι hι y = z ↔ ι z = G ⟨ι (y : Y), y.property.choose⟩ :=
  ⟨fun h ↦ h ▸ map_partInSubspace_apply G ι hι y,
    fun h ↦ hι ((map_partInSubspace_apply G ι hι y).trans h.symm)⟩

/-- Taking the part in `Y` commutes with negation of unbounded operators. -/
@[simp]
theorem partInSubspace_neg (G : X →ₗ.[ℝ] X) (ι : Y →L[ℝ] X) (hι : Function.Injective ι) :
    partInSubspace (-G) ι hι = -partInSubspace G ι hι := by
  refine LinearPMap.ext ?_ fun y hy₁ hy₂ ↦ ?_
  · ext y
    simp only [mem_partInSubspace_domain_iff, LinearPMap.neg_domain, LinearPMap.neg_apply]
    exact ⟨fun ⟨hy, z, hz⟩ ↦ ⟨hy, -z, by rw [map_neg ι, hz, neg_neg]⟩,
      fun ⟨hy, z, hz⟩ ↦ ⟨hy, -z, by rw [map_neg ι, hz]⟩⟩
  · apply hι
    rw [map_partInSubspace_apply, LinearPMap.neg_apply, LinearPMap.neg_apply, map_neg ι,
      map_partInSubspace_apply]

/-- The similarity-transported unbounded operator `Q ∘ G_Y ∘ Q⁻¹ : X →ₗ.[ℝ] X` along a continuous
linear equivalence `Q : Y ≃L[ℝ] X`, with domain `{x : X | Q.symm x ∈ G_Y.domain}` (equivalently
`G_Y.domain.map Q.toLinearEquiv`). -/
def conjByEquiv (Q : Y ≃L[ℝ] X) (G_Y : Y →ₗ.[ℝ] Y) : X →ₗ.[ℝ] X where
  domain := G_Y.domain.comap Q.symm.toLinearMap
  toFun :=
    { toFun := fun x ↦ Q (G_Y ⟨Q.symm (x : X), x.property⟩)
      map_add' := fun x₁ x₂ ↦ by
        have hsub : (⟨Q.symm ((x₁ + x₂ : (G_Y.domain.comap Q.symm.toLinearMap)) : X),
            (x₁ + x₂).property⟩ : G_Y.domain) =
              ⟨Q.symm x₁, x₁.property⟩ + ⟨Q.symm x₂, x₂.property⟩ := by
          ext
          exact map_add Q.symm (x₁ : X) (x₂ : X)
        rw [hsub, G_Y.map_add, map_add]
      map_smul' := fun c x ↦ by
        have hsub : (⟨Q.symm ((c • x : (G_Y.domain.comap Q.symm.toLinearMap)) : X),
            (c • x).property⟩ : G_Y.domain) = c • ⟨Q.symm x, x.property⟩ := by
          ext
          exact map_smul Q.symm c (x : X)
        simp only [RingHom.id_apply]
        rw [hsub, G_Y.map_smul, map_smul] }

/-- Definitional formula for `conjByEquiv`. -/
lemma conjByEquiv_def (Q : Y ≃L[ℝ] X) (G_Y : Y →ₗ.[ℝ] Y) :
    (conjByEquiv Q G_Y).domain = G_Y.domain.comap Q.symm.toLinearMap :=
  rfl

/-- Membership in `(conjByEquiv Q G_Y).domain` holds iff `Q.symm x ∈ G_Y.domain`. -/
@[simp, grind =]
lemma mem_conjByEquiv_domain_iff (Q : Y ≃L[ℝ] X) (G_Y : Y →ₗ.[ℝ] Y) (x : X) :
    x ∈ (conjByEquiv Q G_Y).domain ↔ Q.symm x ∈ G_Y.domain :=
  Iff.rfl

/-- The domain of `conjByEquiv Q G_Y` equals the direct image `G_Y.domain.map Q.toLinearEquiv`. -/
theorem conjByEquiv_domain_eq_map (Q : Y ≃L[ℝ] X) (G_Y : Y →ₗ.[ℝ] Y) :
    (conjByEquiv Q G_Y).domain = G_Y.domain.map Q.toLinearEquiv.toLinearMap := by
  ext x
  simp only [mem_conjByEquiv_domain_iff, Submodule.mem_map, ContinuousLinearEquiv.coe_toLinearEquiv,
    LinearEquiv.coe_toLinearMap]
  exact ⟨fun hx ↦ ⟨Q.symm x, hx, Q.apply_symm_apply x⟩,
    by rintro ⟨y, hy, rfl⟩; simpa using hy⟩

/-- Pointwise action of `conjByEquiv Q G_Y` on its domain. -/
@[simp, grind =]
lemma conjByEquiv_apply (Q : Y ≃L[ℝ] X) (G_Y : Y →ₗ.[ℝ] Y) (x : (conjByEquiv Q G_Y).domain) :
    conjByEquiv Q G_Y x = Q (G_Y ⟨Q.symm (x : X), x.property⟩) :=
  rfl

/-- Conjugating by `Q` and then by `Q.symm` recovers the original unbounded operator on `Y`. -/
@[simp]
theorem conjByEquiv_symm_conjByEquiv (Q : Y ≃L[ℝ] X) (G_Y : Y →ₗ.[ℝ] Y) :
    conjByEquiv Q.symm (conjByEquiv Q G_Y) = G_Y := by
  refine LinearPMap.ext (by ext y; simp) fun y hy₁ hy₂ ↦ ?_
  simp only [conjByEquiv_apply, ContinuousLinearEquiv.symm_symm,
    ContinuousLinearEquiv.symm_apply_apply]

/-- Conjugating by `Q.symm` and then by `Q` recovers the original unbounded operator on `X`. -/
@[simp]
theorem conjByEquiv_conjByEquiv_symm (Q : Y ≃L[ℝ] X) (G : X →ₗ.[ℝ] X) :
    conjByEquiv Q (conjByEquiv Q.symm G) = G :=
  conjByEquiv_symm_conjByEquiv Q.symm G

/-- Similarity conjugation commutes with negation of unbounded operators. -/
@[simp]
theorem conjByEquiv_neg (Q : Y ≃L[ℝ] X) (G_Y : Y →ₗ.[ℝ] Y) :
    conjByEquiv Q (-G_Y) = -conjByEquiv Q G_Y := by
  refine LinearPMap.ext (by ext x; simp) fun x hx₁ hx₂ ↦ ?_
  simp only [conjByEquiv_apply, LinearPMap.neg_apply, map_neg]

/-- The infinitesimal generator of the similarity-transported semigroup `T_Y.similar Q` is
`conjByEquiv Q T_Y.generator`. -/
theorem similar_generator (T_Y : StronglyContinuousSemigroup Y)
    (Q : Y ≃L[ℝ] X) :
    (T_Y.similar Q).generator = conjByEquiv Q T_Y.generator := by
  refine LinearPMap.ext ?_ fun x hx₁ hx₂ ↦ ?_
  · ext x
    rw [(T_Y.similar Q).generator_domain, T_Y.mem_similar_domain_iff, mem_conjByEquiv_domain_iff,
      T_Y.generator_domain]
  · have hx_dom : (x : X) ∈ (T_Y.similar Q).domain := by
      rwa [(T_Y.similar Q).generator_domain] at hx₁
    rw [T_Y.similar_generator_apply Q hx_dom, conjByEquiv_apply]

end OperatorPartAndConjugation

/-! ### 2. Admissible subspaces and Pazy's admissibility equivalence theorem -/

section Admissibility

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A normed space `Y` equipped with a continuous linear map `ι : Y →L[ℝ] X` is an **admissible
subspace** for a strongly continuous semigroup `T : StronglyContinuousSemigroup X` when there exists
a strongly continuous semigroup `T_Y` on `Y` intertwining with `T` along `ι`, i.e.,
`ι (T_Y t y) = T t (ι y)` for all `t : ℝ≥0` and `y : Y`. -/
def IsAdmissibleSubspace (T : StronglyContinuousSemigroup X) (ι : Y →L[ℝ] X) : Prop :=
  ∃ T_Y : StronglyContinuousSemigroup Y, ∀ (t : ℝ≥0) (y : Y), ι (T_Y t y) = T t (ι y)

/-- Definitional equality for `IsAdmissibleSubspace`. -/
lemma isAdmissibleSubspace_def (T : StronglyContinuousSemigroup X) (ι : Y →L[ℝ] X) :
    IsAdmissibleSubspace T ι =
      (∃ T_Y : StronglyContinuousSemigroup Y, ∀ (t : ℝ≥0) (y : Y), ι (T_Y t y) = T t (ι y)) :=
  rfl

/-- Unfolding equivalence for `IsAdmissibleSubspace`. -/
@[simp, grind =]
lemma isAdmissibleSubspace_iff {T : StronglyContinuousSemigroup X} {ι : Y →L[ℝ] X} :
    IsAdmissibleSubspace T ι ↔
      ∃ T_Y : StronglyContinuousSemigroup Y, ∀ (t : ℝ≥0) (y : Y), ι (T_Y t y) = T t (ι y) :=
  Iff.rfl

/-- The induced strongly continuous semigroup on an admissible subspace `(Y, ι)`. -/
def admissibleSemigroup {T : StronglyContinuousSemigroup X} {ι : Y →L[ℝ] X}
    (hadm : IsAdmissibleSubspace T ι) : StronglyContinuousSemigroup Y :=
  hadm.choose

/-- Intertwining identity for `admissibleSemigroup` at nonnegative times `t : ℝ≥0`. -/
@[simp, grind =]
theorem map_admissibleSemigroup_apply {T : StronglyContinuousSemigroup X} {ι : Y →L[ℝ] X}
    (hadm : IsAdmissibleSubspace T ι) (t : ℝ≥0) (y : Y) :
    ι (admissibleSemigroup hadm t y) = T t (ι y) :=
  hadm.choose_spec t y

/-- Real-time intertwining identity for `admissibleSemigroup` at all `t : ℝ`. -/
@[simp]
theorem map_admissibleSemigroup_realOperator_apply {T : StronglyContinuousSemigroup X}
    {ι : Y →L[ℝ] X} (hadm : IsAdmissibleSubspace T ι) (t : ℝ) (y : Y) :
    ι ((admissibleSemigroup hadm).realOperator t y) = T.realOperator t (ι y) := by
  rw [StronglyContinuousSemigroup.realOperator_def, StronglyContinuousSemigroup.realOperator_def,
    map_admissibleSemigroup_apply]

/-- Uniqueness of the induced semigroup on an admissible subspace when `ι` is injective: any
`T_Y : StronglyContinuousSemigroup Y` intertwining with `T` along `ι` equals
`admissibleSemigroup hadm`. -/
theorem admissibleSemigroup_eq_of_intertwine {T : StronglyContinuousSemigroup X} {ι : Y →L[ℝ] X}
    (hadm : IsAdmissibleSubspace T ι) (hι : Function.Injective ι)
    {T_Y : StronglyContinuousSemigroup Y}
    (hT_Y : ∀ (t : ℝ≥0) (y : Y), ι (T_Y t y) = T t (ι y)) :
    admissibleSemigroup hadm = T_Y := by
  ext t y
  exact hι ((map_admissibleSemigroup_apply hadm t y).trans (hT_Y t y).symm)

variable [CompleteSpace X] [CompleteSpace Y]

/-- Laplace-transform resolvent intertwining along an admissible subspace embedding `ι`. -/
private lemma map_admissibleSemigroup_resolvent_apply {T : StronglyContinuousSemigroup X}
    {ι : Y →L[ℝ] X} (hadm : IsAdmissibleSubspace T ι) {ωX MX ωY MY : ℝ}
    (hbX : T.HasGrowthBound ωX MX) (hbY : (admissibleSemigroup hadm).HasGrowthBound ωY MY)
    {lam : ℝ} (hlamX : ωX < lam) (hlamY : ωY < lam) (w : Y) :
    ι ((admissibleSemigroup hadm).resolvent hbY lam hlamY w) =
      T.resolvent hbX lam hlamX (ι w) := by
  rw [StronglyContinuousSemigroup.resolvent_apply, StronglyContinuousSemigroup.resolvent_apply,
    ← ι.integral_comp_comm
      ((admissibleSemigroup hadm).integrableOn_resolvent_integrand hbY lam hlamY w).integrable]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  simp only [map_smul, map_admissibleSemigroup_realOperator_apply]

/-- **Generator of the restricted semigroup on an admissible subspace**: if `(Y, ι)` is
`T`-admissible along an injective continuous linear map `ι` between real Banach spaces, then the
infinitesimal generator of `admissibleSemigroup hadm` is the part of `T.generator` in `Y`. -/
theorem admissibleSemigroup_generator {T : StronglyContinuousSemigroup X} {ι : Y →L[ℝ] X}
    (hadm : IsAdmissibleSubspace T ι) (hι : Function.Injective ι) :
    (admissibleSemigroup hadm).generator = partInSubspace T.generator ι hι := by
  have hle : (admissibleSemigroup hadm).generator ≤ partInSubspace T.generator ι hι := by
    have hdom_sub : ∀ y : Y, y ∈ (admissibleSemigroup hadm).generator.domain →
        y ∈ (partInSubspace T.generator ι hι).domain := by
      intro y hy
      have hy_dom : y ∈ (admissibleSemigroup hadm).domain := by
        rwa [← (admissibleSemigroup hadm).generator_domain]
      have hquot := (ι.continuous.tendsto _).comp
        ((admissibleSemigroup hadm).generator_tendsto ⟨y, hy_dom⟩)
      have hquot' : Tendsto (fun t : ℝ ↦ (1 / t) • (T.realOperator t (ι y) - ι y))
          (nhdsWithin 0 (Ioi 0)) (nhds (ι ((admissibleSemigroup hadm).generator ⟨y, hy⟩))) := by
        refine hquot.congr' (Eventually.of_forall fun t ↦ ?_)
        simp only [Function.comp_apply, map_smul, map_sub,
          map_admissibleSemigroup_realOperator_apply]
      have hιy : ι y ∈ T.domain := (T.mem_domain_iff_tendsto (ι y)).mpr ⟨_, hquot'⟩
      have hιy_gen : ι y ∈ T.generator.domain := by rwa [T.generator_domain]
      rw [mem_partInSubspace_domain_iff]
      exact ⟨hιy_gen, (admissibleSemigroup hadm).generator ⟨y, hy⟩,
        (T.generator_eq_of_tendsto hιy hquot').symm⟩
    refine ⟨hdom_sub, fun y z hyz ↦ ?_⟩
    apply hι
    rw [map_partInSubspace_apply]
    have hy_dom : (y : Y) ∈ (admissibleSemigroup hadm).domain := by
      rw [← (admissibleSemigroup hadm).generator_domain]
      exact y.property
    have hquot := (ι.continuous.tendsto _).comp
      ((admissibleSemigroup hadm).generator_tendsto ⟨(y : Y), hy_dom⟩)
    have hquot' : Tendsto (fun t : ℝ ↦ (1 / t) • (T.realOperator t (ι (y : Y)) - ι (y : Y)))
        (nhdsWithin 0 (Ioi 0)) (nhds (ι ((admissibleSemigroup hadm).generator y))) := by
      refine hquot.congr' (Eventually.of_forall fun t ↦ ?_)
      simp only [Function.comp_apply, map_smul, map_sub,
        map_admissibleSemigroup_realOperator_apply]
    have hιy : ι (y : Y) ∈ T.domain := (T.mem_domain_iff_tendsto _).mpr ⟨_, hquot'⟩
    have hgen_eq := T.generator_eq_of_tendsto hιy hquot'
    rw [← hgen_eq]
    congr 1
    exact Subtype.ext (congrArg ι hyz)
  have hdom_eq :
      (admissibleSemigroup hadm).generator.domain = (partInSubspace T.generator ι hι).domain := by
    refine le_antisymm hle.1 fun y hy ↦ ?_
    rw [mem_partInSubspace_domain_iff] at hy
    obtain ⟨hιy, z, hz⟩ := hy
    obtain ⟨ωX, MX, hbX⟩ := T.existsGrowthBound
    obtain ⟨ωY, MY, hbY⟩ := (admissibleSemigroup hadm).existsGrowthBound
    let lam : ℝ := max ωX ωY + 1
    have hlamX : ωX < lam := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
    have hlamY : ωY < lam := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
    let w : Y := lam • y - z
    have hres_intertwine :
        ι ((admissibleSemigroup hadm).resolvent hbY lam hlamY w) =
          T.resolvent hbX lam hlamX (ι w) :=
      map_admissibleSemigroup_resolvent_apply hadm hbX hbY hlamX hlamY w
    have hιw : ι w = lam • ι y - T.generator ⟨ι y, hιy⟩ := by
      simp only [w, map_sub, map_smul, hz]
    have hιy_dom : ι y ∈ T.domain := by rwa [← T.generator_domain]
    have hleft : T.resolvent hbX lam hlamX (ι w) = ι y := by
      rw [hιw]
      exact T.resolventLeftInv hbX lam hlamX ⟨ι y, hιy_dom⟩
    have hy_eq : (admissibleSemigroup hadm).resolvent hbY lam hlamY w = y :=
      hι (hres_intertwine.trans hleft)
    rw [(admissibleSemigroup hadm).generator_domain, ← hy_eq]
    exact (admissibleSemigroup hadm).resolvent_mem_domain hbY lam hlamY w
  exact LinearPMap.eq_of_le_of_domain_eq hle hdom_eq

/-- If `(Y, ι)` is `T`-admissible and `Q : Y ≃L[ℝ] X` is a continuous linear isomorphism, then the
generator of `(admissibleSemigroup hadm).similar Q` is
`conjByEquiv Q (partInSubspace T.generator ι hι)`. -/
theorem similar_admissibleSemigroup_generator {T : StronglyContinuousSemigroup X} {ι : Y →L[ℝ] X}
    (hadm : IsAdmissibleSubspace T ι) (hι : Function.Injective ι) (Q : Y ≃L[ℝ] X) :
    ((admissibleSemigroup hadm).similar Q).generator =
      conjByEquiv Q (partInSubspace T.generator ι hι) := by
  rw [similar_generator, admissibleSemigroup_generator hadm hι]

/-- **Pazy's Admissibility Theorem** (A. Pazy, *Semigroups of Linear Operators and Applications to
Partial Differential Equations*, Springer, 1983): given real Banach spaces `X` and `Y`, an injective
continuous linear map `ι : Y →L[ℝ] X`, a strongly continuous semigroup
`T : StronglyContinuousSemigroup X`, and a continuous linear isomorphism `Q : Y ≃L[ℝ] X`, the
subspace `(Y, ι)` is `T`-admissible if and only if
`conjByEquiv Q (partInSubspace T.generator ι hι)` is the infinitesimal generator of a strongly
continuous semigroup `T₁` on `X`. -/
theorem isAdmissibleSubspace_iff_exists_generator_eq_conjByEquiv
    (T : StronglyContinuousSemigroup X) {ι : Y →L[ℝ] X} (hι : Function.Injective ι)
    (Q : Y ≃L[ℝ] X) :
    IsAdmissibleSubspace T ι ↔
      ∃ T₁ : StronglyContinuousSemigroup X,
        T₁.generator = conjByEquiv Q (partInSubspace T.generator ι hι) := by
  constructor
  · intro hadm
    exact ⟨(admissibleSemigroup hadm).similar Q,
      similar_admissibleSemigroup_generator hadm hι Q⟩
  · rintro ⟨T₁, hT₁⟩
    let T_Y : StronglyContinuousSemigroup Y := T₁.similar Q.symm
    have hT_Y_gen : T_Y.generator = partInSubspace T.generator ι hι := by
      rw [similar_generator, hT₁, conjByEquiv_symm_conjByEquiv]
    have hintertwine_dom : ∀ y ∈ T_Y.domain, ∀ t : ℝ≥0, ι (T_Y t y) = T t (ι y) := by
      intro y hy t
      have hclass_Y : IsClassicalSolution T_Y.generator y (fun s ↦ T_Y.realOperator s y) :=
        T_Y.isClassicalSolution_realOperator ⟨y, hy⟩
      obtain ⟨_, v', hv'_cont, hv'_spec⟩ := isClassicalSolution_iff.mp hclass_Y
      have hclass_X : IsClassicalSolution T.generator (ι y)
          (fun s ↦ ι (T_Y.realOperator s y)) := by
        rw [isClassicalSolution_iff]
        refine ⟨by rw [T_Y.realOperator_zero_apply], fun s ↦ ι (v' s),
          ι.continuous.comp_continuousOn hv'_cont, fun s hs ↦ ?_⟩
        obtain ⟨hvs, hderiv_s, hv's_eq⟩ := hv'_spec s hs
        have hvs_part : T_Y.realOperator s y ∈ (partInSubspace T.generator ι hι).domain := by
          rwa [← hT_Y_gen]
        refine ⟨hvs_part.choose, ι.hasFDerivAt.comp_hasDerivWithinAt s hderiv_s, ?_⟩
        change ι (v' s) = T.generator ⟨ι (T_Y.realOperator s y), hvs_part.choose⟩
        rw [hv's_eq]
        have hgen_eq : T_Y.generator ⟨T_Y.realOperator s y, hvs⟩ =
            partInSubspace T.generator ι hι ⟨T_Y.realOperator s y, hvs_part⟩ :=
          LinearPMap.congr_fun hT_Y_gen hvs hvs_part
        rw [hgen_eq, map_partInSubspace_apply]
      have heq := hclass_X.eq_realOperator t.coe_nonneg
      simpa only [StronglyContinuousSemigroup.realOperator_coe] using heq
    refine ⟨T_Y, fun t y ↦ ?_⟩
    have hclm : ι.comp (T_Y t) = (T t).comp ι :=
      ContinuousLinearMap.ext_on (by rw [Submodule.span_eq]; exact T_Y.dense_domain)
        fun z hz ↦ hintertwine_dom z hz t
    exact DFunLike.congr_fun hclm y

/-- Uniqueness identification in Pazy's admissibility theorem: if `T₁` has generator
`conjByEquiv Q (partInSubspace T.generator ι hι)`, then `(Y, ι)` is `T`-admissible and
`T₁ = (admissibleSemigroup hadm).similar Q`. -/
theorem admissibleSemigroup_similar_eq_of_generator_eq_conjByEquiv
    {T T₁ : StronglyContinuousSemigroup X} {ι : Y →L[ℝ] X} (hι : Function.Injective ι)
    (Q : Y ≃L[ℝ] X) (hT₁ : T₁.generator = conjByEquiv Q (partInSubspace T.generator ι hι))
    (hadm : IsAdmissibleSubspace T ι) :
    (admissibleSemigroup hadm).similar Q = T₁ :=
  StronglyContinuousSemigroup.eq_of_generator_eq
    ((similar_admissibleSemigroup_generator hadm hι Q).trans hT₁.symm)

/-! ### 3. Bounded-commutator admissibility corollaries -/

/-- **Bounded-Commutator Admissibility Corollary**: if `Q : Y ≃L[ℝ] X` conjugates the part of
`T.generator` in `Y` to a bounded perturbation `B +ᵥ T.generator` on `X`, then `(Y, ι)` is
`T`-admissible. -/
theorem isAdmissibleSubspace_of_conjByEquiv_eq_vadd
    (T : StronglyContinuousSemigroup X) {ι : Y →L[ℝ] X} (hι : Function.Injective ι)
    (Q : Y ≃L[ℝ] X) {B : X →L[ℝ] X}
    (hcomm : conjByEquiv Q (partInSubspace T.generator ι hι) = (B : X →ₗ[ℝ] X) +ᵥ T.generator) :
    IsAdmissibleSubspace T ι := by
  obtain ⟨ω, M, hb⟩ := T.existsGrowthBound
  obtain ⟨T₁, hT₁_gen, _⟩ := T.exists_generator_eq_vadd hb B
  exact (isAdmissibleSubspace_iff_exists_generator_eq_conjByEquiv T hι Q).mpr
    ⟨T₁, hT₁_gen.trans hcomm.symm⟩

/-- Quasi-contractive specialization of the bounded-commutator admissibility corollary: if
`‖T t‖ ≤ exp (ω * t)` for all `t : ℝ≥0`, `Q : Y ≃L[ℝ] X`, and
`conjByEquiv Q (partInSubspace T.generator ι hι) = B +ᵥ T.generator`, then `(Y, ι)` is
`T`-admissible and `(admissibleSemigroup hadm).similar Q` satisfies the quasi-contractive growth
bound `(ω + ‖B‖, 1)`. -/
theorem isAdmissibleSubspace_of_quasiContractive_of_conjByEquiv_eq_vadd
    (T : StronglyContinuousSemigroup X) {ω : ℝ}
    (hω : ∀ t : ℝ≥0, ‖T t‖ ≤ Real.exp (ω * (t : ℝ)))
    {ι : Y →L[ℝ] X} (hι : Function.Injective ι) (Q : Y ≃L[ℝ] X) {B : X →L[ℝ] X}
    (hcomm : conjByEquiv Q (partInSubspace T.generator ι hι) = (B : X →ₗ[ℝ] X) +ᵥ T.generator) :
    ∃ hadm : IsAdmissibleSubspace T ι,
      ((admissibleSemigroup hadm).similar Q).HasGrowthBound (ω + ‖B‖) 1 := by
  have hb : T.HasGrowthBound ω 1 :=
    StronglyContinuousSemigroup.hasGrowthBound_of_bound le_rfl fun t ht ↦ by
      rw [one_mul, StronglyContinuousSemigroup.realOperator_def]
      have hbound := hω t.toNNReal
      rwa [Real.coe_toNNReal t ht] at hbound
  obtain ⟨T₁, hT₁_gen, hT₁_bound⟩ := T.exists_generator_eq_vadd_of_hasGrowthBound_one hb B
  have hadm : IsAdmissibleSubspace T ι :=
    (isAdmissibleSubspace_iff_exists_generator_eq_conjByEquiv T hι Q).mpr
      ⟨T₁, hT₁_gen.trans hcomm.symm⟩
  refine ⟨hadm, ?_⟩
  rwa [admissibleSemigroup_similar_eq_of_generator_eq_conjByEquiv hι Q
    (hT₁_gen.trans hcomm.symm) hadm]

/-- Negative-generator form of the bounded-commutator admissibility corollary: if `T.generator = -A`
and `conjByEquiv Q (partInSubspace A ι hι) = B +ᵥ A` for a bounded operator `B : X →L[ℝ] X`, then
`(Y, ι)` is `T`-admissible and `(admissibleSemigroup hadm).generator = -partInSubspace A ι hι`. -/
theorem isAdmissibleSubspace_of_generator_eq_neg_of_conjByEquiv_eq_vadd
    {T : StronglyContinuousSemigroup X} {A : X →ₗ.[ℝ] X} (hgen : T.generator = -A)
    {ι : Y →L[ℝ] X} (hι : Function.Injective ι) (Q : Y ≃L[ℝ] X) {B : X →L[ℝ] X}
    (hcomm : conjByEquiv Q (partInSubspace A ι hι) = (B : X →ₗ[ℝ] X) +ᵥ A) :
    ∃ hadm : IsAdmissibleSubspace T ι,
      (admissibleSemigroup hadm).generator = -partInSubspace A ι hι := by
  have hcomm_neg :
      conjByEquiv Q (partInSubspace T.generator ι hι) = ((-B : X →L[ℝ] X) : X →ₗ[ℝ] X) +ᵥ
        T.generator := by
    rw [hgen, partInSubspace_neg, conjByEquiv_neg, hcomm]
    refine LinearPMap.ext (by ext x; simp) fun x hx₁ hx₂ ↦ ?_
    simp only [LinearPMap.neg_apply, LinearPMap.vadd_apply, ContinuousLinearMap.toLinearMap_neg,
      LinearMap.neg_apply, neg_add_rev]
    abel
  have hadm := isAdmissibleSubspace_of_conjByEquiv_eq_vadd T hι Q hcomm_neg
  refine ⟨hadm, ?_⟩
  rw [admissibleSemigroup_generator hadm hι, hgen, partInSubspace_neg]

/-- Isometric transport of quasi-contractivity onto an admissible subspace: when `Q : Y ≃ₗᵢ[ℝ] X`
is a linear isometric equivalence, `‖T t‖ ≤ exp (ω * t)`, and
`conjByEquiv Q.toContinuousLinearEquiv (partInSubspace T.generator ι hι) = B +ᵥ T.generator`, the
restricted semigroup on `Y` satisfies `‖admissibleSemigroup hadm t‖ ≤ exp ((ω + ‖B‖) * t)`. -/
theorem norm_admissibleSemigroup_le_of_isometry
    (T : StronglyContinuousSemigroup X) {ω : ℝ}
    (hω : ∀ t : ℝ≥0, ‖T t‖ ≤ Real.exp (ω * (t : ℝ)))
    {ι : Y →L[ℝ] X} (hι : Function.Injective ι) (Q : Y ≃ₗᵢ[ℝ] X) {B : X →L[ℝ] X}
    (hcomm : conjByEquiv Q.toContinuousLinearEquiv (partInSubspace T.generator ι hι) =
      (B : X →ₗ[ℝ] X) +ᵥ T.generator) :
    ∃ hadm : IsAdmissibleSubspace T ι,
      ∀ t : ℝ≥0, ‖admissibleSemigroup hadm t‖ ≤ Real.exp ((ω + ‖B‖) * (t : ℝ)) := by
  obtain ⟨hadm, hbound⟩ :=
    isAdmissibleSubspace_of_quasiContractive_of_conjByEquiv_eq_vadd T hω hι
      Q.toContinuousLinearEquiv hcomm
  refine ⟨hadm, fun t ↦ ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_nonneg _) fun y ↦ ?_
  have hsim : Q (admissibleSemigroup hadm t y) =
      ((admissibleSemigroup hadm).similar Q.toContinuousLinearEquiv) t (Q y) := by
    rw [StronglyContinuousSemigroup.similar_apply_apply]
    simp
  rw [← Q.norm_map (admissibleSemigroup hadm t y), hsim]
  calc
    ‖((admissibleSemigroup hadm).similar Q.toContinuousLinearEquiv) t (Q y)‖
        ≤ ‖((admissibleSemigroup hadm).similar Q.toContinuousLinearEquiv) t‖ * ‖Q y‖ :=
          ContinuousLinearMap.le_opNorm _ _
    _ ≤ Real.exp ((ω + ‖B‖) * (t : ℝ)) * ‖y‖ := by
          rw [Q.norm_map]
          have hb_t := hbound.bound (t : ℝ) t.coe_nonneg
          rw [StronglyContinuousSemigroup.realOperator_coe, one_mul] at hb_t
          exact mul_le_mul_of_nonneg_right hb_t (norm_nonneg y)

end Admissibility

end QuasilinearEvolution

end
