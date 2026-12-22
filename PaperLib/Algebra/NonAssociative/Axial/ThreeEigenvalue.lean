module

public import PaperLib.Algebra.NonAssociative.Axial.Structure
public import PaperLib.Algebra.NonAssociative.BaricAlgebra

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Three-Eigenvalue Axial Fusion Law, Miyamoto Closure, and Baric Axial Algebras

The $\mathbb{Z}/2\mathbb{Z}$-graded three-eigenvalue fusion law $\mathcal{J}(\alpha, \beta)$ for
distinct eigenvalues $1, \alpha, \beta \in K$, three-part eigenspace decompositions and explicit
Miyamoto involution identities for primitive $\mathcal{J}(\alpha, \beta)$-axes, general Miyamoto
closure and word-span stabilization for arbitrary $\mathbb{Z}/2\mathbb{Z}$-graded fusion laws,
and symmetric axis projections, baric axial algebras, and the four-generated dimension conjecture.

## Main declarations

- `AxialAlgebra.threeEigenFusionLaw`, `AxialAlgebra.isPrimitiveAxis_threeEigen_of_jordan`
- `AxialAlgebra.threeEigen_decomp_unique`, `AxialAlgebra.eq_axisProj_add_eigenProj_threeEigen`,
  `AxialAlgebra.mul_eq_axisProj_add_eigenProj_threeEigen`,
  `AxialAlgebra.miyamoto_eq_axisProj_add_sub_eigenProj_threeEigen`,
  `AxialAlgebra.sub_smul_eigenProj_alpha_threeEigen`,
  `AxialAlgebra.sub_smul_eigenProj_beta_threeEigen`,
  `AxialAlgebra.eigenProj_alpha_threeEigen_eq`, `AxialAlgebra.eigenProj_beta_threeEigen_eq`,
  `AxialAlgebra.mul_mul_threeEigen`, `AxialAlgebra.miyamoto_threeEigen_eq`,
  `AxialAlgebra.mul_eq_miyamoto_threeEigen`, `AxialAlgebra.eigenProj_alpha_eq_miyamoto`,
  `AxialAlgebra.eigenProj_beta_eq_miyamoto`, `AxialAlgebra.miyamoto_conj_miyamoto`,
  `AxialAlgebra.axisProj_map_equiv`, `AxialAlgebra.axisProj_miyamoto_apply`
- `AxialAlgebra.MiyamotoClosure`, `AxialAlgebra.MiyamotoClosure.isPrimitiveAxis`,
  `AxialAlgebra.MiyamotoClosure.subset`, `AxialAlgebra.miyamotoIterates`,
  `AxialAlgebra.miyamotoIterates_mono`, `AxialAlgebra.miyamotoIterates_subset_miyamotoClosure`,
  `AxialAlgebra.miyamotoClosure_eq_iUnion_miyamotoIterates`, `AxialAlgebra.miyamotoWordSpan`,
  `AxialAlgebra.miyamotoWordSpan_mono`, `AxialAlgebra.miyamotoWordSpan_eq_of_succ_eq`,
  `AxialAlgebra.span_miyamotoClosure_eq_miyamotoWordSpan_of_succ_eq`
- `AxialAlgebra.HasSymmetricAxisProj`, `AxialAlgebra.IsBaricAxialAlgebra`,
  `AxialAlgebra.IsBaricAxialAlgebra.to_isBaric`,
  `AxialAlgebra.ThreeEigenFourGeneratedDimConjecture`

## References

* Vsevolod A. Afanasev, *On axial algebras with $3$ eigenvalues*, arXiv:2410.02034 (2026)
  (source licensed under CC BY 4.0).
-/

public section

namespace AxialAlgebra

/-! ### 1. The three-eigenvalue graded fusion law $\mathcal{J}(\alpha, \beta)$ -/

section ThreeEigenFusionLaw

private def threeEigenStar {K : Type*} [One K] (α β μ ν : K) : Set K :=
  {ω | (μ = 1 ∧ ν = 1 ∧ ω = 1) ∨
       ((μ = 1 ∧ ν = α ∨ μ = α ∧ ν = 1) ∧ ω = α) ∨
       (μ = α ∧ ν = α ∧ (ω = 1 ∨ ω = α)) ∨
       (((μ = 1 ∨ μ = α) ∧ ν = β ∨ μ = β ∧ (ν = 1 ∨ ν = α)) ∧ ω = β) ∨
       (μ = β ∧ ν = β ∧ (ω = 1 ∨ ω = α))}

/-- The $\mathbb{Z}/2\mathbb{Z}$-graded three-eigenvalue fusion law $\mathcal{J}(\alpha, \beta)$
for pairwise distinct scalars $1, \alpha, \beta \in K$, with $S_+ = \{1, \alpha\}$,
$S_- = \{\beta\}$, $1 \star 1 = \{1\}$, $1 \star \alpha = \{\alpha\}$,
$\alpha \star \alpha = \beta \star \beta = \{1, \alpha\}$, and
$1 \star \beta = \alpha \star \beta = \{\beta\}$. -/
def threeEigenFusionLaw {K : Type*} [One K] (α β : K)
    (hα1 : α ≠ 1) (hβ1 : β ≠ 1) (hαβ : α ≠ β) : GradedFusionLaw K where
  carrier := {1, α, β}
  star := threeEigenStar α β
  star_symm _ _ := by ext; simp only [threeEigenStar, Set.mem_ofPred_eq]; grind
  star_subset_carrier _ _ _ hω := by
    simp only [threeEigenStar, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      at hω ⊢
    grind
  star_eq_empty_of_notMem_left _ _ hμ := by
    ext
    simp only [threeEigenStar, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hμ
    grind
  pos := {1, α}
  neg := {β}
  pos_union_neg := by
    ext; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; grind
  disjoint_pos_neg := Set.disjoint_iff.mpr fun _ ⟨hp, hn⟩ ↦ by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp hn; grind
  star_pos_pos _ _ hμ hν _ hω := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hμ hν ⊢
    simp only [threeEigenStar, Set.mem_ofPred_eq] at hω; grind
  star_neg_neg _ _ hμ hν _ hω := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hμ hν ⊢
    simp only [threeEigenStar, Set.mem_ofPred_eq] at hω; grind
  star_pos_neg _ _ hμ hν _ hω := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hμ hν ⊢
    simp only [threeEigenStar, Set.mem_ofPred_eq] at hω; grind

section ThreeEigenBasic

variable {K : Type*} [One K] {α β : K} (hα1 : α ≠ 1) (hβ1 : β ≠ 1) (hαβ : α ≠ β)

/-- The carrier set of $\mathcal{J}(\alpha, \beta)$ is $\{1, \alpha, \beta\}$. -/
@[simp, grind =] theorem threeEigenFusionLaw_carrier :
    (threeEigenFusionLaw α β hα1 hβ1 hαβ).carrier = {1, α, β} := by rfl

/-- The positive part of $\mathcal{J}(\alpha, \beta)$ is $\{1, \alpha\}$. -/
@[simp, grind =] theorem threeEigenFusionLaw_pos :
    (threeEigenFusionLaw α β hα1 hβ1 hαβ).pos = {1, α} := by rfl

/-- The negative part of $\mathcal{J}(\alpha, \beta)$ is $\{\beta\}$. -/
@[simp, grind =] theorem threeEigenFusionLaw_neg :
    (threeEigenFusionLaw α β hα1 hβ1 hαβ).neg = {β} := by rfl

/-- Fusion entry $1 \star 1 = \{1\}$ in $\mathcal{J}(\alpha, \beta)$. -/
@[simp, grind =] theorem threeEigenFusionLaw_star_one_one :
    (threeEigenFusionLaw α β hα1 hβ1 hαβ).star 1 1 = {1} := by
  ext; simp only [threeEigenFusionLaw, threeEigenStar, Set.mem_ofPred_eq,
    Set.mem_singleton_iff]; grind

/-- Fusion entry $1 \star \alpha = \{\alpha\}$ in $\mathcal{J}(\alpha, \beta)$. -/
@[simp, grind =] theorem threeEigenFusionLaw_star_one_alpha :
    (threeEigenFusionLaw α β hα1 hβ1 hαβ).star 1 α = {α} := by
  ext; simp only [threeEigenFusionLaw, threeEigenStar, Set.mem_ofPred_eq,
    Set.mem_singleton_iff]; grind

/-- Fusion entry $1 \star \beta = \{\beta\}$ in $\mathcal{J}(\alpha, \beta)$. -/
@[simp, grind =] theorem threeEigenFusionLaw_star_one_beta :
    (threeEigenFusionLaw α β hα1 hβ1 hαβ).star 1 β = {β} := by
  ext; simp only [threeEigenFusionLaw, threeEigenStar, Set.mem_ofPred_eq,
    Set.mem_singleton_iff]; grind

/-- Fusion entry $\alpha \star 1 = \{\alpha\}$ in $\mathcal{J}(\alpha, \beta)$. -/
@[simp, grind =] theorem threeEigenFusionLaw_star_alpha_one :
    (threeEigenFusionLaw α β hα1 hβ1 hαβ).star α 1 = {α} := by
  rw [(threeEigenFusionLaw α β hα1 hβ1 hαβ).star_symm, threeEigenFusionLaw_star_one_alpha]

/-- Fusion entry $\alpha \star \alpha = \{1, \alpha\}$ in $\mathcal{J}(\alpha, \beta)$. -/
@[simp, grind =] theorem threeEigenFusionLaw_star_alpha_alpha :
    (threeEigenFusionLaw α β hα1 hβ1 hαβ).star α α = {1, α} := by
  ext; simp only [threeEigenFusionLaw, threeEigenStar, Set.mem_ofPred_eq,
    Set.mem_insert_iff, Set.mem_singleton_iff]; grind

/-- Fusion entry $\alpha \star \beta = \{\beta\}$ in $\mathcal{J}(\alpha, \beta)$. -/
@[simp, grind =] theorem threeEigenFusionLaw_star_alpha_beta :
    (threeEigenFusionLaw α β hα1 hβ1 hαβ).star α β = {β} := by
  ext; simp only [threeEigenFusionLaw, threeEigenStar, Set.mem_ofPred_eq,
    Set.mem_singleton_iff]; grind

/-- Fusion entry $\beta \star 1 = \{\beta\}$ in $\mathcal{J}(\alpha, \beta)$. -/
@[simp, grind =] theorem threeEigenFusionLaw_star_beta_one :
    (threeEigenFusionLaw α β hα1 hβ1 hαβ).star β 1 = {β} := by
  rw [(threeEigenFusionLaw α β hα1 hβ1 hαβ).star_symm, threeEigenFusionLaw_star_one_beta]

/-- Fusion entry $\beta \star \alpha = \{\beta\}$ in $\mathcal{J}(\alpha, \beta)$. -/
@[simp, grind =] theorem threeEigenFusionLaw_star_beta_alpha :
    (threeEigenFusionLaw α β hα1 hβ1 hαβ).star β α = {β} := by
  rw [(threeEigenFusionLaw α β hα1 hβ1 hαβ).star_symm, threeEigenFusionLaw_star_alpha_beta]

/-- Fusion entry $\beta \star \beta = \{1, \alpha\}$ in $\mathcal{J}(\alpha, \beta)$. -/
@[simp, grind =] theorem threeEigenFusionLaw_star_beta_beta :
    (threeEigenFusionLaw α β hα1 hβ1 hαβ).star β β = {1, α} := by
  ext; simp only [threeEigenFusionLaw, threeEigenStar, Set.mem_ofPred_eq,
    Set.mem_insert_iff, Set.mem_singleton_iff]; grind

end ThreeEigenBasic

/-- Every primitive $\mathcal{J}(\eta)$-axis is a primitive $\mathcal{J}(0, \eta)$-axis. -/
theorem isPrimitiveAxis_threeEigen_of_jordan {K A : Type*} [Field K]
    [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A]
    {η : K} {hη0 : η ≠ 0} {hη1 : η ≠ 1} {a : A}
    (ha : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw a) :
    IsPrimitiveAxis (threeEigenFusionLaw (0 : K) η zero_ne_one hη1 hη0.symm).toFusionLaw a := by
  refine isPrimitiveAxis_iff.mpr ⟨by simp, ha.ne_zero, ha.mul_self, ha.eigenspace_one, ?_, ?_⟩
  · simpa only [threeEigenFusionLaw_carrier, jordanFusionLaw_carrier] using ha.eigenspaceSum_eq_top
  · intro μ hμ ν hν x hx y hy
    have hμ' : μ ∈ (jordanFusionLaw η hη0 hη1).carrier := by
      simpa only [threeEigenFusionLaw_carrier, jordanFusionLaw_carrier] using hμ
    have hν' : ν ∈ (jordanFusionLaw η hη0 hη1).carrier := by
      simpa only [threeEigenFusionLaw_carrier, jordanFusionLaw_carrier] using hν
    have hsub : (jordanFusionLaw η hη0 hη1).star μ ν ⊆
        (threeEigenFusionLaw (0 : K) η zero_ne_one hη1 hη0.symm).star μ ν := by
      simp only [threeEigenFusionLaw_carrier, Set.mem_insert_iff, Set.mem_singleton_iff] at hμ hν
      rcases hμ with rfl | rfl | rfl <;> rcases hν with rfl | rfl | rfl <;> simp
    exact eigenspaceSum_mono K hsub (ha.mul_mem_eigenspaceSum hμ' hν' hx hy)

end ThreeEigenFusionLaw

/-! ### 2. Three-part eigenspace decomposition and Miyamoto identities -/

section ThreeEigenDecomp

variable {K A : Type*} [Field K] [NonUnitalNonAssocCommRing A]
  [Module K A] [SMulCommClass K A A]

private lemma threeEigen_carrier_diff_one {α β : K} (hα1 : α ≠ 1) (hβ1 : β ≠ 1) (hαβ : α ≠ β) :
    (threeEigenFusionLaw α β hα1 hβ1 hαβ).carrier \ {1} = {α, β} := by
  ext; simp only [threeEigenFusionLaw_carrier, Set.mem_sdiff, Set.mem_insert_iff,
    Set.mem_singleton_iff]; grind

/-- Uniqueness of the three-part decomposition $x = r a + x_\alpha + x_\beta$ relative to a
primitive $\mathcal{J}(\alpha, \beta)$-axis `a`. -/
theorem threeEigen_decomp_unique {α β : K} {hα1 : α ≠ 1} {hβ1 : β ≠ 1} {hαβ : α ≠ β} {a : A}
    (ha : IsPrimitiveAxis (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw a)
    {r₁ r₂ : K} {xα yα xβ yβ : A}
    (hxα : xα ∈ eigenspace K a α) (hyα : yα ∈ eigenspace K a α)
    (hxβ : xβ ∈ eigenspace K a β) (hyβ : yβ ∈ eigenspace K a β)
    (heq : r₁ • a + xα + xβ = r₂ • a + yα + yβ) :
    r₁ = r₂ ∧ xα = yα ∧ xβ = yβ := by
  have hrest : (yα - xα) + (yβ - xβ) ∈
      eigenspaceSum K a ((threeEigenFusionLaw α β hα1 hβ1 hαβ).carrier \ {1}) := by
    rw [threeEigen_carrier_diff_one hα1 hβ1 hαβ, eigenspaceSum_insert, eigenspaceSum_singleton]
    exact Submodule.add_mem_sup (Submodule.sub_mem _ hyα hxα) (Submodule.sub_mem _ hyβ hxβ)
  have heq' : (r₁ - r₂) • a = (yα - xα) + (yβ - xβ) := by
    rw [sub_smul]; linear_combination (norm := abel) heq
  have h0a : (r₁ - r₂) • a = 0 := (isCompl_span_axis_eigenspaceSum ha).disjoint.le_bot
    ⟨Submodule.mem_span_singleton.mpr ⟨r₁ - r₂, rfl⟩, heq' ▸ hrest⟩
  have hr : r₁ = r₂ := sub_eq_zero.mp ((smul_eq_zero.mp h0a).resolve_right ha.ne_zero)
  have hrest0 : yα - xα = -(yβ - xβ) :=
    eq_neg_of_add_eq_zero_left (by linear_combination (norm := abel) -heq' + h0a)
  have hxα_eq : xα = yα := (sub_eq_zero.mp <|
    (disjoint_eigenspace (K := K) (a := a) hαβ).le_bot
    ⟨Submodule.sub_mem _ hyα hxα, hrest0 ▸ Submodule.neg_mem _ (Submodule.sub_mem _ hyβ hxβ)⟩).symm
  refine ⟨hr, hxα_eq, ?_⟩; subst hr; subst hxα_eq; linear_combination (norm := abel) heq

/-- Three-part eigenspace decomposition $x = \varphi_a(x) a + P_\alpha(x) + P_\beta(x)$ relative
to a primitive $\mathcal{J}(\alpha, \beta)$-axis `a`. -/
theorem eq_axisProj_add_eigenProj_threeEigen {α β : K} {hα1 : α ≠ 1} {hβ1 : β ≠ 1} {hαβ : α ≠ β}
    {a : A} (ha : IsPrimitiveAxis (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw a) (x : A) :
    x = axisProj ha x • a + eigenProj ha.isAxis α x + eigenProj ha.isAxis β x := by
  have hmem := sub_axisProj_smul_mem ha x
  rw [threeEigen_carrier_diff_one hα1 hβ1 hαβ, eigenspaceSum_insert, eigenspaceSum_singleton]
    at hmem
  obtain ⟨uα, huα, uβ, huβ, hsum⟩ := Submodule.mem_sup.mp hmem
  have hx : x = axisProj ha x • a + uα + uβ := by linear_combination (norm := abel) -hsum
  have h1α : eigenProj ha.isAxis α a = 0 :=
    eigenProj_eq_zero_of_mem_other ha.isAxis ha.one_mem hα1 ha.self_mem_eigenspace_one
  have h1β : eigenProj ha.isAxis β a = 0 :=
    eigenProj_eq_zero_of_mem_other ha.isAxis ha.one_mem hβ1 ha.self_mem_eigenspace_one
  have hα_eq : eigenProj ha.isAxis α x = uα := by
    nth_rw 1 [hx]
    rw [map_add, map_add, map_smul, h1α, smul_zero, zero_add,
      eigenProj_eq_self_of_mem ha.isAxis (by simp) huα,
      eigenProj_eq_zero_of_mem_other ha.isAxis (by simp) hαβ huβ, add_zero]
  have hβ_eq : eigenProj ha.isAxis β x = uβ := by
    nth_rw 1 [hx]
    rw [map_add, map_add, map_smul, h1β, smul_zero, zero_add,
      eigenProj_eq_zero_of_mem_other ha.isAxis (by simp) hαβ.symm huα, zero_add,
      eigenProj_eq_self_of_mem ha.isAxis (by simp) huβ]
  rw [hα_eq, hβ_eq]; exact hx

/-- Left multiplication decomposition $a x = \varphi_a(x) a + \alpha P_\alpha(x) + \beta P_\beta(x)$
for a primitive $\mathcal{J}(\alpha, \beta)$-axis `a`. -/
theorem mul_eq_axisProj_add_eigenProj_threeEigen {α β : K} {hα1 : α ≠ 1} {hβ1 : β ≠ 1}
    {hαβ : α ≠ β} {a : A}
    (ha : IsPrimitiveAxis (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw a) (x : A) :
    a * x = axisProj ha x • a + α • eigenProj ha.isAxis α x + β • eigenProj ha.isAxis β x := by
  nth_rw 1 [eq_axisProj_add_eigenProj_threeEigen ha x]
  rw [mul_add, mul_add, mul_smul_comm, ha.mul_self, mul_eigenProj, mul_eigenProj]

/-- Miyamoto action decomposition $\tau_a(x) = \varphi_a(x) a + P_\alpha(x) - P_\beta(x)$ for a
primitive $\mathcal{J}(\alpha, \beta)$-axis `a`. -/
theorem miyamoto_eq_axisProj_add_sub_eigenProj_threeEigen {α β : K} {hα1 : α ≠ 1} {hβ1 : β ≠ 1}
    {hαβ : α ≠ β} {a : A}
    (ha : IsPrimitiveAxis (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw a) (x : A) :
    miyamoto ha x = axisProj ha x • a + eigenProj ha.isAxis α x - eigenProj ha.isAxis β x := by
  have hpos1 : a ∈ posSubspace (threeEigenFusionLaw α β hα1 hβ1 hαβ) a :=
    posSubspace_def (threeEigenFusionLaw α β hα1 hβ1 hαβ) a ▸
      mem_eigenspaceSum_of_mem K (by simp) ha.self_mem_eigenspace_one
  have hposα : eigenProj ha.isAxis α x ∈ posSubspace (threeEigenFusionLaw α β hα1 hβ1 hαβ) a :=
    posSubspace_def (threeEigenFusionLaw α β hα1 hβ1 hαβ) a ▸
      mem_eigenspaceSum_of_mem K (by simp) (eigenProj_mem_eigenspace ha.isAxis α x)
  have hnegβ : eigenProj ha.isAxis β x ∈ negSubspace (threeEigenFusionLaw α β hα1 hβ1 hαβ) a :=
    negSubspace_def (threeEigenFusionLaw α β hα1 hβ1 hαβ) a ▸
      mem_eigenspaceSum_of_mem K (by simp) (eigenProj_mem_eigenspace ha.isAxis β x)
  nth_rw 1 [eq_axisProj_add_eigenProj_threeEigen ha x]
  rw [map_add, map_add, map_smul, miyamoto_apply_of_mem_posSubspace ha hpos1,
    miyamoto_apply_of_mem_posSubspace ha hposα, miyamoto_apply_of_mem_negSubspace ha hnegβ,
    sub_eq_add_neg]

private lemma threeEigen_lincomb_eq {α β : K} {hα1 : α ≠ 1} {hβ1 : β ≠ 1} {hαβ : α ≠ β}
    {a : A} (ha : IsPrimitiveAxis (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw a) (x : A)
    {c₀ c₁ c₂ c₃ d₀ d₁ d₂ : K}
    (h₀ : c₀ + c₁ + c₂ + c₃ = d₀) (h₁ : c₁ + c₂ * α + c₃ = d₁) (h₂ : c₁ + c₂ * β - c₃ = d₂) :
    (c₀ * axisProj ha x) • a + c₁ • x + c₂ • (a * x) + c₃ • miyamoto ha x =
      (d₀ * axisProj ha x) • a + d₁ • eigenProj ha.isAxis α x +
        d₂ • eigenProj ha.isAxis β x := by
  subst h₀ h₁ h₂
  have hx := eq_axisProj_add_eigenProj_threeEigen ha x
  have hax := mul_eq_axisProj_add_eigenProj_threeEigen ha x
  have hm := miyamoto_eq_axisProj_add_sub_eigenProj_threeEigen ha x
  set r := axisProj ha x
  set xα := eigenProj ha.isAxis α x
  set xβ := eigenProj ha.isAxis β x
  rw [hax, hm]
  nth_rw 1 [hx]
  simp only [smul_add, smul_sub, smul_smul, add_smul, sub_smul, add_mul]
  abel

/-- Scaled projection identity
$(\alpha - \beta) P_\alpha(x) = (\beta - 1)\varphi_a(x) a - \beta x + a x$. -/
theorem sub_smul_eigenProj_alpha_threeEigen {α β : K} {hα1 : α ≠ 1} {hβ1 : β ≠ 1} {hαβ : α ≠ β}
    {a : A} (ha : IsPrimitiveAxis (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw a) (x : A) :
    (α - β) • eigenProj ha.isAxis α x =
      ((β - 1) * axisProj ha x) • a - β • x + a * x := by
  have h := threeEigen_lincomb_eq ha x (c₀ := β - 1) (c₁ := -β) (c₂ := 1) (c₃ := 0)
    (d₀ := 0) (d₁ := α - β) (d₂ := 0) (by ring) (by ring) (by ring)
  simp only [zero_mul, zero_smul, zero_add, add_zero, one_smul, neg_smul] at h
  rw [← h]
  abel

/-- Scaled projection identity
$(\alpha - \beta) P_\beta(x) = -(\alpha - 1)\varphi_a(x) a + \alpha x - a x$. -/
theorem sub_smul_eigenProj_beta_threeEigen {α β : K} {hα1 : α ≠ 1} {hβ1 : β ≠ 1} {hαβ : α ≠ β}
    {a : A} (ha : IsPrimitiveAxis (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw a) (x : A) :
    (α - β) • eigenProj ha.isAxis β x =
      -((α - 1) * axisProj ha x) • a + α • x - a * x := by
  have h := threeEigen_lincomb_eq ha x (c₀ := -(α - 1)) (c₁ := α) (c₂ := -1) (c₃ := 0)
    (d₀ := 0) (d₁ := 0) (d₂ := α - β) (by ring) (by ring) (by ring)
  simp only [zero_mul, zero_smul, zero_add, add_zero, neg_mul, neg_smul, one_smul] at h
  rw [← h, neg_smul, ← sub_eq_add_neg]

/-- Explicit formula for the $\alpha$-eigenspace projection $P_\alpha(x)$ of a primitive
$\mathcal{J}(\alpha, \beta)$-axis `a`. -/
theorem eigenProj_alpha_threeEigen_eq {α β : K} {hα1 : α ≠ 1} {hβ1 : β ≠ 1} {hαβ : α ≠ β}
    {a : A} (ha : IsPrimitiveAxis (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw a) (x : A) :
    eigenProj ha.isAxis α x =
      (α - β)⁻¹ • (((β - 1) * axisProj ha x) • a - β • x + a * x) := by
  rw [← sub_smul_eigenProj_alpha_threeEigen ha x, inv_smul_smul₀ (sub_ne_zero.mpr hαβ)]

/-- Explicit formula for the $\beta$-eigenspace projection $P_\beta(x)$ of a primitive
$\mathcal{J}(\alpha, \beta)$-axis `a`. -/
theorem eigenProj_beta_threeEigen_eq {α β : K} {hα1 : α ≠ 1} {hβ1 : β ≠ 1} {hαβ : α ≠ β}
    {a : A} (ha : IsPrimitiveAxis (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw a) (x : A) :
    eigenProj ha.isAxis β x =
      (α - β)⁻¹ • (-((α - 1) * axisProj ha x) • a + α • x - a * x) := by
  rw [← sub_smul_eigenProj_beta_threeEigen ha x, inv_smul_smul₀ (sub_ne_zero.mpr hαβ)]

/-- Quadratic relation $a(a x) = (\alpha - 1)(\beta - 1)\varphi_a(x) a - \alpha\beta x +
(\alpha + \beta)(a x)$ for left multiplication by a primitive $\mathcal{J}(\alpha, \beta)$-axis. -/
theorem mul_mul_threeEigen {α β : K} {hα1 : α ≠ 1} {hβ1 : β ≠ 1} {hαβ : α ≠ β} {a : A}
    (ha : IsPrimitiveAxis (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw a) (x : A) :
    a * (a * x) =
      ((α - 1) * (β - 1) * axisProj ha x) • a - (α * β) • x + (α + β) • (a * x) := by
  have h := threeEigen_lincomb_eq ha x (c₀ := (α - 1) * (β - 1)) (c₁ := -(α * β))
    (c₂ := α + β) (c₃ := 0) (d₀ := 1) (d₁ := α * α) (d₂ := β * β)
    (by ring) (by ring) (by ring)
  have hlhs : a * (a * x) = axisProj ha x • a + (α * α) • eigenProj ha.isAxis α x +
      (β * β) • eigenProj ha.isAxis β x := by
    conv_lhs => rw [mul_eq_axisProj_add_eigenProj_threeEigen ha x]
    rw [mul_add, mul_add, mul_smul_comm, mul_smul_comm, mul_smul_comm, ha.mul_self,
      mul_eigenProj, mul_eigenProj, smul_smul, smul_smul]
  simp only [one_mul, zero_smul, add_zero, neg_smul] at h
  rw [hlhs, ← h]
  abel

/-- Explicit formula for the Miyamoto involution $\tau_a(x)$ in terms of $a$, $x$, and $a x$ for a
primitive $\mathcal{J}(\alpha, \beta)$-axis `a`. -/
theorem miyamoto_threeEigen_eq {α β : K} {hα1 : α ≠ 1} {hβ1 : β ≠ 1} {hαβ : α ≠ β} {a : A}
    (ha : IsPrimitiveAxis (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw a) (x : A) :
    miyamoto ha x =
      (α - β)⁻¹ •
        ((2 * (α - 1) * axisProj ha x) • a - (α + β) • x + (2 : K) • (a * x)) := by
  have h := threeEigen_lincomb_eq ha x (c₀ := 2 * (α - 1)) (c₁ := -(α + β)) (c₂ := 2) (c₃ := 0)
    (d₀ := α - β) (d₁ := α - β) (d₂ := -(α - β)) (by ring) (by ring) (by ring)
  have hscaled : (α - β) • miyamoto ha x =
      (2 * (α - 1) * axisProj ha x) • a - (α + β) • x + (2 : K) • (a * x) := by
    rw [miyamoto_eq_axisProj_add_sub_eigenProj_threeEigen ha x, smul_sub, smul_add, smul_smul]
    simp only [zero_smul, add_zero, neg_smul, sub_eq_add_neg] at h ⊢
    rw [← h]
  rw [← hscaled, inv_smul_smul₀ (sub_ne_zero.mpr hαβ)]

/-- Expression for $a x$ in terms of $\tau_a(x)$, $a$, and $x$ when $\mathrm{char}\, K \ne 2$. -/
theorem mul_eq_miyamoto_threeEigen [NeZero (2 : K)] {α β : K}
    {hα1 : α ≠ 1} {hβ1 : β ≠ 1} {hαβ : α ≠ β} {a : A}
    (ha : IsPrimitiveAxis (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw a) (x : A) :
    a * x = (2⁻¹ * (α - β)) • miyamoto ha x - ((α - 1) * axisProj ha x) • a +
      (2⁻¹ * (α + β)) • x := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  have h := threeEigen_lincomb_eq ha x (c₀ := -(α - 1)) (c₁ := 2⁻¹ * (α + β)) (c₂ := 0)
    (c₃ := 2⁻¹ * (α - β)) (d₀ := 1) (d₁ := α) (d₂ := β)
    (by field_simp; ring) (by field_simp; ring) (by field_simp; ring)
  simp only [one_mul, zero_smul, add_zero, neg_mul, neg_smul] at h
  rw [mul_eq_axisProj_add_eigenProj_threeEigen ha x, ← h]
  abel

/-- Expression for the $\alpha$-eigenspace projection $P_\alpha(x)$ via the Miyamoto involution
$\tau_a(x)$ when $\mathrm{char}\, K \ne 2$. -/
theorem eigenProj_alpha_eq_miyamoto [NeZero (2 : K)] {α β : K}
    {hα1 : α ≠ 1} {hβ1 : β ≠ 1} {hαβ : α ≠ β} {a : A}
    (ha : IsPrimitiveAxis (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw a) (x : A) :
    eigenProj ha.isAxis α x = (2⁻¹ : K) • (x + miyamoto ha x) - axisProj ha x • a := by
  have hsum : x + miyamoto ha x =
      (2 : K) • (axisProj ha x • a + eigenProj ha.isAxis α x) := by
    rw [miyamoto_eq_axisProj_add_sub_eigenProj_threeEigen ha x]
    nth_rw 1 [eq_axisProj_add_eigenProj_threeEigen ha x]
    rw [two_smul]
    abel
  rw [hsum, inv_smul_smul₀ (NeZero.ne (2 : K)), add_sub_cancel_left]

/-- Expression for the $\beta$-eigenspace projection $P_\beta(x)$ via the Miyamoto involution
$\tau_a(x)$ when $\mathrm{char}\, K \ne 2$. -/
theorem eigenProj_beta_eq_miyamoto [NeZero (2 : K)] {α β : K}
    {hα1 : α ≠ 1} {hβ1 : β ≠ 1} {hαβ : α ≠ β} {a : A}
    (ha : IsPrimitiveAxis (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw a) (x : A) :
    eigenProj ha.isAxis β x = (2⁻¹ : K) • (x - miyamoto ha x) := by
  have hdiff : x - miyamoto ha x = (2 : K) • eigenProj ha.isAxis β x := by
    rw [miyamoto_eq_axisProj_add_sub_eigenProj_threeEigen ha x]
    nth_rw 1 [eq_axisProj_add_eigenProj_threeEigen ha x]
    rw [two_smul]
    abel
  rw [hdiff, inv_smul_smul₀ (NeZero.ne (2 : K))]

/-- Conjugation formula $\tau_{\tau_a(b)}(x) = \tau_a(\tau_b(\tau_a(x)))$ for Miyamoto involutions
of any $\mathbb{Z}/2\mathbb{Z}$-graded fusion law `G`. -/
theorem miyamoto_conj_miyamoto {G : GradedFusionLaw K} {a b : A}
    (ha : IsPrimitiveAxis G.toFusionLaw a) (hb : IsPrimitiveAxis G.toFusionLaw b) (x : A) :
    miyamoto (ha.miyamoto hb) x = miyamoto ha (miyamoto hb (miyamoto ha x)) := by
  have h := miyamoto_conj_equiv hb (ha.miyamoto hb) (miyamoto ha) (miyamoto_mul ha) rfl
    (miyamoto ha x)
  rwa [miyamoto_involutive ha x] at h

/-- Equivariance of the axis projection functional under any `K`-algebra automorphism `e`:
$\varphi_{e(a)}(e(y)) = \varphi_a(y)$. -/
theorem axisProj_map_equiv {F : FusionLaw K} {a : A} (ha : IsPrimitiveAxis F a)
    (e : A ≃ₗ[K] A) (hmul : ∀ x y, e (x * y) = e x * e y) (y : A) :
    axisProj (ha.map_equiv e hmul) (e y) = axisProj ha y := by
  have hmap : ∀ {S : Set K} {z : A},
      z ∈ eigenspaceSum K a S → e z ∈ eigenspaceSum K (e a) S :=
    fun {S z} hz ↦ eigenspaceSum_induction K
      (motive := fun w ↦ e w ∈ eigenspaceSum K (e a) S) hz
      (fun μ hμ w hw ↦ mem_eigenspaceSum_of_mem K hμ <| (mem_eigenspace_iff K).mpr
        (by rw [← hmul, (mem_eigenspace_iff K).mp hw, map_smul]))
      (by simp) (fun _ _ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
  apply axisProj_eq_of_sub_smul_mem (ha.map_equiv e hmul)
  have hsub : e y - axisProj ha y • e a = e (y - axisProj ha y • a) := by
    rw [map_sub, map_smul]
  rw [hsub]
  exact hmap (sub_axisProj_smul_mem ha y)

/-- Equivariance of the axis projection functional under a Miyamoto involution:
$\varphi_{\tau_a(b)}(\tau_a(y)) = \varphi_b(y)$. -/
theorem axisProj_miyamoto_apply {G : GradedFusionLaw K} {a b : A}
    (ha : IsPrimitiveAxis G.toFusionLaw a) (hb : IsPrimitiveAxis G.toFusionLaw b) (y : A) :
    axisProj (ha.miyamoto hb) (miyamoto ha y) = axisProj hb y :=
  axisProj_map_equiv hb (miyamoto ha) (miyamoto_mul ha) y

end ThreeEigenDecomp

/-! ### 3. Miyamoto closure and word-span stabilization -/

section MiyamotoClosureSection

variable {K A : Type*} [Field K] [NonUnitalNonAssocCommRing A]
  [Module K A] [SMulCommClass K A A]

private inductive MiyamotoClosurePred (G : GradedFusionLaw K) (X : Set A) : A → Prop
  | base {x : A} : x ∈ X → MiyamotoClosurePred G X x
  | step {a b : A} (ha : IsPrimitiveAxis G.toFusionLaw a) :
      MiyamotoClosurePred G X a → MiyamotoClosurePred G X b →
        MiyamotoClosurePred G X (miyamoto ha b)

/-- The Miyamoto closure $\overline{X}$ of a subset `X : Set A` under Miyamoto involutions
associated to a $\mathbb{Z}/2\mathbb{Z}$-graded fusion law `G`. -/
def MiyamotoClosure (G : GradedFusionLaw K) (X : Set A) : Set A :=
  {x | MiyamotoClosurePred G X x}

/-- Every element of `X` belongs to the Miyamoto closure `MiyamotoClosure G X`. -/
theorem MiyamotoClosure.base {G : GradedFusionLaw K} {X : Set A} {x : A} (hx : x ∈ X) :
    x ∈ MiyamotoClosure G X :=
  MiyamotoClosurePred.base hx

/-- The Miyamoto closure `MiyamotoClosure G X` is closed under applying Miyamoto involutions of
primitive axes in `MiyamotoClosure G X`. -/
theorem MiyamotoClosure.step {G : GradedFusionLaw K} {X : Set A} {a b : A}
    (ha : IsPrimitiveAxis G.toFusionLaw a) (haM : a ∈ MiyamotoClosure G X)
    (hbM : b ∈ MiyamotoClosure G X) :
    miyamoto ha b ∈ MiyamotoClosure G X :=
  MiyamotoClosurePred.step ha haM hbM

/-- Structural induction principle for membership in `AxialAlgebra.MiyamotoClosure G X`. -/
theorem MiyamotoClosure.induction {G : GradedFusionLaw K} {X : Set A} {motive : A → Prop}
    {x : A} (hx : x ∈ MiyamotoClosure G X)
    (base : ∀ ⦃y : A⦄, y ∈ X → motive y)
    (step : ∀ ⦃a b : A⦄ (ha : IsPrimitiveAxis G.toFusionLaw a),
      a ∈ MiyamotoClosure G X → b ∈ MiyamotoClosure G X →
        motive a → motive b → motive (miyamoto ha b)) : motive x :=
  MiyamotoClosurePred.rec (fun hy ↦ base hy)
    (fun ha haM hbM iha ihb ↦ step ha haM hbM iha ihb) hx

/-- Every generating set `X` is contained in its Miyamoto closure `MiyamotoClosure G X`. -/
theorem MiyamotoClosure.subset {G : GradedFusionLaw K} {X : Set A} :
    X ⊆ MiyamotoClosure G X :=
  fun _ hx ↦ MiyamotoClosure.base hx

/-- If every element of `X` is a primitive axis of `G`, then every element of the Miyamoto closure
`MiyamotoClosure G X` is a primitive axis of `G`. -/
theorem MiyamotoClosure.isPrimitiveAxis {G : GradedFusionLaw K} {X : Set A}
    (hX : ∀ a ∈ X, IsPrimitiveAxis G.toFusionLaw a) {y : A} (hy : y ∈ MiyamotoClosure G X) :
    IsPrimitiveAxis G.toFusionLaw y := by
  induction hy with
  | base hx => exact hX _ hx
  | step ha _ _ _ ihb => exact ha.miyamoto ihb

/-- The $n$-th Miyamoto iterate $X_n$, obtained by applying at most $n$ Miyamoto involutions from
generators in `X` to elements of `X`. -/
def miyamotoIterates (G : GradedFusionLaw K) (X : Set A) : ℕ → Set A
  | 0 => X
  | n + 1 => miyamotoIterates G X n ∪
      {y | ∃ a ∈ X, ∃ ha : IsPrimitiveAxis G.toFusionLaw a,
        ∃ b ∈ miyamotoIterates G X n, y = miyamoto ha b}

/-- The zeroth Miyamoto iterate equals the generating set `X`. -/
@[simp, grind =] theorem miyamotoIterates_zero (G : GradedFusionLaw K) (X : Set A) :
    miyamotoIterates G X 0 = X := by rfl

/-- Recursive characterization of the `(n + 1)`-st Miyamoto iterate. -/
theorem miyamotoIterates_succ (G : GradedFusionLaw K) (X : Set A) (n : ℕ) :
    miyamotoIterates G X (n + 1) = miyamotoIterates G X n ∪
      {y | ∃ a ∈ X, ∃ ha : IsPrimitiveAxis G.toFusionLaw a,
        ∃ b ∈ miyamotoIterates G X n, y = miyamoto ha b} := by rfl

/-- The sequence of Miyamoto iterates is monotone in the step index. -/
theorem miyamotoIterates_mono (G : GradedFusionLaw K) (X : Set A) :
    Monotone (miyamotoIterates G X) :=
  monotone_nat_of_le_succ fun n ↦ by
    rw [miyamotoIterates_succ]; exact Set.subset_union_left

/-- Every Miyamoto iterate `miyamotoIterates G X n` is contained in `MiyamotoClosure G X`. -/
theorem miyamotoIterates_subset_miyamotoClosure (G : GradedFusionLaw K) (X : Set A) (n : ℕ) :
    miyamotoIterates G X n ⊆ MiyamotoClosure G X := by
  induction n with
  | zero => exact MiyamotoClosure.subset
  | succ n ih =>
    rw [miyamotoIterates_succ]
    refine Set.union_subset ih ?_
    rintro y ⟨a, haX, ha, b, hb, rfl⟩
    exact MiyamotoClosure.step ha (MiyamotoClosure.base haX) (ih hb)

private lemma exists_miyamotoIterates_miyamoto (G : GradedFusionLaw K) (X : Set A) :
    ∀ (k : ℕ) {a : A}, a ∈ miyamotoIterates G X k →
      ∀ (ha : IsPrimitiveAxis G.toFusionLaw a) {m : ℕ} {b : A},
        b ∈ miyamotoIterates G X m → ∃ p : ℕ, miyamoto ha b ∈ miyamotoIterates G X p
  | 0, a, haX, ha, m, b, hb =>
    ⟨m + 1, Or.inr ⟨a, haX, ha, b, hb, rfl⟩⟩
  | k + 1, a, ha_mem, ha, m, b, hb => by
    rw [miyamotoIterates_succ] at ha_mem
    rcases ha_mem with ha_prev | ⟨c, hcX, hc, d, hd_mem, rfl⟩
    · exact exists_miyamotoIterates_miyamoto G X k ha_prev ha hb
    · have hd : IsPrimitiveAxis G.toFusionLaw d := by
        simpa only [miyamoto_involutive hc d] using hc.miyamoto ha
      have hb₁ : miyamoto hc b ∈ miyamotoIterates G X (m + 1) :=
        Or.inr ⟨c, hcX, hc, b, hb, rfl⟩
      obtain ⟨p, hp⟩ := exists_miyamotoIterates_miyamoto G X k hd_mem hd hb₁
      refine ⟨p + 1, Or.inr ⟨c, hcX, hc, miyamoto hd (miyamoto hc b), hp, ?_⟩⟩
      exact miyamoto_conj_miyamoto hc hd b

/-- The Miyamoto closure $\overline{X}$ equals the union $\bigcup_{n \ge 0} X_n$ of all iterates
obtained by applying Miyamoto involutions of generators in `X`. -/
theorem miyamotoClosure_eq_iUnion_miyamotoIterates (G : GradedFusionLaw K) (X : Set A) :
    MiyamotoClosure G X = ⋃ n : ℕ, miyamotoIterates G X n := by
  refine Set.Subset.antisymm ?_ (Set.iUnion_subset (miyamotoIterates_subset_miyamotoClosure G X))
  intro y hy
  induction hy with
  | base hx => exact Set.mem_iUnion.mpr ⟨0, hx⟩
  | step ha _ _ iha ihb =>
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp iha
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp ihb
    obtain ⟨p, hp⟩ := exists_miyamotoIterates_miyamoto G X k hk ha hm
    exact Set.mem_iUnion.mpr ⟨p, hp⟩

/-- The $n$-th Miyamoto word span $\mathrm{span}_K(X_n)$ associated to `G` and `X`. -/
def miyamotoWordSpan (G : GradedFusionLaw K) (X : Set A) (n : ℕ) : Submodule K A :=
  Submodule.span K (miyamotoIterates G X n)

/-- Definition of `AxialAlgebra.miyamotoWordSpan` as `Submodule.span K (miyamotoIterates G X n)`. -/
theorem miyamotoWordSpan_def (G : GradedFusionLaw K) (X : Set A) (n : ℕ) :
    miyamotoWordSpan G X n = Submodule.span K (miyamotoIterates G X n) := by rfl

/-- The sequence of Miyamoto word spans is monotone in the word-length bound. -/
theorem miyamotoWordSpan_mono (G : GradedFusionLaw K) (X : Set A) :
    Monotone (miyamotoWordSpan G X) :=
  fun _ _ h ↦ Submodule.span_mono (miyamotoIterates_mono G X h)

private lemma miyamoto_mem_wordSpan_succ {G : GradedFusionLaw K} {X : Set A} {a : A}
    (haX : a ∈ X) (ha : IsPrimitiveAxis G.toFusionLaw a) {n : ℕ} {x : A}
    (hx : x ∈ miyamotoWordSpan G X n) :
    miyamoto ha x ∈ miyamotoWordSpan G X (n + 1) := by
  refine Submodule.span_induction (p := fun w _ ↦ miyamoto ha w ∈ miyamotoWordSpan G X (n + 1))
    (fun b hb ↦ Submodule.subset_span (Or.inr ⟨a, haX, ha, b, hb, rfl⟩))
    (by simp)
    (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
    (fun r _ _ h ↦ by rw [map_smul]; exact Submodule.smul_mem _ r h) hx

/-- Word-span stabilization: if `miyamotoWordSpan G X n = miyamotoWordSpan G X (n + 1)`, then
`miyamotoWordSpan G X m = miyamotoWordSpan G X n` for every `m ≥ n`. -/
theorem miyamotoWordSpan_eq_of_succ_eq {G : GradedFusionLaw K} {X : Set A} {n : ℕ}
    (hstab : miyamotoWordSpan G X n = miyamotoWordSpan G X (n + 1)) :
    ∀ m ≥ n, miyamotoWordSpan G X m = miyamotoWordSpan G X n := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    refine le_antisymm ?_ (miyamotoWordSpan_mono G X (Nat.le_succ_of_le hk))
    rw [miyamotoWordSpan_def, Submodule.span_le]
    intro y hy
    rw [miyamotoIterates_succ] at hy
    rcases hy with hy_prev | ⟨a, haX, ha, b, hb, rfl⟩
    · exact ih ▸ Submodule.subset_span hy_prev
    · have hb_n : b ∈ miyamotoWordSpan G X n := ih ▸ Submodule.subset_span hb
      exact hstab ▸ miyamoto_mem_wordSpan_succ haX ha hb_n

/-- If the Miyamoto word span stabilizes at step `n`, then the entire Miyamoto closure
$\overline{X}$ has the same linear span as $X_n$. -/
theorem span_miyamotoClosure_eq_miyamotoWordSpan_of_succ_eq {G : GradedFusionLaw K} {X : Set A}
    {n : ℕ} (hstab : miyamotoWordSpan G X n = miyamotoWordSpan G X (n + 1)) :
    Submodule.span K (MiyamotoClosure G X) = miyamotoWordSpan G X n := by
  rw [miyamotoClosure_eq_iUnion_miyamotoIterates, Submodule.span_iUnion]
  refine le_antisymm (iSup_le fun m ↦ ?_) (le_iSup (fun m ↦ miyamotoWordSpan G X m) n)
  rcases le_total m n with hmn | hnm
  · exact miyamotoWordSpan_mono G X hmn
  · exact (miyamotoWordSpan_eq_of_succ_eq hstab m hnm).le

end MiyamotoClosureSection

/-! ### 4. Symmetric axis projections, baric axial algebras, and four-generated conjecture -/

section BaricAndConjecture

/-- Predicate asserting that the axis projection functionals of all primitive $\mathcal{F}$-axes
in `A` are symmetric: $\varphi_a(b) = \varphi_b(a)$ for all primitive $\mathcal{F}$-axes `a, b`. -/
def HasSymmetricAxisProj {K : Type*} (F : FusionLaw K) (A : Type*)
    [Field K] [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A] : Prop :=
  ∀ ⦃a b : A⦄ (ha : IsPrimitiveAxis F a) (hb : IsPrimitiveAxis F b),
    axisProj ha b = axisProj hb a

/-- Definitional unfolding of `AxialAlgebra.HasSymmetricAxisProj`. -/
theorem hasSymmetricAxisProj_def {K : Type*} (F : FusionLaw K) (A : Type*)
    [Field K] [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A] :
    HasSymmetricAxisProj F A =
      (∀ ⦃a b : A⦄ (ha : IsPrimitiveAxis F a) (hb : IsPrimitiveAxis F b),
        axisProj ha b = axisProj hb a) := by rfl

/-- Characterization of `AxialAlgebra.HasSymmetricAxisProj`. -/
theorem hasSymmetricAxisProj_iff {K : Type*} {F : FusionLaw K} {A : Type*}
    [Field K] [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A] :
    HasSymmetricAxisProj F A ↔
      ∀ ⦃a b : A⦄ (ha : IsPrimitiveAxis F a) (hb : IsPrimitiveAxis F b),
        axisProj ha b = axisProj hb a := Iff.rfl

/-- An axial algebra `A` over `K` with fusion law `F` is a *baric axial algebra* if it admits a
`K`-algebra homomorphism $w : A \to K$ evaluating to $1$ on every primitive $\mathcal{F}$-axis. -/
def IsBaricAxialAlgebra {K : Type*} (F : FusionLaw K) (A : Type*)
    [Field K] [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A] : Prop :=
  ∃ w : A →ₙₐ[K] K, ∀ ⦃a : A⦄, IsPrimitiveAxis F a → w a = 1

/-- Definitional unfolding of `AxialAlgebra.IsBaricAxialAlgebra`. -/
theorem isBaricAxialAlgebra_def {K : Type*} (F : FusionLaw K) (A : Type*)
    [Field K] [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A] :
    IsBaricAxialAlgebra F A =
      (∃ w : A →ₙₐ[K] K, ∀ ⦃a : A⦄, IsPrimitiveAxis F a → w a = 1) := by rfl

/-- Characterization of `AxialAlgebra.IsBaricAxialAlgebra`. -/
theorem isBaricAxialAlgebra_iff {K : Type*} {F : FusionLaw K} {A : Type*}
    [Field K] [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A] :
    IsBaricAxialAlgebra F A ↔
      ∃ w : A →ₙₐ[K] K, ∀ ⦃a : A⦄, IsPrimitiveAxis F a → w a = 1 := Iff.rfl

/-- Every baric axial algebra possessing at least one primitive $\mathcal{F}$-axis is a baric
algebra in the sense of `NonAssocRing.IsBaric`. -/
theorem IsBaricAxialAlgebra.to_isBaric {K A : Type*} [Field K] [NonUnitalNonAssocCommRing A]
    [Module K A] [SMulCommClass K A A] {F : FusionLaw K}
    (h : IsBaricAxialAlgebra F A) (hex : ∃ a : A, IsPrimitiveAxis F a) :
    NonAssocRing.IsBaric K A := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨a, ha⟩ := hex
  refine (NonAssocRing.isBaric_iff K A).mpr ⟨w, fun h0 ↦ one_ne_zero (α := K) ?_⟩
  rw [← hw ha, h0, NonUnitalAlgHom.zero_apply]

/-- Open conjecture on $4$-generated primitive $\mathcal{J}(\alpha, \beta)$-axial algebras: over
any field `K`, every primitive $\mathcal{J}(\alpha, \beta)$-axial algebra generated by four axes
is finite-dimensional of dimension at most $81$. -/
def ThreeEigenFourGeneratedDimConjecture.{u, v} : Prop :=
  ∀ (K : Type u) (A : Type v) [Field K] [NonUnitalNonAssocCommRing A]
    [Module K A] [SMulCommClass K A A] (α β : K) (hα1 : α ≠ 1) (hβ1 : β ≠ 1) (hαβ : α ≠ β)
    (a b c d : A),
    IsPrimitiveAxialAlgebra K (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw {a, b, c, d} →
      FiniteDimensional K A ∧ Module.finrank K A ≤ 81

/-- Definitional unfolding of `AxialAlgebra.ThreeEigenFourGeneratedDimConjecture`. -/
theorem threeEigenFourGeneratedDimConjecture_def.{u, v} :
    ThreeEigenFourGeneratedDimConjecture.{u, v} =
      (∀ (K : Type u) (A : Type v) [Field K] [NonUnitalNonAssocCommRing A]
        [Module K A] [SMulCommClass K A A] (α β : K) (hα1 : α ≠ 1) (hβ1 : β ≠ 1) (hαβ : α ≠ β)
        (a b c d : A),
        IsPrimitiveAxialAlgebra K (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw {a, b, c, d} →
          FiniteDimensional K A ∧ Module.finrank K A ≤ 81) := by rfl

end BaricAndConjecture

end AxialAlgebra
