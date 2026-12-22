module

public import PaperLib.Algebra.NonAssociative.Axial.Matsuo
public import PaperLib.Algebra.TwoDimAlgebra.Basic

import Mathlib.Tactic.Positivity

/-!
# Monster-Type Fusion Laws, Majorana Algebras, and Sakuma Witnesses

The Monster-type $\mathbb{Z}/2\mathbb{Z}$-graded fusion law $\mathcal{M}(\alpha, \beta)$, the
embedding of primitive $\mathcal{J}(\alpha)$-axes into primitive $\mathcal{M}(\alpha, \beta)$-axes
with trivial $\beta$-eigenspace and identity Monster Miyamoto involution, the Majorana fusion law
$\mathcal{M}(1/4, 1/32)$ and Majorana algebras over `ℝ` (in the sense of Ivanov and
Hall--Rehren--Shpectorov), simplicity of the three-dimensional Matsuo / Norton--Sakuma algebra
$M_\eta$ (`AxialAlgebra.Matsuo3C`), and the Sakuma $2A$ Majorana structure on $M_{1/4}(\mathbb{R})$
including positive definiteness and Norton's inequality.

## Main declarations

- `AxialAlgebra.monsterFusionLaw`, `AxialAlgebra.monsterFusionLaw_star_zero_subset_singleton`,
  `AxialAlgebra.IsPrimitiveAxis.eigenspace_beta_of_jordanFusionLaw`,
  `AxialAlgebra.IsPrimitiveAxis.toMonsterFusionLaw`,
  `AxialAlgebra.miyamoto_toMonsterFusionLaw_apply`, `AxialAlgebra.miyamoto_toMonsterFusionLaw`
- `AxialAlgebra.majoranaFusionLaw`, `AxialAlgebra.IsPrimitiveAxis.toMajoranaFusionLaw`,
  `AxialAlgebra.IsMajoranaAlgebra`, `AxialAlgebra.IsMajoranaAlgebra.frobeniusRadical_eq_bot`,
  `AxialAlgebra.IsMajoranaAlgebra.nondegenerate`, `AxialAlgebra.IsMajoranaAlgebra.map_equiv`,
  `AxialAlgebra.isMajoranaAlgebra_map_iff`, `AxialAlgebra.IsMajoranaAlgebra.of_nonUnitalAlgEquiv`
- `AxialAlgebra.Matsuo3C.not_mul_assoc`, `AxialAlgebra.Matsuo3C.not_mul_assoc_one_fourth`,
  `AxialAlgebra.Matsuo3C.frobeniusForm_self_one_fourth_eq`,
  `AxialAlgebra.Matsuo3C.pos_def_frobeniusForm_one_fourth`,
  `AxialAlgebra.Matsuo3C.frobeniusForm_mul_self_sub_mul`,
  `AxialAlgebra.Matsuo3C.frobeniusForm_mul_self_sub_mul_one_fourth`,
  `AxialAlgebra.Matsuo3C.norton_ineq_one_fourth`,
  `AxialAlgebra.Matsuo3C.not_norton_ineq_three_halves`,
  `AxialAlgebra.Matsuo3C.isMajoranaAlgebra_one_fourth`,
  `AxialAlgebra.Matsuo3C.isSimple_of_ne`, `AxialAlgebra.Matsuo3C.isSimple_iff`,
  `AxialAlgebra.Matsuo3C.isSimple_one_fourth`

## References

* Andrey Mamontov, Sergey Shpectorov, Victor Zhelyabin, *Radicals in primitive axial algebras*,
  arXiv:2602.11984 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped NonUnitalAlgEquiv

namespace AxialAlgebra

/-! ### 1. Monster-type $\mathbb{Z}/2\mathbb{Z}$-graded fusion law $\mathcal{M}(\alpha, \beta)$ -/

section MonsterFusionLaw

private def monsterStar {K : Type*} [Zero K] [One K] (α β μ ν : K) : Set K :=
  {ω | (μ = 1 ∧ ν = 1 ∧ ω = 1) ∨ (μ = 0 ∧ ν = 0 ∧ ω = 0) ∨
       ((((μ = 1 ∨ μ = 0) ∧ ν = α) ∨ (μ = α ∧ (ν = 1 ∨ ν = 0))) ∧ ω = α) ∨
       (μ = α ∧ ν = α ∧ (ω = 1 ∨ ω = 0)) ∨
       ((((μ = 1 ∨ μ = 0 ∨ μ = α) ∧ ν = β) ∨ (μ = β ∧ (ν = 1 ∨ ν = 0 ∨ ν = α))) ∧ ω = β) ∨
       (μ = β ∧ ν = β ∧ (ω = 1 ∨ ω = 0 ∨ ω = α))}

/-- The $\mathbb{Z}/2\mathbb{Z}$-graded Monster-type fusion law $\mathcal{M}(\alpha, \beta)$ for
distinct $\alpha, \beta \in K \setminus \{0, 1\}$, with $S_+ = \{1, 0, \alpha\}$, $S_- = \{\beta\}$,
$1 \star 1 = \{1\}$, $0 \star 0 = \{0\}$, $1 \star 0 = \emptyset$,
$1 \star \alpha = 0 \star \alpha = \{\alpha\}$, $\alpha \star \alpha = \{1, 0\}$,
$1 \star \beta = 0 \star \beta = \alpha \star \beta = \{\beta\}$, and
$\beta \star \beta = \{1, 0, \alpha\}$. -/
def monsterFusionLaw {K : Type*} [Zero K] [One K] (α β : K)
    (hα0 : α ≠ 0) (hα1 : α ≠ 1) (hβ0 : β ≠ 0) (hβ1 : β ≠ 1) (hαβ : α ≠ β) :
    GradedFusionLaw K where
  carrier := {1, 0, α, β}
  star := monsterStar α β
  star_symm _ _ := by ext; simp only [monsterStar, Set.mem_ofPred_eq]; grind
  star_subset_carrier _ _ _ hω := by
    simp only [monsterStar, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hω ⊢
    grind
  star_eq_empty_of_notMem_left _ _ hμ := by
    ext; simp only [monsterStar, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hμ; grind
  pos := {1, 0, α}
  neg := {β}
  pos_union_neg := by
    ext; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; grind
  disjoint_pos_neg := Set.disjoint_iff.mpr fun _ ⟨hp, hn⟩ ↦ by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp hn; grind
  star_pos_pos _ _ hμ hν _ hω := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hμ hν ⊢
    simp only [monsterStar, Set.mem_ofPred_eq] at hω; grind
  star_neg_neg _ _ hμ hν _ hω := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hμ hν ⊢
    simp only [monsterStar, Set.mem_ofPred_eq] at hω; grind
  star_pos_neg _ _ hμ hν _ hω := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hμ hν ⊢
    simp only [monsterStar, Set.mem_ofPred_eq] at hω; grind

section MonsterBasic
variable {K : Type*} [Zero K] [One K] {α β : K}
  (hα0 : α ≠ 0) (hα1 : α ≠ 1) (hβ0 : β ≠ 0) (hβ1 : β ≠ 1) (hαβ : α ≠ β)

/-- The carrier set of $\mathcal{M}(\alpha, \beta)$ is $\{1, 0, \alpha, \beta\}$. -/
@[simp, grind =] theorem monsterFusionLaw_carrier :
    (monsterFusionLaw α β hα0 hα1 hβ0 hβ1 hαβ).carrier = {1, 0, α, β} := by rfl

/-- The positive part of $\mathcal{M}(\alpha, \beta)$ is $\{1, 0, \alpha\}$. -/
@[simp, grind =] theorem monsterFusionLaw_pos :
    (monsterFusionLaw α β hα0 hα1 hβ0 hβ1 hαβ).pos = {1, 0, α} := by rfl

/-- The negative part of $\mathcal{M}(\alpha, \beta)$ is $\{\beta\}$. -/
@[simp, grind =] theorem monsterFusionLaw_neg :
    (monsterFusionLaw α β hα0 hα1 hβ0 hβ1 hαβ).neg = {β} := by rfl

/-- Fusion entry $\alpha \star \alpha = \{1, 0\}$ in $\mathcal{M}(\alpha, \beta)$. -/
@[simp, grind =] theorem monsterFusionLaw_star_alpha_alpha :
    (monsterFusionLaw α β hα0 hα1 hβ0 hβ1 hαβ).star α α = {1, 0} := by
  ext; simp only [monsterFusionLaw, monsterStar, Set.mem_ofPred_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff]; grind

/-- Fusion entry $\alpha \star \beta = \{\beta\}$ in $\mathcal{M}(\alpha, \beta)$. -/
@[simp, grind =] theorem monsterFusionLaw_star_alpha_beta :
    (monsterFusionLaw α β hα0 hα1 hβ0 hβ1 hαβ).star α β = {β} := by
  ext; simp only [monsterFusionLaw, monsterStar, Set.mem_ofPred_eq, Set.mem_singleton_iff]; grind

/-- Fusion entry $\beta \star \alpha = \{\beta\}$ in $\mathcal{M}(\alpha, \beta)$. -/
@[simp, grind =] theorem monsterFusionLaw_star_beta_alpha :
    (monsterFusionLaw α β hα0 hα1 hβ0 hβ1 hαβ).star β α = {β} := by
  rw [(monsterFusionLaw α β hα0 hα1 hβ0 hβ1 hαβ).star_symm, monsterFusionLaw_star_alpha_beta]

/-- Fusion entry $\beta \star \beta = \{1, 0, \alpha\}$ in $\mathcal{M}(\alpha, \beta)$. -/
@[simp, grind =] theorem monsterFusionLaw_star_beta_beta :
    (monsterFusionLaw α β hα0 hα1 hβ0 hβ1 hαβ).star β β = {1, 0, α} := by
  ext; simp only [monsterFusionLaw, monsterStar, Set.mem_ofPred_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff]; grind

end MonsterBasic

section MonsterNontrivial
variable {K : Type*} [MulZeroOneClass K] [Nontrivial K] {α β : K}
  (hα0 : α ≠ 0) (hα1 : α ≠ 1) (hβ0 : β ≠ 0) (hβ1 : β ≠ 1) (hαβ : α ≠ β)

/-- Fusion entry $1 \star 1 = \{1\}$ in $\mathcal{M}(\alpha, \beta)$. -/
@[simp, grind =] theorem monsterFusionLaw_star_one_one :
    (monsterFusionLaw α β hα0 hα1 hβ0 hβ1 hαβ).star 1 1 = {1} := by
  have : (1 : K) ≠ 0 := one_ne_zero; ext; simp [monsterFusionLaw, monsterStar]; grind

/-- Fusion entry $0 \star 0 = \{0\}$ in $\mathcal{M}(\alpha, \beta)$. -/
@[simp, grind =] theorem monsterFusionLaw_star_zero_zero :
    (monsterFusionLaw α β hα0 hα1 hβ0 hβ1 hαβ).star 0 0 = {0} := by
  have : (1 : K) ≠ 0 := one_ne_zero; ext; simp [monsterFusionLaw, monsterStar]; grind

/-- Fusion entry $1 \star 0 = \emptyset$ in $\mathcal{M}(\alpha, \beta)$. -/
@[simp, grind =] theorem monsterFusionLaw_star_one_zero :
    (monsterFusionLaw α β hα0 hα1 hβ0 hβ1 hαβ).star 1 0 = ∅ := by
  have : (1 : K) ≠ 0 := one_ne_zero; ext; simp [monsterFusionLaw, monsterStar]; grind

/-- Fusion entry $0 \star 1 = \emptyset$ in $\mathcal{M}(\alpha, \beta)$. -/
@[simp, grind =] theorem monsterFusionLaw_star_zero_one :
    (monsterFusionLaw α β hα0 hα1 hβ0 hβ1 hαβ).star 0 1 = ∅ := by
  rw [(monsterFusionLaw α β hα0 hα1 hβ0 hβ1 hαβ).star_symm, monsterFusionLaw_star_one_zero]

/-- Fusion entry $1 \star \alpha = \{\alpha\}$ in $\mathcal{M}(\alpha, \beta)$. -/
@[simp, grind =] theorem monsterFusionLaw_star_one_alpha :
    (monsterFusionLaw α β hα0 hα1 hβ0 hβ1 hαβ).star 1 α = {α} := by
  have : (1 : K) ≠ 0 := one_ne_zero; ext; simp [monsterFusionLaw, monsterStar]; grind

/-- Fusion entry $\alpha \star 1 = \{\alpha\}$ in $\mathcal{M}(\alpha, \beta)$. -/
@[simp, grind =] theorem monsterFusionLaw_star_alpha_one :
    (monsterFusionLaw α β hα0 hα1 hβ0 hβ1 hαβ).star α 1 = {α} := by
  rw [(monsterFusionLaw α β hα0 hα1 hβ0 hβ1 hαβ).star_symm, monsterFusionLaw_star_one_alpha]

/-- Fusion entry $0 \star \alpha = \{\alpha\}$ in $\mathcal{M}(\alpha, \beta)$. -/
@[simp, grind =] theorem monsterFusionLaw_star_zero_alpha :
    (monsterFusionLaw α β hα0 hα1 hβ0 hβ1 hαβ).star 0 α = {α} := by
  have : (1 : K) ≠ 0 := one_ne_zero; ext; simp [monsterFusionLaw, monsterStar]; grind

/-- Fusion entry $\alpha \star 0 = \{\alpha\}$ in $\mathcal{M}(\alpha, \beta)$. -/
@[simp, grind =] theorem monsterFusionLaw_star_alpha_zero :
    (monsterFusionLaw α β hα0 hα1 hβ0 hβ1 hαβ).star α 0 = {α} := by
  rw [(monsterFusionLaw α β hα0 hα1 hβ0 hβ1 hαβ).star_symm, monsterFusionLaw_star_zero_alpha]

/-- Fusion entry $1 \star \beta = \{\beta\}$ in $\mathcal{M}(\alpha, \beta)$. -/
@[simp, grind =] theorem monsterFusionLaw_star_one_beta :
    (monsterFusionLaw α β hα0 hα1 hβ0 hβ1 hαβ).star 1 β = {β} := by
  have : (1 : K) ≠ 0 := one_ne_zero; ext; simp [monsterFusionLaw, monsterStar]; grind

/-- Fusion entry $\beta \star 1 = \{\beta\}$ in $\mathcal{M}(\alpha, \beta)$. -/
@[simp, grind =] theorem monsterFusionLaw_star_beta_one :
    (monsterFusionLaw α β hα0 hα1 hβ0 hβ1 hαβ).star β 1 = {β} := by
  rw [(monsterFusionLaw α β hα0 hα1 hβ0 hβ1 hαβ).star_symm, monsterFusionLaw_star_one_beta]

/-- Fusion entry $0 \star \beta = \{\beta\}$ in $\mathcal{M}(\alpha, \beta)$. -/
@[simp, grind =] theorem monsterFusionLaw_star_zero_beta :
    (monsterFusionLaw α β hα0 hα1 hβ0 hβ1 hαβ).star 0 β = {β} := by
  have : (1 : K) ≠ 0 := one_ne_zero; ext; simp [monsterFusionLaw, monsterStar]; grind

/-- Fusion entry $\beta \star 0 = \{\beta\}$ in $\mathcal{M}(\alpha, \beta)$. -/
@[simp, grind =] theorem monsterFusionLaw_star_beta_zero :
    (monsterFusionLaw α β hα0 hα1 hβ0 hβ1 hαβ).star β 0 = {β} := by
  rw [(monsterFusionLaw α β hα0 hα1 hβ0 hβ1 hαβ).star_symm, monsterFusionLaw_star_zero_beta]

/-- $\mathcal{M}(\alpha, \beta)$ satisfies Seress's fusion hypothesis
$0 \star \mu \subseteq \{\mu\}$ for every $\mu \in \mathcal{M}(\alpha, \beta)$. -/
theorem monsterFusionLaw_star_zero_subset_singleton {μ : K}
    (hμ : μ ∈ (monsterFusionLaw α β hα0 hα1 hβ0 hβ1 hαβ).carrier) :
    (monsterFusionLaw α β hα0 hα1 hβ0 hβ1 hαβ).star 0 μ ⊆ {μ} := by
  simp only [monsterFusionLaw_carrier, Set.mem_insert_iff, Set.mem_singleton_iff] at hμ
  rcases hμ with rfl | rfl | rfl | rfl <;> simp

end MonsterNontrivial
end MonsterFusionLaw

/-! ### 2. Jordan-to-Monster axis embedding and triviality of the $\beta$-Miyamoto involution -/

section JordanToMonster
variable {K A : Type*} [Field K] [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A]

private lemma eigenspace_eq_bot_of_notMem {F : FusionLaw K} {a : A}
    (ha : IsPrimitiveAxis F a) {μ : K} (hμ : μ ∉ F.carrier) : eigenspace K a μ = ⊥ :=
  disjoint_top.mp (eigenspaceSum_singleton K a μ ▸ ha.eigenspaceSum_eq_top ▸
    disjoint_eigenspaceSum (Set.disjoint_singleton_left.mpr hμ))

/-- For any primitive $\mathcal{J}(\alpha)$-axis `a` and any $\beta \notin \{0, 1, \alpha\}$, the
$\beta$-eigenspace $A_\beta(a)$ vanishes (`⊥`). -/
theorem IsPrimitiveAxis.eigenspace_beta_of_jordanFusionLaw {α β : K}
    {hα0 : α ≠ 0} {hα1 : α ≠ 1} {a : A}
    (ha : IsPrimitiveAxis (jordanFusionLaw α hα0 hα1).toFusionLaw a)
    (hβ0 : β ≠ 0) (hβ1 : β ≠ 1) (hαβ : α ≠ β) :
    eigenspace K a β = ⊥ :=
  eigenspace_eq_bot_of_notMem ha fun hmem ↦ by
    simp only [jordanFusionLaw_carrier, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact hβ1 rfl
    · exact hβ0 rfl
    · exact hαβ rfl

/-- Every primitive $\mathcal{J}(\alpha)$-axis `a` is a primitive $\mathcal{M}(\alpha, \beta)$-axis
for any $\beta \notin \{0, 1, \alpha\}$ (with vanishing $\beta$-eigenspace). -/
theorem IsPrimitiveAxis.toMonsterFusionLaw {α β : K} {hα0 : α ≠ 0} {hα1 : α ≠ 1} {a : A}
    (ha : IsPrimitiveAxis (jordanFusionLaw α hα0 hα1).toFusionLaw a)
    (hβ0 : β ≠ 0) (hβ1 : β ≠ 1) (hαβ : α ≠ β) :
    IsPrimitiveAxis (monsterFusionLaw α β hα0 hα1 hβ0 hβ1 hαβ).toFusionLaw a := by
  have hβ_bot := ha.eigenspace_beta_of_jordanFusionLaw hβ0 hβ1 hαβ
  refine isPrimitiveAxis_iff.mpr ⟨by simp, ha.ne_zero, ha.mul_self, ha.eigenspace_one, ?_, ?_⟩
  · refine top_unique (ha.eigenspaceSum_eq_top ▸ eigenspaceSum_mono K fun μ hμ ↦ ?_)
    simp only [jordanFusionLaw_carrier, monsterFusionLaw_carrier, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hμ ⊢
    tauto
  · intro μ hμ ν hν x hx y hy
    simp only [monsterFusionLaw_carrier, Set.mem_insert_iff, Set.mem_singleton_iff] at hμ hν
    have hzero_left : x ∈ eigenspace K a β → ∀ S, x * y ∈ eigenspaceSum K a S := fun hxβ _ ↦ by
      rw [hβ_bot, Submodule.mem_bot] at hxβ; rw [hxβ, zero_mul]; exact Submodule.zero_mem _
    have hzero_right : y ∈ eigenspace K a β → ∀ S, x * y ∈ eigenspaceSum K a S := fun hyβ _ ↦ by
      rw [hβ_bot, Submodule.mem_bot] at hyβ; rw [hyβ, mul_zero]; exact Submodule.zero_mem _
    rcases hμ with rfl | rfl | rfl | rfl
    · rcases hν with rfl | rfl | rfl | rfl
      · simpa using ha.mul_mem_eigenspaceSum (by simp) (by simp) hx hy
      · simpa using ha.mul_mem_eigenspaceSum (by simp) (by simp) hx hy
      · simpa using ha.mul_mem_eigenspaceSum (by simp) (by simp) hx hy
      · exact hzero_right hy _
    · rcases hν with rfl | rfl | rfl | rfl
      · simpa using ha.mul_mem_eigenspaceSum (by simp) (by simp) hx hy
      · simpa using ha.mul_mem_eigenspaceSum (by simp) (by simp) hx hy
      · simpa using ha.mul_mem_eigenspaceSum (by simp) (by simp) hx hy
      · exact hzero_right hy _
    · rcases hν with rfl | rfl | rfl | rfl
      · simpa using ha.mul_mem_eigenspaceSum (by simp) (by simp) hx hy
      · simpa using ha.mul_mem_eigenspaceSum (by simp) (by simp) hx hy
      · simpa using ha.mul_mem_eigenspaceSum (by simp) (by simp) hx hy
      · exact hzero_right hy _
    · exact hzero_left hx _

/-- For a primitive $\mathcal{J}(\alpha)$-axis `a`, the negative subspace $A_-(a) = A_\beta(a)$ of
$\mathcal{M}(\alpha, \beta)$ is `⊥`. -/
theorem negSubspace_monsterFusionLaw_of_jordanFusionLaw {α β : K}
    {hα0 : α ≠ 0} {hα1 : α ≠ 1} {a : A}
    (ha : IsPrimitiveAxis (jordanFusionLaw α hα0 hα1).toFusionLaw a)
    (hβ0 : β ≠ 0) (hβ1 : β ≠ 1) (hαβ : α ≠ β) :
    negSubspace (monsterFusionLaw α β hα0 hα1 hβ0 hβ1 hαβ) a = ⊥ := by
  rw [negSubspace_def, monsterFusionLaw_neg, eigenspaceSum_singleton,
    ha.eigenspace_beta_of_jordanFusionLaw hβ0 hβ1 hαβ]

/-- For a primitive $\mathcal{J}(\alpha)$-axis `a`, the positive subspace
$A_+(a) = A_1(a) \oplus A_0(a) \oplus A_\alpha(a)$ of $\mathcal{M}(\alpha, \beta)$ is `⊤`. -/
theorem posSubspace_monsterFusionLaw_of_jordanFusionLaw {α β : K}
    {hα0 : α ≠ 0} {hα1 : α ≠ 1} {a : A}
    (ha : IsPrimitiveAxis (jordanFusionLaw α hα0 hα1).toFusionLaw a)
    (hβ0 : β ≠ 0) (hβ1 : β ≠ 1) (hαβ : α ≠ β) :
    posSubspace (monsterFusionLaw α β hα0 hα1 hβ0 hβ1 hαβ) a = ⊤ := by
  rw [posSubspace_def, monsterFusionLaw_pos, ← jordanFusionLaw_carrier hα0 hα1,
    ha.eigenspaceSum_eq_top]

/-- Because $\alpha \in S_+$ and $A_\beta(a) = \bot$ in $\mathcal{M}(\alpha, \beta)$, the Monster
Miyamoto involution associated to a primitive $\mathcal{J}(\alpha)$-axis `a` fixes every element of
`A`. -/
@[grind =] theorem miyamoto_toMonsterFusionLaw_apply {α β : K} {hα0 : α ≠ 0} {hα1 : α ≠ 1} {a : A}
    (ha : IsPrimitiveAxis (jordanFusionLaw α hα0 hα1).toFusionLaw a)
    (hβ0 : β ≠ 0) (hβ1 : β ≠ 1) (hαβ : α ≠ β) (x : A) :
    miyamoto (ha.toMonsterFusionLaw hβ0 hβ1 hαβ) x = x :=
  miyamoto_apply_of_mem_posSubspace (ha.toMonsterFusionLaw hβ0 hβ1 hαβ)
    (posSubspace_monsterFusionLaw_of_jordanFusionLaw ha hβ0 hβ1 hαβ ▸ Submodule.mem_top)

/-- Bundled identity `miyamoto (ha.toMonsterFusionLaw ...) = LinearEquiv.refl K A` for the Monster
Miyamoto involution of a primitive $\mathcal{J}(\alpha)$-axis. -/
theorem miyamoto_toMonsterFusionLaw {α β : K} {hα0 : α ≠ 0} {hα1 : α ≠ 1} {a : A}
    (ha : IsPrimitiveAxis (jordanFusionLaw α hα0 hα1).toFusionLaw a)
    (hβ0 : β ≠ 0) (hβ1 : β ≠ 1) (hαβ : α ≠ β) :
    miyamoto (ha.toMonsterFusionLaw hβ0 hβ1 hαβ) = LinearEquiv.refl K A :=
  LinearEquiv.ext (miyamoto_toMonsterFusionLaw_apply ha hβ0 hβ1 hαβ)

end JordanToMonster

/-! ### 3. Majorana fusion law $\mathcal{M}(1/4, 1/32)$ and Majorana algebras -/

section MajoranaAlgebra

/-- The Majorana $\mathbb{Z}/2\mathbb{Z}$-graded fusion law $\mathcal{M}(1/4, 1/32)$ over `ℝ`,
with $S_+ = \{1, 0, 1/4\}$ and $S_- = \{1/32\}$. -/
noncomputable def majoranaFusionLaw : GradedFusionLaw ℝ :=
  monsterFusionLaw (1 / 4 : ℝ) (1 / 32 : ℝ)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Definition of `AxialAlgebra.majoranaFusionLaw` as $\mathcal{M}(1/4, 1/32)$. -/
theorem majoranaFusionLaw_def :
    majoranaFusionLaw = monsterFusionLaw (1 / 4 : ℝ) (1 / 32 : ℝ)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) := by rfl

/-- The carrier set of `majoranaFusionLaw` is $\{1, 0, 1/4, 1/32\}$. -/
@[simp, grind =] theorem majoranaFusionLaw_carrier :
    majoranaFusionLaw.carrier = {1, 0, 1 / 4, 1 / 32} := by rfl

/-- The positive part of `majoranaFusionLaw` is $\{1, 0, 1/4\}$. -/
@[simp, grind =] theorem majoranaFusionLaw_pos :
    majoranaFusionLaw.pos = {1, 0, 1 / 4} := by rfl

/-- The negative part of `majoranaFusionLaw` is $\{1/32\}$. -/
@[simp, grind =] theorem majoranaFusionLaw_neg :
    majoranaFusionLaw.neg = {1 / 32} := by rfl

section MajoranaJordanAxis
variable {A : Type*} [NonUnitalNonAssocCommRing A] [Module ℝ A] [SMulCommClass ℝ A A]

/-- Every primitive $\mathcal{J}(1/4)$-axis over `ℝ` is a primitive Majorana
($\mathcal{M}(1/4, 1/32)$) axis of $2A$-type with vanishing $1/32$-eigenspace. -/
theorem IsPrimitiveAxis.toMajoranaFusionLaw {h0 : (1 / 4 : ℝ) ≠ 0} {h1 : (1 / 4 : ℝ) ≠ 1} {a : A}
    (ha : IsPrimitiveAxis (jordanFusionLaw (1 / 4 : ℝ) h0 h1).toFusionLaw a) :
    IsPrimitiveAxis majoranaFusionLaw.toFusionLaw a :=
  ha.toMonsterFusionLaw (by norm_num) (by norm_num) (by norm_num)

/-- The Majorana ($1/32$-)Miyamoto involution of a primitive $\mathcal{J}(1/4)$-axis acts as the
identity on `A`. -/
@[grind =] theorem miyamoto_toMajoranaFusionLaw_apply
    {h0 : (1 / 4 : ℝ) ≠ 0} {h1 : (1 / 4 : ℝ) ≠ 1} {a : A}
    (ha : IsPrimitiveAxis (jordanFusionLaw (1 / 4 : ℝ) h0 h1).toFusionLaw a) (x : A) :
    miyamoto ha.toMajoranaFusionLaw x = x :=
  miyamoto_toMonsterFusionLaw_apply ha (by norm_num) (by norm_num) (by norm_num) x

end MajoranaJordanAxis

section MajoranaPredicate
variable {A : Type*} [NonUnitalNonAssocCommRing A] [Module ℝ A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]

/-- A commutative `ℝ`-algebra `A` equipped with an axis set `X : Set A` and a bilinear form `B` is
a Majorana algebra (in the sense of Ivanov and Hall--Rehren--Shpectorov) if every `a ∈ X` is a
primitive $\mathcal{M}(1/4, 1/32)$-axis, `X` generates `A` as a non-unital `ℝ`-algebra, `X` is
closed under the Miyamoto involutions of its elements, `B` is a positive-definite Frobenius form
normalized by $B(a, a) = 1$ on `X`, and `B` satisfies Norton's inequality
$B(x y, x y) \le B(x^2, y^2)$ for all `x, y : A`. -/
def IsMajoranaAlgebra (X : Set A) (B : LinearMap.BilinForm ℝ A) : Prop :=
  (∃ hX : ∀ a ∈ X, IsPrimitiveAxis majoranaFusionLaw.toFusionLaw a,
    NonUnitalAlgebra.adjoin ℝ X = ⊤ ∧
    (∀ a (ha : a ∈ X) b, b ∈ X → miyamoto (hX a ha) b ∈ X)) ∧
  IsFrobeniusForm B ∧
  (∀ x : A, x ≠ 0 → 0 < B x x) ∧
  (∀ a ∈ X, B a a = 1) ∧
  (∀ x y : A, B (x * y) (x * y) ≤ B (x * x) (y * y))

/-- Propositional unfolding of `AxialAlgebra.IsMajoranaAlgebra`. -/
theorem isMajoranaAlgebra_def (X : Set A) (B : LinearMap.BilinForm ℝ A) :
    IsMajoranaAlgebra X B =
      ((∃ hX : ∀ a ∈ X, IsPrimitiveAxis majoranaFusionLaw.toFusionLaw a,
          NonUnitalAlgebra.adjoin ℝ X = ⊤ ∧
          (∀ a (ha : a ∈ X) b, b ∈ X → miyamoto (hX a ha) b ∈ X)) ∧
        IsFrobeniusForm B ∧
        (∀ x : A, x ≠ 0 → 0 < B x x) ∧
        (∀ a ∈ X, B a a = 1) ∧
        (∀ x y : A, B (x * y) (x * y) ≤ B (x * x) (y * y))) := by rfl

/-- Characterization of `AxialAlgebra.IsMajoranaAlgebra` by its defining conditions. -/
theorem isMajoranaAlgebra_iff {X : Set A} {B : LinearMap.BilinForm ℝ A} :
    IsMajoranaAlgebra X B ↔
      (∃ hX : ∀ a ∈ X, IsPrimitiveAxis majoranaFusionLaw.toFusionLaw a,
        NonUnitalAlgebra.adjoin ℝ X = ⊤ ∧
        (∀ a (ha : a ∈ X) b, b ∈ X → miyamoto (hX a ha) b ∈ X)) ∧
      IsFrobeniusForm B ∧
      (∀ x : A, x ≠ 0 → 0 < B x x) ∧
      (∀ a ∈ X, B a a = 1) ∧
      (∀ x y : A, B (x * y) (x * y) ≤ B (x * x) (y * y)) := Iff.rfl

/-- Every element of the axis set `X` of a Majorana algebra is a primitive
$\mathcal{M}(1/4, 1/32)$-axis. -/
theorem IsMajoranaAlgebra.isPrimitiveAxis {X : Set A} {B : LinearMap.BilinForm ℝ A}
    (hM : IsMajoranaAlgebra X B) {a : A} (ha : a ∈ X) :
    IsPrimitiveAxis majoranaFusionLaw.toFusionLaw a := by
  rcases hM.1 with ⟨hX, -⟩; exact hX a ha

/-- The axis set `X` of a Majorana algebra generates `A` as a non-unital `ℝ`-algebra. -/
theorem IsMajoranaAlgebra.adjoin_eq_top {X : Set A} {B : LinearMap.BilinForm ℝ A}
    (hM : IsMajoranaAlgebra X B) : NonUnitalAlgebra.adjoin ℝ X = ⊤ := by
  rcases hM.1 with ⟨_, hadj, -⟩; exact hadj

/-- The axis set `X` of a Majorana algebra is closed under the Miyamoto involutions of its axes. -/
theorem IsMajoranaAlgebra.miyamoto_mem {X : Set A} {B : LinearMap.BilinForm ℝ A}
    (hM : IsMajoranaAlgebra X B) {a : A} (ha : a ∈ X) {b : A} (hb : b ∈ X) :
    miyamoto (hM.isPrimitiveAxis ha) b ∈ X := by
  rcases hM.1 with ⟨hX, -, hmiy⟩; exact hmiy a ha b hb

/-- The bilinear form `B` of a Majorana algebra is a Frobenius form. -/
theorem IsMajoranaAlgebra.isFrobeniusForm {X : Set A} {B : LinearMap.BilinForm ℝ A}
    (hM : IsMajoranaAlgebra X B) : IsFrobeniusForm B := hM.2.1

/-- Strict positivity $0 < B(x, x)$ for every nonzero $x \in A$ in a Majorana algebra. -/
theorem IsMajoranaAlgebra.pos_def {X : Set A} {B : LinearMap.BilinForm ℝ A}
    (hM : IsMajoranaAlgebra X B) {x : A} (hx : x ≠ 0) : 0 < B x x := hM.2.2.1 x hx

/-- Nonnegativity $0 \le B(x, x)$ for every $x \in A$ in a Majorana algebra. -/
theorem IsMajoranaAlgebra.apply_self_nonneg {X : Set A} {B : LinearMap.BilinForm ℝ A}
    (hM : IsMajoranaAlgebra X B) (x : A) : 0 ≤ B x x := by
  by_cases hx : x = 0
  · subst hx; simp
  · exact le_of_lt (hM.pos_def hx)

/-- Anisotropic characterization $B(x, x) = 0 \iff x = 0$ in a Majorana algebra. -/
theorem IsMajoranaAlgebra.apply_self_eq_zero_iff {X : Set A} {B : LinearMap.BilinForm ℝ A}
    (hM : IsMajoranaAlgebra X B) (x : A) : B x x = 0 ↔ x = 0 :=
  ⟨fun h0 ↦ by by_contra hx; exact (ne_of_gt (hM.pos_def hx)) h0, fun hx ↦ by subst hx; simp⟩

/-- Axis normalization $B(a, a) = 1$ for every $a \in X$ in a Majorana algebra. -/
theorem IsMajoranaAlgebra.apply_self_eq_one {X : Set A} {B : LinearMap.BilinForm ℝ A}
    (hM : IsMajoranaAlgebra X B) {a : A} (ha : a ∈ X) : B a a = 1 := hM.2.2.2.1 a ha

/-- Norton's inequality $B(x y, x y) \le B(x^2, y^2)$ in a Majorana algebra. -/
theorem IsMajoranaAlgebra.norton_ineq {X : Set A} {B : LinearMap.BilinForm ℝ A}
    (hM : IsMajoranaAlgebra X B) (x y : A) : B (x * y) (x * y) ≤ B (x * x) (y * y) :=
  hM.2.2.2.2 x y

/-- Positive definiteness forces the Frobenius radical $A^\perp$ of any Majorana algebra to be
trivial (`⊥`). -/
theorem IsMajoranaAlgebra.frobeniusRadical_eq_bot {X : Set A} {B : LinearMap.BilinForm ℝ A}
    (hM : IsMajoranaAlgebra X B) : frobeniusRadical B = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro u hu; by_contra hu0
  exact (ne_of_gt (hM.pos_def hu0)) (mem_frobeniusRadical_iff.mp hu u)

/-- The Frobenius form `B` of any Majorana algebra is nondegenerate. -/
theorem IsMajoranaAlgebra.nondegenerate {X : Set A} {B : LinearMap.BilinForm ℝ A}
    (hM : IsMajoranaAlgebra X B) : B.Nondegenerate :=
  ⟨fun _ hx ↦ (Submodule.mem_bot ℝ).mp
      (hM.frobeniusRadical_eq_bot ▸ mem_frobeniusRadical_iff.mpr hx),
    fun y hy ↦ (Submodule.mem_bot ℝ).mp
      (hM.frobeniusRadical_eq_bot ▸
        mem_frobeniusRadical_iff.mpr fun x ↦ hM.isFrobeniusForm.isSymm.eq y x ▸ hy x)⟩

end MajoranaPredicate

section MajoranaTransport
variable {K A A' : Type*}

private lemma map_nonUnitalAlgEquiv_axis [Field K] [NonUnitalNonAssocCommRing A]
    [NonUnitalNonAssocCommRing A'] [Module K A] [Module K A']
    [SMulCommClass K A A] [SMulCommClass K A' A']
    {F : FusionLaw K} {a : A} (ha : IsPrimitiveAxis F a) (e : A ≃ₙₐ[K] A') :
    IsPrimitiveAxis F (e a) := by
  let eL : A ≃ₗ[K] A' := NonAssocAlgebra.toLinearEquiv e
  have heig : ∀ μ : K, eigenspace K (e a) μ = (eigenspace K a μ).map (eL : A →ₗ[K] A') := fun μ ↦ by
    ext y; refine ⟨fun hy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩, ?_⟩
    · rw [SetLike.mem_coe, mem_eigenspace_iff]
      apply eL.injective
      change e (a * e.symm y) = e (μ • e.symm y)
      rw [map_mul, e.apply_symm_apply, map_smul, e.apply_symm_apply, (mem_eigenspace_iff K).mp hy]
    · rintro ⟨x, hx, rfl⟩
      rw [SetLike.mem_coe, mem_eigenspace_iff] at hx; rw [mem_eigenspace_iff]
      change e a * e x = μ • e x; rw [← map_mul, hx, map_smul]
  have hsum : ∀ T : Set K,
      eigenspaceSum K (e a) T = (eigenspaceSum K a T).map (eL : A →ₗ[K] A') :=
    fun T ↦ by simp only [eigenspaceSum_def, heig, Submodule.map_iSup]
  refine isPrimitiveAxis_iff.mpr ⟨ha.one_mem,
    fun h0 ↦ ha.ne_zero ((map_eq_zero_iff e e.injective).mp h0),
    by rw [← map_mul, ha.mul_self], ?_, ?_, fun μ hμ ν hν x hx y hy ↦ ?_⟩
  · rw [heig 1, ha.eigenspace_one, Submodule.map_span, Set.image_singleton]; rfl
  · rw [hsum, ha.eigenspaceSum_eq_top, Submodule.map_top, LinearEquiv.range]
  · rw [heig μ] at hx; rw [heig ν] at hy; rcases hx with ⟨x₀, hx₀, rfl⟩
    rcases hy with ⟨y₀, hy₀, rfl⟩; rw [hsum]
    exact ⟨x₀ * y₀, ha.mul_mem_eigenspaceSum hμ hν hx₀ hy₀, map_mul e x₀ y₀⟩

private lemma miyamoto_map_nonUnitalAlgEquiv [Field K] [NonUnitalNonAssocCommRing A]
    [NonUnitalNonAssocCommRing A'] [Module K A] [Module K A']
    [SMulCommClass K A A] [SMulCommClass K A' A']
    {G : GradedFusionLaw K} {a : A} (ha : IsPrimitiveAxis G.toFusionLaw a)
    (e : A ≃ₙₐ[K] A') (x : A) :
    miyamoto (map_nonUnitalAlgEquiv_axis ha e) (e x) = e (miyamoto ha x) := by
  have hmap : ∀ {S : Set K} {z : A}, z ∈ eigenspaceSum K a S → e z ∈ eigenspaceSum K (e a) S :=
    fun {S z} hz ↦ eigenspaceSum_induction K (motive := fun w ↦ e w ∈ eigenspaceSum K (e a) S) hz
      (fun μ hμ w hw ↦ mem_eigenspaceSum_of_mem K hμ <| (mem_eigenspace_iff K).mpr
        (by rw [← map_mul, (mem_eigenspace_iff K).mp hw, map_smul]))
      (by simp) (fun _ _ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
  obtain ⟨u, v, rfl, -⟩ := Submodule.existsUnique_add_of_isCompl
    (isCompl_posSubspace_negSubspace ha) x
  set ha' := map_nonUnitalAlgEquiv_axis ha e
  have hu' : e u.val ∈ posSubspace G (e a) := by
    rw [posSubspace_def]; exact hmap (posSubspace_def G a ▸ u.property)
  have hv' : e v.val ∈ negSubspace G (e a) := by
    rw [negSubspace_def]; exact hmap (negSubspace_def G a ▸ v.property)
  rw [map_add e, map_add (miyamoto ha'), map_add (miyamoto ha),
    miyamoto_apply_of_mem_posSubspace ha' hu',
    miyamoto_apply_of_mem_negSubspace ha' hv',
    miyamoto_apply_of_mem_posSubspace ha u.property, miyamoto_apply_of_mem_negSubspace ha
        v.property,
    map_add e, map_neg e]

variable [NonUnitalNonAssocCommRing A] [NonUnitalNonAssocCommRing A']
  [Module ℝ A] [Module ℝ A'] [IsScalarTower ℝ A A] [IsScalarTower ℝ A' A']
  [SMulCommClass ℝ A A] [SMulCommClass ℝ A' A']

/-- Transport of `IsMajoranaAlgebra` along a non-unital `ℝ`-algebra equivalence `e : A ≃ₙₐ[ℝ] A'`,
mapping the axis set `X` to `e '' X` and pushing forward `B` via `LinearMap.BilinForm.congr`. -/
theorem IsMajoranaAlgebra.map_equiv {X : Set A} {B : LinearMap.BilinForm ℝ A}
    (hM : IsMajoranaAlgebra X B) (e : A ≃ₙₐ[ℝ] A') :
    IsMajoranaAlgebra (e '' X) (B.congr (NonAssocAlgebra.toLinearEquiv e)) := by
  have hX' : ∀ a' ∈ e '' X, IsPrimitiveAxis majoranaFusionLaw.toFusionLaw a' := by
    rintro _ ⟨a, ha, rfl⟩; exact map_nonUnitalAlgEquiv_axis (hM.isPrimitiveAxis ha) e
  have hadj' : NonUnitalAlgebra.adjoin ℝ (e '' X) = ⊤ := by
    have himg : (e '' X : Set A') = (e.toNonUnitalAlgHom : A → A') '' X := rfl
    rw [himg, ← NonUnitalAlgHom.map_adjoin, hM.adjoin_eq_top, NonUnitalAlgebra.map_top,
      NonUnitalAlgebra.range_eq_top]
    exact e.surjective
  refine ⟨⟨hX', hadj', ?_⟩, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    have hconj := miyamoto_map_nonUnitalAlgEquiv (hM.isPrimitiveAxis ha) e b
    exact ⟨miyamoto (hM.isPrimitiveAxis ha) b, hM.miyamoto_mem ha hb, hconj.symm⟩
  · refine isFrobeniusForm_iff.mpr ⟨⟨fun x y ↦ ?_⟩, fun x y z ↦ ?_⟩
    · simp only [LinearMap.BilinForm.congr_apply, NonAssocAlgebra.toLinearEquiv_symm_apply]
      exact hM.isFrobeniusForm.isSymm.eq _ _
    · simp only [LinearMap.BilinForm.congr_apply, NonAssocAlgebra.toLinearEquiv_symm_apply,
        map_mul]
      exact hM.isFrobeniusForm.mul_left _ _ _
  · intro x hx
    simp only [LinearMap.BilinForm.congr_apply, NonAssocAlgebra.toLinearEquiv_symm_apply]
    exact hM.pos_def ((map_ne_zero_iff e.symm e.symm.injective).mpr hx)
  · rintro _ ⟨a, ha, rfl⟩
    simp only [LinearMap.BilinForm.congr_apply, NonAssocAlgebra.toLinearEquiv_symm_apply,
      e.symm_apply_apply]
    exact hM.apply_self_eq_one ha
  · intro x y
    simp only [LinearMap.BilinForm.congr_apply, NonAssocAlgebra.toLinearEquiv_symm_apply, map_mul]
    exact hM.norton_ineq _ _

/-- Equivalence invariance of `IsMajoranaAlgebra` along `e : A ≃ₙₐ[ℝ] A'`. -/
theorem isMajoranaAlgebra_map_iff {X : Set A} {B : LinearMap.BilinForm ℝ A} (e : A ≃ₙₐ[ℝ] A') :
    IsMajoranaAlgebra (e '' X) (B.congr (NonAssocAlgebra.toLinearEquiv e)) ↔
      IsMajoranaAlgebra X B := by
  refine ⟨fun hM' ↦ ?_, fun hM ↦ hM.map_equiv e⟩
  have h := hM'.map_equiv e.symm
  have hset : e.symm '' (e '' X) = X := by ext x; simp [e.symm_apply_apply]
  have hbil : (B.congr (NonAssocAlgebra.toLinearEquiv e)).congr
      (NonAssocAlgebra.toLinearEquiv e.symm) = B := by
    ext x y
    simp [LinearMap.BilinForm.congr_apply, e.symm_apply_apply]
  rwa [hset, hbil] at h

/-- Transport of `IsMajoranaAlgebra` along an isometric non-unital `ℝ`-algebra equivalence
`e : A ≃ₙₐ[ℝ] A'` sending `X` onto `X'` and intertwining `B` with `B'`. -/
theorem IsMajoranaAlgebra.of_nonUnitalAlgEquiv {X : Set A} {B : LinearMap.BilinForm ℝ A}
    {X' : Set A'} {B' : LinearMap.BilinForm ℝ A'} (hM : IsMajoranaAlgebra X B) (e : A ≃ₙₐ[ℝ] A')
    (hX : e '' X = X') (hB : ∀ x y, B' (e x) (e y) = B x y) :
    IsMajoranaAlgebra X' B' := by
  have hBeq : B' = B.congr (NonAssocAlgebra.toLinearEquiv e) := by
    ext x y
    simpa only [LinearMap.BilinForm.congr_apply, NonAssocAlgebra.toLinearEquiv_symm_apply,
      e.apply_symm_apply] using hB (e.symm x) (e.symm y)
  rw [← hX, hBeq]
  exact hM.map_equiv e

end MajoranaTransport
end MajoranaAlgebra

/-! ### 4. Simplicity, Norton's inequality, and Majorana structure of `Matsuo3C` -/

section JordanAxisIdealHelper
variable {K A : Type*} [Field K] [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A]

private lemma mul_mul_sub_smul_mul_eq_axisProj {η : K} {hη0 : η ≠ 0} {hη1 : η ≠ 1} {a : A}
    (ha : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw a) (u : A) :
    a * (a * u) - η • (a * u) = ((1 - η) * axisProj ha u) • a := by
  have hsub : (jordanFusionLaw η hη0 hη1).carrier \ {1} ⊆ {0, η} := fun μ hμ ↦ by
    simp only [jordanFusionLaw_carrier, Set.mem_sdiff, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hμ ⊢
    grind
  have hmem := eigenspaceSum_mono K hsub (sub_axisProj_smul_mem ha u)
  rw [eigenspaceSum_insert, eigenspaceSum_singleton] at hmem
  obtain ⟨u₀, hu₀, uη, huη, hsum⟩ := Submodule.mem_sup.mp hmem
  have hu_eq : u = axisProj ha u • a + u₀ + uη := by linear_combination (norm := abel) -hsum
  have hau₀ : a * u₀ = 0 := by have h := (mem_eigenspace_iff K).mp hu₀; rwa [zero_smul] at h
  have hauη : a * uη = η • uη := (mem_eigenspace_iff K).mp huη
  have hau : a * u = axisProj ha u • a + η • uη := by
    nth_rw 1 [hu_eq]; rw [mul_add, mul_add, mul_smul_comm, ha.mul_self, hau₀, hauη, add_zero]
  have haau : a * (a * u) = axisProj ha u • a + (η * η) • uη := by
    rw [hau, mul_add, mul_smul_comm, ha.mul_self, mul_smul_comm, hauη, smul_smul]
  rw [haau, hau]; module

private lemma mem_leftIdeal_of_axisProj_ne_zero {η : K} {hη0 : η ≠ 0} {hη1 : η ≠ 1} {a : A}
    (ha : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw a)
    {I : Submodule K A} (hI : NonAssocAlgebra.IsLeftIdealSubmodule K I)
    {u : A} (hu : u ∈ I) (hproj : axisProj ha u ≠ 0) : a ∈ I := by
  set c : K := (1 - η) * axisProj ha u
  have hc : c ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hη1.symm) hproj
  have hmem : c • a ∈ I := by
    rw [← mul_mul_sub_smul_mul_eq_axisProj ha u]
    exact I.sub_mem (hI a (a * u) (hI a u hu)) (I.smul_mem η (hI a u hu))
  simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using I.smul_mem c⁻¹ hmem

end JordanAxisIdealHelper

namespace Matsuo3C

section GeneralField
variable {K : Type*} [Field K] {η : K}

/-- Coordinate expansion $x = x_0 a_0 + x_1 a_1 + x_2 a_2$ in `Matsuo3C K η`. -/
theorem eq_smul_axes (x : Matsuo3C K η) : x = x.c0 • a0 + x.c1 • a1 + x.c2 • a2 := by
  ext <;> simp

/-- The three basis idempotents $\{a_0, a_1, a_2\}$ generate `Matsuo3C K η` as a non-unital
`K`-algebra. -/
theorem adjoin_axes_eq_top :
    NonUnitalAlgebra.adjoin K ({a0, a1, a2} : Set (Matsuo3C K η)) = ⊤ := by
  rw [eq_top_iff]; intro x _; rw [eq_smul_axes x]
  have h0 : (a0 : Matsuo3C K η) ∈ NonUnitalAlgebra.adjoin K {a0, a1, a2} :=
    NonUnitalAlgebra.subset_adjoin K (by simp)
  have h1 : (a1 : Matsuo3C K η) ∈ NonUnitalAlgebra.adjoin K {a0, a1, a2} :=
    NonUnitalAlgebra.subset_adjoin K (by simp)
  have h2 : (a2 : Matsuo3C K η) ∈ NonUnitalAlgebra.adjoin K {a0, a1, a2} :=
    NonUnitalAlgebra.subset_adjoin K (by simp)
  exact add_mem (add_mem (SMulMemClass.smul_mem _ h0) (SMulMemClass.smul_mem _ h1))
    (SMulMemClass.smul_mem _ h2)

end GeneralField

section CharNeTwo
variable {K : Type*} [Field K] [NeZero (2 : K)] {η : K}

/-- For $\eta \notin \{0, 1\}$, `Matsuo3C K η` is nonassociative:
$(a_0 a_0) a_1 \ne a_0 (a_0 a_1)$. -/
theorem not_mul_assoc (hη0 : η ≠ 0) (hη1 : η ≠ 1) :
    ∃ x y z : Matsuo3C K η, (x * y) * z ≠ x * (y * z) := by
  refine ⟨a0, a0, a1, fun h ↦ ?_⟩
  have hc := congrArg c1 h
  simp only [a0_mul_a0, mul_c0, mul_c1, mul_c2, a0_c0, a0_c1, a0_c2, a1_c0, a1_c1, a1_c2] at hc
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have hprod : η * (1 - η) = 0 := by
    apply mul_left_cancel₀ h2; rw [mul_zero]
    have hc' : 2⁻¹ * η - 2⁻¹ * η * (2⁻¹ * η + 2⁻¹ * η) = 0 := by linear_combination hc
    field_simp at hc'; linear_combination hc'
  exact (mul_eq_zero.mp hprod).elim hη0 fun h1 ↦ hη1 (sub_eq_zero.mp h1).symm

/-- Polynomial identity expressing $(x^2, y^2) - (x y, x y)$ in `Matsuo3C K η` as
$4^{-1}\eta(\eta - 1)(\eta - 2)$ times the squared determinant of $(1, 1, 1)$, $x$, and $y$. -/
theorem frobeniusForm_mul_self_sub_mul (x y : Matsuo3C K η) :
    frobeniusForm (x * x) (y * y) - frobeniusForm (x * y) (x * y) =
      (4⁻¹ * η * (η - 1) * (η - 2)) *
        ((x.c0 * y.c1 - x.c1 * y.c0) - (x.c0 * y.c2 - x.c2 * y.c0) +
          (x.c1 * y.c2 - x.c2 * y.c1)) ^ 2 := by
  have : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  simp only [frobeniusForm_apply, mul_c0, mul_c1, mul_c2]
  rw [show (4 : K) = 2 * 2 by norm_num]; field_simp; ring

/-- Whenever $\eta \notin \{0, 1, 2, -1\}$ in a field `K` of characteristic $\ne 2$, the
three-dimensional Matsuo / Norton--Sakuma algebra `Matsuo3C K η` is simple. -/
theorem isSimple_of_ne (hη0 : η ≠ 0) (hη1 : η ≠ 1) (hη2 : η ≠ 2) (hηm1 : η ≠ -1) :
    NonAssocAlgebra.IsSimple K (Matsuo3C K η) := by
  refine ⟨⟨a0, a0, by
    rw [a0_mul_a0]
    exact fun h ↦ (one_ne_zero : (1 : K) ≠ 0) (by simpa using congrArg c0 h)⟩, fun I hI ↦ ?_⟩
  rw [or_iff_not_imp_left]; intro hI_ne
  obtain ⟨u, huI, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI_ne
  set ha0 := isPrimitiveAxis_a0 (K := K) hη0 hη1
  set ha1 := isPrimitiveAxis_a1 (K := K) hη0 hη1
  set ha2 := isPrimitiveAxis_a2 (K := K) hη0 hη1
  have hB : IsFrobeniusForm (frobeniusForm : LinearMap.BilinForm K (Matsuo3C K η)) :=
    isFrobeniusForm_frobeniusForm
  have hproj_eq : ∀ {a : Matsuo3C K η}
      (ha : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw a),
      frobeniusForm a a = 1 → ∀ z, axisProj ha z = frobeniusForm a z := fun ha ha1_eq z ↦ by
    have h := frobenius_axis_apply hB ha z; rw [ha1_eq, mul_one] at h; exact h.symm
  have hp0 := hproj_eq ha0 (by simp)
  have hp1 := hproj_eq ha1 (by simp)
  have hp2 := hproj_eq ha2 (by simp)
  have hex_axis : (a0 : Matsuo3C K η) ∈ I ∨ a1 ∈ I ∨ a2 ∈ I := by
    by_contra! hall
    have hz0 : frobeniusForm a0 u = 0 := by
      rw [← hp0]; by_contra hne; exact hall.1 (mem_leftIdeal_of_axisProj_ne_zero ha0 hI.1 huI hne)
    have hz1 : frobeniusForm a1 u = 0 := by
      rw [← hp1]; by_contra hne; exact hall.2.1 (mem_leftIdeal_of_axisProj_ne_zero ha1 hI.1 huI hne)
    have hz2 : frobeniusForm a2 u = 0 := by
      rw [← hp2]; by_contra hne; exact hall.2.2 (mem_leftIdeal_of_axisProj_ne_zero ha2 hI.1 huI hne)
    have hnd := (nondegenerate_frobeniusForm_iff (K := K) (η := η)).mpr ⟨hη2, hηm1⟩
    refine hu0 (hnd.1 u fun y ↦ ?_)
    rw [hB.isSymm.eq u y, eq_smul_axes y, LinearMap.map_add₂, LinearMap.map_add₂,
      LinearMap.map_smul₂, LinearMap.map_smul₂, LinearMap.map_smul₂, hz0, hz1, hz2]
    simp
  have h2η : 2⁻¹ * η ≠ 0 := mul_ne_zero (inv_ne_zero (NeZero.ne (2 : K))) hη0
  have hpair01 : (a0 : Matsuo3C K η) ∈ I → a1 ∈ I := fun h0 ↦
    mem_leftIdeal_of_axisProj_ne_zero ha1 hI.1 h0 (by rw [hp1]; simpa using h2η)
  have hpair02 : (a0 : Matsuo3C K η) ∈ I → a2 ∈ I := fun h0 ↦
    mem_leftIdeal_of_axisProj_ne_zero ha2 hI.1 h0 (by rw [hp2]; simpa using h2η)
  have hpair10 : (a1 : Matsuo3C K η) ∈ I → a0 ∈ I := fun h1 ↦
    mem_leftIdeal_of_axisProj_ne_zero ha0 hI.1 h1 (by rw [hp0]; simpa using h2η)
  have hpair20 : (a2 : Matsuo3C K η) ∈ I → a0 ∈ I := fun h2 ↦
    mem_leftIdeal_of_axisProj_ne_zero ha0 hI.1 h2 (by rw [hp0]; simpa using h2η)
  have ha0I : (a0 : Matsuo3C K η) ∈ I := by
    rcases hex_axis with h0 | h1 | h2
    · exact h0
    · exact hpair10 h1
    · exact hpair20 h2
  have ha1I : (a1 : Matsuo3C K η) ∈ I := hpair01 ha0I
  have ha2I : (a2 : Matsuo3C K η) ∈ I := hpair02 ha0I
  rw [eq_top_iff]; intro x _; rw [eq_smul_axes x]
  exact I.add_mem (I.add_mem (I.smul_mem x.c0 ha0I) (I.smul_mem x.c1 ha1I)) (I.smul_mem x.c2 ha2I)

/-- Sharp simplicity criterion for `Matsuo3C K η` over a field `K` of characteristic $\ne 2$:
$M_\eta$ is simple if and only if $\eta \notin \{0, 1, 2, -1\}$. -/
theorem isSimple_iff :
    NonAssocAlgebra.IsSimple K (Matsuo3C K η) ↔ η ≠ 0 ∧ η ≠ 1 ∧ η ≠ 2 ∧ η ≠ -1 := by
  refine ⟨fun hS ↦ ?_, fun ⟨h0, h1, h2, hm1⟩ ↦ isSimple_of_ne h0 h1 h2 hm1⟩
  have hrad_ideal : NonAssocAlgebra.IsTwoSidedIdealSubmodule K
      (frobeniusRadical (frobeniusForm : LinearMap.BilinForm K (Matsuo3C K η))) :=
    ⟨fun x _ hu ↦ frobeniusRadical_mul_mem_right isFrobeniusForm_frobeniusForm x hu,
      fun _ hu y ↦ frobeniusRadical_mul_mem_left isFrobeniusForm_frobeniusForm hu y⟩
  have hrad_ne_top :
      frobeniusRadical (frobeniusForm : LinearMap.BilinForm K (Matsuo3C K η)) ≠ ⊤ := fun htop ↦ by
    have hmem : (a0 : Matsuo3C K η) ∈ frobeniusRadical frobeniusForm := htop ▸ Submodule.mem_top
    have h10 : (1 : K) = 0 := by simpa using mem_frobeniusRadical_iff.mp hmem a0
    exact one_ne_zero h10
  have hrad_bot : frobeniusRadical (frobeniusForm : LinearMap.BilinForm K (Matsuo3C K η)) = ⊥ :=
    (hS.2 _ hrad_ideal).resolve_right hrad_ne_top
  have hnd : (frobeniusForm : LinearMap.BilinForm K (Matsuo3C K η)).Nondegenerate :=
    ⟨fun _ hx ↦ (Submodule.mem_bot K).mp (hrad_bot ▸ mem_frobeniusRadical_iff.mpr hx),
      fun y hy ↦ (Submodule.mem_bot K).mp
        (hrad_bot ▸ mem_frobeniusRadical_iff.mpr fun x ↦
          isFrobeniusForm_frobeniusForm.isSymm.eq y x ▸ hy x)⟩
  obtain ⟨hη2, hηm1⟩ := (nondegenerate_frobeniusForm_iff (K := K) (η := η)).mp hnd
  have hη0 : η ≠ 0 := fun h0 ↦ by
    subst h0
    let I : Submodule K (Matsuo3C K 0) := Submodule.span K {a0}
    have hI : NonAssocAlgebra.IsTwoSidedIdealSubmodule K I := by
      rw [NonAssocAlgebra.isTwoSidedIdealSubmodule_span_singleton_iff]
      refine ⟨fun x ↦ Submodule.mem_span_singleton.mpr ⟨x.c0, by ext <;> simp⟩,
        fun x ↦ Submodule.mem_span_singleton.mpr ⟨x.c0, by ext <;> simp⟩⟩
    rcases hS.2 I hI with hbot | htop
    · have hm : (a0 : Matsuo3C K 0) ∈ I := Submodule.subset_span (Set.mem_singleton a0)
      have h0eq : (a0 : Matsuo3C K 0) = 0 := (Submodule.mem_bot K).mp (hbot ▸ hm)
      exact (one_ne_zero : (1 : K) ≠ 0) (by simpa using congrArg c0 h0eq)
    · have hm : (a1 : Matsuo3C K 0) ∈ I := htop ▸ Submodule.mem_top
      rcases Submodule.mem_span_singleton.mp hm with ⟨r, hr⟩
      exact (zero_ne_one : (0 : K) ≠ 1) (by simpa using congrArg c1 hr)
  have hη1 : η ≠ 1 := fun h1 ↦ by
    subst h1
    have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
    let w : Matsuo3C K 1 := ⟨1, 1, -1⟩
    let I : Submodule K (Matsuo3C K 1) := Submodule.span K {w}
    have hmul : ∀ x : Matsuo3C K 1, x * w = (x.c0 + x.c1) • w := fun x ↦ by
      ext <;> simp only [w, mul_c0, mul_c1, mul_c2, smul_c0, smul_c1, smul_c2, smul_eq_mul] <;>
        field_simp <;> ring
    have hI : NonAssocAlgebra.IsTwoSidedIdealSubmodule K I := by
      rw [NonAssocAlgebra.isTwoSidedIdealSubmodule_span_singleton_iff]
      exact ⟨fun x ↦ Submodule.mem_span_singleton.mpr ⟨x.c0 + x.c1, (hmul x).symm⟩,
        fun x ↦ Submodule.mem_span_singleton.mpr ⟨x.c0 + x.c1, (mul_comm w x ▸ hmul x).symm⟩⟩
    rcases hS.2 I hI with hbot | htop
    · have hm : w ∈ I := Submodule.subset_span (Set.mem_singleton w)
      have h0eq : w = 0 := (Submodule.mem_bot K).mp (hbot ▸ hm)
      exact (one_ne_zero : (1 : K) ≠ 0) (by simpa [w] using congrArg c0 h0eq)
    · have hm : (a2 : Matsuo3C K 1) ∈ I := htop ▸ Submodule.mem_top
      rcases Submodule.mem_span_singleton.mp hm with ⟨r, hr⟩
      have hr0 : r = 0 := by simpa [w] using congrArg c0 hr
      have hr1 : -r = 1 := by simpa [w] using congrArg c2 hr
      rw [hr0, neg_zero] at hr1; exact zero_ne_one hr1
  exact ⟨hη0, hη1, hη2, hηm1⟩

end CharNeTwo

section Sakuma2AMajorana

/-- The Sakuma $2A$ algebra `Matsuo3C ℝ (1 / 4 : ℝ)` is nonassociative. -/
theorem not_mul_assoc_one_fourth :
    ∃ x y z : Matsuo3C ℝ (1 / 4 : ℝ), (x * y) * z ≠ x * (y * z) :=
  not_mul_assoc (by norm_num) (by norm_num)

/-- Sum-of-squares completion of `Matsuo3C.frobeniusForm x x` on `Matsuo3C ℝ (1 / 4 : ℝ)`. -/
theorem frobeniusForm_self_one_fourth_eq (x : Matsuo3C ℝ (1 / 4 : ℝ)) :
    frobeniusForm x x =
      (x.c0 + x.c1 / 8 + x.c2 / 8) ^ 2 + (63 / 64 : ℝ) * (x.c1 + x.c2 / 9) ^ 2 +
        (245 / 252 : ℝ) * x.c2 ^ 2 := by
  simp only [frobeniusForm_apply]; ring

/-- Positive definiteness of `Matsuo3C.frobeniusForm` on `Matsuo3C ℝ (1 / 4 : ℝ)`:
$0 < (x, x)$ for every $x \ne 0$. -/
theorem pos_def_frobeniusForm_one_fourth {x : Matsuo3C ℝ (1 / 4 : ℝ)} (hx : x ≠ 0) :
    0 < frobeniusForm x x := by
  rw [frobeniusForm_self_one_fourth_eq]
  have hs0 : 0 ≤ (x.c0 + x.c1 / 8 + x.c2 / 8) ^ 2 := by positivity
  have hs1 : 0 ≤ (63 / 64 : ℝ) * (x.c1 + x.c2 / 9) ^ 2 := by positivity
  have hs2 : 0 ≤ (245 / 252 : ℝ) * x.c2 ^ 2 := by positivity
  by_contra hle
  push Not at hle
  have hz2 : x.c2 ^ 2 = 0 := by linarith
  have hc2 : x.c2 = 0 := sq_eq_zero_iff.mp hz2
  have hz1 : (x.c1 + x.c2 / 9) ^ 2 = 0 := by linarith
  have hc1 : x.c1 = 0 := by have h := sq_eq_zero_iff.mp hz1; linarith
  have hz0 : (x.c0 + x.c1 / 8 + x.c2 / 8) ^ 2 = 0 := by linarith
  have hc0 : x.c0 = 0 := by have h := sq_eq_zero_iff.mp hz0; linarith
  exact hx (Matsuo3C.ext hc0 hc1 hc2)

/-- Exact sum-of-squares formula for the Norton defect $(x^2, y^2) - (x y, x y)$ on
`Matsuo3C ℝ (1 / 4 : ℝ)`. -/
theorem frobeniusForm_mul_self_sub_mul_one_fourth (x y : Matsuo3C ℝ (1 / 4 : ℝ)) :
    frobeniusForm (x * x) (y * y) - frobeniusForm (x * y) (x * y) =
      (21 / 256 : ℝ) *
        ((x.c0 * y.c1 - x.c1 * y.c0) - (x.c0 * y.c2 - x.c2 * y.c0) +
          (x.c1 * y.c2 - x.c2 * y.c1)) ^ 2 := by
  rw [frobeniusForm_mul_self_sub_mul]
  congr 1; norm_num

/-- Norton's inequality $(x y, x y) \le (x^2, y^2)$ on `Matsuo3C ℝ (1 / 4 : ℝ)`. -/
theorem norton_ineq_one_fourth (x y : Matsuo3C ℝ (1 / 4 : ℝ)) :
    frobeniusForm (x * y) (x * y) ≤ frobeniusForm (x * x) (y * y) := by
  have h := frobeniusForm_mul_self_sub_mul_one_fourth x y
  have hnn : 0 ≤ (21 / 256 : ℝ) *
      ((x.c0 * y.c1 - x.c1 * y.c0) - (x.c0 * y.c2 - x.c2 * y.c0) +
        (x.c1 * y.c2 - x.c2 * y.c1)) ^ 2 := by positivity
  linarith

/-- Sharpness witness for Norton's inequality: at $\eta = 3/2$, `Matsuo3C ℝ (3 / 2 : ℝ)` violates
Norton's inequality on $(a_0, a_1)$. -/
theorem not_norton_ineq_three_halves :
    ¬ ∀ x y : Matsuo3C ℝ (3 / 2 : ℝ),
        frobeniusForm (x * y) (x * y) ≤ frobeniusForm (x * x) (y * y) := fun h ↦ by
  have h01 := h a0 a1
  have hdiff := frobeniusForm_mul_self_sub_mul (a0 : Matsuo3C ℝ (3 / 2 : ℝ)) a1
  simp only [a0_c0, a0_c1, a0_c2, a1_c0, a1_c1, a1_c2] at hdiff
  linarith

/-- The three-dimensional Matsuo / Sakuma $2A$ algebra `Matsuo3C ℝ (1 / 4 : ℝ)` with axis set
$\{a_0, a_1, a_2\}$ and `Matsuo3C.frobeniusForm` is a Majorana algebra. -/
theorem isMajoranaAlgebra_one_fourth :
    IsMajoranaAlgebra ({a0, a1, a2} : Set (Matsuo3C ℝ (1 / 4 : ℝ))) frobeniusForm := by
  have hX : ∀ a ∈ ({a0, a1, a2} : Set (Matsuo3C ℝ (1 / 4 : ℝ))),
      IsPrimitiveAxis majoranaFusionLaw.toFusionLaw a := by
    intro a ha; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl
    · exact (isPrimitiveAxis_a0 (K := ℝ) (by norm_num) (by norm_num)).toMajoranaFusionLaw
    · exact (isPrimitiveAxis_a1 (K := ℝ) (by norm_num) (by norm_num)).toMajoranaFusionLaw
    · exact (isPrimitiveAxis_a2 (K := ℝ) (by norm_num) (by norm_num)).toMajoranaFusionLaw
  refine ⟨⟨hX, adjoin_axes_eq_top, ?_⟩, isFrobeniusForm_frobeniusForm,
    fun _ hx ↦ pos_def_frobeniusForm_one_fourth hx, ?_, norton_ineq_one_fourth⟩
  · intro a ha b hb
    have ha' := ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha'
    rcases ha' with rfl | rfl | rfl
    · simpa only [miyamoto_toMajoranaFusionLaw_apply
        (isPrimitiveAxis_a0 (K := ℝ) (by norm_num) (by norm_num))] using hb
    · simpa only [miyamoto_toMajoranaFusionLaw_apply
        (isPrimitiveAxis_a1 (K := ℝ) (by norm_num) (by norm_num))] using hb
    · simpa only [miyamoto_toMajoranaFusionLaw_apply
        (isPrimitiveAxis_a2 (K := ℝ) (by norm_num) (by norm_num))] using hb
  · intro a ha; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl <;> simp

/-- The Sakuma $2A$ Majorana algebra `Matsuo3C ℝ (1 / 4 : ℝ)` is simple. -/
theorem isSimple_one_fourth : NonAssocAlgebra.IsSimple ℝ (Matsuo3C ℝ (1 / 4 : ℝ)) :=
  isSimple_of_ne (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Sakuma2AMajorana

end Matsuo3C

end AxialAlgebra
